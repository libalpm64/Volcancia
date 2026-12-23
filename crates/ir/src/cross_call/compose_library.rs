//! Conditional library effects. The import directory is evidence for a
//! contract, never a certificate for the pointer currently in an IAT slot.
use super::*;
use crate::x64::{Flow, Operand};
use replay::preserve::stack_suffix;

const SITES: usize = 2048;
const WORK: usize = 2_000_000;

fn supported(label: &str) -> bool {
    let Some((module, symbol)) = label.split_once('!') else {
        return false;
    };
    symbol == "memcpy"
        && matches!(
            module.to_ascii_lowercase().as_str(),
            "ntdll.dll"
                | "msvcrt.dll"
                | "ucrtbase.dll"
                | "vcruntime140.dll"
                | "api-ms-win-crt-string-l1-1-0.dll"
        )
}

fn declaration(a: &Analyzer<'_>, b: &Block) -> Option<(u32, Option<u32>)> {
    effects::continuation(b)?;
    let Exit::UnknownTarget { site } = &b.exit else {
        return None;
    };
    let (slot, thunk) = match &site.frontier.target {
        TargetExpr::ImportTarget {
            slot_rva, symbol, ..
        } if site.frontier.transfer == Transfer::IndirectCall
            && a.imports().get(slot_rva) == Some(symbol) =>
        {
            (*slot_rva, None)
        }
        TargetExpr::Rva { rva } if site.frontier.transfer == Transfer::DirectCall => {
            let g = a.fragment(*rva).ok()?;
            let [inst] = g.blocks.first()?.instructions.as_slice() else {
                return None;
            };
            let i = &inst.instruction;
            if inst.rva != *rva
                || i.flow != Flow::Jump
                || i.modifier.is_some()
                || !matches!(
                    i.operands.as_slice(),
                    [Operand::Memory {
                        base: Some("rip"),
                        segment: None,
                        index: None,
                        address_bits: 64,
                        bits: 64,
                        ..
                    }]
                )
            {
                return None;
            }
            (
                g.edges().find(|e| e.from_rva == *rva)?.slot_rva?,
                Some(*rva),
            )
        }
        _ => return None,
    };
    supported(a.imports().get(&slot)?).then_some((slot, thunk))
}

// No earlier unmodelled effect may provide the copy's source memory.
// CALL's push into this frame is included by circuit::with_roots.
fn memory_before(f: &Function, path: &Route, step: usize) -> Option<Value> {
    let mut m = circuit::PUSH;
    for (i, at) in path.blocks[..=step].iter().enumerate() {
        let b = f.blocks.get(at)?;
        if i < step && effects::continuation(b).is_some() {
            return None;
        }
        for d in &b.definitions {
            match d.op {
                atomic_access!() | Op::LFence => return None,
                Op::Store { .. } => m = key(1, d.value),
                _ => {}
            }
        }
    }
    Some(m)
}

struct CopySite {
    source: Source,
    delta: i64,
    report: Json,
}

fn write(
    a: &Analyzer<'_>,
    ctx: &Context,
    req: Request<'_>,
    path: &Route,
    step: usize,
    budget: &mut usize,
) -> Option<CopySite> {
    let mut src = source(ctx, req, 0);
    let read = read_full(req.3);
    let q = query(&ctx.caller, &ctx.callee, src.site, &read);
    let b = &ctx.callee.blocks[&path.blocks[step]];
    let (slot, thunk) = declaration(a, b)?;
    let Exit::UnknownTarget { site } = &b.exit else {
        return None;
    };
    let delta = stack_suffix(&ctx.callee, path, step, None)?;
    let arg = |loc| site.inputs.get(&loc).map(|v| key(1, *v));
    let dst = arg(Location::Rcx)?;
    let from = arg(Location::Rdx)?;
    let count = arg(Location::R8)?;
    let sp = arg(Location::Rsp)?;
    let mem = memory_before(&ctx.callee, path, step)?;
    *budget = budget.checked_sub(q.cost(&ctx.before, path))?;
    let proof =
        circuit::with_roots(q, &ctx.before, path, true, &[dst, from, count, sp, mem]).ok()?;
    let checked = replay::check_effects(q, &ctx.before, path, &proof)?;
    if !checked.complete || checked.excluded.is_some() {
        return None;
    }
    inputs(&proof, &mut src);
    let report = json!({"contract":"memcpy","verified_target":false,"symbol":a.imports()[&slot],
        "slot":slot,"thunk":thunk,"call":b.exit_rva,"use_index":src.index,"site":src.site,
        "target":src.target,"origin":src.origin,"return_path":path,"proof":proof,
        "arguments":{"destination":dst,"source":from,"count":count,"rsp":sp,"memory":mem},
        "return_rax":dst,"return_rsp_delta":delta,"inputs":src.inputs});
    Some(CopySite {
        source: src,
        delta,
        report,
    })
}

// Replay the real arguments required for the write. The original return
// graph can omit R14 (or any other register feeding only the destination).
fn binding(
    ctx: &Context,
    req: Request<'_>,
    path: &Route,
    step: usize,
    w: &CopySite,
    budget: &mut usize,
) -> Option<Json> {
    let read = read_full(req.3);
    let q = query(&ctx.caller, &ctx.callee, req.2.site, &read);
    let (regs, mem) = at_start(q, path, step, &w.source)?;
    let mut args = Bindings::new();
    for loc in &w.source.inputs {
        args.insert(*loc, *regs.get(loc)?);
    }
    let mut extra: Vec<_> = args.values().copied().collect();
    extra.push(mem);
    *budget = budget.checked_sub(q.cost(&ctx.before, path))?;
    let proof = circuit::with_roots(q, &ctx.before, path, true, &extra).ok()?;
    let checked = replay::check_effects(q, &ctx.before, path, &proof)?;
    if !checked.complete || checked.excluded.is_some() {
        return None;
    }
    // Only retain dependencies of the additional roots. Existing branch
    // decisions are evaluated by the computed-return graph, in its frame.
    let mut nodes = BTreeMap::new();
    while let Some(id) = extra.pop() {
        if nodes.contains_key(&id) {
            continue;
        }
        let n = proof.nodes.get(&id)?;
        n.visit(|v| extra.push(v));
        nodes.insert(id, n);
    }
    Some(json!({"arguments":args,"memory":mem,"nodes":nodes}))
}

#[derive(Clone, Copy, Serialize)]
struct ByteLane {
    // Select the source at 'source + (address - destination)' when
    // destination <= address < destination+count, otherwise the original byte.
    offset: i64,
}

fn lanes(offset: i64, width: u8) -> Option<Vec<ByteLane>> {
    if !matches!(width, 1 | 2 | 4 | 8) {
        return None;
    }
    (0..width)
        .map(|i| {
            Some(ByteLane {
                offset: offset.checked_add(i64::from(i))?,
            })
        })
        .collect()
}

fn matching<'a>(ctx: &'a Context, c: &Json) -> Option<&'a Route> {
    ctx.after.iter().find(|p| json!(p) == c["return_path"])
}

fn select_loads(ctx: &Context, case: &Json, path: &Route, step: usize) -> Vec<(Value, i64, u8)> {
    let mut out = vec![];
    for at in &path.blocks[step + 1..] {
        for d in &ctx.callee.blocks[at].definitions {
            let id = key(1, d.value);
            if matches!(
                d.op,
                Op::Load {
                    range: RangeTag::ProgramVisible,
                    ..
                }
            ) && case["proof"]["nodes"][id.0.to_string()]["memory"]
                == json!(effects::post_memory(step))
                && let Some(offset) = stack_suffix(&ctx.callee, path, step, Some(d.value))
            {
                out.push((id, offset, d.ty.bits() / 8));
            }
        }
    }
    out
}

fn links(c: &Json, kind: &'static str) -> Vec<usize> {
    c["proof"]["nodes"]
        .as_object()
        .into_iter()
        .flat_map(|m| m.values())
        .filter(|n| n["kind"] == kind)
        .filter_map(|n| n["use_index"].as_u64().map(|x| x as usize))
        .collect()
}

impl Cache {
    pub(in crate::ir::investigation::survey) fn library_effects(
        &mut self,
        a: &Analyzer<'_>,
        requests: &[Request<'_>],
        uses: &[Json],
        body: &mut String,
    ) -> Result<Json> {
        let mut budget = WORK;
        let mut writes = vec![];
        let mut projections = vec![];
        let mut seen = BTreeSet::new();
        let by_id: BTreeMap<_, _> = requests.iter().map(|r| (r.0, *r)).collect();
        for &req in requests {
            if uses[req.0]["dependency_check"]["scope"] != "composed_call_block" {
                continue;
            }
            let Some(ctx) = self.context(a, req) else {
                continue;
            };
            for path in &ctx.after {
                for step in 0..path.blocks.len() {
                    if writes.len() >= SITES || budget == 0 {
                        break;
                    }
                    if let Some(w) = write(a, &ctx, req, path, step, &mut budget) {
                        seen.insert(w.source.index);
                        writes.push(w);
                    }
                }
            }
        }
        // Only couple the copy to a load when its memory version is the
        // immediate post-state of this very invocation. Retain all three
        // route guards and stop at any unmodelled intervening effect.
        for &req in requests {
            let Some(cases) = uses[req.0]["computed_return"]["cases"].as_array() else {
                continue;
            };
            if writes.is_empty() || budget == 0 {
                break;
            }
            let Some(ctx) = self.context(a, req) else {
                continue;
            };
            for (outer, case) in cases.iter().enumerate() {
                let Some(path) = matching(&ctx, case) else {
                    continue;
                };
                for inner in links(case, "computed_call") {
                    let Some(&child) = by_id.get(&inner) else {
                        continue;
                    };
                    let Some(step) = path
                        .blocks
                        .iter()
                        .position(|r| ctx.callee.blocks[r].exit_rva == child.2.site)
                    else {
                        continue;
                    };
                    let loads = select_loads(&ctx, case, path, step);
                    if loads.is_empty() {
                        continue;
                    }
                    let Some(mid) = self.context(a, child) else {
                        continue;
                    };
                    let Some(returns) = uses[inner]["computed_return"]["cases"].as_array() else {
                        continue;
                    };
                    for (j, c) in returns.iter().enumerate() {
                        let Some(p) = matching(&mid, c) else {
                            continue;
                        };
                        for index in links(c, "verified_call") {
                            if !seen.contains(&index) {
                                continue;
                            }
                            for (k, w) in writes
                                .iter()
                                .enumerate()
                                .filter(|(_, w)| w.source.index == index)
                            {
                                let Some(i) = p
                                    .blocks
                                    .iter()
                                    .position(|r| mid.callee.blocks[r].exit_rva == w.source.site)
                                else {
                                    continue;
                                };
                                let Some(delta) = stack_suffix(&mid.callee, p, i, None) else {
                                    continue;
                                };
                                let Some(bind) = binding(&mid, child, p, i, w, &mut budget) else {
                                    continue;
                                };
                                for &(id, offset, width) in &loads {
                                    if projections.len() >= SITES {
                                        break;
                                    }
                                    let Some(start) = offset
                                        .checked_add(delta)
                                        .and_then(|x| x.checked_add(w.delta))
                                    else {
                                        continue;
                                    };
                                    let Some(bytes) = lanes(start, width) else {
                                        continue;
                                    };
                                    let consumers: Vec<_> = uses
                                        .iter()
                                        .enumerate()
                                        .filter_map(|(j, u)| {
                                            u["computed_return"]["children"]
                                                .as_array()?
                                                .contains(&json!(req.0))
                                                .then_some(j)
                                        })
                                        .collect();
                                    writeln!(
                                        body,
                                        "  call {:#x}   conditional memcpy output for {} bytes at post-RSP {:+#x}, {} direct reads",
                                        req.2.site,
                                        width,
                                        offset,
                                        consumers.len()
                                    )?;
                                    projections.push(
                                        json!({"use_index":req.0,"case":outer,"load":id,
                                    "post_call":child.2.site,"post_rsp_offset":offset,
                                    "inner_use":inner,"inner_case":j,"inner_rsp_delta":delta,
                                    "binding":bind,"write_index":k,"op":"memcpy_read_le",
                                    "lanes":bytes,"consumers":consumers,"strict_closure":false}),
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        let writes: Vec<_> = writes.into_iter().map(|w| w.report).collect();
        Ok(
            json!({"schema":"volcanica.library_effects.x64.v1","work":WORK-budget,
        "scope":"Conditional on all linked guards, ordinary returns, the declared Windows x64 memcpy contract and valid nonoverlapping buffers. No runtime target or ABI binding is verified.",
        "writes":writes,"projections":projections}),
        )
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/cross_call_compose_library.rs"]
mod tests;
