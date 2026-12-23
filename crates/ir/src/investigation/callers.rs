//! A Windows ABI does not promise status flags across a call. Look for
//! an explicit consumer in the actual caller, never infer one from the ABI.
use super::*;
#[path = "callers_check.rs"]
mod check;
use crate::{
    cfg::{self, EdgeKind, Resolution},
    x64::{Flow, Operand},
};

fn block(g: &Graph, at: u32) -> Option<&cfg::Block> {
    g.blocks
        .binary_search_by_key(&at, |b| b.begin_rva)
        .ok()
        .map(|i| &g.blocks[i])
}
fn local(b: &cfg::Block, k: EdgeKind) -> Option<u32> {
    u32::try_from(
        b.edges
            .iter()
            .find(|e| e.kind == k && e.resolution == Resolution::Block)?
            .target_rva?,
    )
    .ok()
}
fn single(b: &cfg::Block) -> Option<&crate::x64::Decoded> {
    let [x] = b.instructions.as_slice() else {
        return None;
    };
    x.instruction.modifier.is_none().then_some(&x.instruction)
}

// Only a direct, typed load of argument one followed by a jump to the
// declared import slot. The import label says nothing about the live IAT.
fn import_use(a: &Analyzer<'_>, at: u32, ret: &Json, between: &[String]) -> Option<Json> {
    let g = a.fragment(at).ok()?;
    let [load, jump] = g.blocks[0].instructions.as_slice() else {
        return None;
    };
    let i = &load.instruction;
    if i.mnemonic != "mov" || i.modifier.is_some() || jump.instruction.modifier.is_some() {
        return None;
    }
    let [
        Operand::Register {
            name: "rcx",
            bits: 64,
        },
        Operand::Memory {
            base: Some(reg),
            bits: 64,
            index: None,
            segment: None,
            address_bits: 64,
            displacement: 0,
            ..
        },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    if !ret["registers"].as_array()?.iter().any(|v| v == reg)
        || ret["zero_test"]["rva"] != ret["address"]
        || ret["zero_test"]["bits"] != 64
    {
        return None;
    }
    let thunk = u32::try_from(jump.instruction.direct_target()?).ok()?;
    // Gap discovery can now cover both the argument load and its local
    // import thunk. Never create a speculative entry inside that owner.
    let t;
    let tail = if a
        .discovery()
        .ok()?
        .lookup(thunk)
        .is_some_and(|c| c.range.begin_rva == at && thunk != at)
    {
        t = a.at(at).ok()?;
        if !t.issues.is_empty() || local(block(&t, at)?, EdgeKind::Jump)? != thunk {
            return None;
        }
        block(&t, thunk)?
    } else {
        t = a.fragment(thunk).ok()?;
        t.blocks.first()?
    };
    let exit = single(tail)?;
    if exit.flow != Flow::Jump
        || !matches!(
            exit.operands.as_slice(),
            [Operand::Memory {
                base: Some("rip"),
                bits: 64,
                segment: None,
                index: None,
                address_bits: 64,
                ..
            }]
        )
    {
        return None;
    }
    let [edge] = tail.edges.as_slice() else {
        return None;
    };
    let slot = edge.slot_rva?;
    let label = a.imports().get(&slot)?;
    Some(
        json!({"instruction":i.to_string(),"read":addr(load.rva),"via_register":reg,"jump":addr(jump.rva),
        "thunk":addr(thunk),"slot":addr(slot),"import":label,"target_verified":false,
        "argument":"rcx","address_if_register_preserved":ret["address"],"intervening_calls":between,
        "scope":"The helper reloads the value at this point. Intervening calls must preserve the address register to identify the same slot. The contents can change."}),
    )
}

// Recognize a boolean check returned in ZF from the low byte of RAX.
// Require a unique ordinary RET and the actual flag producer in that
// block, allowing only stack restoration that leaves RAX and ZF intact.
fn low_byte_check(a: &Analyzer<'_>, at: u32, budget: &mut usize) -> Option<Json> {
    let f = a.map().lookup(at)?;
    if f.range.begin_rva != at {
        return None;
    }
    *budget = budget.checked_sub((f.range.end_rva - at) as usize)?;
    let g = a.at(at).ok()?;
    if !g.issues.is_empty() {
        return None;
    }
    let mut returns = g.blocks.iter().filter(|b| {
        b.instructions
            .last()
            .is_some_and(|x| x.instruction.flow == Flow::Return)
    });
    let (ret, body) = returns.next()?.instructions.split_last()?;
    if returns.next().is_some() || !ret.instruction.operands.is_empty() {
        return None;
    }
    for loc in body.iter().rev() {
        let i = &loc.instruction;
        if i.modifier.is_some() {
            return None;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            ("nop", _) | ("lea", [Operand::Register { name: "rsp", .. }, _]) => continue,
            ("pop", [Operand::Register { name: n, bits: 64 }]) if *n != "rax" && *n != "rsp" => {
                continue;
            }
            (
                "test",
                [
                    Operand::Register {
                        name: "al",
                        bits: 8,
                    },
                    Operand::Register {
                        name: "al",
                        bits: 8,
                    },
                ],
            ) => {
                let mut test =
                    json!({"site":addr(loc.rva),"return":addr(ret.rva),"zf_when":"low8(rax) == 0"});
                if let Some(inner) = check::inner(a, &g, ret.rva, budget) {
                    test["inner_call"] = inner;
                }
                return Some(test);
            }
            _ => return None,
        }
    }
    None
}

fn trace(
    a: &Analyzer<'_>,
    g: &Graph,
    site: u32,
    entry: u32,
    ret: &Json,
    budget: &mut usize,
) -> Option<Json> {
    let origin = g.blocks.iter().find(|b| {
        b.edges.iter().any(|e| {
            e.kind == EdgeKind::Call && e.from_rva == site && e.target_rva == Some(i64::from(entry))
        })
    })?;
    let branch = local(origin, EdgeKind::Continuation)?;
    let gate = block(g, branch)?;
    let condition = single(gate)?;
    if condition.flow != Flow::Conditional {
        return None;
    }
    let taken = local(gate, EdgeKind::Taken)?;
    let fall = local(gate, EdgeKind::Fallthrough)?;
    let (zero, nonzero) = match condition.mnemonic {
        "je" => (taken, fall),
        "jne" => (fall, taken),
        _ => return None,
    };
    let mut out = json!({"caller":addr(g.range.begin_rva),"call":addr(site),"branch":addr(branch),
        "instruction":condition.to_string(),"condition":"returned_zf",
        "if_zero":addr(zero),"if_nonzero":addr(nonzero),"read":ret["zero_test"]});
    // Describe the nonzero arm only when all intermediate branches
    // reconverge at the same block and all transitions are explicit.
    let mut steps = vec![];
    let mut at = nonzero;
    let mut calls = vec![];
    let mut last = None;
    let mut seen = BTreeSet::new();
    while at != zero && steps.len() < 8 && seen.insert(at) {
        let Some(b) = block(g, at) else { break };
        let Some(i) = single(b) else { break };
        if i.flow == Flow::Call {
            let Some(to) = i.direct_target().and_then(|x| u32::try_from(x).ok()) else {
                break;
            };
            let Some(next) = local(b, EdgeKind::Continuation) else {
                break;
            };
            let mut step = json!({"site":addr(at),"kind":"call","entry":addr(to)});
            if let Some(import) = import_use(a, to, ret, &calls) {
                step["import_use"] = import;
            }
            steps.push(step);
            last = Some(to);
            calls.push(addr(at));
            at = next;
        } else if i.flow == Flow::Conditional
            && i.mnemonic == "je"
            && local(b, EdgeKind::Taken) == Some(zero)
        {
            let Some(next) = local(b, EdgeKind::Fallthrough) else {
                break;
            };
            let mut step = json!({"site":addr(at),"kind":"skip_if_zf","target":addr(zero)});
            if let Some(check) = last
                .take()
                .and_then(|target| low_byte_check(a, target, budget))
            {
                step["producer"] = check;
            }
            steps.push(step);
            at = next;
        } else {
            break;
        }
    }
    if at == zero && !steps.is_empty() {
        out["nonzero_path"] = Json::Array(steps);
    }
    Some(out)
}

pub(super) fn uses(a: &Analyzer<'_>, entry: u32, ret: &Json) -> Json {
    let Ok(index) = a.discovery() else {
        return Json::Null;
    };
    let mut sites = vec![];
    let mut budget = 1_000_000usize;
    let mut seen = 0;
    let mut limited = index.callers_limited();
    for (owner, site) in index.callers(entry) {
        if seen == 16 {
            limited = true;
            break;
        }
        seen += 1;
        let Some(f) = a.map().lookup(owner) else {
            continue;
        };
        let Some(left) = budget.checked_sub((f.range.end_rva - owner) as usize) else {
            limited = true;
            break;
        };
        budget = left;
        if let Ok(g) = a.at(owner)
            && g.issues.is_empty()
            && let Some(row) = trace(a, &g, site, entry, ret, &mut budget)
        {
            sites.push(row)
        }
    }
    json!({"direct_sites_examined":seen,"limited":limited,"branches":sites,
        "scope":"Ordinary direct calls from recorded functions. Conditions apply to this return path only. No import or runtime destination verified."})
}
