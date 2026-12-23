//! Summarize a second, independently lifted check without recursively
//! investigating it. Its unknown call remains opaque. In particular,
//! a saved-register slot is conditional evidence, never forwarded.
use super::*;
use flow::copies::{Copies, Origin};

fn restored(
    f: &Function,
    analysis: &flow::Analysis,
    ev: &Evidence,
    loc: Location,
    load: &Definition,
) -> Option<Json> {
    if load.ty != Type::I64
        || !matches!(
            load.op,
            Op::Load {
                range: RangeTag::ProgramVisible,
                ..
            }
        )
    {
        return None;
    }
    let offset = *ev.slots.get(&load.value)?;
    let end = offset.checked_add(8)?;
    if end > 0 {
        return None;
    }
    let g = &analysis.control;
    let entry = &f.blocks[&g.entry];
    let original = *entry.params.get(&loc)?;
    let base = *entry.params.get(&Location::Rsp)?;
    if !g.incoming[&g.entry].is_empty() {
        return None;
    }
    let mut saved = None;
    for (&at, b) in &f.blocks {
        for d in &b.definitions {
            match d.op {
                Op::LFence | atomic_access!() => return None,
                Op::Store { source, .. } => {
                    let start = *ev.slots.get(&d.value)?;
                    if start >= end || start.checked_add(i64::from(d.ty.bits() / 8))? <= offset {
                        continue;
                    }
                    if at != g.entry
                        || d.ty != Type::I64
                        || source != original
                        || offset != start
                        || saved.is_some()
                    {
                        return None;
                    }
                    saved = Some(d.rva);
                }
                _ => {}
            }
        }
        if let Exit::Call { .. } = &b.exit {
            let call = g.calls.get(&at)?;
            if !call.summarized()
                || !call.cycles.is_empty()
                || (offset..end).any(|o| {
                    call.cuts(memory_flow::Address {
                        base: Some(base),
                        offset: o as u64,
                    })
                    .is_some()
                })
            {
                return None;
            }
        }
    }
    Some(
        json!({"save":addr(saved?),"reload":addr(load.rva),"entry_rsp_offset":offset,
        "requires":"Normal stack restoration and an intact saved slot across the unresolved call."}),
    )
}

pub(super) fn inner(a: &Analyzer<'_>, g: &Graph, ret: u32, budget: &mut usize) -> Option<Json> {
    if g.range.end_rva - g.range.begin_rva > 100_000 {
        return None;
    }
    let f = lift::analysis_root(a, g).ok()?;
    *budget = budget.checked_sub(f.value_count())?;
    let (analysis, ev) = flow::Analysis::build(&f);
    let graph = &analysis.control;
    if graph.nesting_limited {
        return None;
    }
    let mut open = f.blocks.iter().filter_map(|(&at, b)| match &b.exit {
        Exit::UnknownTarget { site } => Some((at, site)),
        _ => None,
    });
    let (at, site) = open.next()?;
    if open.next().is_some()
        || site.frontier.transfer != Transfer::IndirectCall
        || site.condition.is_some()
        || graph.innermost(at).is_some()
    {
        return None;
    }
    let next = site.continuation.as_ref()?.rva;
    let &[edge] = graph.incoming[&next].as_slice() else {
        return None;
    };
    if graph.edges[edge].from != at || next == graph.entry {
        return None;
    }
    let out = &f.blocks[&next];
    let Exit::Return { outputs } = &out.exit else {
        return None;
    };
    if out.exit_rva != ret {
        return None;
    }
    let mut copies = Copies::new(&f, graph, &analysis.memory);
    let mut report = json!({"site":addr(site.frontier.site_rva),"target_verified":false});
    if let Some(&arg) = site.inputs.get(&Location::Rcx)
        && let Some(p) = copies.prove(arg, 0, 64)
        && let Origin::Entry { location } = p.origin
        && p.offset == 0
    {
        report["rcx_from_entry"] = json!(location);
    }
    if let Some(&result) = outputs.get(&Location::Rax)
        && let Some(p) = copies.prove(result, 0, 64)
        && p.origin
            == (Origin::AfterCall {
                site: site.frontier.site_rva,
                location: Location::Rax,
            })
        && p.offset == 0
    {
        report["returns_inner_rax"] = json!(true);
    }
    let mut saves = BTreeMap::new();
    for &loc in &[
        Location::Rbx,
        Location::Rbp,
        Location::Rsi,
        Location::Rdi,
        Location::R12,
        Location::R13,
        Location::R14,
        Location::R15,
    ] {
        if let Some(&v) = outputs.get(&loc)
            && let Some(load) = out.definitions.iter().find(|d| d.value == v)
            && let Some(proof) = restored(&f, &analysis, &ev, loc, load)
        {
            saves.insert(loc, proof);
        }
    }
    report["conditional_restores"] = json!(saves);
    Some(report)
}
