//! Identify static writers on the two incoming edges of a natural loop.
//! An edge partition describes neither a trip count nor a forwarded value.
use super::*;
use flow::{Boundary, ByteDef};

#[cfg(test)]
#[path = "../../../../tests/unit/ir/survey_loop_sources.rs"]
mod tests;

// Walk one byte to its first join or terminal definition. Do not use
// BytePhi::unique, which can hide a recursive dependency. Check both
// incoming arms before returning a join. A closed call must also have
// passed memory SSA's address-specific check for the requested byte.
fn chain(
    memory: &flow::MemorySsa,
    control: &flow::Control,
    mut source: ByteDef,
    budget: &mut usize,
) -> Option<ByteDef> {
    for _ in 0..256 {
        *budget = budget.checked_sub(1)?;
        let ByteDef::Phi { version } = source else {
            return Some(source);
        };
        let p = memory.phis.get(version)?;
        let incoming = control.incoming.get(&p.block)?;
        if p.external
            || p.block == control.entry
            || !matches!(incoming.len(), 1 | 2)
            || incoming.len() != p.inputs.len()
        {
            return None;
        }
        for (&id, arm) in incoming.iter().zip(&p.inputs) {
            let edge = control.edges.get(id)?;
            if arm.edge != id || edge.to != p.block {
                return None;
            }
            match edge.boundary {
                Some(Boundary::UnknownCall) => return None,
                Some(Boundary::Call) => {
                    let call = control.calls.get(&edge.from)?;
                    if !matches!(arm.source, ByteDef::Store { .. } | ByteDef::Phi { .. })
                        || !call.summarized()
                        || !call.cycles.is_empty()
                        || call.memory_barrier.is_some()
                    {
                        return None;
                    }
                }
                None => {}
            }
            if let ByteDef::Phi { version } = arm.source
                && memory.phis.get(version)?.block != edge.from
            {
                return None;
            }
        }
        let [only] = p.inputs.as_slice() else {
            return Some(source);
        };
        if control.edges[only.edge].back_edge {
            return None;
        }
        source = only.source;
    }
    None
}

pub(super) fn describe(
    memory: &flow::MemorySsa,
    control: &flow::Control,
    copies: &Copies<'_>,
    load: Value,
    budget: &mut usize,
) -> Option<Json> {
    let lanes = memory.loads.get(&load)?;
    let d = copies.definition(load)?;
    if !matches!(
        d.op,
        Op::Load {
            range: RangeTag::ProgramVisible,
            ..
        }
    ) || !matches!(lanes.len(), 1 | 2 | 4 | 8)
        || lanes.len() != usize::from(d.ty.bits() / 8)
    {
        return None;
    }
    let mut split = None;
    let mut initial_sites = BTreeSet::new();
    let mut carried_sites = BTreeSet::new();
    for (i, &lane) in lanes.iter().enumerate() {
        let ByteDef::Phi { version } = chain(memory, control, lane, budget)? else {
            return None;
        };
        let p = &memory.phis[version];
        let [a, b] = p.inputs.as_slice() else {
            return None;
        };
        // Control::regions marks only edges to the unique header of
        // a natural loop from a predecessor inside that region.
        let (initial, carried) = match (
            control.edges[a.edge].back_edge,
            control.edges[b.edge].back_edge,
        ) {
            (false, true) => (a, b),
            (true, false) => (b, a),
            _ => return None,
        };
        // Demand the same two edges and one contiguous word in header
        // coordinates. Do not join independently selected byte paths.
        let key = (
            p.block,
            initial.edge,
            carried.edge,
            p.base,
            p.offset.wrapping_sub(i as i64),
        );
        if *split.get_or_insert(key) != key {
            return None;
        }
        for (arm, sites) in [(initial, &mut initial_sites), (carried, &mut carried_sites)] {
            let ByteDef::Store { store, offset } = chain(memory, control, arm.source, budget)?
            else {
                return None;
            };
            let writer = copies.definition(store)?;
            if !matches!(
                writer.op,
                Op::Store {
                    range: RangeTag::ProgramVisible,
                    ..
                }
            ) || offset >= writer.ty.bits() / 8
            {
                return None;
            }
            sites.insert(writer.rva);
        }
    }
    let (header, initial_edge, back_edge, _, _) = split?;
    Some(
        json!({"header":header,"initial_edge":initial_edge,"back_edge":back_edge,
        "bytes":lanes.len(),"initial_sites":initial_sites,"carried_sites":carried_sites,
        "scope":"Possible last writes across all bytes on each incoming edge. No claim about edge feasibility, iteration count or loaded value."}),
    )
}
