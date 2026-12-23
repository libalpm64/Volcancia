//! An ordered, complete source plan for one load. Stack displacements and
//! the memory SSA fixed point's static writer hints are not visit proofs.
use crate::ir::{
    Value,
    flow::{self, Boundary, ByteDef, Stop},
};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[cfg(test)]
#[path = "../../../../tests/unit/ir/survey_spill.rs"]
mod tests;

/// Pieces are in increasing load-byte order. `byte` is the first byte
/// of this piece in the source store, counting from its low end.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub(super) struct Piece {
    pub store: Value,
    pub byte: u8,
    pub len: u8,
}

fn charge(budget: &mut usize, cost: usize) -> Result<(), &'static str> {
    if cost > *budget {
        *budget = 0;
        return Err("work_limit");
    }
    *budget -= cost;
    Ok(())
}

fn barrier(reason: Stop) -> &'static str {
    match reason {
        Stop::PossibleAlias => "possible_alias",
        Stop::Atomic => "atomic",
        Stop::Fence => "fence",
        Stop::Call => "call",
        Stop::CallWrite => "call_write",
        Stop::UnknownCall => "unknown_call",
        Stop::LocalAddress => "local_address",
        Stop::WorkLimit => "memory_ssa_limit",
    }
}

// A version can be shared by several arms of a diamond. Deduplicate the
// traversal per lane, then check block dependencies for single-visit proofs.
// This also catches a cycle through distinct versions in a multi-entry loop
// with no marked natural back edge.
#[derive(Default)]
struct Dependencies {
    blocks: BTreeSet<u32>,
    uses: BTreeMap<u32, usize>,
}

impl Dependencies {
    fn writer(
        &mut self,
        memory: &flow::MemorySsa,
        control: &flow::Control,
        lane: ByteDef,
        budget: &mut usize,
        invariant: bool,
    ) -> Result<(Value, u8), &'static str> {
        let mut todo = vec![lane];
        let mut seen = BTreeSet::new();
        let mut writer = None;
        while let Some(source) = todo.pop() {
            let version = match source {
                ByteDef::Store { store, offset } => {
                    if offset >= 8 {
                        return Err("invalid_store_offset");
                    }
                    if writer.is_some_and(|prior| prior != (store, offset)) {
                        return Err("ambiguous_writer");
                    }
                    writer = Some((store, offset));
                    continue;
                }
                ByteDef::Entry => return Err("entry_memory"),
                ByteDef::Unknown { reason, .. } => return Err(barrier(reason)),
                ByteDef::OffsetCycle { .. } => return Err("offset_cycle"),
                ByteDef::Phi { version } => version,
            };
            if !seen.insert(version) {
                continue;
            }
            let phi = memory.phis.get(version).ok_or("missing_phi")?;
            if phi.external || phi.block == control.entry {
                return Err("entry_memory");
            }
            let incoming = control.incoming.get(&phi.block).ok_or("missing_block")?;
            if phi.inputs.is_empty() || incoming.len() != phi.inputs.len() {
                return Err("incomplete_phi");
            }
            charge(budget, incoming.len())?;
            let first = !invariant && self.blocks.insert(phi.block);
            for (arm, &id) in phi.inputs.iter().zip(incoming) {
                let edge = control.edges.get(id).ok_or("missing_edge")?;
                if arm.edge != id || edge.to != phi.block {
                    return Err("incomplete_phi");
                }
                if edge.back_edge && !invariant {
                    return Err("back_edge");
                }
                match edge.boundary {
                    Some(Boundary::UnknownCall) => return Err("unknown_call"),
                    Some(Boundary::Call) => {
                        let call = control.calls.get(&edge.from).ok_or("missing_summary")?;
                        if !call.summarized() || !call.cycles.is_empty() {
                            return Err("unmodeled_call");
                        }
                        if let Some((reason, _)) = call.memory_barrier {
                            return Err(barrier(reason));
                        }
                    }
                    None => {}
                }
                if let ByteDef::Phi { version } = arm.source
                    && memory.phis.get(version).map(|p| p.block) != Some(edge.from)
                {
                    return Err("mismatched_phi");
                }
                if first {
                    *self.uses.entry(edge.from).or_default() += 1;
                }
                todo.push(arm.source);
            }
        }
        writer.ok_or("ungrounded_cycle")
    }

    fn check_cycles(
        mut self,
        control: &flow::Control,
        budget: &mut usize,
    ) -> Result<(), &'static str> {
        let mut ready: Vec<_> = self
            .blocks
            .iter()
            .copied()
            .filter(|b| !self.uses.contains_key(b))
            .collect();
        while let Some(block) = ready.pop() {
            self.blocks.remove(&block);
            let incoming = &control.incoming[&block];
            charge(budget, incoming.len())?;
            for &id in incoming {
                let from = control.edges[id].from;
                let count = self.uses.get_mut(&from).ok_or("missing_edge")?;
                *count -= 1;
                if *count == 0 && self.blocks.contains(&from) {
                    ready.push(from);
                }
            }
        }
        if !self.blocks.is_empty() {
            return Err("memory_cycle");
        }
        Ok(())
    }
}

pub(super) fn plan(
    memory: &flow::MemorySsa,
    control: &flow::Control,
    load: Value,
    budget: &mut usize,
) -> std::result::Result<Vec<Piece>, &'static str> {
    collect(memory, control, load, budget, None)
}

/// A loop can pass a byte around unchanged. A repeated phi is then an
/// induction hypothesis, never the seed. The complete closure must still
/// contain one agreed writer and no external or unknown input. The caller
/// proves that each such writer executes at most once in this function.
pub(super) fn invariant(
    memory: &flow::MemorySsa,
    control: &flow::Control,
    load: Value,
    budget: &mut usize,
    once: impl Fn(Value) -> bool,
) -> std::result::Result<Vec<Piece>, &'static str> {
    collect(memory, control, load, budget, Some(&once))
}

fn collect(
    memory: &flow::MemorySsa,
    control: &flow::Control,
    load: Value,
    budget: &mut usize,
    once: Option<&dyn Fn(Value) -> bool>,
) -> Result<Vec<Piece>, &'static str> {
    let lanes = memory.loads.get(&load).ok_or("missing_load")?;
    if !matches!(lanes.len(), 1 | 2 | 4 | 8) {
        return Err("invalid_load_width");
    }
    charge(budget, lanes.len())?;
    let mut dependencies = Dependencies::default();
    let mut pieces: Vec<Piece> = Vec::new();
    for &lane in lanes {
        let (store, byte) = dependencies.writer(memory, control, lane, budget, once.is_some())?;
        // At most eight distinct stores. Check membership in the loop
        // forest just once for each, even for a fragmented source.
        if let Some(once) = once
            && !pieces.iter().any(|p| p.store == store)
            && !once(store)
        {
            return Err("repeating_store");
        }
        if let Some(last) = pieces.last_mut()
            && last.store == store
            && last.byte + last.len == byte
        {
            last.len += 1;
        } else {
            pieces.push(Piece {
                store,
                byte,
                len: 1,
            });
        }
    }
    if once.is_none() {
        dependencies.check_cycles(control, budget)?;
    }
    Ok(pieces)
}
