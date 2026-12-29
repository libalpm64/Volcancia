//! Structural consumers of the CFG image-relative register analysis.
use super::*;
use Value::*;
use volcanica_core::cfg::Block;
pub(super) use volcanica_core::cfg::image_facts::{Cases, Value};
use volcanica_core::cfg::image_facts::{State, entry_step, propagate, transfer};
pub(super) fn incoming(
    g: &Graph,
    cases: &Cases,
    detached: &BTreeSet<u32>,
) -> Option<BTreeMap<u32, State>> {
    propagate(g, cases, detached, false)
}

// The primary graph has no hypothetical table successors. Keep base
// addresses through operations whose entire write set excludes GPRs.
pub(super) fn entry_state(g: &Graph) -> Option<BTreeMap<u32, State>> {
    propagate(g, &Cases::new(), &BTreeSet::new(), true)
}
// All row entries in this walk must be internal. Start only at the
// primary, and intersect facts again on every new case edge.
pub(super) fn joined_states(g: &Graph, cases: &Cases) -> Option<BTreeMap<u32, State>> {
    propagate(g, cases, &BTreeSet::new(), true)
}
pub(crate) fn image_base_before(g: &Graph, b: &Block, pc: u32, r: usize) -> Option<u32> {
    if g.blocks.len() > 4096
        || g.edges()
            .any(|e| e.kind != EdgeKind::Call && e.resolution == Resolution::Indirect)
    {
        return None;
    }
    let mut state = *entry_state(g)?.get(&b.begin_rva)?;
    for l in &b.instructions {
        if l.rva == pc {
            return match state[r] {
                Some(Base(rva)) => Some(rva),
                _ => None,
            };
        }
        entry_step(&mut state, l);
    }
    None
}

pub(super) fn table(b: &Block, state: State) -> Option<u32> {
    consumer(b, state, false)
}
pub(super) fn consumer(b: &Block, mut state: State, entry: bool) -> Option<u32> {
    let (jump, prior) = b.instructions.split_last()?;
    let [Operand::Register { name, bits: 64 }] = jump.instruction.operands.as_slice() else {
        return None;
    };
    if jump.instruction.mnemonic != "jmp" || jump.instruction.modifier.is_some() {
        return None;
    }
    for l in prior {
        if entry {
            entry_step(&mut state, l)
        } else {
            transfer(&mut state, l)
        }
    }
    match state[integer_view(name, 64)?.0]? {
        Target(table) => Some(table),
        _ => None,
    }
}
