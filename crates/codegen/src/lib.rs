//! Offline identity-SSA and independent scalar code generation.
//! No loader, fixup application, executable mappings, or PE edits.
/// Match an unindexed, unsegmented 64-bit effective address.
/// Arguments are the base register name, byte displacement and data width.
/// This describes shape only. The caller still checks ownership and bounds.
macro_rules! base_mem {
    ($base:pat, $disp:pat, $bits:pat) => {
        volcanica_x64::Operand::Memory {
            address_bits: 64,
            segment: None,
            index: None,
            base: Some($base),
            displacement: $disp,
            bits: $bits,
            scale: _,
        }
    };
}

#[cfg(test)]
#[path = "../../../tests/unit/codegen/fixtures.rs"]
mod fixtures;

mod allocate;
mod anchored;
pub mod compact;
pub mod framed;
pub mod scalar;
pub mod structural;
pub use anchored::{SourceSlot, source_layout, source_layout_with_allocation};
mod layout;
mod select;

use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use volcanica_core::cfg::Analyzer;
use volcanica_ir::{
    Exit, FindingKind, Function, Location, Op, TargetExpr, UnknownTarget, lift_at, lowering,
};
use volcanica_x64::{Decoded, Flow, Operand};

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Reference {
    Local { block_rva: u32 },
    Image { rva: i64 },
    Import { slot_rva: u32, symbol: String },
    Symbol { name: String, addend: i64 },
    Guard { source_rva: u32 },
}

#[derive(Debug, Serialize)]
pub struct Fixup {
    pub offset: u32,
    pub bits: u8,
    pub relative_to_end: u32,
    pub target: Reference,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Boundary {
    /// No control-transfer instruction exists at the end of the range.
    /// Require a harness stop at the exclusive end PC, before fetching.
    EndOfFragment {
        site: Box<UnknownTarget>,
    },
    Frontier {
        site: Box<UnknownTarget>,
    },
    Trap {
        mnemonic: &'static str,
        vector: Option<u8>,
    },
    /// Stop before DIV. A mask-aware harness owns the two unknown projections.
    DivideError {
        width: u16,
        resume_offset: u32,
    },
}

#[derive(Debug, Serialize)]
pub struct Instruction {
    pub offset: u32,
    pub sources: Vec<u32>,
    pub decoded: Decoded,
}

#[derive(Default, Debug, Serialize)]
pub struct Allocation {
    pub peak_gpr: usize,
    pub peak_xmm: usize,
    pub home_assignments: usize,
    pub coalesced_copies: usize,
    pub checked_calls: usize,
    pub frame_pointer: bool,
    pub inherited_stack: i64,
    /// Site to volatile locations that the exact bound callee must preserve.
    pub call_preserves: BTreeMap<u32, Vec<Location>>,
    /// Unresolved paths in these callees must terminate at the harness.
    pub requires_callee_stops: BTreeSet<u32>,
}

#[derive(Debug, Serialize)]
pub struct Fragment {
    pub entry_rva: u32,
    pub original_instructions: usize,
    pub allocation: Allocation,
    pub blocks: BTreeMap<u32, u32>,
    pub instructions: Vec<Instruction>,
    pub bytes: Vec<u8>,
    pub fixups: Vec<Fixup>,
    pub boundaries: BTreeMap<u32, Boundary>,
    /// Before each exit, relative to RSP on entry to this range.
    pub rsp_deltas: BTreeMap<u32, i64>,
}

#[derive(Debug)]
pub enum Outcome {
    SpillRisk,
    Excluded(BTreeSet<FindingKind>),
    WouldSpill(String),
    Compiled(Box<Fragment>),
}

struct Selected {
    sources: Vec<u32>,
    inst: Decoded,
    reference: Option<Reference>,
    boundary: Option<Boundary>,
}
impl Selected {
    fn new(rva: u32, inst: Decoded) -> Self {
        Self {
            sources: vec![rva],
            inst,
            reference: None,
            boundary: None,
        }
    }
}

fn instruction(mnemonic: &'static str, flow: Flow, operands: Vec<Operand>) -> Decoded {
    Decoded {
        len: 0,
        modifier: None,
        mnemonic,
        flow,
        operands,
    }
}

fn relative(bits: u8) -> Operand {
    Operand::Relative {
        displacement: 0,
        encoded_bits: bits,
        target_rva: 0,
    }
}

impl Fragment {
    /// A terminal fallthrough has no guest transfer instruction. The marker
    /// must name the *exclusive* PC of a bounded harness fragment. A caller
    /// with no stop-before-fetch facility cannot consume such a fragment.
    pub fn check_end_boundary(&self, stop_before_fetch: Option<u32>) -> Result<()> {
        for (&offset, b) in &self.boundaries {
            if matches!(b, Boundary::EndOfFragment { .. }) {
                ensure!(
                    offset as usize == self.bytes.len() && stop_before_fetch == Some(offset),
                    "unbound terminal PC marker at offset {offset:#x}"
                );
            }
        }
        Ok(())
    }
}

/// Lift an entry and compile only its own frame, leaving callees as references.
/// The source graph supplies instruction shapes, never a fallback byte stream.
pub fn compile(a: &Analyzer<'_>, entry: u32) -> Result<Outcome> {
    let f = lift_at(a, entry)?;
    if f.register_pressure()?.summary.would_require_spill {
        return Ok(Outcome::SpillRisk);
    }
    let excluded: BTreeSet<_> = f
        .finding_counts()
        .into_keys()
        .filter(|k| *k != FindingKind::Trap)
        .collect();
    if !excluded.is_empty() {
        return Ok(Outcome::Excluded(excluded));
    }
    let graph = lowering::graph_for_lift(a, f.range.begin_rva)?;
    let mut allocation = Allocation {
        inherited_stack: allocate::inherited_stack(a, f.range.begin_rva)?,
        frame_pointer: a
            .map()
            .lookup(entry)
            .and_then(|x| x.unwind.as_ref())
            .is_some_and(|u| u.frame_register == Some(5)),
        ..Allocation::default()
    };
    let mut blocks = BTreeMap::new();
    let mut original = 0;
    for (&rva, b) in &f.blocks {
        let src = graph
            .blocks
            .iter()
            .find(|s| s.begin_rva == rva)
            .context("missing block provenance")?;
        original += src.instructions.len();
        allocation.frame_pointer |= src.instructions.iter().any(|loc| {
            loc.instruction.mnemonic == "mov"
                && matches!(
                    loc.instruction.operands.as_slice(),
                    [
                        Operand::Register { name: "rbp", .. },
                        Operand::Register { name: "rsp", .. }
                    ]
                )
        });
        let (tiles, exit) =
            select::cover(a, b, src).with_context(|| format!("selection at {rva:#x}"))?;
        let mut selected = match allocate::assign(b, tiles, &mut allocation, 14, 16) {
            Ok(v) => v,
            Err(e) if e.is::<allocate::Spill>() => {
                return Ok(Outcome::WouldSpill(format!("{e:#}")));
            }
            Err(e) => return Err(e.context(format!("allocation at {rva:#x}"))),
        };
        selected.extend(exit);
        allocate::verify_stack_sequence(src, &selected, None)?;
        blocks.insert(rva, selected);
    }
    let rsp_deltas = allocate::stack(&f, &blocks, allocation.inherited_stack, None)?;
    // Only the compact execution harness consumes synthetic divide boundaries.
    // Independent native fragments must retain the original faulting instruction.
    layout::guard_divisions(&mut blocks)?;
    let fragment = layout::emit(&f, blocks, original, allocation, rsp_deltas)?;
    ensure!(
        fragment.instructions.len() <= original,
        "instruction-count regression {} -> {}",
        original,
        fragment.instructions.len()
    );
    Ok(Outcome::Compiled(Box::new(fragment)))
}
