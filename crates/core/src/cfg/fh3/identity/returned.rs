//! A neighboring funclet can materialize a resume address in executable
//! code. This supplies a decode boundary only. No catch table, invocation
//! or runtime transfer is assumed.
use super::*;
use x64::Operand::{Immediate, Memory, Register};

fn stack_op(d: &Decoded, op: &str) -> Option<u64> {
    let [
        Register {
            name: "rsp",
            bits: 64,
        },
        Immediate { raw, .. },
    ] = d.operands.as_slice()
    else {
        return None;
    };
    (d.mnemonic == op
        && d.modifier.is_none()
        && (32..=65536).contains(raw)
        && raw.is_multiple_of(16))
    .then_some(*raw)
}

fn returns_address(g: &Graph, target: u32, stack: u64) -> Option<()> {
    let [push, sub, frame, ..] = g.blocks.first()?.instructions.as_slice() else {
        return None;
    };
    let rbp = Register {
        name: "rbp",
        bits: 64,
    };
    let size = stack_op(&sub.instruction, "sub")?;
    if size + 8 != stack
        || push.instruction.mnemonic != "push"
        || push.instruction.operands != [rbp]
        || frame.instruction.mnemonic != "lea"
        || !matches!(frame.instruction.operands.as_slice(),
        [dst,Memory{base:Some("rdx"),index:None,segment:None,address_bits:64,..}] if *dst==rbp)
    {
        return None;
    }
    let [body @ .., add, pop, ret] = g.blocks.last()?.instructions.as_slice() else {
        return None;
    };
    if stack_op(&add.instruction, "add")? != size
        || pop.instruction.mnemonic != "pop"
        || pop.instruction.operands != [rbp]
        || ret.instruction.mnemonic != "ret"
        || !ret.instruction.operands.is_empty()
    {
        return None;
    }
    for l in body.iter().rev().take(8) {
        let d = &l.instruction;
        if d.modifier.is_some() {
            return None;
        }
        match (d.mnemonic, d.operands.as_slice()) {
            (
                "mov",
                [
                    Register {
                        name: "rbx" | "rsi" | "rdi" | "r12" | "r13" | "r14" | "r15",
                        bits: 64,
                    },
                    Memory {
                        base: Some("rsp"),
                        index: None,
                        segment: None,
                        address_bits: 64,
                        bits: 64,
                        displacement,
                        ..
                    },
                ],
            ) if u64::try_from(*displacement).ok()? + 8 <= size => (),
            (
                "lea",
                [
                    Register {
                        name: "rax",
                        bits: 64,
                    },
                    Memory {
                        base: Some("rip"),
                        index: None,
                        segment: None,
                        address_bits: 64,
                        displacement,
                        ..
                    },
                ],
            ) => {
                return (l
                    .rva
                    .checked_add(d.len.into())?
                    .checked_add_signed(*displacement)?
                    == target)
                    .then_some(());
            }
            _ => return None,
        }
    }
    None
}

impl Analyzer<'_> {
    pub(super) fn returned_entry(&self, id: &Fh3SourceIdentity<'_>, target: u32) -> Option<()> {
        let mut next = id.row.end_rva;
        for _ in 0..4 {
            let f = self.map.lookup(next)?;
            if f.range.begin_rva != next || f.range.end_rva - next > 512 {
                return None;
            }
            let evidence = self.fh3_source_identity(f.range).ok()?;
            // Compare the immutable handler trailers, never the mutable maps.
            if evidence.info != id.info || evidence.root != f.range {
                return None;
            }
            let u = f.unwind.as_ref()?;
            next = f.range.end_rva;
            if u.frame_register.is_some() {
                continue;
            }
            let graph =
                self.walk_from(f.range.into(), Origin::Runtime, None, &BTreeSet::new(), 512);
            if graph.issues.is_empty()
                && graph.unvisited.iter().all(|s| {
                    s.end_rva == next
                        && next - s.begin_rva <= 15
                        && self.pe.code(s.begin_rva, next).is_ok_and(canonical_nops)
                })
                && returns_address(&graph, target, u.stack_bytes).is_some()
            {
                return Some(());
            }
        }
        None
    }
}
