//! Must facts for image-relative addresses. Missing map entries are
//! unreachable, while None in a reached state means an unknown value.
use super::{Analyzer, EdgeKind, Graph, Located, Resolution};
use crate::x64::{Flow, Operand, integer_view};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Value {
    Base(u32),
    /// Small zero-extended literal for a register-to-register range check.
    Limit(u16),
    // The slot index is deliberately unknown. These facts describe the
    // table consumer, never equality of the loaded offsets or targets.
    Offset(u32),
    Target(u32),
}
use Value::*;
pub type State = [Option<Value>; 16];
pub type Cases = BTreeMap<u32, BTreeSet<u32>>;

pub fn transfer(s: &mut State, l: &Located) {
    let i = &l.instruction;
    if i.mnemonic.starts_with("loop") {
        s[1] = None;
    }
    if i.flow == Flow::Call {
        for (r, v) in s.iter_mut().enumerate() {
            if !matches!(r,3|5..=7|12..=15) {
                *v = None
            }
        }
        return;
    }
    if matches!(
        i.flow,
        Flow::Conditional | Flow::Jump | Flow::Return | Flow::Trap
    ) || matches!(
        i.mnemonic,
        "nop" | "endbr64" | "test" | "cmp" | "bt" | "push" | "vzeroupper"
    ) {
        return;
    }
    if i.modifier.is_some() {
        s.fill(None);
        return;
    }
    match i.mnemonic {
        "mul" | "div" | "idiv" | "imul" if i.operands.len() == 1 => {
            s[0] = None;
            s[2] = None;
            return;
        }
        "cdq" | "cqo" | "cwd" => {
            s[2] = None;
            return;
        }
        "cdqe" | "cwde" | "cbw" => {
            s[0] = None;
            return;
        }
        "mov" | "lea" | "movsxd" | "movsx" | "movzx" | "pop" | "add" | "sub" | "adc" | "sbb"
        | "and" | "or" | "xor" | "inc" | "dec" | "neg" | "not" | "shl" | "shr" | "sar" | "rol"
        | "ror" | "imul" | "bswap" | "tzcnt" | "lzcnt" | "bsf" | "bsr" | "popcnt" | "btc"
        | "btr" | "bts" | "pmovmskb" | "movq" | "movd" | "movups" | "movaps" | "movdqa"
        | "movdqu" => {}
        name if name.starts_with("set") || name.starts_with("cmov") => {}
        _ => {
            s.fill(None);
            return;
        }
    }
    let Some(Operand::Register { name, bits }) = i.operands.first() else {
        return;
    };
    let Some((r, _)) = integer_view(name, *bits) else {
        return;
    };
    // Any partial write invalidates the entire pointer.
    s[r] = match (i.mnemonic, *bits, i.operands.get(1)) {
        (
            "lea",
            64,
            Some(Operand::Memory {
                address_bits: 64,
                segment: None,
                index: None,
                base: Some("rip"),
                displacement,
                ..
            }),
        ) => l
            .rva
            .checked_add(i.len.into())
            .and_then(|end| end.checked_add_signed(*displacement))
            .map(Base),
        (
            "movsxd",
            64,
            Some(Operand::Memory {
                base: Some(base),
                index: Some(idx),
                address_bits: 64,
                segment: None,
                scale: 4,
                displacement: 0,
                bits: 32,
            }),
        ) if base != idx && *idx != "rsp" => integer_view(base, 64).and_then(|(n, _)| match s[n] {
            Some(Base(table)) => Some(Offset(table)),
            _ => None,
        }),
        ("add", 64, Some(Operand::Register { name, bits: 64 })) => {
            integer_view(name, 64).and_then(|(src, _)| match (s[r], s[src]) {
                (Some(Base(a)), Some(Offset(b))) | (Some(Offset(a)), Some(Base(b))) if a == b => {
                    Some(Target(a))
                }
                _ => None,
            })
        }
        ("mov", 64, Some(Operand::Register { name, bits: 64 })) => {
            integer_view(name, 64).and_then(|(src, _)| s[src])
        }
        _ => None,
    };
    s[4] = None;
}

pub fn entry_step(s: &mut State, l: &Located) {
    let i = &l.instruction;
    if i.flow == Flow::Next {
        if i.modifier.is_none()
            && i.mnemonic == "mov"
            && let [
                Operand::Register { name, bits: 32 },
                Operand::Immediate {
                    raw,
                    encoded_bits: 32,
                    ..
                },
            ] = i.operands.as_slice()
            && *raw < 16384
            && let Some((r, 0)) = integer_view(name, 32)
            && r != 4
        {
            s[r] = Some(Limit(*raw as u16));
            return;
        }
        if i.is_prefetch() {
            return;
        }
        // A memory CMPXCHG conditionally replaces only the accumulator.
        if i.mnemonic == "cmpxchg"
            && matches!(
                i.operands.as_slice(),
                [Operand::Memory { .. }, Operand::Register { .. }]
            )
        {
            s[0] = None;
            return;
        }
        if i.modifier == Some("lock")
            && matches!(i.operands.first(), Some(Operand::Memory { .. }))
            && matches!(
                i.mnemonic,
                "inc" | "dec" | "and" | "or" | "add" | "sub" | "xor"
            )
        {
            return;
        }
        if i.modifier.is_none()
            && matches!(
                i.mnemonic,
                "movaps"
                    | "movapd"
                    | "movups"
                    | "movupd"
                    | "movdqa"
                    | "movdqu"
                    | "movss"
                    | "movsd"
                    | "movhps"
                    | "movlps"
                    | "addss"
                    | "addsd"
                    | "subss"
                    | "subsd"
                    | "mulss"
                    | "mulsd"
                    | "divss"
                    | "divsd"
                    | "xorps"
                    | "xorpd"
                    | "pxor"
                    | "ucomisd"
                    | "ucomiss"
                    | "paddd"
                    | "paddq"
                    | "pshufd"
                    | "punpcklqdq"
                    | "pcmpeqb"
                    | "pslldq"
                    | "psrldq"
                    | "punpckldq"
                    | "cvtsi2sd"
                    | "cvtsi2ss"
                    | "cvtss2sd"
                    | "cvtsd2ss"
            )
            && matches!(
                i.operands.first(),
                Some(Operand::Register { bits: 128, .. } | Operand::Memory { .. })
            )
        {
            return;
        }
    }
    transfer(s, l)
}
pub fn propagate(
    g: &Graph,
    cases: &Cases,
    detached: &BTreeSet<u32>,
    entry: bool,
) -> Option<BTreeMap<u32, State>> {
    let root = g.range.begin_rva;
    let mut incoming = BTreeMap::from([(root, [None; 16])]);
    let mut queue = VecDeque::from([root]);
    for &pc in detached {
        incoming.insert(pc, [None; 16]);
        queue.push_back(pc);
    }
    let mut budget = 1_000_000usize;
    while let Some(at) = queue.pop_front() {
        let b = &g.blocks[g.blocks.binary_search_by_key(&at, |b| b.begin_rva).ok()?];
        let mut state = incoming[&at];
        budget = budget.checked_sub(b.instructions.len())?;
        for l in &b.instructions {
            if entry {
                entry_step(&mut state, l)
            } else {
                transfer(&mut state, l)
            }
        }
        let local = b
            .edges
            .iter()
            .filter(|e| e.kind != EdgeKind::Call && e.resolution == Resolution::Block)
            .filter_map(|e| u32::try_from(e.target_rva?).ok());
        for dest in local.chain(
            cases
                .get(&b.instructions.last()?.rva)
                .into_iter()
                .flatten()
                .copied(),
        ) {
            budget = budget.checked_sub(1)?;
            if let Some(old) = incoming.get_mut(&dest) {
                let mut changed = false;
                for (v, new) in old.iter_mut().zip(state) {
                    if v.is_some() && *v != new {
                        *v = None;
                        changed = true;
                    }
                }
                if !changed {
                    continue;
                }
            } else {
                incoming.insert(dest, state);
            }
            queue.push_back(dest)
        }
    }
    Some(incoming)
}

impl Analyzer<'_> {
    /// A case inherits facts from its proven edges. A possible independent
    /// entry has unknown registers, even when an internal path reaches it.
    pub fn runtime_image_states(
        &self,
        g: &Graph,
        cases: &Cases,
        roots: &BTreeSet<u32>,
    ) -> Option<BTreeMap<u32, State>> {
        let mut detached = roots.clone();
        for b in &g.blocks {
            let after = b.begin_rva.checked_add(1)?;
            if after < b.end_rva && self.referenced_span(after, b.end_rva).ok()? {
                return None;
            }
            if self.referenced_span(b.begin_rva, after).ok()? {
                detached.insert(b.begin_rva);
            }
        }
        propagate(g, cases, &detached, true)
    }
}
