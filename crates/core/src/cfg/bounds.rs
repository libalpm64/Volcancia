//! Backward slices for unsigned address indices. Only win64_copied_relative assumes an ABI.
use super::{Block, EdgeKind, Graph, Located, Resolution};
use crate::x64::{Decoded, Flow, Operand, integer_view};
use Operand::*;
use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
pub struct Proof {
    /// Indexed disp32 load of an inline array of unsigned image RVAs.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub image_load: Option<u32>,
    /// Load PC and byte count of an adjacent byte-index remapping table.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub remap: Option<(u32, u32)>,
    pub table: u32,
    pub slots: usize,
    pub producer: u32,
    pub branch: Option<u32>,
}

// Instructions that neither write an integer register nor change flags.
// Preserve the actual instructions for lifting, memory and relocation checks.
pub fn vector_only(i: &Decoded) -> bool {
    i.flow == Flow::Next
        && i.modifier.is_none()
        && matches!(
            i.mnemonic,
            "movaps"
                | "movups"
                | "movapd"
                | "movupd"
                | "movdqa"
                | "movdqu"
                | "movss"
                | "movsd"
                | "movq"
                | "movd"
                | "pxor"
                | "pshufd"
                | "punpcklbw"
                | "punpckhbw"
                | "punpcklwd"
                | "punpckhwd"
                | "pand"
                | "por"
                | "xorps"
                | "xorpd"
                | "vmovdqu"
                | "vmovdqa"
                | "vpxor"
                | "vzeroupper"
        )
        && (i.mnemonic == "vzeroupper"
            || matches!(
                i.operands.first(),
                Some(
                    Register {
                        bits: 128 | 256,
                        ..
                    } | Memory { .. }
                )
            ))
}

fn view(op: Operand) -> Option<(usize, u16)> {
    let Register { name, bits } = op else {
        return None;
    };
    let (n, shift) = integer_view(name, bits)?;
    (shift == 0 && n != 4).then_some((n, bits))
}

#[derive(Clone, Copy)]
struct Index {
    reg: usize,
    bits: u16,
}

impl Index {
    // Track the value *before* the assignment. A 32-bit write clears the
    // upper half even when the source register had unknown high bits.
    fn before(&mut self, d: &Decoded) -> Option<()> {
        if d.modifier.is_some() || d.flow != Flow::Next {
            return None;
        }
        if d.mnemonic == "nop" {
            return Some(());
        }
        if !matches!(d.mnemonic, "mov" | "movzx" | "movsx" | "movsxd" | "lea") {
            return None;
        }
        let [dst, src] = d.operands.as_slice() else {
            return None;
        };
        if matches!(dst, Memory { .. }) {
            return Some(());
        }
        let (r, w) = view(*dst)?;
        if r != self.reg {
            return Some(());
        }
        if w < 32 || !matches!(d.mnemonic, "mov" | "movzx") {
            return None;
        }
        let (reg, bits) = view(*src)?;
        self.reg = reg;
        self.bits = self.bits.min(bits);
        Some(())
    }
}

fn limit(d: &Decoded, idx: Index) -> Option<u64> {
    let [
        dst,
        Immediate {
            raw,
            encoded_bits,
            sign_extended,
        },
    ] = d.operands.as_slice()
    else {
        return None;
    };
    let (r, w) = view(*dst)?;
    if d.modifier.is_some()
        || r != idx.reg
        || w < idx.bits && !(d.mnemonic == "and" && w == 32)
        || *sign_extended && *encoded_bits == 8 && *raw >= 128
    {
        return None;
    }
    Some(*raw)
}

// Only for an unsigned dword guard whose accepted values are below
// 16384. Either a zero extension or a sign extension of that dword
// has clear high bits on this path. Never infer this for an arbitrary CMP.
fn small_dword_index(prior: &[Located], reg: usize) -> bool {
    dword_evidence(prior, reg, &mut false)
}

// Record whether the width proof crossed a count-dependent write.
// This is selection provenance only and cannot authorize a dispatch.
fn dword_evidence(prior: &[Located], reg: usize, shifted: &mut bool) -> bool {
    for loc in prior.iter().rev().take(32) {
        let d = &loc.instruction;
        if d.modifier.is_some() || d.flow != Flow::Next {
            return false;
        }
        if matches!(d.mnemonic, "nop" | "test" | "cmp") || independent_write(d, reg) {
            continue;
        }
        if d.mnemonic == "movsxd" {
            let [dst, Register { bits: 32, .. } | Memory { bits: 32, .. }] = d.operands.as_slice()
            else {
                return false;
            };
            let Some((r, 64)) = view(*dst) else {
                return false;
            };
            if r == reg {
                return true;
            }
            continue;
        }
        // A nonzero immediate shift writes the complete 32-bit
        // destination. Never rely on a masked-zero or variable count.
        if matches!(d.mnemonic, "sar" | "shr" | "shl" | "shrd" | "shld") {
            *shifted = true;
            let Some((r, w)) = d.operands.first().copied().and_then(view) else {
                return false;
            };
            if r != reg {
                continue;
            }
            return w == 32
                && match d.operands.last() {
                    Some(Constant { value: 1 }) => true,
                    Some(Immediate { raw, .. }) => raw & 31 != 0,
                    _ => false,
                };
        }
        // The taken side writes a zero-extended result. For the other
        // side continue searching for an independent full definition.
        if d.mnemonic.starts_with("cmov") {
            let Some((r, w)) = d.operands.first().copied().and_then(view) else {
                return false;
            };
            if r == reg && w != 32 {
                return false;
            }
            continue;
        }
        if !matches!(
            d.mnemonic,
            "mov"
                | "movzx"
                | "movsx"
                | "lea"
                | "sub"
                | "add"
                | "and"
                | "or"
                | "xor"
                | "inc"
                | "dec"
        ) {
            return false;
        }
        let Some(&dst) = d.operands.first() else {
            return false;
        };
        if matches!(dst, Memory { .. }) {
            continue;
        }
        let Some((r, w)) = view(dst) else {
            return false;
        };
        if r == reg {
            // MOVSX from a byte/word has the same high-half property as
            // MOVSXD after the small unsigned dword guard. A negative
            // extension cannot reach the dispatch. MOVZX always clears it.
            return w == 32 || (w == 64 && matches!(d.mnemonic, "movsx" | "movzx"));
        }
    }
    false
}

fn bounded(
    index: usize,
    setup: &[Located],
    guard: Option<(&Block, bool)>,
) -> Option<(usize, u32, Option<u32>)> {
    bounded_index(
        Index {
            reg: index,
            bits: 64,
        },
        setup,
        guard,
    )
}
fn bounded_index(
    idx: Index,
    setup: &[Located],
    guard: Option<(&Block, bool)>,
) -> Option<(usize, u32, Option<u32>)> {
    bound_with_evidence(idx, setup, guard, &mut false, true)
}

fn bound_with_evidence(
    mut idx: Index,
    setup: &[Located],
    guard: Option<(&Block, bool)>,
    shifted: &mut bool,
    owned: bool,
) -> Option<(usize, u32, Option<u32>)> {
    for loc in setup.iter().rev().take(32) {
        let d = &loc.instruction;
        if owned && vector_only(d) {
            continue;
        }
        if owned
            && d.flow == Flow::Next
            && d.modifier.is_none()
            && matches!(
                d.mnemonic,
                "cmp"
                    | "test"
                    | "bt"
                    | "add"
                    | "sub"
                    | "or"
                    | "xor"
                    | "and"
                    | "inc"
                    | "dec"
                    | "neg"
                    | "not"
            )
            && (matches!(d.mnemonic, "cmp" | "test" | "bt")
                || d.operands
                    .first()
                    .copied()
                    .and_then(view)
                    .is_some_and(|(r, _)| r != idx.reg))
        {
            continue;
        }
        if owned
            && d.mnemonic == "movsxd"
            && d.modifier.is_none()
            && d.flow == Flow::Next
            && let [dst, src] = d.operands.as_slice()
            && view(*dst) == Some((idx.reg, 64))
            && let Some((r, 32)) = view(*src)
        {
            // Backward slicing only. Every successful bound here is below
            // 16384, where signed and unsigned 32-bit extension agree.
            idx = Index { reg: r, bits: 32 };
            continue;
        }
        if d.mnemonic == "and" {
            let mask = limit(d, idx)?;
            return (mask > 0 && mask < 16384).then_some((mask as usize + 1, loc.rva, None));
        }
        // Flag writes after the guard cannot change the branch already
        // taken. A register-only shift of another GPR leaves the index intact.
        if matches!(d.mnemonic, "shr" | "sar" | "shl")
            && d.modifier.is_none()
            && let Some((dst, _)) = d.operands.first().copied().and_then(view)
            && dst != idx.reg
        {
            continue;
        }
        idx.before(d)?;
    }
    if setup.len() > 32 {
        return None;
    }
    let (block, strict) = guard?;
    let (branch, prior) = block.instructions.split_last()?;
    for (i, loc) in prior.iter().enumerate().rev().take(32) {
        let d = &loc.instruction;
        if d.mnemonic == "cmp" {
            if idx.bits == 64
                && matches!(d.operands.first(), Some(Register { bits: 32, .. }))
                && dword_evidence(&prior[..i], idx.reg, shifted)
            {
                idx.bits = 32;
            }
            // The compiler may compare the source immediately after
            // copying it to the index. A 32-bit copy zero-extends it.
            let n = limit(d, idx)
                .or_else(|| {
                    let copy = &prior.get(i.checked_sub(1)?)?.instruction;
                    let [dst, src] = copy.operands.as_slice() else {
                        return None;
                    };
                    let (reg, width) = view(*dst)?;
                    if copy.mnemonic != "mov"
                        || copy.modifier.is_some()
                        || reg != idx.reg
                        || width < 32
                        || view(*src)?.1 != width
                    {
                        return None;
                    }
                    idx.before(copy)?;
                    limit(d, idx)
                })?
                .checked_add(u64::from(!strict))?;
            return (1..=16384)
                .contains(&n)
                .then_some((n as usize, loc.rva, Some(branch.rva)));
        }
        // Only flag-neutral assignments can intervene between CMP and Jcc.
        idx.before(d)?;
    }
    None
}

fn incoming_block<'a>(
    g: &'a Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
) -> Option<(&'a Block, EdgeKind)> {
    if b.begin_rva == g.range.begin_rva || roots.contains(&b.begin_rva) {
        return None;
    }
    let mut incoming = g
        .blocks
        .iter()
        .flat_map(|p| p.edges.iter().map(move |e| (p, e)))
        .filter(|(_, e)| e.target_rva == Some(i64::from(b.begin_rva)));
    let (p, e) = incoming.next()?;
    let last = p.instructions.last()?;
    if incoming.next().is_some()
        || e.resolution != Resolution::Block
        || e.from_rva != last.rva
        || last.instruction.modifier.is_some()
    {
        return None;
    }
    Some((p, e.kind))
}
fn predecessor<'a>(g: &'a Graph, b: &Block, roots: &BTreeSet<u32>) -> Option<(&'a Block, bool)> {
    let (p, edge) = incoming_block(g, b, roots)?;
    let last = p.instructions.last()?;
    if last.instruction.flow != Flow::Conditional {
        return None;
    }
    let strict = match (last.instruction.mnemonic, edge) {
        ("ja", EdgeKind::Fallthrough) | ("jbe", EdgeKind::Taken) => false,
        ("jae", EdgeKind::Fallthrough) | ("jb", EdgeKind::Taken) => true,
        _ => return None,
    };
    Some((p, strict))
}

fn table_use(b: &Block) -> Option<(u32, usize, &[Located])> {
    let [setup @ .., lea, load, add, jump] = b.instructions.as_slice() else {
        return None;
    };
    let table = relative_dispatch(lea, load, add, jump)?;
    Some((table.0, table.1, setup))
}

fn relative_dispatch(
    lea: &Located,
    load: &Located,
    add: &Located,
    jump: &Located,
) -> Option<(u32, usize)> {
    let [l, m, a, j] = [lea, load, add, jump].map(|x| &x.instruction);
    if [l, m, a, j].iter().any(|d| d.modifier.is_some())
        || [l.mnemonic, m.mnemonic, a.mnemonic, j.mnemonic] != ["lea", "movsxd", "add", "jmp"]
    {
        return None;
    }
    let [
        base,
        Memory {
            base: Some("rip"),
            index: None,
            segment: None,
            address_bits: 64,
            displacement,
            ..
        },
    ] = l.operands.as_slice()
    else {
        return None;
    };
    let [
        out,
        Memory {
            base: Some(addr),
            index: Some(index),
            scale: 4,
            displacement: 0,
            address_bits: 64,
            bits: 32,
            segment: None,
        },
    ] = m.operands.as_slice()
    else {
        return None;
    };
    let (br, 64) = view(*base)? else { return None };
    let (dst, 64) = view(*out)? else { return None };
    let (idx, _) = view(Register {
        name: index,
        bits: 64,
    })?;
    if *base
        != (Register {
            name: addr,
            bits: 64,
        })
        || br == idx
        || br == dst
        || !((a.operands == [*out, *base] && j.operands == [*out])
            || (a.operands == [*base, *out] && j.operands == [*base]))
    {
        return None;
    }
    let table = lea
        .rva
        .checked_add(l.len.into())?
        .checked_add_signed(*displacement)?;
    Some((table, idx))
}

// Instructions may be scheduled between the table base calculation,
// offset load, addition and jump. Follow only explicit, single-destination
// writes. Reject any intervening clobber of a live operand.
fn scheduled_table(b: &Block) -> Option<u32> {
    scheduled_consumer(b).map(|x| x.0)
}

fn scheduled_consumer(b: &Block) -> Option<(u32, usize, &[Located])> {
    scheduled_slice(b).map(|s| (s.table, s.index, s.setup))
}

struct Slice<'a> {
    table: u32,
    index: usize,
    setup: &'a [Located],
    lea: &'a Located,
    load: &'a Located,
    add: &'a Located,
}

fn scheduled_slice(b: &Block) -> Option<Slice<'_>> {
    let (jump, rest) = b.instructions.split_last()?;
    let [target] = jump.instruction.operands.as_slice() else {
        return None;
    };
    let (dest, 64) = view(*target)? else {
        return None;
    };
    let mut add = None;
    let mut load = None;
    let mut live = BTreeSet::from([dest]);
    for (pos, loc) in rest.iter().enumerate().rev().take(24) {
        let d = &loc.instruction;
        if d.modifier.is_some() || d.flow != Flow::Next {
            return None;
        }
        if vector_only(d) || matches!(d.mnemonic, "nop" | "test" | "cmp") {
            continue;
        }
        if !matches!(
            d.mnemonic,
            "lea"
                | "mov"
                | "movzx"
                | "movsx"
                | "movsxd"
                | "add"
                | "sub"
                | "and"
                | "xor"
                | "or"
                | "shl"
                | "shr"
        ) {
            return None;
        }
        let [dst, src] = d.operands.as_slice() else {
            return None;
        };
        if matches!(dst, Memory { .. }) {
            continue;
        }
        let (r, w) = view(*dst)?;
        if !live.contains(&r) {
            continue;
        }
        if w != 64 {
            return None;
        }
        if add.is_none() && d.mnemonic == "add" {
            live.insert(view(*src)?.0);
            add = Some(loc);
        } else if add.is_some() && load.is_none() && d.mnemonic == "movsxd" {
            live.remove(&r);
            load = Some((pos, loc));
        } else if d.mnemonic == "lea" {
            let (load_pos, load) = load?;
            let add = add?;
            let (table, index) = relative_dispatch(loc, load, add, jump)?;
            return Some(Slice {
                table,
                index,
                setup: &rest[..load_pos],
                lea: loc,
                load,
                add,
            });
        } else {
            return None;
        }
    }
    None
}

// The base address changes when an inline table moves. A bound on the
// index alone does not prove that other instructions cannot observe it.
// Reject extra uses as well as writes, including address and byte aliases.
fn isolated_slice(b: &Block) -> Option<Slice<'_>> {
    let s = scheduled_slice(b)?;
    let tracked = [
        view(s.lea.instruction.operands[0])?.0,
        view(s.load.instruction.operands[0])?.0,
    ];
    let touches = |name, bits| integer_view(name, bits).is_none_or(|(r, _)| tracked.contains(&r));
    for l in b
        .instructions
        .iter()
        .rev()
        .skip(1)
        .take_while(|l| l.rva > s.lea.rva)
    {
        if l.rva == s.load.rva || l.rva == s.add.rva {
            continue;
        }
        let i = &l.instruction;
        if !(vector_only(i)
            || matches!(
                i.mnemonic,
                "mov"
                    | "movzx"
                    | "movsx"
                    | "movsxd"
                    | "lea"
                    | "xor"
                    | "nop"
                    | "add"
                    | "sub"
                    | "and"
                    | "or"
                    | "cmp"
                    | "test"
            ))
            || i.operands.iter().any(|op| match *op {
                Register {
                    bits: 128 | 256, ..
                } if vector_only(i) => false,
                Register { name, bits } => touches(name, bits),
                Memory {
                    base,
                    index,
                    address_bits,
                    ..
                } => [base, index]
                    .into_iter()
                    .flatten()
                    .any(|name| touches(name, address_bits.into())),
                _ => false,
            })
        {
            return None;
        }
    }
    Some(s)
}

/// Return the exact base producer authorized for inline-table relocation.
pub fn inline_base(b: &Block, table: u32) -> Option<u32> {
    let s = isolated_slice(b)?;
    (s.table == table).then_some(s.lea.rva)
}

// This establishes the address and the consumer, never an index bound.
// If an apparent compare guard failed verification, do not reinterpret
// that failed proof as a new dispatch. Keep the original image mapped.
pub fn open_table(g: &Graph, b: &Block) -> Option<u32> {
    let table = table_use(b).map(|x| x.0).or_else(|| scheduled_table(b))?;
    (!has_compare_guard(g, b)).then_some(table)
}

pub fn has_compare_guard(g: &Graph, b: &Block) -> bool {
    if let Some(prev) = g
        .blocks
        .binary_search_by_key(&b.begin_rva, |x| x.end_rva)
        .ok()
        && let Some(last) = g.blocks[prev].instructions.last()
        && matches!(last.instruction.mnemonic, "ja" | "jae" | "jb" | "jbe")
    {
        return true;
    }
    false
}

// The table address can be live across several blocks. Match the exact
// scaled load, add and jump here and rely on register propagation for
// the base. No intervening write may change the offset or base.
pub fn indexed_slots(g: &Graph, b: &Block, roots: &BTreeSet<u32>) -> Option<usize> {
    consumer_slots(g, b, roots, false, &mut None)
}

/// Recover a read-only slot extent on the ordinary entry path only.
/// Additional decoding roots must not inherit an index or a runtime edge.
pub fn entry_extent(g: &Graph, b: &Block) -> Option<usize> {
    consumer_slots(g, b, &BTreeSet::new(), true, &mut None)
}

// The compiler can materialize a narrow selector twice, once for the
// comparison and once for the table load. This only describes the entry
// path. Never turn the resulting extent into a bound on detached paths.
fn repeated_selector(
    guard: &Block,
    strict: bool,
    setup: &[Located],
    index: usize,
) -> Option<usize> {
    let [before @ .., cmp, _] = guard.instructions.as_slice() else {
        return None;
    };
    let d = &cmp.instruction;
    if d.mnemonic != "cmp" || setup.len() > 32 {
        return None;
    }
    let (r, bits) = view(*d.operands.first()?)?;
    let bound = limit(d, Index { reg: r, bits })?.checked_add(u64::from(!strict))?;
    if !(2..=16384).contains(&bound) {
        return None;
    }
    // Only a register copy or zero-extension, optionally masked. Both
    // copies must read the same unchanged source. For a narrow mask the
    // compared width must contain every retained bit.
    fn copy(i: &Decoded) -> Option<(usize, usize, u16)> {
        if i.modifier.is_some() || !matches!(i.mnemonic, "mov" | "movzx") {
            return None;
        }
        let [dst, src] = i.operands.as_slice() else {
            return None;
        };
        let (to, 32) = view(*dst)? else {
            return None;
        };
        let (from, width) = view(*src)?;
        (from != to).then_some((to, from, width))
    }
    fn masked(i: &Decoded, reg: usize) -> Option<u64> {
        if i.mnemonic != "and" {
            return None;
        }
        limit(i, Index { reg, bits: 32 })
    }
    let last = &before.last()?.instruction;
    let (original, mask) = if last.mnemonic == "and" {
        let [.., source, _] = before else {
            return None;
        };
        let (dst, w) = view(*last.operands.first()?)?;
        if dst != r || w != bits {
            return None;
        }
        (
            &source.instruction,
            Some(limit(last, Index { reg: r, bits })?),
        )
    } else {
        (last, None)
    };
    let (to, source, width) = copy(original)?;
    if to != r || (bits < width && mask.is_none()) {
        return None;
    }
    for (n, l) in setup.iter().enumerate() {
        if copy(&l.instruction) == Some((index, source, width)) {
            let mut rest = &setup[n + 1..];
            if let Some(m) = mask {
                let (first, tail) = rest.split_first()?;
                if m >= (1u64 << bits.min(32)) || masked(&first.instruction, index)? != m {
                    return None;
                }
                rest = tail;
            }
            if rest.iter().all(|l| untouched(&l.instruction, index)) {
                return Some(bound as usize);
            }
            return None;
        }
        if !untouched(&l.instruction, source) {
            return None;
        }
    }
    None
}
fn untouched(i: &Decoded, r: usize) -> bool {
    i.flow == Flow::Next
        && i.modifier.is_none()
        && matches!(i.mnemonic, "mov" | "movzx" | "lea" | "movsx" | "movsxd")
        && i.operands
            .first()
            .copied()
            .and_then(view)
            .is_some_and(|(dst, _)| dst != r)
}

/// The caller must independently establish the table base at this
/// exact scaled load. Layout-only extents cannot provide a witness.
pub fn index_witness(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
) -> Option<(usize, u32, Option<u32>)> {
    let mut witness = None;
    let slots = consumer_slots(g, b, roots, false, &mut witness)?;
    let (producer, branch) = witness?;
    Some((slots, producer, branch))
}

fn consumer_slots(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    layout: bool,
    witness: &mut Option<(u32, Option<u32>)>,
) -> Option<usize> {
    let (jump, prior) = b.instructions.split_last()?;
    let [dest] = jump.instruction.operands.as_slice() else {
        return None;
    };
    let (dest, 64) = view(*dest)? else {
        return None;
    };
    for (n, loc) in prior.iter().enumerate().rev().take(24) {
        let d = &loc.instruction;
        if d.mnemonic != "movsxd" {
            continue;
        }
        let [
            dst,
            Memory {
                base: Some(base),
                index: Some(index),
                scale: 4,
                displacement: 0,
                bits: 32,
                address_bits: 64,
                segment: None,
            },
        ] = d.operands.as_slice()
        else {
            return None;
        };
        let (out, 64) = view(*dst)? else { return None };
        let base = view(Register {
            name: base,
            bits: 64,
        })?
        .0;
        let index = view(Register {
            name: index,
            bits: 64,
        })?
        .0;
        if base == out || base == index || d.modifier.is_some() {
            return None;
        }
        let mut added = false;
        for l in &prior[n + 1..] {
            let i = &l.instruction;
            if i.modifier.is_some() || i.flow != Flow::Next {
                return None;
            }
            let [dst, src] = i.operands.as_slice() else {
                return None;
            };
            if i.mnemonic == "add" && !added {
                let (r, 64) = view(*dst)? else { return None };
                let (s, 64) = view(*src)? else { return None };
                if r != dest || !((r == out && s == base) || (r == base && s == out)) {
                    return None;
                }
                added = true;
            } else if !matches!(i.mnemonic, "mov" | "lea" | "movzx" | "movsx")
                || !matches!(dst, Memory { .. }) && matches!(view(*dst)?.0,r if r==base || r==out)
            {
                return None;
            }
        }
        if !added {
            return None;
        }
        let pred = predecessor(g, b, roots);
        if layout
            && let Some((guard, strict)) = pred
            && let Some(count) = repeated_selector(guard, strict, &prior[..n], index)
        {
            return Some(count);
        }
        if let Some((count, producer, branch)) = bounded(index, &prior[..n], pred) {
            *witness = Some((producer, branch));
            return Some(count);
        }
        if !layout || n > 32 {
            return None;
        }
        // Arithmetic scheduled after the branch cannot change the taken
        // path. Skip it only with a disjoint, explicit destination.
        let (guard, strict) = pred?;
        let mut idx = Index {
            reg: index,
            bits: 64,
        };
        for l in prior[..n].iter().rev() {
            let ins = &l.instruction;
            if ins.flow != Flow::Next || ins.modifier.is_some() {
                return None;
            }
            if matches!(
                ins.mnemonic,
                "and"
                    | "or"
                    | "xor"
                    | "add"
                    | "sub"
                    | "shr"
                    | "shl"
                    | "sar"
                    | "inc"
                    | "dec"
                    | "not"
                    | "neg"
            ) && let Some(Register { name, bits }) = ins.operands.first()
                && integer_view(name, *bits)?.0 != idx.reg
            {
                continue;
            }
            if independent_write(ins, idx.reg) {
                continue;
            }
            idx.before(ins)?;
        }
        let [before @ .., cmp, _] = guard.instructions.as_slice() else {
            return None;
        };
        let ins = &cmp.instruction;
        if ins.mnemonic != "cmp" {
            return None;
        }
        let (r, bits) = view(*ins.operands.first()?)?;
        if r != idx.reg {
            return None;
        }
        if bits < idx.bits {
            if !narrow_index(g, roots, guard, before, Index { reg: r, bits }, &mut 16) {
                return None;
            }
            idx.bits = bits;
        }
        let count = limit(ins, idx)?.checked_add(u64::from(!strict))?;
        return (2..=16384).contains(&count).then_some(count as usize);
    }
    None
}

// After a Jcc its flags are no longer needed. Skip only instructions
// with a known disjoint destination. Register aliases include AH..BH.
fn selector_before(idx: &mut Index, d: &Decoded) -> Option<()> {
    if d.modifier.is_some() || d.flow != Flow::Next {
        return None;
    }
    if d.mnemonic == "movsxd"
        && let [dst, src] = d.operands.as_slice()
        && view(*dst) == Some((idx.reg, 64))
        && let Some((reg, 32)) = view(*src)
    {
        *idx = Index { reg, bits: 32 };
        return Some(());
    }
    if vector_only(d) || independent_write(d, idx.reg) || matches!(d.mnemonic, "test" | "cmp") {
        return Some(());
    }
    if matches!(
        d.mnemonic,
        "xor"
            | "and"
            | "or"
            | "add"
            | "sub"
            | "shr"
            | "sar"
            | "shl"
            | "inc"
            | "dec"
            | "neg"
            | "not"
    ) && let Some(Register { name, bits }) = d.operands.first()
        && integer_view(name, *bits)?.0 != idx.reg
    {
        return Some(());
    }
    idx.before(d)
}

// A CMP on a dword may be separated from the zero-extending write
// by a block boundary. Walk only single-entry edges and keep intervening
// instructions in the slice so partial writes cannot disappear.
fn predecessor_width(
    g: &Graph,
    roots: &BTreeSet<u32>,
    guard: (&Block, bool),
    idx: Index,
    clear: &impl Fn(&Block) -> bool,
) -> Option<(usize, u32, Option<u32>)> {
    let (mut block, strict) = guard;
    let [before @ .., cmp, branch] = block.instructions.as_slice() else {
        return None;
    };
    if idx.bits != 64
        || cmp.instruction.mnemonic != "cmp"
        || !matches!(
            cmp.instruction.operands.first(),
            Some(Register { bits: 32, .. })
        )
        || before.len() >= 32
    {
        return None;
    }
    let slots =
        limit(&cmp.instruction, Index { bits: 32, ..idx })?.checked_add(u64::from(!strict))?;
    if !(1..=16384).contains(&slots) {
        return None;
    }
    let mut suffix = before.to_vec();
    for _ in 0..4 {
        if !clear(block) {
            return None;
        }
        let (pred, edge) = incoming_block(g, block, roots)?;
        let (last, rest) = pred.instructions.split_last()?;
        let prefix = match (last.instruction.flow, edge) {
            (Flow::Next, EdgeKind::Fallthrough) => pred.instructions.as_slice(),
            (Flow::Jump, EdgeKind::Jump)
            | (Flow::Conditional, EdgeKind::Taken | EdgeKind::Fallthrough)
                if last.instruction.direct_target().is_some()
                    && last.instruction.mnemonic.starts_with('j') =>
            {
                rest
            }
            _ => return None,
        };
        if !clear(pred) {
            return None;
        }
        let start = prefix.len().saturating_sub(32 - suffix.len());
        suffix.splice(..0, prefix[start..].iter().cloned());
        if small_dword_index(&suffix, idx.reg) {
            return Some((slots as usize, cmp.rva, Some(branch.rva)));
        }
        if suffix.len() >= 32 {
            break;
        }
        block = pred;
    }
    None
}

// A shared dispatch can have several independent guards. Every incoming
// edge must establish the bound for the same register at the merge.
// Keep the largest guard as the witness for the full table extent.
fn shared_guards(
    g: &Graph,
    b: &Block,
    idx: Index,
    roots: &BTreeSet<u32>,
    clear: &impl Fn(&Block) -> bool,
) -> Option<(usize, u32, Option<u32>)> {
    if b.begin_rva == g.range.begin_rva || roots.contains(&b.begin_rva) || !clear(b) {
        return None;
    }
    let mut count = 0;
    let mut largest = None;
    for pred in &g.blocks {
        for edge in pred
            .edges
            .iter()
            .filter(|e| e.target_rva == Some(b.begin_rva.into()))
        {
            count += 1;
            let last = pred.instructions.last()?;
            let branch = &last.instruction;
            if count > 16
                || edge.resolution != Resolution::Block
                || edge.from_rva != last.rva
                || branch.modifier.is_some()
                || !clear(pred)
            {
                return None;
            }
            // A backedge can split the first, guarded traversal just
            // after image-base setup and alignment. Follow the sole
            // incoming edge through that prefix, preserving the selector.
            if branch.flow == Flow::Next {
                if edge.kind != EdgeKind::Fallthrough
                    || pred.end_rva != b.begin_rva
                    || pred.instructions.len() > 32
                    || pred.edges.len() != 1
                {
                    return None;
                }
                let (guard, strict) = predecessor(g, pred, roots)?;
                if !clear(guard) {
                    return None;
                }
                let j = guard.instructions.last()?;
                let next = match j.instruction.mnemonic {
                    "ja" | "jae" => guard.end_rva == pred.begin_rva,
                    "jb" | "jbe" => {
                        j.instruction.direct_target() == Some(i64::from(pred.begin_rva))
                    }
                    _ => false,
                };
                if !next {
                    return None;
                }
                let index = scheduled_selector(idx, &pred.instructions)?;
                let proof = bounded_index(index, &[], Some((guard, strict)))?;
                if proof.2 != Some(j.rva) {
                    return None;
                }
                largest = Some(proof.max(largest.unwrap_or(proof)));
                continue;
            }
            if branch.flow != Flow::Conditional {
                return None;
            }
            let strict = match edge.kind {
                EdgeKind::Fallthrough
                    if pred.end_rva == b.begin_rva && matches!(branch.mnemonic, "ja" | "jae") =>
                {
                    branch.mnemonic == "jae"
                }
                EdgeKind::Taken
                    if branch.direct_target() == edge.target_rva
                        && matches!(branch.mnemonic, "jb" | "jbe") =>
                {
                    branch.mnemonic == "jb"
                }
                _ => return None,
            };
            let proof = bounded_index(idx, &[], Some((pred, strict)))?;
            if proof.2 != Some(last.rva) {
                return None;
            }
            largest = Some(proof.max(largest.unwrap_or(proof)));
        }
    }
    if count < 2 {
        return None;
    }
    largest
}

// Recover a hoisted base independently of the selector. Only external
// tables qualify here. Moving inline data requires a local inline_base.
// The structural verifier checks immutable slots and every destination.
fn hoisted_relative<'a>(
    g: &'a Graph,
    b: &'a Block,
    roots: &BTreeSet<u32>,
    clear: &impl Fn(&Block) -> bool,
) -> Option<Slice<'a>> {
    let [setup @ .., load, add, jump] = b.instructions.as_slice() else {
        return None;
    };
    if load.instruction.mnemonic != "movsxd" || add.instruction.mnemonic != "add" {
        return None;
    }
    let [
        _,
        Memory {
            base: Some(name), ..
        },
    ] = load.instruction.operands.as_slice()
    else {
        return None;
    };
    let base = integer_view(name, 64)?.0;
    if base == 4 {
        return None;
    }
    let mut current = b;
    let mut body = setup;
    let mut budget = 64usize;
    for _ in 0..8 {
        if !clear(current) {
            return None;
        }
        for loc in body.iter().rev() {
            budget = budget.checked_sub(1)?;
            let d = &loc.instruction;
            if d.flow != Flow::Next || d.modifier.is_some() {
                return None;
            }
            if d.mnemonic == "lea" && d.operands.first().copied().and_then(view) == Some((base, 64))
            {
                let (table, index) = relative_dispatch(loc, load, add, jump)?;
                if (g.range.begin_rva..g.range.end_rva).contains(&table) {
                    return None;
                }
                return Some(Slice {
                    table,
                    index,
                    setup,
                    lea: loc,
                    load,
                    add,
                });
            }
            let other = matches!(
                d.mnemonic,
                "mov" | "lea" | "movzx" | "movsx" | "movsxd" | "and" | "or" | "xor" | "add" | "sub"
            ) && d
                .operands
                .first()
                .copied()
                .and_then(view)
                .is_some_and(|(r, _)| r != base);
            if !other
                && !vector_only(d)
                && !independent_write(d, base)
                && !matches!(d.mnemonic, "test" | "cmp" | "nop")
            {
                return None;
            }
        }
        let (pred, kind) = incoming_block(g, current, roots)?;
        let (last, prior) = pred.instructions.split_last()?;
        body = match (last.instruction.flow, kind) {
            (Flow::Next, EdgeKind::Fallthrough) if pred.end_rva == current.begin_rva => {
                &pred.instructions
            }
            (Flow::Conditional, EdgeKind::Fallthrough | EdgeKind::Taken)
                if last.instruction.mnemonic.starts_with('j') =>
            {
                prior
            }
            (Flow::Jump, EdgeKind::Jump)
                if last.instruction.direct_target() == Some(i64::from(current.begin_rva)) =>
            {
                prior
            }
            _ => return None,
        };
        current = pred;
    }
    None
}

/// Follow a checked selector through a short chain of unique direct edges.
/// A comparison only applies to the successor selected by its unsigned
/// branch. External entries or additional predecessors invalidate the chain.
pub fn guarded_relative(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    clear: impl Fn(&Block) -> bool,
) -> Option<Proof> {
    let s = isolated_slice(b).or_else(|| hoisted_relative(g, b, roots, &clear))?;
    let mut idx = Index {
        reg: s.index,
        bits: 64,
    };
    let mut current = b;
    let mut setup = s.setup;
    for _ in 0..6 {
        if setup.len() > 32 || !clear(current) {
            return None;
        }
        for loc in setup.iter().rev() {
            selector_before(&mut idx, &loc.instruction)?;
        }
        let Some((pred, edge)) = incoming_block(g, current, roots) else {
            let (slots, producer, branch) = shared_guards(g, current, idx, roots, &clear)?;
            return Some(Proof {
                table: s.table,
                slots,
                producer,
                branch,
                image_load: None,
                remap: None,
            });
        };
        let (last, body) = pred.instructions.split_last()?;
        match last.instruction.flow {
            Flow::Conditional if !last.instruction.mnemonic.starts_with("loop") => {
                if let Some(guard) = predecessor(g, current, roots)
                    && let Some((slots, producer, branch)) = bounded_index(idx, &[], Some(guard))
                        .or_else(|| predecessor_width(g, roots, guard, idx, &clear))
                {
                    return Some(Proof {
                        table: s.table,
                        slots,
                        producer,
                        branch,
                        image_load: None,
                        remap: None,
                    });
                }
                setup = body;
            }
            Flow::Jump
                if edge == EdgeKind::Jump
                    && last.instruction.direct_target() == Some(i64::from(current.begin_rva)) =>
            {
                setup = body
            }
            Flow::Next if edge == EdgeKind::Fallthrough => setup = &pred.instructions,
            _ => return None,
        }
        current = pred;
    }
    None
}

/// Recover a signed-offset switch whose unsigned guard compares a second
/// copy of the selector. Only the Win64 relocation path may rely on direct
/// calls preserving nonvolatile registers. Keep ordinary CFG proofs ABI-free.
pub fn win64_copied_relative(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    clear: impl Fn(u32, u32) -> bool,
) -> Option<Proof> {
    let (table, index, setup) = table_use(b)?;
    let (guard, strict) = predecessor(g, b, roots)?;
    let [.., cmp, branch] = guard.instructions.as_slice() else {
        return None;
    };
    let (reg, bits) = view(*cmp.instruction.operands.first()?)?;
    let pair = [index, reg];
    if !setup.is_empty()
        || bits != 32
        || reg == index
        || cmp.instruction.mnemonic != "cmp"
        || !pair.iter().all(|r| matches!(r, 3 | 5..=7 | 12..=15))
        || !clear(b.begin_rva, b.end_rva)
    {
        return None;
    }
    let slots = limit(&cmp.instruction, Index { reg, bits })?.checked_add(u64::from(!strict))?;
    if !(1..=16384).contains(&slots) {
        return None;
    }

    // The two MOVs must read the same unmodified dword. Both writes
    // zero-extend, so the comparison also bounds the full address index.
    let unreferenced = |lo, hi| roots.range(lo..hi).next().is_none() && clear(lo, hi);
    let mut pending = vec![guard];
    // Each visited block has the same obligation at exit. A back edge
    // can preserve equality, but cannot establish it without a producer.
    let mut seen = BTreeSet::new();
    let mut proved = false;
    let mut budget = 512usize;
    'paths: while let Some(block) = pending.pop() {
        if !seen.insert(block.begin_rva) {
            continue;
        }
        if seen.len() > 64 {
            return None;
        }
        let mut copy = None;
        for loc in block.instructions.iter().rev() {
            budget = budget.checked_sub(1)?;
            let i = &loc.instruction;
            if i.modifier.is_some() {
                return None;
            }
            match i.flow {
                Flow::Conditional | Flow::Jump
                    if i.mnemonic.starts_with('j') && i.direct_target().is_some() =>
                {
                    continue;
                }
                Flow::Call
                    if copy.is_none()
                        && i.direct_target().is_some_and(|t| {
                            !(i64::from(g.range.begin_rva)..i64::from(g.range.end_rva)).contains(&t)
                        }) =>
                {
                    continue;
                }
                Flow::Next => (),
                _ => return None,
            }
            if vector_only(i) || matches!(i.mnemonic, "nop" | "test" | "cmp") {
                continue;
            }
            if !matches!(
                i.mnemonic,
                "mov"
                    | "lea"
                    | "movzx"
                    | "movsx"
                    | "movsxd"
                    | "add"
                    | "sub"
                    | "xor"
                    | "shl"
                    | "shr"
                    | "and"
                    | "or"
                    | "dec"
                    | "inc"
            ) && !(i.mnemonic == "imul" && i.operands.len() >= 2)
            {
                return None;
            }
            let Register { name, bits } = *i.operands.first()? else {
                if matches!(i.operands.first(), Some(Memory { .. })) {
                    continue;
                }
                return None;
            };
            let (dst, _) = integer_view(name, bits)?;
            if !pair.contains(&dst) {
                if copy.is_some_and(|(_, src)| src == dst) {
                    return None;
                }
                continue;
            }
            let [_, src] = i.operands.as_slice() else {
                return None;
            };
            let (src, 32) = view(*src)? else { return None };
            if i.mnemonic != "mov" || bits != 32 || pair.contains(&src) {
                return None;
            }
            if let Some((other, source)) = copy {
                if other == dst || source != src || !unreferenced(loc.rva + 1, block.end_rva) {
                    return None;
                }
                proved = true;
                continue 'paths;
            }
            copy = Some((dst, src));
        }
        if copy.is_some()
            || block.begin_rva == g.range.begin_rva
            || !unreferenced(block.begin_rva, block.end_rva)
        {
            return None;
        }
        let n = pending.len();
        for pred in &g.blocks {
            for e in &pred.edges {
                if e.target_rva != Some(i64::from(block.begin_rva)) {
                    continue;
                }
                let last = pred.instructions.last()?;
                if e.resolution != Resolution::Block
                    || e.from_rva != last.rva
                    || !matches!(
                        (last.instruction.flow, e.kind),
                        (Flow::Next, EdgeKind::Fallthrough)
                            | (Flow::Conditional, EdgeKind::Taken | EdgeKind::Fallthrough)
                            | (Flow::Jump, EdgeKind::Jump)
                            | (Flow::Call, EdgeKind::Continuation)
                    )
                {
                    return None;
                }
                pending.push(pred);
            }
        }
        if pending.len() == n {
            return None;
        }
    }
    proved.then_some(Proof {
        table,
        slots: slots as usize,
        producer: cmp.rva,
        branch: Some(branch.rva),
        image_load: None,
        remap: None,
    })
}

/// Distinguish a missing index bound from a missing relative-address
/// slice. Only called after ordinary dispatch verification fails.
pub fn missing_bound(g: &Graph, b: &Block, roots: &BTreeSet<u32>) -> &'static str {
    if table_use(b).is_none() && scheduled_index(b).is_none() && isolated_slice(b).is_none() {
        return "address slice";
    }
    if roots.contains(&b.begin_rva) {
        return "case entry";
    }
    if predecessor(g, b, roots).is_none() {
        return "guard predecessor";
    }
    "selector chain"
}

// A logical right shift projects a smaller unsigned selector from a
// zero-extended field. Copies can narrow its range but never enlarge it.
// Count only immediate shifts on full registers, never arithmetic shifts.
fn finite_selector(reg: usize, setup: &[Located]) -> Option<(usize, u32, Option<u32>)> {
    let mut index = Index { reg, bits: 64 };
    let mut shifted = 0u32;
    for loc in setup.iter().rev().take(32) {
        let d = &loc.instruction;
        if d.modifier.is_some() || d.flow != Flow::Next {
            return None;
        }
        if let [dst, src] = d.operands.as_slice()
            && let Some((r, width)) = view(*dst)
            && r == index.reg
            && width >= 32
        {
            if d.mnemonic == "shr" {
                let count = match src {
                    Constant { value: 1 } => 1,
                    Immediate { raw, .. } => (*raw as u32) & (u32::from(width) - 1),
                    _ => return None,
                };
                if count == 0 {
                    return None;
                }
                shifted += count;
                continue;
            }
            if d.mnemonic == "movzx" {
                let bits = match src {
                    Register { bits: 8, .. } | Memory { bits: 8, .. } => 8u32,
                    Register { bits: 16, .. } | Memory { bits: 16, .. } => 16,
                    _ => return None,
                };
                let remaining = bits.saturating_sub(shifted);
                return (1..=14).contains(&remaining).then_some((
                    1usize << remaining,
                    loc.rva,
                    None,
                ));
            }
            if d.mnemonic == "and" && shifted > 0 {
                let mask = limit(d, index)?;
                // A negative imm32 may set all upper bits of a 64-bit destination.
                if mask > i32::MAX as u64 {
                    return None;
                }
                let max = mask.checked_shr(shifted)?;
                return (1..16384)
                    .contains(&max)
                    .then_some((max as usize + 1, loc.rva, None));
            }
        }
        index.before(d)?;
    }
    None
}

pub fn prove(g: &Graph, b: &Block, roots: &BTreeSet<u32>) -> Option<Proof> {
    prove_owned(g, b, roots, &mut false, true)
}

pub(super) fn prove_with_evidence(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    shifted: &mut bool,
) -> Option<Proof> {
    // Discovery establishes independent entries. A scheduled slice that
    // needs an established owner cannot itself establish that owner.
    prove_owned(g, b, roots, shifted, false)
}
fn prove_owned(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    shifted: &mut bool,
    owned: bool,
) -> Option<Proof> {
    let (table, idx, setup) = table_use(b).or_else(|| scheduled_index(b)).or_else(|| {
        let s = isolated_slice(b)?;
        if !owned
            && b.instructions
                .iter()
                .rev()
                .skip(1)
                .take_while(|l| l.rva > s.lea.rva)
                .any(|l| {
                    l.rva != s.load.rva
                        && l.rva != s.add.rva
                        && !matches!(
                            l.instruction.mnemonic,
                            "mov" | "movzx" | "movsx" | "movsxd" | "lea" | "xor" | "nop"
                        )
                })
        {
            return None;
        }
        (g.range.begin_rva..g.range.end_rva)
            .contains(&s.table)
            .then_some((s.table, s.index, s.setup))
    })?;
    let (slots, producer, branch) = bound_with_evidence(
        Index { reg: idx, bits: 64 },
        setup,
        predecessor(g, b, roots),
        shifted,
        owned,
    )
    .or_else(|| {
        // Only inline data can use a finite selector domain without
        // a guard. Every slot still requires destination validation.
        if !(g.range.begin_rva..g.range.end_rva).contains(&table) {
            return None;
        }
        finite_selector(idx, setup)
    })?;
    Some(Proof {
        image_load: None,
        remap: None,
        table,
        slots,
        producer,
        branch,
    })
}

// A scheduler can hoist the image base into the unsigned guard. Walk
// back only over explicit, single-destination operations. Any partial
// write to the base or an implicit register effect invalidates the proof.
// Distinguish an unchanged base (Some(None)) from a clobber or
// ambiguous origin (None). Only the former may inherit a guard's LEA.
fn image_base<'a>(prior: &'a [Located], addr: &'static str) -> Option<Option<&'a Located>> {
    let base = view(Register {
        name: addr,
        bits: 64,
    })?
    .0;
    for loc in prior.iter().rev().take(32) {
        let d = &loc.instruction;
        if d.flow != Flow::Next || d.modifier.is_some() {
            return None;
        }
        if matches!(d.mnemonic, "cmp" | "test" | "nop")
            || vector_only(d)
            || independent_write(d, base)
            || (d.mnemonic == "cdqe" && base != 0)
            || (matches!(
                d.mnemonic,
                "shl" | "shr" | "sar" | "rol" | "ror" | "not" | "neg" | "bswap"
            ) || d.mnemonic.starts_with("cmov")
                || (d.mnemonic == "imul" && d.operands.len() > 1))
                && d.operands
                    .first()
                    .copied()
                    .and_then(view)
                    .is_some_and(|(r, _)| r != base)
        {
            continue;
        }
        if !matches!(
            d.mnemonic,
            "lea"
                | "mov"
                | "movsx"
                | "movsxd"
                | "movzx"
                | "add"
                | "sub"
                | "and"
                | "or"
                | "xor"
                | "inc"
                | "dec"
        ) {
            return None;
        }
        let dst = *d.operands.first()?;
        if matches!(dst, Memory { .. }) {
            continue;
        }
        if view(dst)?.0 == base {
            return (d.mnemonic == "lea").then_some(Some(loc));
        }
    }
    (prior.len() <= 32).then_some(None)
}

// Track only the taken path after the unsigned guard. A sign
// extension from 32 bits preserves every proved index (at most 16383).
fn scheduled_selector(mut idx: Index, setup: &[Located]) -> Option<Index> {
    if setup.len() > 32 {
        return None;
    }
    for loc in setup.iter().rev() {
        let d = &loc.instruction;
        if d.modifier.is_some() || d.flow != Flow::Next {
            return None;
        }
        if d.mnemonic == "cdqe" {
            if idx.reg == 0 {
                idx.bits = 32;
            }
        } else if d.mnemonic == "movsxd"
            && let [dst, src] = d.operands.as_slice()
            && view(*dst) == Some((idx.reg, 64))
        {
            let (reg, 32) = view(*src)? else { return None };
            idx = Index { reg, bits: 32 };
        } else {
            selector_before(&mut idx, d)?;
        }
    }
    Some(idx)
}

/// MSVC image-base dispatch. Keep this separate from the signed-relative
/// solver: only a layout that can rebase both the load and every RVA may use it.
pub fn image_dispatch(g: &Graph, b: &Block, roots: &BTreeSet<u32>) -> Option<Proof> {
    guarded_image(g, b, roots, |_| false)
}

/// The dword load consumes the first image base. The ADD needs its own
/// independently verified base. The second LEA may reuse the index register.
pub fn reloaded_image(g: &Graph, b: &Block, roots: &BTreeSet<u32>) -> Option<Proof> {
    let [setup @ .., first, load, second, add, jump] = b.instructions.as_slice() else {
        return None;
    };
    if setup.len() > 1
        || [first, load, second, add, jump].map(|l| l.instruction.mnemonic)
            != ["lea", "mov", "lea", "add", "jmp"]
        || b.instructions
            .iter()
            .any(|l| l.instruction.modifier.is_some())
    {
        return None;
    }
    let [
        dst,
        Memory {
            base: Some(base),
            index: Some(index),
            scale: 4,
            displacement,
            bits: 32,
            segment: None,
            address_bits: 64,
        },
    ] = load.instruction.operands.as_slice()
    else {
        return None;
    };
    let [target @ Register { name, bits: 64 }] = jump.instruction.operands.as_slice() else {
        return None;
    };
    let [
        sum,
        Register {
            name: other,
            bits: 64,
        },
    ] = add.instruction.operands.as_slice()
    else {
        return None;
    };
    if base == index
        || *index == "rsp"
        || base != name
        || sum != target
        || other == name
        || [*base, *other].contains(&"rsp")
        || view(*dst)? != (view(*target)?.0, 32)
    {
        return None;
    }
    check_image_lea(first, base)?;
    check_image_lea(second, other)?;
    let table = u32::try_from(*displacement).ok()?;
    let guard = predecessor(g, b, roots)?;
    let (reg, 0) = integer_view(index, 64)? else {
        return None;
    };
    // Track the pre-load index independently. An unsigned dword
    // comparison needs a zero-extension witness for a 64-bit use.
    let (slots, producer, branch) = match setup {
        [ext] if ext.instruction.mnemonic == "cdqe" && reg == 0 => {
            bounded_index(Index { reg, bits: 32 }, &[], Some(guard))?
        }
        _ => {
            if let [copy] = setup {
                let [dst, src] = copy.instruction.operands.as_slice() else {
                    return None;
                };
                if copy.instruction.mnemonic != "mov"
                    || view(*dst)? != (reg, 32)
                    || view(*src)?.1 != 32
                {
                    return None;
                }
            }
            bounded_index(Index { reg, bits: 64 }, setup, Some(guard))?
        }
    };
    branch?;
    (g.range.begin_rva..g.range.end_rva)
        .contains(&table)
        .then_some(Proof {
            table,
            slots,
            producer,
            branch,
            remap: None,
            image_load: Some(load.rva),
        })
}

fn check_image_lea(lea: &Located, addr: &str) -> Option<()> {
    let [
        Register { name, bits: 64 },
        Memory {
            base: Some("rip"),
            index: None,
            address_bits: 64,
            segment: None,
            displacement,
            ..
        },
    ] = lea.instruction.operands.as_slice()
    else {
        return None;
    };
    if *name != addr
        || lea
            .rva
            .checked_add(lea.instruction.len.into())?
            .checked_add_signed(*displacement)?
            != 0
    {
        return None;
    }
    Some(())
}

// Walk backwards to every reaching definition, then require every
// visited block to be reachable from an actual definition. This permits
// loop invariants without letting an unseeded cycle prove itself.
fn inherited_base<'a>(
    g: &'a Graph,
    guard: &'a Block,
    roots: &BTreeSet<u32>,
    addr: &'static str,
    clear: impl Fn(&Block) -> bool,
    sources: &std::collections::BTreeMap<u32, u32>,
) -> Option<&'a Located> {
    let (_, prior) = guard.instructions.split_last()?;
    if let Some(lea) = image_base(prior, addr)? {
        return Some(lea);
    }
    let mut pending = vec![guard];
    let mut budget = 64usize;
    let mut links = std::collections::BTreeMap::<u32, Vec<u32>>::new();
    let mut seeds = Vec::new();
    let mut seen = BTreeSet::new();
    let mut anchor = None;
    while let Some(current) = pending.pop() {
        let at = current.begin_rva;
        if !seen.insert(at) {
            continue;
        }
        if at == g.range.begin_rva || !clear(current) {
            return None;
        }
        // A prior round decoded these targets as roots. Traverse only
        // a verified sole predecessor, never a detached or shared entry.
        if roots.contains(&at) {
            let site = *sources.get(&at)?;
            budget = budget.checked_sub(1)?;
            if g.edges().any(|e| e.target_rva == Some(i64::from(at))) {
                return None;
            }
            let pred = g
                .blocks
                .get(g.blocks.partition_point(|p| p.end_rva <= site))?;
            let (last, body) = pred.instructions.split_last()?;
            if last.rva != site
                || last.instruction.mnemonic != "jmp"
                || last.instruction.modifier.is_some()
                || !clear(pred)
                || !matches!(pred.edges.as_slice(),[e] if e.from_rva==site && e.kind==EdgeKind::Jump && e.resolution==Resolution::Indirect)
            {
                return None;
            }
            if let Some(lea) = image_base(body, addr)? {
                check_image_lea(lea, addr)?;
                anchor = Some(lea);
                seeds.push(at);
            } else {
                links.entry(pred.begin_rva).or_default().push(at);
                pending.push(pred);
            }
            continue;
        }
        let mut found = false;
        for pred in &g.blocks {
            let mut edges = pred
                .edges
                .iter()
                .filter(|e| e.target_rva == Some(i64::from(at)));
            let Some(edge) = edges.next() else { continue };
            budget = budget.checked_sub(1)?;
            let (last, body) = pred.instructions.split_last()?;
            if edges.next().is_some()
                || edge.resolution != Resolution::Block
                || last.rva != edge.from_rva
                || last.instruction.modifier.is_some()
                || !clear(pred)
            {
                return None;
            }
            let d = &last.instruction;
            let prior = match (d.flow, edge.kind) {
                (Flow::Next, EdgeKind::Fallthrough) if pred.end_rva == at => &pred.instructions[..],
                (Flow::Conditional, EdgeKind::Fallthrough)
                    if pred.end_rva == at && d.mnemonic.starts_with('j') =>
                {
                    body
                }
                (Flow::Conditional, EdgeKind::Taken)
                    if d.mnemonic.starts_with('j') && d.direct_target() == edge.target_rva =>
                {
                    body
                }
                (Flow::Jump, EdgeKind::Jump) if d.direct_target() == edge.target_rva => body,
                _ => return None,
            };
            found = true;
            if let Some(lea) = image_base(prior, addr)? {
                check_image_lea(lea, addr)?;
                anchor = Some(lea);
                seeds.push(at);
            } else {
                links.entry(pred.begin_rva).or_default().push(at);
                pending.push(pred);
            }
        }
        if !found {
            return None;
        }
    }
    while let Some(at) = seeds.pop() {
        if seen.remove(&at)
            && let Some(next) = links.remove(&at)
        {
            seeds.extend(next);
        }
    }
    if !seen.is_empty() {
        return None;
    }
    anchor
}

// The loaded offset and final target cannot be read or modified by
// scheduled work. Preserve every intervening instruction in the graph.
fn image_consumer(b: &Block) -> Option<(&[Located], &Located, &Located, &Located)> {
    let (jump, body) = b.instructions.split_last()?;
    let [target] = jump.instruction.operands.as_slice() else {
        return None;
    };
    let (out, 64) = view(*target)? else {
        return None;
    };
    let mut add = None;
    let mut base = None;
    for (n, loc) in body.iter().enumerate().rev().take(10) {
        let d = &loc.instruction;
        if d.modifier.is_some() || d.flow != Flow::Next {
            return None;
        }
        if d.operands
            .first()
            .copied()
            .and_then(view)
            .is_some_and(|(r, _)| r == out)
        {
            if let Some(sum) = add {
                return Some((&body[..n], loc, sum, jump));
            }
            if d.mnemonic != "add" {
                return None;
            }
            let (rhs, width) = view(*d.operands.get(1)?)?;
            // The add may accumulate the loaded RVA into the image base.
            // In that order require an adjacent load. After the add the
            // temporary can be reused, but the jump register must survive.
            if width == 64
                && let [prefix @ .., load] = &body[..n]
                && load.instruction.flow == Flow::Next
                && load.instruction.mnemonic == "mov"
                && let [
                    dst,
                    Memory {
                        base: Some(addr), ..
                    },
                ] = load.instruction.operands.as_slice()
                && view(*dst) == Some((rhs, 32))
                && integer_view(addr, 64) == Some((out, 0))
            {
                return Some((prefix, load, loc, jump));
            }
            base = Some(rhs);
            add = Some(loc);
            continue;
        }
        if vector_only(d)
            && d.operands.iter().all(|op| match op {
                Memory {
                    base: addr,
                    index,
                    address_bits: 64,
                    ..
                } => [addr, index].into_iter().flatten().all(|name| {
                    integer_view(name, 64).is_some_and(|(r, _)| r != out && Some(r) != base)
                }),
                Memory { .. } => false,
                Register {
                    bits: 128 | 256, ..
                }
                | Immediate { .. } => true,
                _ => false,
            })
        {
            continue;
        }
        if !matches!(
            d.mnemonic,
            "xor" | "mov" | "add" | "sub" | "and" | "or" | "nop"
        ) || !d.operands.iter().all(|&op| {
            matches!(op, Immediate { .. })
                || view(op).is_some_and(|(r, w)| r != out && Some(r) != base && w >= 32)
        }) {
            return None;
        }
    }
    None
}

/// The dispatch still needs a unique unsigned guard. Its base may be
/// materialized separately on each checked incoming path.
pub fn guarded_image(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    clear: impl Fn(&Block) -> bool,
) -> Option<Proof> {
    guarded_image_from_cases(g, b, roots, clear, &Default::default())
}

/// The caller supplies previously verified, unique switch predecessors
/// keyed by case RVA. Recheck them whenever the case graph changes.
pub fn guarded_image_from_cases(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    clear: impl Fn(&Block) -> bool,
    sources: &std::collections::BTreeMap<u32, u32>,
) -> Option<Proof> {
    image_with_base(g, b, roots, clear, sources, |_| false, None)
        .or_else(|| reloaded_image(g, b, roots))
}

/// A joined frame may have an independently established image-base fact
/// at the block entry. It supplies no information about the selector.
pub fn joined_image(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    clear: impl Fn(&Block) -> bool,
    image_at_entry: impl Fn(usize) -> bool,
) -> Option<Proof> {
    image_with_base(
        g,
        b,
        roots,
        clear,
        &Default::default(),
        image_at_entry,
        None,
    )
}

type IncomingFacts = std::collections::BTreeMap<u32, super::image_facts::State>;

/// Runtime sites can also compare against a small literal loaded in an
/// earlier block. Both the base and limit use the same must analysis.
pub fn runtime_image(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    clear: impl Fn(&Block) -> bool,
    facts: &IncomingFacts,
) -> Option<Proof> {
    let entry = facts.get(&b.begin_rva)?;
    image_with_base(
        g,
        b,
        roots,
        clear,
        &Default::default(),
        |r| entry[r] == Some(super::image_facts::Value::Base(0)),
        Some(facts),
    )
}

fn register_limit(
    idx: Index,
    guard: (&Block, bool),
    facts: &IncomingFacts,
) -> Option<(usize, u32, Option<u32>)> {
    use super::image_facts::{Value, entry_step};
    let (block, strict) = guard;
    let [prior @ .., cmp, branch] = block.instructions.as_slice() else {
        return None;
    };
    let ins = &cmp.instruction;
    if ins.mnemonic != "cmp" || ins.modifier.is_some() || ins.flow != Flow::Next {
        return None;
    }
    let [lhs, rhs] = ins.operands.as_slice() else {
        return None;
    };
    let (r, width) = view(*lhs)?;
    let (other, w) = view(*rhs)?;
    if r != idx.reg
        || r == other
        || width != w
        || !matches!(width, 32 | 64)
        || width < idx.bits && !small_dword_index(prior, r)
    {
        return None;
    }
    let mut state = *facts.get(&block.begin_rva)?;
    for loc in prior {
        entry_step(&mut state, loc);
    }
    let Value::Limit(cap) = state[other]? else {
        return None;
    };
    let slots = usize::from(cap) + usize::from(!strict);
    (1..=16384)
        .contains(&slots)
        .then_some((slots, cmp.rva, Some(branch.rva)))
}

fn image_with_base(
    g: &Graph,
    b: &Block,
    roots: &BTreeSet<u32>,
    clear: impl Fn(&Block) -> bool,
    sources: &std::collections::BTreeMap<u32, u32>,
    image_at_entry: impl Fn(usize) -> bool,
    facts: Option<&IncomingFacts>,
) -> Option<Proof> {
    let (prefix, load, add, jump) = image_consumer(b)?;
    let (prefix, remap) = match prefix {
        [rest @ .., map]
            if map.instruction.mnemonic == "movzx"
                && matches!(
                    map.instruction.operands.as_slice(),
                    [
                        _,
                        Memory {
                            index: Some(_),
                            bits: 8,
                            ..
                        }
                    ]
                ) =>
        {
            (rest, Some(map))
        }
        _ => (prefix, None),
    };
    if load.instruction.mnemonic != "mov"
        || add.instruction.mnemonic != "add"
        || jump.instruction.mnemonic != "jmp"
    {
        return None;
    }
    let guard = predecessor(g, b, roots);
    let [
        dst,
        Memory {
            base: Some(addr),
            index: Some(index),
            scale: 4,
            address_bits: 64,
            segment: None,
            displacement: offset,
            bits: 32,
        },
    ] = load.instruction.operands.as_slice()
    else {
        return None;
    };
    let base = Register {
        name: addr,
        bits: 64,
    };
    let (br, 64) = view(base)? else { return None };
    // image_base proves the entire prefix preserves the entry fact.
    let local = image_base(prefix, addr)?;
    let propagated = local.is_none() && image_at_entry(br) && clear(b);
    let lea = if propagated {
        None
    } else {
        let loc = match local {
            Some(loc) => loc,
            None => inherited_base(g, guard?.0, roots, addr, &clear, sources)?,
        };
        if loc.instruction.mnemonic != "lea" || loc.instruction.modifier.is_some() {
            return None;
        }
        check_image_lea(loc, addr)?;
        Some(loc.rva)
    };
    // Preserve the adjacent reload proof only for the exact original
    // shape. Scheduled operations must pass the full register slice.
    let (setup, extend) = match prefix {
        [prior @ .., base, ext] if Some(base.rva) == lea && ext.instruction.mnemonic == "cdqe" => {
            (prior, true)
        }
        [prior @ .., base] if Some(base.rva) == lea => (prior, false),
        _ => (prefix, false),
    };
    let [m, a, j] = [load, add, jump].map(|v| &v.instruction);
    if [m, a, j].iter().any(|d| d.modifier.is_some())
        || [m.mnemonic, a.mnemonic, j.mnemonic] != ["mov", "add", "jmp"]
    {
        return None;
    }
    let (dr, 32) = view(*dst)? else { return None };
    let idx = view(Register {
        name: index,
        bits: 64,
    })?
    .0;
    let [target] = j.operands.as_slice() else {
        return None;
    };
    let table = u32::try_from(*offset).ok()?;
    let [lhs, rhs] = a.operands.as_slice() else {
        return None;
    };
    let sum = (view(*lhs)?, view(*rhs)?);
    if br == idx
        || br == dr
        || lhs != target
        || !(sum == ((dr, 64), (br, 64)) || sum == ((br, 64), (dr, 64)))
        || !(g.range.begin_rva..g.range.end_rva).contains(&table)
    {
        return None;
    }
    // The byte remap consumes the guarded selector and may write
    // a different register for the final dword load.
    let selector = if let Some(map) = remap {
        let [
            dest,
            Memory {
                base: Some(r),
                index: Some(i),
                scale: 1,
                address_bits: 64,
                segment: None,
                bits: 8,
                ..
            },
        ] = map.instruction.operands.as_slice()
        else {
            return None;
        };
        if map.instruction.modifier.is_some() || view(*dest)? != (idx, 32) {
            return None;
        }
        let name = if *r == *addr {
            *i
        } else if *i == *addr {
            *r
        } else {
            return None;
        };
        view(Register { name, bits: 64 })?.0
    } else {
        idx
    };
    if selector == br || (extend && (selector != 0 || br == 0)) {
        return None;
    }
    // CDQE sign extends EAX. The unsigned bound below is at most
    // 16384, so every accepted value is unchanged by sign extension.
    let index = Index {
        reg: selector,
        bits: if extend { 32 } else { 64 },
    };
    let (slots, producer, branch) = bounded_index(index, setup, guard)
        .or_else(|| {
            if !setup.is_empty() {
                return None;
            }
            register_limit(index, guard?, facts?)
        })
        .or_else(|| {
            // MSVC can schedule the image base before a masked selector.
            // CDQE preserves the low, nonnegative values of the proved mask.
            let (last, prior) = setup.split_last()?;
            let d = &last.instruction;
            if selector != 0 || d.mnemonic != "cdqe" || d.modifier.is_some() || d.flow != Flow::Next
            {
                return None;
            }
            bounded_index(Index { reg: 0, bits: 32 }, prior, None)
        })
        .or_else(|| finite_selector(selector, setup))
        .or_else(|| {
            let idx = scheduled_selector(index, setup)?;
            bounded_index(idx, &[], guard)
                .or_else(|| predecessor_width(g, roots, guard?, idx, &clear))
                .or_else(|| shared_guards(g, b, idx, roots, &clear))
        })
        .or_else(|| {
            // Match the exact stack slot, including its width. The only
            // permitted gap is the independently verified image LEA.
            // No intervening instruction may write memory or change RSP.
            let (pred, strict) = guard?;
            let reload = match setup {
                [reload] => reload,
                [first, reload] if Some(first.rva) == lea && br != 4 => reload,
                _ => return None,
            };
            let [.., cmp, branch] = pred.instructions.as_slice() else {
                return None;
            };
            let d = &reload.instruction;
            let [
                reg,
                slot @ Memory {
                    base: Some("rsp"),
                    index: None,
                    address_bits: 64,
                    segment: None,
                    bits,
                    ..
                },
            ] = d.operands.as_slice()
            else {
                return None;
            };
            let [
                source,
                Immediate {
                    raw,
                    encoded_bits,
                    sign_extended,
                },
            ] = cmp.instruction.operands.as_slice()
            else {
                return None;
            };
            let (r, width) = view(*reg)?;
            if r != selector
                || !matches!(
                    (d.mnemonic, width, *bits),
                    ("mov", 32, 32) | ("mov", 64, 64) | ("movsxd", 64, 32)
                )
                || d.modifier.is_some()
                || cmp.instruction.mnemonic != "cmp"
                || cmp.instruction.modifier.is_some()
                || slot != source
                || (*sign_extended && *encoded_bits == 8 && *raw >= 128)
            {
                return None;
            }
            let n = raw.checked_add(u64::from(!strict))?;
            (1..=16384)
                .contains(&n)
                .then_some((n as usize, cmp.rva, Some(branch.rva)))
        })?;
    // The external-reference check must cover the entire guard block.
    let producer = if branch.is_none() && !propagated {
        // Exclude outside entries after either required definition.
        local?;
        producer.min(lea?)
    } else {
        producer
    };
    let (slots, remap) = if let Some(map) = remap {
        let Memory { displacement, .. } = map.instruction.operands[1] else {
            return None;
        };
        let distance = u32::try_from(displacement).ok()?.checked_sub(table)?;
        if !distance.is_multiple_of(4) || !(4..=1024).contains(&distance) {
            return None;
        }
        ((distance / 4) as usize, Some((map.rva, slots as u32)))
    } else {
        (slots, None)
    };
    Some(Proof {
        image_load: Some(load.rva),
        remap,
        table,
        slots,
        producer,
        branch,
    })
}

// A scheduler may materialize the table before the final index copy.
// Include the LEA in the backward slice so it cannot overwrite the
// source of that copy. Keep all intervening writes off the table base.
fn scheduled_index(b: &Block) -> Option<(u32, usize, &[Located])> {
    let [setup @ .., load, add, jump] = b.instructions.as_slice() else {
        return None;
    };
    for (n, lea) in setup.iter().enumerate().rev().take(8) {
        let Some((table, idx)) = relative_dispatch(lea, load, add, jump) else {
            continue;
        };
        let base = view(lea.instruction.operands[0])?.0;
        for ins in &setup[n + 1..] {
            let op = &ins.instruction;
            if !matches!(op.mnemonic, "mov" | "movzx") || view(*op.operands.first()?)?.0 == base {
                return None;
            }
        }
        return Some((table, idx, setup));
    }
    None
}

// Explicitly flag-neutral operations whose destination cannot overlap
// the tracked GPR. Resolve byte aliases, including AH, before skipping.
fn independent_write(d: &Decoded, reg: usize) -> bool {
    match d.operands.first() {
        Some(Register { name, bits }) if *bits == 8 && d.mnemonic.starts_with("set") => {
            integer_view(name, *bits).is_some_and(|(dst, _)| dst != reg)
        }
        Some(Memory { .. }) if d.mnemonic.starts_with("set") => true,
        Some(Register { bits: 128, .. } | Memory { .. }) => matches!(
            d.mnemonic,
            "movaps"
                | "movups"
                | "movdqa"
                | "movdqu"
                | "movhps"
                | "movlps"
                | "movss"
                | "movsd"
                | "pxor"
                | "xorps"
                | "xorpd"
        ),
        _ => false,
    }
}

// Track a zero-extended index through direct predecessors. Every incoming
// edge must establish the width. Detached roots, calls, cycles and budget
// exhaustion all stop this check. This is local layout evidence only.
fn narrow_index(
    g: &Graph,
    roots: &BTreeSet<u32>,
    b: &Block,
    prior: &[Located],
    idx: Index,
    budget: &mut usize,
) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    for l in prior.iter().rev().take(32) {
        let i = &l.instruction;
        if i.modifier.is_some() || i.flow != Flow::Next {
            return false;
        }
        if independent_write(i, idx.reg) || matches!(i.mnemonic, "cmp" | "test" | "nop") {
            continue;
        }
        if !matches!(
            i.mnemonic,
            "mov"
                | "movzx"
                | "movsx"
                | "lea"
                | "add"
                | "sub"
                | "and"
                | "xor"
                | "or"
                | "inc"
                | "dec"
        ) {
            return false;
        }
        let Some(&dst) = i.operands.first() else {
            return false;
        };
        if matches!(dst, Memory { .. }) {
            continue;
        }
        let Some((r, w)) = view(dst) else {
            return false;
        };
        if r != idx.reg {
            continue;
        }
        if w < 32 {
            return false;
        }
        return (w == 32 && idx.bits >= 32)
            || (i.mnemonic == "movzx"
                && matches!(i.operands.get(1),Some(Register{bits,..}|Memory{bits,..}) if *bits<=idx.bits));
    }
    if prior.len() > 32 || b.begin_rva == g.range.begin_rva || roots.contains(&b.begin_rva) {
        return false;
    }
    let mut seen = false;
    for from in &g.blocks {
        for edge in &from.edges {
            if edge.target_rva != Some(b.begin_rva.into()) {
                continue;
            }
            if edge.resolution != Resolution::Block || edge.kind == EdgeKind::Call {
                return false;
            }
            let Some((last, body)) = from.instructions.split_last() else {
                return false;
            };
            let before = match last.instruction.flow {
                Flow::Next => from.instructions.as_slice(),
                Flow::Jump | Flow::Conditional
                    if last.instruction.direct_target().is_some()
                        && !last.instruction.mnemonic.starts_with("loop") =>
                {
                    body
                }
                _ => return false,
            };
            if !narrow_index(g, roots, from, before, idx, budget) {
                return false;
            }
            seen = true;
        }
    }
    seen
}

// A comparison can delimit a candidate data extent without proving the
// runtime index. In particular, a narrow compare does not constrain upper
// bits, and a reload need not see the compared value. Never return a Proof.
pub fn layout_extent(g: &Graph, b: &Block, roots: &BTreeSet<u32>) -> Option<(u32, usize)> {
    let (table, reg, setup) = table_use(b)
        .or_else(|| scheduled_index(b))
        .or_else(|| scheduled_consumer(b))?;
    let (guard, strict) = predecessor(g, b, roots)?;
    let (_, prior) = guard.instructions.split_last()?;
    let mut idx = Index { reg, bits: 64 };
    let mut reload = None;
    for (n, l) in setup
        .iter()
        .rev()
        .chain(prior.iter().rev())
        .take(32)
        .enumerate()
    {
        let d = &l.instruction;
        if d.modifier.is_some() || d.flow != Flow::Next {
            return None;
        }
        if d.mnemonic == "cmp" {
            let [
                operand,
                Immediate {
                    raw,
                    encoded_bits,
                    sign_extended,
                },
            ] = d.operands.as_slice()
            else {
                return None;
            };
            if *sign_extended && *encoded_bits == 8 && *raw >= 128 {
                return None;
            }
            if n < setup.len() {
                return None;
            }
            if let Some(m) = reload {
                if *operand != m {
                    return None;
                }
            } else {
                let (reg, bits) = view(*operand)?;
                if reg != idx.reg {
                    return None;
                }
                if bits < idx.bits
                    && !narrow_index(
                        g,
                        roots,
                        guard,
                        &prior[..prior.len() - 1 - (n - setup.len())],
                        Index { reg, bits },
                        &mut 16,
                    )
                {
                    return None;
                }
            }
            let n = raw.checked_add(u64::from(!strict))?;
            return (2..=16384).contains(&n).then_some((table, n as usize));
        }
        if reload.is_some() {
            return None;
        }
        if independent_write(d, idx.reg) {
            continue;
        }
        if let [
            dst,
            m @ Memory {
                base: Some(base),
                index: None,
                address_bits: 64,
                segment: None,
                ..
            },
        ] = d.operands.as_slice()
            && *base != "rip"
            && matches!(d.mnemonic, "movzx" | "mov")
            && view(*dst)?.0 == idx.reg
            && view(*dst)?.1 >= 32
            && n < setup.len()
        {
            reload = Some(*m);
        } else {
            idx.before(d)?;
        }
    }
    None
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_image_dispatch.rs"]
mod image_tests;
