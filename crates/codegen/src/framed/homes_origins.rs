//! Entry-relative register origins for fixed-layout frame verification.
//! Normalized operands below are analysis views only. Selection and both
//! encoders continue to use the original operands and instruction offsets.
use super::*;
use std::ops::Range;
#[path = "leaf_outputs.rs"]
mod leaf_outputs;
#[path = "local_cursor.rs"]
mod local_cursor;
#[path = "scalar_lanes.rs"]
mod scalar_lanes;
use scalar_lanes::Lanes;

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_origins_choice.rs"]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
pub(super) enum Origin {
    #[default]
    Other,
    Stack(i32),
    // Every possible stack value was checked individually at the join.
    // No unique address remains for a load, store, or definite summary.
    PairedChoice,
    // Inclusive envelope of possible local bases. A non-frame arm may
    // also reach this point. Never a definite address or write witness.
    LocalChoice(i32, i32),
    // A non-stack value or this one checked stack offset. Only a pure
    // read can use the offset, and it must stay a paired obligation.
    MaybeStack(i32),
    Mixed,
}

impl Origin {
    pub(super) fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Mixed }
    }
    fn paired(self, frame: &Frame) -> bool {
        match self {
            Self::Other | Self::PairedChoice | Self::MaybeStack(_) | Self::LocalChoice(..) => true,
            Self::Stack(at) => {
                (at >= -frame.size() && at < frame.private_end())
                    || at
                        .checked_add(1)
                        .is_some_and(|end| equivalence::paired_home(frame, at, end))
            }
            Self::Mixed => false,
        }
    }
    fn merge(self, other: Self, frame: &Frame, opaque: bool) -> Self {
        if opaque && self != other && self.paired(frame) && other.paired(frame) {
            match (self, other) {
                (Self::Stack(x) | Self::MaybeStack(x), Self::Other)
                | (Self::Other, Self::Stack(x) | Self::MaybeStack(x)) => Self::MaybeStack(x),
                (Self::MaybeStack(x), Self::Stack(y)) | (Self::Stack(y), Self::MaybeStack(x))
                    if x == y =>
                {
                    Self::MaybeStack(x)
                }
                _ => Self::PairedChoice,
            }
        } else {
            self.join(other)
        }
    }
    fn bases(self) -> Option<(i32, i32)> {
        match self {
            Self::Stack(x) | Self::MaybeStack(x) => Some((x, x)),
            Self::LocalChoice(lo, hi) => Some((lo, hi)),
            _ => None,
        }
    }
    // Only the final paired walk may widen a read. If any alternative
    // falls outside the private frame, retain the old opaque choice.
    fn merge_local(self, other: Self, frame: &Frame) -> Self {
        let joined = self.merge(other, frame, true);
        if joined != Self::PairedChoice {
            return joined;
        }
        if self == Self::Other && matches!(other, Self::LocalChoice(..)) {
            return other;
        }
        if other == Self::Other && matches!(self, Self::LocalChoice(..)) {
            return self;
        }
        if let (Some((a, b)), Some((c, d))) = (self.bases(), other.bases()) {
            let (lo, hi) = (a.min(c), b.max(d));
            if hi
                .checked_add(1)
                .is_some_and(|end| frame.owns_local(lo, end))
            {
                return Self::LocalChoice(lo, hi);
            }
        }
        joined
    }
    fn offset(self, n: i64) -> Result<Self> {
        match self {
            Self::Stack(x) => Ok(Self::Stack(
                i32::try_from(i64::from(x) + n).context("stack origin overflow")?,
            )),
            Self::PairedChoice | Self::MaybeStack(_) | Self::LocalChoice(..) if n != 0 => {
                Ok(Self::Mixed)
            }
            _ => Ok(self),
        }
    }
}

pub(super) type State = [Origin; 16];

pub(super) fn reg(op: Operand) -> Option<usize> {
    reg_num(op).map(usize::from)
}

// A register CMOV followed by a return (possibly via MOV RAX, dst)
// preserves both addresses. No condition is assumed. The paired caller
// must still validate the whole displaced read including its width.
pub(super) fn selected_return(
    frame: &Frame,
    state: &State,
    suffix: &[cfg::Located],
) -> Option<(usize, Origin)> {
    let (select, tail) = suffix.split_first()?;
    let i = &select.instruction;
    if i.flow != Flow::Next || !i.mnemonic.starts_with("cmov") || i.modifier.is_some() {
        return None;
    }
    let [
        dst @ Register { bits: 64, .. },
        src @ Register { bits: 64, .. },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    let (r, t) = (reg(*dst)?, reg(*src)?);
    if r == 4 || t == 4 {
        return None;
    }
    let (ret, moves) = tail.split_last()?;
    if ret.instruction.flow != Flow::Return
        || ret.instruction.mnemonic != "ret"
        || !ret.instruction.operands.is_empty()
        || ret.instruction.modifier.is_some()
    {
        return None;
    }
    match moves {
        [] if r == 0 => {}
        [copy]
            if copy.instruction.mnemonic == "mov"
                && copy.instruction.modifier.is_none()
                && matches!(copy.instruction.operands.as_slice(), [Register {name:"rax",bits:64},from] if from == dst) =>
            {}
        _ => return None,
    }
    let (Origin::Stack(a), Origin::Stack(b)) = (state[r], state[t]) else {
        return None;
    };
    let (lo, hi) = (a.min(b), a.max(b));
    let end = hi.checked_add(1)?;
    (frame.owns_local(lo, end) || equivalence::paired_home(frame, lo, end))
        .then_some((r, Origin::LocalChoice(lo, hi)))
}

fn address(frame: &Frame, state: &State, op: Operand) -> Result<Option<i32>> {
    let Memory {
        base,
        index,
        segment,
        address_bits,
        displacement,
        ..
    } = op
    else {
        return Ok(None);
    };
    let id = |name| integer_view(name, u16::from(address_bits)).map(|(r, _)| r);
    let from = |r| match r {
        4 => Origin::Stack(-frame.size()),
        5 if frame.frame_pointer.is_some() => Origin::Stack(frame.frame_pointer.unwrap()),
        _ => state[r],
    };
    let base = base.and_then(id);
    let idx = index.and_then(id);
    // Ordinary indexed RSP accesses have already passed the bounds verifier.
    if idx.is_some_and(|r| from(r) != Origin::Other) {
        bail!("stack-derived index")
    }
    let Some(r) = base else { return Ok(None) };
    if (r == 4 || (r == 5 && frame.frame_pointer.is_some()))
        && !matches!(op, Memory { bits: 0, .. })
    {
        return Ok(None);
    }
    match from(r).offset(i64::from(displacement))? {
        Origin::Other => Ok(None),
        Origin::Mixed | Origin::PairedChoice | Origin::MaybeStack(_) | Origin::LocalChoice(..) => {
            bail!("conflicting stack origins")
        }
        Origin::Stack(at) => {
            ensure!(
                segment.is_none() && address_bits == 64 && index.is_none(),
                "unbounded stack alias"
            );
            Ok(Some(at))
        }
    }
}

pub(super) type Spills = provenance::Fields<Origin>;

// A page/bit index is not a usable copy of the original pointer. Require
// both halves of the split and bound the scaled address in one image
// section before releasing the stack origin. All instructions, flags
// and memory effects are still processed normally.
pub(super) fn projected_index(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    block: &cfg::Block,
    code: &[cfg::Located],
    state: &State,
) -> Option<usize> {
    projected_word(a, g, block, code, state).map(|(bit, _)| bit)
}

// Return the exact LEA site whose result points to eight bytes in
// mapped image data. A path must actually execute it to gain the fact.
pub(super) fn projected_word(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    block: &cfg::Block,
    code: &[cfg::Located],
    state: &State,
) -> Option<(usize, u32)> {
    let (bit, base, pc, max) = projection(code)?;
    if !matches!(state[bit], Origin::Stack(_)) || base == 4 || base == bit {
        return None;
    }
    let start = structural::image_base_before(g, block, pc, base)?;
    let end = start.checked_add(max)?;
    let headers = &a.map().headers;
    let section = headers.section(start)?;
    (!section.executable && end < headers.image_size && section.contains(end)).then_some((bit, pc))
}

pub(super) fn projection(code: &[cfg::Located]) -> Option<(usize, usize, u32, u32)> {
    use Operand::Immediate;
    let mut seq = code.iter();
    let mut take = |name: &str| {
        let l = seq.next()?;
        let i = &l.instruction;
        (i.mnemonic == name && i.modifier.is_none() && i.flow == Flow::Next)
            .then_some((l.rva, i.operands.as_slice()))
    };
    let (
        _,
        [
            dst @ Register { bits: 64, .. },
            Immediate { raw: shift, .. },
        ],
    ) = take("shr")?
    else {
        return None;
    };
    let bit = reg(*dst)?;
    if matches!(bit, 4 | 5) || !(1..64).contains(shift) {
        return None;
    }
    if code.get(1)?.instruction.mnemonic == "lea" {
        let (_, [d @ Register { bits: 64, .. }, base_mem!("rip", _, _)]) = take("lea")? else {
            return None;
        };
        if matches!(reg(*d)?, 4 | 5) || reg(*d)? == bit {
            return None;
        }
    }
    let (
        _,
        [
            low @ Register { bits: 32, .. },
            Immediate {
                raw: mask,
                encoded_bits: 32,
                ..
            },
        ],
    ) = take("and")?
    else {
        return None;
    };
    let (_, [copy @ Register { bits: 32, .. }, src]) = take("mov")? else {
        return None;
    };
    let (_, [word @ Register { bits: 64, .. }, Immediate { raw: 6, .. }]) = take("shr")? else {
        return None;
    };
    let (_, [index, Immediate { raw: 63, .. }]) = take("and")? else {
        return None;
    };
    let (
        pc,
        [
            address @ Register { bits: 64, .. },
            Memory {
                base: Some(base),
                index: Some(idx),
                scale: 8,
                segment: None,
                address_bits: 64,
                displacement: 0,
                ..
            },
        ],
    ) = take("lea")?
    else {
        return None;
    };
    let word_id = reg(*word)?;
    let base_id = integer_view(base, 64)?.0;
    if reg(*low)? != bit
        || src != low
        || index != low
        || reg(*copy)? != word_id
        || matches!(word_id, 4 | 5)
        || word_id == bit
        || word_id == base_id
        || integer_view(idx, 64)?.0 != word_id
        || matches!(reg(*address)?, 4 | 5)
        || reg(*address)? == bit
    {
        return None;
    }
    let (_, [base_mem!(hint, disp, _)]) = take("prefetchw")? else {
        return None;
    };
    if integer_view(hint, 64)?.0 != reg(*address)? {
        return None;
    }
    let max = u32::try_from(*mask)
        .ok()?
        .checked_shr(6)?
        .checked_mul(8)?
        .checked_add(u32::try_from(*disp).ok()?)?
        .checked_add(7)?;
    Some((bit, base_id, pc, max))
}

// MSVC mixes the address of a local with two sampled words, then publishes
// a masked value and its complement. Check every use through RET. A mask
// alone cannot rule out a later dereference of the derived value.
fn scalar_mix(
    frame: &Frame,
    slot: i32,
    code: &[cfg::Located],
    tail: &[cfg::Located],
) -> Option<[u32; 2]> {
    use Operand::Immediate;
    let [
        load,
        address,
        shift,
        high,
        low,
        mix,
        mask,
        apply,
        fallback,
        compare,
        select,
        store,
    ] = code
    else {
        return None;
    };
    let [restore, invert, complement, release @ ..] = tail else {
        return None;
    };
    if !code
        .iter()
        .chain(&tail[..3])
        .all(|l| l.instruction.flow == Flow::Next && l.instruction.modifier.is_none())
    {
        return None;
    }
    let rax = Register {
        name: "rax",
        bits: 64,
    };
    let rcx = Register {
        name: "rcx",
        bits: 64,
    };
    let rbx = Register {
        name: "rbx",
        bits: 64,
    };
    let eax = Register {
        name: "eax",
        bits: 32,
    };
    let plain = |l: &cfg::Located, op: &str, args: &[Operand]| {
        l.instruction.mnemonic == op && l.instruction.operands == args
    };
    let local = |l: &cfg::Located, op: &str, dst, width| {
        let [d, base_mem!("rbp", disp, bits)] = l.instruction.operands.as_slice() else {
            return None;
        };
        (l.instruction.mnemonic == op && *d == dst && *bits == width)
            .then_some(frame.frame_pointer?.checked_add(*disp)?)
    };
    let owned = |at: i32| {
        at.checked_add(8).is_some_and(|end| {
            frame.owns_local(at, end) || equivalence::paired_home(frame, at, end)
        })
    };
    let sample = local(load, "mov", eax, 32)?;
    let literal = |l: &cfg::Located| {
        let [
            d,
            Immediate {
                raw,
                encoded_bits: 64,
                ..
            },
        ] = l.instruction.operands.as_slice()
        else {
            return None;
        };
        (l.instruction.mnemonic == "mov" && *d == rcx).then_some(*raw)
    };
    if !owned(slot)
        || !owned(sample)
        || sample.abs_diff(slot) < 8
        || local(address, "lea", rcx, 0)? != slot
        || shift.instruction.mnemonic != "shl"
        || !matches!(shift.instruction.operands.as_slice(),[d,Immediate{raw:32,..}] if *d==rax)
        || local(high, "xor", rax, 64)? != sample
        || local(low, "xor", rax, 64)? != slot
        || !plain(mix, "xor", &[rax, rcx])
        || literal(mask)? != 0xffff_ffff_ffff
        || !plain(apply, "and", &[rax, rcx])
        || literal(fallback)? > 0xffff_ffff_ffff
        || !plain(compare, "cmp", &[rax, rbx])
        || !plain(select, "cmove", &[rax, rcx])
        || frame.home_restore(&restore.instruction) != Some(3)
        || !plain(invert, "not", &[rax])
        || release.len() != 3
        || frame.saved.as_slice() != [5]
        || frame
            .epilogue(&[
                &release[0].instruction,
                &release[1].instruction,
                &release[2].instruction,
            ])
            .ok()?
            != 0
    {
        return None;
    }
    let sink = |l: &cfg::Located| {
        let [base_mem!("rip", disp, 64), src] = l.instruction.operands.as_slice() else {
            return None;
        };
        if l.instruction.mnemonic != "mov" || *src != rax {
            return None;
        }
        l.rva
            .checked_add(l.instruction.len.into())?
            .checked_add_signed(*disp)
    };
    let pair = [sink(store)?, sink(complement)?];
    (pair[0].abs_diff(pair[1]) >= 8).then_some(pair)
}

fn terminal_mix(
    a: &Analyzer<'_>,
    frame: &Frame,
    g: &cfg::Graph,
    block: &cfg::Block,
    slot: i32,
    pc: u32,
) -> Option<()> {
    let last = g.blocks.last()?;
    let [edge] = block.edges.as_slice() else {
        return None;
    };
    if edge.resolution != cfg::Resolution::Block
        || edge.target_rva != Some(i64::from(last.begin_rva))
        || block.end_rva != last.begin_rva
        || !last.edges.is_empty()
        || g.exception.is_some()
        || last.end_rva != g.range.end_rva
    {
        return None;
    }
    let code = block.instructions.last_chunk::<12>()?;
    if code[5].rva != pc {
        return None;
    }
    for data in scalar_mix(frame, slot, code, &last.instructions)? {
        let section = a.map().headers.section(data)?;
        if section.executable || !section.contains(data.checked_add(7)?) {
            return None;
        }
    }
    Some(())
}

// Delay failure for register-only arithmetic. Mixed is not an address:
// any later dereference, escape or unproved argument still fails closed.
pub(super) fn opaque_registers(loc: &cfg::Located, state: &mut State) -> bool {
    let i = &loc.instruction;
    if i.flow != Flow::Next
        || i.modifier.is_some()
        || i.operands.is_empty()
        || (i.mnemonic != "lea"
            && !i
                .operands
                .iter()
                .all(|o| matches!(o, Register { .. } | Operand::Immediate { .. })))
    {
        return false;
    }
    let marked = state
        .iter()
        .enumerate()
        .fold(0u16, |m, (r, v)| m | (u16::from(*v != Origin::Other) << r));
    let Some((written, dependent)) = ir::lowering::pattern(loc.rva, i, false)
        .ok()
        .and_then(|p| p.register_dependencies(marked))
    else {
        return false;
    };
    if written == 0 {
        return false;
    }
    for (n, v) in state.iter_mut().enumerate() {
        if written & (1 << n) != 0 {
            *v = if dependent & (1 << n) != 0 {
                Origin::Mixed
            } else {
                Origin::Other
            };
        }
    }
    true
}

// A forward REP STOS of a constant size can touch only the
// proved local interval. Count and store must share a basic block.
// Do not credit initialization or forget the resulting RDI alias.
fn private_fill_end(
    frame: &Frame,
    code: &[cfg::Located],
    state: &State,
    spills: &Spills,
) -> Option<i32> {
    let [count, store] = code.last_chunk::<2>()?;
    let i = &store.instruction;
    let width = i32::from(i.repeat_width()?);
    let [
        Register {
            name: "ecx",
            bits: 32,
        },
        Operand::Immediate {
            raw,
            encoded_bits: 32,
            sign_extended: false,
        },
    ] = count.instruction.operands.as_slice()
    else {
        return None;
    };
    let Origin::Stack(lo) = state[7] else {
        return None;
    };
    if !matches!(i.mnemonic, "stosb" | "stosw" | "stosd" | "stosq")
        || count.instruction.mnemonic != "mov"
        || count.instruction.modifier.is_some()
        || count.instruction.flow != Flow::Next
        || count.rva.checked_add(count.instruction.len.into())? != store.rva
        || state[0] != Origin::Other
        || state[1] != Origin::Other
        || state[6] != Origin::Other
        || !frame.saved.contains(&7)
        || lo.checked_add(frame.size())? < 32
    {
        return None;
    }
    let bytes = i32::try_from(*raw).ok()?.checked_mul(width)?;
    let end = lo.checked_add(bytes)?;
    (frame.owns_local(lo, end)
        && spills
            .keys()
            .all(|&slot| !provenance::overlaps(slot, lo, end)))
    .then_some(end)
}

pub(super) fn private_slot(frame: &Frame, slot: i32, reserved: i32) -> bool {
    frame.size() % 16 == 8
        && reserved >= 32
        && frame.usable() >= reserved as u32
        && slot
            .checked_add(8)
            .is_some_and(|end| frame.owns_local(slot, end))
        && slot + frame.size() >= reserved
        && (slot + frame.size()) % 8 == 0
}

// RBP is implicit in the frame descriptor, so State alone misses the
// physical alias. A callee may observe it even if this caller never
// materializes it into another register.
fn spill_registers(frame: &Frame, state: &State, preserves: impl FnOnce(&State) -> bool) -> bool {
    let mut physical = *state;
    if let Some(base) = frame.frame_pointer {
        if physical[5] != Origin::Other && physical[5] != Origin::Stack(base) {
            return false;
        }
        physical[5] = Origin::Stack(base);
    }
    let mut needs_summary = false;
    for (r, v) in physical.iter().enumerate() {
        match v {
            Origin::Other => (),
            Origin::Stack(_) => needs_summary |= !matches!(r, 0 | 1 | 2 | 8 | 9 | 10 | 11),
            _ => return false,
        }
    }
    !needs_summary || preserves(&physical)
}

// A paired relocation replays the same memory access. A CMP or TEST
// with memory on the left only updates flags, so it cannot overwrite a
// live spill or propagate its value into a register. The address walk
// still checks index origins and normalizes all known stack aliases.
fn paired_spill_read(frame: &Frame, state: &State, i: &Decoded, mem: Operand) -> bool {
    let compare = matches!(i.mnemonic, "cmp" | "test");
    let scalar_load = i.mnemonic == "mov"
        && i.flow == Flow::Next
        && matches!(
            i.operands.as_slice(),
            [Register { bits: 32 | 64, .. }, Memory { .. }]
        );
    i.modifier.is_none()
        && (compare || !matches!(i.operands.first(), Some(Memory { .. })))
        && matches!(
            mem,
            Memory {
                base: Some(b),
                segment: None,
                address_bits: 64,
                ..
            } if frame.entry_base(b).is_none()
                && (b != "rbp" || compare || scalar_load)
                && integer_view(b, 64).is_some_and(|(r, _)| state[r] == Origin::Other)
        )
}

// An external scalar store may alias any live pointer spill. In the
// paired retry we can replay the store without a disjointness claim if
// no reachable instruction reads a disputed slot, and calls with live
// spill state use the opaque barrier. Never infer an output or reload.
fn external_update(frame: &Frame, state: &State, i: &Decoded) -> bool {
    let Some(Memory {
        base: Some(base),
        index: None,
        segment: None,
        address_bits: 64,
        bits: 8 | 16 | 32 | 64,
        ..
    }) = i.operands.first()
    else {
        return false;
    };
    i.flow == Flow::Next
        && i.modifier.is_none()
        && matches!(i.mnemonic, "mov" | "inc" | "dec" | "add" | "sub")
        && frame.entry_base(base).is_none()
        && integer_view(base, 64).is_some_and(|(r, _)| state[r] == Origin::Other)
}

#[derive(Default)]
struct BufferReplay {
    disputed: BTreeSet<i32>,
    loads: BTreeSet<(i32, i32)>,
}

// Keep observations from every traversal of a site. The reaching
// mask follows control flow, unlike the precise pointer map that is
// cleared by opaque calls. No later store earns a kill here.
#[derive(Default)]
struct HomeAccesses {
    stores: BTreeMap<u32, u8>,
    reads: BTreeMap<u32, u8>,
}

impl HomeAccesses {
    fn advance(&self, pc: u32, reaching: &mut u8) -> Result<()> {
        ensure!(
            self.reads
                .get(&pc)
                .is_none_or(|mask| *mask & *reaching == 0),
            "read of paired home pointer spill"
        );
        if let Some(mask) = self.stores.get(&pc) {
            *reaching |= mask;
        }
        Ok(())
    }
}

// Conservative across joins and loops. Without a lane proof, a vector
// that may have read a pointer spill cannot justify a scalar overwrite.
#[derive(Default)]
struct VectorUse {
    counted_tail: bool,
    probe_pointers: bool,
    xmm: bool,
    entry_dwords: u128,
    buffers: Option<BufferReplay>,
    homes: HomeAccesses,
    bounds: fixed::invariants::Bounds,
    cancelled: Option<(u32, usize, usize)>,
    snapshot: Option<return_pc::diagnostic::Snapshot>,
    extended: bool,
    scalar: bool,
    lanes: Lanes,
    capture_rax: bool,
    pointer_load: bool,
    scalar_overwrite: bool,
}

// LEA computes an address without reading memory. Keep the possible
// stack arm for subsequent reads and reject steps across protected bytes.
fn choice_address(frame: &Frame, offset: i32, displacement: i32) -> Result<Origin> {
    let next = offset
        .checked_add(displacement)
        .context("choice address overflow")?;
    let start = offset.min(next);
    let end = offset
        .max(next)
        .checked_add(1)
        .context("choice extent overflow")?;
    ensure!(
        frame.owns_local(start, end) || equivalence::paired_home(frame, start, end),
        "unpaired choice address"
    );
    Ok(Origin::MaybeStack(next))
}

// SBB r,r is either zero or all ones, independently of its old
// register value. An adjacent AND selects null or the other operand.
// Both instructions must be in this block, with no entry at the AND.
fn masked_choice(pair: &[cfg::Located], state: &State, frame: &Frame) -> Option<(usize, Origin)> {
    let [first, last] = pair else { return None };
    let mask = &first.instruction;
    let select = &last.instruction;
    if first.rva.checked_add(u32::from(mask.len))? != last.rva
        || mask.mnemonic != "sbb"
        || select.mnemonic != "and"
        || [mask, select]
            .iter()
            .any(|i| i.flow != Flow::Next || i.modifier.is_some())
    {
        return None;
    }
    let [x @ Register { bits: 64, .. }, y] = mask.operands.as_slice() else {
        return None;
    };
    let [
        dst @ Register { bits: 64, .. },
        src @ Register { bits: 64, .. },
    ] = select.operands.as_slice()
    else {
        return None;
    };
    let d = reg(*dst)?;
    let s = reg(*src)?;
    if x != y || s == d || matches!(d, 4 | 5) || matches!(s, 4 | 5) {
        return None;
    }
    let pointer = if x == dst {
        s
    } else if x == src {
        d
    } else {
        return None;
    };
    let origin = state[pointer];
    if !matches!(
        origin,
        Origin::Stack(_) | Origin::MaybeStack(_) | Origin::LocalChoice(..)
    ) || !origin.paired(frame)
    {
        return None;
    }
    Some((d, origin.merge_local(Origin::Other, frame)))
}

// The input accumulator is a destination. A write to EAX clears the
// upper half, but a write to AL or AX can leave stack-derived high bits.
fn input_origin(i: &Decoded, state: &State) -> Result<Origin> {
    let [
        Register { name, bits },
        Register {
            name: "dx",
            bits: 16,
        },
    ] = i.operands.as_slice()
    else {
        bail!("unsupported port input")
    };
    ensure!(
        i.mnemonic == "in"
            && i.flow == Flow::Next
            && i.modifier.is_none()
            && matches!((*name, *bits), ("al", 8) | ("ax", 16) | ("eax", 32)),
        "invalid port input"
    );
    ensure!(state[2] == Origin::Other, "stack selector in port input");
    Ok(if *bits == 32 || state[0] == Origin::Other {
        Origin::Other
    } else {
        Origin::Mixed
    })
}

// A caller may use an unused aligned Win64 home as scratch. The full
// eight bytes must be disjoint from every nonvolatile save. Only the
// relocated, barrier-backed walk can use this for a pointer spill.
fn spill_home(frame: &Frame, slot: i32) -> bool {
    matches!(slot, 8 | 16 | 24 | 32) && equivalence::paired_home(frame, slot, slot + 8)
}

// The destination may vary. Do not introduce a new pointer spill at
// an unknown address, even when both candidate bases are private.
fn local_choice_store(i: &Decoded, state: &State, origin: Origin) -> bool {
    if !matches!(origin, Origin::LocalChoice(a,b) if a < b)
        || i.mnemonic != "mov"
        || i.modifier.is_some()
        || i.flow != Flow::Next
    {
        return false;
    }
    let [
        Memory {
            bits: 8 | 16 | 32 | 64,
            ..
        },
        src,
    ] = i.operands.as_slice()
    else {
        return false;
    };
    match src {
        Operand::Immediate { .. } => true,
        Register { .. } => {
            reg(*src).is_some_and(|r| !matches!(r, 4 | 5) && state[r] == Origin::Other)
        }
        _ => false,
    }
}

fn transfer(
    a: &Analyzer<'_>,
    (budget, mut footprints): (
        &mut usize,
        Option<&mut super::calls::Footprints<'_, '_, '_>>,
    ),
    (spills, inputs, binding): (&mut Spills, &mut super::calls::Inputs, Option<u32>),
    frame: &Frame,
    state: &mut State,
    (g, loc, prefix): (&cfg::Graph, &cfg::Located, &[cfg::Located]),
    (views, vectors): (&mut BTreeMap<u32, cfg::Located>, &mut VectorUse),
) -> Result<()> {
    let i = &loc.instruction;
    if i.mnemonic == "nop" {
        return Ok(());
    }
    if i.mnemonic == "in" {
        state[0] = input_origin(i, state)?;
        return Ok(());
    }
    if i.mnemonic == "out" {
        ensure!(
            state[0] == Origin::Other && state[2] == Origin::Other,
            "stack pointer in port write"
        );
        return Ok(());
    }
    if matches!(i.mnemonic, "read_cr8" | "write_cr8") {
        let [operand] = i.operands.as_slice() else {
            bail!("invalid CR8 transfer")
        };
        let r = reg(*operand).context("invalid CR8 register")?;
        ensure!(
            r != 4 && (r != 5 || frame.frame_pointer.is_none()),
            "frame base in CR8 transfer"
        );
        if i.mnemonic == "read_cr8" {
            state[r] = Origin::Other;
        } else {
            ensure!(state[r] == Origin::Other, "stack pointer in CR8 write");
        }
        return Ok(());
    }
    if i.reads_processor_pair() || i.mnemonic == "wrmsr" {
        ensure!(
            i.mnemonic == "rdtsc" || state[1] == Origin::Other,
            "stack selector in processor operation"
        );
        if i.reads_processor_pair() {
            state[0] = Origin::Other;
            state[2] = Origin::Other;
        } else {
            ensure!(
                state[0] == Origin::Other && state[2] == Origin::Other,
                "stack pointer in processor write"
            );
        }
        return Ok(());
    }
    if vectors.extended
        && i.mnemonic == "lea"
        && i.modifier.is_none()
        && let [
            dst @ Register { bits: 64, .. },
            base_mem!(base, displacement, _),
        ] = i.operands.as_slice()
        && let Some(d) = reg(*dst)
        && !matches!(d, 4 | 5)
        && frame.entry_base(base).is_none()
        && let Some((r, _)) = integer_view(base, 64)
        && matches!(state[r], Origin::MaybeStack(_) | Origin::LocalChoice(..))
    {
        state[d] = match state[r] {
            Origin::MaybeStack(offset) => choice_address(frame, offset, *displacement)?,
            Origin::LocalChoice(lo, hi) => {
                let a = lo
                    .checked_add(*displacement)
                    .context("choice address overflow")?;
                let b = hi
                    .checked_add(*displacement)
                    .context("choice address overflow")?;
                ensure!(
                    b.max(hi)
                        .checked_add(1)
                        .is_some_and(|end| frame.owns_local(a.min(lo), end)),
                    "unpaired choice address"
                );
                Origin::LocalChoice(a, b)
            }
            _ => unreachable!(),
        };
        return Ok(());
    }
    let pending = vectors.cancelled.take();
    if vectors.scalar
        && let Some((r, offset)) = vectors.lanes.difference
        && let Some((d, span)) = local_cursor::local_sum(frame, state, (r, offset), i, || {
            vectors.bounds.outer_iterations(g, loc.rva)
        })
        && let Some(pc) = loc.rva.checked_add(i.len.into())
    {
        state[d] = span;
        vectors.cancelled = Some((pc, r, d));
        return Ok(());
    }
    let mut derived = None;
    for (n, &op) in i.operands.iter().enumerate() {
        // (external - local) + (local + offset) cancels modulo 2^64.
        // Keep both original registers and validate every subsequent use.
        if n == 1
            && spills.is_empty()
            && pending
                .is_some_and(|(pc, r, d)| pc == loc.rva && local_cursor::cancelled_load(i, r, d))
        {
            continue;
        }
        // Failure evidence only. The external alternative is not known
        // to be a heap object, even when the local interval fits.
        if vectors.extended
            && n == 1
            && i.mnemonic == "mov"
            && matches!(i.operands[0], Register { bits: 32 | 64, .. })
            && i.modifier.is_none()
            && i.flow == Flow::Next
            && let Memory {
                base: Some(base),
                index: Some(idx),
                scale,
                displacement,
                bits: bits @ (32 | 64),
                address_bits: 64,
                segment: None,
                ..
            } = op
            && frame.entry_base(base).is_none()
            && frame.entry_base(idx).is_none()
            && let Some((r, 0)) = integer_view(base, 64)
            && let Some((j, 0)) = integer_view(idx, 64)
            && let Origin::MaybeStack(offset) = state[r]
            && state[j] == Origin::Other
        {
            let interval = vectors.bounds.range(g, loc.rva, true);
            return Err(MixedRead::new(
                frame,
                loc.rva,
                offset,
                interval,
                scale,
                displacement,
                bits / 8,
            )
            .into());
        }
        let at = if vectors.extended
            && let base_mem!(base, displacement, bits) = op
            && frame.entry_base(base).is_none()
            && let Some((r, _)) = integer_view(base, 64)
            && matches!(state[r], Origin::MaybeStack(_) | Origin::LocalChoice(..))
            && let Some((offset, last)) = state[r].bases()
        {
            // Keep the original operand in SSA. Check the entire envelope,
            // including gaps. A store cannot initialize any particular slot.
            let store = vectors.scalar && n == 0 && local_choice_store(i, state, state[r]);
            ensure!(
                spills.is_empty()
                    && matches!(bits, 8 | 16 | 32 | 64 | 128)
                    && (store
                        || matches!(i.mnemonic, "cmp" | "test")
                        || (n == 1
                            && matches!(i.operands.first(), Some(Register { .. }))
                            && (matches!(i.mnemonic, "mov" | "movzx" | "movsx" | "movsxd")
                                || slots::caller_vector_move(i.mnemonic)))),
                "ambiguous stack effect"
            );
            let lo = offset
                .checked_add(displacement)
                .context("choice offset overflow")?;
            let hi = last
                .checked_add(displacement)
                .and_then(|x| x.checked_add(i32::from(bits / 8)))
                .context("choice width overflow")?;
            let end = last.checked_add(1).context("choice base overflow")?;
            ensure!(
                (frame.owns_local(lo, hi) && frame.owns_local(offset, end))
                    || (!store
                        && equivalence::paired_home(frame, lo, hi)
                        && equivalence::paired_home(frame, offset, end)),
                "unpaired choice access"
            );
            if let Some(replay) = &mut vectors.buffers {
                replay.loads.insert((lo, hi));
            }
            footprints
                .as_ref()
                .and_then(|fp| fp.opaque_relocated())
                .context("missing choice trace")?
                .choice_spans
                .borrow_mut()
                .insert(
                    loc.rva,
                    u16::try_from(last.checked_sub(offset).context("choice span overflow")?)?,
                );
            lo
        } else if let Some(at) = address(frame, state, op)? {
            at
        } else {
            continue;
        };
        if i.mnemonic == "lea" {
            ensure!(
                !frame
                    .homes()
                    .any(|(_, slot)| (slot..slot + 8).contains(&at)),
                "exposed saved register address"
            );
            derived = Some(at);
        } else {
            ensure!(
                i.flow == Flow::Next
                    && i.modifier.is_none()
                    && !i.is_prefetch()
                    && !matches!(i.mnemonic, "xchg" | "xadd" | "cmpxchg"),
                "unsupported aliased effect"
            );
            let mut view = loc.clone();
            if let Memory {
                base, displacement, ..
            } = &mut view.instruction.operands[n]
            {
                *base = Some("rsp");
                *displacement = at
                    .checked_add(frame.size())
                    .context("stack view overflow")?;
            }
            views.insert(loc.rva, view);
        }
    }
    if i.flow == Flow::Call {
        let mut try_normal = || -> Result<Origin> {
            // A partial RAX capture can reach the ABI boundary with
            // high bytes intact. Do not let the normal no-argument
            // shortcut discard those bytes without checking the callee.
            ensure!(
                !(vectors.capture_rax
                    && vectors.lanes.paired_rax
                    && state[0] == Origin::Mixed
                    && spills.is_empty()),
                "partial caller capture"
            );
            // A summary cannot account for every pointer copied into an
            // aggregate. Discard its output facts at this call instead.
            ensure!(
                vectors.buffers.is_none()
                    || (spills.is_empty()
                        && [1, 2, 8, 9].iter().all(|&r| state[r] == Origin::Other)),
                "aggregate needs paired call"
            );
            ensure!(
                !state.iter().chain(spills.values()).any(|o| matches!(
                    o,
                    Origin::PairedChoice | Origin::MaybeStack(_) | Origin::LocalChoice(..)
                )),
                "ambiguous call origin"
            );
            let mut incoming = BTreeMap::new();
            if !spills.is_empty() {
                // Follow argument and scratch aliases into the call. Below the
                // private boundary, account for every read of each outgoing slot.
                let reserved = i
                    .direct_target()
                    .and_then(|t| u32::try_from(t).ok())
                    .filter(|&target| {
                        spill_registers(frame, state, |physical| {
                            footprints
                                .as_ref()
                                .is_some_and(|fp| fp.composed && fp.preserves(target, physical))
                        })
                    })
                    .and_then(|target| footprints.as_mut()?.spill_boundary(target))
                    .context(LiveSpill)?;
                for (&slot, &origin) in spills.iter() {
                    ensure!(
                        private_slot(frame, slot, 32) && frame.usable() >= reserved as u32,
                        LiveSpill
                    );
                    let offset = slot + frame.size();
                    if offset < reserved {
                        let target =
                            u32::try_from(i.direct_target().context("unverified argument")?)?;
                        for (pc, dst) in
                            super::calls::scan_slot(a, &a.at(target)?, offset, None, budget, false)?
                        {
                            ensure!(
                                matches!(origin, Origin::Stack(_))
                                    && incoming.insert(pc, (dst, origin)).is_none(),
                                "ambiguous pointer argument"
                            );
                        }
                    }
                }
            }
            if footprints.as_ref().is_some_and(|fp| fp.scratch)
                && spills.is_empty()
                && binding.is_none()
                && frame.valid_call_frame()
                && inputs.scratch_copy(a, i, prefix, state)
            {
                // memcpy returns the non-stack destination. No value, spill
                // or initialized byte is assumed to survive the call.
                *inputs = super::calls::Inputs::default();
                return Ok(Origin::Other);
            }
            super::calls::bounded_call(
                a,
                frame,
                loc,
                state,
                budget,
                (
                    inputs,
                    spills,
                    &incoming,
                    binding,
                    match state[2] {
                        Origin::Stack(off)
                            if vectors.counted_tail
                                && ((8..40).contains(&off) || off < 0)
                                && state[8] == Origin::Other
                                && i.direct_target().is_some()
                                && incoming.is_empty()
                                && spills.is_empty() =>
                        {
                            vectors.bounds.byte_count(g, loc.rva).filter(|&cap| {
                                if off < 0 {
                                    // R8D counts words. Keep the same maximum
                                    // footprint as the four argument homes.
                                    return cap <= 16
                                        && off >= 32 - frame.size()
                                        && frame.owns_local(off, off + 2 * i32::from(cap));
                                }
                                i32::from(cap) <= 40 - off
                                    && frame.homes().all(|(_, slot)| {
                                        off + i32::from(cap) <= slot
                                            || slot.checked_add(8).is_some_and(|end| end <= off)
                                    })
                            })
                        }
                        _ => None,
                    },
                    vectors.counted_tail,
                ),
                footprints.as_deref_mut(),
            )
        };
        let result = match try_normal() {
            Ok(origin) => origin,
            Err(err) => {
                let Some(trace) = footprints.as_ref().and_then(|fp| fp.opaque_relocated()) else {
                    return Err(err);
                };
                // One disputed pointer cannot justify swallowing a later
                // unrelated failure (including a malformed nested probe).
                if vectors.probe_pointers && !super::probe_pointer_obligation(&err, frame) {
                    return Err(err);
                }
                // Fixed-layout relocation already proved exact stack offsets and
                // instruction identity. Model the call as an opaque memory barrier:
                // require owned locals, unsaved homes or bounded leaf outputs,
                // never saved registers or the return address, and clear all
                // definite-initialization and spill facts across the call.
                // A direct paired call can also observe an exact incoming
                // argument address. Demand all eight bytes from every caller,
                // even for a pointer carried only by a spill or scratch GPR.
                // Never let the clamping byte-mask helper truncate this demand.
                let safe_escape = |origin: Origin| {
                    if origin.paired(frame) {
                        return true;
                    }
                    if let (Some(words), Origin::Stack(at)) = (&trace.incoming, origin)
                        && i.direct_target().is_some()
                        && (40..=128).contains(&at)
                        && at % 8 == 0
                    {
                        words.set(words.get() | arguments::bytes(at - 40, 8));
                        return true;
                    }
                    false
                };
                // A subword pointer does not grant an entire word at that
                // address. Demand its enclosing argument from every caller.
                let upper = if let (Some(words), Origin::Stack(at)) = (&trace.incoming, state[1])
                    && spills.is_empty()
                    && let Some(mask) = leaf_outputs::upper_word(a, i, at, budget)
                {
                    words.set(words.get() | mask);
                    true
                } else {
                    false
                };
                let snapshot = vectors.snapshot.filter(|s| {
                    s.call == loc.rva
                        && state[0] == Origin::Stack(8)
                        && state[1] == Origin::Stack(s.record)
                        && spills.get(&s.slot) == Some(&Origin::Stack(8))
                });
                let bounded_outputs = vectors.extended
                    && vectors.buffers.is_none()
                    && spills.values().any(|o| !o.paired(frame))
                    && leaf_outputs::qualifies(
                        a,
                        frame,
                        (g, loc),
                        state,
                        spills,
                        vectors.entry_dwords,
                        budget,
                    )
                    .is_some();
                if !frame.valid_call_frame()
                    || i.operands
                        .iter()
                        .any(|&op| reg(op).is_some_and(|r| state[r] != Origin::Other))
                    || !(upper || safe_escape(state[1]))
                    || ![2, 8, 9].iter().all(|&r| safe_escape(state[r]))
                    || ![0, 10, 11].iter().all(|&r| {
                        safe_escape(state[r])
                            || state[r] == Origin::Stack(0)
                            || (vectors.scalar
                                && state[r] == Origin::Mixed
                                && (vectors.lanes.intact_scratch(r)
                                    || scalar_lanes::scratch_killed(a, i, r, budget)))
                            || (r == 0 && (snapshot.is_some() || bounded_outputs))
                    })
                    || !spills.iter().all(|(&slot, &origin)| {
                        (private_slot(frame, slot, 32)
                            || (vectors.extended && spill_home(frame, slot)))
                            && (safe_escape(origin)
                                || bounded_outputs
                                || snapshot.is_some_and(|s| s.slot == slot))
                    })
                {
                    return Err(err);
                }
                let callee_rva = i
                    .direct_target()
                    .and_then(|t| u32::try_from(t).ok())
                    .unwrap_or(0);
                let mut records = trace.records.borrow_mut();
                records.insert(PairedCallRead {
                    opaque_guard: None,
                    opaque_barrier: true,
                    call_rva: loc.rva,
                    callee_rva,
                    path: [None; 4],
                    read_rva: loc.rva,
                    entry_offset: 0,
                    bytes: 0,
                });
                ensure!(records.len() <= 256, "paired call budget");
                *inputs = super::calls::Inputs::default();
                spills.clear();
                Origin::Other
            }
        };
        for &op in &i.operands {
            ensure!(
                !reg(op).is_some_and(|r| state[r] != Origin::Other),
                "stack-derived call destination"
            );
        }
        for r in [0, 1, 2, 8, 9, 10, 11] {
            state[r] = Origin::Other
        }
        state[0] = result;
        return Ok(());
    }
    if i.flow != Flow::Next {
        return Ok(());
    }
    if i.scan_width().is_some() {
        ensure!(
            [0, 1, 7].iter().all(|&r| state[r] == Origin::Other),
            "implicit stack pointer in scan"
        );
    }
    if i.repeat_width().is_some() {
        ensure!(
            [0, 1, 6, 7].iter().all(|&r| state[r] == Origin::Other),
            "implicit stack pointer in string operation"
        );
    }
    if matches!(
        i.mnemonic,
        "mul" | "div" | "idiv" | "cmpxchg" | "cbw" | "cwde" | "cdqe" | "cwd" | "cdq" | "cqo"
    ) || (i.mnemonic == "imul" && i.operands.len() == 1)
    {
        ensure!(
            state[0] == Origin::Other && state[2] == Origin::Other,
            "implicit stack origin"
        );
    }
    let opaque_rel = footprints
        .as_ref()
        .and_then(|fp| fp.opaque_relocated())
        .is_some();
    let ops = i.operands.as_slice();
    let mut reload = Origin::Other;
    if let Some(base_mem!(base, displacement, bits)) =
        slots::memory_operand(views.get(&loc.rva).map_or(i, |v| &v.instruction))
        && let Some(bias) = match base {
            "rsp" => Some(-frame.size()),
            "rbp" => frame.frame_pointer,
            _ => None,
        }
    {
        let lo = bias
            .checked_add(displacement)
            .context("spill offset overflow")?;
        let hi = lo
            .checked_add(i32::from(bits / 8))
            .context("spill width overflow")?;
        let full = i.mnemonic == "mov" && bits == 64;
        let store = matches!(ops.first(), Some(Memory { .. }));
        let pure_wide_store = store
            && i.modifier.is_none()
            && (i.mnemonic == "mov" || slots::caller_vector_move(i.mnemonic))
            && ops
                .get(1)
                .and_then(|&op| reg(op))
                .is_none_or(|r| state[r] == Origin::Other);

        if let Some(replay) = &mut vectors.buffers
            && bits != 0
            && !pure_wide_store
            && !(store && full && i.modifier.is_none())
        {
            replay.loads.insert((lo, hi));
        }
        // Unlike private slots, these homes must never supply a reload
        // after an opaque call discarded the pointer facts. Check every
        // reachable block, irrespective of worklist/loop traversal order.
        if vectors.extended
            && lo < 40
            && hi > 8
            && bits != 0
            && !pure_wide_store
            && !(store && full && i.modifier.is_none())
        {
            for (bit, at) in [8, 16, 24, 32].into_iter().enumerate() {
                if lo < at + 8 && at < hi {
                    *vectors.homes.reads.entry(loc.rva).or_default() |= 1 << bit;
                }
            }
        }
        let mut overwritten = Vec::new();
        for (&slot, &v) in spills.iter() {
            if provenance::overlaps(slot, lo, hi) {
                if matches!(i.mnemonic, "cmp" | "test") && i.modifier.is_none() {
                    continue;
                }
                if opaque_rel
                    && !store
                    && bits == 128
                    && i.modifier.is_none()
                    && slots::caller_vector_move(i.mnemonic)
                    && v.paired(frame)
                {
                    vectors.pointer_load = true;
                    continue;
                }
                if pure_wide_store && lo <= slot && hi >= slot + 8 {
                    overwritten.push(slot);
                    continue;
                }
                ensure!(
                    full && lo == slot
                        && (store || matches!(ops.first(), Some(Register { bits: 64, .. }))),
                    "partial stack pointer spill access"
                );
                reload = v;
            }
        }
        for slot in overwritten {
            spills.remove(&slot);
        }
        if store && full {
            spills.remove(&lo);
            if let Some(r) = ops.get(1).and_then(|&op| reg(op))
                && state[r] != Origin::Other
            {
                let home = vectors.extended
                    && spill_home(frame, lo)
                    && matches!(state[r], Origin::Stack(at)
                        if at.checked_add(1).is_some_and(|end| frame.owns_local(at, end)));
                ensure!(
                    (home || (lo >= -frame.size() && hi <= frame.private_end()))
                        && spills.len() < 32,
                    "stack pointer escapes its frame"
                );
                if home {
                    *vectors.homes.stores.entry(loc.rva).or_default() |= 1 << (lo / 8 - 1);
                }
                spills.insert(lo, state[r]);
                return Ok(());
            }
        }
    } else if !spills.is_empty()
        && let Some(mem) = slots::memory_operand(i)
        && !matches!(
            mem,
            Memory {
                base: Some("rip"),
                index: None,
                segment: None,
                address_bits: 64,
                ..
            }
        )
        && !(opaque_rel && paired_spill_read(frame, state, i, mem))
    {
        if let Some(replay) = &mut vectors.buffers
            && external_update(frame, state, i)
            && spills
                .keys()
                .all(|&s| private_slot(frame, s, 32) || spill_home(frame, s))
        {
            replay.disputed.extend(spills.keys().copied());
        } else {
            bail!("unverified alias of stack pointer spill")
        }
    }
    let read = |op| {
        reg(op).map_or(Origin::Other, |r| {
            if r == 5
                && let Some(at) = frame.frame_pointer
            {
                Origin::Stack(at)
            } else if vectors.scalar
                && state[r] == Origin::Mixed
                && i.modifier.is_none()
                && matches!(i.mnemonic, "mov" | "movzx" | "movsx")
                && vectors.lanes.contains(op)
            {
                Origin::Other
            } else {
                state[r]
            }
        })
    };
    let dst = ops.first().copied().and_then(reg);
    if let Some(d) = dst
        && let Register { bits, .. } = ops[0]
    {
        let next = match (i.mnemonic, ops) {
            ("lea", _) => derived.map_or(Origin::Other, Origin::Stack),
            ("mov", [_, Memory { .. }]) => reload,
            ("movq" | "movd" | "cvttsd2si" | "cvttss2si" | "cvtsd2si" | "cvtss2si", [_, src])
                if ((vectors.xmm && !matches!(d, 4 | 5))
                    || (opaque_rel
                        && vectors.extended
                        && (vectors.scalar || matches!(i.mnemonic, "movq" | "movd"))))
                    && i.modifier.is_none()
                    && matches!(bits, 32 | 64)
                    && matches!(src, Register { name, bits: 128 } if name.starts_with("xmm")) =>
            {
                vectors.scalar_overwrite |= state[d] != Origin::Other;
                Origin::Other
            }
            (
                "mov",
                [
                    _,
                    Register {
                        name: "rsp",
                        bits: 64,
                    },
                ],
            ) if bits == 64 => Origin::Stack(-frame.size()),
            // The address, spill overlap and width checks above still apply.
            // Scalar conversion overwrites the full GPR (including a
            // zero-extended dword). It cannot preserve an old stack alias.
            (
                "cvttsd2si" | "cvttss2si" | "cvtsd2si" | "cvtss2si",
                [_, Memory { bits: 32 | 64, .. }],
            ) if opaque_rel
                && vectors.extended
                && vectors.scalar
                && matches!(bits, 32 | 64)
                && !matches!(d, 4 | 5)
                && i.modifier.is_none() =>
            {
                vectors.scalar_overwrite |= state[d] != Origin::Other;
                Origin::Other
            }
            ("mov", [_, src]) => read(*src),
            ("movzx" | "movsx" | "movsxd", [_, src]) if read(*src) == Origin::Other => {
                Origin::Other
            }
            ("xor" | "sub", [a, b]) if a == b => Origin::Other,
            (
                "or",
                [
                    _,
                    Operand::Immediate {
                        raw: 255,
                        encoded_bits: 8,
                        sign_extended: true,
                    },
                ],
            ) if vectors.scalar && matches!(bits, 32 | 64) && i.modifier.is_none() => Origin::Other,
            (name, [_])
                if vectors.scalar
                    && name.starts_with("set")
                    && bits == 8
                    && i.modifier.is_none() =>
            {
                Origin::Other
            }
            (
                "add" | "sub",
                [
                    _,
                    Operand::Immediate {
                        raw, encoded_bits, ..
                    },
                ],
            ) if bits == 64 => {
                let amount = match encoded_bits {
                    8 => i64::from(*raw as i8),
                    32 => i64::from(*raw as i32),
                    _ => bail!("invalid stack adjustment width"),
                };
                state[d].offset(if i.mnemonic == "sub" { -amount } else { amount })?
            }
            (name, [_, src])
                if name.starts_with("cmov")
                    && vectors.scalar
                    && bits == 64
                    && reg(*src).is_some() =>
            {
                state[d].merge_local(read(*src), frame)
            }
            (name, [_, src]) if name.starts_with("cmov") => state[d].merge(
                read(*src),
                frame,
                vectors.extended && bits == 64 && reg(*src).is_some(),
            ),
            // A partial arithmetic result cannot certify the untouched
            // high bits of a captured pointer. Preserve Mixed until a full
            // overwrite. Any escape or dereference still has to fail.
            ("sub" | "add" | "and" | "or" | "xor", [_, source])
                if (matches!(source, Operand::Immediate { .. })
                    || (vectors.scalar
                        && matches!(source,Memory{bits:width,..} if *width==bits)))
                    && opaque_rel
                    && vectors.extended
                    && i.modifier.is_none()
                    && matches!(bits, 8 | 16)
                    && d != 4
                    && d != 5
                    && state[d] == Origin::Mixed =>
            {
                Origin::Mixed
            }
            ("cmp" | "test" | "bt", _) => return Ok(()),
            _ => {
                if !ops.iter().all(|&op| read(op) == Origin::Other) {
                    ensure!(
                        (frame.frame_pointer.is_none()
                            || (vectors.scalar
                                && ops.iter().all(|op| matches!(
                                    op,
                                    Register { .. } | Operand::Immediate { .. }
                                ) && !matches!(reg(*op), Some(4 | 5)))))
                            && opaque_registers(loc, state),
                        "unresolved stack arithmetic"
                    );
                    return Ok(());
                }
                Origin::Other
            }
        };
        state[d] = match bits {
            64 => next,
            32 if next == Origin::Other => Origin::Other,
            _ if next == Origin::Other && state[d] == Origin::Other => Origin::Other,
            _ => Origin::Mixed,
        };
    } else if opaque_rel
        && vectors.extended
        && i.modifier.is_none()
        && matches!(i.mnemonic, "cmp" | "test")
        && matches!(
            ops,
            [
                Memory {
                    bits: width @ (8 | 16 | 32 | 64), ..
                },
                Register { bits, .. }
            ] if bits==width && (vectors.scalar || *width<=16)
        )
    {
        // The address and any spill read were checked above. A comparison
        // only writes flags, so a mixed register cannot escape here.
        return Ok(());
    } else {
        ensure!(
            ops.iter().all(|&op| read(op) == Origin::Other),
            "stack pointer escapes through store"
        );
    }
    Ok(())
}

/// The caller can observe all of RAX after a byte result. The compact
/// emitter pairs the capture and every subsequent instruction, so the
/// untouched high bytes still equal the corresponding entry RSP bytes.
/// Never use a partial result as an address or a callee argument.
fn captured_byte_result(
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
) -> BTreeSet<u32> {
    if frame.frame_pointer.is_some()
        || capture(&g.blocks[0].instructions[0].instruction) != Some("rax")
        || g.instructions().any(|l| {
            let i = &l.instruction;
            i.mnemonic == "lea"
                && matches!(
                    i.operands.get(1),
                    Some(Memory {
                        base: Some("rsp" | "esp"),
                        ..
                    })
                )
        })
    {
        return BTreeSet::new();
    }
    // At a join, a raw capture takes priority over a partial result,
    // which takes priority over a fully overwritten register.
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    enum Live {
        Overwritten,
        Byte,
        Capture,
    }
    let root = g.range.begin_rva;
    let mut flow = Worklist::new(root, Live::Capture, |old, new| {
        if *old >= *new {
            return false;
        }
        *old = *new;
        true
    });
    let mut observed = BTreeSet::new();
    while let Some(pc) = flow.pop() {
        let mut live = flow.state(pc);
        let Ok(n) = g.blocks.binary_search_by_key(&pc, |b| b.begin_rva) else {
            return BTreeSet::new();
        };
        let block = &g.blocks[n];
        for loc in &block.instructions[bodies[&pc].clone()] {
            if live == Live::Overwritten {
                break;
            }
            let i = &loc.instruction;
            if i.modifier.is_some() {
                return BTreeSet::new();
            }
            if i.flow == Flow::Call {
                // The normal origin walk still validates the call and
                // its target. Only Win64 volatile RAX is killed here.
                if i.direct_target().is_none() {
                    return BTreeSet::new();
                }
                live = Live::Overwritten;
                continue;
            }
            let al = Register {
                name: "al",
                bits: 8,
            };
            let byte = match (i.mnemonic, i.operands.as_slice()) {
                ("mov", [dst, src]) if *dst == al => {
                    matches!(src, Operand::Immediate { .. })
                        || matches!(src,Register{bits:8,..} if reg(*src).is_some_and(|r|r!=0))
                }
                ("xor" | "sub", [dst, src]) => *dst == al && *src == al,
                (name, [dst]) => *dst == al && name.starts_with("set"),
                _ => false,
            };
            if byte {
                live = Live::Byte;
                continue;
            }
            let (read, written) = structural::effects(i);
            if read & 1 != 0 {
                return BTreeSet::new();
            }
            if written & 1 != 0 {
                live = Live::Overwritten;
            }
        }
        let exit = &f.blocks[&pc].exit;
        if matches!(exit, Exit::Return { .. }) {
            if live == Live::Capture {
                return BTreeSet::new();
            }
            if live == Live::Byte {
                observed.insert(pc);
            }
        }
        for edge in exit.edges(None) {
            flow.send(edge.rva, &live);
        }
    }
    observed
}

pub(super) fn compact_views(
    a: &Analyzer<'_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
) -> Result<BTreeMap<u32, cfg::Located>> {
    walk(
        a,
        frame,
        g,
        f,
        bodies,
        (None, None),
        &OutputProof {
            byte_result: captured_byte_result(frame, g, f, bodies),
            ..Default::default()
        },
    )
}

// A saved-register tail has no paired fallback of its own. Retry only this
// footprint after the ordinary proof has failed. Do not promote an already
// accepted caller from paired memory to unconditional execution.
pub(in crate::framed) fn resolve_counted_tail(
    a: &Analyzer<'_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
) -> Result<BTreeMap<u32, cfg::Located>> {
    walk(
        a,
        frame,
        g,
        f,
        bodies,
        (None, None),
        &OutputProof {
            counted_tail: true,
            ..Default::default()
        },
    )
}

pub(in crate::framed) fn resolve_scratch(
    index: &RangeCompiler<'_, '_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    extent: u128,
) -> Result<BTreeMap<u32, cfg::Located>> {
    walk(
        index.image_analyzer(),
        frame,
        g,
        f,
        bodies,
        (Some(index), None),
        &OutputProof {
            extent,
            scratch: true,
            ..Default::default()
        },
    )
}

pub(in crate::framed) fn resolve(
    a: &Analyzer<'_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    request: Option<(&RangeCompiler<'_, '_>, &mut u128, bool)>,
) -> Result<BTreeMap<u32, cfg::Located>> {
    let index = request.as_ref().map(|(i, _, _)| *i);
    let xmm = request.as_ref().is_some_and(|r| r.2);
    let original = match walk(
        a,
        frame,
        g,
        f,
        bodies,
        (index, None),
        &OutputProof {
            xmm,
            ..Default::default()
        },
    ) {
        Ok(views) => return Ok(views),
        Err(e) => e,
    };
    let (Some(index), Some(read)) = (
        index,
        original.downcast_ref::<super::calls::ReadObligation>(),
    ) else {
        return Err(original);
    };
    // A pointer into an incoming argument needs its own caller contract.
    // Grow only the requested mask. A second read of an already requested
    // byte means a barrier killed the evidence, so stop instead of reseeding.
    if read.start >= 40
        && let Some((_, required, _)) = request
    {
        let mut proof = OutputProof::default();
        let mut demand = (read.start, read.bytes);
        for _ in 0..8 {
            let (start, width) = demand;
            if start < 40 || !matches!(width, 1 | 2 | 4 | 8 | 16) || start > 136 - i32::from(width)
            {
                break;
            }
            let mask = arguments::bytes(start - 40, width);
            if mask & !proof.extent == 0 {
                break;
            }
            proof.extent |= mask;
            let entry = g.range.begin_rva;
            let contract = index.callers.fixed_contract(entry, proof.extent);
            proof.incoming = proof.extent;
            if contract.blocker == Some("missing outgoing bytes") && g.exception.is_none() {
                for missing in contract.callers.iter().flat_map(|c| &c.missing) {
                    proof.incoming &=
                        !arguments::bytes(missing.start as i32 - 40, missing.len() as u16);
                }
                if index
                    .callers
                    .contract_for_extent(entry, proof.extent, proof.incoming)
                    .blocker
                    .is_some()
                {
                    break;
                }
            } else if contract.blocker.is_some() {
                break;
            }
            match walk(a, frame, g, f, bodies, (Some(index), None), &proof) {
                Ok(views) => {
                    *required = proof.incoming;
                    return Ok(views);
                }
                Err(e) => {
                    let Some(next) = e.downcast_ref::<super::calls::ReadObligation>() else {
                        break;
                    };
                    demand = (next.start, next.bytes);
                }
            }
        }
    }
    // Replay from the actual entry. Only accept independently recovered
    // writes. Guarded facts are a second attempt so conditional analysis
    // cannot consume the budget of a previously successful proof.
    for conditional in [false, true] {
        if let Some(proof) = output_proof(index, frame, g, f, read, conditional)
            && (!conditional || !proof.edges.is_empty())
            && let Ok(views) = walk(a, frame, g, f, bodies, (Some(index), None), &proof)
        {
            return Ok(views);
        }
    }
    Err(original)
}

// Replay only independently witnessed effects. The output summary and
// the call footprint must agree on one traversal, including every join.
pub(in crate::framed) fn compose(
    index: &RangeCompiler<'_, '_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    original: &anyhow::Error,
    relocated: bool,
) -> Result<BTreeMap<u32, cfg::Located>> {
    let a = index.image_analyzer();
    let run = |proof: &OutputProof| walk(a, frame, g, f, bodies, (Some(index), None), proof);
    let initial = OutputProof {
        composed: true,
        ..Default::default()
    };
    let failure = match run(&initial) {
        Ok(v) => return Ok(v),
        Err(e) => e,
    };
    if let Some(read) = failure
        .downcast_ref::<super::calls::ReadObligation>()
        .or_else(|| original.downcast_ref::<super::calls::ReadObligation>())
    {
        for conditional in [false, true] {
            if let Some(mut proof) = output_proof(index, frame, g, f, read, conditional) {
                proof.composed = true;
                if let Ok(v) = run(&proof) {
                    return Ok(v);
                }
            }
        }
    }
    if relocated
        && frame.frame_pointer.is_none()
        && let Some(exit) = vector_return(g, frame)
        && let Ok(views) = run(&OutputProof {
            vector_exit: Some(exit),
            ..initial
        })
    {
        return Ok(views);
    }
    Err(failure)
}

pub(in crate::framed) fn resolve_paired(
    index: &RangeCompiler<'_, '_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    reads: &mut Vec<PairedCallRead>,
    (linked, composed, xmm): (bool, bool, bool),
) -> Result<BTreeMap<u32, cfg::Located>> {
    let trace = paired_calls::Trace {
        incoming: None,
        linked,
        opaque_relocated: false,
        choice_spans: Default::default(),
        records: Default::default(),
    };
    let views = walk(
        index.image_analyzer(),
        frame,
        g,
        f,
        bodies,
        (Some(index), Some(&trace)),
        &OutputProof {
            composed,
            xmm,
            ..Default::default()
        },
    )?;
    ensure!(!trace.records.borrow().is_empty(), "missing paired call");
    reads.extend(trace.records.into_inner());
    Ok(views)
}

pub(in crate::framed) enum BarrierScope<'a> {
    General,
    Incoming(&'a mut u128),
    ProbePointers,
}

#[derive(Debug)]
pub(in crate::framed) struct LiveSpill;
impl std::fmt::Display for LiveSpill {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("stack spill live at call")
    }
}
impl std::error::Error for LiveSpill {}

/// Fixed-layout relocation fallback that models unverified escaping calls as
/// opaque memory barriers. A final scalar retry can rely on another
/// paired read instead. The outer verifier requires a nonempty ledger
/// before it can accept that result.
pub(in crate::framed) fn resolve_opaque_relocated(
    index: &RangeCompiler<'_, '_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    (reads, possible): (&mut Vec<PairedCallRead>, &mut BTreeMap<u32, u16>),
    (linked, scope, pin, entry_dwords, scalar): (
        bool,
        BarrierScope<'_>,
        Option<&PinnedReturn>,
        u128,
        bool,
    ),
) -> Result<BTreeMap<u32, cfg::Located>> {
    let probe_pointers = matches!(scope, BarrierScope::ProbePointers);
    let snapshot =
        pin.and_then(|p| return_pc::diagnostic::snapshot(index.image_analyzer(), g, frame, p));
    // A widened join may require an opaque barrier where a precise walk
    // proved a callee result. Keep that proof first and isolate all records.
    let mut candidate = None;
    let mut attempt = |extended, buffers, incoming: bool| {
        let trace = paired_calls::Trace {
            incoming: incoming.then(std::cell::Cell::default),
            linked,
            opaque_relocated: true,
            choice_spans: Default::default(),
            records: Default::default(),
        };
        let views = walk(
            index.image_analyzer(),
            frame,
            g,
            f,
            bodies,
            (Some(index), Some(&trace)),
            &OutputProof {
                entry_dwords,
                probe_pointers,
                snapshot,
                composed: true,
                extended,
                scalar,
                buffers,
                ..Default::default()
            },
        )?;
        if !trace.records.borrow().iter().any(|r| r.opaque_barrier) {
            // Keep this successful walk isolated until every existing
            // barrier-backed proof has had its turn. No speculative
            // buffer facts or evidence from a failed walk may escape.
            if scalar && extended && !buffers && !incoming {
                candidate = Some((views, trace));
            }
            bail!("missing opaque call barrier");
        }
        Ok((views, trace))
    };
    let result = attempt(false, false, false)
        .or_else(|_: anyhow::Error| attempt(true, false, false))
        .or_else(|original| {
            // With fixed RSP, a scalar update can use the same
            // no-reload proof. Keep vector-only replay tied to RBP.
            if !probe_pointers
                && snapshot.is_none()
                && g.exception.is_none()
                && g.instructions().all(|l| {
                    l.instruction.repeat_width().is_none()
                        && !matches!(
                            slots::memory_operand(&l.instruction),
                            Some(Memory {
                                base: Some("rsp" | "rbp"),
                                index: Some(_),
                                ..
                            })
                        )
                })
                && let Ok(views) = attempt(true, true, false)
            {
                return Ok(views);
            }
            Err(original)
        });
    let result = result.or_else(|original| {
        if scalar
            && pin.is_none()
            && g.exception.is_none()
            && matches!(scope, BarrierScope::Incoming(_))
            && let Ok(v) = attempt(true, false, true)
        {
            return Ok(v);
        }
        Err(original)
    });
    let (views, trace) = result.or_else(|e: anyhow::Error| candidate.ok_or(e))?;
    if let Some(words) = trace.incoming {
        let BarrierScope::Incoming(required) = scope else {
            bail!("unexpected incoming call words")
        };
        *required |= words.get();
    }
    possible.extend(trace.choice_spans.into_inner());
    reads.extend(trace.records.into_inner());
    Ok(views)
}

// Rebuild the ordinary provenance walk for exactly counted SIMD loops.
// Every executed access is checked. The fixed ledger receives the hull,
// including gaps, and cannot infer must-writes from a variable store.
pub(in crate::framed) fn resolve_copies(
    index: &RangeCompiler<'_, '_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    (spans, reads): (&mut BTreeMap<u32, u16>, &mut Vec<PairedCallRead>),
    linked: bool,
) -> Result<BTreeMap<u32, cfg::Located>> {
    let copies = fixed::invariants::copy_loops(g).context("no counted vector loop")?;
    let proof = OutputProof {
        copies,
        ..Default::default()
    };
    let trace = paired_calls::Trace {
        incoming: None,
        linked,
        opaque_relocated: true,
        records: Default::default(),
        choice_spans: Default::default(),
    };
    let mut views = walk(
        index.image_analyzer(),
        frame,
        g,
        f,
        bodies,
        (Some(index), Some(&trace)),
        &proof,
    )?;
    ensure!(
        trace.choice_spans.borrow().is_empty(),
        "ambiguous copy read"
    );
    let mut widths = BTreeMap::new();
    for b in &g.blocks {
        let Some(plan) = proof.copies.get(&b.begin_rva) else {
            continue;
        };
        for loc in &b.instructions {
            let Some(view) = views.get_mut(&loc.rva) else {
                continue;
            };
            let mut covered = false;
            for op in &mut view.instruction.operands {
                if let Memory {
                    base: Some("rsp"),
                    index: None,
                    displacement,
                    bits: 128,
                    ..
                } = op
                {
                    // The final iteration left the highest address in views.
                    let (low, extra) = plan.span(frame, *displacement).context("nonlocal copy")?;
                    *displacement = low;
                    widths.insert(loc.rva, extra);
                    covered = true;
                }
            }
            ensure!(covered, "unclassified copy view");
        }
    }
    ensure!(!widths.is_empty(), "missing copy view");
    reads.extend(trace.records.into_inner());
    *spans = widths;
    Ok(views)
}

#[derive(Default)]
struct OutputProof {
    vector_exit: Option<u32>,
    counted_tail: bool,
    probe_pointers: bool,
    copies: BTreeMap<u32, fixed::invariants::CopyLoop>,
    xmm: bool,
    entry_dwords: u128,
    scalar: bool,
    buffers: bool,
    byte_result: BTreeSet<u32>,
    snapshot: Option<return_pc::diagnostic::Snapshot>,
    extended: bool,
    composed: bool,
    extent: u128,
    scratch: bool,
    incoming: u128,
    sites: BTreeMap<u32, Vec<(i32, u16)>>,
    edges: BTreeMap<(u32, u32), Vec<(i32, u16)>>,
}
fn output_proof(
    index: &RangeCompiler<'_, '_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    read: &super::calls::ReadObligation,
    conditional: bool,
) -> Option<OutputProof> {
    let end = read.start.checked_add(i32::from(read.bytes))?;
    let owned = |lo, hi| {
        (lo >= 32 - frame.size() && frame.owns_local(lo, hi))
            || (lo >= 8 && hi <= 40 && frame.homes().all(|(_, s)| hi <= s || lo >= s + 8))
    };
    if read.bytes == 0 || !owned(read.start, end) {
        return None;
    }
    // Bind the retry to the source instruction, including width. A
    // successful retry still has to pass the complete original walk.
    let src = index
        .image_analyzer()
        .code_bytes(read.site, read.site.checked_add(u32::from(read.len))?)
        .ok()?;
    let decoded = volcanica_x64::decode_typed(src, read.site).ok()?;
    let shape = ir::lowering::pattern(read.site, &decoded, false).ok()?;
    let mut loaded = 0u16;
    for d in shape.definitions {
        match d.op.memory_effect() {
            Some(ir::MemoryEffect::Read {
                range: ir::RangeTag::ProgramVisible | ir::RangeTag::VectorStart,
                ..
            }) => loaded += u16::from(d.ty.bits() / 8),
            Some(_) => return None,
            None => {}
        }
    }
    if loaded != read.bytes {
        return None;
    }
    let mut events = g.blocks.iter().map(|b| (b.begin_rva, Vec::new())).collect();
    let mut origins = BTreeMap::new();
    let writes = outputs::recover_until(
        index.image_analyzer(),
        g,
        frame,
        &mut events,
        conditional,
        &BTreeSet::new(),
        outputs::Mode::Origins(&index.effects, &mut origins),
    )
    .ok()?;
    let mut proof = OutputProof::default();
    let mut relevant = false;
    for w in writes {
        if w.bytes == 0 || w.entry_offset < 32 - frame.size() {
            continue;
        }
        let hi = w.entry_offset.checked_add(i32::from(w.bytes))?;
        if !owned(w.entry_offset, hi) {
            continue;
        }
        let idx = g
            .blocks
            .partition_point(|b| b.begin_rva <= w.site_rva)
            .checked_sub(1)?;
        let block = &g.blocks[idx];
        let ir_block = f.blocks.get(&block.begin_rva)?;
        let effect = ir_block.ordered_effects().any(|(pc, ty, e)| {
            pc == w.site_rva
                && match e {
                    ir::MemoryEffect::OpaqueCall {
                        transfer: ir::Transfer::DirectCall,
                        target: Some(t),
                        continuation: Some(_),
                    }
                    | ir::MemoryEffect::Call {
                        target: Some(t),
                        continuation: Some(_),
                    } => w.callee_rva == Some(t),
                    ir::MemoryEffect::Write {
                        range: ir::RangeTag::ProgramVisible,
                        ..
                    } => {
                        w.callee_rva.is_none()
                            && ty.is_some_and(|t| u16::from(t.bits() / 8) == w.bytes)
                    }
                    _ => false,
                }
        });
        if effect {
            let dst = if let Some(guard) = w.guard {
                // Bind the result test to this very call's unique continuation.
                // Never resurrect a fact across another call or a side entry.
                let Some(edge) = block
                    .edges
                    .iter()
                    .find(|e| e.kind == cfg::EdgeKind::Continuation)
                else {
                    continue;
                };
                let pc = u32::try_from(edge.target_rva?).ok()?;
                let test = &g.blocks[g.blocks.binary_search_by_key(&pc, |b| b.begin_rva).ok()?];
                if pc == g.range.begin_rva
                    || g.edges()
                        .filter(|e| e.target_rva == Some(i64::from(pc)))
                        .count()
                        != 1
                    || !test.instructions.last().is_some_and(|l| {
                        l.rva == guard.branch_rva && l.instruction.mnemonic == guard.condition
                    })
                    || test
                        .edges
                        .iter()
                        .filter(|e| e.target_rva == Some(i64::from(guard.successor_rva)))
                        .count()
                        != 1
                    || !test.edges.iter().any(|e| {
                        e.resolution == cfg::Resolution::Block
                            && e.target_rva == Some(i64::from(guard.successor_rva))
                            && (e.kind == cfg::EdgeKind::Taken) == guard.taken
                    })
                    || !f
                        .blocks
                        .get(&pc)?
                        .exit
                        .edges(None)
                        .any(|e| e.rva == guard.successor_rva)
                {
                    continue;
                }
                proof.edges.entry((pc, guard.successor_rva)).or_default()
            } else {
                proof.sites.entry(w.site_rva).or_default()
            };
            relevant |= w.entry_offset < end && read.start < hi;
            dst.push((w.entry_offset, w.bytes));
        }
    }
    relevant.then_some(proof)
}

// Only a register move to RCX may separate a fallthrough source
// proof from its consuming call. Neither RDX nor R8 can be observed,
// overwritten or spilled on the way to that call.
fn copy_consumer<'a>(code: &'a [cfg::Located], state: &State) -> Option<&'a Decoded> {
    let [setup, call] = code else {
        return None;
    };
    let i = &setup.instruction;
    let [
        Register {
            name: "rcx",
            bits: 64,
        },
        src @ Register { bits: 64, .. },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    let r = reg(*src)?;
    (i.flow == Flow::Next
        && i.mnemonic == "mov"
        && i.modifier.is_none()
        && !matches!(r, 2 | 4 | 5 | 8)
        && state[r] == Origin::Other
        && setup.rva.checked_add(u32::from(i.len)) == Some(call.rva)
        && call.instruction.flow == Flow::Call
        && call.instruction.direct_target().is_some())
    .then_some(&call.instruction)
}

fn walk(
    a: &Analyzer<'_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    (index, trace): (Option<&RangeCompiler<'_, '_>>, Option<&paired_calls::Trace>),
    proof: &OutputProof,
) -> Result<BTreeMap<u32, cfg::Located>> {
    let root = g.range.begin_rva;
    let mut entry = [Origin::Other; 16];
    let captured = entry_capture(&g.blocks[0].instructions[..bodies[&root].start.max(1)]);
    if let Some(name) = captured {
        entry[integer_view(name, 64).context("invalid capture")?.0] = Origin::Stack(0);
    }
    let prefix = &g.blocks[0].instructions[..bodies[&root].start];
    if let Some((reg, offset)) = pushed_capture(prefix) {
        entry[reg] = Origin::Stack(offset);
    }
    let mut inputs = super::calls::Inputs::from_prefix(frame, prefix);
    inputs.seed_incoming(proof.incoming);
    let opaque = proof.extended && trace.is_some_and(|t| t.opaque_relocated);
    let scalar = opaque && proof.scalar;
    // Win64 requires DF clear on entry and on return from ordinary
    // calls. Reject any body that can change it before a local fill.
    let forward_fill = opaque
        && !scalar
        && !proof.buffers
        && frame.saved.contains(&7)
        && g.exception.is_none()
        && !g.instructions().any(|l| {
            matches!(
                l.instruction.mnemonic,
                "std" | "popfq" | "popf" | "iret" | "iretq"
            )
        });
    let capture_rax = scalar
        && frame.frame_pointer.is_none()
        && captured == Some("rax")
        && entry[0] == Origin::Stack(0);
    let merge = |x: Origin, y| {
        if scalar {
            x.merge_local(y, frame)
        } else {
            x.merge(y, frame, opaque)
        }
    };
    let mut flow = Worklist::new(
        root,
        (entry, Spills::new(), inputs, 0u8, {
            let mut lanes = Lanes::entry(capture_rax);
            if scalar {
                lanes.seed_scratch(&entry);
            }
            lanes
        }),
        |(regs, slots, facts, homes, lanes), (new, possible, incoming, stores, incoming_lanes)| {
            let mut changed = facts.intersect(incoming);
            if scalar {
                changed |= lanes.meet(incoming_lanes);
            }
            changed |= *stores & !*homes != 0;
            *homes |= *stores;
            changed |= provenance::join_possible(slots, possible, merge);
            for (old, &next) in regs.iter_mut().zip(new) {
                let value = merge(*old, next);
                changed |= *old != value;
                *old = value;
            }
            changed
        },
    );
    // Interprocedural walks also charge callee scans and repeated visits
    // at joins. Use the same bounded allowance as fixed call verification.
    let mut budget = if index.is_some() {
        cfg::MAX_INSTRUCTIONS * 8
    } else {
        cfg::MAX_INSTRUCTIONS
    };
    let mut footprints = index.map(|idx| {
        let mut fp = super::calls::Footprints::new(idx, trace);
        fp.composed = proof.composed;
        fp.scratch = proof.scratch;
        fp
    });
    let cursors = if scalar {
        local_cursor::prove(frame, g, bodies)
    } else {
        BTreeMap::new()
    };
    let mut views = BTreeMap::new();
    let mut vectors = VectorUse {
        counted_tail: proof.counted_tail,
        probe_pointers: proof.probe_pointers,
        xmm: proof.xmm,
        entry_dwords: proof.entry_dwords,
        buffers: (proof.buffers && opaque).then(BufferReplay::default),
        snapshot: proof.snapshot,
        extended: opaque,
        scalar,
        capture_rax,
        ..Default::default()
    };
    while let Some(at) = flow.pop() {
        let block = &g.blocks[g
            .blocks
            .binary_search_by_key(&at, |b| b.begin_rva)
            .ok()
            .context("missing stack block")?];
        let (mut state, mut spills, mut inputs, mut homes, lanes) = flow.state(at);
        vectors.lanes = lanes;
        vectors.cancelled = None;
        let release = frame.home_release(block);
        let body = &block.instructions[bodies[&at].clone()];
        let copy = proof.copies.get(&at);
        let trips = copy.map_or(1, |plan| plan.trips);
        if let Some(plan) = copy {
            let [x, y] = plan.cursors;
            ensure!(
                at != root
                    && bodies[&at].start == 0
                    && (body.len() == block.instructions.len()
                        || body.len() + 1 == block.instructions.len())
                    && spills.is_empty()
                    && state[plan.counter] == Origin::Other
                    && state[plan.step] == Origin::Other
                    && matches!(
                        (state[x], state[y]),
                        (Origin::Stack(_), Origin::Other | Origin::Stack(_))
                            | (Origin::Other, Origin::Stack(_))
                    ),
                "ambiguous copy entry"
            );
        }
        budget = budget
            .checked_sub(1 + body.len() * trips)
            .context("stack provenance budget")?;
        for (pos, loc) in (0..trips).flat_map(|_| body.iter().enumerate()) {
            if let Some(plan) = copy
                && loc.instruction.mnemonic == "add"
            {
                // The plan excluded changes to the stride and established
                // a unique exit. Advance only the provenance, never the IR.
                let r = reg(loc.instruction.operands[0]).context("invalid cursor")?;
                state[r] = state[r].offset(i64::from(plan.stride))?;
                continue;
            }
            if frame.vector_save_at(root, loc) {
                continue;
            }
            // The release proof already verifies each R11 use through MOV RSP,R11.
            if release.as_ref().is_some_and(|p| p.definition == loc.rva) {
                state[11] = Origin::Other;
                continue;
            }
            views.remove(&loc.rva);
            if loc.instruction.mnemonic == "shr"
                && let Some(r) = projected_index(a, g, block, &body[pos..], &state)
            {
                state[r] = Origin::Other;
            }
            // Keep the SUB and all later memory effects. Under the paired
            // contract only its bounded byte offset loses the frame origin.
            if scalar
                && opaque
                && pos == 1
                && body[0].rva == block.begin_rva
                && loc.instruction.mnemonic == "sub"
                && let Some(dst) =
                    local_cursor::element_offset(frame, g, block, &state, |lo, hi| {
                        matches!(a.referenced_span(lo, hi), Ok(false))
                    })
            {
                state[dst] = Origin::Other;
            }
            if opaque
                && loc.instruction.mnemonic == "xor"
                && let Origin::Stack(slot) = state[1]
                && state[0] == Origin::Other
                && state[3] == Origin::Other
                && spills.is_empty()
                && terminal_mix(a, frame, g, block, slot, loc.rva).is_some()
            {
                // The very next instruction fully overwrites RCX.
                state[1] = Origin::Other;
            }
            if scalar
                && pos > 0
                && loc.instruction.mnemonic == "and"
                && let Some((dst, origin)) = masked_choice(&body[pos - 1..=pos], &state, frame)
            {
                let before = state;
                state[dst] = origin;
                vectors.lanes.advance(&loc.instruction, &before, &state);
                continue;
            }
            if forward_fill
                && loc.instruction.repeat_width().is_some()
                && let Some(end) = private_fill_end(frame, &body[..=pos], &state, &spills)
            {
                state[7] = Origin::Stack(end);
                vectors.homes.advance(loc.rva, &mut homes)?;
                continue;
            }
            let normalized = zero_index_lea(frame, &body[..=pos]);
            let before = state;
            transfer(
                a,
                (&mut budget, footprints.as_mut()),
                (
                    &mut spills,
                    &mut inputs,
                    if loc.instruction.flow == Flow::Call
                        && loc.instruction.direct_target().is_none()
                    {
                        arguments::binding::reaching_call(a, g, block)
                            .filter(|&(_, pc, _)| pc == loc.rva)
                            .map(|v| v.0)
                    } else {
                        None
                    },
                ),
                frame,
                &mut state,
                (g, normalized.as_ref().unwrap_or(loc), &body[..pos]),
                (&mut views, &mut vectors),
            )?;
            if proof.vector_exit.is_some() && loc.instruction.flow == Flow::Call {
                ensure!(
                    state[0] == Origin::Other,
                    "stack-derived vector call result"
                );
            }
            if scalar {
                vectors.lanes.advance(&loc.instruction, &before, &state);
            }
            if opaque {
                vectors.homes.advance(loc.rva, &mut homes)?;
            }
            ensure!(
                !(vectors.pointer_load && vectors.scalar_overwrite),
                "unverified vector pointer source"
            );
            if loc.instruction.flow != Flow::Call {
                let view = &views.get(&loc.rva).unwrap_or(loc).instruction;
                if scalar
                    && view.mnemonic == "mov"
                    && matches!(view.operands.first(), Some(Memory { .. }))
                    && trace.is_some_and(|t| t.choice_spans.borrow().contains_key(&loc.rva))
                {
                    // The view names only the low endpoint. Invalidate cached
                    // arguments and literals instead of defining that endpoint.
                    inputs = super::calls::Inputs::default();
                } else {
                    inputs.observe(frame, view);
                }
                // Each contributing store is also present in fixed::verify's
                // event ledger. It independently checks the full slot extent.
                if proof.extent != 0
                    && view.mnemonic == "mov"
                    && view.modifier.is_none()
                    && let [base_mem!("rsp", off, bits), _] = view.operands.as_slice()
                    && matches!(bits, 8 | 16 | 32 | 64)
                    && let Some(at) = off.checked_sub(frame.size())
                    && (40..=135).contains(&at)
                {
                    inputs.seed_incoming(proof.extent & arguments::bytes(at - 40, *bits / 8));
                }
            }
            if let Some(writes) = proof.sites.get(&loc.rva) {
                for &(offset, bytes) in writes {
                    inputs.record_output(frame, offset, bytes);
                }
            }
        }
        let exit = &f.blocks[&at].exit;
        if exit.edges(None).next().is_none()
            && block
                .instructions
                .last()
                .is_some_and(|l| l.instruction.flow == Flow::Jump)
        {
            ensure!(
                spills.iter().all(|(&slot, _)| slot < frame.private_end())
                    && [1, 2, 8, 9].iter().all(|&r| state[r] == Origin::Other),
                "stack origin at tail boundary"
            );
        }
        if matches!(exit, Exit::Return { .. }) {
            let opaque_ret = trace.is_some_and(|t| t.opaque_relocated)
                && match state[0] {
                    Origin::Other => true,
                    Origin::Stack(at) => {
                        at == 0
                            || (at >= -frame.size() && at < frame.private_end())
                            || equivalence::paired_home(frame, at, at + 1)
                    }
                    // Each alternative at the join was already individually
                    // eligible for this same paired return. No address fact
                    // survives the merge, even when all arms are local.
                    Origin::PairedChoice | Origin::MaybeStack(_) | Origin::LocalChoice(..) => {
                        opaque
                    }
                    Origin::Mixed => capture_rax && vectors.lanes.paired_rax,
                };
            ensure!(
                state[0] == Origin::Other
                    || opaque_ret
                    || (proof.vector_exit == Some(at)
                        && captured == Some("rax")
                        && matches!(state[0], Origin::Stack(0) | Origin::Mixed))
                    || (proof.byte_result.contains(&at) && state[0] == Origin::Mixed),
                "stack-derived return value"
            );
        }
        let outgoing = (state, spills, inputs, homes, vectors.lanes);
        for edge in exit.edges(None) {
            if copy.is_some() && edge.rva == at {
                // All taken edges were already replayed above.
                continue;
            }
            let cursor = cursors.get(&(at, edge.rva));
            let stores = proof.edges.get(&(at, edge.rva));
            // The same memcpy site may also take a non-frame pointer
            // with a different length. Check this source on its own edge
            // before the join loses the pointer/length association. The
            // call is still visited normally. Never export initialization
            // or a pointer from this edge to the shared continuation.
            if proof.scratch
                && frame.valid_call_frame()
                && outgoing.1.is_empty()
                && matches!(outgoing.0[2], Origin::Stack(_))
                && edge.rva == block.end_rva
                && body.last().is_some_and(|l| {
                    l.rva.checked_add(u32::from(l.instruction.len)) == Some(edge.rva)
                })
                && let Ok(j) = g.blocks.binary_search_by_key(&edge.rva, |b| b.begin_rva)
                && let next = &g.blocks[j].instructions
                && bodies[&edge.rva] == (0..next.len())
                && let Some(call) = copy_consumer(next, &outgoing.0)
                && outgoing.2.scratch_copy(a, call, body, &outgoing.0)
            {
                let mut branch = outgoing.clone();
                branch.0[2] = Origin::Other;
                branch.2 = super::calls::Inputs::default();
                flow.send(edge.rva, &branch);
            } else if cursor.is_some() || stores.is_some() {
                let mut branch = outgoing.clone();
                if let Some(&(reg, origin)) = cursor {
                    branch.0[reg] = origin;
                }
                for &(offset, bytes) in stores.into_iter().flatten() {
                    branch.2.record_output(frame, offset, bytes);
                }
                flow.send(edge.rva, &branch);
            } else {
                flow.send(edge.rva, &outgoing);
            }
            ensure!(flow.get(edge.rva).1.len() <= 32, "spill join budget");
        }
    }
    ensure!(flow.len() == g.blocks.len(), "unvisited stack provenance");
    if let Some(replay) = vectors.buffers {
        ensure!(
            (vectors.pointer_load && frame.frame_pointer.is_some()) || !replay.disputed.is_empty(),
            "missing aggregate"
        );
        // Include partial overlaps and back edges regardless of visit order.
        for (lo, hi) in replay.loads {
            ensure!(
                replay
                    .disputed
                    .range(lo.saturating_sub(7)..hi)
                    .next()
                    .is_none(),
                "read of disputed pointer spill"
            );
        }
    }
    Ok(views)
}

// The bypass path leaves the exact entry RSP in RAX. The other path
// goes directly from a checked call into the same vector epilogue.
// Keep RAX observable on both paths. This exit witness never permits
// an address use, a partial integer update or a pointer summary.
fn vector_return(g: &cfg::Graph, frame: &Frame) -> Option<u32> {
    let first = g.blocks.first()?.instructions.first()?;
    if first.rva != g.range.begin_rva
        || capture(&first.instruction) != Some("rax")
        || g.exception.is_some()
        || !g.issues.is_empty()
        || !g.unvisited.is_empty()
    {
        return None;
    }
    let mut continuation = None;
    let mut result = None;
    for b in &g.blocks {
        let last = b.instructions.last()?;
        for l in &b.instructions {
            if l.rva == first.rva {
                continue;
            }
            let i = &l.instruction;
            if i.modifier.is_some() {
                return None;
            }
            match i.flow {
                Flow::Call
                    if i.direct_target().is_some()
                        && last.rva == l.rva
                        && continuation.is_none() =>
                {
                    continuation = Some(b.end_rva);
                }
                Flow::Jump | Flow::Conditional if i.direct_target().is_some() => (),
                Flow::Return
                    if result.is_none()
                        && l.rva == last.rva
                        && vector_exit(&b.instructions, frame) =>
                {
                    result = Some(b.begin_rva);
                }
                Flow::Next if preserves_capture(i) => (),
                _ => return None,
            }
        }
    }
    let ret = result?;
    (continuation == Some(ret)
        && g.edges()
            .any(|e| e.kind == cfg::EdgeKind::Taken && e.target_rva == Some(i64::from(ret))))
    .then_some(ret)
}

fn preserves_capture(i: &Decoded) -> bool {
    // No implicit GPR destinations. Only an explicit RAX-based store
    // can use the capture. The normal walk checks its effective address.
    i.modifier.is_none()
        && i.flow == Flow::Next
        && matches!(
            i.mnemonic,
            "mov"
                | "movaps"
                | "movapd"
                | "movsd"
                | "movss"
                | "xorps"
                | "xorpd"
                | "sub"
                | "add"
                | "test"
                | "cmp"
                | "nop"
        )
        && i.operands.iter().enumerate().all(|(n, op)| match op {
            Register { name, .. } => !matches!(*name, "rax" | "eax" | "ax" | "al" | "ah"),
            Memory {
                base: Some("rax"),
                index: None,
                segment: None,
                address_bits: 64,
                ..
            } => n == 0 && matches!(i.mnemonic, "mov" | "movaps" | "movapd" | "movss" | "movsd"),
            Memory { base, index, .. } => ![base, index]
                .iter()
                .any(|r| matches!(r, Some("rax" | "eax"))),
            _ => true,
        })
}

fn vector_exit(code: &[cfg::Located], frame: &Frame) -> bool {
    let [copy, restore, release, ret] = code else {
        return false;
    };
    let (copy, restore, release, ret) = (
        &copy.instruction,
        &restore.instruction,
        &release.instruction,
        &ret.instruction,
    );
    matches!(copy.mnemonic, "movaps" | "movapd")
        && restore.mnemonic == copy.mnemonic
        && matches!((copy.operands.as_slice(),restore.operands.as_slice()),
            ([Register{name:"xmm0",bits:128},src], [dst,mem @ base_mem!("rsp",_,128)])
            if src==dst && Frame::xmm(*src).zip(frame.xmm_slot(*mem))
                .is_some_and(|slot|frame.xmm_saves().any(|saved|saved==slot)))
        && release.mnemonic == "add"
        && matches!(
            release.operands.as_slice(),
            [
                Register {
                    name: "rsp",
                    bits: 64
                },
                Operand::Immediate { .. }
            ]
        )
        && ret.mnemonic == "ret"
        && ret.operands.is_empty()
        && code.iter().all(|l| l.instruction.modifier.is_none())
}
