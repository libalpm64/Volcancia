//! Entry-relative register origins for fixed-layout frame verification.
//! Normalized operands below are analysis views only. Selection and both
//! encoders continue to use the original operands and instruction offsets.
use super::*;
use std::ops::Range;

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
            Self::Other | Self::PairedChoice | Self::MaybeStack(_) => true,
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
    fn offset(self, n: i64) -> Result<Self> {
        match self {
            Self::Stack(x) => Ok(Self::Stack(
                i32::try_from(i64::from(x) + n).context("stack origin overflow")?,
            )),
            Self::PairedChoice | Self::MaybeStack(_) if n != 0 => Ok(Self::Mixed),
            _ => Ok(self),
        }
    }
}

pub(super) type State = [Origin; 16];

pub(super) fn reg(op: Operand) -> Option<usize> {
    reg_num(op).map(usize::from)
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
        Origin::Mixed | Origin::PairedChoice | Origin::MaybeStack(_) => {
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

// Conservative across joins and loops. Without a lane proof, a vector
// that may have read a pointer spill cannot justify a scalar overwrite.
#[derive(Default)]
struct VectorUse {
    extended: bool,
    pointer_load: bool,
    scalar_overwrite: bool,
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
    loc: &cfg::Located,
    (views, vectors): (&mut BTreeMap<u32, cfg::Located>, &mut VectorUse),
) -> Result<()> {
    let i = &loc.instruction;
    if i.mnemonic == "nop" {
        return Ok(());
    }
    if i.mnemonic == "out" {
        ensure!(
            state[0] == Origin::Other && state[2] == Origin::Other,
            "stack pointer in port write"
        );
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
    let mut derived = None;
    for (n, &op) in i.operands.iter().enumerate() {
        let at = if vectors.extended
            && let base_mem!(base, displacement, bits) = op
            && frame.entry_base(base).is_none()
            && let Some((r, _)) = integer_view(base, 64)
            && let Origin::MaybeStack(offset) = state[r]
        {
            // Keep the actual operand in SSA. The normalized view accounts
            // for the only possible local read and grants no store credit.
            ensure!(
                spills.is_empty()
                    && matches!(bits, 8 | 16 | 32 | 64 | 128)
                    && (matches!(i.mnemonic, "cmp" | "test")
                        || (n == 1
                            && matches!(i.operands.first(), Some(Register { .. }))
                            && (matches!(i.mnemonic, "mov" | "movzx" | "movsx" | "movsxd")
                                || slots::caller_vector_move(i.mnemonic)))),
                "ambiguous stack effect"
            );
            let lo = offset
                .checked_add(displacement)
                .context("choice offset overflow")?;
            let hi = lo
                .checked_add(i32::from(bits / 8))
                .context("choice width overflow")?;
            ensure!(
                (frame.owns_local(lo, hi) && frame.owns_local(offset, offset + 1))
                    || (equivalence::paired_home(frame, lo, hi)
                        && equivalence::paired_home(frame, offset, offset + 1)),
                "unpaired choice read"
            );
            footprints
                .as_ref()
                .and_then(|fp| fp.opaque_relocated())
                .context("missing choice trace")?
                .possible_reads
                .borrow_mut()
                .insert(loc.rva);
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
            ensure!(
                !state
                    .iter()
                    .chain(spills.values())
                    .any(|o| matches!(o, Origin::PairedChoice | Origin::MaybeStack(_))),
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
                        let isolated = footprints
                            .as_ref()
                            .is_some_and(|fp| fp.composed && fp.preserves(target, state));
                        state.iter().enumerate().all(|(r, v)| {
                            *v == Origin::Other
                                || ((matches!(r, 0 | 1 | 2 | 8 | 9 | 10 | 11) || isolated)
                                    && matches!(v, Origin::Stack(_)))
                        }) && frame.frame_pointer.is_none()
                    })
                    .and_then(|target| footprints.as_mut()?.spill_boundary(target))
                    .context("stack spill live at call")?;
                for (&slot, &origin) in spills.iter() {
                    ensure!(
                        private_slot(frame, slot, 32) && frame.usable() >= reserved as u32,
                        "stack spill live at call"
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
            super::calls::bounded_call(
                a,
                frame,
                loc,
                state,
                budget,
                (inputs, spills, &incoming, binding),
                footprints.as_deref_mut(),
            )
        };
        let result = match try_normal() {
            Ok(origin) => origin,
            Err(err) => {
                let Some(trace) = footprints.as_ref().and_then(|fp| fp.opaque_relocated()) else {
                    return Err(err);
                };
                // Fixed-layout relocation already proved exact stack offsets and
                // instruction identity. Model the call as an opaque memory barrier:
                // accept only pointers to owned locals or un-saved home slots,
                // never saved registers or the return address, and clear all
                // definite-initialization and spill facts across the call.
                let safe_escape = |origin: Origin| origin.paired(frame);
                if !frame.valid_call_frame()
                    || i.operands
                        .iter()
                        .any(|&op| reg(op).is_some_and(|r| state[r] != Origin::Other))
                    || ![1, 2, 8, 9].iter().all(|&r| safe_escape(state[r]))
                    || ![0, 10, 11]
                        .iter()
                        .all(|&r| safe_escape(state[r]) || state[r] == Origin::Stack(0))
                    || !spills.iter().all(|(&slot, &origin)| {
                        private_slot(frame, slot, 32) && safe_escape(origin)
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
                ensure!(
                    lo >= -frame.size() && hi <= frame.private_end() && spills.len() < 32,
                    "stack pointer escapes its frame"
                );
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
        && !(opaque_rel
            && !matches!(ops.first(), Some(Memory { .. }))
            && i.modifier.is_none()
            && matches!(
                mem,
                Memory {
                    base: Some(b),
                    segment: None,
                    address_bits: 64,
                    ..
                } if b != "rsp"
                    && b != "rbp"
                    && integer_view(b, 64).is_some_and(|(r, _)| state[r] == Origin::Other)
            ))
    {
        bail!("unverified alias of stack pointer spill")
    }
    let read = |op| {
        reg(op).map_or(Origin::Other, |r| {
            if r == 5
                && let Some(at) = frame.frame_pointer
            {
                Origin::Stack(at)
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
            ("movq" | "movd", [_, src])
                if opaque_rel
                    && vectors.extended
                    && i.modifier.is_none()
                    && matches!(bits, 32 | 64)
                    && matches!(src, Register { name, bits: 128 } if name.starts_with("xmm")) =>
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
            (name, [_, src]) if name.starts_with("cmov") => state[d].merge(
                read(*src),
                frame,
                vectors.extended && bits == 64 && reg(*src).is_some(),
            ),
            ("cmp" | "test" | "bt", _) => return Ok(()),
            _ => {
                if !ops.iter().all(|&op| read(op) == Origin::Other) {
                    ensure!(
                        frame.frame_pointer.is_none() && opaque_registers(loc, state),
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
    } else {
        ensure!(
            ops.iter().all(|&op| read(op) == Origin::Other),
            "stack pointer escapes through store"
        );
    }
    Ok(())
}

pub(in crate::framed) fn resolve(
    a: &Analyzer<'_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    request: Option<(&RangeCompiler<'_, '_>, &mut u128)>,
) -> Result<BTreeMap<u32, cfg::Located>> {
    let index = request.as_ref().map(|(i, _)| *i);
    let original = match walk(
        a,
        frame,
        g,
        f,
        bodies,
        (index, None),
        &OutputProof::default(),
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
        && let Some((_, required)) = request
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
    Err(failure)
}

pub(in crate::framed) fn resolve_paired(
    index: &RangeCompiler<'_, '_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    reads: &mut Vec<PairedCallRead>,
    (linked, composed): (bool, bool),
) -> Result<BTreeMap<u32, cfg::Located>> {
    let trace = paired_calls::Trace {
        linked,
        opaque_relocated: false,
        possible_reads: Default::default(),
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
            ..Default::default()
        },
    )?;
    ensure!(!trace.records.borrow().is_empty(), "missing paired call");
    reads.extend(trace.records.into_inner());
    Ok(views)
}

/// Fixed-layout relocation fallback that models unverified escaping calls as
/// opaque memory barriers. Always records at least one `opaque_barrier` entry
/// so the resulting fragment is classified as conditional SSA.
pub(in crate::framed) fn resolve_opaque_relocated(
    index: &RangeCompiler<'_, '_>,
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    bodies: &BTreeMap<u32, Range<usize>>,
    (reads, possible): (&mut Vec<PairedCallRead>, &mut BTreeSet<u32>),
    (linked, composed): (bool, bool),
) -> Result<BTreeMap<u32, cfg::Located>> {
    // A widened join may require an opaque barrier where a precise walk
    // proved a callee result. Keep that proof first and isolate all records.
    let mut attempt = |extended| {
        let trace = paired_calls::Trace {
            linked,
            opaque_relocated: true,
            possible_reads: Default::default(),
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
                extended,
                ..Default::default()
            },
        )?;
        ensure!(
            trace.records.borrow().iter().any(|r| r.opaque_barrier),
            "missing opaque call barrier"
        );
        possible.extend(trace.possible_reads.into_inner());
        reads.extend(trace.records.into_inner());
        Ok(views)
    };
    attempt(false).or_else(|_: anyhow::Error| attempt(true))
}

#[derive(Default)]
struct OutputProof {
    extended: bool,
    composed: bool,
    extent: u128,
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
    let mut inputs = super::calls::Inputs::from_prefix(frame, prefix);
    inputs.seed_incoming(proof.incoming);
    let opaque = proof.extended && trace.is_some_and(|t| t.opaque_relocated);
    let merge = |x: Origin, y| x.merge(y, frame, opaque);
    let mut flow = Worklist::new(
        root,
        (entry, Spills::new(), inputs),
        |(regs, slots, facts), (new, possible, incoming)| {
            let mut changed = facts.intersect(incoming);
            changed |= provenance::join_possible(slots, possible, merge);
            for (old, &next) in regs.iter_mut().zip(new) {
                let value = merge(*old, next);
                changed |= *old != value;
                *old = value;
            }
            changed
        },
    );
    let mut budget = cfg::MAX_INSTRUCTIONS;
    let mut footprints = index.map(|idx| {
        let mut fp = super::calls::Footprints::new(idx, trace);
        fp.composed = proof.composed;
        fp
    });
    let mut views = BTreeMap::new();
    let mut vectors = VectorUse {
        extended: opaque,
        ..Default::default()
    };
    while let Some(at) = flow.pop() {
        let block = &g.blocks[g
            .blocks
            .binary_search_by_key(&at, |b| b.begin_rva)
            .ok()
            .context("missing stack block")?];
        let (mut state, mut spills, mut inputs) = flow.state(at);
        let release = frame.home_release(block);
        let body = &block.instructions[bodies[&at].clone()];
        budget = budget
            .checked_sub(1 + body.len())
            .context("stack provenance budget")?;
        for (pos, loc) in body.iter().enumerate() {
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
                loc,
                (&mut views, &mut vectors),
            )?;
            ensure!(
                !(vectors.pointer_load && vectors.scalar_overwrite),
                "unverified vector pointer source"
            );
            if loc.instruction.flow != Flow::Call {
                let view = &views.get(&loc.rva).unwrap_or(loc).instruction;
                inputs.observe(frame, view);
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
                    Origin::Mixed | Origin::PairedChoice | Origin::MaybeStack(_) => false,
                };
            ensure!(
                state[0] == Origin::Other || opaque_ret,
                "stack-derived return value"
            );
        }
        let outgoing = (state, spills, inputs);
        for edge in exit.edges(None) {
            if let Some(writes) = proof.edges.get(&(at, edge.rva)) {
                let mut branch = outgoing.clone();
                for &(offset, bytes) in writes {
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
    Ok(views)
}
