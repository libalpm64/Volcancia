//! A stack argument reused as output scratch needs both an existing
//! caller extent and a bound on every access through the escaped pointer.
//! This walk only qualifies an opaque, paired call. It grants no writes.
use super::*;
#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_leaf_outputs.rs"]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Accumulator {
    Scratch,
    Clear,
    Output(i32),
    Stored,
}

fn scratch_xmm(op: &Operand) -> bool {
    matches!(
        op,
        Register {
            name: "xmm0" | "xmm1" | "xmm2" | "xmm3" | "xmm4" | "xmm5",
            bits: 128
        }
    )
}

// An output pointer held in RAX may survive scalar floating-point
// operations, but may not feed a conversion or address another load.
fn scalar(i: &Decoded, acc: &mut Accumulator) -> bool {
    use Accumulator::*;
    let [dst, src] = i.operands.as_slice() else {
        return false;
    };
    if i.mnemonic == "movss"
        && matches!(dst, base_mem!("rax", 0, 32))
        && scratch_xmm(src)
        && matches!(acc, Output(_))
    {
        *acc = Stored;
        return true;
    }
    if !scratch_xmm(dst) {
        return false;
    }
    match i.mnemonic {
        "movss" | "addss" | "subss" | "mulss" | "divss" | "comiss" | "ucomiss" => {
            scratch_xmm(src) || matches!(src, base_mem!("rip" | "rcx" | "rdx" | "r8" | "r9", _, 32))
        }
        "xorps" | "movaps" | "cvtdq2ps" => scratch_xmm(src),
        "movd" | "cvtsi2ss" => {
            reg(*src).is_some_and(|r| !matches!(r, 4 | 5) && (r != 0 || *acc == Clear))
        }
        _ => false,
    }
}

// Permit independent scalar loads before RAX is overwritten. A branch,
// store or any other instruction ends this straight-line proof.
fn discarded(block: &cfg::Block, budget: &mut usize) -> Option<()> {
    for loc in &block.instructions {
        *budget = budget.checked_sub(1)?;
        let i = &loc.instruction;
        if i.modifier.is_some() || i.flow != Flow::Next {
            return None;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            ("movss", [dst, base_mem!("rsp" | "rbp", _, 32)]) if scratch_xmm(dst) => continue,
            (
                "mov",
                [
                    Register {
                        name: "eax",
                        bits: 32,
                    },
                    base_mem!("rsp" | "rbp", _, 32),
                ],
            )
            | (
                "lea",
                [
                    Register {
                        name: "rax",
                        bits: 64,
                    },
                    base_mem!("rsp" | "rbp", _, 0),
                ],
            ) => return Some(()),
            _ => return None,
        }
    }
    None
}

fn step(i: &Decoded, acc: &mut Accumulator, outputs: &BTreeSet<i32>) -> Option<()> {
    use Accumulator::*;
    if i.modifier.is_some() {
        return None;
    }
    if i.flow == Flow::Next && scalar(i, acc) {
        return Some(());
    }
    match i.flow {
        Flow::Return => {
            return (i.mnemonic == "ret" && i.operands.is_empty() && !matches!(acc, Output(_)))
                .then_some(());
        }
        Flow::Jump | Flow::Conditional => return i.direct_target().map(|_| ()),
        Flow::Next
            if matches!(
                i.mnemonic,
                "mov"
                    | "movsxd"
                    | "lea"
                    | "cmp"
                    | "test"
                    | "xor"
                    | "add"
                    | "sub"
                    | "sar"
                    | "shr"
                    | "shl"
                    | "and"
                    | "or"
                    | "nop"
            ) || i.mnemonic.starts_with("cmov") =>
        {
            ()
        }
        _ => return None,
    }
    // Unadjusted RSP. Saves and restores below the stack arguments
    // cannot carry an output pointer. Reject even partial slot aliases.
    match i.operands.as_slice() {
        [
            Register {
                name: "rax",
                bits: 64,
            },
            base_mem!("rsp", d, 64),
        ] if i.mnemonic == "mov" && outputs.contains(d) && !matches!(acc, Output(_)) => {
            *acc = Output(*d);
            return Some(());
        }
        [
            base_mem!("rsp", 8 | 16 | 24 | 32, 64),
            r @ Register { bits: 64, .. },
        ]
        | [
            r @ Register { bits: 64, .. },
            base_mem!("rsp", 8 | 16 | 24 | 32, 64),
        ] if i.mnemonic == "mov" && nonvolatile(reg_num(*r)?) && reg_num(*r)? != 5 => {
            return Some(());
        }
        [base_mem!("rax", 0, 32), src]
            if i.mnemonic == "mov"
                && matches!(acc, Output(_))
                && (matches!(src, Operand::Immediate { .. })
                    || (matches!(src, Register { bits: 32, .. })
                        && !matches!(reg(*src)?, 0 | 4 | 5))) =>
        {
            *acc = Stored;
            return Some(());
        }
        _ => (),
    }
    let kills = matches!(i.mnemonic, "mov" | "movsxd" | "lea")
        && matches!(
            i.operands.first(),
            Some(Register {
                name: "rax" | "eax",
                ..
            })
        );
    for (n, &op) in i.operands.iter().enumerate() {
        let forbidden = |r| matches!(r, 4 | 5) || (r == 0 && *acc != Clear);
        match op {
            Register { .. } if !(n == 0 && kills) && forbidden(reg(op)?) => return None,
            Memory {
                base,
                index,
                address_bits: 64,
                segment: None,
                ..
            } if n != 0 => {
                for name in [base, index].into_iter().flatten() {
                    if forbidden(integer_view(name, 64)?.0) {
                        return None;
                    }
                }
            }
            Memory { .. } => return None,
            _ => (),
        }
    }
    if kills {
        if matches!(acc, Output(_)) {
            return None;
        }
        *acc = Clear;
    }
    Some(())
}

// The helper may be a discovered leaf with no unwind metadata. In that
// case the instruction walk must also rule out any nonvolatile changes.
// The only permitted RSP uses are fixed incoming argument loads.
fn leaf_extent(a: &Analyzer<'_>, g: &cfg::Graph) -> bool {
    let entry = g.range.begin_rva;
    matches!(
        g.origin,
        cfg::Origin::FramelessRegion | cfg::Origin::LeafCandidate
    ) && g.range.unwind_rva.is_none()
        && a.map().lookup(entry).is_none()
        && g.unvisited.is_empty()
        && a.discovery().is_ok_and(|d| {
            d.candidates.get(&entry).is_some_and(|c| {
                c.origin == g.origin
                    && c.range.begin_rva == entry
                    && c.range.end_rva == g.range.end_rva
                    && c.range.unwind_rva.is_none()
            })
        })
        && a.independent_alignment(g).is_ok()
}

fn volatile_only(i: &Decoded) -> bool {
    i.operands.iter().all(|op| match op {
        Register { .. } => {
            scratch_xmm(op) || reg_num(*op).is_some_and(|r| r != 4 && !nonvolatile(r))
        }
        _ => true,
    })
}

fn bounded(g: &cfg::Graph, outputs: &BTreeSet<i32>, budget: &mut usize) -> Option<()> {
    if g.exception.is_some() || !g.issues.is_empty() || g.blocks.len() > 64 {
        return None;
    }
    let mut pending = BTreeMap::from([(g.range.begin_rva, Accumulator::Scratch)]);
    let mut seen = BTreeSet::new();
    for b in &g.blocks {
        let mut acc = pending.remove(&b.begin_rva)?;
        *budget = budget.checked_sub(1 + b.instructions.len())?;
        for l in &b.instructions {
            if g.origin != cfg::Origin::Runtime && !volatile_only(&l.instruction) {
                return None;
            }
            step(&l.instruction, &mut acc, outputs)?;
            if let Accumulator::Output(d) = acc {
                seen.insert(d);
            }
        }
        let last = &b.instructions.last()?.instruction;
        let count = match last.flow {
            Flow::Return => 0,
            Flow::Conditional => 2,
            _ => 1,
        };
        if b.edges.len() != count {
            return None;
        }
        for e in &b.edges {
            let pc = u32::try_from(e.target_rva?).ok()?;
            if e.resolution != cfg::Resolution::Block
                || pc <= b.begin_rva
                || pending.insert(pc, acc).is_some_and(|old| old != acc)
            {
                return None;
            }
        }
    }
    (pending.is_empty() && &seen == outputs).then_some(())
}

pub(super) fn qualifies(
    a: &Analyzer<'_>,
    frame: &Frame,
    (g, loc): (&cfg::Graph, &cfg::Located),
    state: &State,
    spills: &Spills,
    entry: u128,
    budget: &mut usize,
) -> Option<()> {
    if entry == 0
        || g.exception.is_some()
        || spills.is_empty()
        || state[1..].iter().any(|o| *o != Origin::Other)
        || !matches!(state[0], Origin::Stack(_) | Origin::Other)
    {
        return None;
    }
    let mut outputs = BTreeSet::new();
    let mut incoming = false;
    let after_slots = spills.keys().next_back()?.checked_add(8)?;
    if matches!(state[0], Origin::Stack(_)) && !spills.values().any(|o| *o == state[0]) {
        return None;
    }
    for (&slot, &o) in spills.iter() {
        let Origin::Stack(at) = o else { return None };
        if !private_slot(frame, slot, 32) {
            return None;
        }
        outputs.insert(slot.checked_add(frame.size())?.checked_add(8)?);
        let end = at.checked_add(4)?;
        if at >= 40 && end <= 136 && at % 8 == 0 && arguments::bytes(at - 40, 4) & !entry == 0 {
            incoming = true;
        } else if !equivalence::paired_home(frame, at, end)
            && !(frame.owns_local(at, end) && at >= after_slots)
        {
            return None;
        }
    }
    // RAX may still hold the last output address on return. Require a
    // full kill before the caller can observe it or propagate an alias.
    let next = loc.rva.checked_add(u32::from(loc.instruction.len))?;
    let b = &g.blocks[g.blocks.binary_search_by_key(&next, |b| b.begin_rva).ok()?];
    if !incoming {
        return None;
    }
    discarded(b, budget)?;
    let target = u32::try_from(loc.instruction.direct_target()?).ok()?;
    let callee = a.at(target).ok()?;
    if callee.range.begin_rva != target
        || (callee.origin != cfg::Origin::Runtime && !leaf_extent(a, &callee))
    {
        return None;
    }
    bounded(&callee, &outputs, budget)
}

// A pointer to the upper half of an incoming word has only four
// bytes left. Check every access in the actual leaf, including loads.
// Require byte values to come from this window and no pointer copies.
// This proves a bound only. The paired call still kills all facts.
fn byte_window(body: &[cfg::Located]) -> Option<()> {
    let (last, steps) = body.split_last()?;
    let ret = &last.instruction;
    if ret.flow != Flow::Return
        || ret.mnemonic != "ret"
        || ret.modifier.is_some()
        || !ret.operands.is_empty()
        || ret.len != 1
    {
        return None;
    }
    let mut defined = BTreeSet::new();
    let mut written = false;
    for l in steps {
        let i = &l.instruction;
        if i.flow != Flow::Next || i.modifier.is_some() {
            return None;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            ("movzx", [dst @ Register { bits: 32, .. }, base_mem!("rcx", 0..=3, 8)]) => {
                let r = reg(*dst)?;
                if !matches!(r, 0 | 2 | 8..=11) {
                    return None;
                }
                defined.insert(r);
            }
            ("mov", [base_mem!("rcx", 0..=3, 8), src @ Register { bits: 8, .. }])
                if defined.contains(&reg(*src)?) =>
            {
                written = true
            }
            _ => return None,
        }
    }
    (written && defined.contains(&0)).then_some(())
}

pub(super) fn upper_word(
    a: &Analyzer<'_>,
    call: &Decoded,
    at: i32,
    budget: &mut usize,
) -> Option<u128> {
    if !(44..=132).contains(&at) || at % 8 != 4 {
        return None;
    }
    let target = u32::try_from(call.direct_target()?).ok()?;
    let g = a.at(target).ok()?;
    let [b] = g.blocks.as_slice() else {
        return None;
    };
    *budget = budget.checked_sub(b.instructions.len() + 1)?;
    if g.range.begin_rva != target
        || b.begin_rva != target
        || b.end_rva != g.range.end_rva
        || !g.issues.is_empty()
        || g.exception.is_some()
        || !b.edges.is_empty()
        || !leaf_extent(a, &g)
    {
        return None;
    }
    byte_window(&b.instructions)?;
    Some(arguments::bytes(at - 44, 8))
}
