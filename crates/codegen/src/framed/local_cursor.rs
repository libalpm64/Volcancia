//! Bound a pointer walking a private array across several basic blocks.
//! The only new fact is a range of possible local bases at the back edge.
//! Ordinary access checks still validate each read's width and displacement.
//! Neither the exit edge nor a possible write receives a definite address.
use super::*;
use cfg::{EdgeKind, Resolution};

fn saved(op: Operand) -> Option<usize> {
    let r = reg(op)?;
    (r != 4 && r != 5 && nonvolatile(r as u8)).then_some(r)
}

fn constant(op: Operand) -> Option<i32> {
    let Operand::Immediate {
        raw,
        encoded_bits,
        sign_extended,
        ..
    } = op
    else {
        return None;
    };
    if sign_extended && raw >= 1u64.checked_shl(u32::from(encoded_bits.checked_sub(1)?))? {
        return None;
    }
    i32::try_from(raw).ok()
}

// Both expressions must name the very same local base. Keep the positive
// operand as a bounded may-alias for the subsequent store. A variable
// store can never initialize a particular private slot.
pub(super) fn local_sum(
    frame: &Frame,
    state: &State,
    (r, offset): (usize, i32),
    i: &Decoded,
    range: impl FnOnce() -> Option<(u64, u64)>,
) -> Option<(usize, Origin)> {
    let [
        dst @ Register { bits: 64, .. },
        src @ Register { bits: 64, .. },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    let (d, s) = (reg(*dst)?, reg(*src)?);
    if i.mnemonic != "add"
        || i.modifier.is_some()
        || i.flow != Flow::Next
        || state[r] != Origin::Mixed
        || matches!(d, 4 | 5)
        || matches!(s, 4 | 5)
        || state[d] != Origin::Stack(offset)
        || state[s] != Origin::Other
    {
        return None;
    }
    let (a, b) = range()?;
    let lo = offset.checked_add(i32::try_from(a).ok()?)?;
    let hi = offset.checked_add(i32::try_from(b).ok()?)?;
    (lo < hi && frame.owns_local(offset, hi.checked_add(1)?))
        .then_some((d, Origin::LocalChoice(lo, hi)))
}

pub(super) fn cancelled_load(i: &Decoded, r: usize, d: usize) -> bool {
    i.mnemonic == "mov"
        && i.modifier.is_none()
        && i.flow == Flow::Next
        && matches!(i.operands.as_slice(), [Register{bits:32,..},Memory {base:Some(base),index:Some(index),scale:1,bits:32,address_bits:64,segment:None,..}]
            if integer_view(base,64)==Some((r,0)) && integer_view(index,64)==Some((d,0)))
}

struct Cursor {
    pointer: usize,
    counter: usize,
    step: Operand,
    step_reg: Option<usize>,
    limit: Option<i32>,
}

impl Cursor {
    // No calls or implicit destinations may intervene in a counted
    // increment loop. Both registers are checked at every predecessor.
    fn increment(latch: &cfg::Block, head: u32) -> Option<Self> {
        let [.., inc, add, cmp, jb] = latch.instructions.as_slice() else {
            return None;
        };
        let [i, a, c, j] = [inc, add, cmp, jb].map(|l| &l.instruction);
        if [i, a, c, j].iter().any(|i| i.modifier.is_some())
            || [i.mnemonic, a.mnemonic, c.mnemonic, j.mnemonic] != ["inc", "add", "cmp", "jb"]
            || j.flow != Flow::Conditional
            || j.direct_target() != Some(head.into())
            || head > latch.begin_rva
        {
            return None;
        }
        let [counter @ Register { bits: 32, .. }, limit] = c.operands.as_slice() else {
            return None;
        };
        let [ptr @ Register { bits: 64, .. }, step] = a.operands.as_slice() else {
            return None;
        };
        let (pointer, counter_id) = (saved(*ptr)?, reg(*counter)?);
        if counter_id == pointer
            || matches!(counter_id, 4 | 5)
            || i.operands.as_slice() != [*counter]
        {
            return None;
        }
        Some(Self {
            pointer,
            counter: counter_id,
            step: *step,
            step_reg: None,
            limit: Some(constant(*limit)?),
        })
    }

    fn explicit(i: &Decoded) -> bool {
        i.modifier.is_none()
            && (matches!(
                i.mnemonic,
                "mov"
                    | "lea"
                    | "movzx"
                    | "movsx"
                    | "movsxd"
                    | "add"
                    | "sub"
                    | "and"
                    | "or"
                    | "xor"
                    | "shl"
                    | "shr"
                    | "cmp"
                    | "test"
                    | "nop"
                    | "inc"
                    | "dec"
            ) || (i.mnemonic == "imul" && i.operands.len() > 1)
                || (matches!(i.flow, Flow::Conditional | Flow::Jump)
                    && i.mnemonic.starts_with('j')))
    }

    // Only nonvolatile registers can carry this invariant through a call.
    fn parse(latch: &cfg::Block, head: u32) -> Option<Self> {
        let [.., advance, sub, jump] = latch.instructions.as_slice() else {
            return None;
        };
        let (a, c, j) = (&advance.instruction, &sub.instruction, &jump.instruction);
        if j.mnemonic != "jne"
            || j.flow != Flow::Conditional
            || j.direct_target() != Some(head.into())
            || [a, c, j].iter().any(|i| i.modifier.is_some())
            || head > latch.begin_rva
        {
            return None;
        }
        let [counter @ Register { bits: 32 | 64, .. }, one] = c.operands.as_slice() else {
            return None;
        };
        if c.mnemonic != "sub" || constant(*one) != Some(1) {
            return None;
        }
        let n = saved(*counter)?;
        let [ptr @ Register { bits: 64, .. }, step] = a.operands.as_slice() else {
            return None;
        };
        let r = saved(*ptr)?;
        if r == n || a.mnemonic != "add" {
            return None;
        }
        let step_reg = match step {
            Register { bits: 64, .. } => Some(saved(*step)?),
            Operand::Immediate { .. } => None,
            _ => return None,
        };
        if step_reg.is_some_and(|s| s == n || s == r) {
            return None;
        }
        Some(Self {
            pointer: r,
            counter: n,
            step: *step,
            step_reg,
            limit: None,
        })
    }

    // Search backwards for the last definition of each input. LEA can form
    // the stride from the initial count only if that count hasn't changed.
    fn initial(&self, frame: &Frame, setup: &[cfg::Located], budget: &mut usize) -> Option<Origin> {
        let (r, n, step_reg) = (self.pointer, self.counter, self.step_reg);
        let mut stride = constant(self.step);
        let mut adjust = None;
        let mut start = None;
        let mut count = None;
        let mut zero = n;
        for loc in setup.iter().rev() {
            *budget = budget.checked_sub(1)?;
            let i = &loc.instruction;
            if i.modifier.is_some() || (self.limit.is_some() && !Self::explicit(i)) {
                return None;
            }
            let w = writes(i);
            if start.is_none() && w & (1 << r) != 0 {
                let [dst @ Register { bits: 64, .. }, base_mem!(base, disp, _)] =
                    i.operands.as_slice()
                else {
                    return None;
                };
                if i.mnemonic != "lea" || reg(*dst) != Some(r) {
                    return None;
                }
                start = Some(frame.entry_base(base)?.checked_add(*disp)?);
            }
            if let Some(s) = step_reg
                && stride.is_none()
                && adjust.is_none()
                && w & (1 << s) != 0
            {
                match (i.mnemonic, i.operands.as_slice()) {
                    ("mov", [dst @ Register { bits: 32 | 64, .. }, val])
                        if reg(*dst) == Some(s) =>
                    {
                        stride = Some(constant(*val)?)
                    }
                    (
                        "lea",
                        [
                            dst @ Register { bits: 32 | 64, .. },
                            base_mem!(base, disp, _),
                        ],
                    ) if reg(*dst) == Some(s)
                        && integer_view(base, 64) == Some((n, 0))
                        && count.is_none() =>
                    {
                        adjust = Some(*disp)
                    }
                    _ => return None,
                }
            }
            if let Some(limit) = self.limit
                && count.is_none()
                && w & (1 << zero) != 0
            {
                let [dst @ Register { bits: 32, .. }, src] = i.operands.as_slice() else {
                    return None;
                };
                if reg(*dst) != Some(zero) {
                    return None;
                }
                match i.mnemonic {
                    "xor" | "sub" if dst == src => count = Some(limit),
                    "mov" if constant(*src) == Some(0) => count = Some(limit),
                    "mov" if matches!(src, Register { bits: 32, .. }) => zero = reg(*src)?,
                    _ => return None,
                }
            } else if self.limit.is_none() && count.is_none() && w & (1 << n) != 0 {
                let [dst @ Register { bits: 32 | 64, .. }, v] = i.operands.as_slice() else {
                    return None;
                };
                if i.mnemonic != "mov" || reg(*dst) != Some(n) {
                    return None;
                }
                count = Some(constant(*v)?);
            }
            if count.is_some() && start.is_some() && (stride.is_some() || adjust.is_some()) {
                break;
            }
        }
        let (lo, trips) = (start?, count?);
        let stride = match adjust {
            Some(disp) => trips.checked_add(disp)?,
            None => stride?,
        };
        if stride <= 0 || trips < 2 {
            return None;
        }
        let hi = lo.checked_add((trips - 1).checked_mul(stride)?)?;
        if !frame.owns_local(lo, hi.checked_add(1)?) {
            return None;
        }
        Some(Origin::LocalChoice(lo, hi))
    }

    // Check every edge, including jumps from blocks located after the loop.
    // Early exits are fine. Reentry must pass through setup again.
    fn check_loop(
        &self,
        g: &cfg::Graph,
        pre: &cfg::Block,
        latch: &cfg::Block,
        budget: &mut usize,
    ) -> Option<()> {
        let head = pre.end_rva;
        let mask = (1 << self.pointer) | (1 << self.counter) | self.step_reg.map_or(0, |s| 1 << s);
        let mut entry = false;
        for b in &g.blocks {
            *budget = budget.checked_sub(1 + b.edges.len())?;
            let inside = (head..=latch.begin_rva).contains(&b.begin_rva);
            for e in &b.edges {
                if e.kind == EdgeKind::Call {
                    continue;
                }
                if e.resolution == Resolution::Indirect {
                    return None;
                }
                if e.resolution != Resolution::Block {
                    continue;
                }
                let target = u32::try_from(e.target_rva?).ok()?;
                if target == head {
                    if b.begin_rva == pre.begin_rva && e.kind == EdgeKind::Fallthrough {
                        entry = true;
                    } else if b.begin_rva != latch.begin_rva || e.kind != EdgeKind::Taken {
                        return None;
                    }
                } else if target > head
                    && target <= latch.begin_rva
                    && (!inside || b.begin_rva == latch.begin_rva)
                {
                    return None;
                }
            }
            if inside {
                let body = if b.begin_rva == latch.begin_rva {
                    &b.instructions[..b
                        .instructions
                        .len()
                        .checked_sub(if self.limit.is_some() { 4 } else { 3 })?]
                } else {
                    b.instructions.as_slice()
                };
                *budget = budget.checked_sub(body.len())?;
                if body.iter().any(|l| {
                    writes(&l.instruction) & mask != 0
                        || (self.limit.is_some() && !Self::explicit(&l.instruction))
                }) {
                    return None;
                }
            }
        }
        entry.then_some(())
    }
}
fn incoming<'a>(g: &'a cfg::Graph, b: &cfg::Block, kinds: &[EdgeKind]) -> Option<&'a cfg::Block> {
    if b.begin_rva == g.range.begin_rva {
        return None;
    }
    let mut found = None;
    for pred in &g.blocks {
        for edge in &pred.edges {
            if edge.resolution == Resolution::Indirect && edge.kind != EdgeKind::Call {
                return None;
            }
            if edge.target_rva != Some(b.begin_rva.into()) {
                continue;
            }
            if found.is_some()
                || edge.resolution != Resolution::Block
                || !kinds.contains(&edge.kind)
                || edge.from_rva != pred.instructions.last()?.rva
            {
                return None;
            }
            found = Some(pred);
        }
    }
    found
}

// Some container growth paths rebase an element reference across a call.
// Prove that the subtraction is an element offset, not a surviving frame
// address. This does not establish a new allocation or its contents.
pub(super) fn element_offset(
    frame: &Frame,
    g: &cfg::Graph,
    block: &cfg::Block,
    state: &State,
    clear: impl Fn(u32, u32) -> bool,
) -> Option<usize> {
    let [local, sub, mask, add, ..] = block.instructions.as_slice() else {
        return None;
    };
    let [dst @ Register { bits: 64, .. }, base_mem!(fp, disp, _)] =
        local.instruction.operands.as_slice()
    else {
        return None;
    };
    let [left, old @ Register { bits: 64, .. }] = sub.instruction.operands.as_slice() else {
        return None;
    };
    let [sum, slot @ base_mem!(owner, field, 64)] = add.instruction.operands.as_slice() else {
        return None;
    };
    let d = reg(*dst)?;
    let base = reg(*old)?;
    if !nonvolatile(base as u8) || (base == 5 && frame.frame_pointer.is_some()) {
        return None;
    }
    let (object, 0) = integer_view(owner, 64)? else {
        return None;
    };
    let at = frame.entry_base(fp)?.checked_add(*disp)?;
    if g.exception.is_some()
        || !g.issues.is_empty()
        || matches!(d, 4 | 5)
        || d == base
        || d == object
        || object == base
        || !nonvolatile(object as u8)
        || frame.entry_base(owner).is_some()
        || state[d] != Origin::Stack(at)
        || state[base] != Origin::Other
        || state[object] != Origin::Other
        || left != dst
        || sum != dst
        || [local, sub, mask, add].map(|l| l.instruction.mnemonic) != ["lea", "sub", "and", "add"]
        || [local, sub, mask, add]
            .iter()
            .any(|l| l.instruction.flow != Flow::Next || l.instruction.modifier.is_some())
    {
        return None;
    }

    // Work back through the sole continuation and both unsigned guards.
    let grow = incoming(g, block, &[EdgeKind::Continuation])?;
    let high = incoming(g, grow, &[EdgeKind::Fallthrough])?;
    let low = incoming(g, high, &[EdgeKind::Fallthrough])?;
    if low.end_rva != high.begin_rva
        || high.end_rva != grow.begin_rva
        || grow.end_rva != block.begin_rva
    {
        return None;
    }
    let [load, first, cmp, jb] = low.instructions.as_slice() else {
        return None;
    };
    let [shift, second, end, limit, jae] = high.instructions.as_slice() else {
        return None;
    };
    let (call, args) = grow.instructions.split_last()?;
    let [start @ Register { bits: 64, .. }, address] = first.instruction.operands.as_slice() else {
        return None;
    };
    let [len @ Register { bits: 64, .. }, power] = shift.instruction.operands.as_slice() else {
        return None;
    };
    let width = 1i32.checked_shl(constant(*power)?.try_into().ok()?)?;
    let [
        masked,
        Operand::Immediate {
            raw,
            encoded_bits: 8,
            sign_extended: true,
        },
    ] = mask.instruction.operands.as_slice()
    else {
        return None;
    };
    let n = reg(*len)?;
    let temp = reg(*start)?;
    if !(2..=128).contains(&width)
        || !frame.owns_local(at, at.checked_add(width)?)
        || masked != dst
        || *raw != u64::try_from(256 - width).ok()?
        || [base, object, 4, 5].contains(&n)
        || [base, object, n, 4, 5].contains(&temp)
        || [load, first, cmp, jb].map(|l| l.instruction.mnemonic) != ["mov", "lea", "cmp", "jb"]
        || [shift, second, end, limit, jae].map(|l| l.instruction.mnemonic)
            != ["shl", "lea", "add", "cmp", "jae"]
        || load.instruction.operands != [*old, *slot]
        || *address != local.instruction.operands[1]
        || second.instruction.operands != [*start, *address]
        || cmp.instruction.operands != [*start, *old]
        || end.instruction.operands != [*len, *old]
        || limit.instruction.operands != [*start, *len]
        || jb.instruction.direct_target()? != jae.instruction.direct_target()?
        || call.instruction.flow != Flow::Call
        || (i64::from(g.range.begin_rva)..i64::from(g.range.end_rva))
            .contains(&call.instruction.direct_target()?)
        || args.len() > 6
        || args.iter().any(|l| {
            !matches!(l.instruction.mnemonic, "lea" | "mov")
                || writes(&l.instruction) & ((1 << base) | (1 << object) | (1 << 4) | (1 << 5)) != 0
        })
        || [low, high, grow].iter().any(|b| {
            b.instructions
                .iter()
                .any(|l| l.instruction.modifier.is_some())
        })
        || !clear(
            low.begin_rva,
            add.rva.checked_add(u32::from(add.instruction.len))?,
        )
    {
        return None;
    }

    // The count is a zero-extended dword. Scaling cannot overflow, and
    // old <= local < old + count * width rules out end-address wrap.
    // Rounding down therefore gives an index strictly below count.
    let mut at = low;
    let mut remaining = 32usize;
    for _ in 0..3 {
        let init = incoming(g, at, &[EdgeKind::Fallthrough, EdgeKind::Taken])?;
        for l in init.instructions.iter().rev() {
            remaining = remaining.checked_sub(1)?;
            let i = &l.instruction;
            if i.modifier.is_some() {
                return None;
            }
            if i.flow == Flow::Conditional && i.mnemonic.starts_with('j')
                || matches!(i.mnemonic, "cmp" | "test")
                || cfg::bounds::vector_only(i)
            {
                continue;
            }
            if !matches!(
                i.mnemonic,
                "mov" | "lea" | "movzx" | "and" | "or" | "xor" | "add" | "sub"
            ) {
                return None;
            }
            if writes(i) & ((1 << n) | (1 << object)) == 0 {
                continue;
            }
            let [count @ Register { bits: 32, .. }, base_mem!(name, off, 32)] =
                i.operands.as_slice()
            else {
                return None;
            };
            return (i.mnemonic == "mov"
                && reg(*count) == Some(n)
                && name == owner
                && *off == field.checked_add(8)?
                && clear(l.rva + 1, init.end_rva))
            .then_some(d);
        }
        if !clear(init.begin_rva, init.end_rva) {
            return None;
        }
        at = init;
    }
    None
}

pub(super) fn prove(
    frame: &Frame,
    g: &cfg::Graph,
    bodies: &BTreeMap<u32, Range<usize>>,
) -> BTreeMap<(u32, u32), (usize, Origin)> {
    let mut found = BTreeMap::new();
    if g.exception.is_some() || !g.issues.is_empty() {
        return found;
    }
    let mut budget = cfg::MAX_INSTRUCTIONS;
    for b in &g.blocks {
        for e in &b.edges {
            if e.kind == EdgeKind::Taken
                && e.resolution == Resolution::Block
                && let Some(head) = e.target_rva.and_then(|v| u32::try_from(v).ok())
                && let Some(cursor) = Cursor::parse(b, head).or_else(|| Cursor::increment(b, head))
                && let Ok(pos) = g.blocks.binary_search_by_key(&head, |b| b.begin_rva)
                && pos > 0
                && g.range.begin_rva < head
            {
                let pre = &g.blocks[pos - 1];
                if pre.end_rva == head
                    && let Some(setup) = bodies
                        .get(&pre.begin_rva)
                        .and_then(|range| pre.instructions.get(range.clone()))
                    && let Some(origin) = cursor.initial(frame, setup, &mut budget)
                    && cursor.check_loop(g, pre, b, &mut budget).is_some()
                {
                    found.insert((b.begin_rva, head), (cursor.pointer, origin));
                }
            }
        }
    }
    found
}
