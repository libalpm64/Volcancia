//! Definite writes in the Win64 outgoing area. All aliases refer to the
//! post-prologue RSP. A join must agree on both the register and its offset.
use super::*;
use Operand::*;

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(super) struct State {
    pub written: Mask,
    aliases: [Option<i32>; 16],
}

impl State {
    pub fn invalidate_count(&mut self) {
        self.aliases[1] = None;
    }
    pub fn meet(mut self, other: Self) -> Self {
        self.written &= other.written;
        for (a, b) in self.aliases.iter_mut().zip(other.aliases) {
            if *a != b {
                *a = None;
            }
        }
        self
    }

    fn base(&self, frame: &Frame, name: &str) -> Option<i32> {
        match name {
            "rsp" => frame.allocated_base(name),
            "rbp" if frame.frame_pointer.is_some() => frame.allocated_base(name),
            _ => self.aliases[integer_view(name, 64)?.0],
        }
    }

    fn address(&self, frame: &Frame, operand: Operand) -> Option<i32> {
        let base_mem!(name, displacement, _) = operand else {
            return None;
        };
        self.base(frame, name)?.checked_add(displacement)
    }

    // With a variable RSP displacement, RBP and other aliases no longer
    // denote fixed outgoing slots. Count only direct stores at current
    // RSP, and discard the mask on any other potential memory write.
    pub(super) fn rsp_step(self, frame: &Frame, i: &Decoded) -> Option<Self> {
        // A constant read-modify-write defines the addressed bits on
        // normal completion. Retain the original memory read and flags.
        if super::fixed::constant_update(i)
            && matches!(i.operands.first(), Some(base_mem!("rsp", _, _)))
        {
            let mut next = self.step_constants(frame, i)?;
            next.aliases.fill(None);
            return Some(next);
        }
        let mut next = self.step(frame, i)?;
        next.aliases.fill(None);
        match i.operands.first() {
            Some(base_mem!("rsp", _, _)) if i.mnemonic == "mov" && i.modifier.is_none() => {}
            Some(Memory { .. }) if !matches!(i.mnemonic, "test" | "cmp" | "bt") => next.written = 0,
            _ => next.written &= self.written,
        }
        Some(next)
    }

    // Only the final caller replay can use this evidence. A direct AND
    // with zero or OR with all ones defines every bit on the normal
    // path. It does not remove the original read, flags or possible fault.
    pub(super) fn step_constants(mut self, frame: &Frame, i: &Decoded) -> Option<Self> {
        if let Some(base_mem!("rsp", offset, bits)) = i.operands.first()
            && super::fixed::constant_update(i)
        {
            self.written |= bytes(offset.checked_sub(32)?, bits / 8);
            return Some(self);
        }
        self.step(frame, i)
    }

    pub fn step(mut self, frame: &Frame, i: &Decoded) -> Option<Self> {
        let op = i.mnemonic;
        // Only vector destinations in the explicit computation set.
        // A memory source cannot change RSP, a pointer alias or the
        // outgoing byte mask. Extractions to memory or GPRs fall through.
        if i.flow == Flow::Next
            && i.modifier.is_none()
            && matches!(i.operands.first(), Some(Register {name,bits:128}) if name.starts_with("xmm"))
            && slots::vector_compute(op)
        {
            return Some(self);
        }
        // Only unconditional stores establish bytes. A derived stack pointer
        // must still be exact at the store, even if the value is unknown.
        let store = op == "mov" || slots::caller_vector_move(op) || op.starts_with("set");
        if store
            && i.modifier.is_none()
            && let Some(&dst @ Memory { bits, .. }) = i.operands.first()
            && let Some(offset) = self.address(frame, dst)
        {
            self.written |= bytes(offset.checked_sub(32)?, bits / 8);
            return Some(self);
        }
        self.written = match (i.modifier, op, i.operands.first()) {
            // Preserve the frame, never a previous argument across a
            // potentially aliasing update. XADD also overwrites its source.
            (_, "bts" | "btr" | "btc", Some(Memory { .. }))
            | (
                Some("lock"),
                "add" | "sub" | "or" | "and" | "xor" | "inc" | "dec",
                Some(Memory { .. }),
            ) => 0,
            (None | Some("lock"), "xadd" | "xchg", Some(Memory { .. }))
                if matches!(
                    i.operands.get(1).copied().and_then(reg_num),
                    Some(0..=3 | 6..=15)
                ) =>
            {
                0
            }
            (None, "pause" | "lfence" | "mfence" | "sfence", _) => self.written,
            _ => outgoing_transfer(frame, i, self.written)?,
        };
        // Only these forms can propagate pointers. Unmodeled implicit and
        // multi-register destinations invalidate every derived address.
        if i.is_prefetch() || matches!(op, "cmp" | "test" | "bt" | "nop" | "endbr64") {
            return Some(self);
        }
        if i.modifier.is_none()
            && matches!(
                op,
                "mov" | "lea" | "movzx" | "movsx" | "movsxd" | "add" | "sub" | "xor" | "and" | "or"
            )
        {
            if let [dst @ Register { bits, .. }, src] = i.operands.as_slice()
                && let Some(n) = reg_num(*dst)
            {
                let n = usize::from(n);
                self.aliases[n] = match (op, *bits, *src) {
                    ("lea", 64, m) => self.address(frame, m),
                    ("mov", 64, Register { name, bits: 64 }) => self.base(frame, name),
                    (
                        "add" | "sub",
                        64,
                        Immediate {
                            raw, encoded_bits, ..
                        },
                    ) => {
                        let delta = match encoded_bits {
                            8 => Some(i32::from(raw as i8)),
                            32 => Some(raw as i32),
                            _ => None,
                        };
                        self.aliases[n].zip(delta).and_then(|(at, delta)| {
                            if op == "add" {
                                at.checked_add(delta)
                            } else {
                                at.checked_sub(delta)
                            }
                        })
                    }
                    _ => None,
                };
            }
        } else {
            self.aliases.fill(None);
        }
        Some(self)
    }
}

// A chained caller can run ordinary code between its allocation and
// its final save. The full chain has already passed depth, entry, gap
// and secondary-save checks. The handler, when present, is a verified GS
// cookie. Use the checked physical prefix, including a saved working RBP.
// For a split setup replay from allocation so intervening calls consume
// the previous outgoing writes.
pub(super) fn chained_setup(
    g: &cfg::Graph,
    u: &UnwindInfo,
    handler: Option<u32>,
) -> Option<(Frame, u32)> {
    if u.version != 1
        || u.handler_rva != handler
        || u.chain.is_some()
        || u.frame_register.is_some()
        || g.exception.is_some()
        || !g.issues.is_empty()
        || g.origin != cfg::Origin::Runtime
    {
        return None;
    }
    let root = g.range.begin_rva;
    // A register guard can return before any allocation. EntrySplit
    // checks both edges, the bare RET and every edge into setup. Only
    // the fallthrough can reach a call in this verified chain.
    if handler.is_none() && crate::framed::frame::EntrySplit::prove(g, u).is_some() {
        let frame = homes::decode(g, u, None, true).ok()?;
        frame.check_fixed_record(u, None).ok()?;
        return Some((frame, allocation_end(root, u)?));
    }
    let (frame, start) = homes::call_frame(g, u, handler, true).ok().or_else(|| {
        // A cold path can tail out before delayed saves. Reuse the
        // region proof for its release and replay the body from SUB.
        if handler.is_some() {
            return None;
        }
        let frame = homes::split_region(g, u, None).ok()?;
        frame.check_fixed_record(u, None).ok()?;
        Some((frame, allocation_end(root, u)?))
    })?;
    if start <= root
        || start > root.checked_add(u.prologue_size.into())?
        || g.edges().any(|edge| {
            edge.resolution == Resolution::Block
                && edge.target_rva.is_none_or(|pc| pc < i64::from(start))
        })
    {
        return None;
    }
    Some((frame, start))
}

pub(super) fn allocation_end(root: u32, u: &UnwindInfo) -> Option<u32> {
    let code = u
        .codes
        .iter()
        .find(|c| matches!(c.op, Operation::Allocate { .. }))?;
    root.checked_add(code.end_offset.into())
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/arguments_outgoing.rs"]
mod tests;
