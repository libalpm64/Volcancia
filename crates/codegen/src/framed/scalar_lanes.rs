//! Track scalar low-byte writes independently of the upper bytes.
//! Only a matching narrow source can consume this evidence. All pointer
//! arguments, addressing and full spills still use the whole origin.
use super::*;

#[derive(Clone, Copy, Default)]
pub(super) struct Lanes {
    clean: [u8; 16],
    scratch: u16,
    pub(super) difference: Option<(usize, i32)>,
    pub(super) paired_rax: bool,
}

impl Lanes {
    pub(super) fn entry(paired_rax: bool) -> Self {
        Self {
            clean: [0; 16],
            scratch: 0,
            difference: None,
            paired_rax,
        }
    }
    pub(super) fn meet(&mut self, other: &Self) -> bool {
        let before = (self.clean, self.paired_rax, self.scratch, self.difference);
        self.paired_rax &= other.paired_rax;
        self.scratch &= other.scratch;
        if self.difference != other.difference {
            self.difference = None;
        }
        for (a, b) in self.clean.iter_mut().zip(other.clean) {
            *a &= b;
        }
        (self.clean, self.paired_rax, self.scratch, self.difference) != before
    }

    // At a join, an intact entry RSP capture and a non-frame value
    // become Mixed. Both are individually permitted in volatile scratch
    // registers at a paired call. This fact is never an address or a
    // scalar value. Even a one-byte update revokes it.
    pub(super) fn seed_scratch(&mut self, state: &State) {
        self.scratch = 0;
        for r in [0, 10, 11] {
            if matches!(state[r], Origin::Other | Origin::Stack(0)) {
                self.scratch |= 1 << r;
            }
        }
    }
    pub(super) fn intact_scratch(&self, r: usize) -> bool {
        matches!(r, 0 | 10 | 11) && self.scratch & (1 << r) != 0
    }

    fn lane(op: Operand) -> Option<(usize, u8)> {
        let Register {
            name,
            bits: bits @ (8 | 16),
        } = op
        else {
            return None;
        };
        let (r, offset) = integer_view(name, bits)?;
        if matches!(r, 4 | 5) {
            return None;
        }
        Some((
            r,
            match (bits, offset) {
                (8, 0) => 1,
                (8, 8) => 2,
                (16, 0) => 3,
                _ => return None,
            },
        ))
    }

    pub(super) fn contains(self, op: Operand) -> bool {
        Self::lane(op).is_some_and(|(r, m)| self.clean[r] & m == m)
    }

    // A call, implicit destination or multi-output instruction drops the
    // partial facts. Only plain moves and SETcc create new ones. Operand
    // checks and spill overlap validation run before recording the result.
    pub(super) fn advance(&mut self, i: &Decoded, before: &State, after: &State) {
        let ops = i.operands.as_slice();
        let first = ops.first().copied();
        let scalar = matches!(
            i.mnemonic,
            "mov"
                | "lea"
                | "movzx"
                | "movsx"
                | "movsxd"
                | "add"
                | "sub"
                | "or"
                | "and"
                | "xor"
                | "inc"
                | "dec"
                | "neg"
                | "not"
                | "shl"
                | "shr"
                | "sar"
        ) || i.mnemonic.starts_with("set")
            || i.mnemonic.starts_with("cmov")
            || slots::caller_vector_move(i.mnemonic);
        let flags_only = matches!(i.mnemonic, "cmp" | "test" | "bt" | "nop");
        // Keep a single non-frame value minus a known local address.
        // Mixed stays in force for every use except a cancelling load.
        if i.modifier.is_some()
            || i.flow == Flow::Call
            || i.mnemonic.starts_with("loop")
            || (i.flow == Flow::Next
                && !flags_only
                && (!scalar || first.and_then(reg) == self.difference.map(|x| x.0)))
        {
            self.difference = None;
        }
        if i.mnemonic == "sub"
            && i.modifier.is_none()
            && i.flow == Flow::Next
            && let [
                dst @ Register { bits: 64, .. },
                src @ Register { bits: 64, .. },
            ] = ops
            && let (Some(d), Some(s)) = (reg(*dst), reg(*src))
            && !matches!(d, 4 | 5)
            && !matches!(s, 4 | 5)
            && nonvolatile(d as u8)
            && before[d] == Origin::Other
            && after[d] == Origin::Mixed
            && let Origin::Stack(at) = before[s]
        {
            self.difference = Some((d, at));
        }
        let old = self.scratch;
        self.seed_scratch(after);
        if i.modifier.is_none()
            && (flags_only || scalar || matches!(i.flow, Flow::Conditional | Flow::Jump))
        {
            for r in [0, 10, 11] {
                if before[r] == Origin::Mixed
                    && after[r] == Origin::Mixed
                    && (flags_only || first.and_then(reg) != Some(r))
                {
                    self.scratch |= old & (1 << r);
                }
            }
        }
        // For an entry RAX capture, the upper bytes may survive a byte
        // result. Keep that return witness separate from the lane mask.
        self.paired_rax = match after[0] {
            Origin::Other | Origin::Stack(0) => true,
            Origin::Mixed if self.paired_rax && i.modifier.is_none() => {
                flags_only
                    || matches!(i.flow, Flow::Jump | Flow::Conditional)
                    || (scalar && first.and_then(reg) != Some(0))
                    || (i.mnemonic == "mov"
                        && matches!(
                            ops,
                            [
                                Register {
                                    name: "al",
                                    bits: 8
                                },
                                Memory { bits: 8, .. } | Operand::Immediate { .. }
                            ]
                        ))
            }
            _ => false,
        };
        if i.modifier.is_some() || i.flow == Flow::Call {
            self.clean.fill(0);
        } else if i.flow != Flow::Next {
            if i.mnemonic.starts_with("loop") {
                self.clean[1] = 0
            }
        } else if flags_only {
            // No integer destination.
        } else if scalar {
            if let Some(dst) = first
                && let Some(d) = reg(dst)
            {
                let mut next = 0;
                if let Some((_, mask)) = Self::lane(dst) {
                    let clean = match ops {
                        [_] => i.mnemonic.starts_with("set"),
                        [_, src] if i.mnemonic == "mov" => match src {
                            Operand::Immediate { .. } | Memory { .. } => true,
                            Register { .. } => reg(*src).is_some_and(|r| {
                                !matches!(r, 4 | 5)
                                    && (before[r] == Origin::Other
                                        || (before[r] == Origin::Mixed && self.contains(*src)))
                            }),
                            _ => false,
                        },
                        _ => false,
                    };
                    next = self.clean[d] & !mask;
                    if clean {
                        next |= mask
                    }
                }
                self.clean[d] = next;
            }
        } else {
            self.clean.fill(0)
        }
        for (n, origin) in after.iter().enumerate() {
            match origin {
                Origin::Other => self.clean[n] = 3,
                Origin::Mixed => {}
                _ => self.clean[n] = 0,
            }
        }
    }
}

// A direct callee may replace a caller's volatile scratch value before
// using it. No credit for an address read, a partial write, or any path
// that returns before a definite overwrite.
fn replaces_scratch(i: &Decoded, r: usize) -> Option<bool> {
    if i.modifier.is_some() || i.flow != Flow::Next {
        return None;
    }
    let bit = 1u64 << r;
    if i.mnemonic == "push"
        && matches!(i.operands.as_slice(), [op @ Register{bits:64,..}] if reg(*op).is_some_and(|n|n!=r))
    {
        return Some(false);
    }
    let (reads, writes) = structural::effects(i);
    (reads & bit == 0).then_some(writes & bit != 0)
}

// Stop each path at the first full replacement. A direct nested call
// qualifies only when every path into it replaces the scratch register
// before a read or a return. The shared bound also rejects cycles.
fn prefix(
    mut pc: u32,
    r: usize,
    remaining: &mut usize,
    fetch: &impl Fn(u32) -> Option<Decoded>,
) -> Option<()> {
    loop {
        *remaining = remaining.checked_sub(1)?;
        let i = fetch(pc)?;
        if i.modifier.is_some() {
            return None;
        }
        let target = || u32::try_from(i.direct_target()?).ok();
        match i.flow {
            Flow::Conditional if i.mnemonic.starts_with('j') => {
                prefix(target()?, r, remaining, fetch)?;
            }
            Flow::Jump | Flow::Call => {
                pc = target()?;
                continue;
            }
            Flow::Next if !replaces_scratch(&i, r)? => {}
            Flow::Next => return Some(()),
            _ => return None,
        }
        pc = pc.checked_add(i.len.into())?;
    }
}

pub(super) fn scratch_killed(
    a: &Analyzer<'_>,
    call: &Decoded,
    r: usize,
    budget: &mut usize,
) -> bool {
    if !matches!(r, 0 | 10 | 11)
        || call.flow != Flow::Call
        || call.len != 5
        || call.modifier.is_some()
    {
        return false;
    }
    let Some(pc) = call.direct_target().and_then(|x| u32::try_from(x).ok()) else {
        return false;
    };
    let limit = (*budget).min(64);
    let mut remaining = limit;
    let result = prefix(pc, r, &mut remaining, &|at| {
        let raw = a.rx_code_bytes(at, at.checked_add(15)?)?;
        volcanica_x64::decode_typed(raw, at).ok()
    });
    *budget -= limit - remaining;
    result.is_some()
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_scalar_lanes.rs"]
mod tests;
