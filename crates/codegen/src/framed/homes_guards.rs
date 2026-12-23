//! Byte facts constrain the pointer checker only. No branch or load
//! is removed from the generated code.
use super::*;
use Operand::Immediate;

impl Inputs {
    pub(super) fn invalidate(&mut self, i: &Decoded) {
        if self.1.is_empty() && self.3.is_none() {
            return;
        }
        // Explicit writes and implicit stores conservatively lose all
        // equalities unless observe() accounts for the exact byte range.
        let store = matches!(i.operands.first(), Some(Memory { .. }))
            && !matches!(i.mnemonic, "test" | "cmp" | "bt" | "nop");
        if i.flow == Flow::Call
            || i.modifier.is_some()
            || store
            || matches!(
                i.mnemonic,
                "xchg"
                    | "xadd"
                    | "cmpxchg"
                    | "stosb"
                    | "stosw"
                    | "stosd"
                    | "stosq"
                    | "movsb"
                    | "movsw"
                    | "movsq"
            )
            || (i.mnemonic == "movsd" && i.operands.is_empty())
        {
            self.1.clear();
            self.3 = None;
        }
    }

    pub(super) fn literal(&mut self, lo: i32, hi: i32, src: Operand) {
        self.1.retain(|&n, _| n < lo || n >= hi);
        let Immediate {
            raw, encoded_bits, ..
        } = src
        else {
            return;
        };
        if hi - lo != i32::from(encoded_bits) / 8 || hi - lo > 8 {
            return;
        }
        for (n, byte) in (lo..hi).zip(raw.to_le_bytes()) {
            if self.1.len() < 64
                && self
                    .0
                    .get(&(n >> 6))
                    .is_some_and(|m| m & (1u64 << (n & 63)) != 0)
            {
                self.1.insert(n, byte);
            }
        }
    }

    // Called before the first instruction of the suffix, while a
    // destructive load still has its original address register.
    pub(super) fn guard(&self, code: &[cfg::Located], state: &State) -> Option<bool> {
        if self.1.is_empty()
            || !(2..=3).contains(&code.len())
            || code.iter().any(|l| l.instruction.modifier.is_some())
        {
            return None;
        }
        let (j, prior) = code.split_last()?;
        let (cmp, loads) = prior.split_last()?;
        if j.instruction.flow != Flow::Conditional || cmp.instruction.flow != Flow::Next {
            return None;
        }
        let [
            lhs,
            Immediate {
                raw, encoded_bits, ..
            },
        ] = cmp.instruction.operands.as_slice()
        else {
            return None;
        };
        let op = match loads {
            [] => *lhs,
            [load]
                if load.instruction.mnemonic == "movzx" && load.instruction.flow == Flow::Next =>
            {
                let [
                    dst @ Register { bits: 32 | 64, .. },
                    mem @ Memory { bits: 8, .. },
                ] = load.instruction.operands.as_slice()
                else {
                    return None;
                };
                let Register { name, bits: 8 } = lhs else {
                    return None;
                };
                if matches!(*name, "ah" | "bh" | "ch" | "dh") || reg(*dst)? != reg(*lhs)? {
                    return None;
                }
                *mem
            }
            _ => return None,
        };
        let base_mem!(base, disp, bits) = op else {
            return None;
        };
        let Origin::Stack(offset) = state[integer_view(base, 64)?.0] else {
            return None;
        };
        if !self.covers(state, op)
            || !matches!(bits, 8 | 16 | 32)
            || u16::from(*encoded_bits) != bits
        {
            return None;
        }
        let start = offset.checked_add(disp)?;
        let mut bytes = [0; 8];
        for n in 0..bits / 8 {
            bytes[usize::from(n)] = *self.1.get(&start.checked_add(n.into())?)?;
        }
        let value = u64::from_le_bytes(bytes);
        let (zero, carry) = match cmp.instruction.mnemonic {
            "cmp" => (value == *raw, value < *raw),
            "test" => (value & raw == 0, false),
            _ => return None,
        };
        Some(match j.instruction.mnemonic {
            "je" => zero,
            "jne" => !zero,
            "ja" => !carry && !zero,
            "jb" => carry,
            "jae" => !carry,
            "jbe" => carry || zero,
            _ => return None,
        })
    }
}
