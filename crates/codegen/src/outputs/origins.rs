//! Additional pointer transfers for failed fixed-frame proofs. No heap
//! classification or disjointness is inferred from an unknown register.
use super::*;
use Operand::{Memory, Register};

impl State {
    fn scalar_offset(&self, reg: usize) -> Option<i32> {
        i32::try_from(self.status.constant(reg)? as i64).ok()
    }

    pub(super) fn derived_pointer(&self, i: &Decoded) -> Option<(usize, Pointer)> {
        let [dst @ Register { bits: 64, .. }, rest @ ..] = i.operands.as_slice() else {
            return None;
        };
        let r = usize::from(reg_num(*dst)?);
        let plus = |p: Option<Pointer>, n: i32| {
            let (base, at) = p?;
            Some((base, at.checked_add(n)?))
        };
        let p = match (i.mnemonic, rest) {
            ("inc", []) => plus(self.regs[r], 1)?,
            ("dec", []) => plus(self.regs[r], -1)?,
            ("add" | "sub", [src @ Register { bits: 64, .. }]) => {
                let s = usize::from(reg_num(*src)?);
                if i.mnemonic == "sub" {
                    plus(self.regs[r], self.scalar_offset(s)?.checked_neg()?)?
                } else if self.regs[r].is_some() {
                    plus(self.regs[r], self.scalar_offset(s)?)?
                } else {
                    plus(self.regs[s], self.scalar_offset(r)?)?
                }
            }
            (
                "lea",
                [
                    Memory {
                        base,
                        index: Some(idx),
                        scale,
                        address_bits: 64,
                        segment: None,
                        displacement,
                        ..
                    },
                ],
            ) => {
                let j = integer_view(idx, 64)?.0;
                let base = match base {
                    Some(name) => Some(integer_view(name, 64)?.0),
                    None => None,
                };
                if let Some(b) = base
                    && self.regs[b].is_some()
                {
                    let delta = self.scalar_offset(j)?.checked_mul(i32::from(*scale))?;
                    plus(self.regs[b], delta.checked_add(*displacement)?)?
                } else if *scale == 1 {
                    let delta = match base {
                        Some(b) => self.scalar_offset(b)?,
                        None => 0,
                    };
                    plus(self.regs[j], delta.checked_add(*displacement)?)?
                } else {
                    return None;
                }
            }
            (op, [src]) if op.starts_with("cmov") && self.regs[r] == self.pointer(*src) => {
                self.regs[r]?
            }
            _ => return None,
        };
        Some((r, p))
    }

    pub(super) fn origin_step(
        &mut self,
        frame: &Frame,
        i: &Decoded,
        summary: &mut Summary,
    ) -> Result<bool> {
        if i.flow != Flow::Next {
            return Ok(false);
        }
        if i.modifier == Some("lock")
            || (i.mnemonic == "xchg" && slots::memory_operand(i).is_some())
        {
            // An RMW is never a must-write for initialization. Track
            // possible writes and explicit and implicit register kills.
            let Some(
                &mem @ Memory {
                    bits: 8 | 16 | 32 | 64,
                    address_bits: 64,
                    segment: None,
                    ..
                },
            ) = i.operands.first()
            else {
                bail!("unsupported atomic origin")
            };
            if matches!(i.mnemonic, "xadd" | "xchg") {
                let r = i
                    .operands
                    .get(1)
                    .copied()
                    .and_then(reg_num)
                    .context("atomic register")?;
                ensure!(
                    r != 4 && (r != 5 || frame.frame_pointer.is_none()),
                    "atomic frame clobber"
                );
            }
            if let Memory { bits, .. } = mem {
                summary.include(frame, self.address(mem), bits / 8);
            }
            self.atomic(i)?;
            return Ok(true);
        }
        // XMM computations have no GPR or spill destination. Run the
        // ordinary status transfer even for the wider fixed selector.
        if i.modifier.is_none()
            && slots::vector_compute(i.mnemonic)
            && matches!(i.operands.first(), Some(Register { bits: 128, .. }))
        {
            self.status.step(i, None, None);
            return Ok(true);
        }
        Ok(false)
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/outputs_origins.rs"]
mod tests;
