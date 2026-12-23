use anyhow::{Result, ensure};

use super::{Builder, Place, Register, width};
use crate::ir::{Binary::*, Count, Location::*, Op, Type::*};
use crate::x64::Operand;

impl Builder {
    pub(super) fn bit_test(&mut self, name: &str, dst: Operand, index: Operand) -> Result<()> {
        let ty = width(dst)?;
        let offset = self.source(index, ty)?;
        let place =
            if matches!(dst, Operand::Memory { .. }) && matches!(index, Operand::Register { .. }) {
                // A register bit index addresses a signed bit string. Round down
                // to the containing operand before applying address-size wrap.
                let shift = self.constant(ty, ty.bits().trailing_zeros().into());
                let word = self.binary(ty, AShr, offset, shift);
                let word = if ty == I64 {
                    word
                } else {
                    self.emit(
                        I64,
                        Op::Extend {
                            source: word,
                            signed: true,
                        },
                    )
                };
                let size = self.constant(I64, u64::from(ty.bits() / 8));
                let delta = self.binary(I64, Mul, word, size);
                let address = self.offset_address(dst, true, Some(delta))?;
                Place::Memory { address, ty }
            } else {
                self.place(dst)?
            };
        let value = self.read_place(place);
        let mask = self.constant(ty, u64::from(ty.bits() - 1));
        let bit = self.binary(ty, And, offset, mask);
        let selected = self.binary(ty, LShr, value, bit);
        self.flag_bit(Cf, selected, 0);
        // ZF and DF survive the whole BT family.
        self.undefine(&[Of, Sf, Af, Pf]);
        if name != "bt" {
            let one = self.constant(ty, 1);
            let set = self.binary(ty, Shl, one, bit);
            let updated = match name {
                "bts" => self.binary(ty, Or, value, set),
                "btr" => {
                    let clear = self.emit(ty, Op::Not { source: set });
                    self.binary(ty, And, value, clear)
                }
                _ => self.binary(ty, Xor, value, set),
            };
            self.write_place(place, updated)?;
        }
        Ok(())
    }

    pub(super) fn undefine(&mut self, flags: &[crate::ir::Location]) {
        for &flag in flags {
            let bit = self.emit(I1, Op::Undefined);
            self.state.insert(flag, bit);
        }
    }

    pub(super) fn scan(&mut self, name: &str, dst: Register, src: Operand) -> Result<()> {
        let ty = dst.ty;
        let source = self.source(src, ty)?;
        let zero = self.constant(ty, 0);
        let empty = self.binary(I1, Eq, source, zero);
        let kind = match name {
            "bsf" | "tzcnt" => Count::TrailingZeros,
            "bsr" | "lzcnt" => Count::LeadingZeros,
            _ => Count::Ones,
        };
        let count = self.emit(ty, Op::Count { kind, source });
        let value = match name {
            "bsf" | "bsr" => {
                self.undefine(&[Cf, Of, Sf, Af, Pf]);
                self.state.insert(Zf, empty);
                let index = if name == "bsr" {
                    let top = self.constant(ty, u64::from(ty.bits() - 1));
                    self.binary(ty, Sub, top, count)
                } else {
                    count
                };
                let unknown = self.emit(ty, Op::Undefined);
                self.emit(
                    ty,
                    Op::Select {
                        condition: empty,
                        yes: unknown,
                        no: index,
                    },
                )
            }
            "popcnt" => {
                let clear = self.constant(I1, 0);
                self.state
                    .extend([Cf, Of, Sf, Af, Pf].map(|loc| (loc, clear)));
                self.state.insert(Zf, empty);
                count
            }
            _ => {
                self.undefine(&[Of, Sf, Af, Pf]);
                let zf = self.binary(I1, Eq, count, zero);
                self.state.extend([(Cf, empty), (Zf, zf)]);
                count
            }
        };
        self.write(dst, value)
    }

    pub(super) fn exchange(&mut self, lhs: Operand, rhs: Register) -> Result<()> {
        let left = self.place(lhs)?;
        let ty = left.ty();
        ensure!(ty == rhs.ty, "XCHG width mismatch");
        let source = self.get(rhs);
        // Capture both values and the address before either destination changes.
        let old = self.read_place(left);
        self.write_place(left, source)?;
        self.write(rhs, old)
    }

    pub(super) fn memory_exchange(
        &mut self,
        name: &str,
        dst: Operand,
        src: Register,
    ) -> Result<()> {
        let place = self.place(dst)?;
        let ty = place.ty();
        ensure!(ty == src.ty, "exchange width mismatch");
        let source = self.get(src);
        let old = self.read_place(place);
        let stored = if name == "xadd" {
            let sum = self.alu("add", ty, old, source)?;
            self.write(src, old)?;
            sum
        } else {
            let acc = Register {
                loc: Rax,
                ty,
                offset: 0,
            };
            let prior = self.read(Rax);
            let lhs = self.get(acc);
            // CMPXCHG consumes its own ZF before control reaches the next
            // instruction, even if every outgoing flag is dead.
            if let Some(demand) = &mut self.demand {
                demand.0 |= 1 << 6;
            }
            self.alu("cmp", ty, lhs, old)?;
            let condition = self.read(Zf);
            // Only a failed comparison writes the accumulator. In particular
            // a successful dword comparison preserves the upper half of RAX.
            self.write(acc, old)?;
            let no = self.read(Rax);
            let result = self.emit(
                I64,
                Op::Select {
                    condition,
                    yes: prior,
                    no,
                },
            );
            self.state.insert(Rax, result);
            // CMPXCHG performs a write cycle on either path.
            self.emit(
                ty,
                Op::Select {
                    condition,
                    yes: source,
                    no: old,
                },
            )
        };
        self.write_place(place, stored)
    }
}
