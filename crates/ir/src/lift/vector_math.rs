use super::*;

impl Builder {
    // Biasing the sign bit maps signed order onto unsigned order.
    fn biased(&mut self, ty: Type, x: Value, y: Value) -> [Value; 2] {
        let bias = self.constant(ty, 1 << (ty.bits() - 1));
        [x, y].map(|v| self.binary(ty, Binary::Xor, v, bias))
    }

    fn lane_lt(&mut self, ty: Type, x: Value, y: Value, signed: bool) -> Value {
        let [x, y] = if signed {
            self.biased(ty, x, y)
        } else {
            [x, y]
        };
        self.binary(Type::I1, Binary::Ult, x, y)
    }

    pub(in crate::ir::lift) fn min_position(&mut self, dst: Operand, src: Operand) -> Result<()> {
        let reg = xmm(dst).context("expected XMM destination")?;
        let rhs = self.packed_source(src, 16)?;
        let ty = Type::I16;
        let mut min = self.extract(ty, rhs[0], 0);
        let mut index = self.constant(ty, 0);
        // Strict unsigned comparison keeps the first index on ties.
        for i in 1..8u8 {
            let word = self.extract(ty, rhs[usize::from(i / 4)], 16 * (i % 4));
            let condition = self.lane_lt(ty, word, min, false);
            let position = self.constant(ty, u64::from(i));
            min = self.select(ty, condition, word, min);
            index = self.select(ty, condition, position, index);
        }
        let zero = self.constant(I64, 0);
        let base = self.insert(I64, zero, min, 0);
        let low = self.insert(I64, base, index, 16);
        self.set_pair(reg, [low, zero]);
        Ok(())
    }

    pub(in crate::ir::lift) fn packed_test(&mut self, dst: Operand, src: Operand) -> Result<()> {
        use crate::ir::Location::{Af, Cf, Of, Pf, Sf, Zf};
        let reg = xmm(dst).context("expected XMM operand")?;
        let rhs = self.packed_source(src, 16)?;
        let zero = self.constant(I64, 0);
        for flag in [Zf, Cf] {
            let [lo, hi] = [0, 1].map(|lane| {
                let source = self.read(Vector { reg, lane });
                let lhs = if flag == Cf {
                    self.emit(I64, Op::Not { source })
                } else {
                    source
                };
                self.binary(I64, Binary::And, lhs, rhs[usize::from(lane)])
            });
            let bits = self.binary(I64, Binary::Or, lo, hi);
            let clear = self.binary(Type::I1, Binary::Eq, bits, zero);
            self.state.insert(flag, clear);
        }
        let clear = self.constant(Type::I1, 0);
        for flag in [Af, Of, Pf, Sf] {
            self.state.insert(flag, clear);
        }
        Ok(())
    }

    pub(in crate::ir::lift) fn align_bytes(
        &mut self,
        dst: Operand,
        src: Operand,
        count: u64,
    ) -> Result<()> {
        let reg = xmm(dst).context("expected XMM destination")?;
        // PALIGNR shifts the concatenation dst:src. Always read the full
        // source first, even when the byte count selects only zeroes.
        let [lo, hi] = self.packed_source(src, 16)?;
        let [a, b] = [0, 1].map(|lane| self.read(Vector { reg, lane }));
        let zero = self.constant(I64, 0);
        let words = [lo, hi, a, b];
        let amount = count % 8 * 8;
        for lane in [0, 1] {
            let i = (count / 8) as usize + usize::from(lane);
            let mut value = words.get(i).copied().unwrap_or(zero);
            if amount != 0 {
                let next = words.get(i + 1).copied().unwrap_or(zero);
                let n = self.constant(I64, amount);
                let back = self.constant(I64, 64 - amount);
                let low = self.binary(I64, Binary::LShr, value, n);
                let high = self.binary(I64, Binary::Shl, next, back);
                value = self.binary(I64, Binary::Or, low, high);
            }
            self.set_lane(reg, lane, value);
        }
        Ok(())
    }

    fn narrow_lane(&mut self, value: Value, ty: Type, signed: bool) -> Value {
        let width = ty.bits() - u8::from(signed);
        let min = if signed {
            0u32.wrapping_sub(1 << width)
        } else {
            0
        };
        let lo = self.constant(I32, u64::from(min));
        let hi = self.constant(I32, (1 << width) - 1);
        let below = self.lane_lt(I32, value, lo, true);
        let above = self.lane_lt(I32, hi, value, true);
        let floor = self.select(I32, below, lo, value);
        let value = self.select(I32, above, hi, floor);
        self.extract(ty, value, 0)
    }

    // Both SSE and VEX comparisons use an all-ones mask for true.
    pub(super) fn element_word(
        &mut self,
        ty: Type,
        rule: Element,
        lhs: Value,
        rhs: Value,
    ) -> Value {
        use Element::*;
        self.binary_word(ty, lhs, rhs, |b, x, y| {
            match rule {
                Absolute => {
                    let zero = b.constant(ty, 0);
                    let condition = b.lane_lt(ty, y, zero, true);
                    let yes = b.binary(ty, Binary::Sub, zero, y);
                    b.select(ty, condition, yes, y)
                }
                Average | RoundedProduct => {
                    let mul = matches!(rule, RoundedProduct);
                    let [a, c] = [x, y].map(|source| b.extend(I32, source, mul));
                    let v = b.binary(I32, if mul { Binary::Mul } else { Binary::Add }, a, c);
                    let bias = b.constant(I32, if mul { 16384 } else { 1 });
                    let source = b.binary(I32, Binary::Add, v, bias);
                    b.extract(ty, source, if mul { 15 } else { 1 })
                }
                Equal | Greater => {
                    let predicate = if matches!(rule, Greater) {
                        let [left, right] = b.biased(ty, x, y);
                        b.binary(Type::I1, Binary::Ult, right, left)
                    } else {
                        b.binary(Type::I1, Binary::Eq, x, y)
                    };
                    b.extend(ty, predicate, true)
                }
                Min(signed) | Max(signed) => {
                    let condition = b.lane_lt(ty, x, y, signed);
                    let (yes, no) = if matches!(rule, Min(..)) {
                        (x, y)
                    } else {
                        (y, x)
                    };
                    b.select(ty, condition, yes, no)
                }
                // Keep the existing borrow-select form for unsigned words.
                Saturate(Binary::Sub, false) if ty == Type::I16 => {
                    let borrow = b.lane_lt(ty, x, y, false);
                    let zero = b.constant(ty, 0);
                    let diff = b.binary(ty, Binary::Sub, x, y);
                    b.select(ty, borrow, zero, diff)
                }
                Saturate(kind, signed) => {
                    let [a, c] = [x, y].map(|v| b.extend(I32, v, signed));
                    let value = b.binary(I32, kind, a, c);
                    b.narrow_lane(value, ty, signed)
                }
            }
        })
    }

    // PMADDWD sums two signed products modulo 2^32. PMADDUBSW uses
    // unsigned bytes on the left and saturates the sum to a signed word.
    pub(super) fn dot_word(&mut self, ty: Type, l: Value, r: Value) -> Value {
        let bytes = ty == Type::I8;
        let out = if bytes { Type::I16 } else { I32 };
        self.assemble(out, |b, i| {
            let [x, y] = [0, ty.bits()].map(|part| {
                let [a, c] = [(l, !bytes), (r, true)].map(|(source, signed)| {
                    let v = b.extract(ty, source, i * out.bits() + part);
                    b.extend(I32, v, signed)
                });
                b.binary(I32, Binary::Mul, a, c)
            });
            let sum = b.binary(I32, Binary::Add, x, y);
            if bytes {
                b.narrow_lane(sum, out, true)
            } else {
                sum
            }
        })
    }

    pub(in crate::ir::lift) fn move_extend_lanes(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
    ) -> Result<()> {
        let reg = xmm(dst).context("expected XMM destination")?;
        let Some(Rule::Widen(from, to, signed)) = binary_rule(name) else {
            anyhow::bail!("unsupported extension");
        };
        let input = if let Some(reg) = xmm(src) {
            self.read(Vector { reg, lane: 0 })
        } else {
            self.source(src, super::super::width(src)?)?
        };
        for lane in [0, 1] {
            let value = self.assemble(to, |b, i| {
                let offset = (lane * (64 / to.bits()) + i) * from.bits();
                let source = b.extract(from, input, offset);
                b.extend(to, source, signed)
            });
            self.set_lane(reg, lane, value);
        }
        Ok(())
    }

    pub(in crate::ir::lift) fn scalar_lane(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
        index: u64,
    ) -> Result<()> {
        let insert = name.starts_with("pins");
        let reg = xmm(if insert { dst } else { src }).context("expected XMM lane")?;
        let ty = match name {
            "pinsrb" | "pextrb" => Type::I8,
            "pinsrq" | "pextrq" => I64,
            _ => I32,
        };
        let bit = (index as u8).wrapping_mul(ty.bits()) & 127;
        let lane = bit / 64;
        let offset = bit % 64;
        let base = self.read(Vector { reg, lane });
        if insert {
            let width = super::super::width(src)?;
            let source = self.source(src, width)?;
            let part = if width == ty {
                source
            } else {
                self.extract(ty, source, 0)
            };
            let value = if ty == I64 {
                part
            } else {
                self.insert(I64, base, part, offset)
            };
            self.set_lane(reg, lane, value);
        } else {
            let place = self.place(dst)?;
            let source = if ty == I64 {
                base
            } else {
                self.extract(ty, base, offset)
            };
            let value = if place.ty() == ty {
                source
            } else {
                self.extend(place.ty(), source, false)
            };
            self.write_place(place, value)?;
        }
        Ok(())
    }

    pub(in crate::ir::lift) fn shuffle_bytes(&mut self, dst: Operand, src: Operand) -> Result<()> {
        let reg = xmm(dst).context("expected XMM shuffle")?;
        let [lo, hi] = [0, 1].map(|lane| self.read(Vector { reg, lane }));
        let masks = self.packed_source(src, 16)?;
        for lane in [0, 1] {
            let result = self.assemble(Type::I8, |b, i| {
                let m = b.extract(Type::I8, masks[usize::from(lane)], i * 8);
                let zero = b.constant(Type::I8, 0);
                let upper = b.extract(Type::I1, m, 3);
                let clear = b.extract(Type::I1, m, 7);
                let source = b.select(I64, upper, hi, lo);
                let mask = b.constant(Type::I8, 7);
                let low = b.binary(Type::I8, Binary::And, m, mask);
                let index = b.extend(I64, low, false);
                let eight = b.constant(I64, 8);
                let shift = b.binary(I64, Binary::Mul, index, eight);
                let shifted = b.binary(I64, Binary::LShr, source, shift);
                let byte = b.extract(Type::I8, shifted, 0);
                b.select(Type::I8, clear, zero, byte)
            });
            self.set_lane(reg, lane, result);
        }
        Ok(())
    }
}
