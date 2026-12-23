//! Integer operations with implicit registers or count-dependent flags.
use anyhow::{Result, bail};

use super::{Builder, Register, register, width};
use crate::ir::{Binary, Location, Op, Type, Value};
use crate::x64::Operand;
use Location::*;
use Type::*;

enum Count {
    Fixed(u8),
    Variable(Value),
}

fn low(loc: Location, ty: Type) -> Register {
    Register { loc, ty, offset: 0 }
}

impl Builder {
    pub(super) fn divide(&mut self, signed: bool, src: Operand) -> Result<()> {
        let ty = width(src)?;
        let q = low(Rax, ty);
        let r = if ty == I8 {
            Register {
                loc: Rax,
                ty,
                offset: 8,
            }
        } else {
            low(Rdx, ty)
        };
        // The source may overlap either output or use it as an address.
        let divisor = self.source(src, ty)?;
        let high = self.get(r);
        let low = self.get(q);
        let [quotient, remainder] = [false, true].map(|remainder| {
            self.emit(
                ty,
                Op::Divide {
                    signed,
                    remainder,
                    high,
                    low,
                    divisor,
                },
            )
        });
        self.undefine(&[Cf, Of, Sf, Zf, Af, Pf]);
        self.write(q, quotient)?;
        self.write(r, remainder)
    }

    fn bit(&mut self, source: Value, offset: u8) -> Value {
        self.emit(I1, Op::Extract { source, offset })
    }

    fn select_bit(&mut self, condition: Value, yes: Value, no: Value) -> Value {
        self.emit(I1, Op::Select { condition, yes, no })
    }

    pub(super) fn sign_extend_accumulator(&mut self, name: &str) -> Result<()> {
        let ty = match name {
            "cbw" | "cwd" => I16,
            "cwde" | "cdq" => I32,
            "cdqe" | "cqo" => I64,
            _ => bail!("invalid sign extension"),
        };
        let (dst, source) = match name {
            "cbw" => (Rax, self.get(low(Rax, I8))),
            "cwde" => (Rax, self.get(low(Rax, I16))),
            "cdqe" => (Rax, self.get(low(Rax, I32))),
            _ => {
                let a = self.read(Rax);
                (Rdx, self.bit(a, ty.bits() - 1))
            }
        };
        let value = self.emit(
            ty,
            Op::Extend {
                source,
                signed: true,
            },
        );
        self.write(low(dst, ty), value)
    }

    pub(super) fn multiply(&mut self, signed: bool, args: &[Operand]) -> Result<()> {
        use Binary::*;
        // Read both sources before replacing any part of RDX:RAX.
        let (dst, lhs, rhs) = match *args {
            [src] => {
                let ty = width(src)?;
                let dst = low(Rax, ty);
                (dst, self.get(dst), self.source(src, ty)?)
            }
            [dst, rhs] if signed => {
                let dst = register(dst)?;
                (dst, self.get(dst), self.source(rhs, dst.ty)?)
            }
            [dst, lhs, rhs] if signed => {
                let dst = register(dst)?;
                (dst, self.source(lhs, dst.ty)?, self.source(rhs, dst.ty)?)
            }
            _ => bail!("invalid multiply operands"),
        };
        let ty = dst.ty;
        let product = self.binary(ty, Mul, lhs, rhs);
        let upper = self.binary(ty, if signed { SMulHigh } else { UMulHigh }, lhs, rhs);
        let expected = if signed {
            let sign = self.bit(product, ty.bits() - 1);
            self.emit(
                ty,
                Op::Extend {
                    source: sign,
                    signed: true,
                },
            )
        } else {
            self.constant(ty, 0)
        };
        let fits = self.binary(I1, Eq, upper, expected);
        let overflow = self.emit(I1, Op::Not { source: fits });
        self.state.insert(Cf, overflow);
        self.state.insert(Of, overflow);
        for flag in [Af, Pf, Sf, Zf] {
            let undefined = self.emit(I1, Op::Undefined);
            self.state.insert(flag, undefined);
        }
        self.write(dst, product)?;
        if args.len() == 1 {
            let high = if ty == I8 {
                Register {
                    loc: Rax,
                    ty,
                    offset: 8,
                }
            } else {
                low(Rdx, ty)
            };
            self.write(high, upper)?;
        }
        Ok(())
    }

    pub(super) fn bmi2(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
        arg: Operand,
    ) -> Result<()> {
        use Binary::*;
        let dst = register(dst)?;
        let ty = dst.ty;
        if !matches!(ty, I32 | I64) {
            bail!("invalid BMI2 operand width");
        }
        let input = self.source(src, ty)?;
        let result = match name {
            "pext" | "pdep" => {
                let mask = self.source(arg, ty)?;
                self.binary(ty, if name == "pext" { Pext } else { Pdep }, input, mask)
            }
            "rorx" => {
                let Count::Fixed(n) = self.masked_count(ty, arg)? else {
                    bail!("RORX requires an immediate count")
                };
                self.rotate_data(ty, input, n, ty.bits(), false)
            }
            "shlx" | "shrx" | "sarx" => {
                let kind = match name {
                    "shlx" => Shl,
                    "shrx" => LShr,
                    _ => AShr,
                };
                let count = self.source(arg, ty)?;
                let mask = self.constant(ty, u64::from(ty.bits() - 1));
                let n = self.binary(ty, And, count, mask);
                self.binary(ty, kind, input, n)
            }
            _ => bail!("invalid BMI2 instruction"),
        };
        self.write(dst, result)
    }

    fn masked_count(&mut self, ty: Type, count: Operand) -> Result<Count> {
        let mask = if ty == I64 { 63 } else { 31 };
        let n = match count {
            Operand::Constant { value: 1 } => Count::Fixed(1),
            Operand::Immediate {
                raw,
                encoded_bits: 8,
                ..
            } => Count::Fixed((raw & mask) as u8),
            Operand::Register { name: "cl", .. } => {
                let source = self.source(count, I8)?;
                let full = if ty == I8 {
                    source
                } else {
                    self.emit(
                        ty,
                        Op::Extend {
                            source,
                            signed: false,
                        },
                    )
                };
                let mask = self.constant(ty, mask);
                Count::Variable(self.binary(ty, Binary::And, full, mask))
            }
            _ => bail!("invalid shift count"),
        };
        Ok(n)
    }

    // The masked count controls OF. Only the data path uses a reduced
    // count, including the extra bit in a rotate through carry.
    fn fixed_rotate(
        &mut self,
        ty: Type,
        input: Value,
        count: u8,
        left: bool,
        through: bool,
    ) -> Value {
        use Binary::*;
        let ring = ty.bits() + u8::from(through);
        let n = count % ring;
        let top = ty.bits() - 1;
        if n == 0 && through {
            let undefined = self.emit(I1, Op::Undefined);
            self.state.insert(Of, undefined);
            return input;
        }
        let mut result = self.rotate_data(ty, input, n, ring, left);
        let carry = if through {
            let source = self.read(Cf);
            let extended = self.emit(
                ty,
                Op::Extend {
                    source,
                    signed: false,
                },
            );
            let offset = if left { n - 1 } else { ty.bits() - n };
            let inserted = if offset == 0 {
                extended
            } else {
                let position = self.constant(ty, u64::from(offset));
                self.binary(ty, Shl, extended, position)
            };
            result = self.binary(ty, Or, result, inserted);
            self.bit(input, if left { ty.bits() - n } else { n - 1 })
        } else {
            self.bit(result, if left { 0 } else { top })
        };
        let overflow = if count == 1 {
            self.rotate_overflow(result, top, left, carry)
        } else {
            self.emit(I1, Op::Undefined)
        };
        self.state.extend([(Cf, carry), (Of, overflow)]);
        result
    }

    fn rotate_data(&mut self, ty: Type, input: Value, n: u8, ring: u8, left: bool) -> Value {
        if n == 0 {
            return input;
        }
        let (l, r) = if left { (n, ring - n) } else { (ring - n, n) };
        let l = self.constant(ty, u64::from(l));
        let r = self.constant(ty, u64::from(r));
        let high = self.binary(ty, Binary::Shl, input, l);
        let low = self.binary(ty, Binary::LShr, input, r);
        self.binary(ty, Binary::Or, high, low)
    }

    fn rotate_overflow(&mut self, result: Value, top: u8, left: bool, carry: Value) -> Value {
        let sign = self.bit(result, top);
        let other = if left {
            carry
        } else {
            self.bit(result, top - 1)
        };
        self.binary(I1, Binary::Xor, sign, other)
    }

    pub(super) fn rotate(&mut self, name: &str, dst: Operand, count: Operand) -> Result<()> {
        use Binary::*;
        let place = self.place(dst)?;
        let ty = place.ty();
        let input = self.read_place(place);
        let left = matches!(name, "rol" | "rcl");
        let through = matches!(name, "rcl" | "rcr");
        let masked = match self.masked_count(ty, count)? {
            Count::Fixed(0) => return self.write_place(place, input),
            Count::Fixed(n) => {
                let result = self.fixed_rotate(ty, input, n, left, through);
                return self.write_place(place, result);
            }
            Count::Variable(v) => v,
        };
        let old_cf = self.read(Cf);
        let old_of = self.read(Of);
        let top = ty.bits() - 1;
        let zero = self.constant(ty, 0);
        let one = self.constant(ty, 1);
        let ring = self.constant(ty, u64::from(ty.bits()) + u64::from(through));
        let mut n = masked;
        if through {
            // Reduce a five-bit count modulo 9 or 17. Wider operands already
            // have a masked count smaller than the carry-extended ring.
            for _ in 0..(31 / (ty.bits() + 1)) {
                let condition = self.binary(I1, Ult, n, ring);
                let no = self.binary(ty, Sub, n, ring);
                n = self.emit(
                    ty,
                    Op::Select {
                        condition,
                        yes: n,
                        no,
                    },
                );
            }
        } else if ty.bits() < 32 {
            let mask = self.constant(ty, u64::from(top));
            n = self.binary(ty, And, masked, mask);
        }
        let (forward, backward) = if left { (Shl, LShr) } else { (LShr, Shl) };
        let back = self.binary(ty, Sub, ring, n);
        let first = self.binary(ty, forward, input, n);
        let second = self.binary(ty, backward, input, back);
        let mut result = self.binary(ty, Or, first, second);
        let carry = if through {
            let prior_count = self.binary(ty, Sub, n, one);
            let prior = self.binary(ty, forward, input, prior_count);
            let initial = self.emit(
                ty,
                Op::Extend {
                    source: old_cf,
                    signed: false,
                },
            );
            let position = if left {
                prior_count
            } else {
                self.binary(ty, Sub, back, one)
            };
            let inserted = self.binary(ty, Shl, initial, position);
            result = self.binary(ty, Or, result, inserted);
            self.bit(prior, if left { top } else { 0 })
        } else {
            self.bit(result, if left { 0 } else { top })
        };
        let overflow = self.rotate_overflow(result, top, left, carry);
        let single = self.binary(I1, Eq, masked, one);
        let undef = self.emit(I1, Op::Undefined);
        let overflow = self.select_bit(single, overflow, undef);
        // A full turn through carry restores CF, but a nonzero masked
        // count of 9/17 is still a multi-bit rotate for OF.
        let unchanged = self.binary(I1, Eq, masked, zero);
        let keep_cf = if through {
            self.binary(I1, Eq, n, zero)
        } else {
            unchanged
        };
        let cf = self.select_bit(keep_cf, old_cf, carry);
        let of = self.select_bit(unchanged, old_of, overflow);
        self.state.extend([(Cf, cf), (Of, of)]);
        self.write_place(place, result)
    }

    pub(super) fn double_shift(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
        count: Operand,
    ) -> Result<()> {
        use Binary::*;
        let place = self.place(dst)?;
        let ty = place.ty();
        if !matches!(ty, I16 | I32 | I64) {
            bail!("invalid double shift width");
        }
        let input = self.read_place(place);
        let fill = self.source(src, ty)?;
        let n = match self.masked_count(ty, count)? {
            Count::Fixed(0) => return self.write_place(place, input),
            Count::Fixed(k) => self.constant(ty, u64::from(k)),
            Count::Variable(v) => v,
        };
        let left = name == "shld";
        let (shift, other) = if left { (Shl, LShr) } else { (LShr, Shl) };
        let zero = self.constant(ty, 0);
        let one = self.constant(ty, 1);
        let width = self.constant(ty, u64::from(ty.bits()));
        let unchanged = self.binary(I1, Eq, n, zero);
        let single = self.binary(I1, Eq, n, one);
        let invalid = (ty == I16).then(|| self.binary(I1, Ult, width, n));
        let complement = self.binary(ty, Sub, width, n);
        let a = self.binary(ty, shift, input, n);
        let b = self.binary(ty, other, fill, complement);
        let mut shifted = self.binary(ty, Or, a, b);
        if let Some(condition) = invalid {
            let yes = self.emit(ty, Op::Undefined);
            shifted = self.emit(
                ty,
                Op::Select {
                    condition,
                    yes,
                    no: shifted,
                },
            );
        }
        let result = self.emit(
            ty,
            Op::Select {
                condition: unchanged,
                yes: input,
                no: shifted,
            },
        );
        let flags = self.result_flags(ty, shifted);
        let top = ty.bits() - 1;
        let prior = self.binary(ty, Sub, n, one);
        let before = self.binary(ty, shift, input, prior);
        let carry = self.bit(before, if left { top } else { 0 });
        let old_sign = self.bit(input, top);
        let sign = self.bit(shifted, top);
        let overflow = self.binary(I1, Xor, old_sign, sign);
        let undef = self.emit(I1, Op::Undefined);
        let of = self.select_bit(single, overflow, undef);
        for (loc, mut value) in flags
            .into_iter()
            .chain([(Cf, carry), (Of, of), (Af, undef)])
        {
            if let Some(condition) = invalid {
                value = self.select_bit(condition, undef, value);
            }
            let old = self.read(loc);
            let flag = self.select_bit(unchanged, old, value);
            self.state.insert(loc, flag);
        }
        self.write_place(place, result)
    }
    pub(super) fn shift(&mut self, name: &str, dst: Operand, count: Operand) -> Result<()> {
        use Binary::*;
        let kind = match name {
            "shl" => Shl,
            "shr" => LShr,
            "sar" => AShr,
            _ => bail!("invalid shift"),
        };
        let place = self.place(dst)?;
        let ty = place.ty();
        let input = self.read_place(place);
        let count = self.masked_count(ty, count)?;
        let n = match count {
            // Preserve memory effects and 32-bit register write semantics.
            Count::Fixed(0) => return self.write_place(place, input),
            Count::Fixed(n) => self.constant(ty, u64::from(n)),
            Count::Variable(v) => v,
        };
        let result = self.binary(ty, kind, input, n);
        let top = ty.bits() - 1;
        let flags = self.result_flags(ty, result);
        let af = self.emit(I1, Op::Undefined);
        if let Count::Fixed(k) = count {
            let cf = match kind {
                Shl | LShr if k >= ty.bits() => self.emit(I1, Op::Undefined),
                Shl => self.bit(input, ty.bits() - k),
                _ => self.bit(input, (k - 1).min(top)),
            };
            let of = if k == 1 {
                self.shift_overflow(kind, input, result, cf, top)
            } else {
                self.emit(I1, Op::Undefined)
            };
            self.state.extend(flags);
            self.state.extend([(Cf, cf), (Of, of), (Af, af)]);
            return self.write_place(place, result);
        }
        let zero = self.constant(ty, 0);
        let one = self.constant(ty, 1);
        let unchanged = self.binary(I1, Eq, n, zero);
        let single = self.binary(I1, Eq, n, one);

        // The last shifted-out bit is the end bit just before the final
        // shift. SAR continues shifting out the sign for large byte/word counts.
        let before = self.binary(ty, Sub, n, one);
        let prior = self.binary(ty, kind, input, before);
        let mut cf = self.bit(prior, if kind == Shl { top } else { 0 });
        if kind != AShr && ty.bits() < 32 {
            let width = self.constant(ty, u64::from(ty.bits()));
            let valid = self.binary(I1, Ult, n, width);
            let undefined = self.emit(I1, Op::Undefined);
            cf = self.select_bit(valid, cf, undefined);
        }
        let overflow = self.shift_overflow(kind, input, result, cf, top);
        let undefined = self.emit(I1, Op::Undefined);
        let of = self.select_bit(single, overflow, undefined);
        for (loc, value) in flags.into_iter().chain([(Cf, cf), (Of, of), (Af, af)]) {
            let old = self.read(loc);
            let selected = self.select_bit(unchanged, old, value);
            self.state.insert(loc, selected);
        }
        self.write_place(place, result)
    }

    fn shift_overflow(
        &mut self,
        kind: Binary,
        input: Value,
        result: Value,
        cf: Value,
        top: u8,
    ) -> Value {
        use Binary::*;
        match kind {
            Shl => {
                let sign = self.bit(result, top);
                self.binary(I1, Xor, sign, cf)
            }
            LShr => self.bit(input, top),
            _ => self.constant(I1, 0),
        }
    }
}
