use super::*;

impl Builder {
    // Biasing the sign bit maps signed order onto unsigned order.
    fn lane_lt(&mut self, ty: Type, x: Value, y: Value, signed: bool) -> Value {
        let [x, y] = if signed {
            let bias = self.constant(ty, 1 << (ty.bits() - 1));
            [x, y].map(|v| self.binary(ty, Binary::Xor, v, bias))
        } else {
            [x, y]
        };
        self.binary(Type::I1, Binary::Ult, x, y)
    }

    pub(in crate::ir::lift) fn min_position(&mut self, dst: Operand, src: Operand) -> Result<()> {
        let reg = xmm(dst).context("expected XMM destination")?;
        let rhs = self.packed_source(src, 16)?;
        let ty = Type::I16;
        let mut min = self.emit(
            ty,
            Op::Extract {
                source: rhs[0],
                offset: 0,
            },
        );
        let mut index = self.constant(ty, 0);
        // Strict unsigned comparison keeps the first index on ties.
        for i in 1..8u8 {
            let word = self.emit(
                ty,
                Op::Extract {
                    source: rhs[usize::from(i / 4)],
                    offset: 16 * (i % 4),
                },
            );
            let condition = self.lane_lt(ty, word, min, false);
            let position = self.constant(ty, u64::from(i));
            min = self.emit(
                ty,
                Op::Select {
                    condition,
                    yes: word,
                    no: min,
                },
            );
            index = self.emit(
                ty,
                Op::Select {
                    condition,
                    yes: position,
                    no: index,
                },
            );
        }
        let zero = self.constant(I64, 0);
        let base = self.emit(
            I64,
            Op::Insert {
                base: zero,
                part: min,
                offset: 0,
            },
        );
        let low = self.emit(
            I64,
            Op::Insert {
                base,
                part: index,
                offset: 16,
            },
        );
        self.set_lane(reg, 0, low);
        self.set_lane(reg, 1, zero);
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
        let lo = self.constant(
            I32,
            if signed {
                u64::from(0u32.wrapping_sub(1 << width))
            } else {
                0
            },
        );
        let hi = self.constant(I32, (1 << width) - 1);
        let below = self.lane_lt(I32, value, lo, true);
        let above = self.lane_lt(I32, hi, value, true);
        let floor = self.emit(
            I32,
            Op::Select {
                condition: below,
                yes: lo,
                no: value,
            },
        );
        let value = self.emit(
            I32,
            Op::Select {
                condition: above,
                yes: hi,
                no: floor,
            },
        );
        self.emit(
            ty,
            Op::Extract {
                source: value,
                offset: 0,
            },
        )
    }

    pub(in crate::ir::lift) fn packed_math(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
    ) -> Result<()> {
        let reg = xmm(dst).context("expected XMM destination")?;
        let rhs = self.packed_source(src, 16)?;
        let ty = match name {
            "paddsb" | "paddusb" | "psubsb" | "psubusb" | "pavgb" | "pmaxsb" | "pminsb"
            | "pabsb" => Type::I8,
            "pmulld" | "pmaxsd" | "pminsd" | "pmaxud" | "pminud" | "pabsd" => I32,
            _ => Type::I16,
        };
        for lane in [0, 1] {
            let l = self.read(Vector { reg, lane });
            let r = rhs[usize::from(lane)];
            let result = match name {
                "psadbw" => {
                    let mut sum = self.constant(I64, 0);
                    for i in 0..8 {
                        let [x, y] = [l, r].map(|source| {
                            self.emit(
                                Type::I8,
                                Op::Extract {
                                    source,
                                    offset: i * 8,
                                },
                            )
                        });
                        let condition = self.lane_lt(Type::I8, x, y, false);
                        let yes = self.binary(Type::I8, Binary::Sub, y, x);
                        let no = self.binary(Type::I8, Binary::Sub, x, y);
                        let source = self.emit(Type::I8, Op::Select { condition, yes, no });
                        let term = self.emit(
                            I64,
                            Op::Extend {
                                source,
                                signed: false,
                            },
                        );
                        sum = self.binary(I64, Binary::Add, sum, term);
                    }
                    sum
                }
                "pmuldq" => {
                    let [x, y] = [l, r].map(|source| {
                        let source = self.emit(I32, Op::Extract { source, offset: 0 });
                        self.emit(
                            I64,
                            Op::Extend {
                                source,
                                signed: true,
                            },
                        )
                    });
                    self.binary(I64, Binary::Mul, x, y)
                }
                "pmaddubsw" => self.assemble(Type::I16, |b, i| {
                    let [x, y] = [0, 8].map(|part| {
                        let [a, c] = [(l, false), (r, true)].map(|(source, signed)| {
                            let source = b.emit(
                                Type::I8,
                                Op::Extract {
                                    source,
                                    offset: i * 16 + part,
                                },
                            );
                            b.emit(I32, Op::Extend { source, signed })
                        });
                        b.binary(I32, Binary::Mul, a, c)
                    });
                    let sum = b.binary(I32, Binary::Add, x, y);
                    b.narrow_lane(sum, Type::I16, true)
                }),
                _ => self.assemble(ty, |b, i| {
                    let [x, y] = [l, r].map(|source| {
                        b.emit(
                            ty,
                            Op::Extract {
                                source,
                                offset: i * ty.bits(),
                            },
                        )
                    });
                    match name {
                        "pmulld" => b.binary(ty, Binary::Mul, x, y),
                        "pmulhw" | "pmulhuw" => b.binary(
                            ty,
                            if name == "pmulhw" {
                                Binary::SMulHigh
                            } else {
                                Binary::UMulHigh
                            },
                            x,
                            y,
                        ),
                        "pabsb" | "pabsw" | "pabsd" => {
                            let zero = b.constant(ty, 0);
                            let condition = b.lane_lt(ty, y, zero, true);
                            let yes = b.binary(ty, Binary::Sub, zero, y);
                            b.emit(
                                ty,
                                Op::Select {
                                    condition,
                                    yes,
                                    no: y,
                                },
                            )
                        }
                        s if s.starts_with("pmin") || s.starts_with("pmax") => {
                            let condition = b.lane_lt(ty, x, y, !s.contains('u'));
                            let (yes, no) = if s.starts_with("pmin") {
                                (x, y)
                            } else {
                                (y, x)
                            };
                            b.emit(ty, Op::Select { condition, yes, no })
                        }
                        _ => {
                            let signed = !matches!(
                                name,
                                "paddusb" | "paddusw" | "psubusb" | "pavgb" | "pavgw"
                            );
                            let [a, c] =
                                [x, y].map(|source| b.emit(I32, Op::Extend { source, signed }));
                            if matches!(name, "pavgb" | "pavgw" | "pmulhrsw") {
                                let mul = name == "pmulhrsw";
                                let v = b.binary(
                                    I32,
                                    if mul { Binary::Mul } else { Binary::Add },
                                    a,
                                    c,
                                );
                                let bias = b.constant(I32, if mul { 16384 } else { 1 });
                                let source = b.binary(I32, Binary::Add, v, bias);
                                b.emit(
                                    ty,
                                    Op::Extract {
                                        source,
                                        offset: if mul { 15 } else { 1 },
                                    },
                                )
                            } else {
                                let v = b.binary(
                                    I32,
                                    if name.starts_with("padd") {
                                        Binary::Add
                                    } else {
                                        Binary::Sub
                                    },
                                    a,
                                    c,
                                );
                                b.narrow_lane(v, ty, signed)
                            }
                        }
                    }
                }),
            };
            self.set_lane(reg, lane, result);
        }
        Ok(())
    }
}
impl Builder {
    pub(in crate::ir::lift) fn move_extend_lanes(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
    ) -> Result<()> {
        let reg = xmm(dst).context("expected XMM destination")?;
        let (from, to) = match &name[6..] {
            "bw" => (Type::I8, Type::I16),
            "bd" => (Type::I8, I32),
            "bq" => (Type::I8, I64),
            "wd" => (Type::I16, I32),
            "wq" => (Type::I16, I64),
            "dq" => (I32, I64),
            _ => anyhow::bail!("unsupported extension"),
        };
        let input = if let Some(reg) = xmm(src) {
            self.read(Vector { reg, lane: 0 })
        } else {
            self.source(src, super::super::width(src)?)?
        };
        let signed = name.starts_with("pmovsx");
        for lane in [0, 1] {
            let extract = |b: &mut Self, i| {
                let offset = (lane * (64 / to.bits()) + i) * from.bits();
                let source = b.emit(
                    from,
                    Op::Extract {
                        source: input,
                        offset,
                    },
                );
                b.emit(to, Op::Extend { source, signed })
            };
            let value = if to == I64 {
                extract(self, 0)
            } else {
                self.assemble(to, extract)
            };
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
                self.emit(ty, Op::Extract { source, offset: 0 })
            };
            let value = if ty == I64 {
                part
            } else {
                self.emit(I64, Op::Insert { base, part, offset })
            };
            self.set_lane(reg, lane, value);
        } else {
            let place = self.place(dst)?;
            let source = if ty == I64 {
                base
            } else {
                self.emit(
                    ty,
                    Op::Extract {
                        source: base,
                        offset,
                    },
                )
            };
            let value = if place.ty() == ty {
                source
            } else {
                self.emit(
                    place.ty(),
                    Op::Extend {
                        source,
                        signed: false,
                    },
                )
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
                let m = b.emit(
                    Type::I8,
                    Op::Extract {
                        source: masks[usize::from(lane)],
                        offset: i * 8,
                    },
                );
                let zero = b.constant(Type::I8, 0);
                let upper = b.emit(
                    Type::I1,
                    Op::Extract {
                        source: m,
                        offset: 3,
                    },
                );
                let clear = b.emit(
                    Type::I1,
                    Op::Extract {
                        source: m,
                        offset: 7,
                    },
                );
                let source = b.emit(
                    I64,
                    Op::Select {
                        condition: upper,
                        yes: hi,
                        no: lo,
                    },
                );
                let mask = b.constant(Type::I8, 7);
                let low = b.binary(Type::I8, Binary::And, m, mask);
                let index = b.emit(
                    I64,
                    Op::Extend {
                        source: low,
                        signed: false,
                    },
                );
                let eight = b.constant(I64, 8);
                let shift = b.binary(I64, Binary::Mul, index, eight);
                let shifted = b.binary(I64, Binary::LShr, source, shift);
                let byte = b.emit(
                    Type::I8,
                    Op::Extract {
                        source: shifted,
                        offset: 0,
                    },
                );
                b.emit(
                    Type::I8,
                    Op::Select {
                        condition: clear,
                        yes: zero,
                        no: byte,
                    },
                )
            });
            self.set_lane(reg, lane, result);
        }
        Ok(())
    }
}
