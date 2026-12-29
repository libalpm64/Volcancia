//! Bit-preserving legacy SSE transfers. No host vector state is accessed.
use anyhow::{Context, Result, ensure};

#[path = "vector_math.rs"]
mod math;
#[path = "wide.rs"]
mod wide;
use super::{Builder, Place, Register, register};
use crate::ir::{Binary, Location::Vector, Op, RangeTag, Type, Value};
use crate::x64::Operand;
use Type::{I32, I64};

fn xmm(op: Operand) -> Option<u8> {
    if let Operand::Register { name, bits: 128 } = op {
        name.strip_prefix("xmm")?
            .parse()
            .ok()
            .filter(|&reg| reg < 16)
    } else {
        None
    }
}

impl Builder {
    pub(super) fn quad_shift(&mut self, name: &str, dst: Operand, count: u64) -> Result<()> {
        let reg = xmm(dst).context("expected XMM shift destination")?;
        let kind = if name == "psrlq" {
            Binary::LShr
        } else {
            Binary::Shl
        };
        let amount = self.constant(I64, count);
        for lane in [0, 1] {
            let input = self.read(Vector { reg, lane });
            let result = self.binary(I64, kind, input, amount);
            self.set_lane(reg, lane, result);
        }
        Ok(())
    }

    /// PSLLDQ and PSRLDQ shift the whole 128-bit XMM register by bytes.
    pub(super) fn byte_shift(&mut self, dst: Operand, count: u64, left: bool) -> Result<()> {
        let reg = xmm(dst).context("expected XMM shift destination")?;
        let mut input = [0, 1].map(|lane| self.read(Vector { reg, lane }));
        if left {
            input.reverse();
        }
        let [lo, hi] = input;
        let (forward, carry) = if left {
            (Binary::Shl, Binary::LShr)
        } else {
            (Binary::LShr, Binary::Shl)
        };
        let zero = self.constant(I64, 0);
        let (lo, hi) = match count {
            0 => (lo, hi),
            1..=7 => {
                let n = self.constant(I64, count * 8);
                let back = self.constant(I64, 64 - count * 8);
                let shifted = self.binary(I64, forward, lo, n);
                let spill = self.binary(I64, carry, hi, back);
                (
                    self.binary(I64, Binary::Or, shifted, spill),
                    self.binary(I64, forward, hi, n),
                )
            }
            8..=15 => {
                let n = self.constant(I64, (count - 8) * 8);
                (self.binary(I64, forward, hi, n), zero)
            }
            _ => (zero, zero),
        };
        let (lo, hi) = if left { (hi, lo) } else { (lo, hi) };
        self.set_lane(reg, 0, lo);
        self.set_lane(reg, 1, hi);
        Ok(())
    }

    fn set_lane(&mut self, reg: u8, lane: u8, value: Value) {
        let loc = Vector { reg, lane };
        self.outputs.insert(loc);
        self.state.insert(loc, value);
    }

    pub(super) fn zero_upper(&mut self) -> Result<()> {
        let zero = self.constant(I64, 0);
        for reg in 0..16 {
            for lane in 2..8 {
                self.set_lane(reg, lane, zero);
            }
        }
        Ok(())
    }

    fn vector_address(&mut self, op: Operand) -> Result<[Value; 2]> {
        ensure!(
            matches!(op, Operand::Memory { bits: 128, .. }),
            "expected m128"
        );
        let base = self.address(op, true)?;
        let eight = self.constant(I64, 8);
        Ok([base, self.binary(I64, Binary::Add, base, eight)])
    }

    /// Read both halves before writing either half. A memory source is always
    /// an m128 access, including instructions which select only one half.
    fn packed_source(&mut self, src: Operand, alignment: u8) -> Result<[Value; 2]> {
        if let Some(reg) = xmm(src) {
            return Ok([0, 1].map(|lane| self.read(Vector { reg, lane })));
        }
        let [address, upper] = self.vector_address(src)?;
        let lo = self.emit(
            I64,
            Op::Load {
                address,
                alignment,
                range: RangeTag::VectorStart,
                forwarded_from: None,
            },
        );
        let hi = self.read_place(Place::Memory {
            address: upper,
            ty: I64,
        });
        Ok([lo, hi])
    }

    /// Assemble one 64-bit half using typed SSA slices, low element first.
    fn assemble(&mut self, ty: Type, mut element: impl FnMut(&mut Self, u8) -> Value) -> Value {
        let mut base = self.constant(I64, 0);
        for i in 0..64 / ty.bits() {
            let part = element(self, i);
            base = self.emit(
                I64,
                Op::Insert {
                    base,
                    part,
                    offset: i * ty.bits(),
                },
            );
        }
        base
    }

    pub(super) fn packed_integer(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        let reg = xmm(dst).context("expected packed integer destination")?;
        let (ty, kind) = match name {
            "paddb" => (Type::I8, Binary::Add),
            "paddw" => (Type::I16, Binary::Add),
            "psubb" => (Type::I8, Binary::Sub),
            "psubw" => (Type::I16, Binary::Sub),
            "psubd" => (I32, Binary::Sub),
            "psubq" => (I64, Binary::Sub),
            "por" | "orps" | "orpd" => (I64, Binary::Or),
            "pmuludq" => (I64, Binary::Mul),
            "andps" | "andnps" | "andnpd" | "andpd" | "pand" | "pandn" => (I64, Binary::And),
            "psllw" => (Type::I16, Binary::Shl),
            "psrlw" => (Type::I16, Binary::LShr),
            "psraw" => (Type::I16, Binary::AShr),
            "pslld" => (I32, Binary::Shl),
            "psrld" => (I32, Binary::LShr),
            "psrad" => (I32, Binary::AShr),
            "psllq" => (I64, Binary::Shl),
            "psrlq" => (I64, Binary::LShr),
            _ => unreachable!(),
        };
        let immediate = matches!(kind, Binary::Shl | Binary::LShr | Binary::AShr);
        let rhs = if immediate {
            let count = if let Operand::Immediate {
                raw,
                encoded_bits: 8,
                ..
            } = src
            {
                self.constant(ty, raw)
            } else {
                // All lanes use the full low qword, including counts >255.
                let low = self.packed_source(src, 16)?[0];
                if ty == I64 {
                    low
                } else {
                    let limit = self.constant(I64, u64::from(ty.bits()));
                    let condition = self.binary(Type::I1, Binary::Ult, low, limit);
                    let source = self.emit(
                        I64,
                        Op::Select {
                            condition,
                            yes: low,
                            no: limit,
                        },
                    );
                    self.emit(ty, Op::Extract { source, offset: 0 })
                }
            };
            [count; 2]
        } else {
            self.packed_source(src, 16)?
        };
        for lane in [0, 1] {
            let lhs = self.read(Vector { reg, lane });
            let right = rhs[usize::from(lane)];
            let result = if matches!(name, "pandn" | "andnps" | "andnpd") {
                let ones = self.constant(I64, u64::MAX);
                let inverted = self.binary(I64, Binary::Xor, lhs, ones);
                self.binary(I64, Binary::And, inverted, right)
            } else if name == "pmuludq" {
                let mask = self.constant(I64, u64::from(u32::MAX));
                let [a, b] = [lhs, right].map(|x| self.binary(I64, Binary::And, x, mask));
                self.binary(I64, Binary::Mul, a, b)
            } else if ty == I64 {
                self.binary(ty, kind, lhs, right)
            } else {
                self.assemble(ty, |b, i| {
                    let offset = i * ty.bits();
                    let a = b.emit(
                        ty,
                        Op::Extract {
                            source: lhs,
                            offset,
                        },
                    );
                    let c = if immediate {
                        right
                    } else {
                        b.emit(
                            ty,
                            Op::Extract {
                                source: right,
                                offset,
                            },
                        )
                    };
                    b.binary(ty, kind, a, c)
                })
            };
            self.set_lane(reg, lane, result);
        }
        Ok(())
    }

    pub(super) fn shuffle_packed(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
        control: u64,
    ) -> Result<()> {
        let reg = xmm(dst).context("expected shuffle destination")?;
        let rhs = self.packed_source(src, 16)?;
        let lhs = [0, 1].map(|lane| self.read(Vector { reg, lane }));
        let (lo, hi) = match name {
            "shufps" => {
                let [lo, hi] = [0u8, 1].map(|lane| {
                    self.assemble(I32, |b, i| {
                        let pick = ((control >> (4 * lane + 2 * i)) & 3) as u8;
                        let source = if lane == 0 { lhs } else { rhs };
                        b.emit(
                            I32,
                            Op::Extract {
                                source: source[usize::from(pick / 2)],
                                offset: (pick % 2) * 32,
                            },
                        )
                    })
                });
                (lo, hi)
            }
            "movhlps" => (rhs[1], lhs[1]),
            "movlhps" => (lhs[0], rhs[0]),
            "shufpd" => (
                lhs[(control & 1) as usize],
                rhs[((control >> 1) & 1) as usize],
            ),
            "pshufhw" | "pshuflw" => {
                let mut parts = rhs;
                let side = usize::from(name == "pshufhw");
                parts[side] = self.assemble(Type::I16, |b, i| {
                    let index = ((control >> (2 * i)) & 3) as u8;
                    b.emit(
                        Type::I16,
                        Op::Extract {
                            source: rhs[side],
                            offset: 16 * index,
                        },
                    )
                });
                (parts[0], parts[1])
            }
            _ => unreachable!(),
        };
        self.set_lane(reg, 0, lo);
        self.set_lane(reg, 1, hi);
        Ok(())
    }

    pub(super) fn shuffle_dwords(
        &mut self,
        dst: Operand,
        src: Operand,
        control: u64,
    ) -> Result<()> {
        let reg = xmm(dst).context("expected PSHUFD destination")?;
        let source = self.packed_source(src, 16)?;
        for lane in [0, 1] {
            let value = self.assemble(I32, |b, i| {
                let select = ((control >> (4 * lane + 2 * i)) & 3) as u8;
                b.emit(
                    I32,
                    Op::Extract {
                        source: source[usize::from(select / 2)],
                        offset: 32 * (select % 2),
                    },
                )
            });
            self.set_lane(reg, lane, value);
        }
        Ok(())
    }

    pub(super) fn implicit_string_index(
        &mut self,
        left: Operand,
        right: Operand,
        control: u8,
    ) -> Result<()> {
        use crate::ir::{Location::*, SimdLane};
        let reg = xmm(left).context("expected implicit string source")?;
        let [a, b] = [0, 1].map(|lane| self.read(Vector { reg, lane }));
        let [c, d] = self.packed_source(right, 1)?;
        let source = self.emit(
            I64,
            Op::SimdLane {
                kind: SimdLane::ImplicitStringIndex(control),
                high: false,
                inputs: [a, b, c, d],
            },
        );
        for (flag, bit) in super::STATUS_BYTE.into_iter().chain([(Of, 11)]) {
            self.flag_bit(flag, source, 32 + bit);
        }
        let index = self.emit(I32, Op::Extract { source, offset: 0 });
        self.write(
            Register {
                loc: Rcx,
                ty: I32,
                offset: 0,
            },
            index,
        )
    }

    pub(super) fn sign_mask(
        &mut self,
        dst: Operand,
        src: Operand,
        bits: u8,
        vex: bool,
    ) -> Result<()> {
        let dst = register(dst)?;
        ensure!(dst.ty == I32, "expected sign mask dword destination");
        let (reg, words) = wide::vector(src)
            .filter(|&(reg, words)| reg < 16 && (words == 2 || words == 4 && vex))
            .context("expected sign mask XMM or YMM source")?;
        let mut base = self.constant(I32, 0);
        for lane in 0..words {
            let source = self.read(Vector { reg, lane });
            for i in 0..64 / bits {
                let part = self.emit(
                    Type::I1,
                    Op::Extract {
                        source,
                        offset: bits * (i + 1) - 1,
                    },
                );
                base = self.emit(
                    I32,
                    Op::Insert {
                        base,
                        part,
                        offset: (64 / bits) * lane + i,
                    },
                );
            }
        }
        self.write(dst, base)
    }

    pub(super) fn unpack(
        &mut self,
        dst: Operand,
        src: Operand,
        ty: Type,
        high: bool,
    ) -> Result<()> {
        let reg = xmm(dst).context("expected unpack destination")?;
        let rhs = self.packed_source(src, 16)?[usize::from(high)];
        let lhs = self.read(Vector {
            reg,
            lane: u8::from(high),
        });
        if ty == I64 {
            self.set_lane(reg, 0, lhs);
            self.set_lane(reg, 1, rhs);
            return Ok(());
        }
        for lane in [0, 1] {
            let result = self.assemble(ty, |b, i| {
                let source = if i % 2 == 0 { lhs } else { rhs };
                b.emit(
                    ty,
                    Op::Extract {
                        source,
                        offset: 32 * lane + (i / 2) * ty.bits(),
                    },
                )
            });
            self.set_lane(reg, lane, result);
        }
        Ok(())
    }

    pub(super) fn insert_word(&mut self, dst: Operand, src: Operand, index: u64) -> Result<()> {
        let reg = xmm(dst).context("expected XMM destination")?;
        let lane = ((index >> 2) & 1) as u8;
        let base = self.read(Vector { reg, lane });
        let part = match src {
            Operand::Register { bits: 32, .. } => {
                let source = self.source(src, I32)?;
                self.emit(Type::I16, Op::Extract { source, offset: 0 })
            }
            Operand::Memory { bits: 16, .. } => self.source(src, Type::I16)?,
            _ => anyhow::bail!("invalid pinsrw source"),
        };
        let value = self.emit(
            I64,
            Op::Insert {
                base,
                part,
                offset: (index as u8 & 3) * 16,
            },
        );
        self.set_lane(reg, lane, value);
        Ok(())
    }

    // Both legacy and VEX packed comparisons produce an all-ones element
    // for true. The caller controls operand aliasing and upper-lane policy.
    pub(super) fn compare_word(
        &mut self,
        lhs: Value,
        rhs: Value,
        ty: Type,
        greater: bool,
    ) -> Value {
        self.assemble(ty, |b, i| {
            let offset = i * ty.bits();
            let [a, c] = [lhs, rhs].map(|source| b.emit(ty, Op::Extract { source, offset }));
            let predicate = if greater {
                // Bias signed lane order into unsigned order.
                let sign = b.constant(ty, 1u64 << (ty.bits() - 1));
                let [left, right] = [a, c].map(|x| b.binary(ty, Binary::Xor, x, sign));
                b.binary(Type::I1, Binary::Ult, right, left)
            } else {
                b.binary(Type::I1, Binary::Eq, a, c)
            };
            b.emit(
                ty,
                Op::Extend {
                    source: predicate,
                    signed: true,
                },
            )
        })
    }

    pub(super) fn compare_packed(
        &mut self,
        dst: Operand,
        src: Operand,
        ty: Type,
        greater: bool,
    ) -> Result<()> {
        let reg = xmm(dst).context("expected packed comparison destination")?;
        let rhs = self.packed_source(src, 16)?;
        for lane in [0, 1] {
            let lhs = self.read(Vector { reg, lane });
            let result = self.compare_word(lhs, rhs[usize::from(lane)], ty, greater);
            self.set_lane(reg, lane, result);
        }
        Ok(())
    }

    pub(super) fn packed(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        let xor = matches!(name, "pxor" | "xorps" | "xorpd");
        let streaming = matches!(name, "movntps" | "movntpd" | "movntdq");
        let alignment = if streaming
            || xor
            || matches!(name, "movdqa" | "movaps" | "movapd" | "paddd" | "paddq")
        {
            16
        } else {
            1
        };
        let [lo, hi] = self.packed_source(src, alignment)?;
        if let Some(reg) = xmm(dst) {
            for (lane, mut value) in [(0, lo), (1, hi)] {
                if name == "paddd" {
                    let old = self.read(Vector { reg, lane });
                    let mut part = |offset| {
                        let a = self.emit(
                            I32,
                            Op::Extract {
                                source: old,
                                offset,
                            },
                        );
                        let b = self.emit(
                            I32,
                            Op::Extract {
                                source: value,
                                offset,
                            },
                        );
                        let sum = self.binary(I32, Binary::Add, a, b);
                        self.emit(
                            I64,
                            Op::Extend {
                                source: sum,
                                signed: false,
                            },
                        )
                    };
                    let (bottom, top) = (part(0), part(32));
                    let shift = self.constant(I64, 32);
                    let top = self.binary(I64, Binary::Shl, top, shift);
                    value = self.binary(I64, Binary::Or, bottom, top);
                } else if xor || name == "paddq" {
                    let old = self.read(Vector { reg, lane });
                    value =
                        self.binary(I64, if xor { Binary::Xor } else { Binary::Add }, old, value);
                }
                self.set_lane(reg, lane, value);
            }
        } else {
            ensure!(
                !xor && !matches!(name, "paddd" | "paddq") && xmm(src).is_some(),
                "invalid packed destination"
            );
            let [address, upper] = self.vector_address(dst)?;
            self.emit(
                I64,
                Op::Store {
                    address,
                    source: lo,
                    alignment,
                    range: if streaming {
                        RangeTag::StreamingVectorStart
                    } else {
                        RangeTag::VectorStart
                    },
                },
            );
            self.emit(
                I64,
                Op::Store {
                    address: upper,
                    source: hi,
                    alignment: 1,
                    range: if streaming {
                        RangeTag::Streaming
                    } else {
                        RangeTag::ProgramVisible
                    },
                },
            );
        }
        Ok(())
    }

    pub(super) fn duplicate_low(&mut self, dst: Operand, src: Operand) -> Result<()> {
        let dst = xmm(dst).context("expected XMM destination")?;
        // One read, including the aliasing case MOVDDUP xmm0,xmm0.
        let value = if let Some(reg) = xmm(src) {
            self.read(Vector { reg, lane: 0 })
        } else {
            self.source(src, I64)?
        };
        self.set_lane(dst, 0, value);
        self.set_lane(dst, 1, value);
        Ok(())
    }

    pub(super) fn half_move(&mut self, dst: Operand, src: Operand, lane: u8) -> Result<()> {
        if let Some(reg) = xmm(dst) {
            let value = self.source(src, I64)?;
            self.set_lane(reg, lane, value);
            Ok(())
        } else {
            let reg = xmm(src).context("missing vector source")?;
            let place = self.place(dst)?;
            ensure!(place.ty() == I64, "expected vector m64");
            let value = self.read(Vector { reg, lane });
            self.write_place(place, value)
        }
    }

    pub(super) fn extract_word(&mut self, dst: Operand, src: Operand, index: u64) -> Result<()> {
        let reg = xmm(src).context("expected PEXTRW XMM source")?;
        let source = self.read(Vector {
            reg,
            lane: ((index >> 2) & 1) as u8,
        });
        let word = self.emit(
            Type::I16,
            Op::Extract {
                source,
                offset: ((index & 3) * 16) as u8,
            },
        );
        if let Operand::Memory { bits: 16, .. } = dst {
            let place = self.place(dst)?;
            return self.write_place(place, word);
        }
        let dst = register(dst)?;
        ensure!(dst.ty == I32, "expected PEXTRW dword destination");
        let value = self.emit(
            I32,
            Op::Extend {
                source: word,
                signed: false,
            },
        );
        self.write(dst, value)
    }

    // Legacy SSE leaves the upper YMM lanes untouched. Snapshot both
    // source halves first, including when the two operands alias.
    pub(super) fn packed_lanes(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
        predicate: u64,
    ) -> Result<()> {
        use crate::ir::ScalarFloat::*;
        let reg = xmm(dst).context("expected XMM destination")?;
        let lhs = [0, 1].map(|lane| self.read(Vector { reg, lane }));
        if name == "insertps" {
            // A memory source is a single dword even if the inserted
            // element will be cleared by the zero mask.
            let part = if let Some(reg) = xmm(src) {
                let source = self.read(Vector {
                    reg,
                    lane: ((predicate >> 7) & 1) as u8,
                });
                self.emit(
                    I32,
                    Op::Extract {
                        source,
                        offset: ((predicate >> 6) & 1) as u8 * 32,
                    },
                )
            } else {
                self.source(src, I32)?
            };
            for lane in [0, 1] {
                let v = self.assemble(I32, |b, i| {
                    let index = lane * 2 + i;
                    if predicate & (1 << index) != 0 {
                        b.constant(I32, 0)
                    } else if u64::from(index) == (predicate >> 4) & 3 {
                        part
                    } else {
                        b.emit(
                            I32,
                            Op::Extract {
                                source: lhs[usize::from(lane)],
                                offset: i * 32,
                            },
                        )
                    }
                });
                self.set_lane(reg, lane, v);
            }
            return Ok(());
        }
        let scalar = matches!(name, "cmpss" | "cmpsd");
        let ty = if name.ends_with("pd") || name == "cmpsd" {
            I64
        } else {
            I32
        };
        if scalar {
            let left = if ty == I64 {
                lhs[0]
            } else {
                self.emit(
                    I32,
                    Op::Extract {
                        source: lhs[0],
                        offset: 0,
                    },
                )
            };
            let right = if let Some(r) = xmm(src) {
                self.get(Register {
                    loc: Vector { reg: r, lane: 0 },
                    ty,
                    offset: 0,
                })
            } else {
                self.source(src, ty)?
            };
            let part = self.emit(
                ty,
                Op::ScalarFloat {
                    kind: Mask((predicate & 7) as u8),
                    lhs: left,
                    rhs: right,
                },
            );
            let result = if ty == I64 {
                part
            } else {
                self.emit(
                    I64,
                    Op::Insert {
                        base: lhs[0],
                        part,
                        offset: 0,
                    },
                )
            };
            self.set_lane(reg, 0, result);
            return Ok(());
        }
        if matches!(name, "cvtps2pd" | "cvtdq2pd") {
            // m64, even though the result occupies both XMM halves.
            let source = if let Some(r) = xmm(src) {
                self.read(Vector { reg: r, lane: 0 })
            } else {
                self.source(src, I64)?
            };
            for lane in [0, 1] {
                let x = self.emit(
                    I32,
                    Op::Extract {
                        source,
                        offset: lane * 32,
                    },
                );
                let y = self.emit(
                    I64,
                    Op::ScalarFloat {
                        kind: if name == "cvtdq2pd" {
                            FromSigned
                        } else {
                            Convert
                        },
                        lhs: x,
                        rhs: x,
                    },
                );
                self.set_lane(reg, lane, y);
            }
            return Ok(());
        }
        let rhs = self.packed_source(src, 16)?;
        if matches!(name, "cvttpd2dq" | "cvtpd2dq" | "cvtpd2ps") {
            let kind = if name == "cvtpd2dq" {
                ToSignedNearest
            } else if name == "cvttpd2dq" {
                ToSignedTruncate
            } else {
                Convert
            };
            let lo = self.assemble(I32, |b, i| {
                let x = rhs[usize::from(i)];
                b.emit(
                    I32,
                    Op::ScalarFloat {
                        kind,
                        lhs: x,
                        rhs: x,
                    },
                )
            });
            let zero = self.constant(I64, 0);
            self.set_lane(reg, 0, lo);
            self.set_lane(reg, 1, zero);
            return Ok(());
        }
        for lane in [0, 1] {
            let l = lhs[usize::from(lane)];
            let r = rhs[usize::from(lane)];
            let value = match name {
                "blendvps" => {
                    // XMM0 is implicit. Each output depends only on the
                    // matching half, even when the destination is XMM0.
                    let mask = self.read(Vector { reg: 0, lane });
                    self.assemble(I32, |b, i| {
                        let condition = b.emit(
                            Type::I1,
                            Op::Extract {
                                source: mask,
                                offset: i * 32 + 31,
                            },
                        );
                        let [yes, no] = [r, l].map(|source| {
                            b.emit(
                                I32,
                                Op::Extract {
                                    source,
                                    offset: i * 32,
                                },
                            )
                        });
                        b.emit(I32, Op::Select { condition, yes, no })
                    })
                }
                "blendps" | "blendpd" | "pblendw" => {
                    let width = if name == "pblendw" { 16 } else { ty.bits() };
                    let mut mask = 0u64;
                    for i in 0..64 / width {
                        if predicate & (1 << (lane * (64 / width) + i)) != 0 {
                            mask |= (u64::MAX >> (64 - width)) << (i * width);
                        }
                    }
                    let keep = self.constant(I64, !mask);
                    let take = self.constant(I64, mask);
                    let x = self.binary(I64, Binary::And, l, keep);
                    let y = self.binary(I64, Binary::And, r, take);
                    self.binary(I64, Binary::Or, x, y)
                }
                "movshdup" | "movsldup" => self.assemble(I32, |b, _| {
                    b.emit(
                        I32,
                        Op::Extract {
                            source: r,
                            offset: if name == "movshdup" { 32 } else { 0 },
                        },
                    )
                }),
                "pmaddwd" => self.assemble(I32, |b, i| {
                    // Two signed products, summed modulo 2^32.
                    let [lo, hi] = [0, 16].map(|part| {
                        let [x, y] = [l, r].map(|source| {
                            let source = b.emit(
                                Type::I16,
                                Op::Extract {
                                    source,
                                    offset: i * 32 + part,
                                },
                            );
                            b.emit(
                                I32,
                                Op::Extend {
                                    source,
                                    signed: true,
                                },
                            )
                        });
                        b.binary(I32, Binary::Mul, x, y)
                    });
                    b.binary(I32, Binary::Add, lo, hi)
                }),
                "pmullw" => self.assemble(Type::I16, |b, i| {
                    let [x, y] = [l, r].map(|source| {
                        b.emit(
                            Type::I16,
                            Op::Extract {
                                source,
                                offset: i * 16,
                            },
                        )
                    });
                    b.binary(Type::I16, Binary::Mul, x, y)
                }),
                "psubusw" => self.assemble(Type::I16, |b, i| {
                    let [x, y] = [l, r].map(|source| {
                        b.emit(
                            Type::I16,
                            Op::Extract {
                                source,
                                offset: i * 16,
                            },
                        )
                    });
                    let condition = b.binary(Type::I1, Binary::Ult, x, y);
                    let yes = b.constant(Type::I16, 0);
                    let no = b.binary(Type::I16, Binary::Sub, x, y);
                    b.emit(Type::I16, Op::Select { condition, yes, no })
                }),
                "pminub" | "pmaxub" => self.assemble(Type::I8, |b, i| {
                    let [x, y] = [l, r].map(|source| {
                        b.emit(
                            Type::I8,
                            Op::Extract {
                                source,
                                offset: i * 8,
                            },
                        )
                    });
                    let condition = b.binary(Type::I1, Binary::Ult, x, y);
                    b.emit(
                        Type::I8,
                        Op::Select {
                            condition,
                            yes: if name == "pmaxub" { y } else { x },
                            no: if name == "pmaxub" { x } else { y },
                        },
                    )
                }),
                "packssdw" | "packsswb" | "packusdw" => {
                    let (wide, narrow, count, bits, sign, limit) = if name != "packsswb" {
                        (I32, Type::I16, 2, 32, 0x80000000, 0x8000)
                    } else {
                        (Type::I16, Type::I8, 4, 16, 0x8000, 0x80)
                    };
                    self.assemble(narrow, |b, i| {
                        let parts = if lane == 0 { lhs } else { rhs };
                        let x = b.emit(
                            wide,
                            Op::Extract {
                                source: parts[usize::from(i / count)],
                                offset: (i % count) * bits,
                            },
                        );
                        // Bias signed order into unsigned order before clamping.
                        let low = if name == "packusdw" {
                            sign
                        } else {
                            sign - limit
                        };
                        let min = b.constant(wide, low);
                        let max = b.constant(wide, low + 2 * limit - 1);
                        let sign = b.constant(wide, sign);
                        let biased = b.binary(wide, Binary::Xor, x, sign);

                        let below = b.binary(Type::I1, Binary::Ult, biased, min);
                        let above = b.binary(Type::I1, Binary::Ult, max, biased);
                        let floor = b.emit(
                            wide,
                            Op::Select {
                                condition: below,
                                yes: min,
                                no: biased,
                            },
                        );
                        let word = b.emit(
                            wide,
                            Op::Select {
                                condition: above,
                                yes: max,
                                no: floor,
                            },
                        );
                        b.emit(
                            narrow,
                            Op::Extract {
                                source: word,
                                offset: 0,
                            },
                        )
                    })
                }
                "phaddd" | "phsubd" => self.assemble(I32, |b, i| {
                    let source = if lane == 0 { lhs } else { rhs }[usize::from(i)];
                    let [x, y] = [0, 32].map(|offset| b.emit(I32, Op::Extract { source, offset }));
                    b.binary(
                        I32,
                        if name == "phaddd" {
                            Binary::Add
                        } else {
                            Binary::Sub
                        },
                        x,
                        y,
                    )
                }),
                "haddpd" | "hsubpd" => {
                    let [lhs, rhs] = if lane == 0 { lhs } else { rhs };
                    self.emit(
                        I64,
                        Op::ScalarFloat {
                            kind: if name == "hsubpd" { Sub } else { Add },
                            lhs,
                            rhs,
                        },
                    )
                }
                "haddps" | "hsubps" => self.assemble(I32, |b, i| {
                    let source = (if lane == 0 { lhs } else { rhs })[usize::from(i)];
                    let [lhs, rhs] =
                        [0, 32].map(|offset| b.emit(I32, Op::Extract { source, offset }));
                    b.emit(
                        I32,
                        Op::ScalarFloat {
                            kind: if name == "hsubps" { Sub } else { Add },
                            lhs,
                            rhs,
                        },
                    )
                }),
                "packuswb" => self.assemble(Type::I8, |b, i| {
                    let source = if lane == 0 { lhs } else { rhs };
                    let word = b.emit(
                        Type::I16,
                        Op::Extract {
                            source: source[usize::from(i / 4)],
                            offset: 16 * (i % 4),
                        },
                    );
                    let neg = b.emit(
                        Type::I1,
                        Op::Extract {
                            source: word,
                            offset: 15,
                        },
                    );
                    let max = b.constant(Type::I16, 255);
                    let high = b.binary(Type::I1, Binary::Ult, max, word);
                    let zero = b.constant(Type::I16, 0);
                    let clamp = b.emit(
                        Type::I16,
                        Op::Select {
                            condition: high,
                            yes: max,
                            no: word,
                        },
                    );
                    let clamped = b.emit(
                        Type::I16,
                        Op::Select {
                            condition: neg,
                            yes: zero,
                            no: clamp,
                        },
                    );
                    b.emit(
                        Type::I8,
                        Op::Extract {
                            source: clamped,
                            offset: 0,
                        },
                    )
                }),
                _ => {
                    let kind = match name {
                        "roundps" => Round(if predicate & 4 != 0 {
                            0
                        } else {
                            (predicate & 3) as u8
                        }),
                        "sqrtps" | "sqrtpd" => Sqrt,
                        "rcpps" => ReciprocalEstimate,
                        "rsqrtps" => ReciprocalSqrtEstimate,
                        "addsubpd" => {
                            if lane == 0 {
                                Sub
                            } else {
                                Add
                            }
                        }
                        "addsubps" => Sub,
                        "cvtdq2ps" => FromSigned,
                        "cvttps2dq" => ToSignedTruncate,
                        "cvtps2dq" => ToSignedNearest,
                        "cmpps" | "cmppd" => Mask((predicate & 7) as u8),
                        "addps" | "addpd" => Add,
                        "mulps" | "mulpd" => Mul,
                        "subps" | "subpd" => Sub,
                        "divps" | "divpd" => Div,
                        "minps" | "minpd" => Min,
                        "maxps" | "maxpd" => Max,
                        _ => anyhow::bail!("unsupported packed operation"),
                    };
                    if ty == I64 {
                        self.emit(
                            I64,
                            Op::ScalarFloat {
                                kind,
                                lhs: if kind == Sqrt { r } else { l },
                                rhs: r,
                            },
                        )
                    } else {
                        self.assemble(I32, |b, i| {
                            let right = b.emit(
                                I32,
                                Op::Extract {
                                    source: r,
                                    offset: i * 32,
                                },
                            );
                            let kind = if name == "addsubps" && i == 1 {
                                Add
                            } else {
                                kind
                            };
                            let left = if matches!(
                                kind,
                                FromSigned
                                    | Round(_)
                                    | ToSignedTruncate
                                    | ToSignedNearest
                                    | Sqrt
                                    | ReciprocalEstimate
                                    | ReciprocalSqrtEstimate
                            ) {
                                right
                            } else {
                                b.emit(
                                    I32,
                                    Op::Extract {
                                        source: l,
                                        offset: i * 32,
                                    },
                                )
                            };
                            b.emit(
                                I32,
                                Op::ScalarFloat {
                                    kind,
                                    lhs: left,
                                    rhs: right,
                                },
                            )
                        })
                    }
                }
            };
            self.set_lane(reg, lane, value);
        }
        Ok(())
    }

    pub(super) fn scalar_float(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        use crate::ir::{Location::*, ScalarFloat::*};
        let low = |reg, ty| Register {
            loc: Vector { reg, lane: 0 },
            ty,
            offset: 0,
        };
        let from_int = matches!(name, "cvtsi2ss" | "cvtsi2sd");
        let to_int = matches!(name, "cvttss2si" | "cvttsd2si" | "cvtss2si" | "cvtsd2si");
        let input = if from_int {
            super::width(src)?
        } else if name.ends_with("ss") || matches!(name, "cvtss2sd" | "cvttss2si" | "cvtss2si") {
            if name == "cvtsd2ss" { I64 } else { I32 }
        } else {
            I64
        };
        let rhs = if let Some(r) = xmm(src) {
            self.get(low(r, input))
        } else {
            self.source(src, input)?
        };
        if to_int {
            let d = register(dst)?;
            let result = self.emit(
                d.ty,
                Op::ScalarFloat {
                    kind: if name.starts_with("cvtt") {
                        ToSignedTruncate
                    } else {
                        ToSignedNearest
                    },
                    lhs: rhs,
                    rhs,
                },
            );
            return self.write(d, result);
        }
        let reg = xmm(dst).context("missing scalar destination")?;
        let kind = match name {
            "cvtsi2sd" | "cvtsi2ss" => FromSigned,
            "cvtsd2ss" | "cvtss2sd" => Convert,
            "comisd" | "comiss" => Compare,
            "ucomisd" | "ucomiss" => QuietCompare,
            "addsd" | "addss" => Add,
            "subsd" | "subss" => Sub,
            "mulsd" | "mulss" => Mul,
            "divsd" | "divss" => Div,
            "sqrtss" | "sqrtsd" => Sqrt,
            "rcpss" => ReciprocalEstimate,
            "rsqrtss" => ReciprocalSqrtEstimate,
            "minsd" | "minss" => Min,
            "maxsd" | "maxss" => Max,
            _ => anyhow::bail!("unsupported scalar operation"),
        };
        let lhs = if matches!(
            kind,
            FromSigned | Convert | Sqrt | ReciprocalEstimate | ReciprocalSqrtEstimate
        ) {
            rhs
        } else {
            self.get(low(reg, input))
        };
        if matches!(kind, Compare | QuietCompare) {
            let status = self.emit(Type::I8, Op::ScalarFloat { kind, lhs, rhs });
            for (flag, bit) in [(Cf, 0), (Pf, 2), (Zf, 6)] {
                self.flag_bit(flag, status, bit);
            }
            let zero = self.constant(Type::I1, 0);
            for flag in [Of, Af, Sf] {
                self.state.insert(flag, zero);
            }
        } else {
            let ty = if name.ends_with("ss") { I32 } else { I64 };
            let mut value = self.emit(ty, Op::ScalarFloat { kind, lhs, rhs });
            if ty == I32 {
                let base = self.read(Vector { reg, lane: 0 });
                value = self.emit(
                    I64,
                    Op::Insert {
                        base,
                        part: value,
                        offset: 0,
                    },
                );
            }
            self.set_lane(reg, 0, value);
        }
        Ok(())
    }

    pub(super) fn scalar_move(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        let ty = if matches!(name, "movss" | "movd") {
            I32
        } else {
            I64
        };
        let value = if let Some(reg) = xmm(src) {
            self.get(Register {
                loc: Vector { reg, lane: 0 },
                ty,
                offset: 0,
            })
        } else {
            self.source(src, ty)?
        };
        if let Some(reg) = xmm(dst) {
            if xmm(src).is_some() && matches!(name, "movss" | "movsd") {
                // Legacy scalar register copies preserve the other XMM bits.
                let part = if ty == I32 {
                    let base = self.read(Vector { reg, lane: 0 });
                    self.emit(
                        I64,
                        Op::Insert {
                            base,
                            part: value,
                            offset: 0,
                        },
                    )
                } else {
                    value
                };
                self.set_lane(reg, 0, part);
            } else {
                let lo = if ty == I32 {
                    self.emit(
                        I64,
                        Op::Extend {
                            source: value,
                            signed: false,
                        },
                    )
                } else {
                    value
                };
                let hi = self.constant(I64, 0);
                self.set_lane(reg, 0, lo);
                self.set_lane(reg, 1, hi);
            }
            Ok(())
        } else {
            xmm(src).context("missing XMM source")?;
            let place = match dst {
                Operand::Register { .. } => Place::Reg(register(dst)?),
                _ => self.place(dst)?,
            };
            ensure!(place.ty() == ty, "invalid scalar transfer width");
            self.write_place(place, value)
        }
    }
}
