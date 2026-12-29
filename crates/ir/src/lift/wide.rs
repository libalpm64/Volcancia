//! VEX/EVEX vector lanes. Snapshot all sources before defining a
//! destination. The first qword validates the whole memory transaction.
use super::*;
use crate::ir::{ScalarFloat, SimdLane};

pub(super) fn vector(op: Operand) -> Option<(u8, u8)> {
    let Operand::Register { name, bits } = op else {
        return None;
    };
    let prefix = match bits {
        128 => "xmm",
        256 => "ymm",
        512 => "zmm",
        _ => return None,
    };
    let reg = name.strip_prefix(prefix)?.parse::<u8>().ok()?;
    (reg < 32).then_some((reg, (bits / 64) as u8))
}
fn lanes(op: Operand) -> Result<u8> {
    if let Operand::Memory {
        bits: 128 | 256 | 512,
        ..
    } = op
    {
        let Operand::Memory { bits, .. } = op else {
            unreachable!()
        };
        return Ok((bits / 64) as u8);
    }
    Ok(vector(op).context("expected packed register")?.1)
}
fn span(n: u8) -> RangeTag {
    match n {
        2 => RangeTag::VectorStart,
        4 => RangeTag::Vector256Start,
        8 => RangeTag::Vector512Start,
        _ => unreachable!(),
    }
}
impl Builder {
    // VTESTPS reduces only the sign bit from each dword. The first
    // operand is read-only, even when it is a nonvolatile vector.
    fn test_signs(&mut self, dst: Operand, src: Operand) -> Result<()> {
        use crate::ir::Location::{Af, Cf, Of, Pf, Sf, Zf};
        let a = self.wide_read(dst, false)?;
        let b = self.wide_read(src, false)?;
        ensure!(a.len() == b.len(), "VTESTPS width mismatch");
        let signs = self.constant(I64, 0x8000000080000000);
        let zero = self.constant(I64, 0);
        for flag in [Zf, Cf] {
            let mut bits = zero;
            for (&source, &rhs) in a.iter().zip(&b) {
                let lhs = if flag == Cf {
                    self.emit(I64, Op::Not { source })
                } else {
                    source
                };
                let both = self.binary(I64, Binary::And, lhs, rhs);
                bits = self.binary(I64, Binary::Or, bits, both);
            }
            let sign = self.binary(I64, Binary::And, bits, signs);
            let clear = self.binary(Type::I1, Binary::Eq, sign, zero);
            self.state.insert(flag, clear);
        }
        let clear = self.constant(Type::I1, 0);
        for flag in [Af, Of, Pf, Sf] {
            self.state.insert(flag, clear);
        }
        Ok(())
    }

    fn packed_single_word(&mut self, kind: ScalarFloat, x: Value, y: Value) -> Value {
        self.assemble(I32, |b, lane| {
            let [lhs, rhs] = [x, y].map(|source| {
                b.emit(
                    I32,
                    Op::Extract {
                        source,
                        offset: lane * 32,
                    },
                )
            });
            b.emit(I32, Op::ScalarFloat { kind, lhs, rhs })
        })
    }

    fn qword_address(&mut self, base: Value, lane: u8) -> Value {
        if lane == 0 {
            return base;
        }
        let offset = self.constant(I64, u64::from(lane) * 8);
        self.binary(I64, Binary::Add, base, offset)
    }
    fn wide_read(&mut self, op: Operand, aligned: bool) -> Result<Vec<Value>> {
        let n = lanes(op)?;
        if let Some((reg, _)) = vector(op) {
            return Ok((0..n).map(|lane| self.read(Vector { reg, lane })).collect());
        }
        let base = self.address(op, true)?;
        Ok((0..n)
            .map(|lane| {
                let address = self.qword_address(base, lane);
                self.emit(
                    I64,
                    Op::Load {
                        address,
                        alignment: if aligned && lane == 0 { n * 8 } else { 1 },
                        range: if lane == 0 {
                            span(n)
                        } else {
                            RangeTag::ProgramVisible
                        },
                        forwarded_from: None,
                    },
                )
            })
            .collect())
    }
    fn wide_write(
        &mut self,
        op: Operand,
        values: &[Value],
        aligned: bool,
        streaming: bool,
    ) -> Result<()> {
        let n = lanes(op)?;
        ensure!(usize::from(n) == values.len(), "wrong vector result width");
        if let Some((reg, _)) = vector(op) {
            for (lane, &v) in values.iter().enumerate() {
                self.set_lane(reg, lane as u8, v);
            }
            if n < 8 {
                let zero = self.constant(I64, 0);
                for lane in n..8 {
                    self.set_lane(reg, lane, zero);
                }
            }
        } else {
            let base = self.address(op, true)?;
            for (k, &source) in values.iter().enumerate() {
                let address = self.qword_address(base, k as u8);
                self.emit(
                    I64,
                    Op::Store {
                        address,
                        source,
                        alignment: if aligned && k == 0 { n * 8 } else { 1 },
                        range: match (streaming, k, n) {
                            (true, 0, 2) => RangeTag::StreamingVectorStart,
                            (true, 0, 4) => RangeTag::StreamingVector256Start,
                            (true, 0, 8) => RangeTag::StreamingVector512Start,
                            (true, _, _) => RangeTag::Streaming,
                            (false, 0, _) => span(n),
                            _ => RangeTag::ProgramVisible,
                        },
                    },
                );
            }
        }
        Ok(())
    }
    pub(in crate::ir::lift) fn wide_instruction(
        &mut self,
        name: &str,
        ops: &[Operand],
        zeroing: bool,
    ) -> Result<()> {
        use anyhow::bail;
        let Some((&dst, rest)) = ops.split_first() else {
            bail!("empty vector instruction")
        };
        let (args, control) = match rest {
            [
                args @ ..,
                Operand::Immediate {
                    raw,
                    encoded_bits: 8,
                    ..
                },
            ] => (args, u8::try_from(*raw)?),
            _ => (rest, 0),
        };
        if let [src, Operand::Register { name: k, .. }] = args
            && k.starts_with('k')
        {
            ensure!(name == "vmovdqu8", "unsupported mask granularity");
            let id = k[1..].parse::<u8>()?;
            ensure!((1..8).contains(&id), "invalid vector mask");
            let mask = self.read(crate::ir::Location::Mask(id));
            let n = lanes(dst)?;
            ensure!(n == lanes(*src)?, "inconsistent masked move width");
            let store = matches!(dst, Operand::Memory { .. });
            let address = if store {
                Some(self.address(dst, true)?)
            } else if vector(*src).is_none() {
                Some(self.address(*src, true)?)
            } else {
                None
            };
            let zero = self.constant(I64, 0);
            let mut result = Vec::new();
            for lane in 0..n {
                let data = if let Some((reg, _)) = vector(*src) {
                    self.read(Vector { reg, lane })
                } else {
                    zero
                };
                let fallback = if !store && !zeroing {
                    self.read(Vector {
                        reg: vector(dst).context("masked target")?.0,
                        lane,
                    })
                } else {
                    zero
                };
                result.push(self.emit(
                    I64,
                    Op::MaskedBytes {
                        address,
                        data,
                        fallback,
                        mask,
                        lane,
                        store,
                    },
                ));
            }
            return if store {
                Ok(())
            } else {
                self.wide_write(dst, &result, false, false)
            };
        }
        if let ("vmovsh", [src]) = (name, args) {
            if let Some((reg, 2)) = vector(dst) {
                ensure!(
                    matches!(src, Operand::Memory { bits: 16, .. }),
                    "expected half load"
                );
                let value = self.source(*src, Type::I16)?;
                let low = self.emit(
                    I64,
                    Op::Extend {
                        source: value,
                        signed: false,
                    },
                );
                let zero = self.constant(I64, 0);
                self.set_lane(reg, 0, low);
                for lane in 1..8 {
                    self.set_lane(reg, lane, zero);
                }
                return Ok(());
            }
            ensure!(
                matches!(dst, Operand::Memory { bits: 16, .. }),
                "expected half store"
            );
            let (reg, 2) = vector(*src).context("expected XMM source")? else {
                bail!("invalid half source")
            };
            let source = self.read(Vector { reg, lane: 0 });
            let low = self.emit(Type::I16, Op::Extract { source, offset: 0 });
            let place = self.place(dst)?;
            return self.write_place(place, low);
        }
        if matches!(name, "vmovq" | "vmovd" | "vmovss") || (name == "vmovsd" && args.len() == 1) {
            let [src] = args else {
                bail!("invalid scalar transfer")
            };
            self.scalar_move(&name[1..], dst, *src)?;
            if let Some((reg, _)) = vector(dst) {
                let zero = self.constant(I64, 0);
                for lane in 2..8 {
                    self.set_lane(reg, lane, zero);
                }
            }
            return Ok(());
        }
        let n = usize::from(lanes(dst)?);
        let streaming = matches!(name, "vmovntps" | "vmovntdq");
        if streaming {
            ensure!(
                self.slot_effects
                    && matches!(dst, Operand::Memory { .. })
                    && matches!(args, [Operand::Register { .. }])
                    && !zeroing,
                "expected unmasked streaming memory slot"
            );
        }
        let aligned = streaming || matches!(name, "vmovdqa" | "vmovdqa64" | "vmovaps" | "vmovapd");
        let out = match (name, args) {
            (
                "vcmpsd" | "vroundsd" | "vaddsd" | "vsubsd" | "vmulsd" | "vdivsd" | "vmovsd"
                | "vfmadd132sd" | "vfmadd213sd" | "vfmadd231sd" | "vfmsub132sd" | "vfmsub213sd"
                | "vfmsub231sd" | "vfnmadd132sd" | "vfnmadd213sd" | "vfnmadd231sd",
                [a, b],
            ) => {
                let d = xmm(dst).context("expected scalar double destination")?;
                let s = xmm(*a).context("expected scalar double source")?;
                let rhs = if let Some(reg) = xmm(*b) {
                    self.read(Vector { reg, lane: 0 })
                } else {
                    self.source(*b, I64)?
                };
                // FMA3 merges the original destination's high qword.
                // Non-destructive arithmetic and MOVSD merge source one.
                let (low, keep) = if name == "vmovsd" {
                    (rhs, s)
                } else {
                    let lhs = self.read(Vector { reg: s, lane: 0 });
                    if name.starts_with("vf") {
                        let old = self.read(Vector { reg: d, lane: 0 });
                        let inputs = match name {
                            "vfmadd132sd" | "vfmsub132sd" | "vfnmadd132sd" => [old, rhs, lhs, lhs],
                            "vfmadd213sd" | "vfmsub213sd" | "vfnmadd213sd" => [lhs, old, rhs, rhs],
                            _ => [lhs, rhs, old, old],
                        };
                        let kind = match name {
                            "vfmsub132sd" | "vfmsub213sd" | "vfmsub231sd" => {
                                SimdLane::FusedSubDouble
                            }
                            "vfnmadd132sd" | "vfnmadd213sd" | "vfnmadd231sd" => {
                                SimdLane::FusedNegAddDouble
                            }
                            _ => SimdLane::FusedAddDouble,
                        };
                        (
                            self.emit(
                                I64,
                                Op::SimdLane {
                                    kind,
                                    high: false,
                                    inputs,
                                },
                            ),
                            d,
                        )
                    } else {
                        let kind = match name {
                            "vcmpsd" => ScalarFloat::Mask(control),
                            "vroundsd" => ScalarFloat::Round(control),
                            "vaddsd" => ScalarFloat::Add,
                            "vsubsd" => ScalarFloat::Sub,
                            "vmulsd" => ScalarFloat::Mul,
                            _ => ScalarFloat::Div,
                        };
                        (self.emit(I64, Op::ScalarFloat { kind, lhs, rhs }), s)
                    }
                };
                vec![low, self.read(Vector { reg: keep, lane: 1 })]
            }
            ("vmovlhps" | "vhaddpd" | "vfmadd132pd", [a, b]) => {
                let x = self.wide_read(*a, false)?;
                let y = self.wide_read(*b, false)?;
                ensure!(
                    n == 2 && x.len() == 2 && y.len() == 2,
                    "expected XMM inputs"
                );
                match name {
                    "vmovlhps" => vec![x[0], y[0]],
                    "vhaddpd" => [x, y]
                        .into_iter()
                        .map(|v| {
                            self.emit(
                                I64,
                                Op::ScalarFloat {
                                    kind: ScalarFloat::Add,
                                    lhs: v[0],
                                    rhs: v[1],
                                },
                            )
                        })
                        .collect(),
                    _ => {
                        let old = self.wide_read(dst, false)?;
                        (0..2)
                            .map(|k| {
                                self.emit(
                                    I64,
                                    Op::SimdLane {
                                        kind: SimdLane::FusedAddDouble,
                                        high: false,
                                        inputs: [old[k], y[k], x[k], x[k]],
                                    },
                                )
                            })
                            .collect()
                    }
                }
            }
            ("vcvttpd2dq" | "vcvtpd2dq", [src]) => {
                let rhs = self.wide_read(*src, false)?;
                ensure!(rhs.len() == 2 && n == 2, "expected XMM conversion");
                let lo = self.assemble(I32, |b, k| {
                    let x = rhs[usize::from(k)];
                    b.emit(
                        I32,
                        Op::ScalarFloat {
                            kind: if name == "vcvttpd2dq" {
                                ScalarFloat::ToSignedTruncate
                            } else {
                                ScalarFloat::ToSignedNearest
                            },
                            lhs: x,
                            rhs: x,
                        },
                    )
                });
                vec![lo, self.constant(I64, 0)]
            }
            ("vpshufd", [src]) | ("vshufps", [_, src]) => {
                // SHUFPS selects the first two dwords of each 128-bit lane
                // from source one and the last two from source two. PSHUFD
                // uses the same selection with a single source read.
                let left = if let [a, _] = args {
                    Some(self.wide_read(*a, false)?)
                } else {
                    None
                };
                let right = self.wide_read(*src, false)?;
                let left = left.as_ref().unwrap_or(&right);
                ensure!(
                    left.len() == n && right.len() == n,
                    "shuffle width mismatch"
                );
                (0..n)
                    .map(|k| {
                        let x = if k % 2 == 0 { left } else { &right };
                        self.assemble(I32, |b, lane| {
                            let pick =
                                usize::from(control >> ((k % 2) * 4 + usize::from(lane) * 2)) & 3;
                            b.emit(
                                I32,
                                Op::Extract {
                                    source: x[(k & !1) + pick / 2],
                                    offset: ((pick % 2) * 32) as u8,
                                },
                            )
                        })
                    })
                    .collect()
            }
            ("vpunpckldq" | "vunpcklpd" | "vaddpd" | "vmulpd", [a, b]) => {
                let x = self.wide_read(*a, false)?;
                let y = self.wide_read(*b, false)?;
                ensure!(x.len() == n && y.len() == n, "packed width mismatch");
                (0..n)
                    .map(|k| match name {
                        "vpunpckldq" => self.assemble(I32, |b, lane| {
                            let source = if lane == 0 { x[k & !1] } else { y[k & !1] };
                            b.emit(
                                I32,
                                Op::Extract {
                                    source,
                                    offset: ((k % 2) * 32) as u8,
                                },
                            )
                        }),
                        "vunpcklpd" => {
                            if k % 2 == 0 {
                                x[k]
                            } else {
                                y[k - 1]
                            }
                        }
                        _ => self.emit(
                            I64,
                            Op::ScalarFloat {
                                kind: if name == "vaddpd" {
                                    ScalarFloat::Add
                                } else {
                                    ScalarFloat::Mul
                                },
                                lhs: x[k],
                                rhs: y[k],
                            },
                        ),
                    })
                    .collect()
            }
            ("vcvtss2sd", [a, b]) => {
                // Source one contributes only bits 127:64. Read both inputs
                // before wide_write clears everything above the merged XMM.
                let reg = xmm(*a).context("expected XMM merge source")?;
                let value = if let Some(reg) = xmm(*b) {
                    let source = self.read(Vector { reg, lane: 0 });
                    self.emit(I32, Op::Extract { source, offset: 0 })
                } else {
                    ensure!(
                        matches!(b, Operand::Memory { bits: 32, .. }),
                        "expected single"
                    );
                    self.source(*b, I32)?
                };
                let low = self.emit(
                    I64,
                    Op::ScalarFloat {
                        kind: ScalarFloat::Convert,
                        lhs: value,
                        rhs: value,
                    },
                );
                vec![low, self.read(Vector { reg, lane: 1 })]
            }
            ("vcvtsi2ss" | "vcvtsd2ss", [a, b]) => {
                let [base, high]: [Value; 2] = self
                    .wide_read(*a, false)?
                    .try_into()
                    .ok()
                    .context("scalar merge source")?;
                let (kind, value) = if name == "vcvtsi2ss" {
                    (
                        ScalarFloat::FromSigned,
                        self.source(*b, crate::ir::lift::width(*b)?)?,
                    )
                } else {
                    let value = if let Some(reg) = xmm(*b) {
                        self.read(Vector { reg, lane: 0 })
                    } else {
                        self.source(*b, I64)?
                    };
                    (ScalarFloat::Convert, value)
                };
                let part = self.emit(
                    I32,
                    Op::ScalarFloat {
                        kind,
                        lhs: value,
                        rhs: value,
                    },
                );
                vec![
                    self.emit(
                        I64,
                        Op::Insert {
                            base,
                            part,
                            offset: 0,
                        },
                    ),
                    high,
                ]
            }
            ("vfmadd213ss" | "vfmadd231ss" | "vfmsub213ss", [a, b]) => {
                // FMA3 preserves the upper 96 bits of the old destination.
                // Use one fused operation, padding the unused float with zero.
                let d = xmm(dst).context("expected scalar FMA destination")?;
                let first = xmm(*a).context("expected scalar FMA source")?;
                let base = self.read(Vector { reg: d, lane: 0 });
                let lhs = self.read(Vector {
                    reg: first,
                    lane: 0,
                });
                let low = |builder: &mut Self, source| {
                    builder.emit(I32, Op::Extract { source, offset: 0 })
                };
                let old = low(self, base);
                let lhs = low(self, lhs);
                let rhs = if let Some(reg) = xmm(*b) {
                    let source = self.read(Vector { reg, lane: 0 });
                    low(self, source)
                } else {
                    self.source(*b, I32)?
                };
                let [x, y, z] = [lhs, old, rhs].map(|source| {
                    self.emit(
                        I64,
                        Op::Extend {
                            source,
                            signed: false,
                        },
                    )
                });
                let inputs = if name == "vfmadd231ss" {
                    [x, z, y, y]
                } else {
                    [x, y, z, z]
                };
                let kind = if name == "vfmsub213ss" {
                    SimdLane::FusedSubSingles
                } else {
                    SimdLane::FusedAddSingles
                };
                let fused = self.emit(
                    I64,
                    Op::SimdLane {
                        kind,
                        high: false,
                        inputs,
                    },
                );
                let part = low(self, fused);
                vec![
                    self.emit(
                        I64,
                        Op::Insert {
                            base,
                            part,
                            offset: 0,
                        },
                    ),
                    self.read(Vector { reg: d, lane: 1 }),
                ]
            }
            ("vmaxss" | "vmulss" | "vdivss" | "vaddss" | "vsubss", [a, b]) => {
                // The upper 96 bits come from the first source, even if
                // the destination aliases the second source.
                let [base, high]: [Value; 2] = self
                    .wide_read(*a, false)?
                    .try_into()
                    .ok()
                    .context("scalar XMM source")?;
                let lhs = self.emit(
                    I32,
                    Op::Extract {
                        source: base,
                        offset: 0,
                    },
                );
                let rhs = if let Some(reg) = xmm(*b) {
                    let source = self.read(Vector { reg, lane: 0 });
                    self.emit(I32, Op::Extract { source, offset: 0 })
                } else {
                    self.source(*b, I32)?
                };
                let kind = match name {
                    "vaddss" => ScalarFloat::Add,
                    "vsubss" => ScalarFloat::Sub,
                    "vmaxss" => ScalarFloat::Max,
                    "vmulss" => ScalarFloat::Mul,
                    _ => ScalarFloat::Div,
                };
                let part = self.emit(I32, Op::ScalarFloat { kind, lhs, rhs });
                vec![
                    self.emit(
                        I64,
                        Op::Insert {
                            base,
                            part,
                            offset: 0,
                        },
                    ),
                    high,
                ]
            }
            ("vtestps", [src]) => return self.test_signs(dst, *src),
            ("vblendvps", [a, b, mask]) => {
                let [a, b, mask] = [*a, *b, *mask].map(|op| self.wide_read(op, false));
                let (a, b, mask) = (a?, b?, mask?);
                ensure!(
                    [a.len(), b.len(), mask.len()] == [n; 3],
                    "invalid blend width"
                );
                (0..n)
                    .map(|k| {
                        self.assemble(I32, |builder, lane| {
                            let condition = builder.emit(
                                Type::I1,
                                Op::Extract {
                                    source: mask[k],
                                    offset: lane * 32 + 31,
                                },
                            );
                            let [yes, no] = [b[k], a[k]].map(|source| {
                                builder.emit(
                                    I32,
                                    Op::Extract {
                                        source,
                                        offset: lane * 32,
                                    },
                                )
                            });
                            builder.emit(I32, Op::Select { condition, yes, no })
                        })
                    })
                    .collect()
            }
            ("vpsllq" | "vpsrlq", [src]) => {
                let op = if name == "vpsllq" {
                    Binary::Shl
                } else {
                    Binary::LShr
                };
                let count = self.constant(I64, u64::from(control));
                self.wide_read(*src, false)?
                    .into_iter()
                    .map(|x| self.binary(I64, op, x, count))
                    .collect()
            }
            ("vpslld" | "vpsrad" | "vpsrld" | "vpsllw", [src]) => {
                let op = match name {
                    "vpsrad" => Binary::AShr,
                    "vpsrld" => Binary::LShr,
                    _ => Binary::Shl,
                };
                let ty = if name == "vpsllw" { Type::I16 } else { I32 };
                let count = self.constant(ty, u64::from(control));
                self.wide_read(*src, false)?
                    .into_iter()
                    .map(|source| {
                        self.assemble(ty, |b, lane| {
                            let value = b.emit(
                                ty,
                                Op::Extract {
                                    source,
                                    offset: lane * ty.bits(),
                                },
                            );
                            b.binary(ty, op, value, count)
                        })
                    })
                    .collect()
            }
            ("vroundps" | "vcvtdq2ps" | "vcvttps2dq", [src]) => {
                let kind = match name {
                    "vcvtdq2ps" => ScalarFloat::FromSigned,
                    "vcvttps2dq" => ScalarFloat::ToSignedTruncate,
                    _ => ScalarFloat::Round(if control & 4 != 0 { 0 } else { control & 3 }),
                };
                self.wide_read(*src, false)?
                    .into_iter()
                    .map(|word| self.packed_single_word(kind, word, word))
                    .collect()
            }
            (
                "vmovntps" | "vmovntdq" | "vmovups" | "vmovaps" | "vmovapd" | "vmovdqu" | "vmovdqa"
                | "vmovdqu8" | "vmovdqu64" | "vmovdqa64",
                [src],
            ) => self.wide_read(*src, aligned)?,
            (
                "vbroadcastss" | "vpbroadcastd",
                [src @ (Operand::Memory { bits: 32, .. } | Operand::Register { bits: 128, .. })],
            ) => {
                let low = if let Some((reg, 2)) = vector(*src) {
                    let source = self.read(Vector { reg, lane: 0 });
                    self.emit(I32, Op::Extract { source, offset: 0 })
                } else {
                    ensure!(
                        matches!(src, Operand::Memory { bits: 32, .. }),
                        "expected scalar broadcast"
                    );
                    self.source(*src, I32)?
                };
                vec![self.assemble(I32, |_, _| low); n]
            }
            (
                "vpbroadcastq",
                [src @ (Operand::Memory { bits: 64, .. } | Operand::Register { bits: 128, .. })],
            ) => {
                let word = if let Some((reg, 2)) = vector(*src) {
                    self.read(Vector { reg, lane: 0 })
                } else {
                    self.source(*src, I64)?
                };
                vec![word; n]
            }
            ("vpbroadcastd" | "vpbroadcastq", [src @ Operand::Register { .. }]) => {
                let word = if name == "vpbroadcastd" {
                    let low = self.source(*src, I32)?;
                    self.assemble(I32, |_, _| low)
                } else {
                    self.source(*src, I64)?
                };
                vec![word; n]
            }
            ("vcvtps2pd" | "vcvtdq2pd" | "vpmovsxdq" | "vpmovzxdq", [src]) => {
                ensure!(
                    name != "vcvtdq2pd" || matches!(n, 2 | 4),
                    "invalid VEX conversion width"
                );
                let input = if n == 2 {
                    vec![if let Some((reg, 2)) = vector(*src) {
                        self.read(Vector { reg, lane: 0 })
                    } else {
                        self.source(*src, I64)?
                    }]
                } else {
                    self.wide_read(*src, false)?
                };
                ensure!(input.len() * 2 == n, "invalid conversion source");
                let mut converted = Vec::with_capacity(n);
                for source in input {
                    for offset in [0, 32] {
                        let x = self.emit(I32, Op::Extract { source, offset });
                        let op = if matches!(name, "vcvtdq2pd" | "vcvtps2pd") {
                            Op::ScalarFloat {
                                kind: if name == "vcvtps2pd" {
                                    ScalarFloat::Convert
                                } else {
                                    ScalarFloat::FromSigned
                                },
                                lhs: x,
                                rhs: x,
                            }
                        } else {
                            Op::Extend {
                                source: x,
                                signed: name == "vpmovsxdq",
                            }
                        };
                        converted.push(self.emit(I64, op));
                    }
                }
                converted
            }
            ("vbroadcastf64x2", [src]) => self.wide_read(*src, false)?.repeat(n / 2),
            ("vextracti32x4" | "vextracti64x4" | "vextracti128", [src]) => {
                let v = self.wide_read(*src, false)?;
                ensure!(v.len() > n, "invalid extract");
                let start = usize::from(control) % (v.len() / n) * n;
                v[start..start + n].to_vec()
            }
            ("vinserti64x2", [a, b]) => {
                let mut v = self.wide_read(*a, false)?;
                let pair = self.wide_read(*b, false)?;
                ensure!(v.len() == n && pair.len() == 2, "invalid insert");
                let start = usize::from(control) % (n / 2) * 2;
                v[start..start + 2].copy_from_slice(&pair);
                v
            }
            ("vpslldq" | "vpsrldq", [src]) => {
                let v = self.wide_read(*src, false)?;
                let kind = if name == "vpslldq" {
                    SimdLane::ShiftLeft(control)
                } else {
                    SimdLane::ShiftRight(control)
                };
                let mut out = Vec::with_capacity(n);
                for pair in v.as_chunks::<2>().0 {
                    for high in [false, true] {
                        out.push(self.emit(
                            I64,
                            Op::SimdLane {
                                kind,
                                inputs: [pair[0], pair[1], pair[0], pair[1]],
                                high,
                            },
                        ));
                    }
                }
                out
            }
            (_, [a, b]) => {
                let left = self.wide_read(*a, false)?;
                let right = if matches!(
                    name,
                    "vfmadd132ps" | "vfmadd213ps" | "vfmadd231ps" | "vpaddd"
                ) && matches!(b, Operand::Memory { bits: 32, .. })
                {
                    let low = self.source(*b, I32)?;
                    vec![self.assemble(I32, |_, _| low); n]
                } else {
                    self.wide_read(*b, false)?
                };
                ensure!(
                    left.len() == n && right.len() == n,
                    "invalid vector input widths"
                );
                let mut out = Vec::with_capacity(n);
                for k in 0..n {
                    let (x, y) = (left[k], right[k]);
                    let v = match name {
                        "vpcmpeqb" => self.compare_word(x, y, Type::I8, false),
                        "vpcmpeqw" => self.compare_word(x, y, Type::I16, false),
                        "vpcmpeqq" => {
                            let source = self.binary(Type::I1, Binary::Eq, x, y);
                            self.emit(
                                I64,
                                Op::Extend {
                                    source,
                                    signed: true,
                                },
                            )
                        }
                        "vpxor" | "vpxorq" | "vpxord" | "vxorps" | "vxorpd" => {
                            self.binary(I64, Binary::Xor, x, y)
                        }
                        "vmaxph" => self.emit(
                            I64,
                            Op::SimdLane {
                                kind: SimdLane::MaxHalf,
                                high: false,
                                inputs: [x, y, x, y],
                            },
                        ),
                        "vfmadd132ps" | "vfmadd213ps" | "vfmadd231ps" | "vfmsub213ps"
                        | "vfmsub231ps" | "vfnmadd213ps" | "vfnmadd231ps" => {
                            let (reg, _) = vector(dst).context("FMA destination")?;
                            let old = self.read(Vector { reg, lane: k as u8 });
                            let inputs = match name {
                                "vfmadd132ps" => [old, y, x, x],
                                "vfmadd213ps" | "vfmsub213ps" | "vfnmadd213ps" => [x, old, y, y],
                                _ => [x, y, old, old],
                            };
                            self.emit(
                                I64,
                                Op::SimdLane {
                                    kind: match name {
                                        "vfmsub213ps" | "vfmsub231ps" => SimdLane::FusedSubSingles,
                                        "vfnmadd213ps" | "vfnmadd231ps" => {
                                            SimdLane::FusedNegAddSingles
                                        }
                                        _ => SimdLane::FusedAddSingles,
                                    },
                                    high: false,
                                    inputs,
                                },
                            )
                        }
                        "vpand" | "vandps" | "vandpd" => self.binary(I64, Binary::And, x, y),
                        "vandnpd" => {
                            let inverted = self.emit(I64, Op::Not { source: x });
                            self.binary(I64, Binary::And, inverted, y)
                        }
                        "vorps" | "vpor" | "vpord" | "vorpd" => self.binary(I64, Binary::Or, x, y),
                        "vpsubq" => self.binary(I64, Binary::Sub, x, y),
                        "vpsubd" => self.assemble(I32, |b, lane| {
                            let [a, c] = [x, y].map(|source| {
                                b.emit(
                                    I32,
                                    Op::Extract {
                                        source,
                                        offset: lane * 32,
                                    },
                                )
                            });
                            b.binary(I32, Binary::Sub, a, c)
                        }),
                        "vpaddq" => self.binary(I64, Binary::Add, x, y),
                        "vpmullq" => self.binary(I64, Binary::Mul, x, y),
                        "vpmuludq" => {
                            let low = self.constant(I64, u64::from(u32::MAX));
                            let x = self.binary(I64, Binary::And, x, low);
                            let y = self.binary(I64, Binary::And, y, low);
                            self.binary(I64, Binary::Mul, x, y)
                        }
                        "vmaxps" => self.packed_single_word(ScalarFloat::Max, x, y),
                        "vaddps" => self.packed_single_word(ScalarFloat::Add, x, y),
                        "vsubps" => self.packed_single_word(ScalarFloat::Sub, x, y),
                        "vmulps" => self.packed_single_word(ScalarFloat::Mul, x, y),
                        "vdivps" => self.packed_single_word(ScalarFloat::Div, x, y),
                        "vcmpps" => self.packed_single_word(ScalarFloat::Mask(control), x, y),
                        "vpternlogq" => {
                            let (reg, _) = vector(dst).context("ternary destination")?;
                            let old = self.read(Vector { reg, lane: k as u8 });
                            self.emit(
                                I64,
                                Op::SimdLane {
                                    kind: SimdLane::Ternary(control),
                                    high: false,
                                    inputs: [old, x, y, y],
                                },
                            )
                        }
                        "vshufi64x2" => {
                            ensure!(n == 4 || n == 8, "invalid shuffle width");
                            let shift = (k / 2) * if n == 4 { 1 } else { 2 };
                            let source = if k < n / 2 { &left } else { &right };
                            source[((usize::from(control) >> shift) % (n / 2)) * 2 + k % 2]
                        }
                        _ => {
                            let j = k & !1;
                            let kind = match name {
                                "vaesenc" => SimdLane::AesRound,
                                "vaesenclast" => SimdLane::AesLast,
                                "vpshufb" => SimdLane::ByteShuffle,
                                "vpclmulqdq" => SimdLane::Carryless(control),
                                "vpaddd" => SimdLane::AddDwords,
                                _ => bail!("unsupported SIMD operation"),
                            };
                            self.emit(
                                I64,
                                Op::SimdLane {
                                    kind,
                                    high: k % 2 != 0,
                                    inputs: [left[j], left[j + 1], right[j], right[j + 1]],
                                },
                            )
                        }
                    };
                    out.push(v);
                }
                out
            }
            _ => bail!("unsupported SIMD operands"),
        };
        self.wide_write(dst, &out, aligned, streaming)
    }
}
