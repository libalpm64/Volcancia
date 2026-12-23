//! VEX/EVEX integer lanes. Snapshot all sources before defining a
//! destination. The first qword validates the whole memory transaction.
use super::*;
use crate::ir::SimdLane;

fn vector(op: Operand) -> Option<(u8, u8)> {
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
    fn wide_write(&mut self, op: Operand, values: &[Value], aligned: bool) -> Result<()> {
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
                        range: if k == 0 {
                            span(n)
                        } else {
                            RangeTag::ProgramVisible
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
                self.wide_write(dst, &result, false)
            };
        }
        if matches!(name, "vmovq" | "vmovd") {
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
        let aligned = matches!(name, "vmovdqa" | "vmovdqa64");
        let out = match (name, args) {
            ("vmovdqu" | "vmovdqa" | "vmovdqu8" | "vmovdqu64" | "vmovdqa64", [src]) => {
                self.wide_read(*src, aligned)?
            }
            ("vbroadcastf64x2", [src]) => self.wide_read(*src, false)?.repeat(n / 2),
            ("vextracti32x4" | "vextracti64x4", [src]) => {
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
                let right = self.wide_read(*b, false)?;
                ensure!(
                    left.len() == n && right.len() == n,
                    "invalid vector input widths"
                );
                let mut out = Vec::with_capacity(n);
                for k in 0..n {
                    let (x, y) = (left[k], right[k]);
                    let v = match name {
                        "vpxor" | "vpxorq" => self.binary(I64, Binary::Xor, x, y),
                        "vpand" => self.binary(I64, Binary::And, x, y),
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
        self.wide_write(dst, &out, aligned)
    }
}
