//! VEX/EVEX vector lanes. Snapshot all sources before defining a
//! destination. The first qword validates the whole memory transaction.
use super::*;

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
        bits: bits @ (128 | 256 | 512),
        ..
    } = op
    {
        return Ok((bits / 64) as u8);
    }
    Ok(vector(op).context("expected packed register")?.1)
}
fn span(lane: usize, n: u8, streaming: bool) -> RangeTag {
    match (streaming, lane, n) {
        (true, 0, 2) => RangeTag::StreamingVectorStart,
        (true, 0, 4) => RangeTag::StreamingVector256Start,
        (true, 0, 8) => RangeTag::StreamingVector512Start,
        (false, 0, 2) => RangeTag::VectorStart,
        (false, 0, 4) => RangeTag::Vector256Start,
        (false, 0, 8) => RangeTag::Vector512Start,
        (_, 0, _) => unreachable!(),
        (true, _, _) => RangeTag::Streaming,
        _ => RangeTag::ProgramVisible,
    }
}
impl Builder {
    // Legacy stores compute both addresses up front. Wide transfers
    // interleave address calculations with stores.
    pub(super) fn vector_store(
        &mut self,
        values: &[Value],
        alignment: u8,
        streaming: bool,
        mut address_of: impl FnMut(&mut Self, usize) -> Value,
    ) {
        for (lane, &source) in values.iter().enumerate() {
            let address = address_of(self, lane);
            self.emit(
                I64,
                Op::Store {
                    address,
                    source,
                    alignment: if lane == 0 { alignment } else { 1 },
                    range: span(lane, values.len() as u8, streaming),
                },
            );
        }
    }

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

    // FMA3 encodes which operand is multiplied or added. The lane primitive
    // takes four inputs, so duplicate the addend in its unused last slot.
    // All reads and the scalar merge policy stay with the instruction.
    fn fused_word(&mut self, name: &str, old: Value, lhs: Value, rhs: Value) -> Value {
        use SimdLane::*;
        let order132 = [old, rhs, lhs, lhs];
        let order213 = [lhs, old, rhs, rhs];
        let order231 = [lhs, rhs, old, old];
        let (kind, inputs) = match name {
            "vfmadd132sd" | "vfmadd132pd" => (FusedAddDouble, order132),
            "vfmadd213sd" => (FusedAddDouble, order213),
            "vfmadd231sd" => (FusedAddDouble, order231),
            "vfmsub132sd" => (FusedSubDouble, order132),
            "vfmsub213sd" => (FusedSubDouble, order213),
            "vfmsub231sd" => (FusedSubDouble, order231),
            "vfnmadd132sd" => (FusedNegAddDouble, order132),
            "vfnmadd213sd" => (FusedNegAddDouble, order213),
            "vfnmadd231sd" => (FusedNegAddDouble, order231),
            "vfmadd132ps" => (FusedAddSingles, order132),
            "vfmadd213ps" | "vfmadd213ss" => (FusedAddSingles, order213),
            "vfmadd231ps" | "vfmadd231ss" => (FusedAddSingles, order231),
            "vfmsub213ps" | "vfmsub213ss" => (FusedSubSingles, order213),
            "vfmsub231ps" => (FusedSubSingles, order231),
            "vfnmadd213ps" => (FusedNegAddSingles, order213),
            "vfnmadd231ps" => (FusedNegAddSingles, order231),
            _ => unreachable!("unclassified FMA3 operation"),
        };
        self.simd(kind, false, inputs)
    }

    fn packed_single_word(&mut self, kind: ScalarFloat, x: Value, y: Value) -> Value {
        self.binary_word(I32, x, y, |b, a, c| b.float(I32, kind, a, c))
    }

    fn clear_above(&mut self, reg: u8, n: u8) {
        if n < 8 {
            let zero = self.constant(I64, 0);
            for lane in n..8 {
                self.set_lane(reg, lane, zero);
            }
        }
    }

    fn wide_scalar(&mut self, src: Operand, ty: Type) -> Result<Value> {
        if let Some((reg, 2)) = vector(src) {
            Ok(self.get(low_xmm(reg, ty)))
        } else {
            self.source(src, ty)
        }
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
                        range: span(usize::from(lane), n, false),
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
            self.clear_above(reg, n);
        } else {
            let base = self.address(op, true)?;
            let alignment = if aligned { n * 8 } else { 1 };
            self.vector_store(values, alignment, streaming, |b, k| {
                b.qword_address(base, k as u8)
            });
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
                let low = self.extend(I64, value, false);
                self.set_lane(reg, 0, low);
                self.clear_above(reg, 1);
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
            let low = self.extract(Type::I16, source, 0);
            let place = self.place(dst)?;
            return self.write_place(place, low);
        }
        if matches!(name, "vmovq" | "vmovd" | "vmovss") || (name == "vmovsd" && args.len() == 1) {
            let [src] = args else {
                bail!("invalid scalar transfer")
            };
            self.scalar_move(&name[1..], dst, *src)?;
            if let Some((reg, _)) = vector(dst) {
                self.clear_above(reg, 2);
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
                let rhs = self.scalar_input(*b, I64)?;
                // FMA3 merges the original destination's high qword.
                // Non-destructive arithmetic and MOVSD merge source one.
                let (low, keep) = if name == "vmovsd" {
                    (rhs, s)
                } else {
                    let lhs = self.read(Vector { reg: s, lane: 0 });
                    if name.starts_with("vf") {
                        let old = self.read(Vector { reg: d, lane: 0 });
                        (self.fused_word(name, old, lhs, rhs), d)
                    } else {
                        let kind = match name {
                            "vcmpsd" => ScalarFloat::Mask(control),
                            "vroundsd" => ScalarFloat::Round(control),
                            "vaddsd" => ScalarFloat::Add,
                            "vsubsd" => ScalarFloat::Sub,
                            "vmulsd" => ScalarFloat::Mul,
                            _ => ScalarFloat::Div,
                        };
                        (self.float(I64, kind, lhs, rhs), s)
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
                        .map(|v| self.float(I64, ScalarFloat::Add, v[0], v[1]))
                        .collect(),
                    _ => {
                        let old = self.wide_read(dst, false)?;
                        (0..2)
                            .map(|k| self.fused_word(name, old[k], x[k], y[k]))
                            .collect()
                    }
                }
            }
            ("vcvttpd2dq" | "vcvtpd2dq", [src]) => {
                let rhs = self.wide_read(*src, false)?;
                ensure!(rhs.len() == 2 && n == 2, "expected XMM conversion");
                self.narrow_doubles(name, [rhs[0], rhs[1]]).to_vec()
            }
            ("vpshufd", [src]) | ("vshufps", [_, src]) => {
                // SHUFPS selects the first two dwords of each 128-bit lane
                // from source one and the last two from source two. PSHUFD
                // uses the same selection with a single source read.
                let left = match (binary_rule(name), args) {
                    (Some(Rule::ShuffleDwords(true)), [a, _]) => Some(self.wide_read(*a, false)?),
                    (Some(Rule::ShuffleDwords(false)), [_]) => None,
                    _ => bail!("invalid shuffle rule"),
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
                        let pair = [x[k & !1], x[k | 1]];
                        self.shuffle_word(pair, control >> ((k % 2) * 4))
                    })
                    .collect()
            }
            ("vpunpckldq" | "vunpcklpd" | "vaddpd" | "vmulpd", [a, b]) => {
                let x = self.wide_read(*a, false)?;
                let y = self.wide_read(*b, false)?;
                ensure!(x.len() == n && y.len() == n, "packed width mismatch");
                if let Some(Rule::Unpack(ty, high)) = binary_rule(name) {
                    (0..n)
                        .map(|k| {
                            let j = (k & !1) + usize::from(high);
                            self.unpack_word(ty, x[j], y[j], (k % 2) as u8)
                        })
                        .collect()
                } else {
                    let kind = match name {
                        "vaddpd" => ScalarFloat::Add,
                        "vmulpd" => ScalarFloat::Mul,
                        _ => bail!("missing unpack rule"),
                    };
                    (0..n).map(|k| self.float(I64, kind, x[k], y[k])).collect()
                }
            }
            ("vcvtss2sd", [a, b]) => {
                // Source one contributes only bits 127:64. Read both inputs
                // before wide_write clears everything above the merged XMM.
                let reg = xmm(*a).context("expected XMM merge source")?;
                ensure!(
                    xmm(*b).is_some() || matches!(b, Operand::Memory { bits: 32, .. }),
                    "expected single"
                );
                let value = self.scalar_input(*b, I32)?;
                let low = self.float(I64, ScalarFloat::Convert, value, value);
                vec![low, self.read(Vector { reg, lane: 1 })]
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
                let old = self.extract(I32, base, 0);
                let lhs = self.extract(I32, lhs, 0);
                let rhs = self.scalar_input(*b, I32)?;
                let [lhs, old, rhs] = [lhs, old, rhs].map(|v| self.extend(I64, v, false));
                let fused = self.fused_word(name, old, lhs, rhs);
                let part = self.extract(I32, fused, 0);
                vec![
                    self.insert(I64, base, part, 0),
                    self.read(Vector { reg: d, lane: 1 }),
                ]
            }
            (
                "vmaxss" | "vmulss" | "vdivss" | "vaddss" | "vsubss" | "vcvtsi2ss" | "vcvtsd2ss",
                [a, b],
            ) => {
                // The upper 96 bits come from the first source, even if
                // the destination aliases the second source.
                use ScalarFloat::*;
                let kind = match name {
                    "vcvtsi2ss" => FromSigned,
                    "vcvtsd2ss" => Convert,
                    "vaddss" => Add,
                    "vsubss" => Sub,
                    "vmaxss" => Max,
                    "vmulss" => Mul,
                    _ => Div,
                };
                let message = if unary_float(kind) {
                    "scalar merge source"
                } else {
                    "scalar XMM source"
                };
                let [base, high]: [Value; 2] = self
                    .wide_read(*a, false)?
                    .try_into()
                    .ok()
                    .context(message)?;
                let lhs = match kind {
                    FromSigned => self.source(*b, crate::ir::lift::width(*b)?)?,
                    Convert => self.scalar_input(*b, I64)?,
                    _ => self.extract(I32, base, 0),
                };
                let rhs = if unary_float(kind) {
                    lhs
                } else {
                    self.scalar_input(*b, I32)?
                };
                let part = self.float(I32, kind, lhs, rhs);
                vec![self.insert(I64, base, part, 0), high]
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
                    .map(|k| self.blend_singles(a[k], b[k], mask[k]))
                    .collect()
            }
            ("vpsllq" | "vpsrlq" | "vpslld" | "vpsrad" | "vpsrld" | "vpsllw", [src]) => {
                let Some(Rule::Shift(ty, op)) = binary_rule(name) else {
                    bail!("invalid wide shift");
                };
                let count = self.constant(ty, u64::from(control));
                self.wide_read(*src, false)?
                    .into_iter()
                    .map(|x| self.shift_word(ty, op, x, count))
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
            )
            | ("vpbroadcastd", [src @ Operand::Register { .. }]) => {
                if matches!(src, Operand::Register { bits: 128, .. }) {
                    ensure!(vector(*src).is_some(), "expected scalar broadcast");
                }
                let low = self.wide_scalar(*src, I32)?;
                vec![self.assemble(I32, |_, _| low); n]
            }
            (
                "vpbroadcastq",
                [src @ (Operand::Memory { bits: 64, .. } | Operand::Register { .. })],
            ) => {
                vec![self.wide_scalar(*src, I64)?; n]
            }
            ("vcvtps2pd" | "vcvtdq2pd" | "vpmovsxdq" | "vpmovzxdq", [src]) => {
                ensure!(
                    name != "vcvtdq2pd" || matches!(n, 2 | 4),
                    "invalid VEX conversion width"
                );
                let input = if n == 2 {
                    vec![self.wide_scalar(*src, I64)?]
                } else {
                    self.wide_read(*src, false)?
                };
                ensure!(input.len() * 2 == n, "invalid conversion source");
                let mut converted = Vec::with_capacity(n);
                for source in input {
                    converted.extend(self.widen_dwords(name, source)?);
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
                for &[lo, hi] in v.as_chunks::<2>().0 {
                    for high in [false, true] {
                        out.push(self.simd(kind, high, [lo, hi, lo, hi]));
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
                // EVEX can enter this path directly. A legacy rule must
                // never authorize a three-operand form.
                let rule = if name.starts_with('v') {
                    binary_rule(name)
                } else {
                    None
                };
                let mut out = Vec::with_capacity(n);
                for k in 0..n {
                    let (x, y) = (left[k], right[k]);
                    if let Some(
                        op @ (Rule::Expression(..) | Rule::Elements(..) | Rule::MulDwords(_)),
                    ) = rule
                    {
                        out.push(self.packed_word(op, x, y)?);
                        continue;
                    }
                    let v = match name {
                        "vpxorq" | "vpxord" => self.binary(I64, Binary::Xor, x, y),
                        "vmaxph" => self.simd(SimdLane::MaxHalf, false, [x, y, x, y]),
                        "vfmadd132ps" | "vfmadd213ps" | "vfmadd231ps" | "vfmsub213ps"
                        | "vfmsub231ps" | "vfnmadd213ps" | "vfnmadd231ps" => {
                            let (reg, _) = vector(dst).context("FMA destination")?;
                            let old = self.read(Vector { reg, lane: k as u8 });
                            self.fused_word(name, old, x, y)
                        }
                        "vpord" => self.binary(I64, Binary::Or, x, y),
                        "vpmullq" => self.binary(I64, Binary::Mul, x, y),
                        "vmaxps" => self.packed_single_word(ScalarFloat::Max, x, y),
                        "vaddps" => self.packed_single_word(ScalarFloat::Add, x, y),
                        "vsubps" => self.packed_single_word(ScalarFloat::Sub, x, y),
                        "vmulps" => self.packed_single_word(ScalarFloat::Mul, x, y),
                        "vdivps" => self.packed_single_word(ScalarFloat::Div, x, y),
                        "vcmpps" => self.packed_single_word(ScalarFloat::Mask(control), x, y),
                        "vpternlogq" => {
                            let (reg, _) = vector(dst).context("ternary destination")?;
                            let old = self.read(Vector { reg, lane: k as u8 });
                            self.simd(SimdLane::Ternary(control), false, [old, x, y, y])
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
                                _ if matches!(rule, Some(Rule::ShuffleBytes)) => {
                                    SimdLane::ByteShuffle
                                }
                                "vpclmulqdq" => SimdLane::Carryless(control),
                                _ if matches!(rule, Some(Rule::AddDwords)) => SimdLane::AddDwords,
                                _ => bail!("unsupported SIMD operation"),
                            };
                            self.simd(
                                kind,
                                k % 2 != 0,
                                [left[j], left[j + 1], right[j], right[j + 1]],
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
