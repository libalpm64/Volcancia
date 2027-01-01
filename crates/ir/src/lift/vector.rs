//! Bit-preserving legacy SSE transfers. No host vector state is accessed.
use anyhow::{Context, Result, ensure};

#[path = "binary_rules.rs"]
mod rules;
use rules::{Element, Rule, binary_rule};

#[path = "vector_math.rs"]
mod math;
#[path = "wide.rs"]
mod wide;
use super::{Builder, Place, Register, register};
use crate::ir::{Binary, Location::Vector, Op, RangeTag, ScalarFloat, SimdLane, Type, Value};
use crate::x64::Operand;
use Type::{I32, I64};

fn xmm(op: Operand) -> Option<u8> {
    let (reg, lanes) = wide::vector(op)?;
    (lanes == 2 && reg < 16).then_some(reg)
}

fn low_xmm(reg: u8, ty: Type) -> Register {
    Register {
        loc: Vector { reg, lane: 0 },
        ty,
        offset: 0,
    }
}

fn unary_float(kind: ScalarFloat) -> bool {
    use ScalarFloat::*;
    matches!(
        kind,
        Convert
            | FromSigned
            | ToSignedNearest
            | ToSignedTruncate
            | Round(_)
            | Sqrt
            | ReciprocalEstimate
            | ReciprocalSqrtEstimate
    )
}
impl Builder {
    // Legacy and VEX scalar inputs use the low part of XMM or a typed memory
    // operand. The caller decides which upper lanes to merge or clear.
    fn scalar_input(&mut self, src: Operand, ty: Type) -> Result<Value> {
        if let Some(reg) = xmm(src) {
            Ok(self.get(low_xmm(reg, ty)))
        } else {
            self.source(src, ty)
        }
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
        self.set_pair(reg, if left { [hi, lo] } else { [lo, hi] });
        Ok(())
    }

    fn set_lane(&mut self, reg: u8, lane: u8, value: Value) {
        let loc = Vector { reg, lane };
        self.outputs.insert(loc);
        self.state.insert(loc, value);
    }

    fn set_pair(&mut self, reg: u8, [lo, hi]: [Value; 2]) {
        self.set_lane(reg, 0, lo);
        self.set_lane(reg, 1, hi);
    }

    fn simd(&mut self, kind: SimdLane, high: bool, inputs: [Value; 4]) -> Value {
        self.emit(I64, Op::SimdLane { kind, high, inputs })
    }

    fn scalar_result(&mut self, reg: u8, ty: Type, value: Value) {
        let result = if ty == I32 {
            let base = self.read(Vector { reg, lane: 0 });
            self.insert(I64, base, value, 0)
        } else {
            value
        };
        self.set_lane(reg, 0, result);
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

    // Full-width elements already are qwords. Avoid redundant SSA slices
    // and inserts in both the legacy and wide instruction paths.
    fn element(&mut self, ty: Type, source: Value, index: u8) -> Value {
        if ty == I64 {
            source
        } else {
            self.extract(ty, source, index * ty.bits())
        }
    }

    /// Assemble one 64-bit half using typed SSA slices, low element first.
    fn assemble(&mut self, ty: Type, mut element: impl FnMut(&mut Self, u8) -> Value) -> Value {
        if ty == I64 {
            return element(self, 0);
        }
        let mut base = self.constant(I64, 0);
        for i in 0..64 / ty.bits() {
            let part = element(self, i);
            base = self.insert(I64, base, part, i * ty.bits());
        }
        base
    }

    fn binary_word(
        &mut self,
        ty: Type,
        lhs: Value,
        rhs: Value,
        mut emit: impl FnMut(&mut Self, Value, Value) -> Value,
    ) -> Value {
        self.assemble(ty, |b, i| {
            let [x, y] = [lhs, rhs].map(|v| b.element(ty, v, i));
            emit(b, x, y)
        })
    }

    fn shift_word(&mut self, ty: Type, kind: Binary, lhs: Value, count: Value) -> Value {
        self.assemble(ty, |b, i| {
            let x = b.element(ty, lhs, i);
            b.binary(ty, kind, x, count)
        })
    }

    fn packed_word(&mut self, rule: Rule, l: Value, r: Value) -> Result<Value> {
        Ok(match rule {
            Rule::Expression(ty, emit) => self.binary_word(ty, l, r, emit),
            Rule::Shift(ty, op) => self.shift_word(ty, op, l, r),
            Rule::Elements(ty, op) => self.element_word(ty, op, l, r),
            Rule::SumGaps => {
                let mut sum = self.constant(I64, 0);
                for i in 0..8 {
                    let [x, y] = [l, r].map(|source| self.extract(Type::I8, source, i * 8));
                    let condition = self.binary(Type::I1, Binary::Ult, x, y);
                    let yes = self.binary(Type::I8, Binary::Sub, y, x);
                    let no = self.binary(Type::I8, Binary::Sub, x, y);
                    let source = self.select(Type::I8, condition, yes, no);
                    let term = self.extend(I64, source, false);
                    sum = self.binary(I64, Binary::Add, sum, term);
                }
                sum
            }
            Rule::Dot(ty) => self.dot_word(ty, l, r),
            Rule::MulDwords(signed) => {
                let [a, b] = if signed {
                    [l, r].map(|v| {
                        let x = self.extract(I32, v, 0);
                        self.extend(I64, x, true)
                    })
                } else {
                    let mask = self.constant(I64, u64::from(u32::MAX));
                    [l, r].map(|v| self.binary(I64, Binary::And, v, mask))
                };
                self.binary(I64, Binary::Mul, a, b)
            }
            _ => anyhow::bail!("expected packed arithmetic"),
        })
    }

    pub(super) fn packed_integer(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        let rule = binary_rule(name).context("missing packed integer rule")?;
        let immediate = match src {
            Operand::Immediate {
                raw,
                encoded_bits: 8,
                ..
            } => Some(raw),
            _ => None,
        };
        let reg = xmm(dst).with_context(|| match rule {
            Rule::Shift(I64, _) if immediate.is_some() => "expected XMM shift destination",
            Rule::Elements(_, Element::Equal | Element::Greater) => {
                "expected packed comparison destination"
            }
            Rule::Shift(..) => "expected packed integer destination",
            _ if crate::simd_rules::lifting(name) == crate::simd_rules::Lift::Integer => {
                "expected packed integer destination"
            }
            _ => "expected XMM destination",
        })?;
        let rhs = if let Rule::Shift(ty, _) = rule {
            let count = if let Some(raw) = immediate {
                self.constant(ty, raw)
            } else {
                // All lanes use the full low qword, including counts >255.
                let low = self.packed_source(src, 16)?[0];
                if ty == I64 {
                    low
                } else {
                    let limit = self.constant(I64, u64::from(ty.bits()));
                    let condition = self.binary(Type::I1, Binary::Ult, low, limit);
                    let source = self.select(I64, condition, low, limit);
                    self.extract(ty, source, 0)
                }
            };
            [count; 2]
        } else {
            self.packed_source(src, 16)?
        };
        for lane in [0, 1] {
            let lhs = self.read(Vector { reg, lane });
            let right = rhs[usize::from(lane)];
            let result = self.packed_word(rule, lhs, right)?;
            self.set_lane(reg, lane, result);
        }
        Ok(())
    }

    // Each output qword consumes one nibble of the shuffle control.
    // Select dwords within the current 128-bit pair, never across pairs.
    fn shuffle_word(&mut self, pair: [Value; 2], control: u8) -> Value {
        self.assemble(I32, |b, i| {
            let pick = (control >> (2 * i)) & 3;
            b.extract(I32, pair[usize::from(pick / 2)], (pick % 2) * 32)
        })
    }

    pub(super) fn shuffle_packed(
        &mut self,
        name: &str,
        dst: Operand,
        src: Operand,
        control: u64,
    ) -> Result<()> {
        let rule = binary_rule(name);
        if matches!(rule, Some(Rule::ShuffleBytes)) {
            return self.shuffle_bytes(dst, src);
        }
        let unary = matches!(rule, Some(Rule::ShuffleDwords(false)));
        let reg = xmm(dst).context(if unary {
            "expected PSHUFD destination"
        } else {
            "expected shuffle destination"
        })?;
        let rhs = self.packed_source(src, 16)?;
        let lhs = if unary {
            rhs
        } else {
            [0, 1].map(|lane| self.read(Vector { reg, lane }))
        };
        let (lo, hi) = match rule {
            Some(Rule::ShuffleDwords(_)) => (
                self.shuffle_word(lhs, control as u8),
                self.shuffle_word(rhs, (control >> 4) as u8),
            ),
            Some(Rule::MoveHigh) => (rhs[1], lhs[1]),
            Some(Rule::Unpack(I64, false)) => (lhs[0], rhs[0]),
            Some(Rule::ShuffleDoubles) => (
                lhs[(control & 1) as usize],
                rhs[((control >> 1) & 1) as usize],
            ),
            Some(Rule::ShuffleWords(side)) => {
                let mut parts = rhs;
                parts[side] = self.assemble(Type::I16, |b, i| {
                    let index = ((control >> (2 * i)) & 3) as u8;
                    b.extract(Type::I16, rhs[side], 16 * index)
                });
                (parts[0], parts[1])
            }
            _ => anyhow::bail!("missing shuffle rule"),
        };
        self.set_pair(reg, [lo, hi]);
        Ok(())
    }

    pub(super) fn implicit_string_index(
        &mut self,
        left: Operand,
        right: Operand,
        control: u8,
    ) -> Result<()> {
        use crate::ir::Location::*;
        let reg = xmm(left).context("expected implicit string source")?;
        let [a, b] = [0, 1].map(|lane| self.read(Vector { reg, lane }));
        let [c, d] = self.packed_source(right, 1)?;
        let source = self.simd(SimdLane::ImplicitStringIndex(control), false, [a, b, c, d]);
        for (flag, bit) in super::STATUS_BYTE.into_iter().chain([(Of, 11)]) {
            self.flag_bit(flag, source, 32 + bit);
        }
        let index = self.extract(I32, source, 0);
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
                let part = self.extract(Type::I1, source, bits * (i + 1) - 1);
                base = self.insert(I32, base, part, (64 / bits) * lane + i);
            }
        }
        self.write(dst, base)
    }

    fn unpack_word(&mut self, ty: Type, lhs: Value, rhs: Value, lane: u8) -> Value {
        if ty == I64 {
            return [lhs, rhs][usize::from(lane)];
        }
        self.assemble(ty, |b, i| {
            let source = if i % 2 == 0 { lhs } else { rhs };
            b.extract(ty, source, 32 * lane + (i / 2) * ty.bits())
        })
    }

    pub(super) fn unpack(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        let Some(Rule::Unpack(ty, high)) = binary_rule(name) else {
            anyhow::bail!("missing unpack rule")
        };
        let reg = xmm(dst).context("expected unpack destination")?;
        let rhs = self.packed_source(src, 16)?[usize::from(high)];
        let lhs = self.read(Vector {
            reg,
            lane: u8::from(high),
        });
        for lane in [0, 1] {
            let result = self.unpack_word(ty, lhs, rhs, lane);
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
                self.extract(Type::I16, source, 0)
            }
            Operand::Memory { bits: 16, .. } => self.source(src, Type::I16)?,
            _ => anyhow::bail!("invalid pinsrw source"),
        };
        let value = self.insert(I64, base, part, (index as u8 & 3) * 16);
        self.set_lane(reg, lane, value);
        Ok(())
    }

    pub(super) fn packed(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        let streaming = matches!(name, "movntps" | "movntpd" | "movntdq");
        let rule = binary_rule(name);
        let arithmetic = matches!(name, "pxor" | "xorps" | "xorpd" | "paddq" | "paddd");
        ensure!(
            !arithmetic || matches!(rule, Some(Rule::Expression(..) | Rule::AddDwords)),
            "missing packed arithmetic rule"
        );
        let alignment = if streaming || arithmetic || matches!(name, "movdqa" | "movaps" | "movapd")
        {
            16
        } else {
            1
        };
        let [lo, hi] = self.packed_source(src, alignment)?;
        if let Some(reg) = xmm(dst) {
            for (lane, mut value) in [(0, lo), (1, hi)] {
                if matches!(rule, Some(Rule::AddDwords)) {
                    let old = self.read(Vector { reg, lane });
                    let mut part = |offset| {
                        let a = self.extract(I32, old, offset);
                        let b = self.extract(I32, value, offset);
                        let sum = self.binary(I32, Binary::Add, a, b);
                        self.extend(I64, sum, false)
                    };
                    let (bottom, top) = (part(0), part(32));
                    let shift = self.constant(I64, 32);
                    let top = self.binary(I64, Binary::Shl, top, shift);
                    value = self.binary(I64, Binary::Or, bottom, top);
                } else if let Some(Rule::Expression(ty, emit)) = rule {
                    let old = self.read(Vector { reg, lane });
                    value = self.binary_word(ty, old, value, emit);
                }
                self.set_lane(reg, lane, value);
            }
        } else {
            ensure!(
                !arithmetic && xmm(src).is_some(),
                "invalid packed destination"
            );
            let addresses = self.vector_address(dst)?;
            self.vector_store(&[lo, hi], alignment, streaming, |_, k| addresses[k]);
        }
        Ok(())
    }

    pub(super) fn duplicate_low(&mut self, dst: Operand, src: Operand) -> Result<()> {
        let dst = xmm(dst).context("expected XMM destination")?;
        // One read, including the aliasing case MOVDDUP xmm0,xmm0.
        let value = self.scalar_input(src, I64)?;
        self.set_pair(dst, [value, value]);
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
        let word = self.extract(Type::I16, source, ((index & 3) * 16) as u8);
        if let Operand::Memory { bits: 16, .. } = dst {
            let place = self.place(dst)?;
            return self.write_place(place, word);
        }
        let dst = register(dst)?;
        ensure!(dst.ty == I32, "expected PEXTRW dword destination");
        let value = self.extend(I32, word, false);
        self.write(dst, value)
    }

    fn blend_singles(&mut self, left: Value, right: Value, mask: Value) -> Value {
        self.assemble(I32, |b, i| {
            let condition = b.extract(Type::I1, mask, i * 32 + 31);
            let [yes, no] = [right, left].map(|source| b.extract(I32, source, i * 32));
            b.select(I32, condition, yes, no)
        })
    }

    // Packed double conversions and dword extension consume one qword
    // of input per output XMM, regardless of the enclosing vector width.
    fn widen_dwords(&mut self, name: &str, source: Value) -> Result<[Value; 2]> {
        let rule = binary_rule(name);
        let mut part = |offset| -> Result<Value> {
            let x = self.extract(I32, source, offset);
            Ok(match (name, rule) {
                ("cvtdq2pd" | "vcvtdq2pd", _) => self.float(I64, ScalarFloat::FromSigned, x, x),
                ("cvtps2pd" | "vcvtps2pd", _) => self.float(I64, ScalarFloat::Convert, x, x),
                (_, Some(Rule::Widen(I32, I64, signed))) => self.extend(I64, x, signed),
                _ => anyhow::bail!("missing conversion rule"),
            })
        };
        Ok([part(0)?, part(32)?])
    }

    fn narrow_doubles(&mut self, name: &str, words: [Value; 2]) -> [Value; 2] {
        use crate::ir::ScalarFloat::*;
        let kind = match name {
            "cvtpd2dq" | "vcvtpd2dq" => ToSignedNearest,
            "cvttpd2dq" | "vcvttpd2dq" => ToSignedTruncate,
            "cvtpd2ps" => Convert,
            _ => unreachable!("unclassified double conversion"),
        };
        let low = self.assemble(I32, |b, i| {
            let x = words[usize::from(i)];
            b.float(I32, kind, x, x)
        });
        [low, self.constant(I64, 0)]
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
                self.extract(I32, source, ((predicate >> 6) & 1) as u8 * 32)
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
                        b.extract(I32, lhs[usize::from(lane)], i * 32)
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
            let left = self.element(ty, lhs[0], 0);
            let right = self.scalar_input(src, ty)?;
            let part = self.float(ty, Mask((predicate & 7) as u8), left, right);
            let result = if ty == I64 {
                part
            } else {
                self.insert(I64, lhs[0], part, 0)
            };
            self.set_lane(reg, 0, result);
            return Ok(());
        }
        if matches!(name, "cvtps2pd" | "cvtdq2pd") {
            // m64, even though the result occupies both XMM halves.
            let source = self.scalar_input(src, I64)?;
            let pair = self.widen_dwords(name, source)?;
            self.set_pair(reg, pair);
            return Ok(());
        }
        let rhs = self.packed_source(src, 16)?;
        if matches!(name, "cvttpd2dq" | "cvtpd2dq" | "cvtpd2ps") {
            let pair = self.narrow_doubles(name, rhs);
            self.set_pair(reg, pair);
            return Ok(());
        }
        let rule = binary_rule(name);
        for lane in [0, 1] {
            let parts = if lane == 0 { lhs } else { rhs };
            let l = lhs[usize::from(lane)];
            let r = rhs[usize::from(lane)];
            let value = match name {
                "blendvps" => {
                    // XMM0 is implicit. Each output depends only on the
                    // matching half, even when the destination is XMM0.
                    let mask = self.read(Vector { reg: 0, lane });
                    self.blend_singles(l, r, mask)
                }
                "blendps" | "blendpd" | "pblendw" => {
                    let Some(Rule::Blend(element)) = rule else {
                        anyhow::bail!("missing blend rule")
                    };
                    let width = element.bits();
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
                    b.extract(I32, r, if name == "movshdup" { 32 } else { 0 })
                }),
                "pmaddwd" | "pmullw" | "psubusw" | "pminub" | "pmaxub" => {
                    self.packed_word(rule.context("missing lane rule")?, l, r)?
                }
                "packssdw" | "packsswb" | "packusdw" | "packuswb" => {
                    let Some(Rule::Pack(wide, narrow, signed)) = rule else {
                        anyhow::bail!("missing pack rule");
                    };
                    let bits = wide.bits();
                    let count = 64 / bits;
                    self.assemble(narrow, |b, i| {
                        let x = b.extract(wide, parts[usize::from(i / count)], (i % count) * bits);
                        // Keep PACKUSWB's sign-bit test and unsigned upper clamp.
                        if !signed && narrow == Type::I8 {
                            let neg = b.extract(Type::I1, x, 15);
                            let max = b.constant(wide, 255);
                            let high = b.binary(Type::I1, Binary::Ult, max, x);
                            let zero = b.constant(wide, 0);
                            let clamp = b.select(wide, high, max, x);
                            let value = b.select(wide, neg, zero, clamp);
                            return b.extract(narrow, value, 0);
                        }
                        let sign = 1u64 << (bits - 1);
                        let limit = 1u64 << (narrow.bits() - 1);
                        let low = if signed { sign - limit } else { sign };
                        let min = b.constant(wide, low);
                        let max = b.constant(wide, low + 2 * limit - 1);
                        let sign = b.constant(wide, sign);
                        let biased = b.binary(wide, Binary::Xor, x, sign);
                        let below = b.binary(Type::I1, Binary::Ult, biased, min);
                        let above = b.binary(Type::I1, Binary::Ult, max, biased);
                        let floor = b.select(wide, below, min, biased);
                        let word = b.select(wide, above, max, floor);
                        b.extract(narrow, word, 0)
                    })
                }
                "haddpd" | "hsubpd" => self.float(
                    I64,
                    if name == "hsubpd" { Sub } else { Add },
                    parts[0],
                    parts[1],
                ),
                "phaddd" | "phsubd" | "haddps" | "hsubps" => {
                    let op = match (name, rule) {
                        ("haddps" | "hsubps", _) => None,
                        (_, Some(Rule::Horizontal(kind))) => Some(kind),
                        _ => anyhow::bail!("missing horizontal rule"),
                    };
                    self.assemble(I32, |b, i| {
                        let source = parts[usize::from(i)];
                        let [x, y] = [0, 32].map(|offset| b.extract(I32, source, offset));
                        match op {
                            Some(kind) => b.binary(I32, kind, x, y),
                            None => b.float(I32, if name == "hsubps" { Sub } else { Add }, x, y),
                        }
                    })
                }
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
                        "addsubpd" if lane == 1 => Add,
                        "addsubpd" | "addsubps" => Sub,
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
                    self.assemble(ty, |b, i| {
                        let right = b.element(ty, r, i);
                        let left = if unary_float(kind) {
                            right
                        } else {
                            b.element(ty, l, i)
                        };
                        let op = if name == "addsubps" && i == 1 {
                            Add
                        } else {
                            kind
                        };
                        b.float(ty, op, left, right)
                    })
                }
            };
            self.set_lane(reg, lane, value);
        }
        Ok(())
    }

    pub(super) fn scalar_float(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        use crate::ir::{Location::*, ScalarFloat::*};
        let from_int = matches!(name, "cvtsi2ss" | "cvtsi2sd");
        let to_int = matches!(name, "cvttss2si" | "cvttsd2si" | "cvtss2si" | "cvtsd2si");
        let input = if from_int {
            super::width(src)?
        } else if name.ends_with("ss") || matches!(name, "cvtss2sd" | "cvttss2si" | "cvtss2si") {
            if name == "cvtsd2ss" { I64 } else { I32 }
        } else {
            I64
        };
        let rhs = self.scalar_input(src, input)?;
        if to_int {
            let d = register(dst)?;
            let kind = if name.starts_with("cvtt") {
                ToSignedTruncate
            } else {
                ToSignedNearest
            };
            let result = self.float(d.ty, kind, rhs, rhs);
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
        let lhs = if unary_float(kind) {
            rhs
        } else {
            self.get(low_xmm(reg, input))
        };
        if matches!(kind, Compare | QuietCompare) {
            let status = self.float(Type::I8, kind, lhs, rhs);
            for (flag, bit) in [(Cf, 0), (Pf, 2), (Zf, 6)] {
                self.flag_bit(flag, status, bit);
            }
            let zero = self.constant(Type::I1, 0);
            for flag in [Of, Af, Sf] {
                self.state.insert(flag, zero);
            }
        } else {
            let ty = if name.ends_with("ss") { I32 } else { I64 };
            let value = self.float(ty, kind, lhs, rhs);
            self.scalar_result(reg, ty, value);
        }
        Ok(())
    }

    pub(super) fn scalar_move(&mut self, name: &str, dst: Operand, src: Operand) -> Result<()> {
        let ty = if matches!(name, "movss" | "movd") {
            I32
        } else {
            I64
        };
        let value = self.scalar_input(src, ty)?;
        if let Some(reg) = xmm(dst) {
            if xmm(src).is_some() && matches!(name, "movss" | "movsd") {
                // Legacy scalar register copies preserve the other XMM bits.
                self.scalar_result(reg, ty, value);
            } else {
                let lo = if ty == I32 {
                    self.extend(I64, value, false)
                } else {
                    value
                };
                let hi = self.constant(I64, 0);
                self.set_pair(reg, [lo, hi]);
            }
            Ok(())
        } else {
            xmm(src).context("missing XMM source")?;
            let place = self.place(dst)?;
            ensure!(place.ty() == ty, "invalid scalar transfer width");
            self.write_place(place, value)
        }
    }
}
