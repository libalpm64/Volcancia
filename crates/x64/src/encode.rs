//! Encoder for the selected AMD64 forms. No source bytes are inputs.
//! Relative operands already contain a layout-specific displacement.
use super::{ALU, CMOV, Decoded, GPR32, GPR64, JCC, Operand, SET, XMM, integer_view};
use Operand::*;
use anyhow::{Context, Result, bail, ensure};

#[derive(Default)]
struct Encoding {
    prefix: Vec<u8>,
    rex: u8,
    force_rex: bool,
    wide_disp: bool,
    high_byte: bool,
    body: Vec<u8>,
    displacement: Option<usize>,
}

pub struct Encoded {
    pub bytes: Vec<u8>,
    /// Offset of the PC-relative field, including prefixes.
    pub field: Option<usize>,
}

fn index(names: &[&str], name: &str) -> Result<u8> {
    Ok(names
        .iter()
        .position(|&n| n == name)
        .context("unknown register or opcode")? as u8)
}

fn width(op: Operand) -> u16 {
    match op {
        Register { bits, .. } | Memory { bits, .. } => bits,
        _ => 0,
    }
}

impl Encoding {
    fn size(&mut self, bits: u16) -> Result<u8> {
        match bits {
            8 => return Ok(0),
            16 => self.prefix.push(0x66),
            32 => (),
            64 => self.rex |= 8,
            _ => bail!("invalid integer width {bits}"),
        }
        Ok(1)
    }

    fn reg(&mut self, op: Operand, rex: u8) -> Result<u8> {
        let Register { name, bits } = op else {
            bail!("expected a register")
        };
        let number = if bits == 128 {
            index(&XMM, name)?
        } else {
            let (n, offset) = integer_view(name, bits).context("bad register view")?;
            self.force_rex |= bits == 8 && (4..8).contains(&n);
            self.high_byte |= offset == 8;
            n as u8 + if offset == 8 { 4 } else { 0 }
        };
        if number >= 8 {
            self.rex |= rex;
        }
        Ok(number & 7)
    }

    fn imm(&mut self, op: Operand) -> Result<()> {
        let Immediate {
            raw,
            encoded_bits: bits,
            ..
        } = op
        else {
            bail!("expected immediate")
        };
        ensure!(
            matches!(bits, 8 | 16 | 32 | 64) && (bits == 64 || raw < (1u64 << bits)),
            "immediate out of range"
        );
        self.body
            .extend(&raw.to_le_bytes()[..usize::from(bits / 8)]);
        Ok(())
    }

    fn rm(&mut self, field: u8, op: Operand) -> Result<()> {
        let reg = field << 3;
        if matches!(op, Register { .. }) {
            let n = self.reg(op, 1)?;
            self.body.push(0xc0 | reg | n);
            return Ok(());
        }
        let Memory {
            address_bits,
            base,
            index: ix,
            scale,
            displacement: d,
            ..
        } = op
        else {
            bail!("expected register or memory")
        };
        if matches!(base, Some("rip" | "eip")) {
            ensure!(ix.is_none(), "indexed PC-relative address");
            self.body.push(reg | 5);
            self.displacement = Some(self.body.len());
            self.body.extend(d.to_le_bytes());
            return Ok(());
        }
        let regs = match address_bits {
            32 => &GPR32,
            64 => &GPR64,
            _ => bail!("invalid address size"),
        };
        let b = base.map(|name| index(regs, name)).transpose()?;
        let i = ix.map(|name| index(regs, name)).transpose()?;
        ensure!(
            i != Some(4) && matches!(scale, 1 | 2 | 4 | 8),
            "invalid SIB index or scale"
        );
        if b.is_some_and(|n| n >= 8) {
            self.rex |= 1;
        }
        if i.is_some_and(|n| n >= 8) {
            self.rex |= 2;
        }
        let base = b.unwrap_or(5) & 7;
        let sib = b.is_none() || i.is_some() || base == 4;
        let mode = if b.is_some() && self.wide_disp {
            2
        } else if b.is_none() || (d == 0 && base != 5) {
            0
        } else if i8::try_from(d).is_ok() {
            1
        } else {
            2
        };
        self.body
            .push((mode << 6) | reg | if sib { 4 } else { base });
        if sib {
            self.body
                .push((scale.trailing_zeros() as u8) << 6 | ((i.unwrap_or(4) & 7) << 3) | base);
        }
        if mode == 1 {
            self.body.push(d as u8);
        }
        if mode == 2 || b.is_none() {
            self.body.extend(d.to_le_bytes());
        }
        Ok(())
    }

    fn pair(&mut self, opcode: &[u8], reg: Operand, rm: Operand) -> Result<()> {
        let n = self.reg(reg, 4)?;
        self.body.extend(opcode);
        self.rm(n, rm)
    }

    fn finish(mut self) -> Result<Encoded> {
        if self.force_rex || self.rex != 0 {
            ensure!(!self.high_byte, "high-byte register conflicts with REX");
            self.prefix.push(0x40 | self.rex);
        }
        let field = self.displacement.map(|n| n + self.prefix.len());
        self.prefix.append(&mut self.body);
        ensure!(
            (1..=15).contains(&self.prefix.len()),
            "invalid encoding length"
        );
        Ok(Encoded {
            bytes: self.prefix,
            field,
        })
    }
}

pub fn encode(i: &Decoded) -> Result<Encoded> {
    form(i, false, false, false)
}

/// Alternate PE layout for 16-bit memory operations. Swapping these two
/// prefixes preserves the displacement field and the instruction length.
pub fn size_before_lock(i: &Decoded) -> Result<Encoded> {
    ensure!(i.modifier == Some("lock"), "expected LOCK");
    let mut enc = encode(i)?;
    ensure!(enc.bytes.starts_with(&[0xf0, 0x66]), "expected 16-bit LOCK");
    enc.bytes.swap(0, 1);
    Ok(enc)
}

// Length is significant for compiler alignment slots. Use only canonical
// x64 NOPs whose decoded operand and length agree with the requested form.
fn alignment_nop(i: &Decoded) -> Result<Encoded> {
    let bytes: &[u8] = match i.len {
        1 => &[0x90],
        2 => &[0x66, 0x90],
        3 => &[0x0f, 0x1f, 0x00],
        4 => &[0x0f, 0x1f, 0x40, 0],
        5 => &[0x0f, 0x1f, 0x44, 0, 0],
        6 => &[0x66, 0x0f, 0x1f, 0x44, 0, 0],
        7 => &[0x0f, 0x1f, 0x80, 0, 0, 0, 0],
        8 => &[0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        9 => &[0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        10 => &[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        11 => &[0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        // LLVM extends the CS-prefixed 10-byte form up to the architectural limit.
        n @ 12..=15 => &[
            0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0,
        ][15 - usize::from(n)..],
        _ => bail!("unsupported alignment width"),
    };
    ensure!(
        super::decode_typed(bytes, 0)? == *i,
        "noncanonical alignment operand"
    );
    Ok(Encoded {
        bytes: bytes.to_vec(),
        field: None,
    })
}

/// The anchored pass prefers the register-destination form for equal-sized
/// register pairs. The distinction never applies to a memory operand.
pub fn anchored(i: &Decoded) -> Result<Encoded> {
    if i.mnemonic == "nop" {
        return alignment_nop(i);
    }
    form(i, true, false, false)
}

/// SSA output can also select packed arithmetic and lane operations.
pub fn selected(i: &Decoded) -> Result<Encoded> {
    if i.is_bnd_transfer() {
        let mut plain = i.clone();
        plain.modifier = None;
        plain.len -= 1;
        let mut code = encode(&plain)?;
        code.bytes.insert(0, 0xf2);
        code.field = code.field.map(|pos| pos + 1);
        return Ok(code);
    }
    // The decoder treats F3 C3 as a two-byte near return. Only propose
    // this spelling in fixed slots, where the original bytes must match.
    if i.mnemonic == "ret" && i.len == 2 && i.operands.is_empty() {
        let bytes = vec![0xf3, 0xc3];
        ensure!(
            super::decode_typed(&bytes, 0)? == *i,
            "different return operand"
        );
        return Ok(Encoded { bytes, field: None });
    }
    // MSVC-compatible alignment pads can repeat 66 without a CS override.
    // The fixed emitter still requires a byte-for-byte source match.
    if i.mnemonic == "nop" && (10..=15).contains(&i.len) {
        let mut bytes = vec![0x66; usize::from(i.len) - 8];
        bytes.extend([0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]);
        ensure!(
            super::decode_typed(&bytes, 0)? == *i,
            "different alignment operand"
        );
        return Ok(Encoded { bytes, field: None });
    }
    form(i, false, false, true)
}

/// Win64 prologues sometimes reserve two bytes for the first push with
/// an otherwise redundant REX. Never pad the compact selector's output.
pub fn prefixed_stack_register(i: &Decoded) -> Result<Encoded> {
    ensure!(
        i.len == 2
            && matches!(i.mnemonic, "push" | "pop")
            && matches!(i.operands.as_slice(), [Register { bits: 64, .. }]),
        "expected two-byte register push/pop"
    );
    let mut out = encode(i)?;
    ensure!(
        out.bytes.len() == 1 && out.field.is_none(),
        "register already requires a prefix"
    );
    out.bytes.insert(0, 0x40);
    ensure!(
        super::decode_typed(&out.bytes, 0)? == *i,
        "different stack operand"
    );
    Ok(out)
}

/// A fixed indirect transfer may set W alongside the extension bits
/// that already select its register, base or index. Keep compact output
/// unchanged and let the fixed emitter compare every source byte.
pub fn wide_transfer(i: &Decoded) -> Result<Encoded> {
    ensure!(
        matches!(i.mnemonic, "call" | "jmp")
            && matches!(
                i.operands.as_slice(),
                [Register { bits: 64, .. } | Memory { bits: 64, .. }]
            ),
        "expected indirect transfer"
    );
    let mut out = encode(i)?;
    let [rex @ 0x41..=0x47, 0xff, ..] = out.bytes.as_mut_slice() else {
        bail!("expected extended transfer operand")
    };
    *rex |= 8;
    ensure!(
        super::decode_typed(&out.bytes, 0)? == *i,
        "different transfer"
    );
    Ok(out)
}

/// Fixed-slot candidate. The caller must compare the entire original
/// encoding before using this displacement-width alternative.
pub fn wide_displacement(i: &Decoded) -> Result<Encoded> {
    ensure!(
        i.operands
            .iter()
            .any(|op| matches!(op,Memory{base:Some(base),..} if !matches!(*base,"rip"|"eip"))),
        "no base displacement"
    );
    form(i, false, true, true)
}

// Only based disp8 is scaled by the tuple. A RIP-relative or
// baseless displacement is always a signed byte offset in a disp32.
pub(super) fn vector_memory(
    field: u8,
    mut op: Operand,
    bits: u16,
    wide: bool,
    compressed: bool,
) -> Result<(u8, Vec<u8>, Option<usize>)> {
    let Memory {
        address_bits: 64,
        segment: None,
        base,
        ref mut displacement,
        bits: actual,
        ..
    } = op
    else {
        bail!("unsupported vector address")
    };
    ensure!(bits == actual, "vector width mismatch");
    let mut e = Encoding {
        wide_disp: wide,
        ..Encoding::default()
    };
    if compressed && !wide && !matches!(base, None | Some("rip")) {
        let unit = i32::from(bits / 8);
        if *displacement % unit == 0 && i8::try_from(*displacement / unit).is_ok() {
            *displacement /= unit;
        } else {
            e.wide_disp = true;
        }
    }
    e.rm(field, op)?;
    Ok((e.rex, e.body, e.displacement))
}

fn form(i: &Decoded, reg_destination: bool, wide_disp: bool, selected: bool) -> Result<Encoded> {
    if let Some(width) = i.scan_width() {
        let bytes = match width {
            1 => vec![0xf2, 0xae],
            2 => vec![0x66, 0xf2, 0xaf],
            4 => vec![0xf2, 0xaf],
            8 => vec![0xf2, 0x48, 0xaf],
            _ => bail!("invalid scan width"),
        };
        return Ok(Encoded { bytes, field: None });
    }
    if i.modifier.is_none()
        && i.flow == super::Flow::Next
        && (i.mnemonic.starts_with('v') || i.mnemonic.starts_with("kmov") || i.mnemonic == "kxnorw")
    {
        return super::vex::encode(i, wide_disp);
    }
    if i.modifier.is_some_and(|m| m.starts_with("evex")) {
        return super::evex::encode(i, wide_disp);
    }
    let mut e = Encoding {
        wide_disp,
        ..Encoding::default()
    };
    match i.modifier {
        Some("rep") if i.repeat_width().is_some() => e.prefix.push(0xf3),
        Some("lock") => e.prefix.push(0xf0),
        None => (),
        _ => bail!("unsupported modifier"),
    }
    for op in &i.operands {
        if let Memory {
            address_bits,
            segment,
            ..
        } = op
        {
            match segment {
                Some("gs") => e.prefix.push(0x65),
                Some("fs") => e.prefix.push(0x64),
                None => (),
                _ => bail!("unsupported segment"),
            }
            if *address_bits == 32 {
                e.prefix.push(0x67);
            }
        }
    }
    let name = i.mnemonic;
    match (name, i.operands.as_slice()) {
        (
            "rorx",
            [
                dst,
                data,
                imm @ Immediate {
                    encoded_bits: 8,
                    sign_extended: false,
                    ..
                },
            ],
        ) if i.modifier.is_none()
            && matches!(width(*dst), 32 | 64)
            && width(*dst) == width(*data) =>
        {
            e.pair(&[0xf0], *dst, *data)?;
            e.prefix.extend([
                0xc4,
                (!e.rex << 5) | 3,
                if width(*dst) == 64 { 0xfb } else { 0x7b },
            ]);
            e.rex = 0;
            e.imm(*imm)?;
        }
        (
            "pextrd" | "pextrq" | "pextrb" | "pextrw" | "extractps" | "pinsrb" | "pinsrd"
            | "pinsrq",
            [
                dst,
                src,
                imm @ Immediate {
                    encoded_bits: 8,
                    sign_extended: false,
                    ..
                },
            ],
        ) if i.modifier.is_none() && (name != "pextrw" || matches!(dst, Memory { .. })) => {
            // PEXTRW m16 uses 0F 3A 15 with the XMM source in ModRM.reg.
            // Keep using the shorter 0F C5 encoding for GPR destinations.
            let (reg, rm) = if name.starts_with("pins") {
                (*dst, *src)
            } else {
                (*src, *dst)
            };
            let (op, bits) = match name {
                "pextrb" => (0x14, 8),
                "pextrw" => (0x15, 16),
                "pextrq" => (0x16, 64),
                "pextrd" => (0x16, 32),
                "extractps" => (0x17, 32),
                "pinsrb" => (0x20, 8),
                "pinsrq" => (0x22, 64),
                _ => (0x22, 32),
            };
            ensure!(
                matches!(reg, Register { bits: 128, .. })
                    && match rm {
                        Register { bits: w, .. } => w == bits.max(32),
                        Memory { bits: w, .. } => w == bits,
                        _ => false,
                    },
                "invalid SIMD lane operands"
            );
            e.prefix.push(0x66);
            if bits == 64 {
                e.rex |= 8;
            }
            e.pair(&[0x0f, 0x3a, op], reg, rm)?;
            e.imm(*imm)?;
        }
        (
            "pinsrw" | "pextrw",
            [
                dst,
                src,
                imm @ Immediate {
                    encoded_bits: 8,
                    sign_extended: false,
                    ..
                },
            ],
        ) if i.modifier.is_none()
            && matches!(
                (name, dst, src),
                (
                    "pinsrw",
                    Register { bits: 128, .. },
                    Register { bits: 32, .. } | Memory { bits: 16, .. }
                ) | (
                    "pextrw",
                    Register { bits: 32, .. },
                    Register { bits: 128, .. }
                )
            ) =>
        {
            e.prefix.push(0x66);
            e.pair(
                &[0x0f, if name == "pinsrw" { 0xc4 } else { 0xc5 }],
                *dst,
                *src,
            )?;
            e.imm(*imm)?;
        }
        ("shlx" | "shrx" | "sarx", [dst, data, count @ Register { name: src, .. }]) => {
            let bits = width(*dst);
            ensure!(
                i.modifier.is_none()
                    && matches!(bits, 32 | 64)
                    && width(*data) == bits
                    && width(*count) == bits,
                "invalid BMI2 operands"
            );
            let v = index(if bits == 64 { &GPR64 } else { &GPR32 }, src)?;
            let field = e.reg(*dst, 4)?;
            e.body.push(0xf7);
            e.rm(field, *data)?;
            // VEX replaces REX. The shift count occupies inverted vvvv.
            let pp = match name {
                "shlx" => 1,
                "sarx" => 2,
                _ => 3,
            };
            e.prefix.extend([
                0xc4,
                (!e.rex << 5) | 2,
                (u8::from(bits == 64) << 7) | ((!v & 15) << 3) | pp,
            ]);
            e.rex = 0;
        }
        (_, []) if i.modifier == Some("rep") => {
            let width = i.repeat_width().context("invalid REP width")?;
            let wide = e.size(width * 8)?;
            e.body
                .push(if name.starts_with("movs") { 0xa4 } else { 0xaa } | wide);
        }
        (
            "cvtsd2si" | "cvtss2si" | "cvttsd2si" | "cvttss2si" | "cvtsi2sd" | "cvtsi2ss",
            [dst @ Register { .. }, src],
        ) if i.modifier.is_none() => {
            let from_int = matches!(name, "cvtsi2sd" | "cvtsi2ss");
            let double = matches!(name, "cvtsd2si" | "cvttsd2si" | "cvtsi2sd");
            let bits = width(if from_int { *src } else { *dst });
            ensure!(
                matches!(bits, 32 | 64)
                    && if from_int {
                        width(*dst) == 128
                    } else {
                        matches!(src, Register { bits: 128, .. })
                            || matches!(src,Memory{bits,..} if *bits==if double {64}else{32})
                    },
                "invalid SSE scalar operands"
            );
            e.prefix.push(if double { 0xf2 } else { 0xf3 });
            e.size(bits)?;
            let opcode = match name {
                "cvtsd2si" | "cvtss2si" => 0x2d,
                "cvttsd2si" | "cvttss2si" => 0x2c,
                _ => 0x2a,
            };
            e.pair(&[0x0f, opcode], *dst, *src)?;
        }
        ("movnti", [dst @ Memory { bits: 32 | 64, .. }, src @ Register { .. }]) => {
            ensure!(width(*dst) == width(*src), "streaming store width mismatch");
            e.size(width(*src))?;
            e.pair(&[0x0f, 0xc3], *src, *dst)?;
        }
        (
            "movntps" | "movntpd" | "movntdq",
            [
                dst @ Memory { bits: 128, .. },
                src @ Register { bits: 128, .. },
            ],
        ) => {
            if name != "movntps" {
                e.prefix.push(0x66);
            }
            e.pair(
                &[0x0f, if name == "movntdq" { 0xe7 } else { 0x2b }],
                *src,
                *dst,
            )?;
        }
        ("bswap", [dst @ Register { bits: 32 | 64, .. }]) => {
            e.size(width(*dst))?;
            let n = e.reg(*dst, 1)?;
            e.body.extend([0x0f, 0xc8 + n]);
        }
        (
            "movdqu" | "movdqa" | "movaps" | "movups" | "movapd" | "movupd" | "movss" | "movsd",
            [dst, src],
        ) => {
            let (prefix, base, bits) = match name {
                "movdqu" => (0xf3, 0x6f, 128),
                "movdqa" => (0x66, 0x6f, 128),
                "movaps" => (0, 0x28, 128),
                "movups" => (0, 0x10, 128),
                "movapd" => (0x66, 0x28, 128),
                "movupd" => (0x66, 0x10, 128),
                "movss" => (0xf3, 0x10, 32),
                _ => (0xf2, 0x10, 64),
            };
            if prefix != 0 {
                e.prefix.push(prefix)
            }
            let store = matches!(dst, Memory { .. });
            let (xmm, operand) = if store { (*src, *dst) } else { (*dst, *src) };
            ensure!(
                matches!(xmm, Register { bits: 128, .. })
                    && (matches!(operand, Register { bits: 128, .. })
                        || matches!(operand,Memory{bits:w,..} if w==bits)),
                "invalid vector move"
            );
            let opcode = if store {
                base + if base == 0x6f { 16 } else { 1 }
            } else {
                base
            };
            e.pair(&[0x0f, opcode], xmm, operand)?;
        }
        ("movd" | "movq", [dst, src]) => {
            let store = !matches!(dst, Register { bits: 128, .. });
            let (xmm, operand) = if store { (*src, *dst) } else { (*dst, *src) };
            ensure!(
                matches!(xmm, Register { bits: 128, .. }),
                "missing vector register"
            );
            // The REX.W load is one byte longer than F3 0F 7E with a
            // low XMM destination. Keep the canonical form for compact
            // emission and whenever the lengths are ambiguous.
            let wide_load = selected
                && i.len == 9
                && i.modifier.is_none()
                && !store
                && matches!(xmm, Register { name, .. } if XMM[..8].contains(&name))
                && matches!(
                    operand,
                    Memory {
                        base: Some("rip"),
                        segment: None,
                        index: None,
                        address_bits: 64,
                        bits: 64,
                        ..
                    }
                );
            if name == "movq"
                && !wide_load
                && matches!(
                    operand,
                    Memory { bits: 64, .. } | Register { bits: 128, .. }
                )
            {
                e.prefix.push(if store { 0x66 } else { 0xf3 });
                e.pair(&[0x0f, if store { 0xd6 } else { 0x7e }], xmm, operand)?;
            } else {
                let bits = if name == "movq" { 64 } else { 32 };
                ensure!(width(operand) == bits, "invalid transfer width");
                e.prefix.push(0x66);
                e.size(bits)?;
                e.pair(&[0x0f, if store { 0x7e } else { 0x6e }], xmm, operand)?;
            }
        }
        (
            "pmovmskb" | "movmskps" | "movmskpd",
            [
                dst @ Register { bits: 32, .. },
                src @ Register { bits: 128, .. },
            ],
        ) if i.modifier.is_none() => {
            if name != "movmskps" {
                e.prefix.push(0x66);
            }
            e.pair(
                &[0x0f, if name == "pmovmskb" { 0xd7 } else { 0x50 }],
                *dst,
                *src,
            )?;
        }
        ("shld" | "shrd", [dst, src @ Register { bits, .. }, count]) if i.modifier.is_none() => {
            ensure!(
                matches!(bits, 16 | 32 | 64)
                    && matches!(dst,Register{bits:b,..}|Memory{bits:b,..} if b==bits),
                "double shift width"
            );
            e.size(*bits)?;
            let opcode = if name == "shld" { 0xa4 } else { 0xac };
            match count {
                Register { name: "cl", .. } => e.pair(&[0x0f, opcode + 1], *src, *dst)?,
                Immediate {
                    encoded_bits: 8, ..
                } => {
                    e.pair(&[0x0f, opcode], *src, *dst)?;
                    e.imm(*count)?;
                }
                _ => bail!("invalid double shift count"),
            }
        }
        (
            "pslldq",
            [
                dst @ Register { bits: 128, .. },
                imm @ Immediate {
                    encoded_bits: 8, ..
                },
            ],
        ) if selected && i.modifier.is_none() => {
            e.prefix.push(0x66);
            e.body.extend([0x0f, 0x73]);
            e.rm(7, *dst)?;
            e.imm(*imm)?;
        }
        (
            "movlpd" | "movhpd",
            [
                mem @ Memory { bits: 64, .. },
                reg @ Register { bits: 128, .. },
            ],
        ) if selected && i.modifier.is_none() => {
            e.prefix.push(0x66);
            e.pair(
                &[0x0f, if name == "movhpd" { 0x17 } else { 0x13 }],
                *reg,
                *mem,
            )?;
        }
        (
            "movlpd",
            [
                reg @ Register { bits: 128, .. },
                mem @ Memory { bits: 64, .. },
            ],
        ) if selected && i.modifier.is_none() => {
            e.prefix.push(0x66);
            e.pair(&[0x0f, 0x12], *reg, *mem)?;
        }
        (
            "psllw" | "psrlw" | "psraw" | "pslld" | "psrld" | "psrad" | "psrldq" | "psrlq"
            | "psllq",
            [
                dst @ Register { bits: 128, .. },
                imm @ Immediate {
                    encoded_bits: 8, ..
                },
            ],
        ) if i.modifier.is_none() => {
            let (op, field) = match name {
                "psllw" => (0x71, 6),
                "psrlw" => (0x71, 2),
                "psraw" => (0x71, 4),
                "pslld" => (0x72, 6),
                "psrld" => (0x72, 2),
                "psrad" => (0x72, 4),
                "psllq" => (0x73, 6),
                "psrlq" => (0x73, 2),
                "psrldq" => (0x73, 3),
                _ => unreachable!(),
            };
            e.prefix.push(0x66);
            e.body.extend([0x0f, op]);
            e.rm(field, *dst)?;
            e.imm(*imm)?;
        }
        (
            "movhlps",
            [
                dst @ Register { bits: 128, .. },
                src @ Register { bits: 128, .. },
            ],
        ) => e.pair(&[0x0f, 0x12], *dst, *src)?,
        (
            "movddup",
            [
                dst @ Register { bits: 128, .. },
                src @ (Register { bits: 128, .. } | Memory { bits: 64, .. }),
            ],
        ) => {
            e.prefix.push(0xf2);
            e.pair(&[0x0f, 0x12], *dst, *src)?;
        }
        (
            "movhps" | "movlps",
            [
                dst @ Register { bits: 128, .. },
                src @ Memory { bits: 64, .. },
            ],
        ) => e.pair(
            &[0x0f, if name == "movhps" { 0x16 } else { 0x12 }],
            *dst,
            *src,
        )?,
        (
            "movhps" | "movlps",
            [
                dst @ Memory { bits: 64, .. },
                src @ Register { bits: 128, .. },
            ],
        ) => e.pair(
            &[0x0f, if name == "movhps" { 0x17 } else { 0x13 }],
            *src,
            *dst,
        )?,
        (
            "pshufd" | "pshufhw" | "pshuflw" | "shufpd" | "shufps",
            [
                dst @ Register { bits: 128, .. },
                src,
                imm @ Immediate {
                    encoded_bits: 8,
                    sign_extended: false,
                    ..
                },
            ],
        ) if width(*src) == 128 && i.modifier.is_none() && (selected || name != "pshufhw") => {
            if name != "shufps" {
                e.prefix.push(match name {
                    "pshuflw" => 0xf2,
                    "pshufhw" => 0xf3,
                    _ => 0x66,
                });
            }
            e.pair(
                &[
                    0x0f,
                    if matches!(name, "shufpd" | "shufps") {
                        0xc6
                    } else {
                        0x70
                    },
                ],
                *dst,
                *src,
            )?;
            e.imm(*imm)?;
        }
        // Preserve the indirect operand for both calls and terminal jumps.
        // The independent compiler checks the transfer and frame separately.
        ("call" | "jmp", [operand @ (Register { bits: 64, .. } | Memory { bits: 64, .. })]) => {
            e.body.push(0xff);
            e.rm(if name == "call" { 2 } else { 4 }, *operand)?;
            // Some Win64 tail transfers use REX.W FF /4. Preserve that
            // epilogue encoding only for a width-constrained source slot.
            if reg_destination
                && name == "jmp"
                && e.body.len() + e.prefix.len() + 1 == usize::from(i.len)
                && e.rex == 0
            {
                e.rex |= 8;
            }
        }
        ("int3", []) => e.body.push(0xcc),
        ("ud2", []) => e.body.extend([0x0f, 0x0b]),
        (
            "ud1",
            [
                reg @ Register {
                    bits: 16 | 32 | 64, ..
                },
                rm,
            ],
        ) if i.modifier.is_none() && width(*reg) == width(*rm) => {
            e.size(width(*reg))?;
            e.pair(&[0x0f, 0xb9], *reg, *rm)?;
        }
        ("int", [imm]) => {
            e.body.push(0xcd);
            e.imm(*imm)?;
        }
        ("ret", []) => e.body.push(0xc3),
        ("ret", [_]) if i.is_ret_imm_zero() => e.body.extend([0xc2, 0, 0]),
        ("pause", []) => e.body.extend([0xf3, 0x90]),
        ("endbr64", []) => e.body.extend([0xf3, 0x0f, 0x1e, 0xfa]),
        (
            "prefetchw",
            [
                mem @ Memory {
                    bits: 8,
                    address_bits: 32 | 64,
                    ..
                },
            ],
        ) if i.modifier.is_none() => {
            e.body.extend([0x0f, 0x0d]);
            e.rm(1, *mem)?;
        }
        (
            "prefetchnta" | "prefetcht0" | "prefetcht1" | "prefetcht2",
            [
                mem @ Memory {
                    bits: 8,
                    address_bits: 32 | 64,
                    ..
                },
            ],
        ) if i.modifier.is_none() => {
            e.body.extend([0x0f, 0x18]);
            e.rm(
                index(
                    &["prefetchnta", "prefetcht0", "prefetcht1", "prefetcht2"],
                    name,
                )?,
                *mem,
            )?;
        }
        (
            "in",
            [
                acc,
                Register {
                    name: "dx",
                    bits: 16,
                },
            ],
        )
        | (
            "out",
            [
                Register {
                    name: "dx",
                    bits: 16,
                },
                acc,
            ],
        ) => {
            let op = if name == "in" { 0xec } else { 0xee };
            match acc {
                Register {
                    name: "al",
                    bits: 8,
                } => e.body.push(op),
                Register {
                    name: "ax",
                    bits: 16,
                } => {
                    e.prefix.push(0x66);
                    e.body.push(op + 1);
                }
                Register {
                    name: "eax",
                    bits: 32,
                } => e.body.push(op + 1),
                _ => bail!("invalid I/O accumulator"),
            }
        }
        ("cpuid", []) => e.body.extend([0x0f, 0xa2]),
        ("xgetbv", []) => e.body.extend([0x0f, 0x01, 0xd0]),
        ("cli", []) => e.body.push(0xfa),
        ("sti", []) => e.body.push(0xfb),
        ("read_cr8" | "write_cr8", [r @ Register { bits: 64, .. }]) => {
            ensure!(
                !matches!(r, Register { name: "rsp", .. }),
                "stack pointer in CR8 transfer"
            );
            let rm = e.reg(*r, 1)?;
            e.rex |= 4;
            let op = if name == "read_cr8" { 0x20 } else { 0x22 };
            e.body.extend([0x0f, op, 0xc0 | rm]);
        }
        ("wrmsr", []) => e.body.extend([0x0f, 0x30]),
        ("rdtsc", []) => e.body.extend([0x0f, 0x31]),
        ("rdmsr", []) => e.body.extend([0x0f, 0x32]),
        ("rdpmc", []) => e.body.extend([0x0f, 0x33]),
        (
            "stmxcsr" | "ldmxcsr",
            [
                mem @ Memory {
                    bits: 32,
                    address_bits: 64,
                    segment: None,
                    base: Some("rsp"),
                    index: None,
                    ..
                },
            ],
        ) if i.modifier.is_none() => {
            e.body.extend([0x0f, 0xae]);
            e.rm(if name == "stmxcsr" { 3 } else { 2 }, *mem)?;
        }
        ("hlt", []) => e.body.push(0xf4),
        ("sfence", []) => e.body.extend([0x0f, 0xae, 0xf8]),
        ("mfence", []) => e.body.extend([0x0f, 0xae, 0xf0]),
        ("lfence", []) => e.body.extend([0x0f, 0xae, 0xe8]),
        ("nop", []) if i.modifier.is_none() && i.len <= 1 => e.body.push(0x90),
        ("lahf", []) if i.modifier.is_none() => e.body.push(0x9f),
        ("leave", []) => e.body.push(0xc9),
        ("cbw" | "cwde" | "cdqe" | "cwd" | "cdq" | "cqo", []) => {
            e.size(match name {
                "cbw" | "cwd" => 16,
                "cwde" | "cdq" => 32,
                _ => 64,
            })?;
            e.body.push(if matches!(name, "cbw" | "cwde" | "cdqe") {
                0x98
            } else {
                0x99
            });
        }
        (
            _,
            [
                Relative {
                    displacement: d,
                    encoded_bits: bits,
                    ..
                },
            ],
        ) => {
            let short = match bits {
                8 => true,
                32 => false,
                _ => bail!("bad branch width"),
            };
            match name {
                "call" if !short => e.body.push(0xe8),
                "jmp" => e.body.push(if short { 0xeb } else { 0xe9 }),
                "jrcxz" if short => e.body.push(0xe3),
                _ => {
                    let cc = index(&JCC, name)?;
                    if short {
                        e.body.push(0x70 + cc);
                    } else {
                        e.body.extend([0x0f, 0x80 + cc]);
                    }
                }
            }
            e.displacement = Some(e.body.len());
            if short {
                e.body.push(i8::try_from(*d)? as u8);
            } else {
                e.body.extend(d.to_le_bytes());
            }
        }
        ("push" | "pop", [r @ Register { bits: 64, .. }]) => {
            let n = e.reg(*r, 1)?;
            e.body
                .push(if name == "push" { 0x50 + n } else { 0x58 + n });
        }
        ("push", [imm @ Immediate { encoded_bits, .. }]) => {
            e.body.push(if *encoded_bits == 8 { 0x6a } else { 0x68 });
            e.imm(*imm)?;
        }
        ("push", [m @ Memory { .. }]) => {
            e.body.push(0xff);
            e.rm(6, *m)?;
        }
        ("mov", [dst, imm @ Immediate { encoded_bits, .. }]) => {
            let w = width(*dst);
            let wide = e.size(w)?;
            if matches!(dst, Register { .. }) && u16::from(*encoded_bits) == w {
                let n = e.reg(*dst, 1)?;
                e.body.push(0xb0 + (wide << 3) + n);
            } else {
                e.body.push(0xc6 + wide);
                e.rm(0, *dst)?;
            }
            e.imm(*imm)?;
        }
        ("mov", [dst @ Register { .. }, src @ Register { .. }]) if reg_destination => {
            let wide = e.size(width(*dst))?;
            e.pair(&[0x8a + wide], *dst, *src)?;
        }
        ("cmpxchg" | "xadd", [dst @ Memory { .. }, src @ Register { .. }])
            if i.modifier == Some("lock") && width(*dst) == width(*src) =>
        {
            let wide = e.size(width(*dst))?;
            let opcode = if name == "cmpxchg" { 0xb0 } else { 0xc0 };
            e.pair(&[0x0f, opcode + wide], *src, *dst)?;
        }
        ("mov" | "xchg" | "test", [dst, src @ Register { .. }]) => {
            let wide = e.size(width(*dst))?;
            let base = match name {
                "mov" => 0x88,
                "xchg" => 0x86,
                _ => 0x84,
            };
            e.pair(&[base + wide], *src, *dst)?;
        }
        ("mov", [dst, src @ Memory { .. }]) => {
            let wide = e.size(width(*dst))?;
            e.pair(&[0x8a + wide], *dst, *src)?;
        }
        ("lea" | "movsxd", [dst, src]) => {
            e.size(width(*dst))?;
            e.pair(&[if name == "lea" { 0x8d } else { 0x63 }], *dst, *src)?;
        }
        ("movzx" | "movsx", [dst, src]) => {
            e.size(width(*dst))?;
            let base = if name == "movzx" { 0xb6 } else { 0xbe };
            e.pair(&[0x0f, base + u8::from(width(*src) == 16)], *dst, *src)?;
        }
        ("test", [dst, imm @ Immediate { .. }]) => {
            let wide = e.size(width(*dst))?;
            if matches!(
                dst,
                Register {
                    name: "al" | "ax" | "eax" | "rax",
                    ..
                }
            ) {
                e.body.push(0xa8 + wide);
            } else {
                e.body.push(0xf6 + wide);
                e.rm(0, *dst)?;
            }
            e.imm(*imm)?;
        }
        (_, [dst, src]) if ALU.contains(&name) => {
            let group = index(&ALU, name)?;
            let wide = e.size(width(*dst))?;
            match src {
                Immediate { encoded_bits, .. } => {
                    let short = wide == 1 && *encoded_bits == 8;
                    if !short
                        && matches!(
                            dst,
                            Register {
                                name: "al" | "ax" | "eax" | "rax",
                                ..
                            }
                        )
                    {
                        e.body.push(group * 8 + 4 + wide);
                    } else {
                        e.body.push(if short { 0x83 } else { 0x80 + wide });
                        e.rm(group, *dst)?;
                    }
                    e.imm(*src)?;
                }
                Register { .. } if reg_destination && matches!(dst, Register { .. }) => {
                    e.pair(&[group * 8 + 2 + wide], *dst, *src)?
                }
                Memory { .. } => e.pair(&[group * 8 + 2 + wide], *dst, *src)?,
                _ => e.pair(&[group * 8 + wide], *src, *dst)?,
            }
        }
        ("inc" | "dec" | "not" | "neg" | "mul" | "imul" | "div" | "idiv", [dst]) => {
            let wide = e.size(width(*dst))?;
            let n = index(
                &["inc", "dec", "not", "neg", "mul", "imul", "div", "idiv"],
                name,
            )?;
            e.body.push(if n < 2 { 0xfe + wide } else { 0xf6 + wide });
            e.rm(n, *dst)?;
        }
        ("imul", [dst, src, imm @ Immediate { encoded_bits, .. }]) => {
            e.size(width(*dst))?;
            e.pair(&[if *encoded_bits == 8 { 0x6b } else { 0x69 }], *dst, *src)?;
            e.imm(*imm)?;
        }
        ("rol" | "ror" | "rcl" | "rcr" | "shl" | "shr" | "sar", [dst, count]) => {
            let wide = e.size(width(*dst))?;
            let n = index(&["rol", "ror", "rcl", "rcr", "shl", "shr", "", "sar"], name)?;
            let base = match count {
                Constant { value: 1 } => 0xd0,
                Register { name: "cl", .. } => 0xd2,
                Immediate { .. } => 0xc0,
                _ => bail!("unsupported shift count"),
            };
            e.body.push(base + wide);
            e.rm(n, *dst)?;
            if base == 0xc0 {
                e.imm(*count)?;
            }
        }
        ("bt" | "bts" | "btr" | "btc", [dst, src]) => {
            e.size(width(*dst))?;
            let n = index(&["bt", "bts", "btr", "btc"], name)?;
            if matches!(src, Immediate { .. }) {
                e.body.extend([0x0f, 0xba]);
                e.rm(4 + n, *dst)?;
                e.imm(*src)?;
            } else {
                e.pair(&[0x0f, 0xa3 + 8 * n], *src, *dst)?;
            }
        }
        ("bsf" | "bsr" | "tzcnt" | "lzcnt" | "popcnt" | "imul", [dst, src]) => {
            e.size(width(*dst))?;
            if matches!(name, "tzcnt" | "lzcnt" | "popcnt") {
                e.prefix.push(0xf3);
            }
            let op = match name {
                "popcnt" => 0xb8,
                "bsf" | "tzcnt" => 0xbc,
                "bsr" | "lzcnt" => 0xbd,
                _ => 0xaf,
            };
            e.pair(&[0x0f, op], *dst, *src)?;
        }
        (_, [dst, src]) if CMOV.contains(&name) => {
            e.size(width(*dst))?;
            e.pair(&[0x0f, 0x40 + index(&CMOV, name)?], *dst, *src)?;
        }
        (_, [dst]) if SET.contains(&name) => {
            e.body.extend([0x0f, 0x90 + index(&SET, name)?]);
            e.rm(0, *dst)?;
        }
        (
            "cvtdq2pd",
            [
                dst @ Register { bits: 128, .. },
                src @ (Register { bits: 128, .. } | Memory { bits: 64, .. }),
            ],
        ) if selected && i.modifier.is_none() => {
            e.prefix.push(0xf3);
            e.pair(&[0x0f, 0xe6], *dst, *src)?;
        }
        (
            "movlhps",
            [
                dst @ Register { bits: 128, .. },
                src @ Register { bits: 128, .. },
            ],
        ) if selected && i.modifier.is_none() => e.pair(&[0x0f, 0x16], *dst, *src)?,
        ("pshufb", [dst @ Register { bits: 128, .. }, src])
            if selected && width(*src) == 128 && i.modifier.is_none() =>
        {
            e.prefix.push(0x66);
            e.pair(&[0x0f, 0x38, 0], *dst, *src)?;
        }
        (
            "pblendw" | "pcmpistri",
            [
                dst @ Register { bits: 128, .. },
                src,
                imm @ Immediate {
                    encoded_bits: 8,
                    sign_extended: false,
                    ..
                },
            ],
        ) if (selected || name == "pcmpistri") && width(*src) == 128 && i.modifier.is_none() => {
            e.prefix.push(0x66);
            let opcode = if name == "pcmpistri" { 0x63 } else { 0x0e };
            e.pair(&[0x0f, 0x3a, opcode], *dst, *src)?;
            e.imm(*imm)?;
        }
        (_, [dst @ Register { bits: 128, .. }, src, rest @ ..]) if i.modifier.is_none() => {
            let f = super::sse::encode(name, selected)
                .with_context(|| format!("no encoder form for {i}"))?;
            ensure!(
                match src {
                    Register { bits: 128, .. } => !f.memory_only,
                    Memory { bits, .. } => *bits == f.mem_bits,
                    _ => false,
                },
                "invalid SIMD source"
            );
            if f.prefix != 0 {
                e.prefix.push(f.prefix);
            }
            e.body.push(0x0f);
            if f.opcode > 255 {
                e.body.push((f.opcode >> 8) as u8);
            }
            e.pair(&[f.opcode as u8], *dst, *src)?;
            match (f.immediate, rest) {
                (
                    true,
                    [
                        imm @ Immediate {
                            encoded_bits: 8,
                            sign_extended: false,
                            ..
                        },
                    ],
                ) => e.imm(*imm)?,
                (false, []) => (),
                _ => bail!("invalid SIMD immediate"),
            }
        }
        _ => bail!("no encoder form for {i}"),
    }
    e.finish()
}

#[cfg(test)]
#[path = "../../../tests/unit/x64/encode.rs"]
mod tests;
