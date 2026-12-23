//! VEX.128/256 subset. Only the forms below accept a non-reserved vvvv field.
use super::{Flow, Operand, Reader};
use anyhow::{Result, bail, ensure};

impl Reader<'_> {
    pub(super) fn vex(&mut self, lead: u8) -> Result<(&'static str, Vec<Operand>, Flow)> {
        ensure!(
            self.rex == 0 && self.prefix == 0,
            "legacy or REX prefix before VEX"
        );
        let first = self.byte()?;
        let (map, control, wide) = if lead == 0xc5 {
            self.rex = (!first >> 5) & 4;
            (1, first, false)
        } else {
            self.rex = !first >> 5;
            let control = self.byte()?;
            (first & 31, control, control & 0x80 != 0)
        };
        let pp = control & 3;
        let bits = if control & 4 == 0 { 128 } else { 256 };
        let src = usize::from((!control >> 3) & 15);
        let op = self.byte()?;
        let next = Flow::Next;
        if map == 1
            && bits == 128
            && src == 0
            && ((op == 0x90 && pp == 0) || (op == 0x92 && pp == 3 && wide))
        {
            let m = self.byte()?;
            ensure!(
                self.r() == 0 && ((op == 0x90 && m < 192) || (op == 0x92 && m >= 192)),
                "unsupported KMOV form"
            );
            let k = Operand::Register {
                name: super::evex::MASK[usize::from(m >> 3 & 7)],
                bits: 64,
            };
            return Ok((
                if wide { "kmovq" } else { "kmovw" },
                vec![k, self.rm(m, if wide { 64 } else { 16 })?],
                next,
            ));
        }
        // Scalar BMI2 uses VEX.W for GPR width. The vvvv source is
        // the data for PEXT/PDEP, the count for the variable shifts.
        let scalar = match (map, pp, op) {
            (2, 0, 0xf2) => Some("andn"),
            (2, 0, 0xf5) => Some("bzhi"),
            (2, 2, 0xf5) => Some("pext"),
            (2, 3, 0xf5) => Some("pdep"),
            (2, 1, 0xf7) => Some("shlx"),
            (2, 2, 0xf7) => Some("sarx"),
            (2, 3, 0xf7) => Some("shrx"),
            (3, 3, 0xf0) => Some("rorx"),
            _ => None,
        };
        if let Some(name) = scalar {
            ensure!(control & 4 == 0, "BMI2 requires VEX.L=0");
            let w = if wide { 64 } else { 32 };
            let m = self.byte()?;
            let dst = self.reg_field(m, w);
            let rm = self.rm(m, w)?;
            let operands = match name {
                "pext" | "pdep" | "andn" => vec![dst, self.reg(src, w), rm],
                "rorx" => {
                    ensure!(src == 0, "reserved RORX vvvv field");
                    vec![dst, rm, self.immediate(8, false)?]
                }
                _ => vec![dst, rm, self.reg(src, w)],
            };
            return Ok((name, operands, next));
        }
        // Scalar conversions and moves have different GPR, XMM and
        // memory widths. A memory move reserves vvvv, a register move
        // uses it to supply the upper lanes.
        if map == 1 && matches!(pp, 2 | 3) && matches!(op, 0x10 | 0x11 | 0x2a | 0x2c | 0x2d) {
            ensure!(bits == 128, "unsupported scalar VEX length");
            let m = self.byte()?;
            let mem = if pp == 2 { 32 } else { 64 };
            let int = if wide { 64 } else { 32 };
            let name = match (op, pp) {
                (0x2a, 2) => "vcvtsi2ss",
                (0x2a, _) => "vcvtsi2sd",
                (0x2c, 2) => "vcvttss2si",
                (0x2c, _) => "vcvttsd2si",
                (0x2d, 2) => "vcvtss2si",
                (0x2d, _) => "vcvtsd2si",
                (_, 2) => "vmovss",
                _ => "vmovsd",
            };
            let args = match op {
                0x2a => vec![self.reg_field(m, 128), self.reg(src, 128), self.rm(m, int)?],
                0x2c | 0x2d => {
                    ensure!(src == 0, "reserved conversion vvvv");
                    vec![
                        self.reg_field(m, int),
                        self.rm(m, if m >= 0xc0 { 128 } else { mem })?,
                    ]
                }
                _ => {
                    let reg = self.reg_field(m, 128);
                    let rm = self.rm(m, if m >= 0xc0 { 128 } else { mem })?;
                    let (dst, other) = if op == 0x10 { (reg, rm) } else { (rm, reg) };
                    if m >= 0xc0 {
                        vec![dst, self.reg(src, 128), other]
                    } else {
                        ensure!(src == 0, "reserved memory move vvvv");
                        vec![dst, other]
                    }
                }
            };
            return Ok((name, args, next));
        }
        // Non-destructive forms encode the first source in vvvv.
        let binary = match (map, pp, op) {
            (1, 1, 0x14) => Some("vunpcklpd"),
            (1, 1, 0x15) => Some("vunpckhpd"),
            (1, 1, 0x58) => Some("vaddpd"),
            (1, 1, 0x59) => Some("vmulpd"),
            (1, 1, 0x5c) => Some("vsubpd"),
            (1, 0, 0x5d) => Some("vminps"),
            (1, 0, 0x5e) => Some("vdivps"),
            (1, 0, 0x5f) => Some("vmaxps"),
            (1, 1, 0x5d) => Some("vminpd"),
            (1, 1, 0x5e) => Some("vdivpd"),
            (1, 1, 0x5f) => Some("vmaxpd"),
            (1, 1, 0x66) => Some("vpcmpgtd"),
            (1, 1, 0x6b) => Some("vpackssdw"),
            (1, 1, 0x6c) => Some("vpunpcklqdq"),
            (1, 1, 0x6d) => Some("vpunpckhqdq"),
            (1, 1, 0xd5) => Some("vpmullw"),
            (1, 1, 0xd8) => Some("vpsubusb"),
            (1, 1, 0xd9) => Some("vpsubusw"),
            (1, 1, 0xda) => Some("vpminub"),
            (1, 1, 0xe0) => Some("vpavgb"),
            (1, 1, 0xe3) => Some("vpavgw"),
            (1, 1, 0xf5) => Some("vpmaddwd"),
            (1, 1, 0xf8) => Some("vpsubb"),
            (1, 1, 0xf9) => Some("vpsubw"),
            (1, 1, 0xfa) => Some("vpsubd"),
            (1, 1, 0xfb) => Some("vpsubq"),
            (2, 1, 0x02) => Some("vphaddd"),
            (2, 1, 0x04) => Some("vpmaddubsw"),
            (2, 1, 0x0b) => Some("vpmulhrsw"),
            (2, 1, 0x37) => Some("vpcmpgtq"),
            (2, 1, 0x3a) => Some("vpminsd"),
            (2, 1, 0x40) => Some("vpmulld"),
            (2, 1, 0x98) => Some(if wide { "vfmadd132pd" } else { "vfmadd132ps" }),
            (2, 1, 0xa8) => Some(if wide { "vfmadd213pd" } else { "vfmadd213ps" }),
            (2, 1, 0xb8) => Some(if wide { "vfmadd231pd" } else { "vfmadd231ps" }),
            (2, 1, 0xb6) => Some(if wide {
                "vfmaddsub231pd"
            } else {
                "vfmaddsub231ps"
            }),
            (3, 1, 0x02) if !wide => Some("vpblendd"),
            (3, 1, 0x0e) if !wide => Some("vpblendw"),
            (3, 1, 0x46) if !wide && bits == 256 => Some("vperm2i128"),
            (1, 0, 0x14) => Some("vunpcklps"),
            (1, 0, 0x15) => Some("vunpckhps"),
            (1, 0, 0x54) => Some("vandps"),
            (1, 0, 0x55) => Some("vandnps"),
            (1, 0, 0x56) => Some("vorps"),
            (1, 0, 0x57) => Some("vxorps"),
            (1, 1, 0x57) => Some("vxorpd"),
            (1, 0, 0x58) => Some("vaddps"),
            (1, 0, 0x59) => Some("vmulps"),
            (1, 0, 0x5c) => Some("vsubps"),
            (1, 0, 0xc6) => Some("vshufps"),
            (1, 1, 0xc6) => Some("vshufpd"),
            (1, 1, 0x60) => Some("vpunpcklbw"),
            (1, 1, 0x61) => Some("vpunpcklwd"),
            (1, 1, 0x62) => Some("vpunpckldq"),
            (1, 1, 0x68) => Some("vpunpckhbw"),
            (1, 1, 0x69) => Some("vpunpckhwd"),
            (1, 1, 0x74) => Some("vpcmpeqb"),
            (1, 1, 0x75) => Some("vpcmpeqw"),
            (1, 1, 0x76) => Some("vpcmpeqd"),
            (1, 1, 0xfd) => Some("vpaddw"),
            (1, 1, 0xfe) => Some("vpaddd"),
            (1, 1, 0xd4) => Some("vpaddq"),
            (1, 1, 0xfc) => Some("vpaddb"),
            (1, 1, 0xdb) => Some("vpand"),
            (1, 1, 0xeb) => Some("vpor"),
            (1, 1, 0xef) => Some("vpxor"),
            (1, 1, 0x6a) => Some("vpunpckhdq"),
            (1, 1, 0x67) => Some("vpackuswb"),
            (1, 1, 0xf6) => Some("vpsadbw"),
            (2, 1, 0xdc) if !wide => Some("vaesenc"),
            (2, 1, 0xdd) if !wide => Some("vaesenclast"),
            (3, 1, 0x44) if !wide => Some("vpclmulqdq"),
            (2, 1, 0x00) => Some("vpshufb"),
            (2, 1, 0x2b) => Some("vpackusdw"),
            (3, 1, 0x0f) if !wide => Some("vpalignr"),
            _ => None,
        };
        if let Some(name) = binary {
            let m = self.byte()?;
            let mut args = vec![
                self.reg_field(m, bits),
                self.reg(src, bits),
                self.rm(m, bits)?,
            ];
            if map == 3 || op == 0xc6 {
                args.push(self.immediate(8, false)?);
            }
            return Ok((name, args, next));
        }
        match (map, pp, op) {
            (1, 1, 0x71..=0x73) => {
                let m = self.byte()?;
                ensure!(m >= 0xc0, "expected VEX shift register");
                let name = match (op, (m >> 3) & 7) {
                    (0x71, 2) => "vpsrlw",
                    (0x72, 2) => "vpsrld",
                    (0x73, 2) => "vpsrlq",
                    (0x73, 3) => "vpsrldq",
                    (0x71, 4) => "vpsraw",
                    (0x72, 4) => "vpsrad",
                    (0x71, 6) => "vpsllw",
                    (0x72, 6) => "vpslld",
                    (0x73, 6) => "vpsllq",
                    (0x73, 7) => "vpslldq",
                    _ => bail!("unsupported VEX shift"),
                };
                return Ok((
                    name,
                    vec![
                        self.reg(src, bits),
                        self.rm(m, bits)?,
                        self.immediate(8, false)?,
                    ],
                    next,
                ));
            }
            (3, 1, 0x38) if !wide && bits == 256 => {
                let m = self.byte()?;
                return Ok((
                    "vinserti128",
                    vec![
                        self.reg_field(m, bits),
                        self.reg(src, bits),
                        self.rm(m, 128)?,
                        self.immediate(8, false)?,
                    ],
                    next,
                ));
            }
            (3, 1, 0x22) if bits == 128 => {
                let m = self.byte()?;
                return Ok((
                    if wide { "vpinsrq" } else { "vpinsrd" },
                    vec![
                        self.reg_field(m, 128),
                        self.reg(src, 128),
                        self.rm(m, if wide { 64 } else { 32 })?,
                        self.immediate(8, false)?,
                    ],
                    next,
                ));
            }
            _ => {}
        }
        ensure!(src == 0, "unsupported VEX source or reserved vvvv");
        let (name, args) = match (map, pp, op) {
            (1, 0, 0x5b) => ("vcvtdq2ps", self.two_operands(bits, bits, true)?),
            (1, 1, 0x5b) => ("vcvtps2dq", self.two_operands(bits, bits, true)?),
            (1, 2, 0x5b) => ("vcvttps2dq", self.two_operands(bits, bits, true)?),
            (1, 3, 0x12) => {
                let m = self.byte()?;
                (
                    "vmovddup",
                    vec![
                        self.reg_field(m, bits),
                        self.rm(m, if m < 0xc0 && bits == 128 { 64 } else { bits })?,
                    ],
                )
            }
            (2, 1, 0x13) if !wide => {
                let m = self.byte()?;
                (
                    "vcvtph2ps",
                    vec![
                        self.reg_field(m, bits),
                        self.rm(m, if m >= 0xc0 { 128 } else { bits / 2 })?,
                    ],
                )
            }
            (3, 1, 0x08 | 0x09) if !wide => {
                let mut args = self.two_operands(bits, bits, true)?;
                args.push(self.immediate(8, false)?);
                (if op == 8 { "vroundps" } else { "vroundpd" }, args)
            }
            (3, 1, 0x00) if wide && bits == 256 => {
                let mut args = self.two_operands(256, 256, true)?;
                args.push(self.immediate(8, false)?);
                ("vpermq", args)
            }
            (1, 0, 0x77) => (
                if bits == 128 {
                    "vzeroupper"
                } else {
                    "vzeroall"
                },
                vec![],
            ),
            (1, 1, 0x6e | 0x7e) if bits == 128 => (
                if wide { "vmovq" } else { "vmovd" },
                self.two_operands(128, if wide { 64 } else { 32 }, op == 0x6e)?,
            ),
            (1, 1, 0xd7) => {
                let m = self.byte()?;
                ensure!(m >= 0xc0, "expected vector register for vpmovmskb");
                ("vpmovmskb", vec![self.reg_field(m, 32), self.rm(m, bits)?])
            }
            (1, 1..=3, 0x70) => {
                let mut args = self.two_operands(bits, bits, true)?;
                args.push(self.immediate(8, false)?);
                (
                    match pp {
                        1 => "vpshufd",
                        2 => "vpshufhw",
                        _ => "vpshuflw",
                    },
                    args,
                )
            }
            (1, 2, 0x12 | 0x16) => (
                if op == 0x12 { "vmovsldup" } else { "vmovshdup" },
                self.two_operands(bits, bits, true)?,
            ),
            (2, 1, 0x17) if !wide => ("vptest", self.two_operands(bits, bits, true)?),
            (1, 2, 0x7e) | (1, 1, 0xd6) if bits == 128 => {
                let m = self.byte()?;
                let reg = self.reg_field(m, 128);
                let rm = self.rm(m, if m >= 0xc0 { 128 } else { 64 })?;
                (
                    "vmovq",
                    if op == 0x7e {
                        vec![reg, rm]
                    } else {
                        vec![rm, reg]
                    },
                )
            }
            (2, 1, 0x18 | 0x19 | 0x78 | 0x79 | 0x58 | 0x59 | 0x5a | 0x32 | 0x35) if !wide => {
                let m = self.byte()?;
                let (name, mem_bits) = match op {
                    0x18 => ("vbroadcastss", 32),
                    0x19 => {
                        ensure!(bits == 256, "invalid vbroadcastsd");
                        ("vbroadcastsd", 64)
                    }
                    0x78 => ("vpbroadcastb", 8),
                    0x79 => ("vpbroadcastw", 16),
                    0x58 => ("vpbroadcastd", 32),
                    0x59 => ("vpbroadcastq", 64),
                    0x5a => {
                        ensure!(bits == 256 && m < 0xc0, "invalid vbroadcasti128");
                        ("vbroadcasti128", 128)
                    }
                    0x32 => ("vpmovzxbq", bits / 8),
                    _ => ("vpmovzxdq", bits / 2),
                };
                (
                    name,
                    vec![
                        self.reg_field(m, bits),
                        self.rm(m, if m >= 0xc0 { 128 } else { mem_bits })?,
                    ],
                )
            }
            (3, 1, 0x39) if !wide && bits == 256 => {
                let mut args = self.two_operands(256, 128, false)?;
                args.push(self.immediate(8, false)?);
                ("vextracti128", args)
            }
            _ => {
                let name = match (map, pp, op) {
                    (1, 0, 0x10 | 0x11) => "vmovups",
                    (1, 0, 0x28 | 0x29) => "vmovaps",
                    (1, 1, 0x10 | 0x11) => "vmovupd",
                    (1, 1, 0x28 | 0x29) => "vmovapd",
                    (1, 1, 0x6f | 0x7f) => "vmovdqa",
                    (1, 2, 0x6f | 0x7f) => "vmovdqu",
                    _ => bail!("unsupported VEX map {map} pp {pp} opcode {op:02x}"),
                };
                (
                    name,
                    self.two_operands(bits, bits, matches!(op, 0x10 | 0x28 | 0x6f))?,
                )
            }
        };
        Ok((name, args, next))
    }
}

// Canonical VEX forms used next to EVEX in mixed-width code. The
// decoder is the final check on every operand, including reserved bits.
pub(super) fn encode(i: &super::Decoded, wide_disp: bool) -> Result<super::encode::Encoded> {
    use super::{decode_typed, encode::Encoded, integer_view};
    use Operand::*;
    use anyhow::Context;
    let mut ops = i.operands.as_slice();
    let imm = if let [
        rest @ ..,
        Immediate {
            raw,
            encoded_bits: 8,
            sign_extended: false,
        },
    ] = ops
    {
        ops = rest;
        Some(u8::try_from(*raw)?)
    } else {
        None
    };
    let n = |op: &Operand| -> Result<u8> {
        let Register { name, bits } = *op else {
            bail!("register expected")
        };
        let id = match bits {
            128 => super::XMM.iter().position(|&x| x == name),
            256 => super::YMM.iter().position(|&x| x == name),
            64 if name.starts_with('k') => super::evex::MASK.iter().position(|&x| x == name),
            _ => integer_view(name, bits).map(|x| x.0),
        };
        Ok(id.context("unknown VEX register")? as u8)
    };
    let long = ops
        .iter()
        .any(|op| matches!(op, Register { bits: 256, .. }));
    let (map, pp, op, field, src, rm) = match (i.mnemonic, ops) {
        ("vzeroupper", []) if imm.is_none() => {
            return Ok(Encoded {
                bytes: vec![197, 248, 119],
                field: None,
            });
        }
        ("kmovw" | "kmovq", [dst, src]) => {
            let gpr = matches!(src, Register { .. });
            (
                1,
                if i.mnemonic == "kmovw" {
                    0
                } else if gpr {
                    131
                } else {
                    128
                },
                if gpr { 146 } else { 144 },
                n(dst)?,
                0,
                src,
            )
        }
        ("vmovdqu" | "vmovdqa", [a, b]) => {
            let pp = if i.mnemonic == "vmovdqa" { 1 } else { 2 };
            if matches!(a, Memory { .. }) {
                (1, pp, 127, n(b)?, 0, a)
            } else {
                (1, pp, 111, n(a)?, 0, b)
            }
        }
        ("vmovd" | "vmovq", [a, b]) => {
            let pp = if i.mnemonic == "vmovq" { 129 } else { 1 };
            if matches!(a, Register { bits: 128, .. }) {
                (1, pp, 110, n(a)?, 0, b)
            } else {
                (1, pp, 126, n(b)?, 0, a)
            }
        }
        ("vpslldq" | "vpsrldq", [a, b]) => (
            1,
            1,
            115,
            if i.mnemonic == "vpslldq" { 7 } else { 3 },
            n(a)?,
            b,
        ),
        (name, [dst, a, b]) => {
            let (map, op) = match name {
                "vpclmulqdq" => (3, 68),
                "vaesenc" => (2, 220),
                "vaesenclast" => (2, 221),
                "vpxor" => (1, 239),
                "vpand" => (1, 219),
                "vpaddd" => (1, 254),
                "vpshufb" => (2, 0),
                _ => bail!("unsupported VEX instruction"),
            };
            (map, 1, op, n(dst)?, n(a)?, b)
        }
        _ => bail!("unsupported VEX operands"),
    };
    let (ext, body, field_pc) = match *rm {
        Memory { bits, .. } => {
            super::encode::vector_memory(field & 7, *rm, bits, wide_disp, false)?
        }
        _ => {
            let r = n(rm)?;
            (r >> 3, vec![192 | ((field & 7) << 3) | (r & 7)], None)
        }
    };
    let p = map | ((!field & 8) << 4) | ((!ext & 3) << 5);
    let q = pp | ((!src & 15) << 3) | (u8::from(long) << 2);
    let mut bytes = if map == 1 && ext == 0 && pp & 128 == 0 {
        vec![197, (p & 128) | q]
    } else {
        vec![196, p, q]
    };
    bytes.push(op);
    let field = field_pc.map(|x| x + bytes.len());
    bytes.extend(body);
    bytes.extend(imm);
    let check = decode_typed(&bytes, 0)?;
    ensure!(
        usize::from(check.len) == bytes.len()
            && check.operands == i.operands
            && check.mnemonic == i.mnemonic
            && check.flow == i.flow,
        "VEX round-trip mismatch"
    );
    Ok(Encoded { bytes, field })
}
