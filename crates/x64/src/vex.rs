//! VEX.128/256 subset. Only the forms below accept a non-reserved vvvv field.
use super::{Flow, Operand, Reader};
use anyhow::{Result, bail, ensure};

// Canonical VEX.L=0 scalar operations. Each row gives the opcode map,
// packed W | pp bits, opcode, mnemonic and width of the memory source.
// Register sources are always XMM. The encoder uses the same keys.
macro_rules! scalar_forms {
    ($($map:literal $pp:literal $op:literal $name:literal $width:literal;)*) => {
        fn decode_scalar(map: u8, pp: u8, op: u8) -> Option<(&'static str, u16)> {
            match (map, pp, op) {
                $(($map, $pp, $op) => Some(($name, $width)),)*
                _ => None,
            }
        }

        fn scalar_encoding(name: &str) -> Option<(u8, u8, u8)> {
            match name {
                $($name => Some(($map, $pp, $op)),)*
                _ => None,
            }
        }

        #[cfg(test)]
        const SCALARS: &[(u8, u8, u8, &str, u16)] = &[$(($map, $pp, $op, $name, $width),)*];
    };
}

scalar_forms! {
    1 0x02 0x58 "vaddss" 32;
    1 0x02 0x59 "vmulss" 32;
    1 0x02 0x5c "vsubss" 32;
    1 0x02 0x5e "vdivss" 32;
    1 0x02 0x5f "vmaxss" 32;
    1 0x03 0x58 "vaddsd" 64;
    1 0x03 0x59 "vmulsd" 64;
    1 0x03 0x5c "vsubsd" 64;
    1 0x03 0x5e "vdivsd" 64;
    2 0x01 0x99 "vfmadd132ss" 32;
    2 0x01 0xa9 "vfmadd213ss" 32;
    2 0x01 0xb9 "vfmadd231ss" 32;
    2 0x01 0x9b "vfmsub132ss" 32;
    2 0x01 0xab "vfmsub213ss" 32;
    2 0x01 0xbb "vfmsub231ss" 32;
    2 0x01 0x9d "vfnmadd132ss" 32;
    2 0x01 0xad "vfnmadd213ss" 32;
    2 0x01 0xbd "vfnmadd231ss" 32;
    2 0x81 0x99 "vfmadd132sd" 64;
    2 0x81 0xa9 "vfmadd213sd" 64;
    2 0x81 0xb9 "vfmadd231sd" 64;
    2 0x81 0x9b "vfmsub132sd" 64;
    2 0x81 0xab "vfmsub213sd" 64;
    2 0x81 0xbb "vfmsub231sd" 64;
    2 0x81 0x9d "vfnmadd132sd" 64;
    2 0x81 0xad "vfnmadd213sd" 64;
    2 0x81 0xbd "vfnmadd231sd" 64;
}

// Packed reg, vvvv, reg/mem forms use the same vector width throughout.
// A second mnemonic selects the W=1 FMA operation. Single-name rows
// ignore W on input and emit canonical W=0.
macro_rules! packed_forms {
    ($($map:literal $pp:literal $op:literal $name:literal $($double:literal)?;)*) => {
        fn decode_packed(map: u8, pp: u8, op: u8, wide: bool) -> Option<&'static str> {
            match (map, pp, op, wide) {
                $(
                    $(($map, $pp, $op, true) => Some($double),)?
                    ($map, $pp, $op, _) => Some($name),
                )*
                _ => None,
            }
        }

        fn packed_encoding(name: &str) -> Option<(u8, u8, u8)> {
            match name {
                $(
                    $name => Some(($map, $pp, $op)),
                    $($double => Some(($map, $pp | 0x80, $op)),)?
                )*
                _ => None,
            }
        }

        #[cfg(test)]
        const PACKED: &[(u8, u8, u8, &str)] = &[
            $(($map, $pp, $op, $name), $(($map, $pp | 0x80, $op, $double),)?)*
        ];
    };
}

packed_forms! {
    1 0 0x14 "vunpcklps";
    1 0 0x15 "vunpckhps";
    1 0 0x54 "vandps";
    1 0 0x55 "vandnps";
    1 0 0x56 "vorps";
    1 0 0x57 "vxorps";
    1 0 0x58 "vaddps";
    1 0 0x59 "vmulps";
    1 0 0x5c "vsubps";
    1 0 0x5d "vminps";
    1 0 0x5e "vdivps";
    1 0 0x5f "vmaxps";
    1 1 0x14 "vunpcklpd";
    1 1 0x15 "vunpckhpd";
    1 1 0x54 "vandpd";
    1 1 0x55 "vandnpd";
    1 1 0x56 "vorpd";
    1 1 0x57 "vxorpd";
    1 1 0x58 "vaddpd";
    1 1 0x59 "vmulpd";
    1 1 0x5c "vsubpd";
    1 1 0x5d "vminpd";
    1 1 0x5e "vdivpd";
    1 1 0x5f "vmaxpd";
    1 1 0x60 "vpunpcklbw";
    1 1 0x61 "vpunpcklwd";
    1 1 0x62 "vpunpckldq";
    1 1 0x66 "vpcmpgtd";
    1 1 0x67 "vpackuswb";
    1 1 0x68 "vpunpckhbw";
    1 1 0x69 "vpunpckhwd";
    1 1 0x6a "vpunpckhdq";
    1 1 0x6b "vpackssdw";
    1 1 0x6c "vpunpcklqdq";
    1 1 0x6d "vpunpckhqdq";
    1 1 0x74 "vpcmpeqb";
    1 1 0x75 "vpcmpeqw";
    1 1 0x76 "vpcmpeqd";
    1 1 0xd4 "vpaddq";
    1 1 0xd5 "vpmullw";
    1 1 0xd8 "vpsubusb";
    1 1 0xd9 "vpsubusw";
    1 1 0xda "vpminub";
    1 1 0xdb "vpand";
    1 1 0xe0 "vpavgb";
    1 1 0xe3 "vpavgw";
    1 1 0xeb "vpor";
    1 1 0xef "vpxor";
    1 1 0xf4 "vpmuludq";
    1 1 0xf5 "vpmaddwd";
    1 1 0xf6 "vpsadbw";
    1 1 0xf8 "vpsubb";
    1 1 0xf9 "vpsubw";
    1 1 0xfa "vpsubd";
    1 1 0xfb "vpsubq";
    1 1 0xfc "vpaddb";
    1 1 0xfd "vpaddw";
    1 1 0xfe "vpaddd";
    2 1 0x00 "vpshufb";
    2 1 0x02 "vphaddd";
    2 1 0x04 "vpmaddubsw";
    2 1 0x0b "vpmulhrsw";
    2 1 0x29 "vpcmpeqq";
    2 1 0x2b "vpackusdw";
    2 1 0x37 "vpcmpgtq";
    2 1 0x39 "vpminsd";
    2 1 0x3a "vpminuw";
    2 1 0x40 "vpmulld";
    2 1 0x96 "vfmaddsub132ps" "vfmaddsub132pd";
    2 1 0x97 "vfmsubadd132ps" "vfmsubadd132pd";
    2 1 0x98 "vfmadd132ps" "vfmadd132pd";
    2 1 0x9a "vfmsub132ps" "vfmsub132pd";
    2 1 0x9c "vfnmadd132ps" "vfnmadd132pd";
    2 1 0x9e "vfnmsub132ps" "vfnmsub132pd";
    2 1 0xa6 "vfmaddsub213ps" "vfmaddsub213pd";
    2 1 0xa7 "vfmsubadd213ps" "vfmsubadd213pd";
    2 1 0xa8 "vfmadd213ps" "vfmadd213pd";
    2 1 0xaa "vfmsub213ps" "vfmsub213pd";
    2 1 0xac "vfnmadd213ps" "vfnmadd213pd";
    2 1 0xae "vfnmsub213ps" "vfnmsub213pd";
    2 1 0xb6 "vfmaddsub231ps" "vfmaddsub231pd";
    2 1 0xb7 "vfmsubadd231ps" "vfmsubadd231pd";
    2 1 0xb8 "vfmadd231ps" "vfmadd231pd";
    2 1 0xba "vfmsub231ps" "vfmsub231pd";
    2 1 0xbc "vfnmadd231ps" "vfnmadd231pd";
    2 1 0xbe "vfnmsub231ps" "vfnmsub231pd";
}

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
        if map == 1 && op == 0x46 && pp == 0 && bits == 256 && !wide {
            let m = self.byte()?;
            ensure!(
                self.rex == 0 && m >= 192 && src < 8,
                "invalid mask operands"
            );
            let k = |i: usize| Operand::Register {
                name: super::evex::MASK[i],
                bits: 64,
            };
            return Ok((
                "kxnorw",
                vec![k(usize::from((m >> 3) & 7)), k(src), k(usize::from(m & 7))],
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
        if map == 1 && bits == 128 && !wide && op == 0x5a && matches!(pp, 0 | 2 | 3) {
            let m = self.byte()?;
            let dst = self.reg_field(m, 128);
            let mem = if pp == 2 { 32 } else { 64 };
            let rhs = self.rm(m, if m >= 192 { 128 } else { mem })?;
            if pp == 0 {
                ensure!(src == 0, "reserved conversion vvvv");
                return Ok(("vcvtps2pd", vec![dst, rhs], next));
            }
            let name = if pp == 2 { "vcvtss2sd" } else { "vcvtsd2ss" };
            return Ok((name, vec![dst, self.reg(src, 128), rhs], next));
        }
        if self.slot_effects && lead == 0xc5 && control == 0xf8 && op == 0xae {
            let m = self.byte()?;
            ensure!(
                m < 192 && matches!((m >> 3) & 7, 2 | 3) && !self.addr32 && self.segment.is_none(),
                "unsupported VEX MXCSR form"
            );
            let slot = self.rm(m, 32)?;
            let load = m & 8 == 0;
            ensure!(
                matches!(slot, Operand::Memory { base: Some("rsp"), index: None, displacement, .. } if !load || displacement >= 8),
                "unsupported VEX MXCSR slot"
            );
            return Ok((if load { "vldmxcsr" } else { "vstmxcsr" }, vec![slot], next));
        }
        if let Some((name, mem)) = decode_scalar(map, pp | (u8::from(wide) << 7), op) {
            ensure!(bits == 128, "unsupported scalar VEX length");
            let m = self.byte()?;
            return Ok((
                name,
                vec![
                    self.reg_field(m, 128),
                    self.reg(src, 128),
                    self.rm(m, if m >= 192 { 128 } else { mem })?,
                ],
                next,
            ));
        }
        if bits == 128 && !wide {
            let scalar = match (map, pp, op) {
                (1, 3, 0xc2) => Some("vcmpsd"),
                (3, 1, 0x0b) => Some("vroundsd"),
                _ => None,
            };
            if let Some(name) = scalar {
                let m = self.byte()?;
                let mut args = vec![
                    self.reg_field(m, 128),
                    self.reg(src, 128),
                    self.rm(m, if m >= 192 { 128 } else { 64 })?,
                ];
                let control = self.immediate(8, false)?;
                ensure!(
                    matches!(
                        (name, control),
                        ("vcmpsd", Operand::Immediate { raw: 0..=7, .. })
                            | ("vroundsd", Operand::Immediate { raw: 0..=3, .. })
                    ),
                    "unsupported scalar control"
                );
                args.push(control);
                return Ok((name, args, next));
            }
            if (map, pp, op) == (1, 0, 0x16) {
                let m = self.byte()?;
                ensure!(m >= 192, "VMOVLHPS requires register operands");
                return Ok((
                    "vmovlhps",
                    vec![self.reg_field(m, 128), self.reg(src, 128), self.rm(m, 128)?],
                    next,
                ));
            }
        }
        let binary = match (map, pp, op) {
            (1, 1, 0x7c) if bits == 128 && !wide => Some("vhaddpd"),
            (3, 1, 0x02) if !wide => Some("vpblendd"),
            (3, 1, 0x0e) if !wide => Some("vpblendw"),
            (3, 1, 0x0c) if !wide => Some("vblendps"),
            (3, 1, 0x06) if !wide && bits == 256 => Some("vperm2f128"),
            (3, 1, 0x46) if !wide && bits == 256 => Some("vperm2i128"),
            (1, 0, 0xc2) => Some("vcmpps"),
            (3, 1, 0x4a) if !wide => Some("vblendvps"),
            (1, 0, 0xc6) => Some("vshufps"),
            (1, 1, 0xc6) => Some("vshufpd"),
            (2, 1, 0xdc) if !wide => Some("vaesenc"),
            (2, 1, 0xdd) if !wide => Some("vaesenclast"),
            (3, 1, 0x44) if !wide => Some("vpclmulqdq"),
            (3, 1, 0x0f) if !wide => Some("vpalignr"),
            _ => decode_packed(map, pp, op, wide),
        };
        if let Some(name) = binary {
            let m = self.byte()?;
            let mut args = vec![
                self.reg_field(m, bits),
                self.reg(src, bits),
                self.rm(m, bits)?,
            ];
            if name == "vblendvps" {
                // The fourth register is encoded in imm8[7:4].
                let control = self.byte()?;
                ensure!(control & 15 == 0, "noncanonical VBLENDVPS control");
                args.push(self.reg(usize::from(control >> 4), bits));
            } else if name == "vcmpps" {
                let control = self.immediate(8, false)?;
                ensure!(
                    matches!(control, Operand::Immediate { raw: 0..=7, .. }),
                    "unsupported VCMPPS predicate"
                );
                args.push(control);
            } else if map == 3 || op == 0xc6 {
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
            (3, 1, 0x18 | 0x38) if !wide && bits == 256 => {
                let m = self.byte()?;
                return Ok((
                    if op == 0x18 {
                        "vinsertf128"
                    } else {
                        "vinserti128"
                    },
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
        if (map, pp, op) == (1, 1, 0xe6) && bits == 128 && !wide {
            return Ok(("vcvttpd2dq", self.two_operands(128, 128, true)?, next));
        }
        let (name, args) = match (map, pp, op) {
            (1, 0 | 1, 0x50) => {
                let m = self.byte()?;
                ensure!(m >= 192, "VMOVMSK requires register source");
                let name = if pp == 0 { "vmovmskps" } else { "vmovmskpd" };
                (name, vec![self.reg_field(m, 32), self.rm(m, bits)?])
            }
            (2, 1, 0x0e) if !wide => ("vtestps", self.two_operands(bits, bits, true)?),
            (1, 3, 0xe6) if bits == 128 && !wide => {
                ("vcvtpd2dq", self.two_operands(128, 128, true)?)
            }
            (1, 0 | 1, 0x2e | 0x2f) if bits == 128 && !wide => {
                let m = self.byte()?;
                let width = if m >= 0xc0 {
                    128
                } else if pp == 0 {
                    32
                } else {
                    64
                };
                (
                    match (op, pp) {
                        (0x2e, 0) => "vucomiss",
                        (0x2e, _) => "vucomisd",
                        (0x2f, 0) => "vcomiss",
                        _ => "vcomisd",
                    },
                    vec![self.reg_field(m, 128), self.rm(m, width)?],
                )
            }
            (3, 1, 0x16) if bits == 128 => {
                let mut args = self.two_operands(128, if wide { 64 } else { 32 }, false)?;
                args.push(self.immediate(8, false)?);
                (if wide { "vpextrq" } else { "vpextrd" }, args)
            }
            (1, 0, 0x2b) | (1, 1, 0xe7) if self.slot_effects => {
                let args = self.two_operands(bits, bits, false)?;
                ensure!(
                    matches!(args[0], Operand::Memory { .. }),
                    "expected streaming destination"
                );
                (if op == 0x2b { "vmovntps" } else { "vmovntdq" }, args)
            }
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
            (1, 2, 0xe6) => {
                // The input is XMM or half as many bytes as the result.
                let m = self.byte()?;
                (
                    "vcvtdq2pd",
                    vec![
                        self.reg_field(m, bits),
                        self.rm(m, if m >= 0xc0 { 128 } else { bits / 2 })?,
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
            (3, 1, 0x04 | 0x08 | 0x09) if !wide => {
                let mut args = self.two_operands(bits, bits, true)?;
                args.push(self.immediate(8, false)?);
                (
                    match op {
                        4 => "vpermilps",
                        8 => "vroundps",
                        _ => "vroundpd",
                    },
                    args,
                )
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
            (2, 1, 0x18 | 0x19 | 0x78 | 0x79 | 0x58 | 0x59 | 0x5a | 0x25 | 0x32 | 0x35)
                if !wide =>
            {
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
                    0x25 => ("vpmovsxdq", bits / 2),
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
            (3, 1, 0x19 | 0x39) if !wide && bits == 256 => {
                let mut args = self.two_operands(256, 128, false)?;
                args.push(self.immediate(8, false)?);
                (
                    if op == 0x19 {
                        "vextractf128"
                    } else {
                        "vextracti128"
                    },
                    args,
                )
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
    let mut imm = if let [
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
    let long = i.mnemonic == "kxnorw"
        || ops
            .iter()
            .any(|op| matches!(op, Register { bits: 256, .. }));
    let (map, pp, op, field, src, rm) = match (i.mnemonic, ops) {
        ("vpermilps", [dst, src]) => (3, 1, 0x04, n(dst)?, 0, src),
        ("vperm2f128", [dst, a, b]) => (3, 1, 0x06, n(dst)?, n(a)?, b),
        ("vblendps", [dst, a, b]) => (3, 1, 0x0c, n(dst)?, n(a)?, b),
        ("vinsertf128", [dst, a, b]) => (3, 1, 0x18, n(dst)?, n(a)?, b),
        ("vextractf128", [dst, src]) => (3, 1, 0x19, n(src)?, 0, dst),
        ("vextracti128", [dst, src]) => (3, 1, 0x39, n(src)?, 0, dst),
        ("vshufps", [dst, a, b]) => (1, 0, 0xc6, n(dst)?, n(a)?, b),
        ("vshufpd", [dst, a, b]) => (1, 1, 0xc6, n(dst)?, n(a)?, b),
        ("vzeroupper", []) if imm.is_none() => {
            return Ok(Encoded {
                bytes: vec![197, 248, 119],
                field: None,
            });
        }
        ("kxnorw", [dst, a, b]) => (1, 0, 0x46, n(dst)?, n(a)?, b),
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
        ("vstmxcsr", [mem]) => (1, 0, 0xae, 3, 0, mem),
        ("vldmxcsr", [mem]) => (1, 0, 0xae, 2, 0, mem),
        ("vcvtps2pd", [dst, src]) => (1, 0, 0x5a, n(dst)?, 0, src),
        ("vcvtss2sd", [dst, a, b]) => (1, 2, 0x5a, n(dst)?, n(a)?, b),
        ("vcvtsd2ss", [dst, a, b]) => (1, 3, 0x5a, n(dst)?, n(a)?, b),
        ("vcvtss2si", [dst, src]) => (
            1,
            if matches!(dst, Register { bits: 64, .. }) {
                130
            } else {
                2
            },
            0x2d,
            n(dst)?,
            0,
            src,
        ),
        ("vcvtsi2ss", [dst, a, b]) => (
            1,
            if matches!(b, Register { bits: 64, .. } | Memory { bits: 64, .. }) {
                130
            } else {
                2
            },
            0x2a,
            n(dst)?,
            n(a)?,
            b,
        ),
        ("vpshufd", [dst, src]) => (1, 1, 0x70, n(dst)?, 0, src),
        ("vcvtdq2pd", [dst, src]) => (1, 2, 0xe6, n(dst)?, 0, src),
        ("vcomiss" | "vcomisd", [a, b]) => {
            (1, u8::from(i.mnemonic == "vcomisd"), 0x2f, n(a)?, 0, b)
        }
        ("vcmpsd", [dst, a, b]) => (1, 3, 0xc2, n(dst)?, n(a)?, b),
        ("vroundsd", [dst, a, b]) => (3, 1, 0x0b, n(dst)?, n(a)?, b),
        ("vmovlhps", [dst, a, b]) => (1, 0, 0x16, n(dst)?, n(a)?, b),
        ("vhaddpd", [dst, a, b]) => (1, 1, 0x7c, n(dst)?, n(a)?, b),
        ("vcvttpd2dq", [dst, src]) => (1, 1, 0xe6, n(dst)?, 0, src),
        ("vcvttsd2si", [dst, src]) => (
            1,
            if matches!(dst, Register { bits: 64, .. }) {
                131
            } else {
                3
            },
            0x2c,
            n(dst)?,
            0,
            src,
        ),
        ("vcvtpd2dq", [dst, src]) => (1, 3, 0xe6, n(dst)?, 0, src),
        ("vmovsd", [dst @ Memory { .. }, src]) => (1, 3, 0x11, n(src)?, 0, dst),
        ("vmovsd", [dst, src @ Memory { .. }]) => (1, 3, 0x10, n(dst)?, 0, src),
        ("vmovsd", [dst, a, b]) => {
            if i.len == 4 && n(dst)? < 8 && n(b)? >= 8 {
                (1, 3, 0x11, n(b)?, n(a)?, dst)
            } else {
                (1, 3, 0x10, n(dst)?, n(a)?, b)
            }
        }
        ("vmovss", [dst @ Memory { .. }, src]) => (1, 2, 0x11, n(src)?, 0, dst),
        ("vmovss", [dst, src @ Memory { .. }]) => (1, 2, 0x10, n(dst)?, 0, src),
        ("vcvtdq2ps", [dst, src]) => (1, 0, 0x5b, n(dst)?, 0, src),
        ("vcvttps2dq", [dst, src]) => (1, 2, 0x5b, n(dst)?, 0, src),
        ("vroundps", [dst, src]) => (3, 1, 0x08, n(dst)?, 0, src),
        ("vtestps", [a, b]) => (2, 1, 0x0e, n(a)?, 0, b),
        ("vpmovmskb", [dst, src]) => (1, 1, 0xd7, n(dst)?, 0, src),
        ("vmovmskps" | "vmovmskpd", [dst, src]) => (
            1,
            u8::from(i.mnemonic == "vmovmskpd"),
            0x50,
            n(dst)?,
            0,
            src,
        ),
        ("vblendvps", [dst, a, b, mask]) if imm.is_none() => {
            imm = Some(n(mask)? << 4);
            (3, 1, 0x4a, n(dst)?, n(a)?, b)
        }
        ("vpmovsxdq", [dst, src]) => (2, 1, 0x25, n(dst)?, 0, src),
        ("vpmovzxdq", [dst, src]) => (2, 1, 0x35, n(dst)?, 0, src),
        ("vpbroadcastq", [dst, src]) => (2, 1, 0x59, n(dst)?, 0, src),
        ("vpsllq" | "vpsrlq", [dst, src]) => (
            1,
            1,
            0x73,
            if i.mnemonic == "vpsllq" { 6 } else { 2 },
            n(dst)?,
            src,
        ),
        ("vpsllw", [dst, src]) => (1, 1, 0x71, 6, n(dst)?, src),
        ("vpsrld", [dst, src]) => (1, 1, 0x72, 2, n(dst)?, src),
        ("vpslld" | "vpsrad", [dst, src]) => (
            1,
            1,
            0x72,
            if i.mnemonic == "vpslld" { 6 } else { 4 },
            n(dst)?,
            src,
        ),
        ("vpbroadcastd", [dst, src]) => (2, 1, 0x58, n(dst)?, 0, src),
        ("vucomiss" | "vucomisd", [a, b]) => {
            (1, u8::from(i.mnemonic == "vucomisd"), 0x2e, n(a)?, 0, b)
        }
        ("vpextrd" | "vpextrq", [dst, src]) => (
            3,
            if i.mnemonic == "vpextrq" { 0x81 } else { 1 },
            0x16,
            n(src)?,
            0,
            dst,
        ),
        ("vmovntps" | "vmovntdq", [dst @ Memory { .. }, src]) => {
            let (pp, opcode) = if i.mnemonic == "vmovntps" {
                (0, 0x2b)
            } else {
                (1, 0xe7)
            };
            (1, pp, opcode, n(src)?, 0, dst)
        }
        ("vmovaps" | "vmovups" | "vmovapd", [a, b]) => {
            let pp = u8::from(i.mnemonic == "vmovapd");
            let opcode = if i.mnemonic == "vmovups" { 0x10 } else { 0x28 };
            // A high source and low destination fit the two-byte VEX
            // prefix when encoded using the register store direction.
            // Keep the three-byte prefix when it was present on input.
            if matches!(a, Memory { .. })
                || (i.len == 4 && matches!(b, Register { .. }) && n(a)? < 8 && n(b)? >= 8)
            {
                (1, pp, opcode + 1, n(b)?, 0, a)
            } else {
                (1, pp, opcode, n(a)?, 0, b)
            }
        }
        ("vcmpps", [dst, a, b]) => (1, 0, 0xc2, n(dst)?, n(a)?, b),
        ("vbroadcastss", [dst, a]) => (2, 1, 0x18, n(dst)?, 0, a),
        ("vmovdqu" | "vmovdqa", [a, b]) => {
            let pp = if i.mnemonic == "vmovdqa" { 1 } else { 2 };
            if matches!(a, Memory { .. }) {
                (1, pp, 127, n(b)?, 0, a)
            } else {
                (1, pp, 111, n(a)?, 0, b)
            }
        }
        (
            "vmovq",
            [
                a @ Register { bits: 128, .. },
                b @ Register { bits: 128, .. },
            ],
        ) => {
            if i.len == 4 && n(a)? < 8 && n(b)? >= 8 {
                (1, 1, 0xd6, n(b)?, 0, a)
            } else {
                (1, 2, 0x7e, n(a)?, 0, b)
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
            if let Some((map, pp, opcode)) = scalar_encoding(name).or_else(|| packed_encoding(name))
            {
                (map, pp, opcode, n(dst)?, n(a)?, b)
            } else {
                let (map, op) = match name {
                    "vpclmulqdq" => (3, 68),
                    "vaesenc" => (2, 220),
                    "vaesenclast" => (2, 221),
                    _ => bail!("unsupported VEX instruction"),
                };
                (map, 1, op, n(dst)?, n(a)?, b)
            }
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
    let check = if i.is_streaming_store() || i.is_system_effect() {
        super::decode_slot(&bytes, 0)?
    } else {
        decode_typed(&bytes, 0)?
    };
    ensure!(
        usize::from(check.len) == bytes.len()
            && check.operands == i.operands
            && check.mnemonic == i.mnemonic
            && check.flow == i.flow,
        "VEX round-trip mismatch"
    );
    Ok(Encoded { bytes, field })
}

#[cfg(test)]
#[path = "../../../tests/unit/x64/vex.rs"]
mod tests;
