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

// Two-operand VEX forms with reserved vvvv, a ModRM.reg destination,
// and optionally an imm8. Widths refer to the source. Narrow memory
// sources still use XMM for a register operand.
#[derive(Clone, Copy)]
enum Source {
    Full,
    Control,
    Mask,
    Narrow(u16),
    Fraction(u16),
    Duplicate,
    BroadcastDouble,
    BroadcastBlock,
}

// Decode and encode share one row. Decode-only rows still reserve their
// mnemonic, even when the same operand shape is supported for another opcode.
macro_rules! forms {
    ($decode:ident, $encode_fn:ident, $source:ident; $($map:literal $pp:literal $op:literal $wide:tt $bits:tt $name:literal $encode:literal => $form:expr;)*) => {
        fn $decode(map: u8, pp: u8, op: u8, wide: bool, bits: u16) -> Option<(&'static str, $source)> {
            use $source::*;
            match (map, pp, op, wide, bits) {
                $(($map, $pp, $op, $wide, $bits) => Some(($name, $form)),)*
                _ => None,
            }
        }

        fn $encode_fn(name: &str) -> Option<(u8, u8, u8)> {
            match name {
                $($name => $encode.then_some(($map, $pp, $op)),)*
                _ => None,
            }
        }
    };
}

// Map, pp, opcode, W and vector length (_ accepts either), mnemonic,
// selected-encoder support and source rule. Encodable rows canonicalize W=0.
forms! { decode_unary, unary_encoding, Source;
    1 0 0x2e false 128 "vucomiss"       true  => Narrow(32);
    1 1 0x2e false 128 "vucomisd"       true  => Narrow(64);
    1 0 0x2f false 128 "vcomiss"        true  => Narrow(32);
    1 1 0x2f false 128 "vcomisd"        true  => Narrow(64);
    1 0 0x50 _     _   "vmovmskps"      true  => Mask;
    1 1 0x50 _     _   "vmovmskpd"      true  => Mask;
    1 0 0x5b _     _   "vcvtdq2ps"      true  => Full;
    1 1 0x5b _     _   "vcvtps2dq"      false => Full;
    1 2 0x5b _     _   "vcvttps2dq"     true  => Full;
    1 2 0x12 _     _   "vmovsldup"      false => Full;
    1 2 0x16 _     _   "vmovshdup"      false => Full;
    1 3 0x12 _     _   "vmovddup"       false => Duplicate;
    1 1 0x70 _     _   "vpshufd"        true  => Control;
    1 2 0x70 _     _   "vpshufhw"       false => Control;
    1 3 0x70 _     _   "vpshuflw"       false => Control;
    1 1 0xd7 _     _   "vpmovmskb"      true  => Mask;
    1 1 0xe6 false 128 "vcvttpd2dq"     true  => Full;
    1 2 0xe6 _     _   "vcvtdq2pd"      true  => Fraction(2);
    1 3 0xe6 false 128 "vcvtpd2dq"      true  => Full;
    2 1 0x0e false _   "vtestps"        true  => Full;
    2 1 0x13 false _   "vcvtph2ps"      false => Fraction(2);
    2 1 0x17 false _   "vptest"         false => Full;
    2 1 0x18 false _   "vbroadcastss"   true  => Narrow(32);
    2 1 0x19 false _   "vbroadcastsd"   false => BroadcastDouble;
    2 1 0x25 false _   "vpmovsxdq"      true  => Fraction(2);
    2 1 0x32 false _   "vpmovzxbq"      false => Fraction(8);
    2 1 0x35 false _   "vpmovzxdq"      true  => Fraction(2);
    2 1 0x58 false _   "vpbroadcastd"   true  => Narrow(32);
    2 1 0x59 false _   "vpbroadcastq"   true  => Narrow(64);
    2 1 0x5a false _   "vbroadcasti128" false => BroadcastBlock;
    2 1 0x78 false _   "vpbroadcastb"   false => Narrow(8);
    2 1 0x79 false _   "vpbroadcastw"   false => Narrow(16);
    3 1 0x00 true  256 "vpermq"         false => Control;
    3 1 0x04 false _   "vpermilps"      true  => Control;
    3 1 0x08 false _   "vroundps"       true  => Control;
    3 1 0x09 false _   "vroundpd"       false => Control;
}

// Forms with a vvvv source and a nonuniform right operand or control.
enum Rhs {
    Full,
    Scalar(u16),
    RegisterOnly,
    Control,
    ScalarControl(u64),
    Predicate,
    Blend,
    Insert(u16),
}

forms! { decode_binary, binary_encoding, Rhs;
    1 3 0xc2 false 128 "vcmpsd"      true  => ScalarControl(7);
    3 1 0x0b false 128 "vroundsd"    true  => ScalarControl(3);
    1 0 0x16 false 128 "vmovlhps"    true  => RegisterOnly;
    1 1 0x7c false 128 "vhaddpd"     true  => Full;
    3 1 0x02 false _   "vpblendd"    false => Control;
    3 1 0x0e false _   "vpblendw"    false => Control;
    3 1 0x0c false _   "vblendps"    true  => Control;
    3 1 0x06 false 256 "vperm2f128"  true  => Control;
    3 1 0x46 false 256 "vperm2i128"  false => Control;
    1 0 0xc2 _     _   "vcmpps"      true  => Predicate;
    3 1 0x4a false _   "vblendvps"   false => Blend;
    1 0 0xc6 _     _   "vshufps"     true  => Control;
    1 1 0xc6 _     _   "vshufpd"     true  => Control;
    2 1 0xdc false _   "vaesenc"     true  => Full;
    2 1 0xdd false _   "vaesenclast" true  => Full;
    3 1 0x44 false _   "vpclmulqdq"  true  => Control;
    3 1 0x0f false _   "vpalignr"    false => Control;
    3 1 0x18 false 256 "vinsertf128" true  => Insert(128);
    3 1 0x38 false 256 "vinserti128" false => Insert(128);
    3 1 0x22 false 128 "vpinsrd"     false => Insert(32);
    3 1 0x22 true  128 "vpinsrq"     false => Insert(64);
}

// VEX uses vvvv for the destination and ModRM.reg for the group digit.
use super::sse::VEX_SHIFTS as SHIFTS;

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
        let binary = if let Some((name, mem)) = decode_scalar(map, pp | (u8::from(wide) << 7), op) {
            ensure!(bits == 128, "unsupported scalar VEX length");
            Some((name, Rhs::Scalar(mem)))
        } else {
            decode_binary(map, pp, op, wide, bits)
                .or_else(|| decode_packed(map, pp, op, wide).map(|name| (name, Rhs::Full)))
        };
        if let Some((name, rhs)) = binary {
            use Rhs::*;
            let m = self.byte()?;
            let width = match rhs {
                Scalar(mem) if m < 192 => mem,
                ScalarControl(_) if m < 192 => 64,
                RegisterOnly if m < 192 => bail!("VMOVLHPS requires register operands"),
                Insert(width) => width,
                _ => bits,
            };
            let mut args = vec![
                self.reg_field(m, bits),
                self.reg(src, bits),
                self.rm(m, width)?,
            ];
            match rhs {
                Blend => {
                    // The fourth register is encoded in imm8[7:4].
                    let control = self.byte()?;
                    ensure!(control & 15 == 0, "noncanonical VBLENDVPS control");
                    args.push(self.reg(usize::from(control >> 4), bits));
                }
                Control | Insert(_) | ScalarControl(_) | Predicate => {
                    let control = self.immediate(8, false)?;
                    if let ScalarControl(max) = rhs {
                        ensure!(
                            matches!(control, Operand::Immediate { raw, .. } if raw <= max),
                            "unsupported scalar control"
                        );
                    } else if matches!(rhs, Predicate) {
                        ensure!(
                            matches!(control, Operand::Immediate { raw: 0..=7, .. }),
                            "unsupported VCMPPS predicate"
                        );
                    }
                    args.push(control);
                }
                Full | Scalar(_) | RegisterOnly => {}
            }
            return Ok((name, args, next));
        }
        if let (1, 1, 0x71..=0x73) = (map, pp, op) {
            let m = self.byte()?;
            ensure!(m >= 0xc0, "expected VEX shift register");
            let Some(&(_, _, name, _)) = SHIFTS
                .iter()
                .find(|&&(opcode, digit, _, _)| opcode == op && digit == (m >> 3) & 7)
            else {
                bail!("unsupported VEX shift");
            };
            let args = vec![
                self.reg(src, bits),
                self.rm(m, bits)?,
                self.immediate(8, false)?,
            ];
            return Ok((name, args, next));
        }
        ensure!(src == 0, "unsupported VEX source or reserved vvvv");
        if let Some((name, source)) = decode_unary(map, pp, op, wide, bits) {
            use Source::*;
            let m = self.byte()?;
            let reg = m >= 0xc0;
            let (dst, rm) = match source {
                Full | Control => (bits, bits),
                Mask => {
                    if op == 0xd7 {
                        ensure!(reg, "expected vector register for vpmovmskb");
                    } else {
                        ensure!(reg, "VMOVMSK requires register source");
                    }
                    (32, bits)
                }
                Narrow(width) => (bits, if reg { 128 } else { width }),
                Fraction(divisor) => (bits, if reg { 128 } else { bits / divisor }),
                Duplicate => (bits, if !reg && bits == 128 { 64 } else { bits }),
                BroadcastDouble => {
                    ensure!(bits == 256, "invalid vbroadcastsd");
                    (bits, if reg { 128 } else { 64 })
                }
                BroadcastBlock => {
                    ensure!(bits == 256 && !reg, "invalid vbroadcasti128");
                    (bits, 128)
                }
            };
            let mut args = vec![self.reg_field(m, dst), self.rm(m, rm)?];
            if matches!(source, Control) {
                args.push(self.immediate(8, false)?);
            }
            return Ok((name, args, next));
        }
        let (name, args) = match (map, pp, op) {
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
        ("vextractf128", [dst, src]) => (3, 1, 0x19, n(src)?, 0, dst),
        ("vextracti128", [dst, src]) => (3, 1, 0x39, n(src)?, 0, dst),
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
        ("vcvtss2si" | "vcvttsd2si", [dst, src]) => {
            let (pp, op) = if i.mnemonic == "vcvtss2si" {
                (2, 0x2d)
            } else {
                (3, 0x2c)
            };
            let w = matches!(dst, Register { bits: 64, .. });
            (1, pp | (u8::from(w) << 7), op, n(dst)?, 0, src)
        }
        ("vcvtsi2ss", [dst, a, b]) => {
            let w = matches!(b, Register { bits: 64, .. } | Memory { bits: 64, .. });
            (1, 2 | (u8::from(w) << 7), 0x2a, n(dst)?, n(a)?, b)
        }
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
        ("vblendvps", [dst, a, b, mask]) if imm.is_none() => {
            imm = Some(n(mask)? << 4);
            (3, 1, 0x4a, n(dst)?, n(a)?, b)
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
        (name, [dst, src]) => {
            if let Some((map, pp, op)) = unary_encoding(name) {
                (map, pp, op, n(dst)?, 0, src)
            } else {
                let &(op, field, _, _) = SHIFTS
                    .iter()
                    .find(|&&(_, _, mnemonic, emit)| emit && mnemonic == name)
                    .context("unsupported VEX operands")?;
                (1, 1, op, field, n(dst)?, src)
            }
        }
        (name, [dst, a, b]) => {
            let (map, pp, opcode) = scalar_encoding(name)
                .or_else(|| packed_encoding(name))
                .or_else(|| binary_encoding(name))
                .context("unsupported VEX instruction")?;
            (map, pp, opcode, n(dst)?, n(a)?, b)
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
