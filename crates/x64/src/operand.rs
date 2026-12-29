//! Explicit operands only. The IR lifter supplies implicit register and flag effects.
use serde::Serialize;
use std::fmt::{self, Display};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Flow {
    Next,
    Conditional,
    Jump,
    Call,
    Return,
    Trap,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Operand {
    Register {
        name: &'static str,
        bits: u16,
    },
    Memory {
        /// Address arithmetic width, independent of the data width.
        address_bits: u8,
        segment: Option<&'static str>,
        base: Option<&'static str>,
        index: Option<&'static str>,
        scale: u8,
        displacement: i32,
        /// 0 denotes an address-only operand (LEA or a multi-byte NOP).
        bits: u16,
    },
    Immediate {
        raw: u64,
        encoded_bits: u8,
        sign_extended: bool,
    },
    Relative {
        displacement: i32,
        encoded_bits: u8,
        target_rva: i64,
    },
    Constant {
        value: u8,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Decoded {
    pub len: u8,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub modifier: Option<&'static str>,
    pub mnemonic: &'static str,
    pub operands: Vec<Operand>,
    pub flow: Flow,
}

impl Decoded {
    /// A locked bit update confined to the decoded memory word. A register
    /// index can select a different word and needs a separate alias proof.
    pub fn locked_bit_update(&self) -> bool {
        self.flow == Flow::Next
            && self.modifier == Some("lock")
            && matches!(self.mnemonic, "bts" | "btr" | "btc")
            && matches!(
                self.operands.as_slice(),
                [Operand::Memory {
                    bits: width @ (16 | 32 | 64), address_bits: 64,
                    base: Some(_), index: None, segment: None, ..
                }, Operand::Immediate { raw, encoded_bits: 8, sign_extended: false }]
                    if *raw < u64::from(*width)
            )
    }

    /// Only the exact short Jcc and near RET forms are valid in fixed slots.
    pub fn is_bnd_transfer(&self) -> bool {
        self.modifier == Some("bnd")
            && match (self.flow, self.len, self.operands.as_slice()) {
                (Flow::Return, 2, []) => self.mnemonic == "ret",
                (
                    Flow::Conditional,
                    3,
                    [
                        Operand::Relative {
                            encoded_bits: 8, ..
                        },
                    ],
                ) => super::JCC.contains(&self.mnemonic),
                _ => false,
            }
    }

    /// The three-byte near return has the same stack effect as RET only
    /// when its unsigned argument cleanup is exactly zero.
    pub fn is_ret_imm_zero(&self) -> bool {
        self.flow == Flow::Return
            && self.mnemonic == "ret"
            && self.len == 3
            && self.modifier.is_none()
            && matches!(
                self.operands.as_slice(),
                [Operand::Immediate {
                    raw: 0,
                    encoded_bits: 16,
                    sign_extended: false
                }]
            )
    }

    /// Width in bytes for a canonical 64-bit-address REPNE SCAS slot.
    pub fn scan_width(&self) -> Option<u16> {
        if self.modifier != Some("repne") || !self.operands.is_empty() || self.flow != Flow::Next {
            return None;
        }
        match (self.mnemonic, self.len) {
            ("scasb", 2) => Some(1),
            ("scasw", 3) => Some(2),
            ("scasd", 2) => Some(4),
            ("scasq", 3) => Some(8),
            _ => None,
        }
    }

    /// Element width in bytes for canonical 64-bit-address REP strings.
    pub fn repeat_width(&self) -> Option<u16> {
        if self.modifier != Some("rep") || !self.operands.is_empty() || self.flow != Flow::Next {
            return None;
        }
        match (self.mnemonic, self.len) {
            ("movsb" | "stosb", 2) => Some(1),
            ("movsw" | "stosw", 3) => Some(2),
            ("movsd" | "stosd", 2) => Some(4),
            ("movsq" | "stosq", 3) => Some(8),
            _ => None,
        }
    }

    pub fn is_system_effect(&self) -> bool {
        self.reads_processor_pair()
            || matches!(
                self.mnemonic,
                "in" | "out"
                    | "hlt"
                    | "sfence"
                    | "mfence"
                    | "cli"
                    | "sti"
                    | "wrmsr"
                    | "vstmxcsr"
                    | "vldmxcsr"
                    | "stmxcsr"
                    | "ldmxcsr"
                    | "read_cr8"
                    | "write_cr8"
            )
    }

    /// One sample overwrites both halves of EDX:EAX.
    pub fn reads_processor_pair(&self) -> bool {
        matches!(self.mnemonic, "rdtsc" | "rdmsr" | "rdpmc")
    }

    pub fn is_streaming_store(&self) -> bool {
        matches!(
            self.mnemonic,
            "movnti" | "movntps" | "movntpd" | "movntdq" | "vmovntps" | "vmovntdq"
        )
    }

    pub fn is_prefetch(&self) -> bool {
        matches!(
            self.mnemonic,
            "prefetchw" | "prefetchnta" | "prefetcht0" | "prefetcht1" | "prefetcht2"
        )
    }

    /// Keep signed image-relative targets until the caller checks the image bounds.
    pub fn direct_target(&self) -> Option<i64> {
        match self.operands.first() {
            Some(Operand::Relative { target_rva, .. }) => Some(*target_rva),
            _ => None,
        }
    }
}

impl Display for Operand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Register { name, .. } => f.write_str(name),
            Self::Memory {
                segment,
                base,
                index,
                scale,
                displacement,
                ..
            } => {
                if let Some(seg) = segment {
                    write!(f, "{seg}:")?
                }
                f.write_str("[")?;
                if let Some(name) = base {
                    f.write_str(name)?
                }
                if let Some(name) = index {
                    if base.is_some() {
                        f.write_str("+")?
                    }
                    f.write_str(name)?;
                    if scale != 1 {
                        write!(f, "*{scale}")?
                    }
                }
                let absolute = base.is_none() && index.is_none();
                if displacement != 0 || absolute {
                    if displacement < 0 {
                        f.write_str("-")?
                    } else if !absolute {
                        f.write_str("+")?
                    }
                    write!(f, "{:#x}", displacement.unsigned_abs())?;
                }
                f.write_str("]")
            }
            Self::Immediate {
                raw,
                encoded_bits,
                sign_extended,
            } => {
                if sign_extended && (1..=64).contains(&encoded_bits) {
                    let shift = 64 - encoded_bits;
                    let value = ((raw << shift) as i64) >> shift;
                    if value < 0 {
                        return write!(f, "-{:#x}", value.unsigned_abs());
                    }
                }
                write!(f, "{raw:#x}")
            }
            Self::Relative { target_rva, .. } if target_rva < 0 => {
                write!(f, "-{:#x}", target_rva.unsigned_abs())
            }
            Self::Relative { target_rva, .. } => write!(f, "{target_rva:#x}"),
            Self::Constant { value } => write!(f, "{value}"),
        }
    }
}

impl Display for Decoded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let evex = self.modifier.is_some_and(|m| m.starts_with("evex"));
        let mask = if evex {
            self.operands
                .last()
                .filter(|v| matches!(v,Operand::Register{name,..} if name.starts_with('k')))
        } else {
            None
        };
        if let Some(modifier) = self.modifier
            && !evex
        {
            write!(f, "{modifier} ")?;
        }
        f.write_str(self.mnemonic)?;
        for (i, op) in self
            .operands
            .iter()
            .take(self.operands.len() - usize::from(mask.is_some()))
            .enumerate()
        {
            f.write_str(if i == 0 { " " } else { ", " })?;
            if let Operand::Memory { bits, .. } = *op {
                let needs_width = matches!(
                    self.mnemonic,
                    "movzx"
                        | "fld"
                        | "fstp"
                        | "movsx"
                        | "movsxd"
                        | "inc"
                        | "dec"
                        | "neg"
                        | "not"
                        | "div"
                        | "idiv"
                        | "mul"
                        | "sal"
                        | "sar"
                        | "shl"
                        | "shr"
                        | "rol"
                        | "ror"
                        | "rcl"
                        | "rcr"
                ) || (i == 0
                    && matches!(self.operands.get(1), Some(Operand::Immediate { .. })));
                if needs_width {
                    f.write_str(match bits {
                        8 => "byte ptr ",
                        16 => "word ptr ",
                        32 => "dword ptr ",
                        64 => "qword ptr ",
                        80 => "tbyte ptr ",
                        _ => "",
                    })?;
                }
            }
            write!(f, "{op}")?;
            if i == 0
                && let Some(k) = mask
            {
                write!(f, " {{{k}}}")?;
                if self.modifier.is_some_and(|m| m.ends_with(".z")) {
                    f.write_str(" {z}")?
                }
            }
        }
        Ok(())
    }
}
