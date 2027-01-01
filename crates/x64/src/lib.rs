//! Bounded AMD64 subset. Unknown forms stop the current path.
pub mod encode;
mod evex;
mod extended;
mod operand;
mod sse;
mod vex;
use anyhow::{Context, Result, bail, ensure};
pub use operand::{Decoded, Flow, Operand};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Instruction {
    pub len: u8,
    pub text: String,
}

const GPR64: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];
const GPR32: [&str; 16] = [
    "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d",
    "r13d", "r14d", "r15d",
];
// The legacy and VEX encodings address the low 16 registers. EVEX can
// address the full bank, with the same names for the low half.
macro_rules! vector_names {
    ($($n:literal),+) => {
        const VECTORS: [[&str; 32]; 3] = [
            [$(concat!("xmm", $n)),+],
            [$(concat!("ymm", $n)),+],
            [$(concat!("zmm", $n)),+],
        ];
    };
}
vector_names!(
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31
);
const XMM: [&str; 16] = *VECTORS[0].first_chunk().unwrap();
const YMM: [&str; 16] = *VECTORS[1].first_chunk().unwrap();

pub fn register_name(number: u8) -> Option<&'static str> {
    GPR64.get(number as usize).copied()
}

/// Canonical parent register and starting bit of an integer register view.
pub fn integer_view(name: &str, bits: u16) -> Option<(usize, u8)> {
    let names = match bits {
        8 => &GPR8,
        16 => &GPR16,
        32 => &GPR32,
        64 => &GPR64,
        _ => return None,
    };
    if bits == 8
        && let Some(index) = LEGACY8[4..8].iter().position(|&r| r == name)
    {
        return Some((index, 8));
    }
    names
        .iter()
        .position(|&r| r == name)
        .map(|index| (index, 0))
}

const GPR16: [&str; 16] = [
    "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w",
    "r14w", "r15w",
];
const GPR8: [&str; 16] = [
    "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b",
    "r13b", "r14b", "r15b",
];
const LEGACY8: [&str; 16] = [
    "al", "cl", "dl", "bl", "ah", "ch", "dh", "bh", "", "", "", "", "", "", "", "",
];
const JCC: [&str; 16] = [
    "jo", "jno", "jb", "jae", "je", "jne", "jbe", "ja", "js", "jns", "jp", "jnp", "jl", "jge",
    "jle", "jg",
];

const ALU: [&str; 8] = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"];
const CMOV: [&str; 16] = [
    "cmovo", "cmovno", "cmovb", "cmovae", "cmove", "cmovne", "cmovbe", "cmova", "cmovs", "cmovns",
    "cmovp", "cmovnp", "cmovl", "cmovge", "cmovle", "cmovg",
];
const SET: [&str; 16] = [
    "seto", "setno", "setb", "setae", "sete", "setne", "setbe", "seta", "sets", "setns", "setp",
    "setnp", "setl", "setge", "setle", "setg",
];

struct Reader<'a> {
    slot_effects: bool,
    pc_field: Option<usize>,
    data: &'a [u8],
    at: usize,
    rex: u8,
    addr32: bool,
    prefix: u8,
    count16: bool,
    segment: Option<&'static str>,
    rva: u32,
}

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let data = self
            .data
            .get(self.at..self.at + N)
            .context("truncated instruction or length exceeds 15 bytes")?;
        self.at += N;
        Ok(data.try_into().unwrap())
    }

    fn byte(&mut self) -> Result<u8> {
        Ok(self.take::<1>()?[0])
    }
    fn i32(&mut self) -> Result<i32> {
        Ok(i32::from_le_bytes(self.take()?))
    }
    fn b(&self) -> usize {
        usize::from(self.rex & 1) << 3
    }
    fn r(&self) -> usize {
        usize::from(self.rex & 4) << 1
    }

    fn integer_width(&self) -> u16 {
        if self.rex & 8 != 0 {
            64
        } else if self.prefix == 0x66 {
            16
        } else {
            32
        }
    }

    fn reg(&self, index: usize, bits: u16) -> Operand {
        let names = match bits {
            8 if self.rex == 0 => &LEGACY8,
            8 => &GPR8,
            16 => &GPR16,
            32 => &GPR32,
            64 => &GPR64,
            128 => &XMM,
            256 => &YMM,
            _ => unreachable!(),
        };
        Operand::Register {
            name: names[index],
            bits,
        }
    }

    fn reg_field(&self, m: u8, bits: u16) -> Operand {
        self.reg(((m >> 3) & 7) as usize | self.r(), bits)
    }

    fn immediate(&mut self, bits: u16, sign_extended: bool) -> Result<Operand> {
        let raw = match bits {
            8 => self.byte()?.into(),
            16 => u16::from_le_bytes(self.take()?).into(),
            32 => u32::from_le_bytes(self.take()?).into(),
            64 => u64::from_le_bytes(self.take()?),
            _ => unreachable!(),
        };
        Ok(Operand::Immediate {
            raw,
            encoded_bits: bits as u8,
            sign_extended,
        })
    }

    fn relative(&mut self, short: bool) -> Result<Operand> {
        self.pc_field = Some(self.at);
        let displacement = if short {
            i32::from(self.byte()? as i8)
        } else {
            self.i32()?
        };
        Ok(Operand::Relative {
            target_rva: i64::from(self.rva) + self.at as i64 + i64::from(displacement),
            displacement,
            encoded_bits: if short { 8 } else { 32 },
        })
    }

    fn rm(&mut self, m: u8, bits: u16) -> Result<Operand> {
        let mode = m >> 6;
        let rm = m & 7;
        if mode == 3 {
            ensure!(bits != 0, "expected memory operand");
            return Ok(self.reg(rm as usize | self.b(), bits));
        }
        let mut base = None;
        let address_regs = if self.addr32 { &GPR32 } else { &GPR64 };
        let mut index = None;
        let mut scale = 1;
        let mut disp32 = mode == 2;
        if rm == 4 {
            let sib = self.byte()?;
            let b = sib & 7;
            let i = ((sib >> 3) & 7) | ((self.rex & 2) << 2);
            if b == 5 && mode == 0 {
                disp32 = true
            } else {
                base = Some(address_regs[b as usize | self.b()])
            }
            if i != 4 {
                index = Some(address_regs[i as usize]);
                scale = 1 << (sib >> 6);
            }
        } else if rm == 5 && mode == 0 {
            self.pc_field = Some(self.at);
            base = Some(if self.addr32 { "eip" } else { "rip" });
            disp32 = true;
        } else {
            base = Some(address_regs[rm as usize | self.b()]);
        }
        let displacement = if disp32 {
            self.i32()?
        } else if mode == 1 {
            i32::from(self.byte()? as i8)
        } else {
            0
        };
        Ok(Operand::Memory {
            address_bits: if self.addr32 { 32 } else { 64 },
            segment: self.segment,
            base,
            index,
            scale,
            displacement,
            bits,
        })
    }

    fn two_operands(
        &mut self,
        reg_bits: u16,
        rm_bits: u16,
        reg_first: bool,
    ) -> Result<Vec<Operand>> {
        let m = self.byte()?;
        let reg = self.reg_field(m, reg_bits);
        let rm = self.rm(m, rm_bits)?;
        Ok(if reg_first {
            vec![reg, rm]
        } else {
            vec![rm, reg]
        })
    }

    fn parse(&mut self) -> Result<Decoded> {
        let mut op = self.byte()?;
        let mut modifier = None;
        if op == 0xf0 {
            modifier = Some("lock");
            op = self.byte()?;
        }
        if matches!(op, 0x64 | 0x65) {
            self.segment = Some(if op == 0x64 { "fs" } else { "gs" });
            op = self.byte()?;
        }
        if op == 0x67 {
            self.addr32 = true;
            op = self.byte()?;
        }
        if matches!(op, 0x66 | 0xf2 | 0xf3) {
            self.prefix = op;
            op = self.byte()?;
        }
        // Operand size and LOCK can appear in either order. The final
        // opcode and memory destination still pass the normal LOCK checks.
        if self.prefix == 0x66 && op == 0xf0 && modifier.is_none() {
            modifier = Some("lock");
            op = self.byte()?;
        }
        if matches!((self.prefix, op), (0x66, 0xf3) | (0xf3, 0x66))
            && matches!(self.data.get(self.at), Some(0x0f | 0x40..=0x4f))
        {
            self.prefix = 0xf3;
            self.count16 = true;
            op = self.byte()?;
        } else if matches!((self.prefix, op), (0x66, 0xf3) | (0xf3, 0x66)) {
            self.prefix = 0x66;
            ensure!(modifier.is_none(), "conflicting group one prefixes");
            op = self.byte()?;
            ensure!(
                matches!(op, 0xa4 | 0xa5 | 0xaa | 0xab),
                "unsupported repeated prefix"
            );
            modifier = Some("rep");
        }
        // Compilers commonly pad hot blocks with long encodings of NOP.
        if self.prefix == 0x66 && matches!(op, 0x66 | 0x2e) {
            while op == 0x66 {
                op = self.byte()?
            }
            if op == 0x2e {
                op = self.byte()?
            }
            ensure!(
                op == 0x90 || (op == 0x0f && self.data.get(self.at) == Some(&0x1f)),
                "unsupported repeated prefixes"
            );
        }
        if (0x40..=0x4f).contains(&op) {
            self.rex = op;
            op = self.byte()?;
        }
        ensure!(!self.count16 || op == 0x0f, "invalid combined 66/F3 prefix");
        if self.slot_effects
            && self.at == 2
            && self.prefix == 0xf2
            && matches!(op, 0x70..=0x7f | 0xc3)
        {
            modifier = Some("bnd");
        }
        ensure!(
            self.prefix == 0
                || modifier == Some("bnd")
                || op == 0x0f
                || (self.prefix == 0xf3 && matches!(op, 0x90 | 0xc3 | 0xa4 | 0xa5 | 0xaa | 0xab))
                || (self.prefix == 0x66 && matches!(op, 0x98 | 0x99 | 0xa4 | 0xa5 | 0xaa | 0xab))
                || (self.slot_effects && self.prefix == 0x66 && matches!(op, 0xed | 0xef))
                || (self.prefix == 0x66
                    && matches!(op, 0x00..=0x3d | 0x69 | 0x6b | 0x80..=0x8d | 0x90 | 0xa8..=0xa9 | 0xb0..=0xbf | 0xc0..=0xc1 | 0xc6..=0xc7 | 0xd0..=0xd3 | 0xf6..=0xf7 | 0xff)),
            "unsupported prefix/opcode {:02x} {op:02x}",
            self.prefix
        );
        let width = self.integer_width();
        let size = if op & 1 == 0 { 8 } else { width };
        let reg_index = (op & 7) as usize | self.b();
        let next = Flow::Next;
        let (mnemonic, operands, flow) = match op {
            0x0f => self.escaped()?,
            0xfa | 0xfb if self.slot_effects && self.rex == 0 => {
                (if op == 0xfa { "cli" } else { "sti" }, vec![], next)
            }
            0xf4 if self.slot_effects && self.rex == 0 => ("hlt", vec![], next),
            0xec..=0xef if self.slot_effects && self.rex == 0 => {
                let port = self.reg(2, 16);
                let acc = self.reg(0, size);
                if op < 0xee {
                    ("in", vec![acc, port], next)
                } else {
                    ("out", vec![port, acc], next)
                }
            }
            0x62 => self.evex(&mut modifier)?,
            0xc4 | 0xc5 => self.vex(op)?,
            0x00..=0x3d if op & 7 <= 5 => {
                let name = ALU[(op >> 3) as usize];
                let args = if op & 4 == 0 {
                    self.two_operands(size, size, op & 2 != 0)?
                } else {
                    vec![self.reg(0, size), self.immediate(size.min(32), size == 64)?]
                };
                (name, args, next)
            }
            0x50..=0x5f => (
                if op < 0x58 { "push" } else { "pop" },
                vec![self.reg(reg_index, 64)],
                next,
            ),
            0x63 if width == 64 => ("movsxd", self.two_operands(64, 32, true)?, next),
            0x68 | 0x6a => (
                "push",
                vec![self.immediate(if op == 0x68 { 32 } else { 8 }, true)?],
                next,
            ),
            0x69 | 0x6b => {
                let mut args = self.two_operands(width, width, true)?;
                let bits = if op == 0x6b { 8 } else { width.min(32) };
                args.push(self.immediate(bits, bits < width)?);
                ("imul", args, next)
            }
            0x70..=0x7f => (
                JCC[(op & 15) as usize],
                vec![self.relative(true)?],
                Flow::Conditional,
            ),
            0x80 | 0x81 | 0x83 | 0xc6 | 0xc7 => {
                let m = self.byte()?;
                let group = (m >> 3) & 7;
                let name = if op >= 0xc6 {
                    ensure!(group == 0, "unsupported {op:02x} group {group}");
                    "mov"
                } else {
                    ALU[group as usize]
                };
                let bits = if op == 0x83 { 8 } else { size.min(32) };
                (
                    name,
                    vec![self.rm(m, size)?, self.immediate(bits, bits < size)?],
                    next,
                )
            }
            0x84..=0x8b => {
                let name = match op {
                    0x84 | 0x85 => "test",
                    0x86 | 0x87 => "xchg",
                    _ => "mov",
                };
                (name, self.two_operands(size, size, op >= 0x8a)?, next)
            }
            0x8d => ("lea", self.two_operands(width, 0, true)?, next),
            0x90 if self.b() == 0 => (
                if self.prefix == 0xf3 { "pause" } else { "nop" },
                vec![],
                next,
            ),
            0xf5 => ("cmc", vec![], next),
            0xf8 => ("clc", vec![], next),
            0xf9 => ("stc", vec![], next),
            0xfc => ("cld", vec![], next),
            0xfd => ("std", vec![], next),
            0x9c => ("pushfq", vec![], next),
            0x9d => ("popfq", vec![], next),
            0x9e => ("sahf", vec![], next),
            0x9f => ("lahf", vec![], next),
            0x98 | 0x99 => {
                let names = if op == 0x98 {
                    ["cbw", "cwde", "cdqe"]
                } else {
                    ["cwd", "cdq", "cqo"]
                };
                let index = match width {
                    16 => 0,
                    32 => 1,
                    _ => 2,
                };
                (names[index], vec![], next)
            }
            0xa8 | 0xa9 => (
                "test",
                vec![self.reg(0, size), self.immediate(size.min(32), size == 64)?],
                next,
            ),
            0xa4 | 0xa5 | 0xaa | 0xab => {
                ensure!(
                    !self.addr32 && modifier != Some("lock"),
                    "unsupported string prefix"
                );
                if self.prefix == 0xf3 {
                    modifier = Some("rep")
                }
                let names = if op < 0xaa {
                    ["movsb", "movsw", "movsd", "movsq"]
                } else {
                    ["stosb", "stosw", "stosd", "stosq"]
                };
                let name = names[match size {
                    8 => 0,
                    16 => 1,
                    32 => 2,
                    _ => 3,
                }];
                (name, vec![], next)
            }
            0xb0..=0xbf => {
                let bits = if op < 0xb8 { 8 } else { width };
                (
                    "mov",
                    vec![self.reg(reg_index, bits), self.immediate(bits, false)?],
                    next,
                )
            }
            0xc0 | 0xc1 | 0xd0..=0xd3 => {
                let m = self.byte()?;
                let group = (m >> 3) & 7;
                ensure!(group != 6, "unsupported shift group");
                let rm = self.rm(m, size)?;
                let count = match op {
                    0xc0 | 0xc1 => self.immediate(8, false)?,
                    0xd0 | 0xd1 => Operand::Constant { value: 1 },
                    _ => self.reg(1, 8),
                };
                (
                    ["rol", "ror", "rcl", "rcr", "shl", "shr", "", "sar"][group as usize],
                    vec![rm, count],
                    next,
                )
            }
            0xc2 => ("ret", vec![self.immediate(16, false)?], Flow::Return),
            0xc3 => ("ret", vec![], Flow::Return),
            0xc9 => ("leave", vec![], next),
            0xcc => ("int3", vec![], Flow::Trap),
            0xcd => ("int", vec![self.immediate(8, false)?], Flow::Trap),
            0xd9 | 0xdb | 0xdd => {
                let m = self.byte()?;
                if op == 0xdb && m == 0xe3 {
                    ("fninit", vec![], next)
                } else {
                    let group = (m >> 3) & 7;
                    ensure!(m < 0xc0, "unsupported x87 register form {op:02x} {m:02x}");
                    let bits = match (op, group) {
                        (0xd9, 0 | 3) => 32,
                        (0xdb, 5 | 7) => 80,
                        (0xdd, 0 | 3) => 64,
                        _ => bail!("unsupported x87 {op:02x} group {group}"),
                    };
                    (
                        if matches!(group, 0 | 5) {
                            "fld"
                        } else {
                            "fstp"
                        },
                        vec![self.rm(m, bits)?],
                        next,
                    )
                }
            }
            0xe0..=0xe3 => (
                ["loopne", "loope", "loop", "jrcxz"][(op & 3) as usize],
                vec![self.relative(true)?],
                Flow::Conditional,
            ),
            0xe8 => ("call", vec![self.relative(false)?], Flow::Call),
            0xe9 | 0xeb => ("jmp", vec![self.relative(op == 0xeb)?], Flow::Jump),
            0xf6 | 0xf7 => {
                let m = self.byte()?;
                let group = (m >> 3) & 7;
                ensure!(group != 1, "unsupported test group");
                let mut args = vec![self.rm(m, size)?];
                if group == 0 {
                    args.push(self.immediate(size.min(32), size == 64)?)
                }
                (
                    ["test", "", "not", "neg", "mul", "imul", "div", "idiv"][group as usize],
                    args,
                    next,
                )
            }
            0xfe | 0xff => {
                let m = self.byte()?;
                let group = (m >> 3) & 7;
                let (name, bits, kind) = match group {
                    0 => ("inc", size, next),
                    1 => ("dec", size, next),
                    2 if op == 0xff && self.prefix == 0 => ("call", 64, Flow::Call),
                    4 if op == 0xff && self.prefix == 0 => ("jmp", 64, Flow::Jump),
                    6 if op == 0xff && self.prefix == 0 => ("push", 64, next),
                    _ => bail!("unsupported {op:02x} group {group}"),
                };
                (name, vec![self.rm(m, bits)?], kind)
            }
            _ => bail!("unsupported opcode/prefix {op:02x}"),
        };
        ensure!(
            (self.segment.is_none() && !self.addr32)
                || ((self.segment.is_none() || mnemonic != "lea")
                    && operands.iter().any(|o| matches!(o, Operand::Memory { .. }))),
            "unsupported segment or address override"
        );
        if modifier == Some("lock") {
            ensure!(
                matches!(operands.first(), Some(Operand::Memory { .. }))
                    && matches!(
                        mnemonic,
                        "add"
                            | "or"
                            | "adc"
                            | "sbb"
                            | "and"
                            | "sub"
                            | "xor"
                            | "inc"
                            | "dec"
                            | "neg"
                            | "not"
                            | "bts"
                            | "btr"
                            | "btc"
                            | "cmpxchg8b"
                            | "cmpxchg16b"
                            | "cmpxchg"
                            | "xadd"
                            | "xchg"
                    ),
                "invalid lock prefix"
            );
        }
        Ok(Decoded {
            modifier,
            len: self.at as u8,
            mnemonic,
            operands,
            flow,
        })
    }
}

/// Decode explicit operands and control flow without interpreting formatted assembly.
pub fn decode_typed(data: &[u8], rva: u32) -> Result<Decoded> {
    Ok(decode_with_pc_field(data, rva)?.0)
}

/// As decode_typed, plus the exact byte offset of a PC-relative displacement.
/// Width comes from the relative operand or is four bytes for RIP/EIP memory.
pub fn decode_with_pc_field(data: &[u8], rva: u32) -> Result<(Decoded, Option<usize>)> {
    decode_mode(data, rva, false)
}

/// Decode one exact relocation slot without changing image discovery or caller evidence.
pub fn decode_slot(data: &[u8], rva: u32) -> Result<Decoded> {
    Ok(decode_slot_with_pc_field(data, rva)?.0)
}

/// As decode_slot, with the displacement offset including any prefix.
pub fn decode_slot_with_pc_field(data: &[u8], rva: u32) -> Result<(Decoded, Option<usize>)> {
    // Keep implicit string reads out of discovery and caller proofs.
    let scan = match data {
        [0xf2, 0xae, ..] => Some(("scasb", 2)),
        [0x66, 0xf2, 0xaf, ..] => Some(("scasw", 3)),
        [0xf2, 0xaf, ..] => Some(("scasd", 2)),
        [0xf2, 0x48, 0xaf, ..] => Some(("scasq", 3)),
        _ => None,
    };
    if let Some((mnemonic, len)) = scan {
        return Ok((
            Decoded {
                mnemonic,
                len,
                modifier: Some("repne"),
                operands: vec![],
                flow: Flow::Next,
            },
            None,
        ));
    }
    decode_mode(data, rva, true)
}

fn decode_mode(data: &[u8], rva: u32, slot_effects: bool) -> Result<(Decoded, Option<usize>)> {
    if data.starts_with(&[0xf3, 0x0f, 0x1e, 0xfa]) {
        return Ok((
            Decoded {
                modifier: None,
                len: 4,
                mnemonic: "endbr64",
                operands: vec![],
                flow: Flow::Next,
            },
            None,
        ));
    }
    let mut reader = Reader {
        slot_effects,
        pc_field: None,
        data: &data[..data.len().min(15)],
        at: 0,
        rex: 0,
        addr32: false,
        prefix: 0,
        count16: false,
        segment: None,
        rva,
    };
    let decoded = reader.parse()?;
    Ok((decoded, reader.pc_field))
}

/// Compact view retained for the frozen v1 identity map.
pub fn decode(data: &[u8], rva: u32) -> Result<Instruction> {
    let inst = decode_typed(data, rva)?;
    Ok(Instruction {
        len: inst.len,
        text: inst.to_string(),
    })
}

#[cfg(test)]
#[path = "../../../tests/unit/x64/lib.rs"]
mod tests;
