//! Select a leaf procedure from a reduced return graph. Only the seven
//! volatile Windows integer registers may be assigned. No stack or calls.
use crate::lang::program::reduce::{Op, Plan, Term};
use crate::x64::{self, Decoded, Flow, Operand};
use Op::*;
use anyhow::{Context, Result, ensure};

const R: [&str; 7] = ["rax", "rcx", "rdx", "r8", "r9", "r10", "r11"];
const D: [&str; 7] = ["eax", "ecx", "edx", "r8d", "r9d", "r10d", "r11d"];
const L: [&str; 7] = ["al", "cl", "dl", "r8b", "r9b", "r10b", "r11b"];

struct Selector<'a> {
    plan: &'a Plan,
    code: Vec<u8>,
    relocs: Vec<u32>,
    tables: Vec<u8>,
    refs: Vec<usize>,
    loc: Vec<usize>,
    busy: [bool; 7],
    order: Vec<usize>,
}

impl Selector<'_> {
    fn imm(&self, op: Op, b: usize) -> Option<i64> {
        if let Term::Const(k) = self.plan.terms[b]
            && (i32::try_from(k as i64).is_ok() || (op == And && k == u32::MAX as u64))
        {
            return Some(k as i64);
        }
        None
    }
    fn inputs(&self, t: usize) -> Vec<usize> {
        match self.plan.terms[t] {
            Term::Const(_) | Term::Input(_) => vec![],
            Term::Table(i, _) => vec![i],
            Term::Bin(op, a, b) => {
                if self.imm(op, b).is_some() {
                    vec![a]
                } else {
                    vec![a, b]
                }
            }
            Term::Choose(c, a, b) => {
                let mut uses = vec![b, a];
                if matches!(self.plan.terms[c], Term::Bin(Eq, _, _)) {
                    // Consume comparison flags directly instead of materializing
                    // a Boolean, testing it again and then selecting.
                    uses.extend(self.inputs(c));
                } else {
                    uses.push(c)
                }
                uses
            }
        }
    }
    fn schedule(&mut self, t: usize, depth: usize) -> Result<()> {
        ensure!(depth <= 96, "expression depth");
        self.refs[t] += 1;
        if self.refs[t] == 1 {
            for id in self.inputs(t) {
                self.schedule(id, depth + 1)?
            }
            if let Term::Input(i) = self.plan.terms[t] {
                self.loc[t] = i + 1;
                self.busy[i + 1] = true;
            }
            self.order.push(t);
            ensure!(self.order.len() <= 256, "instruction budget");
        }
        Ok(())
    }
    fn free(&self) -> Result<usize> {
        self.busy
            .iter()
            .position(|&v| !v)
            .context("register pressure")
    }
    fn op(&mut self, mnemonic: &'static str, operands: Vec<Operand>) -> Result<()> {
        let decoded = Decoded {
            len: 0,
            modifier: None,
            mnemonic,
            operands,
            flow: if mnemonic == "ret" {
                Flow::Return
            } else {
                Flow::Next
            },
        };
        let encoded = x64::encode::encode(&decoded)?;
        if let Some(field) = encoded.field {
            ensure!(mnemonic == "lea", "unexpected PC-relative instruction");
            self.relocs.push((self.code.len() + field).try_into()?);
        }
        self.code.extend(encoded.bytes);
        Ok(())
    }
    fn overwrite(&mut self, a: usize) -> Result<usize> {
        let src = self.loc[a];
        if self.refs[a] == 1 {
            return Ok(src);
        }
        let dst = self.free()?;
        self.op("mov", vec![reg(dst), reg(src)])?;
        Ok(dst)
    }
    fn operand(&self, op: Op, b: usize) -> Operand {
        if let Some(k) = self.imm(op, b) {
            if matches!(op, Shl | Shr) {
                return count(k as u64);
            }
            let short = i8::try_from(k).is_ok();
            Operand::Immediate {
                raw: if short {
                    k as u8 as u64
                } else {
                    k as u32 as u64
                },
                encoded_bits: if short { 8 } else { 32 },
                sign_extended: true,
            }
        } else {
            reg(self.loc[b])
        }
    }
    fn binary(&mut self, op: Op, mut a: usize, mut b: usize) -> Result<usize> {
        let imm = self.imm(op, b);
        if imm.is_none()
            && matches!(op, Add | Mul | Xor | Or | And)
            && self.refs[a] > 1
            && self.refs[b] == 1
        {
            std::mem::swap(&mut a, &mut b)
        }
        let src = self.loc[a];
        let rhs = self.operand(op, b);
        if op == Eq {
            self.op("cmp", vec![reg(src), rhs])?;
            let dst = if self.refs[a] == 1 { src } else { self.free()? };
            self.op("sete", vec![byte(dst)])?;
            self.op("movzx", vec![low(dst), byte(dst)])?;
            return Ok(dst);
        }
        if op == And && imm == Some(u32::MAX as i64) {
            let dst = if self.refs[a] == 1 { src } else { self.free()? };
            self.op("mov", vec![low(dst), low(src)])?;
            return Ok(dst);
        }
        if op == Mul
            && let Some(k) = imm
        {
            let dst = if self.refs[a] == 1 { src } else { self.free()? };
            if dst == src && (k as u64).is_power_of_two() {
                self.op("shl", vec![reg(dst), count(k.trailing_zeros().into())])?;
            } else {
                self.op("imul", vec![reg(dst), reg(src), rhs])?;
            }
            return Ok(dst);
        }
        let dst = self.overwrite(a)?;
        let name = match op {
            Add => "add",
            Sub => "sub",
            Mul => "imul",
            And => "and",
            Or => "or",
            Xor => "xor",
            Shr => "shr",
            Shl => "shl",
            Eq => unreachable!(),
        };
        self.op(name, vec![reg(dst), rhs])?;
        Ok(dst)
    }
    fn emit(&mut self, t: usize) -> Result<()> {
        let reg = match self.plan.terms[t] {
            Term::Input(_) => return Ok(()),
            Term::Const(k) => {
                let r = self.free()?;
                let small = k <= u32::MAX as u64;
                self.op(
                    "mov",
                    vec![
                        if small { low(r) } else { reg(r) },
                        Operand::Immediate {
                            raw: k,
                            encoded_bits: if small { 32 } else { 64 },
                            sign_extended: false,
                        },
                    ],
                )?;
                r
            }
            Term::Bin(op, a, b) => self.binary(op, a, b)?,
            Term::Choose(c, a, b) => {
                let dst = self.overwrite(b)?;
                let cc = if let Term::Bin(Eq, x, y) = self.plan.terms[c] {
                    self.op("cmp", vec![reg(self.loc[x]), self.operand(Eq, y)])?;
                    "cmove"
                } else {
                    let test = reg(self.loc[c]);
                    self.op("test", vec![test, test])?;
                    "cmovne"
                };
                self.op(cc, vec![reg(dst), reg(self.loc[a])])?;
                dst
            }
            Term::Table(i, ref values) => {
                let r = self.free()?;
                let size: usize = match *values.iter().max().unwrap() {
                    0..=255 => 1,
                    256..=65535 => 2,
                    65536..=0xffffffff => 4,
                    _ => 8,
                };
                self.tables
                    .resize(self.tables.len().next_multiple_of(size), 0);
                let address = Operand::Memory {
                    address_bits: 64,
                    segment: None,
                    base: Some("rip"),
                    index: None,
                    scale: 1,
                    displacement: self.tables.len().try_into()?,
                    bits: 64,
                };
                self.op("lea", vec![reg(r), address])?;
                let element = Operand::Memory {
                    address_bits: 64,
                    segment: None,
                    base: Some(R[r]),
                    index: Some(R[self.loc[i]]),
                    scale: size as u8,
                    displacement: 0,
                    bits: (size * 8) as u16,
                };
                self.op(
                    if size < 4 { "movzx" } else { "mov" },
                    vec![if size == 8 { reg(r) } else { low(r) }, element],
                )?;
                for v in values {
                    self.tables.extend(&v.to_le_bytes()[..size])
                }
                r
            }
        };
        for a in self.inputs(t) {
            self.refs[a] -= 1;
            if self.refs[a] == 0 {
                self.busy[self.loc[a]] = false
            }
        }
        self.loc[t] = reg;
        self.busy[reg] = true;
        Ok(())
    }
}

fn reg(i: usize) -> Operand {
    Operand::Register {
        name: R[i],
        bits: 64,
    }
}
fn low(i: usize) -> Operand {
    Operand::Register {
        name: D[i],
        bits: 32,
    }
}
fn byte(i: usize) -> Operand {
    Operand::Register {
        name: L[i],
        bits: 8,
    }
}
fn count(k: u64) -> Operand {
    if k == 1 {
        Operand::Constant { value: 1 }
    } else {
        Operand::Immediate {
            raw: k,
            encoded_bits: 8,
            sign_extended: false,
        }
    }
}

pub(super) fn object(plan: &Plan, symbol: &str) -> Result<Vec<u8>> {
    let mut s = Selector {
        plan,
        code: vec![],
        tables: vec![],
        relocs: vec![],
        refs: vec![0; plan.terms.len()],
        loc: vec![0; plan.terms.len()],
        busy: [false; 7],
        order: vec![],
    };
    s.schedule(plan.root, 0)?;
    for i in std::mem::take(&mut s.order) {
        s.emit(i)?
    }
    let out = s.loc[plan.root];
    if out != 0 {
        s.op("mov", vec![reg(0), reg(out)])?
    }
    s.op("ret", vec![])?;
    super::coff::leaf(s.code, s.tables, s.relocs, symbol)
}
