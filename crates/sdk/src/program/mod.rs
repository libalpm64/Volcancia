//! Compile a closed group of source procedures to an offline listing.
//! Named variables live in explicit frame slots. Expression temporaries
//! use the scalar allocator and never cross statement or call boundaries.
mod inline;
pub use inline::{Decision, InlineSite};
mod optimize;
mod verify;
pub use optimize::Optimization;
pub use verify::{Checked, Trial};

use crate::{
    codegen::scalar,
    ir,
    lang::{
        self,
        program::{Atom, Procedure, Program, Rhs, Statement, Test},
    },
    x64::{self, Decoded, Flow, Operand},
};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::collections::BTreeMap;

const ARGS: [&str; 4] = ["rcx", "rdx", "r8", "r9"];
const ARG32: [&str; 4] = ["ecx", "edx", "r8d", "r9d"];

#[derive(Debug, Serialize)]
pub struct Body {
    pub functions: Vec<Layout>,
    pub instructions: Vec<Instruction>,
    pub bytes: Vec<u8>,
}

#[derive(Debug, Serialize)]
pub struct Layout {
    pub name: String,
    pub start: u32,
    pub end: u32,
    pub frame_bytes: u32,
    pub shadow_bytes: u32,
    pub slots: Vec<Local>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub arrays: Vec<ArrayLayout>,
    pub statements: Vec<u32>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub trap_statements: Vec<usize>,
    pub call_sites: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub inline_sites: Vec<InlineSite>,
    pub expression_peak_gpr: usize,
    /// Maximum simultaneous spill slots plus static instructions across expressions.
    pub spills: scalar::SpillStats,
    pub spill_offset: u32,
    pub rule_matches: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub optimization: Option<Optimization>,
}

#[derive(Debug, Serialize)]
pub struct Local {
    pub name: String,
    pub ty: lang::Type,
    pub offset: u32,
}

#[derive(Debug, Serialize)]
pub struct Instruction {
    pub offset: u32,
    pub decoded: Decoded,
}

fn condition(test: Test, ty: lang::Type) -> (&'static str, &'static str) {
    match (test, ty.signed_word()) {
        (Test::Eq, _) => ("je", "cmove"),
        (Test::Ne, _) => ("jne", "cmovne"),
        (Test::Lt, true) => ("jl", "cmovl"),
        (Test::Le, true) => ("jle", "cmovle"),
        (Test::Gt, true) => ("jg", "cmovg"),
        (Test::Ge, true) => ("jge", "cmovge"),
        (Test::Lt, false) => ("jb", "cmovb"),
        (Test::Le, false) => ("jbe", "cmovbe"),
        (Test::Gt, false) => ("ja", "cmova"),
        (Test::Ge, false) => ("jae", "cmovae"),
    }
}

fn reg(name: &'static str) -> Operand {
    Operand::Register { name, bits: 64 }
}
fn low(name: &'static str) -> Operand {
    Operand::Register { name, bits: 32 }
}
fn imm(raw: u64) -> Operand {
    Operand::Immediate {
        raw,
        encoded_bits: 64,
        sign_extended: false,
    }
}

#[derive(Debug, Serialize)]
pub struct ArrayLayout {
    #[serde(flatten)]
    pub array: lang::program::Array,
    pub offset: u32,
    pub stride: u32,
}

impl ArrayLayout {
    fn memory(&self, index: Option<usize>) -> Operand {
        Operand::Memory {
            address_bits: 64,
            segment: None,
            base: Some(if self.array.buffer.is_some() {
                "r11"
            } else {
                "rsp"
            }),
            index: if index.is_some() { None } else { Some("r10") },
            scale: if index.is_some() {
                1
            } else {
                self.stride as u8
            },
            displacement: if self.array.buffer.is_some() {
                0
            } else {
                (self.offset + index.unwrap_or(0) as u32 * self.stride) as i32
            },
            bits: (self.stride * 8) as u16,
        }
    }

    fn packed(&self, i: usize) -> Operand {
        let mut m = self.memory(Some(i));
        if let Operand::Memory { bits, .. } = &mut m {
            *bits = 128;
        }
        m
    }
    fn accumulator(&self) -> Operand {
        if self.stride == 1 {
            Operand::Register {
                name: "al",
                bits: 8,
            }
        } else if self.stride == 4 {
            low("eax")
        } else {
            reg("rax")
        }
    }

    fn limit(&self) -> Operand {
        Operand::Immediate {
            raw: self.array.length as u64,
            encoded_bits: if self.array.length <= 127 { 8 } else { 32 },
            sign_extended: true,
        }
    }
}

impl Layout {
    fn slot(&self, i: usize) -> Operand {
        Operand::Memory {
            address_bits: 64,
            segment: None,
            base: Some("rsp"),
            index: None,
            scale: 1,
            displacement: self.slots[i].offset as i32,
            bits: 64,
        }
    }
    fn operand(&self, arg: Atom) -> Operand {
        match arg {
            Atom::Constant(n) => imm(n),
            Atom::Local(i) => self.slot(i),
        }
    }
}

struct Prepared {
    inputs: Vec<(usize, usize)>,
    code: scalar::Expression,
}

#[derive(Default)]
struct Builder {
    optimize: bool,
    policy: scalar::SpillPolicy,
    pc: u32,
    instructions: Vec<Instruction>,
    functions: Vec<Layout>,
}

impl Builder {
    fn emit(&mut self, mut decoded: Decoded) -> Result<usize> {
        ensure!(
            self.instructions.len() < 8192,
            "module exceeds 8192 instructions"
        );
        decoded.len = u8::try_from(x64::encode::encode(&decoded)?.bytes.len())?;
        let index = self.instructions.len();
        self.instructions.push(Instruction {
            offset: self.pc,
            decoded,
        });
        self.pc += u32::from(self.instructions[index].decoded.len);
        Ok(index)
    }
    fn op(&mut self, mnemonic: &'static str, operands: Vec<Operand>) -> Result<()> {
        self.emit(Decoded {
            len: 0,
            modifier: None,
            mnemonic,
            operands,
            flow: if mnemonic == "ud2" {
                Flow::Trap
            } else if mnemonic == "ret" {
                Flow::Return
            } else {
                Flow::Next
            },
        })?;
        Ok(())
    }
    fn transfer(&mut self, mnemonic: &'static str) -> Result<usize> {
        let flow = match mnemonic {
            "call" => Flow::Call,
            "jmp" => Flow::Jump,
            _ => Flow::Conditional,
        };
        self.emit(Decoded {
            len: 0,
            modifier: None,
            mnemonic,
            flow,
            operands: vec![Operand::Relative {
                target_rva: 0,
                displacement: 0,
                encoded_bits: 32,
            }],
        })
    }
    fn patch(&mut self, index: usize, target: u32) -> Result<()> {
        let item = &mut self.instructions[index];
        let delta = i64::from(target) - i64::from(item.offset) - i64::from(item.decoded.len);
        item.decoded.operands[0] = Operand::Relative {
            target_rva: target.into(),
            displacement: i32::try_from(delta)?,
            encoded_bits: 32,
        };
        Ok(())
    }
    fn adjust(&mut self, name: &'static str, size: u32) -> Result<()> {
        if size != 0 {
            self.op(
                name,
                vec![
                    reg("rsp"),
                    Operand::Immediate {
                        raw: size.into(),
                        encoded_bits: if size <= 127 { 8 } else { 32 },
                        sign_extended: true,
                    },
                ],
            )?;
        }
        Ok(())
    }
    // An unsigned comparison on the full index precedes address scaling.
    // Each failing edge ends at its own finding in the re-lifted graph.
    fn element(&mut self, f: &Layout, array: usize, index: Atom) -> Result<Operand> {
        let info = &f.arrays[array];
        if let Some(buf) = info.array.buffer {
            self.op("mov", vec![reg("r11"), f.slot(buf.pointer)])?;
            self.op("mov", vec![reg("r10"), f.operand(index)])?;
            self.op("cmp", vec![reg("r10"), f.slot(buf.length)])?;
            let pass = self.transfer("jb")?;
            self.op("ud2", vec![])?;
            self.patch(pass, self.pc)?;
            return Ok(info.memory(None));
        }
        match index {
            Atom::Constant(n) => {
                ensure!(n < info.array.length as u64, "literal index out of bounds");
                Ok(info.memory(Some(n as usize)))
            }
            Atom::Local(i) => {
                self.op("mov", vec![reg("r10"), f.slot(i)])?;
                self.op("cmp", vec![reg("r10"), info.limit()])?;
                let pass = self.transfer("jb")?;
                self.op("ud2", vec![])?;
                self.patch(pass, self.pc)?;
                Ok(info.memory(None))
            }
        }
    }

    fn map(&mut self, f: &Layout, dst: usize, left: usize, right: usize, xor: bool) -> Result<()> {
        let (a, b, out) = (&f.arrays[left], &f.arrays[right], &f.arrays[dst]);
        let lanes = 16 / out.array.stride();
        let mut i = 0;
        if self.optimize || out.array.vector {
            let xmm = |name| Operand::Register { name, bits: 128 };
            let op = if xor {
                "pxor"
            } else if lanes == 4 {
                "paddd"
            } else {
                "paddq"
            };
            while i + lanes <= out.array.length {
                self.op("movdqu", vec![xmm("xmm0"), a.packed(i)])?;
                self.op("movdqu", vec![xmm("xmm1"), b.packed(i)])?;
                self.op(op, vec![xmm("xmm0"), xmm("xmm1")])?;
                self.op("movdqu", vec![out.packed(i), xmm("xmm0")])?;
                i += lanes;
            }
        }
        while i < out.array.length {
            let acc = out.accumulator();
            let arg = if lanes == 4 { low("ecx") } else { reg("rcx") };
            self.op("mov", vec![acc, a.memory(Some(i))])?;
            self.op("mov", vec![arg, b.memory(Some(i))])?;
            self.op(if xor { "xor" } else { "add" }, vec![acc, arg])?;
            self.op("mov", vec![out.memory(Some(i)), acc])?;
            i += 1;
        }
        Ok(())
    }

    fn initialize(&mut self, f: &Layout, array: usize, values: &[Atom]) -> Result<()> {
        let info = &f.arrays[array];
        ensure!(values.len() == info.array.length, "wrong array length");
        let mut previous = None;
        for (i, &v) in values.iter().enumerate() {
            let src = f.operand(v);
            if previous != Some(src) {
                self.op("mov", vec![reg("rax"), src])?;
                previous = Some(src);
            }
            self.op("mov", vec![info.memory(Some(i)), info.accumulator()])?;
        }
        Ok(())
    }

    fn prepare(
        &self,
        f: &mut Layout,
        value: &Rhs,
        plan: &optimize::Plan,
        pass: Option<&lang::Pass>,
    ) -> Result<Option<Prepared>> {
        let Rhs::Expression { formula, slots } = value else {
            return Ok(None);
        };
        let bindings = plan
            .constants
            .iter()
            .map(|(k, &v)| (k.clone(), v.into()))
            .collect();
        let scalar = formula.lower_scalar_bound(None, &bindings)?;
        let mut function = scalar.function;
        if let Some(pass) = pass {
            let (after, report) = pass.apply(&function)?;
            f.rule_matches += report.changes.len();
            function = after;
        }
        let code = scalar::compile_in_frame(&function, self.policy, f.spill_offset)?;
        f.expression_peak_gpr = f.expression_peak_gpr.max(code.allocation.peak_gpr);
        let stats = &code.allocation.spills;
        f.spills.slots = f.spills.slots.max(stats.slots);
        f.spills.stores += stats.stores;
        f.spills.reloads += stats.reloads;
        let inputs = slots
            .iter()
            .copied()
            .enumerate()
            .filter(|&(n, _)| {
                function.blocks[&function.range.begin_rva]
                    .params
                    .get(&scalar.arguments[n].register)
                    .is_some_and(|v| code.allocation.homes.contains_key(v))
            })
            .collect();
        Ok(Some(Prepared { inputs, code }))
    }

    fn compare(
        &mut self,
        f: &Layout,
        ty: lang::Type,
        left: Atom,
        right: Atom,
        select: bool,
    ) -> Result<()> {
        let lhs = if select { "r10" } else { "rax" };
        self.op("mov", vec![reg(lhs), f.operand(left)])?;
        self.op("mov", vec![reg("r11"), f.operand(right)])?;
        if ty == lang::Type::I32 {
            self.op(
                "cmp",
                vec![low(if select { "r10d" } else { "eax" }), low("r11d")],
            )
        } else {
            self.op("cmp", vec![reg(lhs), reg("r11")])
        }
    }

    fn value(&mut self, f: &Layout, value: &Rhs, prepared: Option<Prepared>) -> Result<()> {
        match value {
            Rhs::Select {
                ty,
                left,
                right,
                test,
                yes,
                no,
            } => {
                self.op("mov", vec![reg("rax"), f.operand(*no)])?;
                self.op("mov", vec![reg("rcx"), f.operand(*yes)])?;
                self.compare(f, *ty, *left, *right, true)?;
                self.op(condition(*test, *ty).1, vec![reg("rax"), reg("rcx")])?;
            }
            Rhs::Load { array, index } => {
                let mem = self.element(f, *array, *index)?;
                if f.arrays[*array].array.buffer.is_some() {
                    self.op("movzx", vec![low("eax"), mem])?;
                } else {
                    self.op("mov", vec![f.arrays[*array].accumulator(), mem])?;
                }
            }
            Rhs::Expression { .. } => {
                let Prepared { inputs, code } = prepared.context("missing prepared expression")?;
                for (n, slot) in inputs {
                    self.op("mov", vec![reg(ARGS[n]), f.slot(slot)])?;
                }
                for item in code.instructions {
                    self.emit(item.decoded)?;
                }
            }
            Rhs::Call {
                function,
                arguments,
            } => {
                for (n, &arg) in arguments.iter().enumerate() {
                    self.op("mov", vec![reg(ARGS[n]), f.operand(arg)])?;
                }
                let site = self.transfer("call")?;
                self.patch(site, self.functions[*function].start)?;
            }
        }
        Ok(())
    }
    fn procedure(&mut self, p: &Procedure, pass: Option<&lang::Pass>, main: bool) -> Result<()> {
        let first = self.instructions.len();
        let plans = if self.optimize {
            optimize::analyze(p)?
        } else {
            p.statements
                .iter()
                .map(|_| optimize::Plan::default())
                .collect()
        };
        let mut stats = Optimization::default();
        let call_sites = p
            .statements
            .iter()
            .filter(|s| {
                matches!(
                    s,
                    Statement::Set {
                        value: Rhs::Call { .. },
                        ..
                    } | Statement::Return(Rhs::Call { .. })
                )
            })
            .count();
        let shadow_bytes = if call_sites > 0 { 32 } else { 0 };
        let mut spill_offset = shadow_bytes + 8 * p.slots.len() as u32;
        let arrays = p
            .arrays
            .iter()
            .map(|a| {
                let offset = spill_offset;
                spill_offset += a.storage_bytes() as u32;
                ArrayLayout {
                    array: a.clone(),
                    offset,
                    stride: a.stride() as u32,
                }
            })
            .collect();
        ensure!(
            spill_offset - shadow_bytes <= 512,
            "local area exceeds 512 bytes"
        );
        let mut layout = Layout {
            name: p.name.clone(),
            start: self.pc,
            end: 0,
            frame_bytes: 0,
            spill_offset,
            arrays,
            spills: scalar::SpillStats::default(),
            shadow_bytes,
            slots: p
                .slots
                .iter()
                .enumerate()
                .map(|(i, s)| Local {
                    name: s.name.clone(),
                    ty: s.ty,
                    offset: shadow_bytes + 8 * i as u32,
                })
                .collect(),
            statements: vec![],
            trap_statements: vec![],
            call_sites,
            inline_sites: Vec::new(),
            expression_peak_gpr: 0,
            rule_matches: 0,
            optimization: None,
        };
        // All expression lifetimes end at statement boundaries. Prepare
        // before layout to reserve only the largest simultaneous requirement.
        let mut prepared = Vec::with_capacity(p.statements.len());
        for (index, s) in p.statements.iter().enumerate() {
            if plans[index].reuse.is_some() {
                stats.expressions_reused += 1;
                prepared.push(None);
                continue;
            }
            stats.constant_inputs += plans[index].constants.len();
            let expr = match s {
                Statement::Set { value, .. } | Statement::Return(value) => self
                    .prepare(&mut layout, value, &plans[index], pass)
                    .with_context(|| format!("statement {index}"))?,
                _ => None,
            };
            prepared.push(expr);
        }
        let need = spill_offset + 8 * layout.spills.slots as u32;
        let frame_bytes = if need == 0 {
            0
        } else {
            ((need + 7) / 16) * 16 + 8
        };
        layout.frame_bytes = frame_bytes;
        self.adjust("sub", frame_bytes)?;
        for i in 0..p.parameters {
            if p.slots[i].ty.word_bits() == lang::Type::U32 {
                self.op("mov", vec![low(ARG32[i]), low(ARG32[i])])?;
            }
            self.op("mov", vec![layout.slot(i), reg(ARGS[i])])?;
        }
        let mut targets = vec![];
        for (index, (s, expr)) in p.statements.iter().zip(prepared).enumerate() {
            layout.statements.push(self.pc);
            let emit_value = |builder: &mut Self, value: &Rhs| {
                if let Some(slot) = plans[index].reuse {
                    builder.op("mov", vec![reg("rax"), layout.slot(slot)])
                } else {
                    builder.value(&layout, value, expr)
                }
            };
            match s {
                Statement::Trap { .. } => {
                    layout.trap_statements.push(index);
                    self.op("ud2", vec![])?;
                }
                Statement::Map {
                    dst,
                    left,
                    right,
                    xor,
                } => self.map(&layout, *dst, *left, *right, *xor)?,
                Statement::Init { array, values } => self.initialize(&layout, *array, values)?,
                Statement::Store {
                    array,
                    index,
                    value,
                } => {
                    self.op("mov", vec![reg("rax"), layout.operand(*value)])?;
                    let mem = self.element(&layout, *array, *index)?;
                    self.op("mov", vec![mem, layout.arrays[*array].accumulator()])?;
                }
                Statement::Set { slot, value } => {
                    emit_value(self, value).with_context(|| format!("assignment {index}"))?;
                    self.op("mov", vec![layout.slot(*slot), reg("rax")])?;
                }
                Statement::Return(value) => {
                    emit_value(self, value)?;
                    self.adjust("add", frame_bytes)?;
                    self.op("ret", vec![])?;
                }
                Statement::Branch {
                    ty,
                    left,
                    test,
                    right,
                    otherwise,
                } => {
                    self.compare(&layout, *ty, *left, *right, false)?;
                    let inverse = condition(test.inverse(), *ty).0;
                    targets.push((self.transfer(inverse)?, *otherwise));
                }
                Statement::Jump(to) => targets.push((self.transfer("jmp")?, *to)),
            }
        }
        for (site, index) in targets {
            self.patch(site, layout.statements[index])?;
        }
        // Local slot reuse cannot assume that external byte accesses are stack slots.
        if self.optimize && p.arrays.iter().all(|a| a.buffer.is_none()) {
            optimize::frame(self, &mut layout, first, main, &mut stats)?;
            layout.optimization = Some(stats);
        }
        layout.end = self.pc;
        self.functions.push(layout);
        Ok(())
    }
}

/// Every instruction must survive a typed round trip after final layout.
pub fn compile(program: &Program, pass: Option<&lang::Pass>) -> Result<Body> {
    compile_with_policy(program, pass, scalar::SpillPolicy::Forbid)
}

pub fn compile_with_policy(
    program: &Program,
    pass: Option<&lang::Pass>,
    policy: scalar::SpillPolicy,
) -> Result<Body> {
    build(program, pass, policy, false, false)
}

/// Optimize the closed source program across statements and control-flow
/// edges. The original source remains the reference for Body::check.
pub fn compile_optimized(
    program: &Program,
    pass: Option<&lang::Pass>,
    policy: scalar::SpillPolicy,
) -> Result<Body> {
    build(program, pass, policy, true, false)
}

/// Specialize bounded local calls and optimize the resulting procedures.
pub fn compile_inlined(
    program: &Program,
    pass: Option<&lang::Pass>,
    policy: scalar::SpillPolicy,
) -> Result<Body> {
    build(program, pass, policy, true, true)
}

fn build(
    program: &Program,
    pass: Option<&lang::Pass>,
    policy: scalar::SpillPolicy,
    optimize: bool,
    inline: bool,
) -> Result<Body> {
    let mut builder = Builder {
        optimize,
        policy,
        ..Default::default()
    };
    for (index, f) in program.functions().iter().enumerate() {
        if inline {
            builder.inline_procedure(program, index, pass)
        } else {
            builder.procedure(f, pass, index + 1 == program.functions().len())
        }
        .with_context(|| format!("compiling {}", f.name))?;
    }
    let mut bytes = Vec::new();
    for item in &builder.instructions {
        ensure!(bytes.len() == item.offset as usize, "offset drift");
        let encoded = x64::encode::encode(&item.decoded)?;
        let decoded = x64::decode_typed(&encoded.bytes, item.offset)?;
        ensure!(
            decoded == item.decoded,
            "instruction mismatch at {}: {:?} vs {:?}",
            item.offset,
            decoded,
            item.decoded
        );
        bytes.extend(encoded.bytes);
    }
    Ok(Body {
        instructions: builder.instructions,
        bytes,
        functions: builder.functions,
    })
}
