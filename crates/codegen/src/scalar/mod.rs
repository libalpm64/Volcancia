//! Independent code generation for pure Windows x64 integer expressions.
//! The contract observes the scalar return only. Arithmetic flags and
//! volatile registers are scratch. Optional spills use a private fixed frame.
mod allocate;
mod leaf;
pub use leaf::recompile_leaf;
mod select;
use allocate::Assigned;
pub use allocate::{Allocation, MAX_SPILL_SLOTS, SpillPolicy, SpillRequired, SpillStats};
use anyhow::{Context, Result, ensure};
use select::Action;
use serde::Serialize;
use std::collections::BTreeMap;
use volcanica_core::cfg;
use volcanica_ir::{self as ir, Function, Location, Type, Value};
use volcanica_x64::{Decoded, Flow, Operand, decode_typed, encode};

#[derive(Debug, Serialize)]
pub struct Instruction {
    pub offset: u32,
    pub source: u32,
    pub value: Value,
    pub decoded: Decoded,
}

#[derive(Debug, Serialize)]
pub struct Body {
    pub allocation: Allocation,
    pub frame_bytes: u32,
    pub instructions: Vec<Instruction>,
    pub bytes: Vec<u8>,
}

fn reg(loc: Location, w: Type) -> Operand {
    use Location::*;
    let pair = match loc {
        Rax => ("eax", "rax"),
        Rcx => ("ecx", "rcx"),
        Rdx => ("edx", "rdx"),
        R8 => ("r8d", "r8"),
        R9 => ("r9d", "r9"),
        R10 => ("r10d", "r10"),
        R11 => ("r11d", "r11"),
        _ => unreachable!("not a volatile register"),
    };
    Operand::Register {
        name: if w == Type::I32 { pair.0 } else { pair.1 },
        bits: w.bits().into(),
    }
}

impl Body {
    fn push(
        &mut self,
        source: u32,
        value: Value,
        name: &'static str,
        args: Vec<Operand>,
    ) -> Result<()> {
        let flow = if name == "ret" {
            Flow::Return
        } else {
            Flow::Next
        };
        let mut expected = super::instruction(name, flow, args);
        let encoded = encode::encode(&expected)?;
        ensure!(encoded.field.is_none(), "unexpected scalar relocation");
        let offset = u32::try_from(self.bytes.len())?;
        expected.len = u8::try_from(encoded.bytes.len())?;
        let decoded = decode_typed(&encoded.bytes, offset)?;
        ensure!(
            decoded == expected,
            "round-trip mismatch at {offset}: {expected:?} versus {decoded:?}"
        );
        self.instructions.push(Instruction {
            offset,
            source,
            value,
            decoded,
        });
        self.bytes.extend(encoded.bytes);
        Ok(())
    }

    fn adjust(&mut self, source: u32, value: Value, name: &'static str) -> Result<()> {
        if self.frame_bytes != 0 {
            self.push(
                source,
                value,
                name,
                vec![
                    Operand::Register {
                        name: "rsp",
                        bits: 64,
                    },
                    Operand::Immediate {
                        raw: self.frame_bytes.into(),
                        encoded_bits: if self.frame_bytes <= 127 { 8 } else { 32 },
                        sign_extended: true,
                    },
                ],
            )?;
        }
        Ok(())
    }

    fn emit(&mut self, assignment: Assigned, base: u32) -> Result<()> {
        let Assigned {
            transfers,
            step,
            clear_upper,
            dest,
            left,
            right,
        } = assignment;
        let (w, id, src) = (step.ty, step.value, step.source);
        for transfer in transfers {
            let register = reg(transfer.register, Type::I64);
            let displacement = i32::try_from(
                base.checked_add(transfer.slot as u32 * 8)
                    .context("spill offset overflow")?,
            )?;
            let slot = Operand::Memory {
                address_bits: 64,
                segment: None,
                base: Some("rsp"),
                index: None,
                scale: 1,
                displacement,
                bits: 64,
            };
            // Save the parent register, including the high half of a narrow
            // view. Only its explicit widening operation may clear that half.
            let args = if transfer.reload {
                vec![register, slot]
            } else {
                vec![slot, register]
            };
            self.push(src, transfer.value, "mov", args)?;
        }
        let dst = reg(dest, w);
        if let Action::Zero = step.action {
            let low = reg(dest, Type::I32);
            return self.push(src, id, "xor", vec![low, low]);
        }
        if let Action::Literal(raw) = step.action {
            let width = if u32::try_from(raw).is_ok() {
                Type::I32
            } else {
                Type::I64
            };
            return self.push(
                src,
                id,
                "mov",
                vec![
                    reg(dest, width),
                    Operand::Immediate {
                        raw,
                        encoded_bits: width.bits(),
                        sign_extended: false,
                    },
                ],
            );
        }
        let lhs = left.context("missing operand")?;
        match step.action {
            Action::Narrow | Action::Widen => {
                // 32-bit writes clear high bits. A view of a wide input
                // only requires a real write when it is widened again.
                if lhs != dest || clear_upper {
                    self.push(
                        src,
                        id,
                        "mov",
                        vec![reg(dest, Type::I32), reg(lhs, Type::I32)],
                    )?;
                }
            }
            Action::Binary("imul", Some(imm)) => {
                self.push(src, id, "imul", vec![dst, reg(lhs, w), imm])?;
            }
            Action::Unary(_) | Action::Binary(_, _) => {
                if lhs != dest {
                    self.push(src, id, "mov", vec![dst, reg(lhs, w)])?;
                }
                match step.action {
                    Action::Unary(name) => self.push(src, id, name, vec![dst])?,
                    Action::Binary(name, imm) => {
                        let second = imm
                            .or_else(|| right.map(|r| reg(r, w)))
                            .context("missing second operand")?;
                        self.push(src, id, name, vec![dst, second])?;
                    }
                    _ => unreachable!(),
                }
            }
            Action::Address {
                scale,
                displacement,
            } => {
                let name = |r| match reg(r, Type::I64) {
                    Operand::Register { name, .. } => name,
                    _ => unreachable!(),
                };
                let address = Operand::Memory {
                    address_bits: 64,
                    segment: None,
                    base: Some(name(lhs)),
                    index: right.map(name),
                    scale,
                    displacement,
                    bits: 0,
                };
                self.push(src, id, "lea", vec![dst, address])?;
            }
            Action::Literal(_) | Action::Zero => unreachable!(),
        }
        Ok(())
    }

    /// Decode the complete emitted stream afresh and lift it for independent
    /// interpreter checks. No mapping, linking or native execution.
    pub fn relift(&self) -> Result<Function> {
        let mut pc = 0;
        let mut instructions = vec![];
        for item in &self.instructions {
            ensure!(
                pc == item.offset && (pc as usize) < self.bytes.len(),
                "invalid instruction offset"
            );
            let instruction = decode_typed(&self.bytes[pc as usize..], pc)?;
            ensure!(instruction == item.decoded, "instruction drift at {pc}");
            instructions.push(cfg::Located {
                rva: pc,
                instruction,
            });
            pc = pc
                .checked_add(u32::from(item.decoded.len))
                .context("scalar range overflow")?;
        }
        ensure!(
            pc as usize == self.bytes.len() && pc != 0,
            "invalid scalar length"
        );
        leaf::relift(instructions, pc)
    }
}

/// Compile a verified scalar SSA function without consulting an image,
/// original instructions or their original register assignments.
pub fn compile(f: &Function) -> Result<Body> {
    compile_with_policy(f, SpillPolicy::Forbid)
}

pub fn compile_with_policy(f: &Function, policy: SpillPolicy) -> Result<Body> {
    lower(f, policy, None)
}

/// A typed sequence for the SDK's procedure compiler. The enclosing
/// procedure owns the frame and provides the indicated private area.
pub struct Expression {
    pub allocation: Allocation,
    pub instructions: Vec<Instruction>,
}

pub fn compile_in_frame(f: &Function, policy: SpillPolicy, base: u32) -> Result<Expression> {
    ensure!(base.is_multiple_of(8), "misaligned spill area");
    let body = lower(f, policy, Some(base))?;
    Ok(Expression {
        allocation: body.allocation,
        instructions: body.instructions,
    })
}

fn lower(f: &Function, policy: SpillPolicy, base: Option<u32>) -> Result<Body> {
    emit_plan(f, select::select(f)?, policy, base)
}

fn emit_plan(
    f: &Function,
    plan: select::Plan,
    policy: SpillPolicy,
    base: Option<u32>,
) -> Result<Body> {
    let (allocation, assignments) = allocate::assign(&plan, policy)?;
    let need = allocation.spills.slots as u32 * 8;
    // Win64 entry RSP is 8 mod 16. Round the private frame to 8 mod 16.
    let frame_bytes = if base.is_none() && need != 0 {
        ((need + 7) / 16) * 16 + 8
    } else {
        0
    };
    let mut body = Body {
        frame_bytes,
        allocation,
        instructions: vec![],
        bytes: vec![],
    };
    body.adjust(f.range.begin_rva, plan.result, "sub")?;
    for assignment in assignments {
        body.emit(assignment, base.unwrap_or(0))?;
    }
    let result = body.allocation.homes[&plan.result];
    if result != Location::Rax {
        body.push(
            plan.exit,
            plan.result,
            "mov",
            vec![reg(Location::Rax, Type::I64), reg(result, Type::I64)],
        )?;
    }
    if base.is_none() {
        body.adjust(plan.exit, plan.result, "add")?;
        body.push(plan.exit, plan.result, "ret", vec![])?;
    }
    Ok(body)
}
