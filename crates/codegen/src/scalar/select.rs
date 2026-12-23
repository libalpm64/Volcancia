//! Select two-address integer operations without source instructions.
use super::*;
use anyhow::bail;
use volcanica_ir::{Binary, Exit, Op};

#[derive(Clone, Copy)]
pub(super) enum Action {
    Literal(u64),
    Zero,
    Address { scale: u8, displacement: i32 },
    Narrow,
    Widen,
    Unary(&'static str),
    Binary(&'static str, Option<Operand>),
}

#[derive(Clone, Copy)]
pub(super) struct Step {
    pub value: Value,
    pub source: u32,
    pub ty: Type,
    pub action: Action,
    pub lhs: Option<Value>,
    pub rhs: Option<Value>,
}

pub(super) struct Plan {
    pub inputs: BTreeMap<Value, Location>,
    pub steps: Vec<Step>,
    pub result: Value,
    pub exit: u32,
}

pub(super) fn immediate(n: u64, ty: Type) -> Option<Operand> {
    let signed = if ty == Type::I32 {
        n as i32 as i64
    } else {
        n as i64
    };
    let bits = if i8::try_from(signed).is_ok() {
        8
    } else if i32::try_from(signed).is_ok() {
        32
    } else {
        return None;
    };
    Some(Operand::Immediate {
        raw: n & ((1u64 << bits) - 1),
        encoded_bits: bits,
        sign_extended: bits < ty.bits(),
    })
}

pub(super) fn select(f: &Function) -> Result<Plan> {
    f.verify()?;
    ensure!(
        f.blocks.len() == 1,
        "scalar codegen requires a single block"
    );
    let b = &f.blocks[&f.range.begin_rva];
    let Exit::Return { outputs } = &b.exit else {
        bail!("expected a return")
    };
    ensure!(
        b.definitions.iter().all(|d| !d.op.is_memory_effect()),
        "scalar codegen rejects memory effects"
    );
    ensure!(
        outputs.len() == 1 + Location::FLAGS.len()
            && Location::FLAGS
                .iter()
                .all(|k| b.params.get(k) == outputs.get(k)),
        "expected a scalar result with pass-through flag placeholders"
    );
    select_result(b, outputs[&Location::Rax])
}

// Callers check the complete exit contract before slicing the return value.
pub(super) fn select_result(b: &ir::Block, result: Value) -> Result<Plan> {
    let constants: BTreeMap<_, _> = b
        .definitions
        .iter()
        .filter_map(|d| match d.op {
            Op::Constant { bits } => Some((d.value, bits)),
            _ => None,
        })
        .collect();
    let mut live = std::collections::BTreeSet::from([result]);
    let mut steps = vec![];
    for d in b.definitions.iter().rev() {
        if !live.remove(&d.value) {
            continue;
        }
        ensure!(
            matches!(d.ty, Type::I32 | Type::I64),
            "unsupported width at {}",
            d.value
        );
        let mut step = Step {
            value: d.value,
            source: d.rva,
            ty: d.ty,
            lhs: None,
            rhs: None,
            action: Action::Literal(0),
        };
        step.action = match d.op {
            Op::Constant { bits } => Action::Literal(bits),
            Op::ByteSwap { source } => {
                step.lhs = Some(source);
                Action::Unary("bswap")
            }
            Op::Not { source } => {
                step.lhs = Some(source);
                Action::Unary("not")
            }
            Op::Extract { source, offset: 0 } if d.ty == Type::I32 => {
                step.lhs = Some(source);
                Action::Narrow
            }
            Op::Extend {
                source,
                signed: false,
            } if d.ty == Type::I64 => {
                step.lhs = Some(source);
                Action::Widen
            }
            Op::Binary {
                kind: Binary::Sub,
                lhs,
                rhs,
            } if constants.get(&lhs) == Some(&0) => {
                step.lhs = Some(rhs);
                Action::Unary("neg")
            }
            Op::Binary {
                kind,
                mut lhs,
                mut rhs,
            } => {
                let name = match kind {
                    Binary::Add => "add",
                    Binary::Sub => "sub",
                    Binary::Mul => "imul",
                    Binary::And => "and",
                    Binary::Or => "or",
                    Binary::Xor => "xor",
                    Binary::Shl => "shl",
                    Binary::LShr => "shr",
                    Binary::AShr => "sar",
                    _ => bail!("unsupported scalar operation {kind:?} at {}", d.value),
                };
                let shift = matches!(kind, Binary::Shl | Binary::LShr | Binary::AShr);
                if !shift
                    && kind != Binary::Sub
                    && constants.contains_key(&lhs)
                    && !constants.contains_key(&rhs)
                {
                    std::mem::swap(&mut lhs, &mut rhs);
                }
                let imm = if shift {
                    let &raw = constants
                        .get(&rhs)
                        .context("variable shift counts unsupported")?;
                    ensure!(
                        raw < u64::from(d.ty.bits()),
                        "saturating shift exceeds native range"
                    );
                    Some(if raw == 1 {
                        Operand::Constant { value: 1 }
                    } else {
                        Operand::Immediate {
                            raw,
                            encoded_bits: 8,
                            sign_extended: false,
                        }
                    })
                } else {
                    constants.get(&rhs).and_then(|n| immediate(*n, d.ty))
                };
                step.lhs = Some(lhs);
                step.rhs = imm.is_none().then_some(rhs);
                Action::Binary(name, imm)
            }
            _ => bail!("unsupported scalar definition {}", d.value),
        };
        live.extend(step.lhs);
        live.extend(step.rhs);
        steps.push(step);
    }
    steps.reverse();
    let inputs: BTreeMap<_, _> = b
        .params
        .iter()
        .filter_map(|(&loc, &v)| live.contains(&v).then_some((v, loc)))
        .collect();
    ensure!(
        inputs.values().all(|l| matches!(
            l,
            Location::Rcx | Location::Rdx | Location::R8 | Location::R9
        )),
        "expected Windows x64 integer arguments"
    );
    Ok(Plan {
        inputs,
        steps,
        result,
        exit: b.exit_rva,
    })
}
