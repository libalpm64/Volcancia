//! Bounded specialization of acyclic SSA. Pass incoming block arguments
//! simultaneously, and select a separate return expression on each path.
//! Predicates read entry registers without changing them. No path depends
//! on register assignments made for a different return.
use super::*;
use ir::{Block, Op, Target};
use std::collections::BTreeSet;

#[path = "paths_predicate.rs"]
mod predicate;

pub(super) fn compile(f: &Function, allowed: &[Location]) -> Result<Body> {
    let entry = f.range.begin_rva;
    let mut cx = Compiler {
        f,
        allowed,
        visits: 0,
        work: 0,
        inputs: BTreeSet::new(),
    };
    let mut body = cx.walk(entry, f.blocks[&entry].clone(), &mut BTreeSet::new())?;
    body.allocation.peak_gpr = body.allocation.peak_gpr.max(cx.inputs.len());
    Ok(body)
}

struct Compiler<'a> {
    f: &'a Function,
    allowed: &'a [Location],
    inputs: BTreeSet<Location>,
    visits: usize,
    work: usize,
}

impl Compiler<'_> {
    fn charge(&mut self, path: &Block) -> Result<()> {
        self.visits += 1;
        self.work += path.definitions.len();
        ensure!(
            self.visits <= 128 && self.work <= 65536,
            "leaf expansion budget exceeded"
        );
        Ok(())
    }

    fn follow(
        &mut self,
        path: &Block,
        target: &Target,
        active: &mut BTreeSet<u32>,
    ) -> Result<Body> {
        let next = &self.f.blocks[&target.rva];
        let bindings: BTreeMap<_, _> = next
            .params
            .iter()
            .map(|(loc, id)| (*id, target.arguments[loc]))
            .collect();
        let resolve = |v: &mut Value| {
            if let Some(&id) = bindings.get(v) {
                *v = id;
            }
        };
        let mut joined = next.clone();
        for d in &mut joined.definitions {
            d.op.operands(resolve);
        }
        let bind = |t: &mut Target| t.arguments.values_mut().for_each(resolve);
        match &mut joined.exit {
            Exit::Return { outputs } => outputs.values_mut().for_each(resolve),
            Exit::Jump { target } => bind(target),
            Exit::Branch {
                condition,
                taken,
                otherwise,
            } => {
                resolve(condition);
                bind(taken);
                bind(otherwise);
            }
            _ => anyhow::bail!("unsupported leaf exit"),
        }
        joined.params.clone_from(&path.params);
        joined
            .definitions
            .splice(0..0, path.definitions.iter().cloned());
        self.walk(target.rva, joined, active)
    }

    fn walk(&mut self, at: u32, path: Block, active: &mut BTreeSet<u32>) -> Result<Body> {
        self.charge(&path)?;
        ensure!(
            active.len() < 32 && active.insert(at),
            "cyclic or deep leaf graph"
        );
        let body = match &path.exit {
            Exit::Return { outputs } => self.result(&path, outputs[&Rax], 0)?,
            Exit::Jump { target } => self.follow(&path, target, active)?,
            Exit::Branch {
                condition,
                taken,
                otherwise,
            } => {
                let test = predicate::select(&path, *condition, self.allowed)?;
                self.inputs.extend(&test.inputs);
                let no = self.follow(&path, otherwise, active)?;
                let yes = self.follow(&path, taken, active)?;
                test.join(path.exit_rva, *condition, no, yes)?
            }
            _ => anyhow::bail!("unsupported leaf exit"),
        };
        active.remove(&at);
        Ok(body)
    }

    fn result(&mut self, path: &Block, result: Value, depth: usize) -> Result<Body> {
        ensure!(depth <= 8, "nested select budget exceeded");
        if let Some(condition) = boolean_return(path, result) {
            let test = predicate::select(path, condition, self.allowed)?;
            self.inputs.extend(&test.inputs);
            return test.set(path.exit_rva, condition, result);
        }
        let mut live = BTreeSet::from([result]);
        for d in path.definitions.iter().rev() {
            if !live.remove(&d.value) {
                continue;
            }
            let mut op = d.op;
            if let Op::Select { condition, yes, no } = op {
                let test = predicate::select(path, condition, self.allowed)?;
                self.inputs.extend(&test.inputs);
                let mut arm = |replacement| {
                    self.charge(path)?;
                    let mut specialized = path.clone();
                    let mut result = result;
                    let replace = |v: &mut Value| {
                        if *v == d.value {
                            *v = replacement
                        }
                    };
                    for def in &mut specialized.definitions {
                        def.op.operands(replace);
                    }
                    replace(&mut result);
                    self.result(&specialized, result, depth + 1)
                };
                return test.join(d.rva, condition, arm(no)?, arm(yes)?);
            }
            op.operands(|v| {
                live.insert(*v);
            });
        }
        let plan = select::select_result(path, result)?;
        ensure!(
            plan.inputs.values().all(|arg| self.allowed.contains(arg)),
            "undeclared argument"
        );
        self.inputs.extend(plan.inputs.values());
        emit_plan(self.f, combine(plan), SpillPolicy::Forbid, None)
    }
}

// SETcc writes just one byte. Only discard the remaining bits when the
// lifted value proves every other bit of the full RAX return is zero.
fn boolean_return(path: &Block, mut value: Value) -> Option<Value> {
    let defs: BTreeMap<_, _> = path.definitions.iter().map(|d| (d.value, d)).collect();
    loop {
        let d = defs.get(&value)?;
        if d.ty == Type::I1 {
            return Some(value);
        }
        value = match d.op {
            Op::Extend {
                source,
                signed: false,
            } => source,
            Op::Insert {
                base,
                part,
                offset: 0,
            } if matches!(defs.get(&base)?.op, Op::Constant { bits: 0 }) => part,
            _ => return None,
        };
    }
}

struct Test {
    opcode: &'static str,
    operands: Vec<Operand>,
    branch: &'static str,
    inputs: BTreeSet<Location>,
}

impl Test {
    fn set(self, source: u32, condition: Value, result: Value) -> Result<Body> {
        let mnemonic = match self.branch {
            "je" => "sete",
            "jne" => "setne",
            "jb" => "setb",
            "jae" => "setae",
            "ja" => "seta",
            "jbe" => "setbe",
            "jl" => "setl",
            "jge" => "setge",
            "jg" => "setg",
            "jle" => "setle",
            _ => anyhow::bail!("unknown Boolean condition"),
        };
        let mut body = Body {
            allocation: Allocation {
                peak_gpr: self.inputs.len() + 1,
                homes: BTreeMap::from([(result, Rax)]),
                spills: SpillStats::default(),
                reused: 0,
                rescheduled: false,
                searched_states: 0,
            },
            frame_bytes: 0,
            instructions: vec![],
            bytes: vec![],
        };
        let eax = reg(Rax, Type::I32);
        body.push(source, result, "xor", vec![eax, eax])?;
        body.push(source, condition, self.opcode, self.operands)?;
        body.push(
            source,
            result,
            mnemonic,
            vec![Operand::Register {
                name: "al",
                bits: 8,
            }],
        )?;
        body.push(source, result, "ret", vec![])?;
        Ok(body)
    }
    fn join(self, source: u32, value: Value, no: Body, yes: Body) -> Result<Body> {
        // Both arms terminate in RET, so the taken edge skips the other arm.
        let displacement = i32::try_from(no.bytes.len())?;
        let short = i8::try_from(displacement).is_ok();
        let mut body = Body {
            allocation: Allocation {
                peak_gpr: no.allocation.peak_gpr.max(yes.allocation.peak_gpr),
                reused: no.allocation.reused + yes.allocation.reused,
                rescheduled: no.allocation.rescheduled || yes.allocation.rescheduled,
                searched_states: no.allocation.searched_states + yes.allocation.searched_states,
                spills: SpillStats::default(),
                // Only report a shared home if it holds on both paths.
                homes: no
                    .allocation
                    .homes
                    .iter()
                    .filter(|(v, r)| yes.allocation.homes.get(v) == Some(r))
                    .map(|(&v, &r)| (v, r))
                    .collect(),
            },
            instructions: vec![],
            bytes: vec![],
            frame_bytes: 0,
        };
        body.push(source, value, self.opcode, self.operands)?;
        let offset = u32::try_from(body.bytes.len())?;
        let len = if short { 2 } else { 6 };
        let target_rva = i64::from(offset + len) + i64::from(displacement);
        let mut branch = crate::instruction(
            self.branch,
            Flow::Conditional,
            vec![Operand::Relative {
                encoded_bits: if short { 8 } else { 32 },
                displacement,
                target_rva,
            }],
        );
        branch.len = len as u8;
        let raw = encode::encode(&branch)?;
        ensure!(
            decode_typed(&raw.bytes, offset)? == branch,
            "branch round-trip failed"
        );
        body.instructions.push(Instruction {
            offset,
            source,
            value,
            decoded: branch,
        });
        body.bytes.extend(raw.bytes);
        for arm in [no, yes] {
            let base = u32::try_from(body.bytes.len())?;
            body.bytes.extend(arm.bytes);
            for mut item in arm.instructions {
                item.offset += base;
                if let Some(Operand::Relative { target_rva, .. }) =
                    item.decoded.operands.first_mut()
                {
                    *target_rva += i64::from(base);
                }
                body.instructions.push(item);
            }
        }
        Ok(body)
    }
}
