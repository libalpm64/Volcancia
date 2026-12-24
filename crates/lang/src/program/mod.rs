//! Structured local procedures. Branches use statement indices and
//! every variable has a typed, function-local slot.
mod bounds;
pub use bounds::{Access, BoundsReport, LoopProof};
mod inline;
pub mod reduce;
mod tuned;
use super::{Formula, Type};
use anyhow::{Context, Result, ensure};
pub use inline::{Expansion, InlineSkip, Visit};
use serde::Serialize;
use std::collections::BTreeMap;
pub use tuned::{Profile, Tuning};

#[derive(Debug)]
pub struct Program(pub(crate) Vec<Procedure>);

#[derive(Debug, Clone)]
pub struct Procedure {
    pub name: String,
    pub parameters: usize,
    pub slots: Vec<Slot>,
    pub arrays: Vec<Array>,
    pub result: Type,
    pub statements: Vec<Statement>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Slot {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
}

#[derive(Debug, Clone, Copy, Serialize, PartialEq)]
pub struct Buffer {
    pub pointer: usize,
    pub length: usize,
}

impl Buffer {
    pub fn pattern(self) -> volcanica_ir::BytePattern {
        volcanica_ir::BytePattern {
            seed: (self.pointer * 73 + 13) as u8,
            stride: 37,
        }
    }
}

/// Per input tuple. Memory is measured in distinct external bytes accessed
/// by each interpreter, independent of the guest address space reserved.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct VerificationBudget {
    pub memory_bytes: u64,
    pub model_steps: usize,
    pub ir_steps: u64,
}
impl Default for VerificationBudget {
    fn default() -> Self {
        Self {
            memory_bytes: 1 << 20,
            model_steps: 1_000_000,
            ir_steps: 32_000_000,
        }
    }
}

#[derive(Debug, Clone, Serialize, PartialEq)]
pub struct Array {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub buffer: Option<Buffer>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub vector: bool,
    pub name: String,
    pub ty: Type,
    /// Fixed local element count. Dynamic buffers use the parameter in Buffer.
    #[serde(skip_serializing_if = "is_dynamic")]
    pub length: usize,
    pub mutable: bool,
}

fn is_dynamic(length: &usize) -> bool {
    *length == 0
}

impl Array {
    pub fn stride(&self) -> usize {
        if self.buffer.is_some() {
            1
        } else if self.ty == Type::U32 {
            4
        } else {
            8
        }
    }
    pub fn storage_bytes(&self) -> usize {
        if self.buffer.is_some() {
            0
        } else {
            (self.length * self.stride()).next_multiple_of(8)
        }
    }
}

/// Only unsatisfied caller preconditions at the entry may exclude generated tuples.
#[derive(Debug)]
pub struct OutsideDomain(pub usize);
impl std::fmt::Display for OutsideDomain {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "precondition failed at line {}", self.0)
    }
}
impl std::error::Error for OutsideDomain {}

#[derive(Debug, Clone)]
pub enum Statement {
    /// A terminal source guard. Kept distinct from implicit array traps.
    Trap {
        reason: &'static str,
        line: usize,
    },
    Map {
        dst: usize,
        left: usize,
        right: usize,
        xor: bool,
    },
    Init {
        array: usize,
        values: Vec<Atom>,
    },
    Store {
        array: usize,
        index: Atom,
        value: Atom,
    },
    Set {
        slot: usize,
        value: Rhs,
    },
    Branch {
        ty: Type,
        left: Atom,
        test: Test,
        right: Atom,
        otherwise: usize,
    },
    Jump(usize),
    Return(Rhs),
}

#[derive(Debug, Clone)]
pub enum Rhs {
    Select {
        ty: Type,
        left: Atom,
        right: Atom,
        test: Test,
        yes: Atom,
        no: Atom,
    },
    Load {
        array: usize,
        index: Atom,
    },
    Expression {
        formula: Formula,
        slots: Vec<usize>,
    },
    Call {
        function: usize,
        arguments: Vec<Atom>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    Local(usize),
    Constant(u64),
}

#[derive(Debug, Clone, Copy)]
pub enum Test {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Type {
    // Program SSA stores word bit patterns. Signedness only matters at
    // comparisons, widening, arithmetic right shifts and the API boundary.
    pub fn word_bits(self) -> Self {
        match self {
            Self::I32 => Self::U32,
            Self::I64 => Self::U64,
            _ => self,
        }
    }
    pub fn signed_word(self) -> bool {
        matches!(self, Self::I32 | Self::I64)
    }
}

impl Test {
    pub fn compare(self, ty: Type, x: u64, y: u64) -> bool {
        let bias = match ty {
            Type::I32 => 1 << 31,
            Type::I64 => 1 << 63,
            _ => 0,
        };
        let (a, b) = (x ^ bias, y ^ bias);
        match self {
            Self::Eq => a == b,
            Self::Ne => a != b,
            Self::Lt => a < b,
            Self::Le => a <= b,
            Self::Gt => a > b,
            Self::Ge => a >= b,
        }
    }
    pub fn inverse(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }
}

impl Atom {
    fn read(self, slots: &[u64]) -> u64 {
        match self {
            Self::Local(i) => slots[i],
            Self::Constant(n) => n,
        }
    }
}

#[derive(Debug)]
pub struct Execution {
    pub result: u64,
    pub locals: Vec<Option<u64>>,
    pub arrays: Vec<Vec<u64>>,
    /// Final values of all accessed external offsets, indexed by array number.
    pub buffers: Vec<BTreeMap<u64, u8>>,
    pub bounds_checks: usize,
    pub calls: usize,
    pub branches: usize,
    pub visits: Vec<Vec<u64>>,
    pub fallthrough: Vec<Vec<u64>>,
}

struct Budget {
    remaining: usize,
    limits: VerificationBudget,
    touched: u64,
    buffers: Vec<BTreeMap<u64, u8>>,
    visits: Vec<Vec<u64>>,
    fallthrough: Vec<Vec<u64>>,
    calls: usize,
    branches: usize,
    bounds_checks: usize,
}

struct FrameResult {
    result: u64,
    locals: Vec<Option<u64>>,
    arrays: Vec<Vec<u64>>,
}

impl Budget {
    fn index(&mut self, array: &Array, id: usize, index: Atom, slots: &[u64]) -> Result<u64> {
        self.bounds_checks +=
            usize::from(array.buffer.is_some() || matches!(index, Atom::Local(_)));
        let length = array
            .buffer
            .map_or(array.length as u64, |b| slots[b.length]);
        let raw = index.read(slots);
        ensure!(
            raw < length,
            "index {raw} out of bounds for {} (length {length})",
            array.name
        );
        if let Some(b) = array.buffer
            && let std::collections::btree_map::Entry::Vacant(cell) = self.buffers[id].entry(raw)
        {
            if self.touched >= self.limits.memory_bytes {
                return Err(volcanica_ir::BudgetExceeded {
                    resource: "buffer bytes",
                    limit: self.limits.memory_bytes,
                    location: format!("{}[{raw}]", array.name),
                }
                .into());
            }
            self.touched += 1;
            cell.insert(b.pattern().at(raw));
        }
        Ok(raw)
    }
}

impl Program {
    /// A closed fragment in which each bit is independent of the other positions.
    pub fn is_bitwise_return(&self) -> bool {
        use crate::expr::{Binary, Expr, Unary};
        let f = self.entry();
        let [Statement::Return(Rhs::Expression { formula, slots })] = f.statements.as_slice()
        else {
            return false;
        };
        f.result == Type::U64
            && slots
                .iter()
                .all(|&i| i < f.parameters && f.slots[i].ty == Type::U64)
            && formula.nodes.iter().all(|n| {
                n.ty == Type::U64
                    && matches!(
                        n.expr,
                        Expr::Literal(_)
                            | Expr::Symbol(_)
                            | Expr::Unary(Unary::Complement, _)
                            | Expr::Binary(Binary::BitAnd | Binary::BitOr | Binary::BitXor, _, _)
                    )
            })
    }
    pub fn functions(&self) -> &[Procedure] {
        &self.0
    }
    pub fn entry(&self) -> &Procedure {
        self.0.last().expect("parsed program")
    }

    pub fn run(&self, inputs: &[u64], limit: usize) -> Result<Execution> {
        self.run_with_budget(
            inputs,
            VerificationBudget {
                model_steps: limit,
                ..Default::default()
            },
        )
    }

    pub fn run_with_budget(&self, inputs: &[u64], limits: VerificationBudget) -> Result<Execution> {
        ensure!(
            inputs.len() == self.entry().parameters,
            "wrong number of arguments"
        );
        for (&v, arg) in inputs.iter().zip(&self.entry().slots) {
            ensure!(
                arg.ty.word_bits() == Type::U64 || u32::try_from(v).is_ok(),
                "argument {} exceeds u32",
                arg.name
            );
        }
        let mut budget = Budget {
            remaining: limits.model_steps,
            limits,
            touched: 0,
            buffers: vec![BTreeMap::new(); self.entry().arrays.len()],
            fallthrough: self.0.iter().map(|f| vec![0; f.statements.len()]).collect(),
            visits: self.0.iter().map(|f| vec![0; f.statements.len()]).collect(),
            calls: 0,
            branches: 0,
            bounds_checks: 0,
        };
        let FrameResult {
            result,
            locals,
            arrays,
        } = self.execute(self.0.len() - 1, inputs, &mut budget)?;
        Ok(Execution {
            result,
            locals,
            arrays,
            buffers: budget.buffers,
            bounds_checks: budget.bounds_checks,
            calls: budget.calls,
            branches: budget.branches,
            visits: budget.visits,
            fallthrough: budget.fallthrough,
        })
    }

    fn execute(&self, index: usize, args: &[u64], budget: &mut Budget) -> Result<FrameResult> {
        let f = &self.0[index];
        let mut arrays = vec![Vec::<u64>::new(); f.arrays.len()];
        let mut slots = vec![0; f.slots.len()];
        slots[..args.len()].copy_from_slice(args);
        let mut initialized = vec![false; slots.len()];
        initialized[..args.len()].fill(true);
        let mut ip = 0;
        loop {
            if budget.remaining == 0 {
                return Err(volcanica_ir::BudgetExceeded {
                    resource: "statement budget",
                    limit: budget.limits.model_steps as u64,
                    location: format!("{} statement {ip}", f.name),
                }
                .into());
            }
            budget.remaining -= 1;
            budget.visits[index][ip] += 1;
            let eval = |value: &Rhs, budget: &mut Budget| -> Result<u64> {
                match value {
                    Rhs::Select {
                        ty,
                        left,
                        right,
                        test,
                        yes,
                        no,
                    } => Ok(
                        if test.compare(*ty, left.read(&slots), right.read(&slots)) {
                            yes.read(&slots)
                        } else {
                            no.read(&slots)
                        },
                    ),
                    Rhs::Load { array, index } => {
                        let at = budget.index(&f.arrays[*array], *array, *index, &slots)?;
                        if f.arrays[*array].buffer.is_some() {
                            return Ok(u64::from(budget.buffers[*array][&at]));
                        }
                        arrays[*array]
                            .get(at as usize)
                            .copied()
                            .context("read before array initialization")
                    }
                    Rhs::Expression {
                        formula,
                        slots: uses,
                    } => {
                        let bindings = uses
                            .iter()
                            .map(|&i| (format!("s{i}"), slots[i].into()))
                            .collect::<BTreeMap<_, _>>();
                        formula
                            .evaluate_output("value", &bindings)?
                            .as_u64()
                            .context("invalid integer output")
                    }
                    Rhs::Call {
                        function,
                        arguments,
                    } => {
                        let params = arguments
                            .iter()
                            .map(|arg| arg.read(&slots))
                            .collect::<Vec<_>>();
                        budget.calls += 1;
                        Ok(self.execute(*function, &params, budget)?.result)
                    }
                }
            };
            match &f.statements[ip] {
                Statement::Trap {
                    reason: "precondition",
                    line,
                } if index + 1 == self.0.len() => return Err(OutsideDomain(*line).into()),
                Statement::Trap { reason, line } => {
                    anyhow::bail!("{reason} failed in {} at line {line}", f.name)
                }
                Statement::Map {
                    dst,
                    left,
                    right,
                    xor,
                } => {
                    let a = &f.arrays[*dst];
                    for i in 0..a.length {
                        let (x, y) = (arrays[*left][i], arrays[*right][i]);
                        let v = if *xor { x ^ y } else { x.wrapping_add(y) };
                        arrays[*dst][i] = if a.ty == Type::U32 {
                            v as u32 as u64
                        } else {
                            v
                        };
                    }
                }
                Statement::Init { array, values } => {
                    arrays[*array] = values.iter().map(|v| v.read(&slots)).collect();
                }
                Statement::Store {
                    array,
                    index,
                    value,
                } => {
                    let at = budget.index(&f.arrays[*array], *array, *index, &slots)?;
                    if f.arrays[*array].buffer.is_some() {
                        budget.buffers[*array].insert(at, value.read(&slots) as u8);
                    } else {
                        *arrays[*array]
                            .get_mut(at as usize)
                            .context("write before array initialization")? = value.read(&slots);
                    }
                }
                Statement::Set { slot, value } => {
                    slots[*slot] = eval(value, budget)?;
                    initialized[*slot] = true;
                }
                Statement::Branch {
                    ty,
                    left,
                    test,
                    right,
                    otherwise,
                } => {
                    let (x, y) = (left.read(&slots), right.read(&slots));
                    let yes = test.compare(*ty, x, y);
                    budget.branches += 1;
                    budget.fallthrough[index][ip] += u64::from(yes);
                    if !yes {
                        ip = *otherwise;
                        continue;
                    }
                }
                Statement::Jump(target) => {
                    ip = *target;
                    continue;
                }
                Statement::Return(value) => {
                    let result = eval(value, budget)?;
                    let locals = initialized
                        .into_iter()
                        .zip(slots)
                        .map(|(yes, v)| yes.then_some(v))
                        .collect();
                    return Ok(FrameResult {
                        result,
                        locals,
                        arrays,
                    });
                }
            }
            ip += 1;
        }
    }
}
