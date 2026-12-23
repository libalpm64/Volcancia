//! Declarative, decreasing rewrites over verified integer SSA. The language
//! cannot construct effects, control edges or arbitrary instructions.
use super::{
    Type,
    expr::{Binary, Expr, Id, Node, Unary},
};
use anyhow::{Result, bail, ensure};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use volcanica_ir::{Binary as Kind, Function, Op, Value};

#[derive(Debug)]
pub struct Pass {
    pub(crate) rules: Vec<Rule>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Proof {
    pub rule: String,
    pub bits: u8,
    pub parameters: usize,
    pub lane_cases: usize,
}

#[derive(Debug, Serialize)]
pub struct Change {
    pub rule: String,
    pub block: u32,
    pub rva: u32,
    pub original_id: Value,
    pub before: Op,
    pub replacement: Op,
}

#[derive(Debug, Serialize)]
pub struct PassReport {
    pub schema: &'static str,
    pub entry_rva: u32,
    pub partial_lift: bool,
    pub values_before: usize,
    /// Control for dead values and existing copies, measured only on a hit.
    pub cleanup_only: Option<usize>,
    pub values_after: usize,
    pub proofs: Vec<Proof>,
    pub counts: BTreeMap<String, usize>,
    pub changes: Vec<Change>,
}

#[derive(Debug)]
pub(crate) struct Rule {
    proof: Proof,
    pattern: Term,
    replacement: Term,
}

#[derive(Debug)]
enum Term {
    Arg(usize),
    Constant(u64),
    Not(Box<Term>),
    Binary(Kind, Box<Term>, Box<Term>),
}

type Args = [Option<Value>; 4];

impl Term {
    fn build(nodes: &[Node], id: Id, ty: Type, seen: &mut u8) -> Result<Self> {
        ensure!(
            nodes[id].ty == ty,
            "use one unsigned width throughout a rule"
        );
        let mut child = |i| Self::build(nodes, i, ty, seen).map(Box::new);
        Ok(match &nodes[id].expr {
            Expr::Param(n) => {
                *seen |= 1 << n;
                Self::Arg(*n)
            }
            Expr::Literal(n) => Self::Constant(n.as_u64().expect("checked unsigned literal")),
            Expr::Unary(Unary::Complement, a) => Self::Not(child(*a)?),
            Expr::Binary(op, a, b) => {
                let kind = match op {
                    Binary::Add => Kind::Add,
                    Binary::Sub => Kind::Sub,
                    Binary::BitAnd => Kind::And,
                    Binary::BitOr => Kind::Or,
                    Binary::BitXor => Kind::Xor,
                    _ => bail!("only +, -, &, |, ^ and ~ are supported in rules"),
                };
                Self::Binary(kind, child(*a)?, child(*b)?)
            }
            _ => bail!("expected a parameter, literal or supported operation"),
        })
    }

    fn cost(&self) -> usize {
        match self {
            Self::Arg(_) | Self::Constant(_) => 0,
            Self::Not(x) => 1 + x.cost(),
            Self::Binary(_, a, b) => 1 + a.cost() + b.cost(),
        }
    }

    // The IR knows x ^ x and x - x even if x contains unknown bits. There is
    // no such evidence for separately defined but equal expressions.
    fn same_parameter(a: &Self, b: &Self) -> bool {
        matches!((a,b),(Self::Arg(i),Self::Arg(j)) if i==j)
    }

    fn matches(&self, id: Value, ops: &BTreeMap<Value, Op>, args: &mut Args) -> bool {
        match (self, ops.get(&id).copied()) {
            (Self::Arg(i), _) => *args[*i].get_or_insert(id) == id,
            (Self::Constant(n), Some(Op::Constant { bits })) => *n == bits,
            (Self::Not(a), Some(Op::Not { source })) => a.matches(source, ops, args),
            (Self::Binary(k, a, b), Some(Op::Binary { kind, lhs, rhs })) => {
                *k == kind
                    && (!matches!(kind, Kind::Xor | Kind::Sub)
                        || lhs != rhs
                        || Self::same_parameter(a, b))
                    && a.matches(lhs, ops, args)
                    && b.matches(rhs, ops, args)
            }
            _ => false,
        }
    }

    fn emit(&self, args: &Args) -> Option<Op> {
        let get = |x: &Term| if let Self::Arg(i) = x { args[*i] } else { None };
        Some(match self {
            Self::Arg(_) => Op::Extract {
                source: get(self)?,
                offset: 0,
            },
            Self::Constant(bits) => Op::Constant { bits: *bits },
            Self::Not(a) => Op::Not { source: get(a)? },
            Self::Binary(kind, a, b) => {
                let (lhs, rhs) = (get(a)?, get(b)?);
                if matches!(kind, Kind::Xor | Kind::Sub)
                    && lhs == rhs
                    && !Self::same_parameter(a, b)
                {
                    return None;
                }
                Op::Binary {
                    kind: *kind,
                    lhs,
                    rhs,
                }
            }
        })
    }

    // Always visit both nodes, in postorder. Arithmetic nodes on both
    // sides have independent, stable carry slots in a joint state.
    fn lane(&self, bit: u8, env: &[Lane; 4], state: &mut Carries, slot: &mut usize) -> Lane {
        match self {
            Self::Arg(i) => env[*i],
            Self::Constant(n) => Some(n & (1u64 << bit) != 0),
            Self::Not(a) => Some(!a.lane(bit, env, state, slot)?),
            Self::Binary(Kind::Xor | Kind::Sub, a, b) if Self::same_parameter(a, b) => Some(false),
            Self::Binary(kind, a, b) => {
                let x = a.lane(bit, env, state, slot);
                let y = b.lane(bit, env, state, slot);
                match (kind, x, y) {
                    (Kind::Add | Kind::Sub, _, _) => {
                        let incoming = state[*slot];
                        // Carry = majority(x,y,c). Borrow = majority(!x,y,c).
                        // Both agree with the IR's low/high prefix extremes.
                        let first = if *kind == Kind::Sub { x.map(|v| !v) } else { x };
                        let majority = [first, y, incoming];
                        state[*slot] = if majority.iter().filter(|&&v| v == Some(true)).count() >= 2
                        {
                            Some(true)
                        } else if majority.iter().filter(|&&v| v == Some(false)).count() >= 2 {
                            Some(false)
                        } else {
                            None
                        };
                        *slot += 1;
                        Some(x? ^ y? ^ incoming?)
                    }
                    (Kind::And, Some(false), _) | (Kind::And, _, Some(false)) => Some(false),
                    (Kind::Or, Some(true), _) | (Kind::Or, _, Some(true)) => Some(true),
                    (Kind::And | Kind::Or, Some(x), Some(_)) => Some(x),
                    (Kind::Xor, Some(x), Some(y)) => Some(x ^ y),
                    _ => None,
                }
            }
        }
    }
}

type Lane = Option<bool>;
type Carries = [Lane; 4];

// Every possible input prefix reaches one of these joint carry states.
// Check all continuations at the next bit, merging equal states. Overflow
// beyond the word width is unobservable for these pure value expressions.
fn prove(pattern: &Term, replacement: &Term, bits: u8, arity: usize) -> Result<usize> {
    let combinations = 3usize.pow(arity as u32);
    let mut states = BTreeSet::from([[Some(false); 4]]);
    let mut checked = 0;
    for bit in 0..bits {
        let mut next = BTreeSet::new();
        for previous in states {
            for case in 0..combinations {
                let mut n = case;
                let env = std::array::from_fn(|_| {
                    let lane = [Some(false), Some(true), None][n % 3];
                    n /= 3;
                    lane
                });
                let mut state = previous;
                let mut slot = 0;
                let a = pattern.lane(bit, &env, &mut state, &mut slot);
                let b = replacement.lane(bit, &env, &mut state, &mut slot);
                ensure!(
                    a == b,
                    "counterexample at bit {bit}, inputs {:?}, incoming {previous:?}: {a:?} versus {b:?} (None is unknown)",
                    &env[..arity]
                );
                next.insert(state);
                checked += 1;
            }
        }
        states = next;
    }
    Ok(checked)
}

impl Rule {
    pub(super) fn new(
        name: &str,
        params: &[Type],
        nodes: &[Node],
        lhs: Id,
        rhs: Id,
    ) -> Result<Self> {
        ensure!(
            (1..=4).contains(&params.len()),
            "expected one to four parameters"
        );
        let ty = params[0];
        ensure!(
            matches!(ty, Type::U8 | Type::U16 | Type::U32 | Type::U64)
                && params.iter().all(|&t| t == ty),
            "expected a single unsigned type"
        );
        let bits = ty.bits().unwrap();
        let mut seen = 0;
        let pattern = Term::build(nodes, lhs, ty, &mut seen)?;
        ensure!(
            seen == (1 << params.len()) - 1,
            "bind all parameters on the left"
        );
        let replacement = Term::build(nodes, rhs, ty, &mut seen)?;
        ensure!(
            pattern.cost() > replacement.cost(),
            "replacement must use fewer operations"
        );
        ensure!(
            replacement
                .emit(&std::array::from_fn(|i| Some(Value(i as u32))))
                .is_some(),
            "replacement must be an input, literal or one operation on inputs"
        );
        ensure!(nodes.len() <= 64, "rule exceeds 64 expression nodes");
        ensure!(
            nodes
                .iter()
                .filter(|n| matches!(n.expr, Expr::Binary(Binary::Add | Binary::Sub, _, _)))
                .count()
                <= 4,
            "at most four additions or subtractions per rule"
        );
        let lane_cases = prove(&pattern, &replacement, bits, params.len())?;
        Ok(Self {
            pattern,
            replacement,
            proof: Proof {
                rule: name.into(),
                bits,
                parameters: params.len(),
                lane_cases,
            },
        })
    }
}

impl Pass {
    pub fn proofs(&self) -> impl Iterator<Item = &Proof> {
        self.rules.iter().map(|r| &r.proof)
    }

    /// One definition-order traversal. No speculative retries, callee edits,
    /// global optimization or mutations to the caller's function.
    pub fn apply(&self, f: &Function) -> Result<(Function, PassReport)> {
        f.verify()?;
        let mut result = f.clone();
        let mut changes = Vec::new();
        let mut counts: BTreeMap<_, _> = self.proofs().map(|p| (p.rule.clone(), 0)).collect();
        for (&block, b) in &mut result.blocks {
            let mut ops = BTreeMap::new();
            for d in &mut b.definitions {
                ops.insert(d.value, d.op);
                if !matches!(
                    d.op,
                    Op::Not { .. }
                        | Op::Binary {
                            kind: Kind::And | Kind::Or | Kind::Xor | Kind::Add | Kind::Sub,
                            ..
                        }
                ) {
                    continue;
                }
                for rule in &self.rules {
                    if rule.proof.bits != d.ty.bits() {
                        continue;
                    }
                    let mut args = [None; 4];
                    if rule.pattern.matches(d.value, &ops, &mut args)
                        && let Some(replacement) = rule.replacement.emit(&args)
                    {
                        let name = &rule.proof.rule;
                        *counts.get_mut(name).unwrap() += 1;
                        changes.push(Change {
                            rule: name.clone(),
                            block,
                            rva: d.rva,
                            original_id: d.value,
                            before: d.op,
                            replacement,
                        });
                        d.op = replacement;
                        ops.insert(d.value, replacement);
                        break;
                    }
                }
            }
        }
        let cleanup_only = if changes.is_empty() {
            None
        } else {
            result = result.eliminate_copies()?;
            Some(f.eliminate_copies()?.value_count())
        };
        let report = PassReport {
            schema: "volcanica.pass.x64.v1",
            entry_rva: f.range.begin_rva,
            partial_lift: f.is_partial(),
            values_before: f.value_count(),
            cleanup_only,
            values_after: result.value_count(),
            proofs: self.proofs().cloned().collect(),
            counts,
            changes,
        };
        Ok((result, report))
    }
}
