//! Source-level proofs only. No optimization or runtime check depends on these results.
use super::{Atom, Procedure, Program, Rhs, Statement, Test, Type};
use crate::expr::{Binary, Expr};
use serde::Serialize;
use std::collections::{BTreeSet, VecDeque};

#[derive(Debug, Serialize)]
pub struct BoundsReport {
    pub accesses: Vec<Access>,
    pub loops: Vec<LoopProof>,
}

#[derive(Debug, Serialize)]
pub struct Access {
    pub statement: usize,
    pub buffer: String,
    pub predicate: String,
    pub proven: bool,
}

#[derive(Debug, Serialize)]
pub struct LoopProof {
    pub header: usize,
    pub invariant: Option<String>,
    pub decreasing: Option<String>,
    pub proven: bool,
}

// A fact (x, n) means x < n on every path reaching this statement.
// The right-hand side always refers to an immutable length parameter.
type Facts = BTreeSet<(Atom, usize)>;

fn atom(rhs: &Rhs) -> Option<Atom> {
    let Rhs::Expression { formula, slots } = rhs else {
        return None;
    };
    match &formula.nodes[*formula.columns.get("value")?].expr {
        Expr::Symbol(_) if slots.len() == 1 => Some(Atom::Local(slots[0])),
        Expr::Literal(v) => v.as_u64().map(Atom::Constant),
        _ => None,
    }
}

fn increment(rhs: &Rhs, i: usize) -> bool {
    let Rhs::Expression { formula, slots } = rhs else {
        return false;
    };
    let root = &formula.nodes[formula.columns["value"]];
    let Expr::Binary(Binary::Add, a, b) = root.expr else {
        return false;
    };
    root.ty == Type::U64
        && slots.as_slice() == [i]
        && matches!(formula.nodes[a].expr, Expr::Symbol(_))
        && matches!(&formula.nodes[b].expr, Expr::Literal(v) if v.as_u64()==Some(1))
}

// Resolve immutable captured range bounds, never mutable locals or casts.
fn parameter(f: &Procedure, x: Atom) -> Option<usize> {
    let Atom::Local(i) = x else { return None };
    if i < f.parameters {
        return Some(i);
    }
    if f.slots[i].mutable {
        return None;
    }
    let mut defs = f.statements.iter().filter_map(|s| match s {
        Statement::Set { slot, value } if *slot == i => Some(value),
        _ => None,
    });
    let Atom::Local(p) = atom(defs.next()?)? else {
        return None;
    };
    (p < f.parameters && defs.next().is_none()).then_some(p)
}

fn assume(f: &Procedure, facts: &mut Facts, test: Test, a: Atom, b: Atom) {
    let (index, bound) = match (test, a, b) {
        (Test::Lt, _, _) => (a, b),
        (Test::Gt, _, _) => (b, a),
        (Test::Ge, _, Atom::Constant(k @ 1..)) => (Atom::Constant(k - 1), a),
        (Test::Le, Atom::Constant(k @ 1..), _) => (Atom::Constant(k - 1), b),
        (Test::Ne, _, Atom::Constant(0)) => (b, a),
        (Test::Ne, Atom::Constant(0), _) => (a, b),
        _ => return,
    };
    if let Some(n) = parameter(f, bound) {
        facts.insert((index, n));
    }
}

fn facts_at(f: &Procedure) -> Vec<Option<Facts>> {
    let mut incoming = vec![None; f.statements.len()];
    incoming[0] = Some(Facts::new());
    let mut queue = VecDeque::from([0]);
    while let Some(pc) = queue.pop_front() {
        let mut facts = incoming[pc].clone().unwrap();
        let mut send = |to: usize, next: Facts| {
            if let Some(old) = &mut incoming[to] {
                let before = old.len();
                old.retain(|fact| next.contains(fact));
                if old.len() == before {
                    return;
                }
            } else {
                incoming[to] = Some(next)
            }
            queue.push_back(to);
        };
        match &f.statements[pc] {
            Statement::Return(_) | Statement::Trap { .. } => continue,
            Statement::Jump(to) => {
                send(*to, facts);
                continue;
            }
            Statement::Branch {
                ty,
                left,
                test,
                right,
                otherwise,
            } => {
                let mut no = facts.clone();
                if *ty == Type::U64 {
                    assume(f, &mut facts, *test, *left, *right);
                    assume(f, &mut no, test.inverse(), *left, *right);
                }
                send(*otherwise, no);
            }
            Statement::Set { slot, value } => {
                let dst = Atom::Local(*slot);
                // n-k is below n exactly when k is positive and n >= k.
                if let Rhs::Expression { formula, slots } = value
                    && let [n] = slots.as_slice()
                    && *n < f.parameters
                    && let root = &formula.nodes[formula.columns["value"]]
                    && root.ty == Type::U64
                    && let Expr::Binary(Binary::Sub, a, b) = root.expr
                    && matches!(formula.nodes[a].expr, Expr::Symbol(_))
                    && let Expr::Literal(k) = &formula.nodes[b].expr
                    && let Some(k @ 1..) = k.as_u64()
                    && facts
                        .iter()
                        .any(|&(x, length)| length == *n && matches!(x,Atom::Constant(j) if j>=k-1))
                {
                    facts.retain(|(x, _)| *x != dst);
                    facts.insert((dst, *n));
                    send(pc + 1, facts);
                    continue;
                }
                let copies: Vec<_> = facts
                    .iter()
                    .filter(|(x, _)| Some(*x) == atom(value))
                    .map(|(_, n)| (dst, *n))
                    .collect();
                facts.retain(|(x, _)| *x != dst);
                facts.extend(copies);
            }
            _ => {}
        }
        send(pc + 1, facts);
    }
    incoming
}

// Prove initiation, preservation and progress for a single-entry, straight-line
// counted loop. The strict unsigned guard implies i+1 <= n <= MAX, so the
// increment cannot wrap. Every back edge decreases n-i by exactly one.
fn induction(f: &Procedure, head: usize, tail: usize) -> Option<(String, String)> {
    let code = &f.statements;
    let Statement::Branch {
        ty: Type::U64,
        left: Atom::Local(i),
        test: Test::Lt,
        right,
        otherwise,
    } = code[head]
    else {
        return None;
    };
    let n = parameter(f, right)?;
    if otherwise != tail + 1 || tail <= head + 1 {
        return None;
    }
    let Statement::Set { slot, value } = &code[tail - 1] else {
        return None;
    };
    if *slot != i || !increment(value, i) {
        return None;
    }
    let start = code[..head]
        .iter()
        .rposition(|s| matches!(s,Statement::Set{slot,..} if *slot==i))?;
    let Statement::Set { value, .. } = &code[start] else {
        return None;
    };
    if atom(value) != Some(Atom::Constant(0)) {
        return None;
    }
    for (pc, s) in code.iter().enumerate() {
        if pc == head || pc == tail {
            continue;
        }
        let target = match s {
            Statement::Branch { otherwise, .. } => Some(*otherwise),
            Statement::Jump(to) => Some(*to),
            _ => None,
        };
        if target.is_some_and(|to| start < to && to <= tail) {
            return None;
        }
        if start < pc
            && pc < tail - 1
            && (target.is_some()
                || matches!(s, Statement::Set{slot,..} if *slot==i)
                || matches!(s, Statement::Trap { .. } | Statement::Return(_)))
        {
            return None;
        }
    }
    // range() lowers to a private counter and a read-only user alias.
    let i = match &code[head + 1] {
        Statement::Set { slot, value }
            if f.slots[i].name.starts_with("__vc_i") && atom(value) == Some(Atom::Local(i)) =>
        {
            &f.slots[*slot].name
        }
        _ => &f.slots[i].name,
    };
    let n = &f.slots[n].name;
    Some((format!("0 <= {i} <= {n}"), format!("{n} - {i}")))
}

impl Program {
    pub fn prove_bounds(&self) -> BoundsReport {
        let f = self.entry();
        let incoming = facts_at(f);
        let mut report = BoundsReport {
            accesses: vec![],
            loops: vec![],
        };
        for (pc, s) in f.statements.iter().enumerate() {
            let (array, index) = match s {
                Statement::Store { array, index, .. }
                | Statement::Set {
                    value: Rhs::Load { array, index },
                    ..
                }
                | Statement::Return(Rhs::Load { array, index }) => (*array, *index),
                Statement::Jump(head) if *head < pc => {
                    let proof = induction(f, *head, pc);
                    report.loops.push(LoopProof {
                        header: *head,
                        proven: proof.is_some(),
                        invariant: proof.as_ref().map(|p| p.0.clone()),
                        decreasing: proof.map(|p| p.1),
                    });
                    continue;
                }
                _ => continue,
            };
            let a = &f.arrays[array];
            let Some(b) = a.buffer else { continue };
            let proven = incoming[pc].as_ref().is_some_and(|facts| {
                facts.iter().any(|&(x, n)| {
                    n == b.length
                        && (x == index
                            || matches!((index,x),(Atom::Constant(i),Atom::Constant(j)) if i<=j))
                })
            });
            let name = match index {
                Atom::Local(i) => f.slots[i].name.clone(),
                Atom::Constant(k) => k.to_string(),
            };
            report.accesses.push(Access {
                statement: pc,
                buffer: a.name.clone(),
                predicate: format!("{name} < {}", f.slots[b.length].name),
                proven,
            });
        }
        report
    }
}
