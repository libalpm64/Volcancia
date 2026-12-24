//! Bounded specialization of one direct call. Only scalar computations
//! with a statically determined path can become a caller expression.
use super::*;
use crate::expr::{self, Expr, Id, Node};
use serde_json::Value;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum InlineSkip {
    DynamicBranch,
    ArrayAccess,
    LoopLimit,
    WorkLimit,
    SizeLimit,
    Unsupported,
    RegisterPressure,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Visit {
    pub function: usize,
    pub statement: usize,
}

#[derive(Debug, Default, PartialEq, Eq, Serialize)]
pub struct Expansion {
    pub constant_arguments: usize,
    pub folded_branches: usize,
    pub loop_iterations: usize,
    pub calls: usize,
    pub terms: usize,
    pub visits: Vec<Visit>,
}

type Attempt<T> = std::result::Result<T, InlineSkip>;
type Slots = Vec<Option<Id>>;

#[derive(Default)]
struct Graph {
    nodes: Vec<Node>,
    inputs: BTreeMap<Id, usize>,
    trace: Expansion,
    work: usize,
}

impl Graph {
    fn literal(&self, id: Id) -> Option<&Value> {
        if let Expr::Literal(v) = &self.nodes[id].expr {
            Some(v)
        } else {
            None
        }
    }

    fn push(&mut self, ty: Type, expr: Expr) -> Attempt<Id> {
        self.work += 1;
        if self.work > 256 {
            return Err(InlineSkip::WorkLimit);
        }
        let folded = match expr {
            Expr::Cast(a) => self.literal(a).map(|v| expr::cast(ty, v.clone())),
            Expr::Unary(op, a) => self.literal(a).map(|v| op.apply(ty, v.clone())),
            Expr::Binary(op, a, b) => self
                .literal(a)
                .zip(self.literal(b))
                .map(|(x, y)| op.apply(ty, x.clone(), y.clone())),
            _ => None,
        };
        let expr = match folded {
            Some(result) => Expr::Literal(result.map_err(|_| InlineSkip::Unsupported)?),
            None => expr,
        };
        let depth = match expr {
            Expr::Binary(_, a, b) => self.nodes[a].depth.max(self.nodes[b].depth) + 1,
            Expr::Unary(_, a) | Expr::Cast(a) => self.nodes[a].depth + 1,
            _ => 1,
        };
        if depth > 64 {
            return Err(InlineSkip::SizeLimit);
        }
        let node = Node { ty, depth, expr };
        if let Some(id) = self.nodes.iter().position(|n| *n == node) {
            return Ok(id);
        }
        self.nodes.push(node);
        Ok(self.nodes.len() - 1)
    }

    fn argument(&mut self, a: Atom, ty: Type, slots: &Slots) -> Attempt<Id> {
        match a {
            Atom::Constant(n) => self.push(ty, Expr::Literal(n.into())),
            Atom::Local(i) => slots[i].ok_or(InlineSkip::Unsupported),
        }
    }

    fn number(&self, a: Atom, slots: &Slots) -> Attempt<u64> {
        match a {
            Atom::Constant(n) => Ok(n),
            Atom::Local(i) => slots[i]
                .and_then(|id| self.literal(id))
                .and_then(Value::as_u64)
                .ok_or(InlineSkip::DynamicBranch),
        }
    }

    fn value(&mut self, program: &Program, rhs: &Rhs, locals: &Slots) -> Attempt<Id> {
        match rhs {
            Rhs::Select { .. } => Err(InlineSkip::Unsupported),
            Rhs::Load { .. } => Err(InlineSkip::ArrayAccess),
            Rhs::Call {
                function,
                arguments,
            } => {
                let target = &program.0[*function];
                let args = arguments
                    .iter()
                    .zip(&target.slots)
                    .map(|(&a, s)| self.argument(a, s.ty.word_bits(), locals))
                    .collect::<Attempt<Vec<_>>>()?;
                self.call(program, *function, args)
            }
            Rhs::Expression { formula, slots } => {
                let mut inputs = slots.iter();
                let mut ids = Vec::new();
                for node in &formula.nodes {
                    let expr = match &node.expr {
                        Expr::Symbol(_) => {
                            let &i = inputs.next().ok_or(InlineSkip::Unsupported)?;
                            ids.push(locals[i].ok_or(InlineSkip::Unsupported)?);
                            continue;
                        }
                        Expr::Literal(v) => Expr::Literal(v.clone()),
                        Expr::Cast(a) => Expr::Cast(ids[*a]),
                        Expr::Unary(op, a) => Expr::Unary(*op, ids[*a]),
                        Expr::Binary(op, a, b) => Expr::Binary(*op, ids[*a], ids[*b]),
                        _ => return Err(InlineSkip::Unsupported),
                    };
                    ids.push(self.push(node.ty, expr)?);
                }
                Ok(ids[formula.columns["value"]])
            }
        }
    }

    fn call(&mut self, program: &Program, function: usize, args: Vec<Id>) -> Attempt<Id> {
        let f = &program.0[function];
        if !f.arrays.is_empty() {
            return Err(InlineSkip::ArrayAccess);
        }
        self.trace.calls += 1;
        let mut slots = vec![None; f.slots.len()];
        for (slot, id) in slots.iter_mut().zip(args) {
            *slot = Some(id);
        }
        let mut ip = 0;
        loop {
            if self.trace.visits.len() >= 64 {
                return Err(InlineSkip::WorkLimit);
            }
            self.trace.visits.push(Visit {
                function,
                statement: ip,
            });
            match &f.statements[ip] {
                Statement::Trap { .. } => return Err(InlineSkip::Unsupported),
                Statement::Map { .. } | Statement::Init { .. } | Statement::Store { .. } => {
                    return Err(InlineSkip::ArrayAccess);
                }
                Statement::Set { slot, value } => {
                    slots[*slot] = Some(self.value(program, value, &slots)?)
                }
                Statement::Return(rhs) => return self.value(program, rhs, &slots),
                Statement::Branch {
                    ty,
                    left,
                    right,
                    test,
                    otherwise,
                } => {
                    let x = self.number(*left, &slots)?;
                    let y = self.number(*right, &slots)?;
                    self.trace.folded_branches += 1;
                    let take = test.compare(*ty, x, y);
                    if !take {
                        ip = *otherwise;
                        continue;
                    }
                }
                Statement::Jump(to) => {
                    if *to <= ip {
                        self.trace.loop_iterations += 1;
                        if self.trace.loop_iterations > 8 {
                            return Err(InlineSkip::LoopLimit);
                        }
                    }
                    ip = *to;
                    continue;
                }
            }
            ip += 1;
        }
    }

    // Project just the result's dependencies. Unused parameters and
    // loop bookkeeping must not consume registers or prevent reuse.
    fn finish(mut self, result: Id) -> Attempt<(Rhs, Expansion)> {
        let mut live = vec![false; self.nodes.len()];
        live[result] = true;
        for (i, n) in self.nodes.iter().enumerate().rev() {
            if live[i] {
                match n.expr {
                    Expr::Unary(_, a) | Expr::Cast(a) => live[a] = true,
                    Expr::Binary(_, a, b) => {
                        live[a] = true;
                        live[b] = true;
                    }
                    _ => {}
                }
            }
        }
        let mut slots = vec![];
        let mut nodes = vec![];
        let mut ids = vec![0; self.nodes.len()];
        for (i, mut n) in self.nodes.into_iter().enumerate() {
            if !live[i] {
                continue;
            }
            match &mut n.expr {
                Expr::Symbol(_) => slots.push(self.inputs[&i]),
                Expr::Unary(_, a) | Expr::Cast(a) => *a = ids[*a],
                Expr::Binary(_, a, b) => {
                    *a = ids[*a];
                    *b = ids[*b];
                }
                _ => {}
            }
            ids[i] = nodes.len();
            nodes.push(n);
        }
        if nodes.len() > 48 {
            return Err(InlineSkip::SizeLimit);
        }
        self.trace.terms = nodes.len();
        let formula = Formula {
            columns: BTreeMap::from([("value".into(), ids[result])]),
            nodes,
        };
        Ok((Rhs::Expression { formula, slots }, self.trace))
    }
}

impl Program {
    /// Specialize a source call using constants proved at its caller.
    /// Slot numbers in the returned formula belong to the caller.
    pub fn specialize_call(
        &self,
        caller: usize,
        site: usize,
        known: &BTreeMap<usize, u64>,
    ) -> Attempt<(Rhs, Expansion)> {
        let f = self.0.get(caller).ok_or(InlineSkip::Unsupported)?;
        let rhs = match f.statements.get(site) {
            Some(Statement::Set { value, .. } | Statement::Return(value)) => value,
            _ => return Err(InlineSkip::Unsupported),
        };
        let Rhs::Call {
            function,
            arguments,
        } = rhs
        else {
            return Err(InlineSkip::Unsupported);
        };
        let mut graph = Graph::default();
        let mut slots = vec![None; f.slots.len()];
        for &a in arguments {
            if let Atom::Local(i) = a {
                let ty = f.slots[i].ty.word_bits();
                let expr = if let Some(&n) = known.get(&i) {
                    if !ty.accepts(&n.into()) {
                        return Err(InlineSkip::Unsupported);
                    }
                    Expr::Literal(n.into())
                } else {
                    Expr::Symbol(format!("s{i}"))
                };
                let id = graph.push(ty, expr)?;
                graph.inputs.insert(id, i);
                slots[i] = Some(id);
            }
        }
        graph.trace.constant_arguments = arguments
            .iter()
            .filter(|&&a| graph.number(a, &slots).is_ok())
            .count();
        let args = arguments
            .iter()
            .zip(&self.0[*function].slots)
            .map(|(&a, s)| graph.argument(a, s.ty, &slots))
            .collect::<Attempt<Vec<_>>>()?;
        let result = graph.call(self, *function, args)?;
        graph.finish(result)
    }
}
