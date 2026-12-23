//! Partial evaluation of typed formulas. The residual graph is shared across
//! outputs. Individual references identify nodes by their index in the graph.
mod scalar;
use super::{
    Type,
    expr::{self, Binary, Expr, Id, Node, Unary},
};
use anyhow::{Result, ensure};
pub use scalar::{Argument, Scalar};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq)]
pub struct Formula {
    pub(crate) columns: BTreeMap<String, Id>,
    pub(crate) nodes: Vec<Node>,
}

#[derive(Debug, Serialize)]
pub struct Evaluation {
    pub schema: &'static str,
    pub types: BTreeMap<String, Type>,
    pub outputs: BTreeMap<String, Value>,
    pub nodes: Vec<Value>,
}

impl Formula {
    pub fn inputs(&self) -> BTreeMap<&str, Type> {
        self.nodes
            .iter()
            .filter_map(|n| match &n.expr {
                Expr::Symbol(name) => Some((name.as_str(), n.ty)),
                _ => None,
            })
            .collect()
    }

    /// Missing inputs remain symbolic. Reject unknown names and values that
    /// would silently truncate before evaluating a single expression.
    pub fn evaluate(&self, bindings: &BTreeMap<String, Value>) -> Result<Evaluation> {
        self.validate(bindings)?;
        let mut state = State {
            bindings,
            nodes: &self.nodes,
            cache: BTreeMap::new(),
            terms: Vec::new(),
        };
        self.report(&mut state)
    }

    /// Evaluate only the selected field, so unrelated outputs cannot fault.
    pub fn evaluate_output(&self, name: &str, bindings: &BTreeMap<String, Value>) -> Result<Value> {
        self.validate(bindings)?;
        let &column = self
            .columns
            .get(name)
            .ok_or_else(|| anyhow::anyhow!("unknown output {name}"))?;
        let mut state = State {
            bindings,
            nodes: &self.nodes,
            cache: BTreeMap::new(),
            terms: Vec::new(),
        };
        let result = state.visit(column, false, false)?;
        state
            .literal(result)
            .cloned()
            .ok_or_else(|| anyhow::anyhow!("unresolved output {name}"))
    }

    fn validate(&self, bindings: &BTreeMap<String, Value>) -> Result<()> {
        let inputs = self.inputs();
        for (key, v) in bindings {
            let Some(ty) = inputs.get(key.as_str()) else {
                anyhow::bail!("unknown input {key}")
            };
            ensure!(ty.accepts(v), "input {key} expects {ty}, got {v}");
        }
        Ok(())
    }

    fn report(&self, state: &mut State<'_>) -> Result<Evaluation> {
        let mut roots = BTreeMap::new();
        let mut types = BTreeMap::new();
        for (name, &id) in &self.columns {
            let result = state
                .visit(id, false, false)
                .map_err(|e| anyhow::anyhow!("output {name}: {e}"))?;
            roots.insert(name.clone(), result);
            types.insert(name.clone(), self.nodes[id].ty);
        }
        // Drop unreachable terms after folding, including inputs eliminated by
        // identities. Number live terms in child-before-parent order.
        let live = state.live(roots.values());
        let mut nodes = vec![];
        let mut ids = vec![0; live.len()];
        for (id, t) in state.terms.iter().enumerate() {
            if !live[id] {
                continue;
            }
            let mut row = match &t.expr {
                Expr::Symbol(name) => json!({"op":"symbol","name":name}),
                Expr::Literal(v) => json!({"op":"literal","value":v}),
                Expr::Cast(a) => json!({"op":"cast","input":ids[*a]}),
                Expr::Unary(op, a) => json!({"op":op,"input":ids[*a]}),
                Expr::Binary(op, a, b) => json!({"op":op,"left":ids[*a],"right":ids[*b]}),
                _ => unreachable!(),
            };
            ids[id] = nodes.len();
            row["type"] = json!(t.ty);
            nodes.push(row);
        }
        let outputs = roots
            .into_iter()
            .map(|(key, id)| {
                let value = state
                    .literal(id)
                    .cloned()
                    .unwrap_or_else(|| json!({"node":ids[id]}));
                (key, value)
            })
            .collect();
        Ok(Evaluation {
            schema: "volcanica.formula.v1",
            types,
            outputs,
            nodes,
        })
    }
}

struct Term {
    ty: Type,
    expr: Expr,
    // A potentially failing expression cannot be discarded by an identity.
    total: bool,
}

struct State<'a> {
    nodes: &'a [Node],
    bindings: &'a BTreeMap<String, Value>,
    terms: Vec<Term>,
    cache: BTreeMap<(Id, bool, bool), Id>,
}

impl State<'_> {
    fn live<'a>(&self, roots: impl Iterator<Item = &'a Id>) -> Vec<bool> {
        let mut live = vec![false; self.terms.len()];
        for &id in roots {
            if self.literal(id).is_none() {
                live[id] = true;
            }
        }
        for (id, term) in self.terms.iter().enumerate().rev() {
            if !live[id] {
                continue;
            }
            match term.expr {
                Expr::Unary(_, a) | Expr::Cast(a) => live[a] = true,
                Expr::Binary(_, a, b) => {
                    live[a] = true;
                    live[b] = true;
                }
                _ => {}
            }
        }
        live
    }

    fn push(&mut self, ty: Type, expr: Expr, total: bool) -> Id {
        let id = self.terms.len();
        self.terms.push(Term { ty, expr, total });
        id
    }

    fn literal(&self, id: Id) -> Option<&Value> {
        match &self.terms[id].expr {
            Expr::Literal(v) => Some(v),
            _ => None,
        }
    }

    fn fold(&mut self, ty: Type, expr: Expr, value: Result<Value>, guarded: bool) -> Result<Id> {
        match value {
            Ok(v) => Ok(self.push(ty, Expr::Literal(v), true)),
            Err(_) if guarded => Ok(self.push(ty, expr, false)),
            Err(e) => Err(e),
        }
    }

    // A fault under an undecided short-circuit guard must stay in the graph
    // until the guard is known. Never reuse it for an unconditional use.
    fn visit(&mut self, id: Id, reduce: bool, guarded: bool) -> Result<Id> {
        let node = &self.nodes[id];
        let key = if matches!(node.expr, Expr::Symbol(_) | Expr::Literal(_)) {
            (id, false, false)
        } else {
            (id, reduce, guarded)
        };
        if let Some(&out) = self.cache.get(&key) {
            return Ok(out);
        }
        let ty = node.ty;
        let out = match &node.expr {
            Expr::Symbol(name) => {
                let expr = self
                    .bindings
                    .get(name)
                    .map_or_else(|| node.expr.clone(), |v| Expr::Literal(v.clone()));
                self.push(ty, expr, true)
            }
            Expr::Literal(_) => self.push(ty, node.expr.clone(), true),
            Expr::Simplify(a) => self.visit(*a, true, guarded)?,
            Expr::Cast(a) => {
                let a = self.visit(*a, reduce, guarded)?;
                if let Some(v) = self.literal(a) {
                    self.fold(ty, Expr::Cast(a), expr::cast(ty, v.clone()), guarded)?
                } else if reduce && ty == self.terms[a].ty {
                    a
                } else {
                    self.push(ty, Expr::Cast(a), self.terms[a].total && ty != Type::I64)
                }
            }
            Expr::Unary(op, a) => {
                let a = self.visit(*a, reduce, guarded)?;
                if let Some(v) = self.literal(a) {
                    self.fold(ty, Expr::Unary(*op, a), op.apply(ty, v.clone()), guarded)?
                } else {
                    let total = self.terms[a].total && !(ty == Type::I64 && *op == Unary::Negate);
                    self.push(ty, Expr::Unary(*op, a), total)
                }
            }
            Expr::Binary(op, a, b) => {
                let a = self.visit(*a, reduce, guarded)?;
                let left = self.literal(a).and_then(Value::as_bool);
                if matches!(
                    (op, left),
                    (Binary::And, Some(false)) | (Binary::Or, Some(true))
                ) {
                    a
                } else {
                    let lazy = matches!(op, Binary::And | Binary::Or) && left.is_none();
                    let b = self.visit(*b, reduce, guarded || lazy)?;
                    let expr = Expr::Binary(*op, a, b);
                    if let (Some(x), Some(y)) = (self.literal(a), self.literal(b)) {
                        self.fold(ty, expr, op.apply(ty, x.clone(), y.clone()), guarded)?
                    } else if reduce && let Some(simpler) = self.reduce(ty, *op, a, b) {
                        simpler
                    } else {
                        let total = self.terms[a].total
                            && self.terms[b].total
                            && !matches!(op, Binary::Div | Binary::Rem | Binary::Shl | Binary::Shr)
                            && !(ty == Type::I64
                                && matches!(op, Binary::Add | Binary::Sub | Binary::Mul));
                        self.push(ty, expr, total)
                    }
                }
            }
            Expr::Read(_) | Expr::Param(_) => {
                unreachable!("formula must be closed over its declared symbols")
            }
        };
        self.cache.insert(key, out);
        Ok(out)
    }

    fn reduce(&mut self, ty: Type, op: Binary, a: Id, b: Id) -> Option<Id> {
        use Binary::*;
        let int = |id| self.literal(id).and_then(Value::as_i64);
        match op {
            Add | Sub | BitOr | BitXor if int(b) == Some(0) => return Some(a),
            Add | BitOr | BitXor if int(a) == Some(0) => return Some(b),
            Mul if int(a) == Some(1) => return Some(b),
            Mul | Div if int(b) == Some(1) => return Some(a),
            BitOr | BitAnd if a == b => return Some(a),
            _ => {}
        }
        if !self.terms[a].total || !self.terms[b].total {
            return None;
        }
        match op {
            Sub | BitXor if a == b => Some(self.push(ty, Expr::Literal(json!(0)), true)),
            BitAnd | Mul if int(a) == Some(0) => Some(a),
            BitAnd | Mul if int(b) == Some(0) => Some(b),
            Add => {
                let (Expr::Binary(first, x, y), Expr::Binary(second, u, v)) =
                    (&self.terms[a].expr, &self.terms[b].expr)
                else {
                    return None;
                };
                if matches!((first, second), (BitOr, BitAnd) | (BitAnd, BitOr))
                    && ((x == u && y == v) || (x == v && y == u))
                {
                    return Some(self.push(ty, Expr::Binary(Add, *x, *y), ty != Type::I64));
                }
                None
            }
            _ => None,
        }
    }
}
