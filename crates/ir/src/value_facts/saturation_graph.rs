//! A bounded e-graph over total, fixed-width terms. Value IDs in this
//! file are private node numbers. Class representatives are oldest first.
//! A rewrite adds an alternative. It never overwrites either derivation.
use super::*;
use crate::ir::{
    Definition,
    symbolic::{Reduced, Relations, Stats},
};
use std::collections::HashMap;

#[path = "graph_forms.rs"]
mod forms;
#[path = "graph_rules.rs"]
mod rules;
#[cfg(test)]
#[path = "../../../../tests/unit/ir/incoming_saturation_graph.rs"]
mod tests;

const NODE_LIMIT: usize = 96_000;
const ROUNDS: usize = 28;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::ir) enum Term {
    Input(Value),
    Expr(Op),
}

impl Term {
    fn canonical(self, roots: &[Value]) -> Self {
        let Self::Expr(mut op) = self else {
            return self;
        };
        op.operands(|v| *v = roots[v.0 as usize]);
        op.order_operands();
        Self::Expr(op)
    }
}

#[derive(Default)]
pub(super) struct Graph {
    terms: Vec<Term>,
    index: HashMap<(Type, Term), Value>,
    slots: Vec<(Type, Bits)>,
    parent: Vec<Value>,
    // Stable until the next rebuild, so signatures never use mixed keys.
    roots: Vec<Value>,
    best: Vec<Value>,
    cost: Vec<usize>,
    pub stats: Pass,
}

impl Graph {
    pub fn intern(&mut self, ty: Type, term: Term) -> Option<Value> {
        let term = term.canonical(&self.roots);
        if let Some(&v) = self.index.get(&(ty, term)) {
            return Some(v);
        }
        if self.terms.len() == NODE_LIMIT {
            self.stats.limit = Some("nodes");
            return None;
        }
        let v = Value(self.terms.len() as u32);
        self.index.insert((ty, term), v);
        self.terms.push(term);
        self.parent.push(v);
        self.roots.push(v);
        self.slots.push((ty, Bits::default()));
        self.best.push(v);
        self.cost.push(usize::MAX);
        Some(v)
    }

    pub fn root(&self, v: Value) -> Value {
        self.roots[v.0 as usize]
    }

    pub fn slot(&self, v: Value) -> (Type, Bits) {
        self.slots[self.root(v).0 as usize]
    }

    fn literal(&self, v: Value) -> Option<u64> {
        let (ty, bits) = self.slot(v);
        bits.concrete(ty)
    }

    fn find(&mut self, mut v: Value) -> Value {
        while self.parent[v.0 as usize] != v {
            let next = self.parent[v.0 as usize];
            self.parent[v.0 as usize] = self.parent[next.0 as usize];
            v = next;
        }
        v
    }

    pub(super) fn union(&mut self, a: Value, b: Value, rule: &'static str) {
        let (x, y) = (self.find(a), self.find(b));
        if x == y {
            return;
        }
        let (lo, hi) = (x.min(y), x.max(y));
        let (ty, left) = self.slots[lo.0 as usize];
        let (rhs, right) = self.slots[hi.0 as usize];
        if ty != rhs || combine(left, right).is_none() {
            self.stats.limit = Some("inconsistent");
            return;
        }
        self.parent[hi.0 as usize] = lo;
        *self.stats.merges.entry(rule).or_default() += 1;
    }

    fn equate(&mut self, v: Value, to: Reduced, rule: &'static str) {
        let other = match to {
            Reduced::Op(op) => self.intern(self.slot(v).0, Term::Expr(op)),
            Reduced::Copy(id) => Some(id),
        };
        if let Some(rhs) = other {
            self.union(v, rhs, rule);
        }
    }

    // Preserve known bits from *every* alternative, including those
    // that are too expensive to extract. No path-local masks enter here.
    fn learn(&mut self, v: Value, bits: Bits) -> bool {
        let slot = &mut self.slots[v.0 as usize].1;
        match combine(*slot, bits) {
            Some(next) if next != *slot => {
                *slot = next;
                true
            }
            Some(_) => false,
            None => {
                self.stats.limit = Some("inconsistent");
                false
            }
        }
    }

    fn rebuild(&mut self) -> bool {
        let mut changed = false;
        self.index.clear();
        for i in 0..self.terms.len() {
            let id = Value(i as u32);
            let root = self.find(id);
            self.roots[i] = root;
            changed |= self.learn(root, self.slots[i].1);
        }
        for i in 0..self.terms.len() {
            let id = Value(i as u32);
            let term = self.terms[i].canonical(&self.roots);
            let ty = self.slots[i].0;
            if let Some(&prior) = self.index.get(&(ty, term)) {
                self.union(id, prior, "congruence");
            } else {
                self.index.insert((ty, term), id);
            }
            let Term::Expr(op) = term else { continue };
            let bits = eval::eval(
                &Definition {
                    ty,
                    value: id,
                    op,
                    rva: 0,
                },
                &self.slots,
            );
            changed |= self.learn(self.root(id), bits);
        }
        changed
    }

    // Strictly positive costs give an acyclic extraction even when
    // x and x | 0 inhabit the same class. Relax only from finite children.
    fn extract(&mut self) -> bool {
        let mut changed = false;
        for (i, &term) in self.terms.iter().enumerate() {
            let mut cost = 1usize;
            if let Term::Expr(mut op) = term {
                op.operands(|v| cost = cost.saturating_add(self.cost[self.root(*v).0 as usize]));
            }
            let root = self.roots[i].0 as usize;
            if cost < self.cost[root] {
                self.cost[root] = cost;
                self.best[root] = Value(i as u32);
                changed = true;
            }
        }
        changed
    }

    pub fn cheapest(&self, v: Value) -> Option<(Term, usize)> {
        let i = self.root(v).0 as usize;
        (self.cost[i] != usize::MAX).then(|| {
            (
                self.terms[self.best[i].0 as usize].canonical(&self.roots),
                self.cost[i],
            )
        })
    }

    pub fn saturate(&mut self, work: &mut usize) {
        self.stats.initial_nodes = self.terms.len();
        for _ in 0..ROUNDS {
            let n = self.terms.len();
            if *work < n {
                self.stats.limit = Some("work");
                break;
            }
            *work -= n;
            self.stats.rounds += 1;
            self.stats.node_visits += n;
            let before = self.stats.merges.values().sum::<usize>();
            let mut bits_changed = self.rebuild();
            // A representative change can create cycles. Restart extraction
            // on the new quotient. Original terms still give a finite tree.
            self.cost.fill(usize::MAX);
            self.extract();
            let mut linear = Relations::default();
            let mut stats = Stats::default();
            let mut signatures = forms::Signatures::default();
            let empty = HashMap::new();
            for i in 0..n {
                let id = Value(i as u32);
                let ty = self.slots[i].0;
                let Term::Expr(op) = self.terms[i].canonical(&self.roots) else {
                    continue;
                };
                if let Some(bits) = self.literal(id) {
                    if !matches!(op, Op::Constant { .. }) {
                        self.equate(id, Reduced::Op(Op::Constant { bits }), "constant");
                    }
                    // The linear analysis reads operands by representative.
                    linear.reduce(
                        id,
                        ty,
                        Op::Constant { bits },
                        &self.slots,
                        &empty,
                        &mut stats,
                    );
                    continue;
                }
                if let Some((to, rule)) = self.simplify(ty, op) {
                    self.equate(id, to, rule);
                }
                // Independent representations. The linear pass models
                // sums of intersections. The other two handle products
                // with carries and per-bit functions with arbitrary masks.
                let to = linear.reduce(id, ty, op, &self.slots, &empty, &mut stats);
                if to != Reduced::Op(op) {
                    self.equate(id, to, "linear_mba");
                }
                signatures.visit(self, id, ty, op);
            }
            bits_changed |= signatures.learned;
            self.stats.form_cuts += stats.form_cuts + signatures.cuts;
            if self.stats.limit.is_some() {
                break;
            }
            if !bits_changed
                && n == self.terms.len()
                && before == self.stats.merges.values().sum::<usize>()
            {
                self.stats.saturated = true;
                break;
            }
        }
        if !self.stats.saturated && self.stats.limit.is_none() {
            self.stats.limit = Some("rounds");
        }
        // On a cut use the last rebuilt snapshot only. Late unions and
        // nodes have no readers yet. Extraction can improve independently.
        for _ in 0..4 {
            if !self.extract() {
                break;
            }
        }
        self.stats.nodes = self.terms.len();
        self.stats.classes = self
            .roots
            .iter()
            .enumerate()
            .filter(|(i, v)| *i == v.0 as usize)
            .count();
    }
}
