//! Choose a variable order for the local inputs of a return guard.
//! Inputs participating in the same comparison or word computation need
//! their bits interleaved. Independent words can be contiguous, avoiding a
//! cross product when the callee combines many unrelated Boolean tests.
//! This changes only the order. Every SSA input retains its own identity.
use super::super::calls::{CallSummary, Expression};
use crate::ir::{Bits, Type, Value};
use std::collections::HashMap;

// Index zero represents all words that can also be used outside the call.
struct Groups(Vec<usize>);
impl Groups {
    fn root(&mut self, mut i: usize) -> usize {
        while self.0[i] != i {
            self.0[i] = self.0[self.0[i]];
            i = self.0[i];
        }
        i
    }

    fn join(&mut self, a: usize, b: usize) {
        let a = self.root(a);
        let b = self.root(b);
        self.0[a.max(b)] = a.min(b);
    }
}

pub(super) fn order_call(
    order: &mut HashMap<Value, u32>,
    summary: &CallSummary,
    terms: &[(Type, Bits)],
    offset: usize,
    previous: usize,
) {
    let mut groups = Groups((0..=terms.len()).collect());
    let mut inputs = Vec::new();
    for (i, term) in summary.terms.iter().enumerate() {
        let id = i + 1;
        match term.source {
            Expression::Input { .. }
            | Expression::Read {
                caller_store: Some(_),
                ..
            } => groups.join(id, 0),
            Expression::Read { .. }
            | Expression::Opaque { .. }
            | Expression::Merge { .. }
            | Expression::LoopValue { .. } => inputs.push(i),
            source => {
                source.operands(|v| {
                    let idx = v.0 as usize;
                    let (ty, bits) = terms[idx];
                    // Comparisons join their word operands. Boolean logic
                    // above them keeps those groups separate. Constants
                    // don't constrain the order of any variables.
                    if ty != Type::I1 && bits.concrete(ty).is_none() {
                        groups.join(id, idx + 1);
                    }
                });
            }
        }
    }
    for result in summary.results.values() {
        if let Some(v) = result.term {
            groups.join(v.0 as usize + 1, 0);
        }
    }
    for i in inputs {
        let group = groups.root(i + 1);
        if group != 0 {
            order.insert(Value((offset + i) as u32), (previous + group) as u32);
        }
    }
}
