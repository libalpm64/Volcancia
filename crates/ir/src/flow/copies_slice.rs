//! May-dependencies of a computed operand. Unlike a copy proof these
//! sources can cancel each other or belong to mutually exclusive arms.
use super::{Binding, Copies};
use crate::ir::{
    Location, Op, Value,
    flow::{
        Boundary, demand,
        incoming::{Facts, ReducedTerm},
    },
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Default)]
pub struct Sources {
    pub inputs: BTreeMap<Location, u64>,
    pub open_reads: BTreeMap<Value, u64>,
    pub opaque_calls: BTreeSet<u32>,
    pub undefined: BTreeSet<u32>,
    pub back_edges: BTreeSet<usize>,
    pub definitions: usize,
    pub expressions: usize,
}

#[derive(PartialOrd, Ord, PartialEq, Eq, Clone, Copy)]
enum Key {
    Ssa(Value),
    Class(Value),
}

impl Copies<'_> {
    /// Bit demand grows monotonically around a cycle. Keep one pending
    /// entry per value and follow only newly requested bits on each visit.
    pub fn sources(
        &mut self,
        facts: &Facts,
        roots: &BTreeMap<Value, u64>,
        reduced: bool,
    ) -> Option<Sources> {
        let mut queue: VecDeque<_> = roots.keys().copied().map(Key::Ssa).collect();
        let mut masks: BTreeMap<_, _> = roots
            .iter()
            .map(|(&v, &m)| (Key::Ssa(v), (m, 0u64)))
            .collect();
        let mut result = Sources::default();
        while let Some(key) = queue.pop_front() {
            self.remaining = self.remaining.checked_sub(1)?;
            let (requested, done) = masks.get_mut(&key)?;
            let mask = *requested & !*done;
            *done = *requested;
            if mask == 0 {
                continue;
            }
            let mut push = |value, mask| {
                let (need, seen) = masks.entry(value).or_default();
                if *need == *seen && mask & !*need != 0 {
                    queue.push_back(value)
                }
                *need |= mask;
            };
            let v = match key {
                Key::Class(id) => {
                    let (ty, bits, term) = facts.feedback.reduced_term(id)?;
                    let need = mask & ty.mask() & !bits.known;
                    match term {
                        ReducedTerm::Input(v) => push(Key::Ssa(v), need),
                        ReducedTerm::Expr(op) => demand::inputs(
                            op,
                            need,
                            |id| {
                                let (ty, bits, _) =
                                    facts.feedback.reduced_term(id).expect("closed proof DAG");
                                (ty, bits)
                            },
                            |v, m| push(Key::Class(v), m),
                        ),
                    }
                    continue;
                }
                Key::Ssa(v) => v,
            };
            let mask = mask & !facts.get(v).1.known & self.ty(v)?.mask();
            if mask == 0 {
                continue;
            }
            if reduced && let Some(id) = facts.feedback.reduced_root(v) {
                push(Key::Class(id), mask);
                continue;
            }
            let mut add = |v, m| push(Key::Ssa(v), m);
            match self.bindings[v.0 as usize]? {
                Binding::Param(at, loc) => {
                    if at == self.control.entry {
                        *result.inputs.entry(loc).or_default() |= mask;
                    }
                    for &id in &self.control.incoming[&at] {
                        if facts.unreachable.contains(&id) {
                            continue;
                        }
                        let e = self.control.edges[id];
                        if e.back_edge {
                            result.back_edges.insert(id);
                        }
                        if e.boundary == Some(Boundary::UnknownCall) {
                            result.opaque_calls.insert(e.site);
                        } else {
                            add(e.arguments(self.f)[&loc], mask);
                        }
                    }
                }
                Binding::Call(at, loc) => {
                    let summary = &self.control.calls[&at];
                    if let Some(input) = summary.results[&loc].from_input {
                        add(input, mask)
                    } else {
                        result.opaque_calls.insert(summary.site);
                    }
                }
                Binding::Local(d) => match d.op {
                    Op::Undefined => {
                        result.undefined.insert(d.rva);
                    }
                    Op::Load { address, .. } => {
                        for (i, &lane) in self.memory.loads[&v].iter().enumerate() {
                            let bits = (mask >> (8 * i)) & 255;
                            if bits == 0 {
                                continue;
                            }
                            let w = self.reaching(lane, Some(facts))?;
                            if !w.complete() {
                                *result.open_reads.entry(v).or_default() |= bits << (8 * i);
                                add(address, u64::MAX);
                            }
                            result.back_edges.extend(w.back_edges);
                            for (store, byte) in w.stores {
                                add(store, bits << (8 * byte));
                            }
                        }
                    }
                    Op::Select { condition, yes, no } => {
                        match facts.get(condition).1.concrete(crate::ir::Type::I1) {
                            Some(0) => add(no, mask),
                            Some(_) => add(yes, mask),
                            None => {
                                add(condition, 1);
                                add(yes, mask);
                                add(no, mask);
                            }
                        }
                    }
                    op => demand::inputs(op, mask, |id| facts.get(id), add),
                },
            }
        }
        result.expressions = masks.keys().filter(|k| matches!(k, Key::Class(_))).count();
        result.definitions = masks.len() - result.expressions;
        Some(result)
    }
}
