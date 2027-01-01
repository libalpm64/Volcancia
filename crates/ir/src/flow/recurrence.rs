//! Solve one iteration at a time. A header is a fresh vector of symbols.
//! Each other parameter starts unseen, acquires one expression and becomes
//! opaque on disagreement. We never assume how often a back edge is taken.
use super::{Control, Exit, Function, Location, Loop, Value};
use crate::ir::{Binary, Definition, Op, Type};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Update {
    /// Compute modulo width, then zero-extend to the destination type.
    Affine {
        parameter: Value,
        width: Type,
        delta: i64,
    },
    /// Truncated sum of two incoming header values and a constant.
    Sum {
        left: Value,
        right: Value,
        width: Type,
        delta: i64,
    },
    Constant {
        bits: u64,
    },
    Compare {
        parameter: Value,
        width: Type,
        equal: bool,
        bits: u64,
    },
    Undefined,
    Call,
    Opaque,
}

#[derive(Debug, Serialize)]
pub struct Recurrence {
    pub location: Location,
    pub parameter: Value,
    /// Indexed by back edge. The operands are the previous header state.
    pub updates: BTreeMap<usize, Update>,
    pub invariant: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub evolution: Option<Evolution>,
}

/// A header load and the store feeding its next occurrence. An absent
/// store means the byte graph could not prove one contiguous writer.
#[derive(Debug, Serialize)]
pub struct MemoryUpdate {
    pub store: Option<Value>,
    pub relation: Update,
}

#[derive(Debug, Serialize)]
pub struct MemoryRecurrence {
    pub load: Value,
    pub width: Type,
    pub updates: BTreeMap<usize, MemoryUpdate>,
    /// Every back edge adds this delta to the value seen on this visit.
    pub step: Option<i64>,
}

impl MemoryRecurrence {
    pub fn after(&self, first: u64, n: u64) -> Option<u64> {
        if n == 0 {
            return Some(first & self.width.mask());
        }
        Some(first.wrapping_add(n.wrapping_mul(self.step? as u64)) & self.width.mask())
    }
}

type Values = HashMap<Value, Update>;

fn shifted(x: Update, add: u64, ty: Type) -> Update {
    use Update::*;
    match x {
        Constant { bits } => Constant {
            bits: bits.wrapping_add(add) & ty.mask(),
        },
        Affine {
            parameter,
            width,
            delta,
        } if width.bits() >= ty.bits() => Affine {
            parameter,
            width: ty,
            delta: ty.extend((delta as u64).wrapping_add(add)) as i64,
        },
        Sum {
            left,
            right,
            width,
            delta,
        } if width.bits() >= ty.bits() => Sum {
            left,
            right,
            width: ty,
            delta: ty.extend((delta as u64).wrapping_add(add)) as i64,
        },
        _ => Opaque,
    }
}

pub(super) fn evaluate(d: &Definition, values: &Values) -> Update {
    use Binary::*;
    use Update::*;
    let get = |id| values.get(&id).copied().unwrap_or(Opaque);
    let ty = d.ty;
    match d.op {
        Op::Constant { bits } => Constant { bits },
        Op::Undefined => Undefined,
        Op::Store { source, .. } => get(source),
        Op::Extract { source, offset: 0 } => shifted(get(source), 0, ty),
        Op::Extend {
            source,
            signed: false,
        } => match get(source) {
            x @ (Constant { .. } | Affine { .. } | Sum { .. }) => x,
            _ => Opaque,
        },
        Op::Not { source } => match get(source) {
            Compare {
                parameter,
                width,
                equal,
                bits,
            } if ty == Type::I1 => Compare {
                parameter,
                width,
                equal: !equal,
                bits,
            },
            Constant { bits } => Constant {
                bits: !bits & ty.mask(),
            },
            _ => Opaque,
        },
        binary_op!(And | Or, lhs, rhs) if lhs == rhs => get(lhs),
        binary_op!(Xor | Sub, lhs, rhs) if lhs == rhs => Constant { bits: 0 },
        Op::Binary { kind, lhs, rhs } => match (kind, get(lhs), get(rhs)) {
            (Add, x, Constant { bits }) | (Add, Constant { bits }, x) => shifted(x, bits, ty),
            (Sub, x, Constant { bits }) => shifted(x, bits.wrapping_neg(), ty),
            (
                Add,
                Affine {
                    parameter: a,
                    width: wa,
                    delta: c,
                },
                Affine {
                    parameter: b,
                    width: wb,
                    delta: d,
                },
            ) if wa.bits() >= ty.bits() && wb.bits() >= ty.bits() => Sum {
                left: a.min(b),
                right: a.max(b),
                width: ty,
                delta: ty.extend(c.wrapping_add(d) as u64) as i64,
            },
            (
                Eq,
                Affine {
                    parameter,
                    width,
                    delta,
                },
                Constant { bits },
            )
            | (
                Eq,
                Constant { bits },
                Affine {
                    parameter,
                    width,
                    delta,
                },
            ) if bits <= width.mask() => Compare {
                parameter,
                width,
                equal: true,
                bits: bits.wrapping_sub(delta as u64) & width.mask(),
            },
            _ => Opaque,
        },
        Op::Select { yes, no, .. } if get(yes) == get(no) => get(yes),
        _ => Opaque,
    }
}

// Interpret a site's pure expression DAG over the loop's symbolic header.
// A callee read of an outside store has no per-iteration identity here.
// Only reuse caller inputs and stores actually indexed in this iteration.
fn call_updates(summary: &super::calls::CallSummary, values: &mut Values) {
    use super::calls::Expression;
    let mut terms = Values::new();
    for (n, t) in summary.terms.iter().enumerate() {
        let value = Value(n as u32);
        let u = match t.source {
            Expression::Input { value }
            | Expression::Read {
                caller_store: Some(value),
                ..
            } => values.get(&value).copied().unwrap_or(Update::Opaque),
            Expression::Copy { term } => terms[&term],
            Expression::Merge { left, right } if terms[&left] == terms[&right] => terms[&left],
            Expression::Apply { operation } => evaluate(
                &Definition {
                    value,
                    ty: t.ty,
                    rva: t.site,
                    op: operation,
                },
                &terms,
            ),
            _ => Update::Opaque,
        };
        terms.insert(value, u);
    }
    for r in summary.results.values() {
        values.insert(r.value, r.term.map(|id| terms[&id]).unwrap_or(Update::Call));
    }
}

fn call_barrier(graph: &Control, edge: super::Edge) -> bool {
    edge.boundary.is_some() && !graph.calls.get(&edge.from).is_some_and(|s| s.summarized())
}

pub(super) fn solve(
    f: &Function,
    graph: &Control,
    memory: &super::MemorySsa,
    region: &mut Loop,
    budget: &mut usize,
) -> Option<()> {
    let header = region.header?;
    let mut values = Values::new();
    // Only loads of incoming memory qualify. A store earlier in the
    // header, an atomic access or a partial clobber breaks this identity.
    let memory_inputs: BTreeMap<_, _> = f.blocks[&header]
        .definitions
        .iter()
        .filter(|d| {
            memory.loads.get(&d.value).is_some_and(|lanes| {
                lanes.iter().all(|v|
            matches!(v,super::ByteDef::Phi{version} if memory.phis[*version].block==header))
            })
        })
        .map(|d| (d.value, d.ty))
        .collect();
    *budget = budget.checked_sub(
        memory_inputs
            .len()
            .saturating_mul(region.back_edges.len())
            .saturating_mul(8),
    )?;
    let mut queue = crate::ir::dataflow::Worklist::coalesced();
    queue.schedule(header);
    let mut reached = BTreeSet::from([header]);
    for (&loc, &parameter) in &f.blocks[&header].params {
        values.insert(
            parameter,
            Update::Affine {
                parameter,
                width: loc.ty(),
                delta: 0,
            },
        );
    }
    while let Some(at) = queue.pop() {
        let b = &f.blocks[&at];
        *budget = budget.checked_sub(1 + b.definitions.len() + b.params.len())?;
        for d in &b.definitions {
            let value = if at == header && memory_inputs.contains_key(&d.value) {
                Update::Affine {
                    parameter: d.value,
                    width: d.ty,
                    delta: 0,
                }
            } else {
                evaluate(d, &values)
            };
            values.insert(d.value, value);
        }
        if let Some(summary) = graph.calls.get(&at) {
            *budget = budget.checked_sub(summary.terms.len() + summary.results.len())?;
            call_updates(summary, &mut values);
        }
        for &id in &graph.outgoing[&at] {
            let edge = graph.edges[id];
            if edge.to == header || !region.blocks.contains(&edge.to) {
                continue;
            }
            let args = edge.arguments(f);
            let mut changed = reached.insert(edge.to);
            for (&loc, &param) in &f.blocks[&edge.to].params {
                let x = if call_barrier(graph, edge) {
                    Update::Call
                } else {
                    values.get(&args[&loc]).copied().unwrap_or(Update::Opaque)
                };
                let new = match values.get(&param) {
                    Some(&v) if v == x || v == Update::Opaque => continue,
                    Some(_) => Update::Opaque,
                    None => x,
                };
                changed = true;
                values.insert(param, new);
            }
            if changed {
                queue.schedule(edge.to);
            }
        }
    }
    // Record only facts from the fixed point. On budget exhaustion no
    // intermediate optimistic claim escapes to the caller.
    for &at in &region.blocks {
        if let Exit::Branch { condition, .. } = f.blocks[&at].exit {
            region.predicates.insert(
                at,
                values.get(&condition).copied().unwrap_or(Update::Opaque),
            );
        }
    }
    for (&location, &parameter) in &f.blocks[&header].params {
        let updates: BTreeMap<_, _> = region
            .back_edges
            .iter()
            .map(|&id| {
                let edge = graph.edges[id];
                let update = if call_barrier(graph, edge) {
                    Update::Call
                } else {
                    values
                        .get(&edge.arguments(f)[&location])
                        .copied()
                        .unwrap_or(Update::Opaque)
                };
                (id, update)
            })
            .collect();
        let invariant = !updates.is_empty() && updates.values().all(|v| *v == values[&parameter]);
        region.state.push(Recurrence {
            location,
            parameter,
            updates,
            invariant,
            evolution: None,
        });
    }
    for (load, width) in memory_inputs {
        let mut updates = BTreeMap::new();
        for &edge in &region.back_edges {
            // Demand the incoming bytes on this specific latch. Do not
            // use a static store ID for an older visit of a different arm.
            let store = memory
                .on_path(load, &[edge])
                .and_then(|lanes| crate::ir::optimize::memory_flow::contiguous(&lanes))
                .filter(|&(_, shift)| shift == 0)
                .map(|(v, _)| v);
            let relation = store
                .and_then(|v| values.get(&v).copied())
                .map(|x| shifted(x, 0, width))
                .unwrap_or(Update::Opaque);
            updates.insert(edge, MemoryUpdate { store, relation });
        }
        if updates.values().any(|u| u.store.is_some()) {
            let step = updates.values().next().and_then(|u| match u.relation {
                Update::Affine {
                    parameter,
                    delta,
                    width: w,
                } if parameter == load
                    && w == width
                    && updates.values().all(|other| other.relation == u.relation) =>
                {
                    Some(delta)
                }
                _ => None,
            });
            region.memory_state.push(MemoryRecurrence {
                load,
                width,
                updates,
                step,
            });
        }
    }
    region.summarize(graph);
    Some(())
}

/// Closed forms are conditional on completing n back edges, starting at the
/// first header visit. n=0 always returns the original full-width location.
#[derive(Debug, Clone, Copy, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Evolution {
    Constant {
        bits: u64,
    },
    Linear {
        width: Type,
        step: i64,
    },
    /// x(n) = x(0) + n*(driver(0)+bias) + step*n*(n-1)/2, modulo width.
    Accumulator {
        width: Type,
        driver: Location,
        step: i64,
        bias: i64,
    },
}

/// A single latch with no alternate exit. This is a condition at the
/// header, so it does not presume that control enters the loop.
#[derive(Debug, Serialize)]
pub struct CountedExit {
    pub edge: usize,
    pub counter: Location,
    pub width: Type,
    pub step: i64,
    pub equal: bool,
    pub target: u64,
}

impl CountedExit {
    /// Earliest header visit (one based) at which the exit guard holds.
    /// None means the modular progression cannot satisfy it. This does
    /// not model faults, external interruptions or the entry guard.
    pub fn first_exit_visit(&self, initial: u64) -> Option<u128> {
        let mask = self.width.mask();
        let distance = self.target.wrapping_sub(initial) & mask;
        let step = self.step as u64 & mask;
        if !self.equal {
            return if distance != 0 {
                Some(1)
            } else if step != 0 {
                Some(2)
            } else {
                None
            };
        }
        if distance == 0 {
            return Some(1);
        }
        let (shift, inv) = self.step_inverse()?;
        if distance.trailing_zeros() < shift {
            return None;
        }
        let k = (distance >> shift).wrapping_mul(inv) & (mask >> shift);
        Some(u128::from(k) + 1)
    }

    // Both concrete and symbolic counts solve step*k = distance
    // modulo 2^width. Cancel the common power of two before inverting
    // the remaining odd multiplier.
    pub(in crate::ir) fn step_inverse(&self) -> Option<(u32, u64)> {
        let step = self.step as u64 & self.width.mask();
        if step == 0 {
            return None;
        }
        let shift = step.trailing_zeros();
        let odd = step >> shift;
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inv)));
        }
        Some((shift, inv))
    }
}

impl Recurrence {
    fn common(&self) -> Option<Update> {
        let &first = self.updates.values().next()?;
        self.updates.values().all(|&v| v == first).then_some(first)
    }

    /// Evaluate a proved recurrence without replay, using first-header values.
    pub fn after(&self, initial: &BTreeMap<Location, u64>, n: u64) -> Option<u64> {
        if n == 0 {
            return initial.get(&self.location).copied();
        }
        let start = || initial.get(&self.location).copied();
        Some(match self.evolution? {
            Evolution::Constant { bits } => bits,
            Evolution::Linear { width, step } => {
                start()?.wrapping_add(n.wrapping_mul(step as u64)) & width.mask()
            }
            Evolution::Accumulator {
                width,
                driver,
                step,
                bias,
            } => {
                let first = initial.get(&driver)?.wrapping_add(bias as u64);
                let pairs = (u128::from(n) * u128::from(n - 1) / 2) as u64;
                start()?
                    .wrapping_add(n.wrapping_mul(first))
                    .wrapping_add(pairs.wrapping_mul(step as u64))
                    & width.mask()
            }
        })
    }
}

impl Loop {
    fn summarize(&mut self, graph: &Control) {
        let mut linear = HashMap::new();
        for r in &self.state {
            if let Some(Update::Affine {
                parameter,
                width,
                delta,
            }) = r.common()
                && parameter == r.parameter
            {
                linear.insert(parameter, (r.location, width, delta));
            }
        }
        for r in &mut self.state {
            r.evolution = match r.common() {
                Some(Update::Affine {
                    parameter,
                    width,
                    delta,
                }) if parameter == r.parameter => Some(Evolution::Linear { width, step: delta }),
                Some(Update::Constant { bits }) => Some(Evolution::Constant { bits }),
                Some(Update::Sum {
                    left,
                    right,
                    width,
                    delta,
                }) if left == r.parameter || right == r.parameter => {
                    let other = if left == r.parameter { right } else { left };
                    linear
                        .get(&other)
                        .filter(|(_, w, _)| w.bits() >= width.bits())
                        .map(|&(driver, _, step)| Evolution::Accumulator {
                            width,
                            driver,
                            step,
                            bias: delta,
                        })
                }
                _ => None,
            }
        }
        // The fixed point above also proves a step through a multi-block
        // body when every route back supplies the same affine update.
        // The exit comparison must still be made at the header.
        if !self.stops.is_empty() {
            return;
        }
        if let ([edge], [_]) = (self.exits.as_slice(), self.back_edges.as_slice())
            && Some(graph.edges[*edge].from) == self.header
            && let Some(guard) = graph.edges[*edge].guard
            && let Some(&Update::Compare {
                parameter,
                width,
                equal,
                bits,
            }) = self.predicates.get(&graph.edges[*edge].from)
            && let Some(&(counter, update_width, step)) = linear.get(&parameter)
            && update_width.bits() >= width.bits()
        {
            self.counted_exit = Some(CountedExit {
                edge: *edge,
                counter,
                width,
                step,
                equal: equal == guard.when,
                target: bits,
            });
        }
    }
}
