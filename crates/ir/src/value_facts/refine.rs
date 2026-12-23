//! Apply independently proved trip bounds to a completed visit graph.
//! Each active loop has its own cursor. On re-entry the inner loop gets
//! a fresh counter, even when control returns to the same visit ID.
//! Keep original node and control-edge IDs throughout.
use super::{Control, Traversal, VisitGraph};
use crate::ir::{Bits, flow::iteration::TripRule};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[path = "refine_history.rs"]
mod history;
#[path = "refine_trips.rs"]
mod trips;
use history::{ExitEvent, History, Nested};
pub(super) use trips::{Cursor, Plan};
use trips::{Step, shapes};

const MAX_PAIRS: usize = 8192;
const WORK: usize = 500_000;

type CounterInputs = BTreeMap<u32, BTreeMap<usize, CounterInput>>;

#[derive(Debug, Default, Serialize)]
pub struct Refinements {
    pub cases: Vec<LoopCase>,
    /// Header -> first visit of an invocation -> input to counted_exit.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub counter_inputs: CounterInputs,
    pub work: usize,
    pub history_work: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<&'static str>,
}

#[derive(Debug, Serialize)]
pub struct CounterInput {
    pub value: u64,
    pub trips: u8,
}

impl CounterInput {
    pub(super) fn from_bits(counter: &crate::ir::flow::CountedExit, bits: Bits) -> Option<Self> {
        let mask = counter.width.mask();
        if bits.known & mask != mask {
            return None;
        }
        let value = bits.value & mask;
        let trips = counter.first_exit_visit(value)?.checked_sub(1)?;
        if trips > 64 {
            return None;
        }
        Some(Self {
            value,
            trips: trips as u8,
        })
    }
}

type NestedExits = BTreeMap<u32, BTreeMap<u8, Vec<[u8; 2]>>>;

#[derive(Debug, Serialize)]
pub struct LoopCase {
    /// Zero describes the unrestricted image base.
    pub zero_low_image_bits: u8,
    pub bounds: BTreeMap<u32, [u8; 2]>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub excluded_counts: BTreeMap<u32, Vec<u8>>,
    /// Inner header -> completed parent trips -> possible inner trip ranges.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub nested_exits: NestedExits,
    pub state_count_pairs: usize,
    pub excluded_states: Vec<usize>,
    pub cuts: Vec<Cut>,
    pub terminals: Vec<Terminal>,
    /// A limit on backward traversal never changes forward reachability.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub terminal_counts_limited: bool,
    /// A small superset of return values when all surviving terminals
    /// return concrete but distinct words. Paths may still be infeasible.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub return_rax_candidates: BTreeSet<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub return_rax: Option<Bits>,
}

#[derive(Debug, Serialize)]
pub struct Cut {
    pub state: usize,
    pub edge: usize,
    /// When set, the cut applies only to invocations with this trip count.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub required: Option<u8>,
    /// Inclusive ranges of completed trips for which the edge is excluded.
    pub counts: Vec<[u8; 2]>,
}

#[derive(Debug, Serialize)]
pub struct Terminal {
    pub state: usize,
    pub back_edges: BTreeMap<u32, Traversal>,
    /// Counts at completed loop exits that can reach this specific state.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub exit_counts: BTreeMap<u32, Vec<[u8; 2]>>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub nested_exits: NestedExits,
}

/// The initial pass exhausted a storage limit. Only unconditional proofs
/// independent of that incomplete pass can exclude edges during the retry.
#[derive(Debug, Serialize)]
pub struct EarlyPruning {
    pub initial_limit: &'static str,
    pub initial_states: usize,
    pub initial_work: usize,
    pub prefix_work: usize,
    pub allowed_counts: BTreeMap<u32, Vec<[u8; 2]>>,
    pub cuts: Vec<Cut>,
}

impl Plan {
    // Check a single discovery path per state before spending the remaining
    // budget on a retry. This is only a scheduling decision. A merged state
    // may admit more histories, all of which the fresh search must explore.
    fn first_cut(
        &self,
        graph: &Control,
        initial: &VisitGraph,
        failed_edge: Option<(usize, usize)>,
    ) -> Option<usize> {
        if self.len() == 0 || initial.visits.is_empty() {
            return None;
        }
        let mut paths = vec![None; initial.visits.len()];
        paths[0] = Some(vec![Cursor::default(); self.len()]);
        let mut work = 0;
        for (id, v) in initial.visits.iter().enumerate() {
            let Some(path) = paths[id].take() else {
                continue;
            };
            // The failed successor was never interned. Check that edge
            // too, without treating unprocessed visits as branch evidence.
            let failed = failed_edge.filter(|&(from, _)| from == id);
            for (edge, to) in v
                .next
                .iter()
                .map(|t| (t.edge, Some(t.state)))
                .chain(failed.map(|(_, e)| (e, None)))
            {
                work += 1 + self.len();
                if work >= super::WORK - initial.work {
                    return None;
                }
                let mut next = path.clone();
                if let Step::Cut(_) = self.step(graph, edge, &mut next, None).ok()? {
                    return Some(work);
                }
                if let Some(to) = to
                    && to > id
                    && paths[to].is_none()
                {
                    paths[to] = Some(next);
                }
            }
        }
        None
    }

    pub(super) fn retry(
        graph: &Control,
        rules: &[TripRule],
        initial: &VisitGraph,
        failed_edge: Option<(usize, usize)>,
    ) -> Option<(Self, EarlyPruning)> {
        let reason = initial.limit?;
        if !matches!(reason, "states_per_block" | "states" | "cells")
            || graph.nesting_limited
            || graph.loops.len() > 64
            || rules.is_empty()
        {
            return None;
        }
        let plan = Self::compile(&shapes(graph), rules.iter(), 0).ok()?;
        let prefix_work = plan.first_cut(graph, initial, failed_edge)?;
        let report = EarlyPruning {
            initial_limit: reason,
            initial_states: initial.visits.len(),
            initial_work: initial.work,
            prefix_work,
            allowed_counts: plan.ranges(),
            cuts: Vec::new(),
        };
        Some((plan, report))
    }

    pub(super) fn advance(
        &self,
        graph: &Control,
        state: usize,
        edge: usize,
        next: &mut [Cursor],
        report: &mut EarlyPruning,
    ) -> Checked<bool> {
        if let Step::Cut(cursor) = self.step(graph, edge, next, None)? {
            report.cuts.push(Cut {
                state,
                edge,
                required: None,
                counts: vec![[cursor.done; 2]],
            });
            return Ok(false);
        }
        Ok(true)
    }
}

// A constant on one incoming path need not hold on the next invocation.
// Only use the recurrence when every reachable entry has a concrete seed
// and its first possible exit fits the same bounded domain as trip proofs.
fn counted_inputs(
    states: &VisitGraph,
    entry: usize,
    counter: &crate::ir::flow::CountedExit,
) -> Option<BTreeMap<usize, CounterInput>> {
    let mut inputs = BTreeMap::new();
    for t in states
        .visits
        .iter()
        .flat_map(|v| &v.next)
        .filter(|t| t.edge == entry)
    {
        let bits = states.visits[t.state].parameters.get(&counter.counter)?;
        inputs.insert(t.state, CounterInput::from_bits(counter, *bits)?);
    }
    (!inputs.is_empty()).then_some(inputs)
}

type Checked<T> = Result<T, &'static str>;

fn ranges(mut mask: u128) -> Vec<[u8; 2]> {
    let mut out = Vec::new();
    while mask != 0 {
        let start = mask.trailing_zeros();
        let end = start + (mask >> start).trailing_ones();
        out.push([start as u8, (end - 1) as u8]);
        mask &= u128::MAX << end;
    }
    out
}

#[derive(Default, Clone, Copy)]
pub(super) struct Paths {
    pub(super) without: u64,
    with: u64,
}

impl Paths {
    pub(super) fn extend(&mut self, prior: Self, crossed: u64) -> bool {
        let old = (self.without, self.with);
        self.without |= prior.without & !crossed;
        self.with |= prior.with | crossed;
        old != (self.without, self.with)
    }

    pub(super) fn describe(self, headers: &BTreeMap<u32, u64>) -> BTreeMap<u32, Traversal> {
        headers
            .iter()
            .filter_map(|(&h, &bit)| {
                let t = match (self.without & bit != 0, self.with & bit != 0) {
                    (true, false) => Traversal::Never,
                    (false, true) => Traversal::Always,
                    (true, true) => Traversal::Mixed,
                    (false, false) => return None,
                };
                Some((h, t))
            })
            .collect()
    }
}

struct Projection<'a> {
    graph: &'a Control,
    states: &'a VisitGraph,
    headers: BTreeMap<u32, u64>,
    inputs: CounterInputs,
}

impl Projection<'_> {
    fn run(
        &self,
        zero_low_image_bits: u8,
        plan: &Plan,
        work: &mut usize,
        history_work: &mut usize,
    ) -> Checked<LoopCase> {
        let mut masks = BTreeMap::new();
        let mut pending = VecDeque::new();
        let start = (0usize, [Cursor::default(); 64]);
        let mut history = History::default();
        masks.insert(
            start,
            (
                history.node(),
                Paths {
                    without: self.headers.values().fold(0, |bits, h| bits | h),
                    with: 0,
                },
            ),
        );
        pending.push_back((start, true));
        let mut excluded = BTreeMap::<(usize, usize, Option<u8>), u128>::new();
        let mut nested = Nested::default();
        let mut reached = vec![false; self.states.visits.len()];
        let mut ends = BTreeMap::<usize, (Paths, Vec<usize>)>::new();
        while let Some(((id, cursors), first)) = pending.pop_front() {
            let v = &self.states.visits[id];
            let cost = 1 + v.next.len();
            if cost > WORK - *work {
                return Err("work");
            }
            *work += cost;
            let (from, path) = masks[&(id, cursors)];
            reached[id] = true;
            if v.stop.is_some() || v.return_rax.is_some() {
                let (paths, nodes) = ends.entry(id).or_default();
                paths.extend(path, 0);
                if first {
                    nodes.push(from);
                }
            }
            for t in &v.next {
                let edge = self.graph.edges[t.edge];
                let mut next = cursors;
                let event = match plan.step(
                    self.graph,
                    t.edge,
                    &mut next,
                    Some((&self.inputs, t.state)),
                )? {
                    Step::Cut(cursor) => {
                        *excluded.entry((id, t.edge, cursor.required)).or_default() |=
                            1u128 << cursor.done;
                        continue;
                    }
                    Step::Follow(event) => event,
                };
                if let Some(exit) = event {
                    nested.record(exit);
                }
                let mark = if edge.back_edge {
                    self.headers.get(&edge.to).copied().unwrap_or(0)
                } else {
                    0
                };
                let key = (t.state, next);
                let mut fresh = false;
                let (to, seen) = masks.entry(key).or_insert_with(|| {
                    fresh = true;
                    (history.node(), Paths::default())
                });
                // Later path-mask updates follow the same transitions.
                if first {
                    history.edge(from, *to, event);
                }
                if seen.extend(path, mark) {
                    if *to >= MAX_PAIRS {
                        return Err("state_count_pairs");
                    }
                    pending.push_back((key, fresh));
                }
            }
        }
        let mut returned = None::<Bits>;
        let mut candidates = BTreeSet::new();
        let mut partial = false;
        let mut stopped = false;
        let mut terminals = Vec::new();
        let terminal_counts_limited = !history.reserve(ends.len(), history_work);
        for (state, (paths, nodes)) in ends {
            let v = &self.states.visits[state];
            stopped |= v.stop.is_some();
            if let Some(bits) = v.return_rax {
                returned = Some(returned.map_or(bits, |a| a.merge(bits)));
                if bits.known == u64::MAX {
                    candidates.insert(bits.value);
                } else {
                    partial = true;
                }
            }
            let mut terminal = Terminal {
                state,
                back_edges: paths.describe(&self.headers),
                exit_counts: BTreeMap::new(),
                nested_exits: BTreeMap::new(),
            };
            if !terminal_counts_limited {
                history.trace(nodes, &mut terminal);
            }
            terminals.push(terminal);
        }
        if stopped || partial || !(2..=16).contains(&candidates.len()) {
            candidates.clear();
        }
        let mut bounds = BTreeMap::new();
        let mut excluded_counts = BTreeMap::new();
        plan.describe(&mut bounds, &mut excluded_counts);
        Ok(LoopCase {
            zero_low_image_bits,
            bounds,
            excluded_counts,
            nested_exits: nested.finish(),
            state_count_pairs: masks.len(),
            excluded_states: reached
                .iter()
                .enumerate()
                .filter_map(|(id, &ok)| (!ok).then_some(id))
                .collect(),
            cuts: excluded
                .into_iter()
                .map(|((state, edge, required), mask)| Cut {
                    state,
                    edge,
                    required,
                    counts: ranges(mask),
                })
                .collect(),
            terminals,
            terminal_counts_limited,
            return_rax_candidates: candidates,
            return_rax: if stopped { None } else { returned },
        })
    }
}

pub(super) fn analyze(
    graph: &Control,
    states: &VisitGraph,
    rules: &[TripRule],
) -> Option<Refinements> {
    if states.limit.is_some() || states.visits.is_empty() || graph.loops.is_empty() {
        return None;
    }
    if graph.loops.len() > 64 || graph.nesting_limited {
        return Some(Refinements {
            limit: Some("loop_regions"),
            ..Default::default()
        });
    }
    let mut view = Projection {
        graph,
        states,
        headers: BTreeMap::new(),
        inputs: BTreeMap::new(),
    };
    let shapes = shapes(graph);
    let mut counted = Vec::new();
    for (i, region) in graph.loops.iter().enumerate() {
        let Some(h) = region.header else { continue };
        view.headers.insert(h, 1u64 << i);
        if let Some(shape) = shapes.get(&h)
            && let Some(counter) = &region.counted_exit
            && counter.edge == shape.exit
            && let Some(inputs) = counted_inputs(states, shape.entry, counter)
        {
            let allowed = inputs.values().fold(0u128, |a, x| a | (1u128 << x.trips));
            counted.push(TripRule {
                header: h,
                entry_edge: shape.entry,
                zero_low_image_bits: 0,
                bounds: [0, 64],
                excluded: !allowed,
            });
            view.inputs.insert(h, inputs);
        }
    }
    let usable: Vec<_> = rules
        .iter()
        .chain(&counted)
        .filter(|r| {
            shapes
                .get(&r.header)
                .is_some_and(|s| s.entry == r.entry_edge)
        })
        .collect();
    let guards: BTreeSet<_> = usable.iter().map(|r| r.zero_low_image_bits).collect();
    let mut report = Refinements::default();
    let mut previous = Plan::default();
    for n in guards {
        let plan = match Plan::compile(&shapes, usable.iter().copied(), n) {
            Ok(plan) => plan,
            Err(reason) => {
                report.limit = Some(reason);
                break;
            }
        };
        if previous == plan {
            continue;
        }
        previous = plan;
        match view.run(n, &previous, &mut report.work, &mut report.history_work) {
            Ok(case) => report.cases.push(case),
            Err(reason) => {
                report.limit = Some(reason);
                break;
            }
        }
    }
    report.counter_inputs = view.inputs;
    (!report.cases.is_empty() || report.limit.is_some()).then_some(report)
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/incoming_refine.rs"]
mod tests;
