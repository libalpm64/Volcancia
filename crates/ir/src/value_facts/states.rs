//! Reachable abstract block inputs. Two trips through the same edge may
//! carry different facts. Compare the full parameter and byte tuples and
//! share a node only if every known mask and value agrees.
use super::{
    Bits, ByteDef, Control, Exit, Facts, Function, Inputs, MemorySsa, Op, Slot, Type, Value,
    evaluate,
};
use crate::ir::Location;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

#[path = "refine.rs"]
mod refine;
pub use refine::{CounterInput, Cut, EarlyPruning, LoopCase, Refinements, Terminal};
use refine::{Cursor, Paths, Plan};

const MAX_STATES: usize = 512;
const PER_BLOCK: usize = 32;
const MAX_CELLS: usize = 65_536;
const WORK: usize = 600_000;

#[derive(Debug, Serialize)]
pub struct Transition {
    pub edge: usize,
    pub state: usize,
}

#[derive(Debug, Serialize)]
pub struct Visit {
    pub block: u32,
    pub site: u32,
    /// Omitted parameters and memory versions have no known bits.
    pub parameters: BTreeMap<Location, Bits>,
    pub bytes: BTreeMap<usize, Bits>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub loads: BTreeMap<Value, Bits>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub selected: BTreeMap<u32, Bits>,
    /// On routes to a selected state or boundary, did control cross
    /// a back edge of this header at least once since root entry?
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub back_edges: BTreeMap<u32, Traversal>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub decision: Option<bool>,
    pub next: Vec<Transition>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub return_rax: Option<Bits>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Traversal {
    Never,
    Always,
    Mixed,
}

#[derive(Debug, Default, Serialize)]
pub struct VisitGraph {
    /// Visit zero is the external entry. Successor IDs index this table.
    pub visits: Vec<Visit>,
    /// Branch RVAs whose condition is known to be true in one state
    /// and false in another. This does not prove either path feasible.
    pub split_branches: Vec<u32>,
    pub refined_decisions: usize,
    pub work: usize,
    pub stops: usize,
    /// Concrete counter values that funded extra states in a nested region.
    /// This affects resource accounting only, never merging or reachability.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub outer_counters: BTreeMap<u32, BTreeSet<u64>>,
    /// Present only when independent loop proofs guided exploration.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub early_pruning: Option<EarlyPruning>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<&'static str>,
    /// Separate projections preserve all original visit and edge IDs.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub refinements: Option<Refinements>,
    /// Bits shared by every represented normal return. Suppress the
    /// aggregate on any stop or resource limit, even after one return.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub return_rax: Option<Bits>,
}

impl VisitGraph {
    // A visited tuple can acquire another predecessor later, including
    // through a cycle. Propagate both possibilities to a fixed point.
    // "Never" includes paths that bypass the loop entirely.
    fn histories(&mut self, graph: &Control) {
        if self.limit.is_some() || graph.loops.is_empty() || graph.loops.len() > 64 {
            return;
        }
        let headers: BTreeMap<_, _> = graph
            .loops
            .iter()
            .enumerate()
            .filter_map(|(i, l)| Some((l.header?, 1u64 << i)))
            .collect();
        let mut masks = vec![Paths::default(); self.visits.len()];
        masks[0].without = headers.values().fold(0u64, |bits, h| bits | h);
        let mut pending = crate::ir::dataflow::Worklist::coalesced();
        pending.schedule(0usize);
        while let Some(id) = pending.pop() {
            let prior = masks[id];
            for t in &self.visits[id].next {
                let edge = graph.edges[t.edge];
                let mark = if edge.back_edge {
                    headers.get(&edge.to).copied().unwrap_or(0)
                } else {
                    0
                };
                if masks[t.state].extend(prior, mark) {
                    pending.schedule(t.state);
                }
            }
        }
        for (visit, paths) in self.visits.iter_mut().zip(masks) {
            if visit.stop.is_none() && visit.return_rax.is_none() && visit.selected.is_empty() {
                continue;
            }
            visit.back_edges = paths.describe(&headers);
        }
    }
}

pub(in crate::ir) struct Query {
    pub site: u32,
    pub value: Value,
    pub offset: u8,
    pub width: u8,
}

type Checked<T> = Result<T, &'static str>;

// All invocations of a nested loop share the same block RVAs. Let distinct
// known iterations of a counted parent share their per-block allowance.
// The global state, cell and work budgets still bound the entire graph.
#[derive(Default)]
struct NestedBudget {
    owner: BTreeMap<u32, u32>,
    // Index in the header tuple and index in Control::loops.
    headers: BTreeMap<u32, (usize, usize)>,
}

impl NestedBudget {
    fn new(f: &Function, graph: &Control) -> Self {
        let mut result = Self::default();
        if graph.nesting_limited || graph.loops.len() > 64 {
            return result;
        }
        // Parents precede children. Use only the closest counted ancestor.
        for p in graph
            .loops
            .iter()
            .filter_map(|l| l.parent)
            .collect::<BTreeSet<_>>()
        {
            let region = &graph.loops[p];
            let (Some(header), Some(counter)) = (region.header, &region.counted_exit) else {
                continue;
            };
            let Some(i) = f.blocks[&header]
                .params
                .keys()
                .position(|&loc| loc == counter.counter)
            else {
                continue;
            };
            result.headers.insert(header, (i, p));
            result
                .owner
                .extend(region.blocks.iter().map(|&b| (b, header)));
        }
        result
    }
}

// Equal register and memory bits can still have different legal successors
// on two trips. A retry must keep those inputs distinct until loop exit.
#[derive(Clone, PartialEq, Eq, Hash)]
struct StateInput {
    bits: Vec<Bits>,
    cursors: Vec<Cursor>,
}

struct Explorer<'a> {
    f: &'a Function,
    graph: &'a Control,
    memory: &'a MemorySsa,
    facts: &'a Facts,
    loop_exits: &'a BTreeMap<Value, Bits>,
    queries: &'a BTreeMap<u32, Vec<Query>>,
    // Version order at each block fixes the order of the memory tuple.
    versions: &'a BTreeMap<u32, Vec<usize>>,
    slots: Vec<Slot>,
    bytes: Vec<Bits>,
    ids: HashMap<(u32, StateInput), usize>,
    counts: BTreeMap<u32, usize>,
    nested: &'a NestedBudget,
    plan: Plan,
    pending: VecDeque<(usize, StateInput)>,
    failed_edge: Option<(usize, usize)>,
    cells: usize,
    seen: BTreeMap<u32, u8>,
    out: VisitGraph,
}

fn lane(source: ByteDef, slots: &[Slot], bytes: &[Bits]) -> Bits {
    match source {
        ByteDef::Store { store, offset } => {
            let bits = slots[store.0 as usize].1;
            bits.byte(offset)
        }
        ByteDef::Phi { version } => bytes[version],
        ByteDef::Entry | ByteDef::Unknown { .. } | ByteDef::OffsetCycle { .. } => Bits::default(),
    }
}

impl Explorer<'_> {
    fn charge(&mut self, amount: usize) -> Checked<()> {
        if amount > WORK - self.out.work {
            return Err("work");
        }
        self.out.work += amount;
        Ok(())
    }

    fn intern(&mut self, at: u32, mut input: StateInput) -> Checked<usize> {
        for (&v, bits) in self.f.blocks[&at].params.values().zip(&mut input.bits) {
            self.facts.feedback.extend(v, bits);
        }
        let key = (at, input);
        if let Some(id) = self.ids.get(&key) {
            return Ok(*id);
        }
        let id = self.out.visits.len();
        if id == MAX_STATES {
            return Err("states");
        }
        if let Some(&(i, p)) = self.nested.headers.get(&at)
            && let Some(counter) = &self.graph.loops[p].counted_exit
            && let Some(seed) = CounterInput::from_bits(counter, key.1.bits[i])
            && seed.trips > 0
        {
            self.out
                .outer_counters
                .entry(at)
                .or_default()
                .insert(seed.value);
        }
        let groups = self
            .nested
            .owner
            .get(&at)
            .and_then(|h| self.out.outer_counters.get(h))
            .map_or(1, BTreeSet::len);
        let count = self.counts.entry(at).or_default();
        if *count >= PER_BLOCK * groups {
            return Err("states_per_block");
        }
        let cells = key.1.bits.len() + key.1.cursors.len();
        if cells > MAX_CELLS - self.cells {
            return Err("cells");
        }
        self.cells += cells;
        *count += 1;
        let b = &self.f.blocks[&at];
        let known = |&v: &Bits| (v.known != 0).then_some(v);
        let (params, memory) = key.1.bits.split_at(b.params.len());
        self.out.visits.push(Visit {
            block: at,
            site: b.exit_rva,
            parameters: b
                .params
                .keys()
                .zip(params)
                .filter_map(|(&k, v)| Some((k, known(v)?)))
                .collect(),
            bytes: self.versions[&at]
                .iter()
                .zip(memory)
                .filter_map(|(&k, v)| Some((k, known(v)?)))
                .collect(),
            loads: BTreeMap::new(),
            selected: BTreeMap::new(),
            back_edges: BTreeMap::new(),
            decision: None,
            next: Vec::new(),
            stop: Some("pending"),
            return_rax: None,
        });
        self.pending.push_back((id, key.1.clone()));
        self.ids.insert(key, id);
        Ok(id)
    }

    fn follow(&mut self, id: usize, edge: usize, cursors: &[Cursor]) -> Checked<()> {
        self.charge(cursors.len())?;
        let mut next = cursors.to_vec();
        if let Some(report) = &mut self.out.early_pruning
            && !self.plan.advance(self.graph, id, edge, &mut next, report)?
        {
            return Ok(());
        }
        let e = self.graph.edges[edge];
        let target = &self.f.blocks[&e.to];
        let len = target.params.len() + self.versions[&e.to].len();
        self.charge(1 + len)?;
        let args = e.arguments(self.f);
        let mut tuple = Vec::with_capacity(len);
        tuple.extend(
            target
                .params
                .keys()
                .map(|loc| self.slots[args[loc].0 as usize].1),
        );
        for &version in &self.versions[&e.to] {
            let bits = self.memory.phis[version]
                .source_on(edge)
                .map(|source| lane(source, &self.slots, &self.bytes))
                .unwrap_or_default();
            tuple.push(bits);
        }
        let state = self.intern(
            e.to,
            StateInput {
                bits: tuple,
                cursors: next,
            },
        )?;
        self.out.visits[id].next.push(Transition { edge, state });
        Ok(())
    }

    fn visit(&mut self, id: usize, input: &StateInput) -> Checked<()> {
        let tuple = &input.bits;
        let at = self.out.visits[id].block;
        let b = &self.f.blocks[&at];
        let call = self.graph.calls.get(&at);
        let queries = self.queries.get(&at).map_or(&[][..], Vec::as_slice);
        self.charge(
            1 + tuple.len()
                + b.definitions.len()
                + queries.len()
                + call.map_or(0, |s| s.terms.len()),
        )?;
        let (params, memory) = tuple.split_at(b.params.len());
        for ((&loc, &v), &bits) in b.params.iter().zip(params) {
            self.slots[v.0 as usize] = (loc.ty(), bits);
        }
        for (&version, &bits) in self.versions[&at].iter().zip(memory) {
            self.bytes[version] = bits;
        }
        evaluate(
            b,
            self.memory,
            &mut self.slots,
            Inputs::Visit(&self.bytes, &self.facts.feedback),
            &self.facts.relations,
        );
        // A proved fact applies only at the end of the unique exit path.
        // Apply it before reporting point queries and following the branch.
        let terminal = match &b.exit {
            Exit::Branch { condition, .. } => Some(condition),
            Exit::Return { outputs } => outputs.get(&Location::Rax),
            _ => None,
        };
        if let Some(&v) = terminal
            && let Some(&fixed) = self.loop_exits.get(&v)
        {
            let bits = &mut self.slots[v.0 as usize].1;
            if (fixed.value ^ bits.value) & fixed.known & bits.known == 0 {
                bits.known |= fixed.known;
                bits.value |= fixed.value;
            }
        }
        let visit = &mut self.out.visits[id];
        visit.stop = None;
        for d in &b.definitions {
            if matches!(d.op, Op::Load { .. }) {
                let bits = self.slots[d.value.0 as usize].1;
                if bits.known != 0 {
                    if self.cells == MAX_CELLS {
                        return Err("cells");
                    }
                    self.cells += 1;
                    visit.loads.insert(d.value, bits);
                }
            }
        }
        for q in queries {
            let bits = self.slots[q.value.0 as usize].1;
            let project = |v: u64| (v >> q.offset) & (u64::MAX >> (64 - q.width));
            visit.selected.insert(
                q.site,
                Bits {
                    known: project(bits.known),
                    value: project(bits.value),
                },
            );
        }
        let decision = |v: Value| {
            self.slots[v.0 as usize]
                .1
                .concrete(Type::I1)
                .map(|b| b != 0)
        };
        match &b.exit {
            Exit::Branch { condition, .. } => {
                visit.decision = decision(*condition);
                if let Some(when) = visit.decision {
                    *self.seen.entry(b.exit_rva).or_default() |= if when { 1 } else { 2 };
                    if self.facts.get(*condition).1.concrete(Type::I1).is_none() {
                        self.out.refined_decisions += 1;
                    }
                }
            }
            Exit::Return { outputs } => {
                let bits = outputs
                    .get(&Location::Rax)
                    .map(|v| self.slots[v.0 as usize].1)
                    .unwrap_or_default();
                visit.return_rax = Some(bits);
                self.out.return_rax =
                    Some(self.out.return_rax.map_or(bits, |other| other.merge(bits)));
            }
            Exit::Call { .. } => match call.filter(|s| s.summarized()) {
                Some(s) => {
                    if s.transfer(&mut self.slots) == Some(false) {
                        visit.stop = Some("call_return_excluded");
                    }
                }
                None => visit.stop = Some("unmodeled_call"),
            },
            Exit::UnknownTarget { site } => {
                visit.decision = site.condition.and_then(decision);
                if visit.decision != Some(false) || site.otherwise.is_some() {
                    visit.stop = Some("unknown_transfer");
                }
            }
            Exit::Finding { .. } => visit.stop = Some("finding"),
            Exit::DirectJump { .. } => visit.stop = Some("layout_dependent_jump"),
            Exit::Jump { .. } => {}
        }
        let known = visit.decision;
        let stopped = visit.stop.is_some();
        self.out.stops += usize::from(stopped);
        for &edge in &self.graph.outgoing[&at] {
            let e = self.graph.edges[edge];
            // An unknown conditional can have a modeled local false arm.
            if stopped && (e.guard.is_none() || e.boundary.is_some()) {
                continue;
            }
            if let Some(g) = e.guard
                && known.is_some_and(|v| v != g.when)
            {
                continue;
            }
            if let Err(reason) = self.follow(id, edge, &input.cursors) {
                self.failed_edge = Some((id, edge));
                return Err(reason);
            }
        }
        // A callee summary may read a nonlocal, globally proved store.
        // Do not let the most recently visited block specialize that store.
        for &v in b
            .params
            .values()
            .chain(b.definitions.iter().map(|d| &d.value))
            .chain(
                call.into_iter()
                    .flat_map(|s| s.results.values().map(|r| &r.value)),
            )
        {
            self.slots[v.0 as usize] = self.facts.get(v);
        }
        Ok(())
    }

    fn run(&mut self) -> Checked<()> {
        let at = self.graph.entry;
        let len = self.f.blocks[&at].params.len() + self.versions[&at].len();
        self.charge(len + self.plan.len())?;
        self.intern(
            at,
            StateInput {
                bits: vec![Bits::default(); len],
                cursors: vec![Cursor::default(); self.plan.len()],
            },
        )?;
        while let Some((id, input)) = self.pending.pop_front() {
            if let Err(reason) = self.visit(id, &input) {
                self.out.visits[id].stop = Some(reason);
                return Err(reason);
            }
        }
        Ok(())
    }
}

pub(in crate::ir) fn analyze(
    f: &Function,
    graph: &Control,
    memory: &MemorySsa,
    facts: &Facts,
    queries: &BTreeMap<u32, Vec<Query>>,
    iterations: &crate::ir::flow::iteration::Report,
) -> VisitGraph {
    let mut versions: BTreeMap<_, Vec<_>> = f.blocks.keys().map(|&at| (at, Vec::new())).collect();
    for (id, phi) in memory.phis.iter().enumerate() {
        versions.get_mut(&phi.block).unwrap().push(id);
    }
    let rules = iterations.trip_rules();
    let nested = NestedBudget::new(f, graph);
    let start = |plan, out| Explorer {
        f,
        graph,
        memory,
        facts,
        loop_exits: &iterations.evolution.exit_facts,
        queries,
        versions: &versions,
        slots: facts.slots.clone(),
        bytes: vec![Bits::default(); memory.phis.len()],
        ids: HashMap::new(),
        counts: BTreeMap::new(),
        nested: &nested,
        plan,
        pending: VecDeque::new(),
        failed_edge: None,
        cells: 0,
        seen: BTreeMap::new(),
        out,
    };
    let mut analysis = start(Plan::default(), VisitGraph::default());
    analysis.out.limit = analysis.run().err();
    if let Some((plan, report)) = Plan::retry(graph, &rules, &analysis.out, analysis.failed_edge) {
        // Release the incomplete graph before rebuilding. Do not reuse its
        // pending nodes, branch decisions, specialized bytes or return meet.
        drop(analysis);
        analysis = start(
            plan,
            VisitGraph {
                work: report.initial_work + report.prefix_work,
                early_pruning: Some(report),
                ..VisitGraph::default()
            },
        );
        analysis.out.limit = analysis.run().err();
    }
    analysis.out.histories(graph);
    analysis.out.refinements = refine::analyze(graph, &analysis.out, &rules);
    if analysis.out.limit.is_some() || analysis.out.stops != 0 {
        analysis.out.return_rax = None;
    }
    analysis.out.split_branches = analysis
        .seen
        .into_iter()
        .filter_map(|(site, bits)| (bits == 3).then_some(site))
        .collect();
    analysis.out
}
