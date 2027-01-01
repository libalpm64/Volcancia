//! Exchange unconditional facts between control flow, arithmetic, loop
//! projections and memory SSA. A fact about a definition means "whenever
//! this definition executes". An edge-local fact cannot be used elsewhere.
use super::*;
use crate::ir::dataflow::Worklist;
use crate::ir::{Location, flow::calls};
use serde::Serialize;
#[path = "feedback_numbers.rs"]
mod numbers;
#[path = "feedback_saturation.rs"]
mod saturation;
use numbers::Numbers;
pub(in crate::ir) use saturation::Term;

const WORK: usize = 4_000_000;
const EXAMPLES: usize = 48;

#[derive(Default, Serialize)]
pub(in crate::ir) struct Report {
    converged: bool,
    work: usize,
    block_evaluations: usize,
    control_rounds: usize,
    arithmetic_retries: usize,
    entry_formulas: usize,
    equal_exit_words: BTreeMap<u32, u32>,
    rebound_loads: BTreeMap<Value, u32>,
    value_classes: usize,
    normalization_work: usize,
    normalization_cuts: usize,
    saturation: saturation::Summary,
    numbered_values: usize,
    new_known_bits: usize,
    new_constants: usize,
    strengthened_values: usize,
    pub(in crate::ir) new_unreachable_edges: BTreeSet<usize>,
    sources: BTreeMap<&'static str, usize>,
    examples: Vec<Improvement>,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<&'static str>,
    #[serde(skip)]
    fixed: BTreeMap<Value, Bits>,
}

#[derive(Serialize)]
struct Improvement {
    value: Value,
    block: u32,
    source: &'static str,
    added: Bits,
}

fn combine(a: Bits, b: Bits) -> Option<Bits> {
    if (a.value ^ b.value) & a.known & b.known != 0 {
        return None;
    }
    Some(Bits {
        known: a.known | b.known,
        value: a.value | b.value,
    })
}

impl Report {
    pub(in crate::ir) fn known(&self, v: Value) -> Option<Bits> {
        self.fixed.get(&v).copied()
    }

    pub(super) fn extend(&self, v: Value, bits: &mut Bits) {
        if let Some(&extra) = self.fixed.get(&v)
            && let Some(together) = combine(*bits, extra)
        {
            *bits = together;
        }
    }
}

type Byte = crate::ir::dataflow::Provenance<(Value, Type, u8)>;

struct Engine<'a> {
    copies: Copies<'a>,
    f: &'a Function,
    graph: &'a Control,
    memory: &'a MemorySsa,
    facts: &'a mut Facts,
    returns: &'a CallReturns,
    report: Report,
    numbers: Numbers,
    bytes: Vec<Byte>,
    versions: BTreeMap<u32, Vec<usize>>,
    readers: BTreeMap<u32, BTreeSet<u32>>,
    queue: Worklist,
    guards: bool,
    changed: bool,
}

type Check<T> = Result<T, &'static str>;

impl Engine<'_> {
    fn charge(&mut self, n: usize) -> Check<()> {
        if n > WORK - self.report.work {
            return Err("work");
        }
        self.report.work += n;
        Ok(())
    }

    // Add bits only. Every successful update is grounded in an earlier
    // proof, an executed transfer function or an all-predecessor meet.
    fn add(&mut self, at: u32, v: Value, bits: Bits, source: &'static str) -> bool {
        let (ty, old) = self.facts.get(v);
        let Some(next) = combine(old, bits) else {
            // A previously overapproximated arm may have become impossible.
            // Never infer additional bits from a contradiction.
            return false;
        };
        let known = next.known & !old.known;
        if known == 0 {
            return false;
        }
        let added = Bits {
            known,
            value: next.value & known,
        };
        self.facts.slots[v.0 as usize].1 = next;
        let r = &mut self.report;
        r.fixed.insert(v, next);
        r.new_known_bits += known.count_ones() as usize;
        r.new_constants += usize::from(next.known == ty.mask());
        *r.sources.entry(source).or_default() += 1;
        if r.examples.len() < EXAMPLES {
            r.examples.push(Improvement {
                value: v,
                block: at,
                source,
                added,
            });
        }
        self.changed = true;
        true
    }

    fn bind(&mut self, v: Value, candidate: Option<Value>) -> bool {
        if self.numbers.get(v).is_some() {
            return false;
        }
        let (ty, bits) = self.facts.get(v);
        let number = bits
            .concrete(ty)
            .map(|b| self.numbers.constant(ty, b))
            .or(candidate);
        self.numbers.bindings[v.0 as usize] = number;
        number.is_some()
    }

    fn byte(&self, source: ByteDef) -> Byte {
        match source {
            ByteDef::Phi { version } => self.bytes[version],
            ByteDef::Store { store, offset } => {
                let (ty, b) = self.facts.get(store);
                Byte {
                    bits: b.byte(offset),
                    source: self.numbers.get(store).map(|v| (v, ty, offset)),
                }
            }
            _ => Byte::default(),
        }
    }

    fn load(&self, v: Value, ty: Type) -> (Bits, Option<Value>) {
        let mut bits = Bits::default();
        let mut word = None;
        for (i, &source) in self.memory.loads[&v].iter().enumerate() {
            let byte = self.byte(source);
            bits.known |= byte.bits.known << (8 * i);
            bits.value |= byte.bits.value << (8 * i);
            if i == 0 {
                word = byte.source.map(|s| s.0);
            }
            if byte.source != word.map(|id| (id, ty, i as u8)) {
                word = None;
            }
        }
        (bits, word)
    }

    // A visit contributes only those bits common to every occurrence
    // of its block in a complete exploration. No samples enter this table.
    fn seeds(&mut self) -> Check<()> {
        let facts = &*self.facts;
        let seeds = facts.iterations.evolution.exit_facts.clone();
        let mut owners = BTreeMap::new();
        for (&at, b) in &self.f.blocks {
            match &b.exit {
                Exit::Branch { condition, .. } => {
                    owners.insert(*condition, at);
                }
                Exit::Return { outputs } => {
                    if let Some(&v) = outputs.get(&Location::Rax) {
                        owners.insert(v, at);
                    }
                }
                _ => {}
            }
        }
        for (v, bits) in seeds {
            if let Some(&at) = owners.get(&v) {
                self.add(at, v, bits, "loop_exit");
            }
        }
        if self.graph.loops.is_empty()
            || self.f.blocks.values().any(|b| {
                matches!(
                    b.exit,
                    Exit::UnknownTarget { .. } | Exit::DirectJump { .. } | Exit::Finding { .. }
                )
            })
        {
            return Ok(());
        }
        let visits = states::analyze(
            self.f,
            self.graph,
            self.memory,
            self.facts,
            &BTreeMap::new(),
            &self.facts.iterations,
        );
        self.charge(visits.work)?;
        if visits.limit.is_some() || visits.stops != 0 || visits.early_pruning.is_some() {
            return Ok(());
        }
        let mut common = BTreeMap::<u32, BTreeMap<Value, Bits>>::new();
        for visit in &visits.visits {
            let b = &self.f.blocks[&visit.block];
            let mut row = visit.loads.clone();
            for (loc, &bits) in &visit.parameters {
                row.insert(b.params[loc], bits);
            }
            if let Exit::Branch { condition, .. } = b.exit
                && let Some(bit) = visit.decision
            {
                row.insert(
                    condition,
                    Bits {
                        known: 1,
                        value: u64::from(bit),
                    },
                );
            }
            if let Exit::Return { outputs } = &b.exit
                && let Some(&v) = outputs.get(&Location::Rax)
                && let Some(bits) = visit.return_rax
            {
                row.insert(v, bits);
            }
            self.charge(1 + row.len())?;
            common
                .entry(visit.block)
                .and_modify(|previous| {
                    previous.retain(|id, prior| {
                        *prior = prior.merge(row.get(id).copied().unwrap_or_default());
                        prior.known != 0
                    });
                })
                .or_insert(row);
        }
        for (at, row) in common {
            for (v, bits) in row {
                self.add(at, v, bits, "every_visit");
            }
        }
        Ok(())
    }

    fn block(&mut self, at: u32) -> Check<()> {
        let g = self.graph;
        let f = self.f;
        let b = &f.blocks[&at];
        let edges = &g.incoming[&at];
        self.charge(
            1 + b.params.len() * (1 + edges.len())
                + b.definitions.len()
                + self
                    .versions
                    .get(&at)
                    .map_or(0, |v| v.len() * (edges.len() + 1))
                + g.calls.get(&at).map_or(0, |s| s.terms.len()),
        )?;
        let mut changed = false;
        self.report.block_evaluations += 1;
        if at != g.entry {
            let live: Vec<_> = edges
                .iter()
                .copied()
                .filter(|e| !self.facts.unreachable.contains(e))
                .collect();
            if live.is_empty() {
                return Ok(());
            }
            for (&loc, &v) in &b.params {
                let mut inputs = live.iter().map(|&id| {
                    let e = g.edges[id];
                    if e.boundary == Some(Boundary::UnknownCall) {
                        return (returned(self.returns, e.site, loc), None);
                    }
                    let arg = e.arguments(f)[&loc];
                    if let Some(guard) = e.guard
                        && guard.condition == arg
                    {
                        return (
                            Bits {
                                known: 1,
                                value: u64::from(guard.when),
                            },
                            None,
                        );
                    }
                    (self.facts.get(arg).1, self.numbers.get(arg))
                });
                let (bits, class) = inputs
                    .by_ref()
                    .reduce(|(b, a), (c, d)| (b.merge(c), if a == d { a } else { None }))
                    .unwrap();
                changed |= self.add(at, v, bits, "live_inputs");
                changed |= self.bind(v, class);
            }
            if let Some(ids) = self.versions.get(&at) {
                for &id in ids {
                    let phi = &self.memory.phis[id];
                    if phi.external || phi.inputs.len() != edges.len() {
                        continue;
                    }
                    let value = phi
                        .inputs
                        .iter()
                        .filter(|a| !self.facts.unreachable.contains(&a.edge))
                        .map(|a| self.byte(a.source))
                        .reduce(Byte::merge)
                        .unwrap_or_default();
                    let old = &mut self.bytes[id];
                    if let Some(bits) = combine(old.bits, value.bits) {
                        let next = Byte {
                            bits,
                            source: old.source.or(value.source),
                        };
                        changed |= *old != next;
                        *old = next;
                    }
                }
            }
        }
        for d in &b.definitions {
            let v = d.value;
            let (bits, class, source) = match d.op {
                Op::Store { source, .. } => {
                    (self.facts.get(source).1, self.numbers.get(source), "store")
                }
                Op::Load {
                    range: crate::ir::RangeTag::Atomic(_),
                    ..
                } => continue,
                Op::Load { .. } => {
                    let (bits, mut class) = self.load(v, d.ty);
                    if d.ty == Type::I64
                        && let Some(&(header, id)) = self.numbers.exported.get(&v)
                        && g.innermost(at).is_none()
                    {
                        self.report.rebound_loads.insert(v, header);
                        class = Some(self.numbers.canonical(id));
                    }
                    (bits, class, "memory")
                }
                _ => {
                    // A bound definition already has a total expression.
                    // Re-interning every alternate spelling after a class
                    // merge creates unused numbers and redundant retries.
                    let (class, identity) = match self.numbers.get(v) {
                        Some(id) => (Some(id), self.numbers.literal(id)),
                        None => self.numbers.derive(d.ty, d.op),
                    };
                    if let Some(value) = identity {
                        (
                            Bits {
                                known: d.ty.mask(),
                                value,
                            },
                            class,
                            "same_expression",
                        )
                    } else {
                        (eval::eval(d, &self.facts.slots), class, "operation")
                    }
                }
            };
            changed |= self.add(at, v, bits, source);
            changed |= self.bind(v, class);
        }
        if let Some(call) = g.calls.get(&at)
            && call.summarized()
        {
            let prior: Vec<_> = call
                .results
                .values()
                .map(|r| (r.value, self.facts.get(r.value)))
                .collect();
            call.transfer(&mut self.facts.slots);
            for (v, old) in prior {
                let new = self.facts.get(v);
                self.facts.slots[v.0 as usize] = old;
                changed |= self.add(at, v, new.1, "call_summary");
            }
            for result in call.results.values() {
                changed |= self.bind(
                    result.value,
                    result.from_input.and_then(|id| self.numbers.get(id)),
                );
            }
        }
        if let Exit::Branch { condition, .. } = b.exit
            && self.facts.get(condition).1.known != 0
        {
            self.guards = true;
        }
        if changed {
            self.notify(at);
        }
        Ok(())
    }

    fn notify(&mut self, at: u32) {
        for &id in &self.graph.outgoing[&at] {
            self.queue.schedule(self.graph.edges[id].to);
        }
        if let Some(readers) = self.readers.get(&at).cloned() {
            for dest in readers {
                self.queue.schedule(dest);
            }
        }
    }

    fn run(&mut self, worklist: &mut relations::Worklist) -> Check<()> {
        self.charge(self.f.value_count() + self.memory.phis.len())?;
        if !self.graph.nesting_limited {
            self.numbers.import_exits(self.facts, &mut self.report);
        }
        self.seeds()?;
        let mut stores = BTreeMap::new();
        for (&at, b) in &self.f.blocks {
            self.queue.schedule(at);
            for d in &b.definitions {
                if matches!(d.op, Op::Store { .. }) {
                    stores.insert(d.value, at);
                }
            }
        }
        for (&at, summary) in &self.graph.calls {
            for term in &summary.terms {
                if let calls::Expression::Read {
                    caller_store: Some(v),
                    ..
                } = term.source
                    && let Some(&owner) = stores.get(&v)
                {
                    self.readers.entry(owner).or_default().insert(at);
                }
            }
        }
        let mut arithmetic_passes = 0;
        loop {
            while let Some(at) = self.queue.pop() {
                self.block(at)?;
            }
            if std::mem::take(&mut self.guards) {
                self.charge(self.graph.edges.len() + 1)?;
                self.report.control_rounds += 1;
                let old = self.facts.unreachable.clone();
                self.facts.reach(self.graph);
                let removed: Vec<_> = self.facts.unreachable.difference(&old).copied().collect();
                for edge in removed {
                    self.report.new_unreachable_edges.insert(edge);
                    self.queue.schedule(self.graph.edges[edge].to);
                }
                if !self.queue.is_empty() {
                    continue;
                }
            }
            if std::mem::take(&mut self.changed) {
                if arithmetic_passes >= 8 {
                    return Err("arithmetic_rounds");
                }
                arithmetic_passes += 1;
                self.report.arithmetic_retries += 1;
                if self
                    .facts
                    .relations
                    .refine(&self.copies, &self.facts.slots, worklist)
                {
                    self.charge(self.f.value_count())?;
                    for (&at, b) in &self.f.blocks {
                        let mut updated = false;
                        for d in &b.definitions {
                            if let Some(proof) = self.facts.relations.proofs.get(&d.value)
                                && self.add(at, d.value, proof.result, "arithmetic")
                            {
                                updated = true;
                            }
                        }
                        if updated {
                            // The new fact was installed before re-evaluation.
                            // An unchanged local result can still have readers
                            // in another block or a direct-call summary.
                            self.queue.schedule(at);
                            self.notify(at);
                        }
                    }
                    if !self.queue.is_empty() {
                        continue;
                    }
                }
            }
            saturation::run(self);
            if self.queue.is_empty() {
                return Ok(());
            }
        }
    }
}

pub(super) fn solve(
    copies: &Copies<'_>,
    facts: &mut Facts,
    worklist: &mut relations::Worklist,
    returns: &CallReturns,
) {
    let (f, graph, memory) = copies.inputs();
    let mut engine = Engine {
        copies: copies.fork(),
        returns,
        f,
        graph,
        memory,
        facts,
        report: Report::default(),
        numbers: Numbers::new(f, graph),
        bytes: vec![Byte::default(); memory.phis.len()],
        versions: BTreeMap::new(),
        readers: BTreeMap::new(),
        queue: Worklist::coalesced(),
        guards: true,
        changed: false,
    };
    for (id, phi) in memory.phis.iter().enumerate() {
        engine.versions.entry(phi.block).or_default().push(id);
    }
    engine.report.limit = engine.run(worklist).err();
    engine.facts.limited |= engine.report.limit.is_some();
    engine.report.converged = engine.report.limit.is_none();
    engine.report.strengthened_values = engine.report.fixed.len();
    engine.report.value_classes = engine.numbers.classes();
    engine.report.normalization_work = engine.numbers.work;
    engine.report.normalization_cuts = engine.numbers.cuts;
    engine.report.numbered_values = engine.numbers.bindings.iter().flatten().count();
    engine.facts.feedback = engine.report;
}
