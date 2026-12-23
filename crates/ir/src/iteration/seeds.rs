//! A pair's first operands live on the incoming edge, outside the loop
//! model. Slice only the two arguments, keeping each memory query tied to
//! one occurrence of its load. A cut starts a fresh set of parameters.
use super::*;
use crate::ir::flow::copies::{CopyProof, Origin};

#[cfg(test)]
#[path = "../../../../tests/unit/ir/iteration_seeds.rs"]
mod tests;

#[derive(Serialize)]
pub(crate) struct FirstVisit {
    pub entry_edge: usize,
    pub path: Vec<usize>,
    pub start: u32,
    pub stop: Option<&'static str>,
    pub driver: Seed,
    pub other: Seed,
    reads: Vec<Read>,
    copies: BTreeMap<Value, CopyProof>,
    prior_exits: BTreeMap<Value, u32>,
    expressions: Vec<Expression>,
    omitted_expressions: usize,
    work: usize,
    limited: bool,
}

#[derive(Serialize)]
pub(crate) struct Seed {
    pub argument: Value,
    pub value: Term,
    pub grounded: bool,
    pub blockers: BTreeMap<Value, &'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    entry_offset: Option<(Location, u64)>,
}

#[derive(Serialize)]
struct Read {
    ssa: Value,
    site: u32,
    address: Value,
    lanes: Vec<ByteDef>,
    store_rva: Option<u32>,
    source: &'static str,
}

// An exit equation is usable only on that specific edge. In particular,
// it is not a fact about the header parameter during a nonzero test.
#[derive(Default)]
struct Prior {
    registers: BTreeMap<(usize, Value), String>,
    loads: BTreeMap<(usize, Value), String>,
    offsets: BTreeMap<(usize, Value), (Location, u64)>,
}

enum Step {
    Alias(Value, Value),
    Apply(Value),
    Read(Read),
    Input(Value, Type, String, Option<&'static str>),
}

// Keep the last unambiguous suffix even when it doesn't reach entry.
// No block may occur twice, including the loop we're about to enter.
fn suffix(ix: &Index<'_>, edge: usize) -> (Vec<usize>, Option<&'static str>) {
    let g = ix.graph;
    let mut path = Vec::new();
    let mut seen = BTreeSet::from([g.edges[edge].to]);
    let mut id = edge;
    let stop = loop {
        let e = g.edges[id];
        if e.back_edge || !seen.insert(e.from) {
            break Some("back_edge_or_cycle");
        }
        if e.boundary == Some(Boundary::UnknownCall) {
            break Some("unknown_call");
        }
        if e.boundary == Some(Boundary::Call)
            && !g
                .calls
                .get(&e.from)
                .is_some_and(|s| s.summarized() && s.cycles.is_empty())
        {
            break Some("unmodeled_call");
        }
        path.push(id);
        let inputs = &g.incoming[&e.from];
        if e.from == g.entry {
            break (!inputs.is_empty()).then_some("entry_has_predecessors");
        }
        let [prev] = inputs.as_slice() else {
            break Some("multiple_or_missing_inputs");
        };
        if path.len() == 128 {
            break Some("path_limit");
        }
        id = *prev;
    };
    path.reverse();
    (path, stop)
}

// Reject partial writes even if a common first byte looks promising.
// Each phi must translate on exactly the edge entering its block.
fn read(
    ix: &Index<'_>,
    d: &Definition,
    address: Value,
    path: &[usize],
    budget: &mut usize,
) -> Option<Read> {
    let lanes = translate(ix, path, ix.memory.loads.get(&d.value)?.clone(), budget)?;
    let store = writer(&lanes)
        .and_then(|s| ix.defs.definition(s))
        .filter(|s| s.ty == d.ty);
    let source = if store.is_some() {
        "full_store"
    } else if lanes.iter().all(|l| *l == ByteDef::Entry) && !lanes.is_empty() {
        "entry_memory"
    } else if lanes.iter().any(|l| matches!(l, ByteDef::Unknown { .. })) {
        "memory_barrier"
    } else if lanes
        .iter()
        .any(|l| matches!(l, ByteDef::OffsetCycle { .. }))
    {
        "offset_cycle"
    } else if lanes.iter().any(|l| matches!(l, ByteDef::Phi { .. })) {
        "unresolved_memory_phi"
    } else {
        "mixed_or_partial_store"
    };
    Some(Read {
        ssa: d.value,
        site: d.rva,
        address,
        lanes,
        store_rva: store.map(|s| s.rva),
        source,
    })
}

// Demand the source of a proved spill, not its address. For untouched
// entry bytes, the address is part of the symbolic value and must itself
// be proved. A store outside this suffix cannot be replayed by static ID.
fn slice(
    ix: &Index<'_>,
    out: &mut FirstVisit,
    prior: &Prior,
    budget: &mut usize,
) -> Option<Vec<Step>> {
    let mut needed = BTreeSet::from([out.driver.argument, out.other.argument]);
    let mut steps = vec![];
    let first = *out.path.first()?;
    for (n, &id) in out.path.iter().enumerate().rev() {
        let e = ix.graph.edges[id];
        let b = &ix.f.blocks[&e.from];
        charge(budget, b.params.len() + b.definitions.len() + 1)?;
        if let Some(s) = ix.graph.calls.get(&e.from) {
            for (&loc, result) in &s.results {
                let v = result.value;
                if !needed.remove(&v) {
                    continue;
                }
                if let Some(src) = result.from_input {
                    needed.insert(src);
                    steps.push(Step::Alias(v, src));
                } else {
                    steps.push(Step::Input(
                        v,
                        loc.ty(),
                        format!("call({:#x}).{loc}", s.site),
                        Some("call_result"),
                    ));
                }
            }
        }
        for d in b.definitions.iter().rev() {
            if !needed.remove(&d.value) {
                continue;
            }
            match d.op {
                Op::Load { address, .. } => {
                    let mut r = read(ix, d, address, &out.path[..n], budget)?;
                    if let Some(text) = prior.loads.get(&(first, d.value)) {
                        out.prior_exits.insert(d.value, out.start);
                        r.source = "prior_exit";
                        steps.push(Step::Input(d.value, d.ty, text.clone(), None));
                    } else if r.store_rva.is_some() {
                        let store = writer(&r.lanes)?;
                        needed.insert(store);
                        steps.push(Step::Alias(d.value, store));
                    } else if r.source == "entry_memory" {
                        needed.insert(address);
                    }
                    steps.push(Step::Read(r));
                }
                Op::Store { source, .. } => {
                    needed.insert(source);
                    steps.push(Step::Alias(d.value, source));
                }
                mut op => {
                    op.operands(|v| {
                        needed.insert(*v);
                    });
                    steps.push(Step::Apply(d.value));
                }
            }
        }
        for (&loc, &v) in &b.params {
            if !needed.remove(&v) {
                continue;
            }
            if n > 0 {
                let src = ix.graph.edges[out.path[n - 1]].arguments(ix.f)[&loc];
                needed.insert(src);
                steps.push(Step::Alias(v, src));
            } else if let Some(text) = prior.registers.get(&(first, v)) {
                out.prior_exits.insert(v, out.start);
                steps.push(Step::Input(v, loc.ty(), text.clone(), None));
            } else if out.stop.is_none() {
                steps.push(Step::Input(v, loc.ty(), format!("entry.{loc}"), None));
            } else {
                steps.push(Step::Input(
                    v,
                    loc.ty(),
                    format!("block({:#x}).{loc}", e.from),
                    out.stop,
                ));
            }
        }
        if needed.is_empty() {
            break;
        }
    }
    needed.is_empty().then_some(steps)
}

impl FirstVisit {
    fn project(
        &mut self,
        ix: &mut Index<'_>,
        prior: &Prior,
        model: &mut Model<'_>,
        budget: &mut usize,
    ) -> Option<()> {
        let steps = slice(ix, self, prior, budget)?;
        let mut open = BTreeMap::new();
        for step in steps.into_iter().rev() {
            let (v, ty, name, blocker) = match step {
                Step::Alias(v, src) => {
                    model.alias(v, src);
                    continue;
                }
                Step::Apply(v) => {
                    model.apply(ix.defs.definition(v)?, ix.facts);
                    continue;
                }
                Step::Input(v, ty, name, blocker) => (v, ty, name, blocker),
                Step::Read(r) => {
                    let v = r.ssa;
                    let ty = ix.defs.definition(v)?.ty;
                    self.reads.push(r);
                    let r = self.reads.last()?;
                    if r.store_rva.is_some() || r.source == "prior_exit" {
                        continue;
                    }
                    if r.source == "entry_memory"
                        && model
                            .leaves(r.address)
                            .iter()
                            .all(|v| !open.contains_key(v))
                        && let Some(a) = model.full_text(r.address)
                    {
                        model.input(v, ty, format!("entry.read{}({a})", ty.bits()));
                        continue;
                    }
                    let reason = if r.source == "entry_memory" {
                        "unproved_entry_address"
                    } else {
                        r.source
                    };
                    (v, ty, format!("read@{:#x}", r.site), Some(reason))
                }
            };
            if let Some(reason) = blocker {
                if let Some(bits) = ix.facts.get(v).1.concrete(ty) {
                    let k = model.calc(ty, Op::Constant { bits });
                    model.alias(v, k);
                    continue;
                }
                // A join is only transparent if *all* reaching arms and
                // every bit agree. Post-call outputs are never entry inputs.
                if let Some(proof) = ix.defs.prove(v, 0, ty.bits())
                    && let Origin::Entry { location } = proof.origin
                    && proof.offset == 0
                    && location.ty() == ty
                {
                    self.copies.insert(v, proof);
                    model.input(v, ty, format!("entry.{location}"));
                    continue;
                }
                open.insert(v, reason);
            }
            model.input(v, ty, name);
        }
        let roots = [self.driver.argument, self.other.argument].map(|v| model.resolve(v));
        let (stats, relations) = model.simplify(&roots, *budget);
        *budget = budget.saturating_sub(stats.work);
        self.limited |= stats.budget_cut || ix.defs.limited();
        for (seed, v) in [&mut self.driver, &mut self.other].into_iter().zip(roots) {
            if let Some((base, delta)) = relations.offset(model.resolve(v)) {
                let offset = match self.copies.get(&base).map(|p| p.origin) {
                    Some(Origin::Entry { location }) => Some((location, 0)),
                    _ if self.prior_exits.contains_key(&base) => {
                        prior.offsets.get(&(self.path[0], base)).copied()
                    }
                    _ => entry_gpr(ix, base).map(|loc| (loc, 0)),
                };
                seed.entry_offset = offset
                    .filter(|(loc, _)| Location::GPRS.contains(loc))
                    .map(|(loc, base)| (loc, base.wrapping_add(delta)));
            }
            if seed.grounded {
                continue;
            }
            seed.value = model.term(v, ix);
            seed.blockers = model
                .leaves(v)
                .into_iter()
                .filter_map(|id| Some((id, *open.get(&id)?)))
                .collect();
            if model.full_text(v).is_none() {
                seed.blockers
                    .insert(seed.value.ssa, "abbreviated_or_opaque_term");
            }
            seed.grounded = seed.blockers.is_empty();
        }
        (self.expressions, self.omitted_expressions) = model.expressions(&roots, ix);
        Some(())
    }

    fn entry_offset(&self) -> Option<(Location, u64)> {
        [(&self.driver, &self.other), (&self.other, &self.driver)]
            .into_iter()
            .find_map(|(origin, constant)| {
                let (base, delta) = origin.entry_offset?;
                let value = constant.value.known.concrete(Type::I64)?;
                Some((base, delta.wrapping_add(value)))
            })
    }
}

fn entry_gpr(ix: &Index<'_>, v: Value) -> Option<Location> {
    let entry = ix.graph.entry;
    if !ix.graph.incoming[&entry].is_empty() {
        return None;
    }
    let params = &ix.f.blocks[&entry].params;
    Location::GPRS
        .into_iter()
        .find(|loc| params.get(loc) == Some(&v))
}

pub(super) fn attach(ix: &mut Index<'_>, report: &mut Report, slots: &mut Vec<(Type, Bits)>) {
    if !report.visits.iter().any(|v| v.register_pair.is_some()) {
        return;
    }
    let mut prior = Prior::default();
    let exits: BTreeMap<_, _> = report
        .visits
        .iter()
        .map(|v| (v.header, v.exit_edge))
        .collect();
    for (header, load, text, offset) in report.sum_loads() {
        if let Some(&id) = exits.get(&header) {
            prior.loads.insert((id, load), text.to_string());
            prior.offsets.insert((id, load), offset);
        }
    }
    for v in &mut report.visits {
        prior
            .registers
            .insert((v.exit_edge, v.parameter), "0x0".into());
        let Some(pair) = &mut v.register_pair else {
            continue;
        };
        let entry_edge = v.initial_edges[0];
        let incoming = ix.graph.edges[entry_edge];
        let (path, stop) = suffix(ix, entry_edge);
        let start = path
            .first()
            .map_or(incoming.from, |&id| ix.graph.edges[id].from);
        let seed = |loc| {
            let argument = incoming.arguments(ix.f)[&loc];
            let name = ix.seed_name(argument);
            let grounded = name.is_some();
            Seed {
                argument,
                grounded,
                entry_offset: entry_gpr(ix, argument).map(|loc| (loc, 0)),
                value: Term {
                    ssa: argument,
                    rva: ix.defs.definition(argument).map(|d| d.rva),
                    known: ix.facts.get(argument).1,
                    expression: name.unwrap_or_else(|| format!("first.{loc}")),
                },
                blockers: BTreeMap::new(),
            }
        };
        let mut first = FirstVisit {
            entry_edge,
            start,
            path,
            stop,
            driver: seed(v.register),
            other: seed(pair.other),
            reads: vec![],
            copies: BTreeMap::new(),
            prior_exits: BTreeMap::new(),
            expressions: vec![],
            omitted_expressions: 0,
            work: 0,
            limited: stop == Some("path_limit"),
        };
        slots.truncate(ix.f.value_count());
        let mut budget = MAX_WORK;
        if first
            .project(ix, &prior, &mut Model::new(slots), &mut budget)
            .is_none()
        {
            let reason = if budget == 0 {
                "work_limit"
            } else {
                stop.unwrap_or("missing_definition")
            };
            for seed in [&mut first.driver, &mut first.other] {
                if !seed.grounded {
                    seed.blockers.insert(seed.argument, reason);
                }
            }
        }
        first.work = MAX_WORK - budget;
        first.limited |= budget == 0;
        report.limited |= first.limited;
        if pair.conserved_bits == v.width {
            let name = |s: &Seed, loc| {
                if s.grounded {
                    s.value.expression.clone()
                } else {
                    format!("first.{loc}")
                }
            };
            let text = format!(
                "u{}({} + {})",
                v.width,
                name(&first.other, pair.other),
                name(&first.driver, v.register)
            );
            pair.grounded = first.driver.grounded && first.other.grounded;
            if pair.grounded {
                pair.entry_offset = first.entry_offset();
                if let Some(offset) = pair.entry_offset {
                    prior.offsets.insert((v.exit_edge, pair.parameter), offset);
                }
                prior
                    .registers
                    .insert((v.exit_edge, pair.parameter), text.clone());
            }
            pair.exit_value = Some(text);
        }
        pair.first_visit = Some(first);
    }
}
