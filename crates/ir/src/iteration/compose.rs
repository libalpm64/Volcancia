//! Compose proved additions along a unique first-entry path. The name
//! of a sum refers to the memory version at a particular exiting header.
//! A later read of the same stack address need not have that version.
use super::*;
#[path = "compose_consumers.rs"]
mod consumers;
#[path = "compose_influence.rs"]
mod influence;
#[path = "compose_lineage.rs"]
mod lineage;
#[path = "compose_link.rs"]
mod link;
#[path = "compose_progress.rs"]
mod progress;

#[derive(Default, Serialize)]
pub(super) struct Composition {
    sums: Vec<Sum>,
    /// Separate equations over a local predecessor chain's inputs.
    /// The same SSA load can take a new value on every invocation.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    reentries: Vec<Sum>,
    stops: Vec<Stop>,
    work: usize,
    consumers: consumers::Report,
    lineage: lineage::Report,
}

impl Composition {
    // A unique first-entry projection identified this particular read's
    // address. Its contents still need an independent memory proof.
    pub(in crate::ir) fn stack_reads(&self) -> impl Iterator<Item = (Value, u32, i64, u32)> + '_ {
        self.sums.iter().flat_map(|s| {
            s.reads
                .iter()
                .filter_map(|r| Some((r.ssa, r.site, r.entry_rsp_offset?, r.address_sum?)))
        })
    }
}
impl super::Report {
    /// Carry the rendered equation and its affine offset together. A sum
    /// without an entry-relative offset cannot be used by either consumer.
    pub(super) fn sum_loads(
        &self,
    ) -> impl Iterator<Item = (u32, Value, &str, (Location, u64))> + '_ {
        self.composition
            .sums
            .iter()
            .filter_map(|s| {
                Some((
                    s.header,
                    s.result.value.expression.as_str(),
                    s.result.entry_offset?,
                ))
            })
            .flat_map(|(header, text, offset)| {
                self.composition
                    .consumers
                    .full_loads(header)
                    .map(move |id| (header, id, text, offset))
            })
    }

    /// Static hypotheses only. Neither the alignment guard nor a file
    /// address can become an unconditional input to the ordinary CFG.
    pub(in crate::ir) fn image_operand(&self, site: u32, base: Value) -> Option<(u32, u8, u64)> {
        let h = self.composition.consumers.transfer_word(site)?;
        let sum = self.composition.sums.iter().find(|s| s.header == h)?;
        let (bits, delta) = if let Some(l) = &sum.linked {
            l.relative_to(base)?
        } else {
            let eq = sum.equation()?;
            if sum.simplification.budget_cut
                || eq.rows.len() > 256
                || !eq.rows.iter().any(|r| {
                    r.ssa == base
                        && r.ty == Type::I64
                        && r.op.is_none()
                        && r.input.as_deref() == Some("entry.imagebase")
                })
            {
                return None;
            }
            let mut slots = Vec::new();
            let mut logic = eq.circuit(&mut slots);
            let answer = logic.aligned_offset(eq.result, base, &slots, 16).ok()??;
            if logic.opaque != 0 {
                return None;
            }
            answer
        };
        Some((h, bits, delta))
    }

    // Each table is a separate namespace. Only full-word consumer
    // evidence from top-level first-entry paths may be reused.
    pub(in crate::ir::flow) fn exit_equations(
        &self,
    ) -> impl Iterator<Item = (u32, Value, &[Expression], Vec<Value>)> + '_ {
        self.composition.sums.iter().filter_map(|s| {
            let (root, rows) = if let Some(l) = &s.linked {
                (l.result.ssa, l.expressions.as_slice())
            } else {
                let e = s.equation()?;
                (e.result, e.rows)
            };
            Some((
                s.header,
                root,
                rows,
                self.composition.consumers.full_loads(s.header).collect(),
            ))
        })
    }

    pub(in crate::ir) fn trip_rules(&self) -> Vec<TripRule> {
        let mut rules = Vec::new();
        for s in self
            .composition
            .sums
            .iter()
            .chain(&self.composition.reentries)
        {
            let mut add = |zero_low_image_bits, bounds, excluded| {
                rules.push(TripRule {
                    header: s.header,
                    entry_edge: s.entry_edge,
                    zero_low_image_bits,
                    bounds,
                    excluded,
                })
            };
            if let Some(b) = &s.back_edges
                && b.limit.is_none()
            {
                add(0, [b.min, b.max], 0);
            }
            for case in &s.influence {
                let Some(p) = &case.proof else { continue };
                // The entry test can have a weaker guard than the count.
                // It is completed before the optional count expansion.
                if let Some(n) = p.runs_if_zero_low_image_bits {
                    add(n, [1, 64], 0);
                }
                if (case.zero_low_image_bits != 0 || !p.excluded_counts.is_empty())
                    && case.limit.is_none()
                    && let Some(bounds) = p.back_edges
                {
                    let excluded = p
                        .excluded_counts
                        .iter()
                        .fold(0u128, |a, n| a | (1u128 << n));
                    add(case.zero_low_image_bits, bounds, excluded);
                }
            }
        }
        rules
    }
}

#[derive(Serialize)]
struct Stop {
    header: u32,
    reason: &'static str,
}

#[derive(Serialize)]
struct Sum {
    header: u32,
    word: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    back_edges: Option<consumers::Bounds>,
    #[serde(skip_serializing_if = "Option::is_none")]
    progress: Option<progress::Progress>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    influence: Vec<influence::Case>,
    entry_edge: usize,
    path: Vec<usize>,
    register: Operand,
    memory: Operand,
    result: Operand,
    #[serde(skip_serializing_if = "Option::is_none")]
    linked: Option<link::Linked>,
    reads: Vec<Read>,
    initial_bytes: Vec<ByteDef>,
    initial_store_rva: Option<u32>,
    simplification: crate::ir::symbolic::Stats,
    expressions: Vec<Expression>,
    omitted_expressions: usize,
}

/// Operand IDs belong to one expression table. Linked rows can have new
/// synthetic IDs so never combine a linked result with the local inputs.
struct Equation<'a> {
    rows: &'a [Expression],
    operands: [Value; 2],
    result: Value,
    linked: bool,
}

impl Sum {
    fn equation(&self) -> Option<Equation<'_>> {
        if let Some(l) = &self.linked
            && let Some(operands) = l.operands
        {
            Some(Equation {
                rows: &l.expressions,
                operands,
                result: l.result.ssa,
                linked: true,
            })
        } else if self.omitted_expressions == 0 {
            Some(Equation {
                rows: &self.expressions,
                operands: [self.register.value.ssa, self.memory.value.ssa],
                result: self.result.value.ssa,
                linked: false,
            })
        } else {
            None
        }
    }
}

impl Equation<'_> {
    fn circuit(&self, slots: &mut Vec<(Type, Bits)>) -> Circuit {
        let mut circuit = Circuit::default();
        // Scratch IDs recur across projections. Never reuse known bits
        // from a different table or a previous alignment assumption.
        for row in self.rows {
            let i = row.ssa.0 as usize;
            if i >= slots.len() {
                slots.resize(i + 1, (Type::I1, Bits::default()));
            }
            slots[i] = (row.ty, Bits::default());
            if let Some(op) = row.op {
                circuit.record(row.ssa, Expr::Operation(op));
            }
        }
        circuit
    }
}

#[derive(Serialize)]
struct Operand {
    value: Term,
    entry_rsp_offset: Option<i64>,
    #[serde(skip)]
    entry_offset: Option<(Location, u64)>,
    // A direct copy is stronger evidence than a reference somewhere
    // inside an expression. The latter can still cancel out.
    exact_sum: Option<u32>,
    sum_inputs: Vec<u32>,
    before_reduction: Vec<u32>,
    read_inputs: Vec<Value>,
}

#[derive(Serialize)]
struct Read {
    ssa: Value,
    site: u32,
    bytes: u8,
    address: Value,
    address_sum: Option<u32>,
    entry_rsp_offset: Option<i64>,
}

pub(super) struct ExitState<'a> {
    visit: &'a Visit,
    word: &'a Word,
    body: Vec<usize>,
}

type Exits<'a> = BTreeMap<u32, ExitState<'a>>;

// Follow copies backwards around the entire back edge. A calling
// convention alone is insufficient evidence that a register survived.
fn invariant(ix: &Index<'_>, state: &ExitState<'_>, loc: Location) -> Option<()> {
    let mut reg = loc;
    for &id in state.body.iter().rev() {
        let edge = ix.graph.edges[id];
        let mut source = edge.arguments(ix.f)[&reg];
        if let Some(call) = ix.graph.calls.get(&edge.from)
            && let Some(r) = call.results.values().find(|r| r.value == source)
        {
            source = r.from_input?;
        }
        reg = *ix.f.blocks[&edge.from]
            .params
            .iter()
            .find(|(_, p)| **p == source)?
            .0;
    }
    (reg == loc).then_some(())
}

fn path(ix: &Index<'_>, goal: u32, exits: &Exits<'_>) -> Result<Vec<usize>, &'static str> {
    let g = ix.graph;
    if !g.incoming[&g.entry].is_empty() {
        return Err("entry_has_predecessors");
    }
    let mut at = goal;
    let mut seen = BTreeSet::new();
    let mut path = Vec::new();
    while at != g.entry {
        if path.len() == 256 || !seen.insert(at) {
            return Err("path_limit_or_cycle");
        }
        let incoming = if let Some(prev) = exits.get(&at) {
            if path.last().is_some_and(|&i| i != prev.visit.exit_edge) {
                return Err("loop_body_edge");
            }
            &prev.visit.initial_edges
        } else {
            &g.incoming[&at]
        };
        let [edge] = incoming.as_slice() else {
            return Err("multiple_or_missing_inputs");
        };
        let e = g.edges[*edge];
        if e.boundary == Some(Boundary::UnknownCall) || e.back_edge {
            return Err("unknown_call_or_back_edge");
        }
        if let Some(s) = g.calls.get(&e.from)
            && (!s.summarized() || !s.cycles.is_empty())
        {
            return Err("unmodeled_call");
        }
        path.push(*edge);
        at = e.from;
    }
    path.reverse();
    if path.is_empty() {
        return Err("no_initial_edge");
    }
    Ok(path)
}

// The prefix from function entry only describes the first invocation.
// Walk a local suffix instead. Stop at the parent entry, a join, a call
// or a back edge. Everything entering the suffix is fresh on each visit.
fn reentry_path(ix: &Index<'_>, parent: &Loop, visit: &Visit) -> Result<Vec<usize>, &'static str> {
    let [mut id] = *visit.initial_edges.as_slice() else {
        return Err("multiple_or_missing_inputs");
    };
    let mut steps = Vec::new();
    let mut seen = BTreeSet::from([visit.header]);
    while steps.len() < 256 {
        let e = ix.graph.edges[id];
        if e.back_edge
            || e.boundary.is_some()
            || !parent.blocks.contains(&e.from)
            || !seen.insert(e.from)
            || !matches!(
                ix.f.blocks[&e.from].exit,
                Exit::Branch { .. } | Exit::Jump { .. }
            )
        {
            break;
        }
        steps.push(id);
        if parent.entries.contains(&e.from) {
            break;
        }
        let [prev] = ix.graph.incoming[&e.from].as_slice() else {
            break;
        };
        id = *prev;
    }
    if steps.is_empty() {
        return Err("unsupported_inner_entry");
    }
    steps.reverse();
    Ok(steps)
}

// Cross a skipped loop only when every phi comes back to itself after
// one whole trip. This proves invariance by induction, including zero
// trips. On any change, retain the exit versions for lookup instead.
// A partial store, call barrier or displaced byte cannot pass this test.
pub(super) fn project(
    ix: &Index<'_>,
    exits: &Exits<'_>,
    path: &[usize],
    mut bytes: Vec<ByteDef>,
    budget: &mut usize,
) -> Option<Vec<ByteDef>> {
    for &edge in path.iter().rev() {
        if !bytes.iter().any(|b| matches!(b, ByteDef::Phi { .. })) {
            break;
        }
        let to = ix.graph.edges[edge].to;
        if let Some(state) = exits.get(&to) {
            let mut back = bytes.clone();
            for &step in state.body.iter().rev() {
                charge(budget, bytes.len())?;
                ix.cross(&mut back, step)?;
            }
            if back != bytes {
                break;
            }
        }
        charge(budget, bytes.len())?;
        ix.cross(&mut bytes, edge)?;
    }
    Some(bytes)
}

struct Replay {
    earlier: BTreeMap<Value, u32>,
    reads: BTreeMap<Value, (u32, Type, Value)>,
}

// Walk a unique path once in SSA order. The terminal block, if present,
// contributes definitions only, never a guessed post-transfer state.
fn replay(
    ix: &Index<'_>,
    exits: &Exits<'_>,
    path: &[usize],
    terminal: Option<u32>,
    model: &mut Model<'_>,
    uses: &mut consumers::Uses,
    budget: &mut usize,
) -> Option<Replay> {
    let mut earlier = BTreeMap::new();
    let mut reads = BTreeMap::new();
    let mut prior = None::<usize>;
    for (n, at) in path
        .iter()
        .map(|&id| ix.graph.edges[id].from)
        .chain(terminal)
        .enumerate()
    {
        let block = &ix.f.blocks[&at];
        charge(budget, 1 + block.params.len() + block.definitions.len())?;
        if let Some(state) = exits.get(&at) {
            // The body may change all other registers. Do not carry an
            // initial value over the back edge just because it was live.
            let v = state.visit;
            charge(budget, state.body.len() * block.params.len())?;
            for (&loc, &p) in &block.params {
                if p == v.parameter {
                    model.zero(p, loc.ty());
                } else if invariant(ix, state, loc).is_some() {
                    model.alias(p, ix.graph.edges[prior?].arguments(ix.f)[&loc]);
                } else {
                    model.input(p, loc.ty(), format!("exit({:#x}).{loc}", v.header));
                }
            }
            let w = state.word;
            model.input(w.load, Type::I64, format!("sum({:#x})", v.header));
            earlier.insert(w.load, v.header);
            model.words.insert(w.versions.clone(), w.load);
            for mirror in v.words.iter().filter(|w| w.is_mirror) {
                model.words.insert(mirror.versions.clone(), v.parameter);
            }
        } else {
            for (&loc, &p) in &block.params {
                if let Some(last) = prior {
                    model.alias(p, ix.graph.edges[last].arguments(ix.f)[&loc]);
                } else {
                    let name = if at == ix.graph.entry && ix.graph.incoming[&at].is_empty() {
                        format!("entry.{loc}")
                    } else {
                        format!("block({at:#x}).{loc}")
                    };
                    model.input(p, loc.ty(), name);
                }
            }
        }
        for d in &block.definitions {
            match d.op {
                Op::Store { source, .. } => {
                    model.alias(d.value, source);
                    if let Some(&header) = earlier.get(&model.resolve(source)) {
                        uses.store(header, d);
                    }
                }
                Op::Load { address, .. } => {
                    let bytes = project(
                        ix,
                        exits,
                        &path[..n],
                        ix.memory.loads[&d.value].clone(),
                        budget,
                    )?;
                    model.load(d, &bytes, ix.memory);
                    if let Some(&header) = earlier.get(&model.resolve(d.value)) {
                        uses.load(header, d, &bytes, exits);
                    } else if bytes.len() < 8 {
                        uses.narrow(d, &bytes, &earlier, exits);
                    }
                    if let Some(&header) = earlier.get(&model.resolve(address)) {
                        uses.address(header, d);
                    }
                    if model.resolve(d.value) == d.value
                        && !earlier.contains_key(&d.value)
                        && model.name(d.value).is_some()
                    {
                        reads.insert(d.value, (d.rva, d.ty, address));
                    }
                }
                _ => model.apply(d, ix.facts),
            }
        }
        if let Some(summary) = ix.graph.calls.get(&at) {
            for (&loc, r) in &summary.results {
                if let Some(v) = r.from_input {
                    model.alias(r.value, v);
                } else {
                    model.input(
                        r.value,
                        loc.ty(),
                        format!("call({:#x}).{loc}", summary.site),
                    );
                }
            }
        }
        prior = path.get(n).copied();
    }

    Some(Replay { earlier, reads })
}

fn compose(
    ix: &Index<'_>,
    goal: &ExitState<'_>,
    uses: &mut consumers::Uses,
    exits: &Exits<'_>,
    path: Vec<usize>,
    slots: &mut Vec<(Type, Bits)>,
    budget: &mut usize,
) -> Option<Sum> {
    slots.truncate(ix.f.value_count());
    let mut model = Model::new(slots);
    let Replay { earlier, reads } = replay(ix, exits, &path, None, &mut model, uses, budget)?;
    let entry_edge = *path.last()?;
    let register = ix.graph.edges[entry_edge].arguments(ix.f)[&goal.visit.register];
    let w = goal.word;
    let mut bytes = w
        .versions
        .iter()
        .map(|&version| ByteDef::Phi { version })
        .collect::<Vec<_>>();
    // For the current loop only, select the first entry unconditionally.
    // All earlier headers on the path represent their final test.
    ix.cross(&mut bytes, entry_edge)?;
    let bytes = project(ix, exits, &path[..path.len() - 1], bytes, budget)?;
    let initial_store_rva = writer(&bytes)
        .and_then(|s| ix.defs.definition(s))
        .map(|d| d.rva);
    model.load(ix.defs.definition(w.load)?, &bytes, ix.memory);
    if model.name(w.load).is_some() {
        // A zero-trip loop never executes its body load. The value here
        // describes memory on the initial edge, even in that case.
        model.input(w.load, Type::I64, format!("first.word({})", w.versions[0]));
    }
    model.link_views();
    let x = model.resolve(register);
    let y = model.resolve(w.load);
    let result = model.add_inputs(x, y);
    let roots = [x, y, result];
    let [before_x, before_y, before_result] =
        roots.map(|v| consumers::references(&model, v, &earlier));
    let (simplification, relations) = model.simplify(&roots, (*budget).min(2 * MAX_WORK));
    charge(budget, simplification.work)?;
    let operand = |id, before_reduction| {
        let mut value = model.term(id, ix);
        let mut entry_rsp_offset = None;
        let mut entry_offset = None;
        if let Some((base, offset)) = relations.offset(value.ssa)
            && let Some(name) = model.name(base)
        {
            let params = &ix.f.blocks[&ix.graph.entry].params;
            if ix.graph.incoming[&ix.graph.entry].is_empty() {
                entry_offset = params
                    .iter()
                    .find_map(|(&loc, &v)| (base == v).then_some((loc, offset)));
            }
            if matches!(entry_offset, Some((Location::Rsp, _))) {
                entry_rsp_offset = Some(offset as i64);
            }
            value.expression = if offset == 0 {
                name.to_owned()
            } else {
                format!("u64({name} + {offset:#x})")
            };
        }
        let exact_sum = earlier.get(&value.ssa).copied();
        let leaves = model.leaves(id);
        let sum_inputs = leaves
            .iter()
            .filter_map(|v| earlier.get(v).copied())
            .collect();
        let read_inputs = leaves
            .into_iter()
            .filter(|v| reads.contains_key(v))
            .collect();
        Operand {
            value,
            entry_rsp_offset,
            entry_offset,
            exact_sum,
            sum_inputs,
            before_reduction,
            read_inputs,
        }
    };
    let (expressions, omitted_expressions) = model.expressions(&roots, ix);
    let register = operand(register, before_x);
    let memory = operand(w.load, before_y);
    let result = operand(result, before_result);
    let inputs = [&register, &memory, &result]
        .into_iter()
        .flat_map(|a| a.read_inputs.iter().copied())
        .collect::<BTreeSet<_>>();
    let reads = inputs
        .into_iter()
        .map(|ssa| {
            let (site, ty, address) = reads[&ssa];
            Read {
                ssa,
                site,
                bytes: ty.bits() / 8,
                address,
                address_sum: earlier.get(&model.resolve(address)).copied(),
                entry_rsp_offset: None,
            }
        })
        .collect();
    Some(Sum {
        header: goal.visit.header,
        word: w.versions[0],
        back_edges: None,
        progress: None,
        influence: Vec::new(),
        entry_edge,
        path,
        register,
        memory,
        result,
        linked: None,
        reads,
        initial_bytes: bytes,
        initial_store_rva,
        simplification,
        expressions,
        omitted_expressions,
    })
}

pub(super) fn analyze(
    ix: &Index<'_>,
    visits: &[Visit],
    slots: &mut Vec<(Type, Bits)>,
    offsets: &HashMap<Value, i64>,
    origins: &mut stack::Origins,
) -> Composition {
    let mut exits = BTreeMap::new();
    let mut inner = BTreeMap::new();
    let available = visits
        .iter()
        .map(|v| (v.header, v))
        .collect::<BTreeMap<_, _>>();
    for region in &ix.graph.loops {
        let Some(header) = region.header else {
            continue;
        };
        let Some(&visit) = available.get(&header) else {
            continue;
        };
        let mut words = visit.words.iter().filter(|w| w.carry_add);
        if let Some(word) = words.next()
            && words.next().is_none()
            && let Some(body) = ix.route(region)
        {
            let goal = ExitState { visit, word, body };
            if let Some(p) = region.parent {
                inner.insert(header, (&ix.graph.loops[p], goal));
            } else {
                exits.insert(header, goal);
            }
        }
    }
    const BUDGET: usize = 4_000_000;
    let mut budget = BUDGET;
    let mut out = Composition::default();
    let mut uses = consumers::Uses::new(&exits);
    for (&header, goal) in &exits {
        let result = path(ix, header, &exits).and_then(|steps| {
            compose(ix, goal, &mut uses, &exits, steps, slots, &mut budget).ok_or(if budget == 0 {
                "work_limit"
            } else {
                "missing_memory_version"
            })
        });
        match result {
            Ok(sum) => out.sums.push(sum),
            Err(reason) => out.stops.push(Stop { header, reason }),
        }
    }
    link::attach(ix, &mut out.sums, &exits, slots, &mut budget);
    for sum in &mut out.sums {
        sum.back_edges = consumers::Bounds::prove(sum, slots, &mut budget);
    }
    if !out.sums.is_empty() {
        out.consumers = consumers::analyze(ix, &exits, &out.sums, slots, uses, &mut budget);
        influence::attach(ix, &mut out.sums, slots, &mut budget);
        out.consumers.record_writers(&exits, &out.sums);
    }
    // No prior invocation, outer sum or sibling exit is in this model.
    let empty = Exits::new();
    for (header, (parent, goal)) in inner {
        let mut uses = consumers::Uses::new(&empty);
        let result = reentry_path(ix, parent, goal.visit).and_then(|steps| {
            compose(ix, &goal, &mut uses, &empty, steps, slots, &mut budget).ok_or(if budget == 0 {
                "work_limit"
            } else {
                "missing_memory_version"
            })
        });
        match result {
            Ok(mut sum) => {
                sum.back_edges = consumers::Bounds::prove(&sum, slots, &mut budget);
                out.reentries.push(sum);
            }
            Err(reason) => out.stops.push(Stop { header, reason }),
        }
    }
    influence::attach(ix, &mut out.reentries, slots, &mut budget);
    // Optional state snapshots cannot consume the budget reserved for
    // composition, count proofs or guarded influence calculations.
    for sum in out.sums.iter_mut().chain(&mut out.reentries) {
        sum.progress = progress::analyze(sum, slots, &mut budget);
    }
    out.work = BUDGET - budget;
    // Resolve only the symbolic displacement. A load at this address
    // still denotes fresh data at its own instruction, never an entry value.
    let stack = out
        .sums
        .iter()
        .filter_map(|s| Some((s.header, s.result.entry_rsp_offset?)))
        .collect::<BTreeMap<_, _>>();
    for s in &mut out.sums {
        for r in &mut s.reads {
            r.entry_rsp_offset = r.address_sum.and_then(|h| stack.get(&h).copied());
        }
    }
    *origins = stack::analyze(ix, &out, offsets);
    out.lineage = lineage::analyze(ix, &out.sums, &exits, origins);
    out
}
