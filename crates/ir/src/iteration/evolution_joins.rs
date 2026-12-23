//! Acyclic continuations of one proved loop exit. A block is admitted
//! only after every incoming edge was seen. The predicate for each edge
//! selects both its register arguments and its memory SSA inputs.
use super::*;
use std::collections::VecDeque;

const MAX_BLOCKS: usize = 64;

#[derive(Serialize)]
pub(super) struct Report {
    joins: Vec<Join>,
    outcomes: Vec<Outcome>,
    unresolved_loads: Vec<Value>,
    expressions: Vec<Expression>,
    omitted_expressions: usize,
}

#[derive(Serialize)]
struct Join {
    block: u32,
    incoming: BTreeMap<usize, Term>,
    // Parameters with distinct inputs before the final reduction.
    selected: Vec<Location>,
    memory_words: usize,
}

#[derive(Serialize)]
struct Outcome {
    block: u32,
    site: u32,
    kind: Kind,
    when: Term,
    original: Value,
    value: Term,
    #[serde(skip_serializing_if = "Option::is_none")]
    selected_edge: Option<usize>,
}

#[derive(Serialize, PartialEq)]
#[serde(rename_all = "snake_case")]
enum Kind {
    ReturnRax,
    Branch,
}

impl Report {
    pub(super) fn publish(&self, facts: &mut BTreeMap<Value, Bits>) {
        for o in &self.outcomes {
            if o.when.known.concrete(Type::I1) != Some(0) && o.value.known.known != 0 {
                facts.insert(o.original, o.value.known);
            }
        }
    }
}

pub(super) struct Analysis {
    pub(super) budget: usize,
    pub(super) limited: bool,
    slots: Vec<(Type, Bits)>,
}

impl Analysis {
    pub(super) fn new() -> Self {
        Self {
            budget: WORK,
            limited: false,
            slots: Vec::new(),
        }
    }

    // Count edges, not distinct predecessors. In particular a branch
    // may pass two different argument lists to the very same block.
    fn schedule(&mut self, ix: &Index<'_>, first: u32) -> Option<Vec<u32>> {
        let mut ready = VecDeque::from([first]);
        let mut seen = BTreeMap::<u32, usize>::new();
        let mut order = Vec::new();
        let mut joined = false;
        while let Some(at) = ready.pop_front() {
            if !matches!(
                ix.f.blocks[&at].exit,
                Exit::Jump { .. } | Exit::Branch { .. }
            ) {
                continue;
            }
            for &id in &ix.graph.outgoing[&at] {
                charge(&mut self.budget, 1)?;
                let edge = ix.graph.edges[id];
                let to = edge.to;
                if edge.back_edge
                    || edge.boundary.is_some()
                    || to == ix.graph.entry
                    || to == first
                    || ix.graph.innermost(to).is_some()
                {
                    continue;
                }
                let count = seen.entry(to).or_default();
                *count += 1;
                if *count != ix.graph.incoming[&to].len() {
                    continue;
                }
                let defs = &ix.f.blocks[&to].definitions;
                charge(&mut self.budget, defs.len())?;
                if defs.iter().any(|d| barrier(d.op)) {
                    continue;
                }
                if order.len() == MAX_BLOCKS {
                    self.limited = true;
                    return None;
                }
                joined |= *count > 1;
                order.push(to);
                ready.push_back(to);
            }
        }
        joined.then_some(order)
    }

    pub(super) fn follow(
        &mut self,
        ix: &Index<'_>,
        prefix: &Model<'_>,
        path: &[usize],
        first: u32,
    ) -> Option<Report> {
        let order = self.schedule(ix, first)?;
        charge(&mut self.budget, prefix.slots.len())?;
        let mut m = prefix.for_slice(&mut self.slots);
        let start = m.literal(Type::I1, 1);
        let mut graph = Graph {
            ix,
            m,
            budget: &mut self.budget,
            gates: path.iter().map(|&id| (id, start)).collect(),
            memory_words: BTreeMap::new(),
            unresolved: Vec::new(),
        };
        graph.outgoing(first, start);
        let mut reached = BTreeSet::new();
        let mut joins = Vec::new();
        let mut ends = Vec::new();
        for at in order {
            let edges = &ix.graph.incoming[&at];
            let block = &ix.f.blocks[&at];
            charge(
                graph.budget,
                1 + edges.len() * (1 + block.params.len()) + 3 * block.definitions.len(),
            )?;
            let mut here = graph.gates[&edges[0]];
            for id in &edges[1..] {
                here = graph.m.bin(Binary::Or, here, graph.gates[id]);
            }
            let mut selected = Vec::new();
            for (&loc, &p) in &block.params {
                let values: Vec<_> = edges
                    .iter()
                    .map(|&id| graph.m.resolve(ix.graph.edges[id].arguments(ix.f)[&loc]))
                    .collect();
                if values.iter().any(|&v| v != values[0]) {
                    selected.push(loc);
                }
                let merged = graph.merge(loc.ty(), edges, &values);
                graph.m.alias(p, merged);
            }
            if edges.len() > 1 {
                joins.push((at, selected));
            }
            for d in &block.definitions {
                match d.op {
                    Op::Load { .. } => graph.load(d)?,
                    Op::Store { source, .. } => graph.m.alias(d.value, source),
                    _ => graph.apply(d),
                }
            }
            graph.outgoing(at, here);
            if edges.len() > 1 || reached.contains(&ix.graph.edges[edges[0]].from) {
                reached.insert(at);
                let end = match &block.exit {
                    Exit::Return { outputs } => {
                        outputs.get(&Location::Rax).map(|&v| (Kind::ReturnRax, v))
                    }
                    Exit::Branch { condition, .. } => Some((Kind::Branch, *condition)),
                    _ => None,
                };
                if let Some((kind, v)) = end {
                    ends.push((at, kind, v, graph.m.resolve(v), here));
                }
            }
        }
        let mut roots: Vec<_> = ends.iter().flat_map(|t| [t.3, t.4]).collect();
        for (at, _) in &joins {
            roots.extend(ix.graph.incoming[at].iter().map(|id| graph.gates[id]));
        }
        let (stats, _) = graph.m.simplify(&roots, (*graph.budget).min(180_000));
        charge(graph.budget, stats.work)?;
        if stats.budget_cut {
            self.limited = true;
            return None;
        }
        let (expressions, omitted_expressions) = graph.m.expressions(&roots, ix);
        let joins = joins
            .into_iter()
            .map(|(block, selected)| Join {
                block,
                selected,
                incoming: ix.graph.incoming[&block]
                    .iter()
                    .map(|&id| (id, graph.m.term(graph.gates[&id], ix)))
                    .collect(),
                memory_words: graph.memory_words.get(&block).copied().unwrap_or(0),
            })
            .collect();
        let outcomes = ends
            .into_iter()
            .map(|(block, kind, original, v, here)| {
                let value = graph.m.term(v, ix);
                let selected_edge = (kind == Kind::Branch)
                    .then(|| selected_edge(ix, block, &value))
                    .flatten();
                Outcome {
                    block,
                    site: ix.f.blocks[&block].exit_rva,
                    kind,
                    when: graph.m.term(here, ix),
                    original,
                    value,
                    selected_edge,
                }
            })
            .collect();
        Some(Report {
            joins,
            outcomes,
            unresolved_loads: graph.unresolved,
            expressions,
            omitted_expressions,
        })
    }
}

struct Graph<'a, 'ix, 'slots> {
    ix: &'a Index<'ix>,
    m: Model<'slots>,
    budget: &'a mut usize,
    gates: BTreeMap<usize, Value>,
    memory_words: BTreeMap<u32, usize>,
    unresolved: Vec<Value>,
}

impl Graph<'_, '_, '_> {
    fn outgoing(&mut self, at: u32, here: Value) {
        for &id in &self.ix.graph.outgoing[&at] {
            let gate = match self.ix.graph.edges[id].guard {
                None => here,
                Some(g) => {
                    let mut test = self.m.resolve(g.condition);
                    if !g.when {
                        test = self.m.calc(Type::I1, Op::Not { source: test });
                    }
                    self.m.bin(Binary::And, here, test)
                }
            };
            self.gates.insert(id, gate);
        }
    }

    // Conditional on reaching this block exactly one incoming edge was
    // used. Only under that condition can the last arm be the default.
    fn merge(&mut self, ty: Type, edges: &[usize], values: &[Value]) -> Value {
        let mut no = *values.last().unwrap();
        for i in (0..edges.len() - 1).rev() {
            let yes = values[i];
            if yes != no {
                no = self.m.calc(ty, Op::select(self.gates[&edges[i]], yes, no));
            }
        }
        no
    }

    fn apply(&mut self, d: &Definition) {
        let op = d.op;
        if matches!(
            op,
            Op::Binary { .. } | Op::Not { .. } | Op::Extend { .. } | Op::Extract { .. }
        ) && let Some(v) = self.distribute(d.ty, op, &mut 16)
        {
            self.m.alias(d.value, v);
        } else {
            self.m.apply(d, self.ix.facts);
        }
    }

    // Use one split allowance for the whole operation, shared across both
    // children. Stop at independent conditions instead of multiplying cases.
    fn distribute(&mut self, ty: Type, mut op: Op, left: &mut usize) -> Option<Value> {
        let mut gate = None;
        let mut independent = false;
        op.operands(|v| {
            *v = self.m.resolve(*v);
            if let Some((c, _, _)) = self.m.choice(*v) {
                independent |= gate.is_some_and(|old| old != c);
                gate = Some(c);
            }
        });
        let condition = gate?;
        if independent || *left == 0 || *self.budget < 3 {
            return None;
        }
        *left -= 1;
        *self.budget -= 3;
        let mut arm = |take| {
            let mut copy = op;
            copy.operands(|v| {
                if let Some((_, yes, no)) = self.m.choice(*v) {
                    *v = if take { yes } else { no };
                }
            });
            self.distribute(ty, copy, left)
                .unwrap_or_else(|| self.m.calc(ty, copy))
        };
        let yes = arm(true);
        let no = arm(false);
        Some(self.m.calc(ty, Op::Select { condition, yes, no }))
    }

    fn load(&mut self, d: &Definition) -> Option<()> {
        let bytes = &self.ix.memory.loads[&d.value];
        if let Some(v) = self.word(d.ty, bytes, 0) {
            self.m.alias(d.value, v);
        } else {
            if *self.budget == 0 {
                return None;
            }
            self.unresolved.push(d.value);
            self.m.input(d.value, d.ty, format!("read@{:#x}", d.rva));
        }
        Some(())
    }

    // Mixed-width stores on ONE arm may still account for every lane.
    // Reuse a full-size source when possible, replacing only its lost
    // bytes. Never fill a hole from a store on a different branch.
    fn stored(&mut self, ty: Type, bytes: &[ByteDef]) -> Option<Value> {
        let mut base = None;
        for (i, &lane) in bytes.iter().enumerate() {
            let ByteDef::Store { store, offset } = lane else {
                return None;
            };
            let width = self.ix.defs.definition(store)?.ty;
            if width.bits() < (offset + 1) * 8 {
                return None;
            }
            if width == ty && usize::from(offset) == i {
                base = Some(store);
            }
        }
        charge(self.budget, 2 * bytes.len())?;
        let mut result = match base {
            Some(v) => self.m.resolve(v),
            None => self.m.literal(ty, 0),
        };
        for (i, &lane) in bytes.iter().enumerate() {
            let ByteDef::Store { store, offset } = lane else {
                return None;
            };
            if Some(store) == base && usize::from(offset) == i {
                continue;
            }
            let source = self.m.resolve(store);
            let part = if self.m.slots[source.0 as usize].0 == Type::I8 {
                source
            } else {
                self.m.calc(Type::I8, Op::extract(source, offset * 8))
            };
            result = if ty == Type::I8 {
                part
            } else {
                self.m.calc(ty, Op::insert(result, part, i as u8 * 8))
            };
        }
        Some(result)
    }

    // Resolve a whole version tuple through the admitted edge set only.
    // The cache is shared across loads, so a chain of diamonds is walked
    // once per demanded memory word. A missing lane is a fresh read.
    fn word(&mut self, ty: Type, bytes: &[ByteDef], depth: usize) -> Option<Value> {
        if depth > MAX_BLOCKS + 64 || bytes.len() * 8 != usize::from(ty.bits()) {
            return None;
        }
        charge(self.budget, bytes.len())?;
        if matches!(bytes.first(), Some(ByteDef::Store { .. })) {
            return self.stored(ty, bytes);
        }
        let ids = bytes
            .iter()
            .map(|b| match b {
                ByteDef::Phi { version } => Some(*version),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        if let Some(&v) = self.m.words.get(&ids) {
            return Some(self.m.resolve(v));
        }
        let at = self.ix.memory.phis[ids[0]].block;
        let edges = &self.ix.graph.incoming[&at];
        if edges.is_empty() || edges.iter().any(|e| !self.gates.contains_key(e)) {
            return None;
        }
        let mut values = Vec::with_capacity(edges.len());
        for &id in edges {
            let mut prev = bytes.to_vec();
            self.ix.cross(&mut prev, id)?;
            values.push(self.word(ty, &prev, depth + 1)?);
        }
        let result = self.merge(ty, edges, &values);
        if edges.len() > 1 {
            *self.memory_words.entry(at).or_default() += 1;
        }
        self.m.words.insert(ids, result);
        Some(result)
    }
}
