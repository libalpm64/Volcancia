//! Saturate after ordinary propagation settles. Only terms over entry
//! inputs can travel between blocks. All other inputs are private to
//! one invocation of the defining block, including individual loads.
use super::*;
use crate::ir::{RangeTag, flow::copies::Origin};
use std::collections::HashMap;
#[path = "saturation_graph.rs"]
mod graph;
use graph::Graph;
pub(in crate::ir) use graph::Term;

const MAX_PASSES: usize = 8;
const WORK: usize = 3_600_000;

#[derive(Default, Serialize)]
pub(super) struct Pass {
    initial_nodes: usize,
    nodes: usize,
    classes: usize,
    rounds: usize,
    saturated: bool,
    node_visits: usize,
    form_cuts: usize,
    merges: BTreeMap<&'static str, usize>,
    merged_numbers: usize,
    entry_copies: usize,
    local_reloads: usize,
    new_bindings: usize,
    strengthened: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<&'static str>,
}

#[derive(Default, Serialize)]
pub(super) struct Summary {
    passes: Vec<Pass>,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<&'static str>,
    #[serde(skip)]
    plan: Plan,
}

// Private expressions are indexed separately from SSA. A leaf points
// back to the original SSA ID so an opaque read still requires its
// address, memory versions and effects in the provenance walk.
#[derive(Default)]
struct Plan {
    roots: Vec<Option<Value>>,
    rows: HashMap<Value, (Type, Bits, Term)>,
}

impl Report {
    pub(in crate::ir) fn has_plan(&self) -> bool {
        !self.saturation.plan.rows.is_empty()
    }
    pub(in crate::ir) fn reduced_root(&self, v: Value) -> Option<Value> {
        let plan = &self.saturation.plan;
        let id = plan.roots.get(v.0 as usize).copied().flatten()?;
        match plan.rows.get(&id)?.2 {
            Term::Input(origin) if origin == v => None,
            _ => Some(id),
        }
    }

    pub(in crate::ir) fn reduced_term(&self, id: Value) -> Option<(Type, Bits, Term)> {
        self.saturation.plan.rows.get(&id).copied()
    }
}

struct Import {
    graph: Graph,
    ssa: Vec<Option<Value>>,
    global: BTreeMap<Value, Value>,
}

fn map(mut op: Op, mut resolve: impl FnMut(Value) -> Option<Value>) -> Option<Op> {
    let mut valid = true;
    op.operands(|v| match resolve(*v) {
        Some(id) => *v = id,
        None => valid = false,
    });
    valid.then_some(op)
}

impl Import {
    fn build(e: &Engine<'_>) -> Option<Self> {
        let mut graph = Graph::default();
        let mut global = BTreeMap::new();
        let numbers = &e.numbers;
        for (&v, &ty) in &numbers.entry {
            global.insert(v, graph.intern(ty, Term::Input(v))?);
        }
        for (i, &(ty, op)) in numbers.expressions.iter().enumerate() {
            let op = map(op, |v| global.get(&v).copied())?;
            let id = Value((numbers.bindings.len() + i) as u32);
            let node = graph.intern(ty, Term::Expr(op))?;
            let prior = numbers.canonical(id);
            if prior != id {
                graph.union(node, global[&prior], "retained");
            }
            global.insert(id, node);
        }
        let mut copies = e.copies.fork();
        let mut from_entry = |v, ty: Type| {
            if numbers.entry.is_empty() || copies.limited() {
                return None;
            }
            let proof = copies.prove(v, 0, ty.bits())?;
            let Origin::Entry { location } = proof.origin else {
                return None;
            };
            if proof.offset != 0 || location.ty() != ty {
                return None;
            }
            global
                .get(&e.f.blocks[&e.graph.entry].params[&location])
                .copied()
        };
        let mut ssa = numbers
            .bindings
            .iter()
            .map(|v| v.map(|id| global[&numbers.canonical(id)]))
            .collect::<Vec<_>>();
        for b in e.f.blocks.values() {
            for (&loc, &v) in &b.params {
                if ssa[v.0 as usize].is_none() {
                    ssa[v.0 as usize] = Some(if let Some(id) = from_entry(v, loc.ty()) {
                        graph.stats.entry_copies += 1;
                        id
                    } else {
                        graph.intern(loc.ty(), Term::Input(v))?
                    });
                }
            }
            let mut stores = HashMap::new();
            for d in &b.definitions {
                let v = d.value;
                if let Op::Store {
                    range: RangeTag::ProgramVisible,
                    ..
                } = d.op
                {
                    stores.insert(v, d.ty);
                }
                if ssa[v.0 as usize].is_some() {
                    continue;
                }
                let term = match d.op {
                    Op::Load {
                        range: RangeTag::Atomic(_),
                        ..
                    } => continue,
                    Op::Load { .. } => {
                        // Same invocation only. A phi may refer to a
                        // previous trip even if its store ID is identical.
                        let lanes = &e.memory.loads[&v];
                        if let Some(store) = ByteDef::writer(lanes)
                            && stores.get(&store) == Some(&d.ty)
                            && lanes.len() * 8 == usize::from(d.ty.bits())
                            && let Some(id) = ssa[store.0 as usize]
                        {
                            ssa[v.0 as usize] = Some(id);
                            graph.stats.local_reloads += 1;
                            continue;
                        }
                        if let Some(id) = from_entry(v, d.ty) {
                            ssa[v.0 as usize] = Some(id);
                            graph.stats.entry_copies += 1;
                            continue;
                        }
                        Term::Input(v)
                    }
                    Op::Store { source, .. } => {
                        ssa[v.0 as usize] = ssa[source.0 as usize];
                        continue;
                    }
                    op if Numbers::pure(op) => {
                        let Some(op) = map(op, |x| ssa[x.0 as usize]) else {
                            continue;
                        };
                        Term::Expr(op)
                    }
                    _ => continue,
                };
                ssa[v.0 as usize] = Some(graph.intern(d.ty, term)?);
            }
        }
        Some(Self { graph, ssa, global })
    }

    fn export(mut self, e: &mut Engine<'_>) -> (Pass, Plan) {
        let g = &mut self.graph;
        let mut names = HashMap::new();
        // Sort by original number, so the representative is always
        // earlier. Retain all equivalences from earlier bounded passes.
        for (&old, &node) in &self.global {
            let existing = e.numbers.canonical(old);
            let class = g.root(node);
            let name = *names.entry(class).or_insert(existing);
            if existing > name {
                e.numbers.representatives.insert(existing, name);
                g.stats.merged_numbers += 1;
            }
        }
        if g.stats.merged_numbers > 0 {
            // Smaller IDs are already compressed when visited in order.
            for &id in self.global.keys() {
                let a = e.numbers.canonical(id);
                let b = e.numbers.canonical(a);
                if a != b {
                    e.numbers.representatives.insert(id, b);
                }
            }
            for byte in &mut e.bytes {
                if let Some((id, _, _)) = &mut byte.source {
                    *id = e.numbers.canonical(*id);
                }
            }
        }
        for (&at, b) in &e.f.blocks {
            let mut updated = false;
            for v in b
                .params
                .values()
                .copied()
                .chain(b.definitions.iter().map(|d| d.value))
            {
                let Some(node) = self.ssa[v.0 as usize] else {
                    continue;
                };
                let root = g.root(node);
                let (ty, bits) = g.slot(root);
                if bits.known != 0 && e.add(at, v, bits, "saturation") {
                    updated = true;
                    g.stats.strengthened += 1;
                }
                if e.numbers.get(v).is_none()
                    && (names.contains_key(&root) || bits.concrete(ty).is_some())
                    && e.bind(v, names.get(&root).copied())
                {
                    updated = true;
                    g.stats.new_bindings += 1;
                }
            }
            if updated || g.stats.merged_numbers > 0 {
                e.queue.schedule(at);
                if updated {
                    e.notify(at);
                }
            }
        }
        let mut rows = HashMap::new();
        let mut todo = Vec::new();
        for id in self.ssa.iter_mut().flatten() {
            *id = g.root(*id);
            todo.push(*id);
        }
        while let Some(id) = todo.pop() {
            if rows.contains_key(&id) {
                continue;
            }
            let Some((term, _)) = g.cheapest(id) else {
                continue;
            };
            if let Term::Expr(mut op) = term {
                op.operands(|v| todo.push(*v));
            }
            let (ty, bits) = g.slot(id);
            rows.insert(id, (ty, bits, term));
        }
        (
            self.graph.stats,
            Plan {
                roots: self.ssa,
                rows,
            },
        )
    }
}

pub(super) fn run(e: &mut Engine<'_>) {
    let summary = &mut e.report.saturation;
    let mut remaining = WORK - summary.passes.iter().map(|p| p.node_visits).sum::<usize>();
    if summary.limit.is_some() {
        return;
    }
    if summary.passes.len() == MAX_PASSES || remaining < e.f.value_count() {
        summary.limit = Some(if summary.passes.len() == MAX_PASSES {
            "passes"
        } else {
            "work"
        });
        return;
    }
    let Some(mut import) = Import::build(e) else {
        e.report.saturation.limit = Some("nodes");
        return;
    };
    import.graph.saturate(&mut remaining);
    if import.graph.stats.limit == Some("inconsistent") {
        e.report.saturation.limit = Some("inconsistent");
        return;
    }
    let (pass, plan) = import.export(e);
    let summary = &mut e.report.saturation;
    summary.limit = pass.limit;
    summary.passes.push(pass);
    summary.plan = plan;
}
