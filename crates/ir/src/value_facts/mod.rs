//! Distinguish a loop's first test from subsequent visits. Global facts
//! start completely unknown, even on back edges. A bit at a join must
//! survive every predecessor before it can specialize a different block.
use super::copies::{Copies, relations};
use super::{Boundary, ByteDef, Control, Function, MemorySsa, Value};
use crate::ir::{Binary, Bits, Block, Exit, Location, Op, Type, eval};
use std::collections::{BTreeMap, BTreeSet};

mod feedback;
pub(in crate::ir) use feedback::Term as ReducedTerm;
pub(in crate::ir) mod states;

type Slot = (Type, Bits);

/// Facts common to every modeled normal return, by instruction RVA.
/// Never source an opaque call's post-state from its structural arguments.
pub(in crate::ir) type CallReturns = BTreeMap<u32, BTreeMap<Location, Bits>>;

fn returned(calls: &CallReturns, site: u32, loc: Location) -> Bits {
    calls
        .get(&site)
        .and_then(|values| values.get(&loc))
        .copied()
        .unwrap_or_default()
}

/// One incoming edge into a shared RET block. Only fields that add
/// information to the global fixed point are materialized.
#[derive(serde::Serialize)]
pub(in crate::ir) struct ReturnArm {
    pub edge: usize,
    pub from: u32,
    pub site: u32,
    pub arm: usize,
    pub bits: BTreeMap<Location, Bits>,
}

pub struct Facts {
    slots: Vec<Slot>,
    pub iterations: super::iteration::Report,
    pub feedback: feedback::Report,
    pub relations: relations::Report,
    /// Incoming edge to the known branch decision in its destination.
    pub decisions: BTreeMap<usize, bool>,
    pub unreachable: BTreeSet<usize>,
    pub limited: bool,
}

impl Facts {
    pub fn get(&self, id: Value) -> Slot {
        self.slots[id.0 as usize]
    }

    pub fn build(copies: &Copies<'_>, slots: &std::collections::HashMap<Value, i64>) -> Self {
        Self::with_returns(copies, slots, &CallReturns::new())
    }

    pub(in crate::ir) fn with_returns(
        copies: &Copies<'_>,
        slots: &std::collections::HashMap<Value, i64>,
        calls: &CallReturns,
    ) -> Self {
        let mut worklist = relations::Worklist::default();
        let mut facts = Self::initial(copies, &mut worklist, calls);
        facts.iterations = super::iteration::analyze(copies, &facts, slots);
        if !facts.limited {
            feedback::solve(copies, &mut facts, &mut worklist, calls);
        }
        facts
    }

    fn initial(
        copies: &Copies<'_>,
        worklist: &mut relations::Worklist,
        calls: &CallReturns,
    ) -> Self {
        let (f, control, memory) = copies.inputs();
        let mut facts = Self {
            relations: relations::Report::build(copies),
            iterations: Default::default(),
            feedback: Default::default(),
            slots: vec![(Type::I1, Bits::default()); f.value_count()],
            decisions: BTreeMap::new(),
            unreachable: BTreeSet::new(),
            limited: false,
        };
        let mut budget = 4_000_000usize;
        // A partial pass is sound. It may have discovered fewer constants.
        for round in 0..16 {
            let mut changed = false;
            for (&at, b) in &f.blocks {
                let incoming = &control.incoming[&at];
                let cost = b.params.len() * (1 + incoming.len())
                    + b.definitions.len()
                    + control.calls.get(&at).map_or(0, |s| s.terms.len());
                if cost > budget {
                    facts.limited = true;
                    return facts;
                }
                budget -= cost;
                for (&loc, &param) in &b.params {
                    let bits = if at == control.entry {
                        Bits::default()
                    } else {
                        incoming
                            .iter()
                            .map(|&id| {
                                let e = control.edges[id];
                                if e.boundary == Some(Boundary::UnknownCall) {
                                    returned(calls, e.site, loc)
                                } else {
                                    facts.get(e.arguments(f)[&loc]).1
                                }
                            })
                            .reduce(Bits::merge)
                            .unwrap_or_default()
                    };
                    changed |= facts.get(param).1 != bits;
                    facts.slots[param.0 as usize] = (loc.ty(), bits);
                }
                changed |= evaluate(
                    b,
                    memory,
                    &mut facts.slots,
                    Inputs::Global,
                    &facts.relations,
                );
                if let Some(s) = control.calls.get(&at) {
                    let prior: Vec<_> = s
                        .results
                        .values()
                        .map(|r| (r.value, facts.get(r.value).1))
                        .collect();
                    s.transfer(&mut facts.slots);
                    changed |= prior.iter().any(|&(v, bits)| facts.get(v).1 != bits);
                }
            }
            if !changed {
                // Read only a completed global solution. No edge-specific
                // facts and no tentative arithmetic results feed the proof.
                if round < 15 && facts.relations.refine(copies, &facts.slots, worklist) {
                    continue;
                }
                break;
            }
            facts.limited = round == 15;
        }
        let mut local = facts.slots.clone();
        for region in &control.loops {
            let Some(at) = region.header else { continue };
            let b = &f.blocks[&at];
            let Exit::Branch { condition, .. } = b.exit else {
                continue;
            };
            for &id in &control.incoming[&at] {
                let e = control.edges[id];
                if e.boundary == Some(Boundary::UnknownCall) {
                    continue;
                }
                let cost = b.params.len() + b.definitions.len() + 1;
                if cost > budget {
                    facts.limited = true;
                    return facts;
                }
                budget -= cost;
                let args = e.arguments(f);
                for (&loc, &param) in &b.params {
                    local[param.0 as usize] = facts.get(args[&loc]);
                }
                evaluate(
                    b,
                    memory,
                    &mut local,
                    Inputs::Edge(id, &facts.slots),
                    &facts.relations,
                );
                if let Some(bit) = local[condition.0 as usize].1.concrete(Type::I1) {
                    facts.decisions.insert(id, bit != 0);
                }
            }
        }
        facts.reach(control);
        facts
    }

    /// Keep correlations through a shared epilogue. Replay the last block
    /// with a single edge's registers AND memory phi inputs. A skipped
    /// split leaves the original all-path proof intact. Never sample a
    /// subset of the arms, or substitute pre-call state for opaque outputs.
    pub(in crate::ir) fn return_arms(
        &self,
        f: &Function,
        control: &Control,
        memory: &MemorySsa,
    ) -> BTreeMap<u32, Vec<ReturnArm>> {
        let mut result = BTreeMap::new();
        if self.limited || self.slots.len() > 1_000_000 {
            return result;
        }
        let mut scratch = None;
        let mut budget = 65_536;
        for (&at, block) in &f.blocks {
            let Exit::Return { outputs } = &block.exit else {
                continue;
            };
            let incoming = &control.incoming[&at];
            if at == control.entry || !(2..=32).contains(&incoming.len()) {
                continue;
            }
            let cost =
                incoming.len() * (block.params.len() + block.definitions.len() + outputs.len());
            if cost > budget {
                continue;
            }
            budget -= cost;
            let local = scratch.get_or_insert_with(|| self.slots.clone());
            let mut arms = Vec::new();
            for &id in incoming {
                let e = control.edges[id];
                let mut bits = BTreeMap::new();
                if e.boundary != Some(Boundary::UnknownCall) {
                    let args = e.arguments(f);
                    for (&loc, &param) in &block.params {
                        local[param.0 as usize] = self.get(args[&loc]);
                    }
                    evaluate(
                        block,
                        memory,
                        local,
                        Inputs::Edge(id, &self.slots),
                        &self.relations,
                    );
                    for (&loc, &v) in outputs {
                        if loc == Location::Rsp
                            || !(Location::GPRS.contains(&loc) || Location::FLAGS.contains(&loc))
                        {
                            continue;
                        }
                        let b = local[v.0 as usize].1;
                        if b.known & !self.get(v).1.known != 0 {
                            bits.insert(loc, b);
                        }
                    }
                    // A later RET must never see this edge's temporary facts.
                    for v in block
                        .params
                        .values()
                        .copied()
                        .chain(block.definitions.iter().map(|d| d.value))
                    {
                        local[v.0 as usize] = self.get(v);
                    }
                }
                arms.push(ReturnArm {
                    edge: id,
                    from: e.from,
                    site: e.site,
                    arm: e.arm,
                    bits,
                });
            }
            if arms.iter().any(|a| !a.bits.is_empty()) {
                result.insert(at, arms);
            }
        }
        result
    }

    fn reach(&mut self, control: &Control) {
        // Reachability over pairs of edges. A decision on the entry arm
        // cannot justify pruning a different visit to the same header.
        let mut pending = vec![(control.entry, None::<usize>)];
        let mut reached = BTreeSet::new();
        while let Some((at, prior)) = pending.pop() {
            let known = prior.and_then(|e| self.decisions.get(&e));
            for &out in &control.outgoing[&at] {
                let e = control.edges[out];
                if let Some(g) = e.guard {
                    let fixed = self.get(g.condition).1.concrete(Type::I1).map(|v| v != 0);
                    if known.copied().or(fixed).is_some_and(|v| v != g.when) {
                        continue;
                    }
                }
                if reached.insert(out) {
                    pending.push((e.to, Some(out)))
                }
            }
        }
        self.unreachable = (0..control.edges.len())
            .filter(|e| !reached.contains(e))
            .collect();
    }
}

#[derive(Clone, Copy)]
enum Inputs<'a> {
    Global,
    Edge(usize, &'a [Slot]),
    Visit(&'a [Bits], &'a feedback::Report),
}

fn evaluate(
    b: &Block,
    memory: &MemorySsa,
    slots: &mut [Slot],
    inputs: Inputs<'_>,
    relations: &relations::Report,
) -> bool {
    let mut changed = false;
    // Canonical slices are local to this occurrence. Crossing even a
    // unique phi writer would confuse two different loop iterations.
    let mut views = std::collections::HashMap::<Value, (Value, u8)>::new();
    for d in &b.definitions {
        let view = |v| views.get(&v).copied().unwrap_or((v, 0));
        let alias = match d.op {
            Op::Store { source, .. } => Some(view(source)),
            Op::Extract { source, offset } => {
                let (v, start) = view(source);
                Some((v, start + offset))
            }
            Op::Load { .. } => {
                let bytes = &memory.loads[&d.value];
                ByteDef::stored_slice(bytes).map(|(store, offset)| {
                    let (v, start) = view(store);
                    (v, start + offset * 8)
                })
            }
            _ => None,
        };
        let mut bits = match d.op {
            binary_op!(kind @ (Binary::Sub | Binary::Xor | Binary::Eq | Binary::Ult), lhs, rhs)
                if view(lhs) == view(rhs) =>
            {
                Bits {
                    known: d.ty.mask(),
                    value: u64::from(kind == Binary::Eq),
                }
            }
            Op::Store { source, .. } => slots[source.0 as usize].1,
            Op::Load { .. } => {
                let mut bits = memory.known_bits.get(&d.value).copied().unwrap_or_default();
                for (i, &lane) in memory.loads[&d.value].iter().enumerate() {
                    if let (ByteDef::Phi { version }, Inputs::Visit(bytes, _)) = (lane, inputs) {
                        let byte = bytes[version];
                        bits.known |= byte.known << (8 * i);
                        bits.value |= byte.value << (8 * i);
                        continue;
                    }
                    // Only a direct local store belongs to this visit.
                    // A phi can name the previous occurrence of this same block.
                    let (from, values) = if let (
                        ByteDef::Phi { version },
                        Inputs::Edge(id, global),
                    ) = (lane, inputs)
                    {
                        let Some(source) = memory.phis[version].source_on(id) else {
                            continue;
                        };
                        (source, global)
                    } else {
                        (lane, &*slots)
                    };
                    if let Some((store, byte)) = memory.unique(from) {
                        let src = values[store.0 as usize].1;
                        bits.merge_lane(i, src.byte(byte));
                    }
                }
                bits
            }
            _ => eval::eval(d, slots),
        };
        if let Some(origin) = alias {
            views.insert(d.value, origin);
        }
        if let Some(proof) = relations.proofs.get(&d.value) {
            let fixed = proof.result;
            debug_assert_eq!((bits.value ^ fixed.value) & bits.known & fixed.known, 0);
            bits.known |= fixed.known;
            bits.value |= fixed.value;
        }
        let dest = &mut slots[d.value.0 as usize];
        if let Inputs::Visit(_, feedback) = inputs {
            feedback.extend(d.value, &mut bits);
        }
        changed |= dest.1 != bits;
        *dest = (d.ty, bits);
    }
    changed
}
