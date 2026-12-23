//! Project one trip through a natural loop onto its header state. The
//! incoming and next words have separate names. A store ID alone never
//! establishes which visit supplied a load.
use super::{
    bdd::{Checked, MAX_WORK},
    word::{self, Circuit, Expr},
};
use crate::ir::{
    Binary, Bits, Definition, Exit, Function, Location, Op, Type, Value, eval,
    flow::{Boundary, ByteDef, Control, Loop, MemorySsa, copies::Copies, incoming::Facts},
};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap};

mod compose;
mod evolution;
mod model;
mod seeds;
mod stack;
use model::Model;
pub(in crate::ir::flow) use stack::Source;

#[derive(Serialize)]
pub(crate) struct Visit {
    pub header: u32,
    pub branch: u32,
    pub exit_edge: usize,
    pub back_edge: usize,
    pub register: Location,
    pub exit_when: String,
    pub width: u8,
    pub parameter: Value,
    pub mirror: Option<Value>,
    pub next_register: Term,
    pub low_zero_bits: u8,
    pub progress_bits: u8,
    pub algebraic_progress_bits: u8,
    pub shift_bound: Option<u8>,
    pub words: Vec<Word>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub register_pair: Option<RegisterPair>,
    pub initial_edges: Vec<usize>,
    pub proof_work: usize,
    pub simplification: crate::ir::symbolic::Stats,
    pub expressions: Vec<Expression>,
    pub omitted_expressions: usize,
    pub limit: Option<super::ProofLimit>,
}

/// A loop can carry both halves of a sum in registers. The exit form is
/// conditional on reaching the zero arm and is never inferred from a sample.
#[derive(Serialize)]
pub(crate) struct RegisterPair {
    /// Conditional on this zero exit, with no additional hypotheses.
    /// The base is an immutable entry GPR and the addition wraps at 64 bits.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub entry_offset: Option<(Location, u64)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub first_visit: Option<seeds::FirstVisit>,
    pub expressions: Vec<Expression>,
    pub omitted_expressions: usize,
    pub grounded: bool,
    pub other: Location,
    pub parameter: Value,
    pub next: Term,
    pub conserved_bits: u8,
    pub exit_value: Option<String>,
    pub limited: bool,
}

#[derive(Serialize)]
pub(crate) struct Expression {
    pub(in crate::ir::flow) ssa: Value,
    rva: Option<u32>,
    pub(in crate::ir::flow) ty: Type,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(in crate::ir::flow) op: Option<Op>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(in crate::ir::flow) input: Option<String>,
}

#[derive(Serialize)]
pub(crate) struct Word {
    pub load: Value,
    pub load_rva: u32,
    pub entry_rsp_offset: Option<i64>,
    pub versions: Vec<usize>,
    pub initial_store_rva: Option<u32>,
    pub store: Value,
    pub store_rva: u32,
    pub next: Term,
    pub is_mirror: bool,
    pub carry_add: bool,
    pub sum_check: SumCheck,
    pub sum_low_bits: u8,
    pub algebraic_sum_bits: u8,
    pub exit_value: Option<String>,
    pub returned_by_rax_at: Option<u32>,
}

#[derive(Serialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub(crate) enum SumCheck {
    Mirror,
    Proved,
    Inconclusive,
    Limited,
    SkippedAfterLimit,
}

#[derive(Serialize)]
pub(crate) struct Term {
    pub ssa: Value,
    pub rva: Option<u32>,
    pub known: Bits,
    pub expression: String,
}

struct Index<'a> {
    f: &'a Function,
    graph: &'a Control,
    memory: &'a MemorySsa,
    defs: Copies<'a>,
    facts: &'a Facts,
}

// Reserve a solver allowance per projected visit and refund unused work.
// A short budget must not silently turn an incomplete projection into a
// rejected loop shape.
fn charge(budget: &mut usize, units: usize) -> Option<()> {
    *budget = budget.saturating_sub(units);
    (*budget != 0).then_some(())
}

// Recover a full-width word only when all lanes occur together. Partial
// stores and barriers remain visible in memory SSA but end this proof.
fn translate(
    ix: &Index<'_>,
    path: &[usize],
    bytes: Vec<ByteDef>,
    budget: &mut usize,
) -> Option<Vec<ByteDef>> {
    compose::project(ix, &BTreeMap::new(), path, bytes, budget)
}

fn writer(bytes: &[ByteDef]) -> Option<Value> {
    ByteDef::writer(bytes)
}

impl Index<'_> {
    fn stack_offset(&self, versions: &[usize]) -> Option<i64> {
        let base = self.f.blocks[&self.graph.entry]
            .params
            .get(&Location::Rsp)?;
        let first = self.memory.phis[versions[0]].offset;
        versions
            .iter()
            .enumerate()
            .all(|(i, &v)| {
                let p = &self.memory.phis[v];
                p.base == Some(*base) && p.offset == first.wrapping_add(i as i64)
            })
            .then_some(first)
    }

    // Only substitute a seed on an unambiguous initial edge. The entry
    // header also has the caller as an implicit predecessor.
    fn seed(
        &self,
        region: &Loop,
        loc: Location,
        mut lanes: Vec<ByteDef>,
    ) -> Option<(Value, &'_ Definition)> {
        let [id] = region.incoming.as_slice() else {
            return None;
        };
        let edge = self.graph.edges[*id];
        if edge.to == self.graph.entry || edge.boundary == Some(Boundary::UnknownCall) {
            return None;
        }
        let register = edge.arguments(self.f)[&loc];
        let mut prior = *id;
        for _ in 0..64 {
            self.cross(&mut lanes, prior)?;
            if let Some(store) = writer(&lanes) {
                let d = self.defs.definition(store)?;
                return (d.ty == loc.ty()).then_some((register, d));
            }
            let from = self.graph.edges[prior].from;
            if from == self.graph.entry {
                return None;
            }
            let [id] = self.graph.incoming[&from].as_slice() else {
                return None;
            };
            prior = *id;
        }
        None
    }

    fn seed_name(&self, v: Value) -> Option<String> {
        if self.graph.incoming[&self.graph.entry].is_empty()
            && let Some((loc, _)) = self.f.blocks[&self.graph.entry]
                .params
                .iter()
                .find(|(_, p)| **p == v)
        {
            return Some(format!("entry.{loc}"));
        }
        let (ty, bits) = self.facts.get(v);
        bits.concrete(ty).map(|n| format!("{n:#x}"))
    }

    // The word on entry to the exiting header need not be the return
    // value. Check an immediate return separately, including every lane.
    fn returns_word(&self, exit: usize, header: &[ByteDef]) -> Option<u32> {
        let b = &self.f.blocks[&self.graph.edges[exit].to];
        let Exit::Return { outputs } = &b.exit else {
            return None;
        };
        let mut bytes = self.memory.loads.get(outputs.get(&Location::Rax)?)?.clone();
        self.cross(&mut bytes, exit)?;
        (bytes == header).then_some(b.exit_rva)
    }

    fn cross(&self, bytes: &mut [ByteDef], edge: usize) -> Option<()> {
        self.memory.cross(self.graph, bytes, edge)
    }

    // Match a register and a memory operand at the same dynamic instant
    // on one incoming edge, including transparent returns and jump blocks.
    fn agrees(&self, mut id: usize, loc: Location, mut bytes: Vec<ByteDef>) -> Option<()> {
        let mut register = loc;
        let mut seen = BTreeSet::new();
        for _ in 0..64 {
            let edge = self.graph.edges[id];
            if !seen.insert(id) || edge.boundary == Some(Boundary::UnknownCall) {
                return None;
            }
            self.cross(&mut bytes, id)?;
            let b = &self.f.blocks[&edge.from];
            let mut value = edge.arguments(self.f)[&register];
            if let Some(s) = self.graph.calls.get(&edge.from) {
                if !s.summarized() {
                    return None;
                }
                if let Some(r) = s.results.values().find(|r| r.value == value) {
                    value = r.from_input?;
                }
            }
            if let Some(d) = self.defs.definition(value)
                && matches!(d.op, Op::Load { .. })
                && self.memory.loads[&value] == bytes
                && bytes
                    .iter()
                    .all(|v| matches!(v, ByteDef::Phi { .. } | ByteDef::Store { .. }))
            {
                return Some(());
            }
            if let Some(store) = writer(&bytes) {
                let d = self.defs.definition(store)?;
                return (d.ty == loc.ty() && matches!(d.op,Op::Store{source,..} if source==value))
                    .then_some(());
            }
            if edge.from == self.graph.entry {
                return None;
            }
            register = *b.params.iter().find(|(_, v)| **v == value)?.0;
            let [prior] = self.graph.incoming[&edge.from].as_slice() else {
                return None;
            };
            id = *prior;
        }
        None
    }

    fn zero_test(&self, at: u32, exit: usize) -> Option<(Location, Value, Option<Value>)> {
        let b = &self.f.blocks[&at];
        let guard = self.graph.edges[exit].guard?;
        let mut cond = guard.condition;
        let mut when = guard.when;
        let op = |v| self.defs.definition(v).map(|d| d.op);
        if let Some(Op::Not { source }) = op(cond) {
            cond = source;
            when = !when;
        }
        let binary_op!(Binary::Eq, lhs, rhs) = op(cond)? else {
            return None;
        };
        if !when || !matches!(op(rhs), Some(Op::Constant { bits: 0 })) {
            return None;
        }
        let (x, y) = match op(lhs)? {
            binary_op!(Binary::And, lhs, rhs) => (lhs, rhs),
            binary_op!(Binary::Sub, lhs, rhs)
                if matches!(op(rhs), Some(Op::Constant { bits: 0 })) =>
            {
                (lhs, lhs)
            }
            _ => return None,
        };
        for (v, other) in [(x, y), (y, x)] {
            let Some((&loc, _)) = b.params.iter().find(|(_, p)| **p == v) else {
                continue;
            };
            if !Location::GPRS.contains(&loc) {
                continue;
            }
            if x == y {
                return Some((loc, v, None));
            }
            let lanes = self.memory.loads.get(&other)?;
            if at == self.graph.entry
                || !lanes.iter().all(|byte| matches!(byte, ByteDef::Phi { .. }))
            {
                return None;
            }
            for &id in &self.graph.incoming[&at] {
                self.agrees(id, loc, lanes.clone())?;
            }
            return Some((loc, v, Some(other)));
        }
        None
    }

    fn route(&self, region: &Loop) -> Option<Vec<usize>> {
        let at = region.header?;
        let ([exit], [back]) = (region.exits.as_slice(), region.back_edges.as_slice()) else {
            return None;
        };
        if !region.stops.is_empty() || self.graph.edges[*exit].from != at {
            return None;
        }
        let mut path = Vec::new();
        let mut block = at;
        for _ in 0..region.blocks.len().min(256) {
            if let Some(s) = self.graph.calls.get(&block)
                && (!s.summarized() || !s.cycles.is_empty())
            {
                return None;
            }
            let mut inside = self.graph.outgoing[&block].iter().filter(|id| *id != exit);
            let &edge = inside.next()?;
            if inside.next().is_some()
                || self.graph.edges[edge].boundary == Some(Boundary::UnknownCall)
            {
                return None;
            }
            path.push(edge);
            block = self.graph.edges[edge].to;
            if edge == *back && path.len() == region.blocks.len() {
                return Some(path);
            }
            if block == at || self.graph.incoming[&block].len() != 1 {
                return None;
            }
        }
        None
    }

    fn visit(
        &self,
        region: &Loop,
        slots: &mut Vec<(Type, Bits)>,
        budget: &mut usize,
        pair_budget: &mut usize,
    ) -> Option<Visit> {
        let path = self.route(region)?;
        let header = region.header?;
        let back_edge = *path.last()?;
        let exit_edge = region.exits[0];
        let (register, parameter, mirror) = self.zero_test(header, exit_edge)?;
        let mut model = Model::new(slots);
        let mut prior = None::<usize>;
        for (n, &id) in path.iter().enumerate() {
            let edge = self.graph.edges[id];
            let block = &self.f.blocks[&edge.from];
            charge(budget, 1 + block.params.len() + block.definitions.len())?;
            for (&loc, &v) in &block.params {
                if let Some(previous) = prior {
                    model.alias(v, self.graph.edges[previous].arguments(self.f)[&loc]);
                } else {
                    model.input(v, loc.ty(), format!("header.{loc}"));
                }
            }
            for d in &block.definitions {
                match d.op {
                    Op::Store { source, .. } => model.alias(d.value, source),
                    Op::Load { .. } => {
                        let mut bytes = self.memory.loads[&d.value].clone();
                        for &step in path[..n].iter().rev() {
                            charge(budget, bytes.len())?;
                            self.cross(&mut bytes, step)?;
                        }
                        model.load(d, &bytes, self.memory);
                        if Some(d.value) == mirror {
                            model.alias(d.value, parameter);
                        }
                    }
                    _ => model.apply(d, self.facts),
                }
            }
            if let Some(s) = self.graph.calls.get(&edge.from) {
                for (&loc, r) in &s.results {
                    if let Some(v) = r.from_input {
                        model.alias(r.value, v)
                    } else {
                        model.input(r.value, loc.ty(), format!("call({:#x}).{loc}", s.site))
                    }
                }
            }
            prior = Some(id);
        }
        model.link_views();
        let mut candidates = Vec::new();
        let driver = self.graph.edges[back_edge].arguments(self.f)[&register];
        let mut roots = vec![model.resolve(driver)];
        for (versions, load) in std::mem::take(&mut model.words) {
            if model.slots[load.0 as usize].0 != register.ty() {
                continue;
            }
            let incoming = versions
                .iter()
                .map(|&version| ByteDef::Phi { version })
                .collect::<Vec<_>>();
            let mut lanes = incoming.clone();
            for &id in path.iter().rev() {
                charge(budget, lanes.len())?;
                self.cross(&mut lanes, id)?;
            }
            let Some(store) = writer(&lanes) else {
                continue;
            };
            if self.defs.definition(store)?.ty != register.ty() {
                continue;
            }
            roots.push(model.resolve(store));
            candidates.push((versions, load, incoming, store));
        }
        // Do not spend the original memory proof's work allowance on a
        // second projection. The first reduction prunes the other update.
        let mut scratch = Vec::new();
        let pair_model = (candidates.is_empty()
            && *pair_budget >= 2 * MAX_WORK
            && region.incoming.len() == 1
            && header != self.graph.entry)
            .then(|| model.for_slice(&mut scratch));
        let (simplification, relations) =
            model.simplify(&roots, budget.saturating_sub(MAX_WORK + 1).min(MAX_WORK));
        charge(budget, simplification.work)?;
        let next = model.resolve(driver);
        let next_register = model.term(next, self);
        let low_zero_bits =
            (next_register.known.known & !next_register.known.value).trailing_ones() as u8;
        let mut limit = None;
        charge(budget, MAX_WORK)?;
        let width = register.ty().bits();
        let algebraic_progress_bits = relations.progress(parameter, next, register.ty());
        let mut progress_bits = low_zero_bits.max(algebraic_progress_bits);
        if progress_bits < width {
            match model.progress(parameter, next) {
                Ok(bits) => progress_bits = progress_bits.max(bits),
                Err(why) => limit = Some(why),
            }
        }
        let mut words = Vec::new();
        for (versions, load, incoming, store) in candidates {
            let updated = model.resolve(store);
            let is_mirror = Some(load) == mirror;
            let algebraic_sum_bits = if is_mirror {
                0
            } else {
                relations.sum_bits([parameter, load], [next, updated], register.ty())
            };
            let mut sum_low_bits = algebraic_sum_bits;
            let sum_check = if is_mirror {
                SumCheck::Mirror
            } else if sum_low_bits == width {
                SumCheck::Proved
            } else if limit.is_some() {
                SumCheck::SkippedAfterLimit
            } else {
                match model.sum(parameter, load, next, updated) {
                    // A counterexample in an over-approximation may be
                    // infeasible. It cannot establish program inequality.
                    Ok(bits) => {
                        sum_low_bits = sum_low_bits.max(bits);
                        if bits == width {
                            SumCheck::Proved
                        } else {
                            SumCheck::Inconclusive
                        }
                    }
                    Err(why) => {
                        limit = Some(why);
                        SumCheck::Limited
                    }
                }
            };
            charge(budget, 64 * incoming.len())?;
            let seed = self.seed(region, register, incoming.clone());
            let exit_value = (sum_check == SumCheck::Proved).then(|| {
                let mut x = format!("first.{register}");
                let mut y = format!("first.word({})", versions[0]);
                if let Some((v, d)) = seed
                    && let Op::Store { source, .. } = d.op
                {
                    if let Some(name) = self.seed_name(v) {
                        x = name;
                    }
                    if let Some(name) = self.seed_name(source) {
                        y = name;
                    }
                }
                format!("u64({y} + {x})")
            });
            words.push(Word {
                load,
                load_rva: self.defs.definition(load)?.rva,
                entry_rsp_offset: self.stack_offset(&versions),
                versions,
                initial_store_rva: seed.map(|(_, d)| d.rva),
                store,
                store_rva: self.defs.definition(store)?.rva,
                next: model.term(updated, self),
                is_mirror,
                carry_add: sum_check == SumCheck::Proved
                    && progress_bits == width
                    && model.carry_add(parameter, load, next, updated),
                sum_check,
                sum_low_bits,
                algebraic_sum_bits,
                exit_value,
                returned_by_rax_at: self.returns_word(exit_edge, &incoming),
            });
        }
        let mut proof_work = model.logic.mgr.work;
        *budget += MAX_WORK - proof_work;
        if limit.is_some() && *budget >= MAX_WORK {
            let extra = model.retry_low_bits(parameter, next, &mut progress_bits, &mut words);
            proof_work += extra;
            *budget -= extra;
        }
        let register_pair = pair_model.and_then(|mut alt| {
            let incoming = self.graph.edges[region.incoming[0]];
            if incoming.boundary == Some(Boundary::UnknownCall) || incoming.to != header {
                return None;
            }
            let leaves = model.leaves(next);
            let mut others = self.f.blocks[&header].params.iter().filter(|&(loc, id)| {
                *loc != register && Location::GPRS.contains(loc) && leaves.contains(id)
            });
            let (&other, &v) = others.next()?;
            if others.next().is_some() || !leaves.contains(&parameter) {
                return None;
            }
            let update = self.graph.edges[back_edge].arguments(self.f)[&other];
            if alt.resolve(update) == v {
                return None;
            }
            *pair_budget -= 2 * MAX_WORK;
            let (stats, eq) = alt.simplify(&[alt.resolve(driver), alt.resolve(update)], MAX_WORK);
            let (a, b) = (alt.resolve(driver), alt.resolve(update));
            let mut bits = eq.sum_bits([parameter, v], [a, b], register.ty());
            let mut limited = stats.budget_cut;
            if bits < width {
                match alt.sum(parameter, v, a, b) {
                    Ok(n) => bits = bits.max(n),
                    Err(_) => limited = true,
                }
            }
            let seed = incoming.arguments(self.f);
            let exit_value = (bits == width).then(|| {
                let name = |loc| {
                    self.seed_name(seed[&loc])
                        .unwrap_or_else(|| format!("first.{loc}"))
                };
                format!("u{width}({} + {})", name(other), name(register))
            });
            let (expressions, omitted_expressions) = alt.expressions(&[a, b], self);
            Some(RegisterPair {
                entry_offset: None,
                first_visit: None,
                expressions,
                omitted_expressions,
                grounded: exit_value.is_some()
                    && [other, register]
                        .iter()
                        .all(|k| self.seed_name(seed[k]).is_some()),
                other,
                parameter: v,
                next: alt.term(b, self),
                conserved_bits: bits,
                exit_value,
                limited,
            })
        });
        let (expressions, omitted_expressions) = model.expressions(&roots, self);
        Some(Visit {
            header,
            branch: self.f.blocks[&header].exit_rva,
            initial_edges: region.incoming.clone(),
            exit_edge,
            back_edge,
            register,
            exit_when: format!("{register} == 0"),
            width,
            parameter,
            mirror,
            next_register,
            low_zero_bits,
            progress_bits,
            algebraic_progress_bits,
            words,
            register_pair,
            proof_work,
            simplification,
            expressions,
            omitted_expressions,
            limit,
            shift_bound: (progress_bits == width).then_some(width),
        })
    }
}

#[derive(Serialize, Default)]
pub(crate) struct Report {
    pub visits: Vec<Visit>,
    composition: compose::Composition,
    #[serde(skip)]
    pub(in crate::ir) stack: stack::Origins,
    pub(in crate::ir) evolution: evolution::Report,
    pub skipped: usize,
    pub limited: bool,
}

/// Counts apply on the unique incoming route of the composed first visit.
/// A positive alignment guard is an explicit hypothesis, never a PE fact.
pub(in crate::ir) struct TripRule {
    pub header: u32,
    pub entry_edge: usize,
    pub zero_low_image_bits: u8,
    pub bounds: [u8; 2],
    pub excluded: u128,
}

/// An exit expression applies only on its own edge. Its text can be
/// available even when no entry-relative address has been proved.
pub(in crate::ir) struct ExitSum<'a> {
    pub text: &'a str,
    pub offset: Option<(Location, u64)>,
}

impl Report {
    pub(in crate::ir) fn exit_sums(
        &self,
        f: &Function,
        control: &Control,
    ) -> BTreeMap<Value, ExitSum<'_>> {
        let mut sums = BTreeMap::new();
        for v in &self.visits {
            let edge = control.edges[v.exit_edge];
            if edge.to == control.entry || control.incoming[&edge.to] != [v.exit_edge] {
                continue;
            }
            let block = &f.blocks[&edge.to];
            if let Some(pair) = &v.register_pair
                && let Some(text) = pair.exit_value.as_deref()
                && pair.grounded
                && let Some(&id) = block.params.get(&pair.other)
                && matches!(f.blocks[&v.header].exit, Exit::Branch { .. })
                && edge.arguments(f).get(&pair.other) == Some(&pair.parameter)
            {
                sums.insert(
                    id,
                    ExitSum {
                        text,
                        offset: pair.entry_offset,
                    },
                );
            }
            // A first-entry equation cannot stand for a later invocation.
            if control.loops.len() == 1 && v.initial_edges.len() == 1 {
                for (header, id, text, offset) in self.sum_loads() {
                    if header == v.header && block.definitions.iter().any(|d| d.value == id) {
                        sums.insert(
                            id,
                            ExitSum {
                                text,
                                offset: Some(offset),
                            },
                        );
                    }
                }
            }
        }
        sums
    }
}

pub(crate) fn analyze(copies: &Copies<'_>, facts: &Facts, offsets: &HashMap<Value, i64>) -> Report {
    let (f, graph, memory) = copies.inputs();
    let mut report = Report::default();
    if graph.loops.is_empty() {
        return report;
    }
    let mut ix = Index {
        f,
        graph,
        memory,
        defs: copies.fork(),
        facts,
    };
    let mut slots = vec![(Type::I1, Bits::default()); f.value_count()];
    let mut budget = 4_000_000usize;
    let mut pair_budget = 8 * MAX_WORK;
    for region in &graph.loops {
        if budget <= MAX_WORK {
            report.limited = true;
            break;
        }
        slots.truncate(f.value_count());
        if let Some(v) = ix.visit(region, &mut slots, &mut budget, &mut pair_budget) {
            report.limited |= v.limit.is_some() || v.simplification.budget_cut;
            report.visits.push(v);
        }
        report.limited |= budget == 0;
    }
    report.skipped = graph.loops.len() - report.visits.len();
    report.composition =
        compose::analyze(&ix, &report.visits, &mut slots, offsets, &mut report.stack);
    seeds::attach(&mut ix, &mut report, &mut slots);
    report.evolution = evolution::analyze(&ix, &mut slots);
    report.limited |= report.evolution.limited;
    report
}
