//! Facts for one acyclic occurrence. Ordinary known bits never depend on
//! a path assumption. The optional symbolic layer can only strengthen them
//! under earlier guards. An open path is not a reachability proof.
mod bdd;
#[path = "../iteration/mod.rs"]
pub(in crate::ir) mod iteration;
pub(in crate::ir) mod local;
mod order;
mod predicate;
mod word;

use super::{
    Bindings, Function, Location, Value,
    calls::{CallSummary, Expression},
};
use crate::ir::{Bits, ByteSources, Definition, Op, Type, eval};
pub use bdd::Limit as ProofLimit;
use bdd::{Checked, TRUE};
use serde::Serialize;
use std::collections::HashMap;
use word::{Circuit, Expr, MAX_EXPRESSIONS};

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Basis {
    KnownBits,
    Identity,
    PriorConditions,
    Assumption,
    Limited,
    AfterContradiction,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Decision {
    Branch,
    CallReturn,
}

#[derive(Debug, Serialize)]
pub struct Check {
    pub site: u32,
    pub kind: Decision,
    pub expected: bool,
    pub known_condition: Option<bool>,
    pub basis: Basis,
}

#[derive(Debug, Serialize)]
pub struct Reasoning {
    pub checks: Vec<Check>,
    pub contradicted_at: Option<u32>,
    pub specialized_selects: usize,
    pub extra_known_bits: u64,
    pub nodes: usize,
    pub work: usize,
    pub opaque_operations: usize,
    pub limit: Option<ProofLimit>,
}

pub(in crate::ir) struct PathFacts {
    slots: Vec<(Type, Bits)>,
    present: Vec<bool>,
    local_terms: usize,
    logic: Circuit,
    context: bdd::Context,
    // A select may feed a later guard. Never use that guard to simplify
    // the very expression used to explain it.
    prefix: HashMap<Value, bdd::Context>,
    checks: Vec<Check>,
    pub contradicted_at: Option<u32>,
    specialized: usize,
    extra: u64,
}

impl PathFacts {
    pub fn new(f: &Function) -> Self {
        Self {
            slots: vec![(Type::I1, Bits::default()); f.value_count()],
            present: vec![false; f.value_count()],
            logic: Circuit::default(),
            local_terms: 0,
            context: bdd::Context::default(),
            prefix: HashMap::new(),
            checks: vec![],
            contradicted_at: None,
            specialized: 0,
            extra: 0,
        }
    }

    pub fn finish(self) -> Reasoning {
        Reasoning {
            checks: self.checks,
            contradicted_at: self.contradicted_at,
            specialized_selects: self.specialized,
            extra_known_bits: self.extra,
            nodes: self.logic.mgr.len(),
            work: self.logic.mgr.work,
            opaque_operations: self.logic.opaque,
            limit: self.logic.limit,
        }
    }

    pub fn bind(&mut self, param: Value, loc: Location, incoming: Option<&Bindings>) {
        let bits = if let Some(args) = incoming {
            let v = args[&loc];
            self.logic.record(param, Expr::Alias(v));
            self.slots[v.0 as usize].1
        } else {
            Bits::default()
        };
        self.slots[param.0 as usize] = (loc.ty(), bits);
        self.present[param.0 as usize] = true;
    }

    fn assume(&mut self, condition: Value, expected: bool) -> Checked<(Option<bool>, Basis)> {
        let bit = self.logic.word(condition, &self.slots)?[0];
        if let Some(known) = self.context.require(&mut self.logic.mgr, bit, expected)? {
            let basis = if bit <= TRUE {
                Basis::Identity
            } else {
                Basis::PriorConditions
            };
            return Ok((Some(known), basis));
        }
        Ok((None, Basis::Assumption))
    }

    fn require(
        &mut self,
        site: u32,
        kind: Decision,
        condition: Option<Value>,
        base: Bits,
        expected: bool,
    ) -> Option<bool> {
        let (known, basis) = if self.contradicted_at.is_some() {
            (None, Basis::AfterContradiction)
        } else if let Some(bit) = base.concrete(Type::I1) {
            (Some(bit != 0), Basis::KnownBits)
        } else if let Some(v) = condition {
            self.assume(v, expected).unwrap_or_else(|e| {
                self.logic.limit = Some(e);
                (None, Basis::Limited)
            })
        } else {
            (None, Basis::Limited)
        };
        if known.is_some_and(|bit| bit != expected) {
            self.contradicted_at = Some(site);
        }
        self.checks.push(Check {
            site,
            kind,
            expected,
            known_condition: known,
            basis,
        });
        known
    }

    pub fn branch(&mut self, site: u32, v: Value, expected: bool) -> Option<bool> {
        self.require(
            site,
            Decision::Branch,
            Some(v),
            self.slots[v.0 as usize].1,
            expected,
        )
    }

    pub fn call(&mut self, summary: &CallSummary) -> Option<bool> {
        let terms = summary.transfer_terms(&mut self.slots);
        for result in summary.results.values() {
            self.present[result.value.0 as usize] = true;
        }
        let guard = summary
            .return_guard
            .filter(|_| !summary.summarized() || !summary.cycles.is_empty());
        let offset = self.slots.len();
        if self.local_terms + terms.len() > MAX_EXPRESSIONS
            || offset + terms.len() > u32::MAX as usize
        {
            self.logic.limit.get_or_insert(ProofLimit::Expressions);
        }
        if self.logic.limit.is_some() || self.contradicted_at.is_some() {
            return guard.and_then(|v| {
                self.require(
                    summary.site,
                    Decision::CallReturn,
                    None,
                    terms[v.0 as usize].1,
                    true,
                )
            });
        }
        // Each invocation has its own local value namespace. Only explicit
        // input bindings and proved incoming stores refer back to the caller.
        let local = |v: Value| Value(offset as u32 + v.0);
        if guard.is_some() {
            order::order_call(
                &mut self.logic.order,
                summary,
                &terms,
                offset,
                self.local_terms,
            );
        }
        self.local_terms += terms.len();
        self.slots.extend(terms);
        for (i, term) in summary.terms.iter().enumerate() {
            let id = Value((offset + i) as u32);
            let expr = match term.source {
                Expression::Input { value }
                | Expression::Read {
                    caller_store: Some(value),
                    ..
                } if self.present[value.0 as usize] => Expr::Alias(value),
                Expression::Copy { term } => Expr::Alias(local(term)),
                Expression::Apply { mut operation } => {
                    operation.operands(|v| *v = local(*v));
                    Expr::Operation(operation)
                }
                // A merge is a union, not an equality between alternatives.
                _ => continue,
            };
            self.logic.record(id, expr);
        }
        for result in summary.results.values() {
            if let Some(v) = result.term {
                self.logic.record(result.value, Expr::Alias(local(v)));
            }
        }
        guard.and_then(|v| {
            let id = local(v);
            self.require(
                summary.site,
                Decision::CallReturn,
                Some(id),
                self.slots[id.0 as usize].1,
                true,
            )
        })
    }

    pub fn apply(&mut self, d: &Definition, lanes: &ByteSources) {
        let (bits, expr) = match d.op {
            Op::Store { source, .. } => (self.slots[source.0 as usize].1, Expr::Alias(source)),
            Op::Load { .. } => {
                let mut bits = Bits::default();
                for (i, &source) in lanes.iter().enumerate() {
                    if let Some((store, offset)) = source {
                        let prior = self.slots[store.0 as usize].1;
                        bits.merge_lane(i, prior.byte(offset));
                    }
                }
                (bits, Expr::Bytes(lanes.clone()))
            }
            _ => (eval::eval(d, &self.slots), Expr::Operation(d.op)),
        };
        self.slots[d.value.0 as usize] = (d.ty, bits);
        self.present[d.value.0 as usize] = true;
        self.logic.record(d.value, expr);
        if matches!(d.op, Op::Select { .. }) && self.logic.limit.is_none() {
            self.prefix.insert(d.value, self.context.clone());
        }
    }

    pub fn operand(&self, id: Value) -> (Type, Bits) {
        self.slots[id.0 as usize]
    }

    pub fn choice(&mut self, id: Value, condition: Value) -> Option<bool> {
        if self.contradicted_at.is_some() {
            return None;
        }
        if let Some(bit) = self.slots[condition.0 as usize].1.concrete(Type::I1) {
            return Some(bit != 0);
        }
        let prefix = self.prefix.get(&id)?;
        let result = self
            .logic
            .word(condition, &self.slots)
            .and_then(|word| prefix.forced(&mut self.logic.mgr, word[0]));
        match result {
            Ok(Some(b)) => {
                self.specialized += 1;
                Some(b)
            }
            Ok(None) => None,
            Err(e) => {
                self.logic.limit = Some(e);
                None
            }
        }
    }

    fn refine(&mut self, value: Value, offset: u8, width: u8, mut bits: Bits) -> Checked<Bits> {
        let word = self.logic.word(value, &self.slots)?;
        for (i, &bit) in word
            .iter()
            .skip(offset as usize)
            .take(width as usize)
            .enumerate()
        {
            if bits.known >> i & 1 == 0
                && let Some(fixed) = self.context.forced(&mut self.logic.mgr, bit)?
            {
                bits.known |= 1 << i;
                bits.value |= u64::from(fixed) << i;
            }
        }
        Ok(bits)
    }

    pub fn project(&mut self, value: Value, offset: u8, width: u8) -> Bits {
        if self.contradicted_at.is_some() {
            return Bits::default();
        }
        let bits = self.slots[value.0 as usize].1;
        let mask = u64::MAX >> (64 - width);
        let base = Bits {
            value: (bits.value >> offset) & mask,
            known: (bits.known >> offset) & mask,
        };
        if base.known == mask || self.logic.limit.is_some() {
            return base;
        }
        match self.refine(value, offset, width, base) {
            Ok(proved) => {
                self.extra = proved.known & !base.known;
                proved
            }
            Err(e) => {
                self.logic.limit = Some(e);
                base
            }
        }
    }
}

/// A universal comparison over the selected path. Unknown also covers an
/// inconsistent path, an incomplete query, or a relation that varies by input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Relation {
    Equal,
    Different,
    Unknown,
}

#[derive(Debug, Serialize)]
pub struct PathProof {
    pub known_bits: Bits,
    pub relation: Option<Relation>,
    pub reasoning: Reasoning,
}

impl PathFacts {
    fn compare(&mut self, a: Value, b: Value) -> Checked<Relation> {
        if self.contradicted_at.is_some() {
            return Ok(Relation::Unknown);
        }
        let lhs = self.logic.word(a, &self.slots)?;
        let rhs = self.logic.word(b, &self.slots)?;
        let m = &mut self.logic.mgr;
        let different = word::equal(m, &lhs, &rhs)? ^ 1;
        Ok(match self.context.forced(m, different)? {
            Some(false) => Relation::Equal,
            Some(true) => Relation::Different,
            None => Relation::Unknown,
        })
    }
}

impl Function {
    /// Prove bits of a root-frame SSA value and optionally compare it to
    /// another value at the end of an entry path. Indices refer to this
    /// function's flow().control.edges, in execution order. An empty path
    /// selects the entry block. Crossing a modeled call requires its normal
    /// return. Neither a fault-free execution nor a return is guaranteed.
    pub fn prove_path(
        &self,
        edges: &[usize],
        value: Value,
        compare: Option<Value>,
    ) -> anyhow::Result<PathProof> {
        use anyhow::{Context, ensure};
        use std::collections::BTreeSet;
        ensure!(edges.len() <= 256, "path exceeds 256 edges");
        let analysis = self.flow()?;
        let control = &analysis.control;
        let mut at = control.entry;
        let mut incoming = None;
        let mut seen = BTreeSet::new();
        let mut facts = PathFacts::new(self);
        for i in 0..=edges.len() {
            ensure!(seen.insert(at), "path repeats block {at:#x}");
            let block = &self.blocks[&at];
            for (&loc, &v) in &block.params {
                facts.bind(v, loc, incoming);
            }
            for d in &block.definitions {
                let lanes = if matches!(d.op, Op::Load { .. }) {
                    let bytes = analysis
                        .memory
                        .on_path(d.value, &edges[..i])
                        .context("missing memory version")?;
                    ensure!(
                        bytes
                            .iter()
                            .flatten()
                            .all(|(v, _)| facts.present[v.0 as usize]),
                        "writer outside path"
                    );
                    bytes
                } else {
                    vec![]
                };
                facts.apply(d, &lanes);
            }
            let Some(&id) = edges.get(i) else { break };
            let edge = *control.edges.get(id).context("invalid path edge")?;
            ensure!(edge.from == at, "edge {id} does not leave {at:#x}");
            match edge.boundary {
                Some(super::Boundary::UnknownCall) => {
                    anyhow::bail!("unverified call at {:#x}", edge.site)
                }
                Some(super::Boundary::Call) => {
                    let call = &control.calls[&at];
                    ensure!(
                        call.has_return_model(),
                        "unmodeled call at {:#x}",
                        edge.site
                    );
                    facts.call(call);
                }
                None => {}
            }
            if let Some(g) = edge.guard {
                facts.branch(edge.site, g.condition, g.when);
            }
            incoming = Some(edge.arguments(self));
            at = edge.to;
        }
        for v in std::iter::once(value).chain(compare) {
            ensure!(
                facts.present.get(v.0 as usize) == Some(&true),
                "value {} is outside this path",
                v.0
            );
        }
        let ty = facts.slots[value.0 as usize].0;
        if let Some(v) = compare {
            ensure!(
                facts.slots[v.0 as usize].0 == ty,
                "comparison width mismatch"
            );
        }
        let known_bits = facts.project(value, 0, ty.bits());
        let relation = compare.map(|v| {
            facts.compare(value, v).unwrap_or_else(|e| {
                facts.logic.limit = Some(e);
                Relation::Unknown
            })
        });
        Ok(PathProof {
            known_bits,
            relation,
            reasoning: facts.finish(),
        })
    }
}
