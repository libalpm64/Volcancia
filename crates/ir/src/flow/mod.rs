//! Edge-indexed root-frame data flow. Edge numbers distinguish two arms
//! even if their destination blocks happen to be identical. The indices and
//! SSA values in an analysis belong to one particular version of a function.
use super::{Bindings, Exit, Function, Location, Value};
use anyhow::Result;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

pub mod calls;
pub(in crate::ir) mod copies;
pub(super) mod demand;
#[path = "../value_facts/mod.rs"]
pub(in crate::ir) mod incoming;
mod loops;
mod memory;
#[path = "../paths/mod.rs"]
mod path;
pub(super) use path::PathFacts;
pub(in crate::ir) use path::iteration;
pub(in crate::ir) use path::local::BitRelations;
pub use path::{Basis, Check, Decision, PathProof, ProofLimit, Reasoning, Relation};
mod recurrence;
pub use incoming::states::{
    CounterInput, Cut as VisitCut, EarlyPruning, LoopCase, Refinements as VisitRefinements,
    Terminal as VisitTerminal, Transition as VisitTransition, Traversal, Visit, VisitGraph,
};
pub use loops::{Loop, LoopKind};
pub use memory::{ByteArm, ByteDef, BytePhi, MemorySsa, Stop};
pub use recurrence::{CountedExit, Evolution, MemoryRecurrence, MemoryUpdate, Recurrence, Update};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Guard {
    pub condition: Value,
    pub when: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Boundary {
    Call,
    UnknownCall,
}

#[derive(Debug, Clone, Copy, Serialize)]
pub struct Edge {
    pub from: u32,
    pub site: u32,
    pub arm: usize,
    pub to: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub guard: Option<Guard>,
    /// Nearest necessary decision on a single-predecessor chain. This
    /// does not assert that the edge is feasible or the guard sufficient.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub guarded_by: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub boundary: Option<Boundary>,
    pub back_edge: bool,
}

impl Edge {
    pub(in crate::ir) fn arguments(self, f: &Function) -> &Bindings {
        &f.blocks[&self.from]
            .exit
            .edges(None)
            .nth(self.arm)
            .unwrap()
            .arguments
    }
}

#[derive(Debug, Serialize)]
pub struct Join {
    pub parameters: Bindings,
    /// A loop at the function entry also has the external caller's state.
    pub external: bool,
    /// Keyed by edge index. An unverified call has no post-call bindings.
    pub arguments: BTreeMap<usize, Option<Bindings>>,
}

#[derive(Debug, Serialize)]
pub struct Control {
    /// Keyed by the calling block. Each direct call owns its expression terms.
    pub calls: calls::Calls,
    pub entry: u32,
    pub edges: Vec<Edge>,
    pub joins: BTreeMap<u32, Join>,
    pub loops: Vec<Loop>,
    pub nesting_limited: bool,
    #[serde(skip)]
    pub(crate) incoming: BTreeMap<u32, Vec<usize>>,
    #[serde(skip)]
    pub(super) outgoing: BTreeMap<u32, Vec<usize>>,
}

impl Control {
    pub(crate) fn edges_only(f: &Function) -> Self {
        Self::with_calls(f, calls::summarize(f))
    }

    pub(in crate::ir) fn with_calls(f: &Function, calls: calls::Calls) -> Self {
        let entry = f.range.begin_rva;
        let mut graph = Self {
            calls,
            entry,
            edges: vec![],
            incoming: f.blocks.keys().map(|&at| (at, vec![])).collect(),
            outgoing: f.blocks.keys().map(|&at| (at, vec![])).collect(),
            joins: BTreeMap::new(),
            loops: vec![],
            nesting_limited: false,
        };
        for (&from, b) in &f.blocks {
            for (arm, t) in b.exit.edges(None).enumerate() {
                let (guard, boundary) = match &b.exit {
                    Exit::Branch { condition, .. } => (
                        Some(Guard {
                            condition: *condition,
                            when: arm == 0,
                        }),
                        None,
                    ),
                    Exit::UnknownTarget { .. }
                        if matches!(
                            b.call_effect(),
                            Some(super::MemoryEffect::OpaqueCall { .. })
                        ) =>
                    {
                        (None, Some(Boundary::UnknownCall))
                    }
                    // Only the local (false) arm of a conditional frontier
                    // has a successor. Its true arm ends at the boundary.
                    Exit::UnknownTarget { site } => (
                        site.condition.map(|condition| Guard {
                            condition,
                            when: false,
                        }),
                        None,
                    ),
                    Exit::Call { .. } => (None, Some(Boundary::Call)),
                    _ => (None, None),
                };
                let id = graph.edges.len();
                graph.incoming.get_mut(&t.rva).unwrap().push(id);
                graph.outgoing.get_mut(&from).unwrap().push(id);
                graph.edges.push(Edge {
                    from,
                    site: b.exit_rva,
                    arm,
                    to: t.rva,
                    guard,
                    boundary,
                    guarded_by: guard.map(|_| id),
                    back_edge: false,
                });
            }
        }
        graph
    }

    fn complete(&mut self, f: &Function, memory: &MemorySsa) {
        let graph = self;
        let entry = graph.entry;
        for (&at, ids) in &graph.incoming {
            if ids.len() + usize::from(at == entry) < 2 {
                continue;
            }
            let arguments = ids
                .iter()
                .map(|&i| {
                    let e = graph.edges[i];
                    (
                        i,
                        (e.boundary != Some(Boundary::UnknownCall)).then(|| e.arguments(f).clone()),
                    )
                })
                .collect();
            graph.joins.insert(
                at,
                Join {
                    external: at == entry,
                    parameters: f.blocks[&at].params.clone(),
                    arguments,
                },
            );
        }
        graph.regions(f, memory);
        // Propagate guards only along unique continuations. Never carry a
        // decision from a previous iteration or through an opaque call.
        let mut queue: Vec<_> = graph
            .edges
            .iter()
            .enumerate()
            .filter_map(|(id, e)| e.guard.map(|_| id))
            .collect();
        while let Some(id) = queue.pop() {
            let edge = graph.edges[id];
            if edge.to == entry || edge.back_edge || graph.incoming[&edge.to].len() != 1 {
                continue;
            }
            let returns = graph.calls.get(&edge.to).is_some_and(|s| s.summarized());
            for &next in &graph.outgoing[&edge.to] {
                let child = &mut graph.edges[next];
                if child.guarded_by.is_none() && (child.boundary.is_none() || returns) {
                    child.guarded_by = edge.guarded_by;
                    queue.push(next);
                }
            }
        }
    }

    pub fn innermost(&self, at: u32) -> Option<&Loop> {
        self.loops.iter().rev().find(|l| l.blocks.contains(&at))
    }
}

#[derive(Debug, Serialize)]
pub struct Analysis {
    pub control: Control,
    pub memory: MemorySsa,
}

impl Analysis {
    pub(super) fn build(f: &Function) -> (Self, super::optimize::memory_flow::Evidence) {
        let mut control = Control::edges_only(f);
        let (ev, memory) = super::optimize::memory_flow::with_memory(f, &mut control);
        control.complete(f, &memory);
        // Conditional return evidence must not change strict writer proofs.
        calls::extend(f, &mut control.calls);
        (Self { control, memory }, ev)
    }
}

impl Function {
    /// Separate visits by known register bits and memory SSA bytes.
    /// An unresolved call or jump ends its path. No target is resolved.
    pub fn visit_states(&self) -> Result<VisitGraph> {
        self.verify()?;
        let (flow, ev) = Analysis::build(self);
        let facts = incoming::Facts::build(
            &copies::Copies::new(self, &flow.control, &flow.memory),
            &ev.slots,
        );
        Ok(incoming::states::analyze(
            self,
            &flow.control,
            &flow.memory,
            &facts,
            &BTreeMap::new(),
            &facts.iterations,
        ))
    }

    /// Analyze the verified root and summarize its expanded direct calls.
    /// Nested expressions have site-local IDs. Edges use the root namespace.
    pub fn flow(&self) -> Result<Analysis> {
        self.verify()?;
        Ok(Analysis::build(self).0)
    }
}
