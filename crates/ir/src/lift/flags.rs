//! Architectural flag dependencies of an unoptimized root. Recording reads
//! must never create additional block inputs or cross an SSA namespace.
use super::{Bindings, Builder, Exit, Function, Location, Op, Value};
use serde::Serialize;
use std::collections::{BTreeMap, VecDeque};

/// Flags absent from writes retain their incoming version. Written values
/// refer to typed definitions, including Undefined and count-dependent Select.
#[derive(Debug, Default, Serialize)]
pub struct FlagEffect {
    pub reads: Bindings,
    pub writes: Bindings,
    pub effects: BTreeMap<Location, FlagWrite>,
}

/// What the instruction does to a flag, independent of whether a particular
/// input was supplied. A conditional result can itself select an undefined bit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum FlagWrite {
    Clear,
    Set,
    Undefined,
    Computed,
    Conditional {
        condition: Value,
        yes: Value,
        no: Value,
    },
}

/// The source of a flag parameter across the root's incoming edges.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FlagOrigin {
    Entry(Value),
    Definition(Value),
    Call { site: u32 },
    UnknownCall { site: u32 },
    Mixed,
}

#[derive(Debug, Default, Serialize)]
pub struct FlagFlow {
    /// Rejected leaf probes for oversized analysis roots, keyed by target RVA.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub leaf_limits: BTreeMap<u32, String>,
    /// Instruction RVA to actual reads and writes. Flag-neutral sites are absent.
    pub sites: BTreeMap<u32, FlagEffect>,
    /// Block parameter to unique reaching source, or Mixed on disagreement.
    pub origins: BTreeMap<Value, FlagOrigin>,
    #[serde(skip)]
    branches: BTreeMap<u32, Bindings>,
}

impl FlagFlow {
    pub fn read(&self, site: u32, flag: Location) -> Option<Value> {
        self.sites.get(&site)?.reads.get(&flag).copied()
    }

    pub(in crate::ir) fn branch(&self, site: u32) -> super::BranchFlags {
        super::BranchFlags {
            site,
            reads: self
                .sites
                .get(&site)
                .map(|s| s.reads.clone())
                .unwrap_or_default(),
            available: self.branches.get(&site).cloned().unwrap_or_default(),
        }
    }

    // Worklist over parameter-to-parameter edges. Each parameter can
    // transition at most twice (unseen -> one source -> mixed). A cycle
    // that passes a flag through needs no loop bound or path enumeration.
    pub(super) fn link(&mut self, f: &Function) {
        let calls = crate::ir::flow::calls::summarize(f);
        let mut uses = BTreeMap::<Value, Vec<Value>>::new();
        let mut work = VecDeque::new();
        for (&at, b) in &f.blocks {
            if at == f.range.begin_rva {
                for flag in Location::FLAGS {
                    if let Some(&id) = b.params.get(&flag) {
                        work.push_back((id, FlagOrigin::Entry(id)));
                    }
                }
            }
            for edge in b.exit.edges(None) {
                for flag in Location::FLAGS {
                    let Some(&arg) = edge.arguments.get(&flag) else {
                        continue;
                    };
                    let param = f.blocks[&edge.rva].params[&flag];
                    let source = match &b.exit {
                        Exit::UnknownTarget { site } if site.frontier.transfer.is_call() => {
                            FlagOrigin::UnknownCall { site: b.exit_rva }
                        }
                        Exit::Call { .. } => {
                            // A returned flag may be the exact entry flag,
                            // including one saved and restored through a slot.
                            // Never treat a computed result as a caller ID.
                            let result = calls[&at].results.get(&flag);
                            if let Some(input) = result
                                .filter(|out| out.value == arg)
                                .and_then(|out| out.from_input)
                            {
                                if b.params.values().any(|&p| p == input) {
                                    uses.entry(input).or_default().push(param);
                                    continue;
                                }
                                FlagOrigin::Definition(input)
                            } else {
                                FlagOrigin::Call { site: b.exit_rva }
                            }
                        }
                        _ if b.params.get(&flag) == Some(&arg) => {
                            uses.entry(arg).or_default().push(param);
                            continue;
                        }
                        _ => FlagOrigin::Definition(arg),
                    };
                    work.push_back((param, source));
                }
            }
        }
        crate::ir::dataflow::propagate(
            work,
            |param, source| {
                let next = match self.origins.get(&param) {
                    Some(&prev) if prev == source || prev == FlagOrigin::Mixed => return None,
                    Some(_) => FlagOrigin::Mixed,
                    None => source,
                };
                self.origins.insert(param, next);
                Some(next)
            },
            |param| uses.get(&param).map_or(&[], Vec::as_slice),
        );
    }
}

#[derive(Default)]
pub(super) struct Recorder {
    pub flow: FlagFlow,
    first: Option<u32>,
    reads: Bindings,
}

impl Recorder {
    pub fn read(&mut self, loc: Location, id: Value, params: &Bindings) {
        // A flag computed and used inside one instruction (CMPXCHG) is
        // internal, not a dependency on the previous architectural flag.
        if let Some(first) = self.first
            && Location::FLAGS.contains(&loc)
            && (id.0 < first || params.get(&loc) == Some(&id))
        {
            self.reads.entry(loc).or_insert(id);
        }
    }
}

impl Builder {
    pub(super) fn begin_flags(&mut self) {
        if let Some(log) = &mut self.flags {
            log.first = Some(self.next);
        }
    }

    pub(super) fn finish_flags(&mut self, branch: bool) {
        let Some(log) = &mut self.flags else { return };
        let Some(first) = log.first.take() else {
            return;
        };
        let mut effect = FlagEffect {
            reads: std::mem::take(&mut log.reads),
            ..FlagEffect::default()
        };
        for flag in Location::FLAGS {
            let Some(&id) = self.state.get(&flag) else {
                continue;
            };
            if id.0 >= first && self.params.get(&flag) != Some(&id) {
                effect.writes.insert(flag, id);
                let op = self
                    .definitions
                    .iter()
                    .rev()
                    .take_while(|d| d.value.0 >= first)
                    .find(|d| d.value == id)
                    .map(|d| d.op);
                let effect_kind = match op {
                    Some(Op::Undefined) => FlagWrite::Undefined,
                    Some(Op::Constant { bits: 0 }) => FlagWrite::Clear,
                    Some(Op::Constant { .. }) => FlagWrite::Set,
                    Some(Op::Select { condition, yes, no }) => {
                        FlagWrite::Conditional { condition, yes, no }
                    }
                    _ => FlagWrite::Computed,
                };
                effect.effects.insert(flag, effect_kind);
            }
            if branch && flag != Location::Df {
                log.flow
                    .branches
                    .entry(self.rva)
                    .or_default()
                    .insert(flag, id);
            }
        }
        if !effect.reads.is_empty() || !effect.writes.is_empty() {
            log.flow.sites.insert(self.rva, effect);
        }
    }
}
