//! Summaries for cyclic frames and analysis-only projections for incomplete
//! callees. An unresolved CALL never has a successor here.
//! Work from inner frames out so even a nested stop cuts the right edge.
use super::*;
use crate::ir::{FindingKind, FrontierKind, Transfer, flow::Control};

#[derive(Debug, Serialize)]
#[serde(tag = "reason", rename_all = "snake_case")]
pub enum StopReason {
    Frontier {
        kind: FrontierKind,
        transfer: Transfer,
    },
    Finding {
        kind: FindingKind,
    },
}

#[derive(Debug, Serialize)]
pub struct CallStop {
    pub site: u32,
    pub call_path: Vec<u32>,
    pub guard: Option<Value>,
    #[serde(flatten)]
    pub reason: StopReason,
}

#[derive(Debug, Serialize)]
pub struct Cycle {
    pub call_path: Vec<u32>,
    pub blocks: Vec<u32>,
    /// Same incoming term on every external edge AND a pass-through on
    /// every internal one. Omitted locations may vary between iterations.
    pub invariant: Bindings,
    pub memory_cut: bool,
}

pub(super) enum Group {
    Block(u32),
    Cycle(BTreeSet<u32>),
}

pub(super) struct Schedule {
    pub groups: Vec<Group>,
    pub children: BTreeMap<u32, Schedule>,
    returns: bool,
    pub demand: Option<Vec<bool>>,
}

impl Schedule {
    // Keep the ordinary pass cheap. It requires every block to be acyclic
    // and every exit to be fully modeled, even on a divergent branch.
    pub fn closed(f: &Function) -> Checked<Self> {
        let mut degree: BTreeMap<_, usize> = f.blocks.keys().map(|&at| (at, 0)).collect();
        for b in f.blocks.values() {
            match &b.exit {
                Exit::UnknownTarget { .. } => return Err(CallStatus::Frontier),
                Exit::Finding { .. } => return Err(CallStatus::Finding),
                _ => {}
            }
            for t in b.exit.edges(None) {
                *degree.get_mut(&t.rva).unwrap() += 1;
            }
        }
        let entry = f.range.begin_rva;
        if degree[&entry] != 0 {
            return Err(CallStatus::Cyclic);
        }
        let mut queue = VecDeque::from([entry]);
        let mut groups = Vec::with_capacity(f.blocks.len());
        while let Some(at) = queue.pop_front() {
            groups.push(Group::Block(at));
            for t in f.blocks[&at].exit.edges(None) {
                let n = degree.get_mut(&t.rva).unwrap();
                *n -= 1;
                if *n == 0 {
                    queue.push_back(t.rva);
                }
            }
        }
        if groups.len() != f.blocks.len() {
            return Err(CallStatus::Cyclic);
        }
        Ok(Self {
            groups,
            children: BTreeMap::new(),
            returns: true,
            demand: None,
        })
    }

    fn project(f: &Function, work: &mut usize) -> Checked<Self> {
        *work = work
            .checked_sub(f.blocks.len() + f.value_count())
            .ok_or(CallStatus::WorkLimit)?;
        // No recursive call analysis inside the temporary CFG.
        let mut g = Control::with_calls(f, Calls::new());
        let mut live = BTreeSet::new();
        let mut pending = vec![g.entry];
        let mut returns = false;
        let mut children = BTreeMap::new();
        while let Some(at) = pending.pop() {
            if !live.insert(at) {
                continue;
            }
            let cut = match &f.blocks[&at].exit {
                Exit::Call { site } => {
                    let child = Self::project(&site.callee, work)?;
                    let cut = !child.returns;
                    children.insert(at, child);
                    cut
                }
                Exit::UnknownTarget { site } => site.condition.is_none(),
                Exit::Return { .. } => {
                    returns = true;
                    false
                }
                _ => false,
            };
            if cut {
                for id in g.outgoing.get_mut(&at).unwrap().drain(..) {
                    g.incoming
                        .get_mut(&g.edges[id].to)
                        .unwrap()
                        .retain(|&i| i != id);
                }
            } else {
                pending.extend(g.outgoing[&at].iter().map(|&i| g.edges[i].to));
            }
        }
        let groups = g
            .components(&live, true)
            .into_iter()
            .map(|blocks| {
                let first = *blocks.first().unwrap();
                if blocks.len() == 1 && !g.outgoing[&first].iter().any(|&i| g.edges[i].to == first)
                {
                    Group::Block(first)
                } else {
                    Group::Cycle(blocks)
                }
            })
            .collect();
        Ok(Self {
            groups,
            children,
            returns,
            demand: Some(f.demanded_values(f.value_count(), Some(&live))),
        })
    }
}

impl Builder<'_> {
    pub(super) fn condition(
        &mut self,
        site: u32,
        outer: Option<Value>,
        mut bit: Value,
        when: bool,
    ) -> Checked<Value> {
        if !when {
            bit = self.apply(site, Type::I1, Op::Not { source: bit })?;
        }
        if let Some(lhs) = outer {
            bit = self.apply(site, Type::I1, Op::binary(Binary::And, lhs, bit))?;
        }
        Ok(bit)
    }

    pub(super) fn stop(
        &mut self,
        site: u32,
        guard: Option<Value>,
        reason: StopReason,
    ) -> Checked<()> {
        self.charge(1 + self.path.len())?;
        self.summary.stops.push(CallStop {
            site,
            call_path: self.path.clone(),
            guard,
            reason,
        });
        Ok(())
    }

    // Collapse an SCC once. Every internal edge must carry the very same
    // symbolic input to keep a location. Terms for everything else are fresh
    // per block. Never substitute a first-iteration value for the fixed point.
    pub(super) fn cycle_inputs(
        &mut self,
        f: &Function,
        blocks: &BTreeSet<u32>,
        incoming: &mut BTreeMap<u32, State>,
        needed: impl Fn(Value) -> bool,
    ) -> Checked<()> {
        let mut entries = blocks.iter().filter_map(|at| incoming.get(at));
        let first = entries
            .next()
            .expect("reachable component has an external entry");
        let mut invariant = first.regs.clone();
        let mut memory = first.memory.clone();
        let mut guard = first.guard;
        let start = *blocks.first().unwrap();
        for entry in entries {
            self.charge(invariant.len() + memory.bytes.len() + entry.memory.bytes.len())?;
            invariant.retain(|loc, id| entry.regs.get(loc) == Some(id));
            memory.merge(&entry.memory);
            guard = match (guard, entry.guard) {
                (Some(lhs), Some(rhs)) => {
                    Some(self.apply(start, Type::I1, Op::binary(Binary::Or, lhs, rhs))?)
                }
                _ => None,
            };
        }
        let mut memory_cut = false;
        for at in blocks {
            let b = &f.blocks[at];
            memory_cut |= matches!(b.exit, Exit::Call { .. })
                || b.definitions.iter().any(|d| {
                    matches!(
                        d.op,
                        Op::Store { .. }
                            | Op::LFence
                            | Op::Load {
                                range: RangeTag::Atomic(_),
                                ..
                            }
                    )
                });
            for edge in b.exit.edges(None).filter(|e| blocks.contains(&e.rva)) {
                self.charge(invariant.len())?;
                invariant.retain(|loc, _| {
                    b.params
                        .get(loc)
                        .is_some_and(|v| edge.arguments.get(loc) == Some(v))
                });
            }
        }
        if memory_cut {
            memory.forget();
        }
        let cycle = self.summary.cycles.len();
        for &at in blocks {
            let b = &f.blocks[&at];
            self.charge(memory.bytes.len() + b.params.len())?;
            let mut regs = Bindings::new();
            for (&loc, &param) in &b.params {
                if !needed(param) {
                    continue;
                }
                let value = if let Some(&id) = invariant.get(&loc) {
                    id
                } else {
                    self.term(
                        at,
                        loc.ty(),
                        Expression::LoopValue {
                            cycle,
                            location: Some(loc),
                        },
                    )?
                };
                regs.insert(loc, value);
            }
            // The predicate is an unknown visit, not a claim this exit
            // executes on the first trip or that any trip must finish.
            let visit = self.term(
                at,
                Type::I1,
                Expression::LoopValue {
                    cycle,
                    location: None,
                },
            )?;
            let selected = self.condition(at, guard, visit, true)?;
            incoming.insert(
                at,
                State {
                    regs,
                    memory: memory.clone(),
                    guard: Some(selected),
                },
            );
        }
        self.summary.cycles.push(Cycle {
            call_path: self.path.clone(),
            blocks: blocks.iter().copied().collect(),
            invariant,
            memory_cut,
        });
        Ok(())
    }
}

pub(super) fn closed(f: &Function) -> bool {
    f.blocks.values().all(|b| match &b.exit {
        Exit::Finding { .. } | Exit::UnknownTarget { .. } => false,
        Exit::Call { site } => closed(&site.callee),
        _ => true,
    })
}

pub(super) fn analyze(summary: &mut CallSummary, site: &DirectCall, work: &mut usize) {
    let rva = summary.site;
    let result = Schedule::project(&site.callee, work).and_then(|schedule| {
        let mut builder = Builder {
            summary,
            path: vec![],
            guard: None,
            work,
        };
        builder.build(rva, site, Some(&schedule))
    });
    if let Err(status) = result {
        summary.discard(status);
    }
}

// Only run this second pass after computing optimizer and verifier facts.
// A stopped path contributes no return values or forwarding permission.
pub(in crate::ir) fn extend(f: &Function, calls: &mut Calls) {
    let mut work = 2_000_000usize;
    for (&at, summary) in calls {
        if !matches!(
            summary.status,
            CallStatus::Cyclic | CallStatus::Frontier | CallStatus::Finding
        ) {
            continue;
        }
        let Exit::Call { site } = &f.blocks[&at].exit else {
            unreachable!()
        };
        analyze(summary, site, &mut work);
    }
}
