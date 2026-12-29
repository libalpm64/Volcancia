//! Conservative constant propagation and dead SSA removal with ordered effects.
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use anyhow::{Context, Result, ensure};
use serde::Serialize;

use super::{Binary, Bits, Block, Definition, Exit, Function, Op, Target, Type, Value, eval};

pub(super) mod memory_flow;
pub(super) mod rewrites;

#[derive(Debug, Default, Serialize)]
pub struct Optimization {
    /// Per-frame statistics, keyed by the RVA of the calling instruction.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub callees: BTreeMap<u32, Optimization>,
    pub rounds: usize,
    pub values_before: usize,
    pub values_after: usize,
    pub blocks_before: usize,
    pub blocks_after: usize,
    pub folded_constants: usize,
    pub constant_parameters: usize,
    pub folded_branches: usize,
    pub forwarded_uses: usize,
    /// Subset of forwarded uses supplied by an earlier store in this block.
    pub forwarded_load_uses: usize,
    pub cross_block_loads: usize,
    pub dead_definitions: usize,
    pub dead_parameters: usize,
}

struct Facts {
    reachable: BTreeSet<u32>,
    slots: Vec<(Type, Bits)>,
}

impl Facts {
    fn constant(&self, id: Value) -> Option<u64> {
        let (ty, bits) = self.slots[id.0 as usize];
        bits.concrete(ty)
    }

    // An unseen edge supplies no facts. Once a block becomes reachable, each
    // additional incoming state can only remove known bits. Never specialize
    // the external entry state from a loop backedge or a sample input.
    fn solve(
        f: &Function,
        plan: &memory_flow::Plan,
        known_loads: &BTreeMap<Value, Bits>,
        calls: &crate::ir::flow::calls::Calls,
    ) -> Result<Self> {
        let entry = f.range.begin_rva;
        let mut facts = Self {
            reachable: BTreeSet::from([entry]),
            slots: vec![(Type::I1, Bits::default()); f.value_count()],
        };
        for (&loc, id) in &f.blocks[&entry].params {
            facts.slots[id.0 as usize].0 = loc.ty();
        }
        let mut queue = VecDeque::from([entry]);
        let mut pending = facts.reachable.clone();
        // A loop can weaken a dominating store without changing any of
        // the parameters of its reader. Track that extra dependency too.
        let mut readers = HashMap::<Value, BTreeSet<u32>>::new();
        for (&at, block) in &f.blocks {
            for d in &block.definitions {
                if let Some(store) = plan.get(&d.value).and_then(|p| p.cross_block) {
                    readers.entry(store).or_default().insert(at);
                }
            }
        }
        for (&at, summary) in calls {
            for t in &summary.terms {
                if let crate::ir::flow::calls::Expression::Read {
                    caller_store: Some(store),
                    ..
                } = t.source
                {
                    readers.entry(store).or_default().insert(at);
                }
            }
        }
        let mut budget = 16_000_000usize;
        while let Some(at) = queue.pop_front() {
            pending.remove(&at);
            let block = &f.blocks[&at];
            budget = budget
                .checked_sub(1 + block.params.len() + block.definitions.len())
                .context("constant propagation work limit exceeded")?;
            for d in &block.definitions {
                let value = if let Op::Store { source, .. } = d.op {
                    let stored = facts.slots[source.0 as usize].1;
                    if stored != facts.slots[d.value.0 as usize].1
                        && let Some(users) = readers.get(&d.value)
                    {
                        for &user in users {
                            if facts.reachable.contains(&user) && pending.insert(user) {
                                queue.push_back(user);
                            }
                        }
                    }
                    stored
                } else if let Some(store) = plan.get(&d.value).and_then(|p| p.cross_block) {
                    facts.slots[store.0 as usize].1
                } else if let Some(&bits) = known_loads.get(&d.value) {
                    bits
                } else {
                    eval::eval(d, &facts.slots)
                };
                facts.slots[d.value.0 as usize] = (d.ty, value);
            }
            if let Some(summary) = calls.get(&at) {
                budget = budget
                    .checked_sub(summary.terms.len())
                    .context("call propagation work limit exceeded")?;
                summary.transfer(&mut facts.slots);
            }
            let flag = match block.exit {
                Exit::Branch { condition, .. } => facts.constant(condition),
                _ => None,
            };
            // Take both argument lists before updating any parameters. A
            // self-edge can otherwise change the values on the other edge.
            let outgoing: Vec<_> = block
                .exit
                .edges(flag)
                .map(|target| {
                    let args: Vec<_> = target
                        .arguments
                        .values()
                        .map(|arg| match &block.exit {
                            Exit::UnknownTarget { site } if site.condition.is_none() => {
                                Bits::default()
                            }
                            _ => facts.slots[arg.0 as usize].1,
                        })
                        .collect();
                    (target.rva, args)
                })
                .collect();
            for (rva, args) in outgoing {
                let first = facts.reachable.insert(rva);
                let mut changed = first;
                for ((&loc, dst), incoming) in f.blocks[&rva].params.iter().zip(args) {
                    let (ty, bits) = &mut facts.slots[dst.0 as usize];
                    let next = if first {
                        incoming
                    } else {
                        bits.merge(incoming)
                    };
                    changed |= *bits != next;
                    *ty = loc.ty();
                    *bits = next;
                }
                if changed && pending.insert(rva) {
                    queue.push_back(rva);
                }
            }
        }
        Ok(facts)
    }
}

/// Use only identities that also preserve the mask of partially known bits.
/// Multiplication still retains only the low contiguous run of known bits.
fn identity(d: &Definition, ops: &HashMap<u32, Op>, facts: &Facts) -> Option<Value> {
    let same_width = |v: Value| facts.slots[v.0 as usize].0 == d.ty;
    match d.op {
        Op::Extract { source, offset: 0 } if same_width(source) => Some(source),
        Op::Extract { source, offset } => match ops.get(&source.0).copied()? {
            Op::Extend { source: v, .. } if offset == 0 && same_width(v) => Some(v),
            Op::Insert {
                part, offset: at, ..
            } if at == offset && same_width(part) => Some(part),
            _ => None,
        },
        Op::Not { source } => match ops.get(&source.0)? {
            Op::Not { source: v } => Some(*v),
            _ => None,
        },
        Op::Select { yes, no, .. } if yes == no => Some(yes),
        Op::Select { condition, yes, no } => facts
            .constant(condition)
            .map(|c| if c == 0 { no } else { yes }),
        binary_op!(Binary::And | Binary::Or, lhs, rhs) if lhs == rhs => Some(lhs),
        binary_op!(Binary::Shl | Binary::LShr | Binary::AShr, lhs, rhs)
            if facts.constant(rhs) == Some(0) =>
        {
            Some(lhs)
        }
        Op::Binary { kind, lhs, rhs } => {
            let unit = match kind {
                Binary::And => d.ty.mask(),
                Binary::Or | Binary::Xor => 0,
                _ => return None,
            };
            if facts.constant(rhs) == Some(unit) {
                Some(lhs)
            } else if facts.constant(lhs) == Some(unit) {
                Some(rhs)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn forward(
    block: &mut Block,
    facts: &Facts,
    plan: &memory_flow::Plan,
    stats: &mut Optimization,
) -> bool {
    let mut aliases = HashMap::new();
    let mut available = HashMap::new();
    let mut ops = HashMap::new();
    let before = stats.forwarded_uses;
    for d in &mut block.definitions {
        let resolve = |v: Value| aliases.get(&v).copied().unwrap_or((v, false));
        // The interpreter recognizes x-x, x^x and comparisons of the same
        // SSA ID even when some bits are unknown. Do not create new evidence
        // of equality by combining two different partial operands.
        let sensitive = matches!(d.op, Op::Binary {
            kind: Binary::Eq | Binary::Ult | Binary::Sub | Binary::Xor, lhs, rhs
        } if lhs != rhs && resolve(lhs).0 == resolve(rhs).0
            && facts.constant(resolve(lhs).0).is_none());
        if !sensitive {
            d.op.operands(|v| {
                let (next, load) = resolve(*v);
                stats.forwarded_uses += usize::from(*v != next);
                stats.forwarded_load_uses += usize::from(load);
                *v = next;
            });
        }
        if let Some(source) = plan.get(&d.value).and_then(|p| p.local) {
            aliases.insert(d.value, (resolve(source).0, true));
        }
        if d.op.is_memory_effect() || matches!(d.op, Op::Undefined) {
            continue;
        }
        let replacement = identity(d, &ops, facts)
            .unwrap_or_else(|| *available.entry((d.ty, d.op)).or_insert(d.value));
        if d.value != replacement {
            aliases.insert(d.value, (replacement, false));
        }
        ops.insert(d.value.0, d.op);
    }
    let rename = |v: &mut Value, uses: &mut usize, loads: &mut usize| {
        if let Some(&(next, load)) = aliases.get(v) {
            *uses += 1;
            *loads += usize::from(load);
            *v = next;
        }
    };
    let (mut edges, mut loads) = (0, 0);
    block.exit.rewrite(
        |v| rename(v, &mut stats.forwarded_uses, &mut stats.forwarded_load_uses),
        |target| {
            for v in target.arguments.values_mut() {
                rename(v, &mut edges, &mut loads);
            }
        },
    );
    stats.forwarded_uses += edges;
    stats.forwarded_load_uses += loads;
    stats.forwarded_uses != before
}

impl Function {
    /// Optimize a verified copy. Every round is checked before it can be
    /// reused, and failure never leaves the input partially transformed.
    pub fn optimize(&self) -> Result<(Self, Optimization)> {
        self.optimize_memory(true, true)
    }

    /// A measurement control. Keep all other transforms and limit memory
    /// forwarding to a single block in each frame.
    pub fn optimize_local_memory(&self) -> Result<(Self, Optimization)> {
        self.optimize_memory(false, true)
    }

    /// Run liveness elimination independently of constant propagation,
    /// branch folding and store forwarding. Preserve every exit binding.
    pub fn eliminate_dead_code(&self) -> Result<(Self, Optimization)> {
        self.optimize_memory(false, false)
    }

    /// Remove full-width extracts (SSA copies) and dead definitions in this
    /// frame only. Keep distinct partial operands distinct when the evaluator
    /// uses reference equality as evidence, even after a chain of copies.
    pub fn eliminate_copies(&self) -> Result<Self> {
        self.verify()?;
        let mut result = self.clone();
        for block in result.blocks.values_mut() {
            let mut types: BTreeMap<_, _> =
                block.params.iter().map(|(loc, &v)| (v, loc.ty())).collect();
            let mut copies = BTreeMap::new();
            for d in &mut block.definitions {
                types.insert(d.value, d.ty);
                let resolve = |v: Value| copies.get(&v).copied().unwrap_or(v);
                if !matches!(d.op,Op::Binary{kind:Binary::Eq|Binary::Ult|Binary::Sub|Binary::Xor,lhs,rhs}
                    if lhs!=rhs && resolve(lhs)==resolve(rhs))
                {
                    d.op.operands(|v| *v = resolve(*v));
                }
                if let Op::Extract { source, offset: 0 } = d.op
                    && types[&source] == d.ty
                {
                    copies.insert(d.value, source);
                }
            }
            let rename = |v: &mut Value| {
                if let Some(&source) = copies.get(v) {
                    *v = source
                }
            };
            block
                .exit
                .rewrite(rename, |edge| edge.arguments.values_mut().for_each(rename));
        }
        result.remove_dead(self.value_count(), &mut Optimization::default());
        result.verify()?;
        self.check_effect_order(&result)?;
        Ok(result)
    }

    // Branch folding may remove unreachable blocks. Every surviving block
    // must retain the ordered effects from before value rewriting.
    fn check_effect_order(&self, candidate: &Self) -> Result<()> {
        for (pc, b) in &candidate.blocks {
            let original = self.blocks.get(pc).context("unmatched optimizer block")?;
            ensure!(
                original.ordered_effects().eq(b.ordered_effects()),
                "changed ordered effects at {pc:#x}"
            );
        }
        Ok(())
    }

    fn optimize_memory(&self, cross_blocks: bool, fold: bool) -> Result<(Self, Optimization)> {
        // Dynamic ranges cannot participate in the fixed-byte forwarding pass.
        if self.blocks.values().flat_map(|b| &b.definitions).any(|d| {
            matches!(
                d.op,
                Op::ScanString { .. }
                    | Op::ScanLast { .. }
                    | Op::RepeatString { .. }
                    | Op::MaskedBytes { .. }
                    | Op::SimdLane { .. }
                    | Op::ScalarFloat { .. }
            )
        }) {
            self.verify()?;
            return Ok((self.clone(), Optimization::default()));
        }
        self.verify().context("optimizer input")?;
        let mut result = self.clone();
        let mut stats = Optimization {
            blocks_before: self.blocks.len(),
            values_before: self.value_count(),
            ..Optimization::default()
        };
        for block in result.blocks.values_mut() {
            // Store IDs are local to a particular numbering. Rebuild the
            // annotations only once the optimizer has stopped renumbering.
            for d in &mut block.definitions {
                if let Op::Load { forwarded_from, .. } = &mut d.op {
                    *forwarded_from = None;
                }
            }
            if let Exit::Call { site } = &mut block.exit {
                let (optimized, child) = site
                    .callee
                    .optimize_memory(cross_blocks, fold)
                    .with_context(|| format!("optimizing callee at {:#x}", block.exit_rva))?;
                site.callee = optimized;
                if site.callee.return_state().is_none() {
                    // A folded branch can remove the callee's last RET. Keep
                    // the structural continuation typed without inventing a
                    // returned state. The interpreter stops in the callee.
                    for (loc, value) in std::mem::take(&mut site.outputs) {
                        block.definitions.push(Definition {
                            value,
                            ty: loc.ty(),
                            rva: block.exit_rva,
                            op: Op::Undefined,
                        });
                    }
                }
                stats.callees.insert(block.exit_rva, child);
            }
        }
        loop {
            ensure!(
                stats.rounds < 32,
                "optimizer failed to converge after 32 rounds"
            );
            stats.rounds += 1;
            let count = result.value_count();
            let rewritten = fold && result.fold(&mut stats, cross_blocks)?;
            result.remove_dead(count, &mut stats);
            result
                .verify()
                .with_context(|| format!("optimizer round {}", stats.rounds))?;
            self.check_effect_order(&result)?;
            stats.values_after = result.value_count();
            stats.blocks_after = result.blocks.len();
            if !fold {
                return Ok((result, stats));
            }
            if !rewritten && count == stats.values_after {
                let plan = memory_flow::plan(&result, cross_blocks);
                for b in result.blocks.values_mut() {
                    for d in &mut b.definitions {
                        if let Op::Load { forwarded_from, .. } = &mut d.op {
                            *forwarded_from = plan.get(&d.value).and_then(|p| p.cross_block);
                            stats.cross_block_loads += usize::from(forwarded_from.is_some());
                        }
                    }
                }
                result.verify().context("verifying memory forwarding")?;
                self.check_effect_order(&result)?;
                return Ok((result, stats));
            }
        }
    }

    fn fold(&mut self, stats: &mut Optimization, cross_blocks: bool) -> Result<bool> {
        let (plan, known_loads, calls) = memory_flow::fold_plan(self, cross_blocks);
        let facts = Facts::solve(self, &plan, &known_loads, &calls)?;
        let mut changed = false;
        self.blocks.retain(|at, _| facts.reachable.contains(at));
        for (&at, block) in &mut self.blocks {
            let mut constants = Vec::new();
            block.params.retain(|&loc, &mut value| {
                if let Some(bits) = facts.constant(value) {
                    constants.push(Definition {
                        value,
                        ty: loc.ty(),
                        rva: at,
                        op: Op::Constant { bits },
                    });
                    stats.constant_parameters += 1;
                    changed = true;
                    return false;
                }
                true
            });
            for d in &mut block.definitions {
                if !d.op.is_memory_effect()
                    && !matches!(d.op, Op::Constant { .. })
                    && let Some(bits) = facts.constant(d.value)
                {
                    d.op = Op::Constant { bits };
                    stats.folded_constants += 1;
                    changed = true;
                }
            }
            block.definitions.splice(0..0, constants);
            changed |= forward(block, &facts, &plan, stats);
            if let Exit::Branch {
                condition,
                taken,
                otherwise,
            } = &block.exit
                && let Some(flag) = facts.constant(*condition)
            {
                let target = if flag == 0 { otherwise } else { taken };
                block.exit = Exit::Jump {
                    target: target.clone(),
                };
                stats.folded_branches += 1;
                changed = true;
            }
        }
        Ok(changed)
    }

    // Mark backwards through definitions and phi arguments. A cycle of
    // pass-through arguments cannot keep itself alive. Reads and writes
    // can fault. Keep all reachable effects in original program order.
    pub(super) fn live_values(&self, count: usize) -> Vec<bool> {
        self.demanded_values(count, None)
    }

    // A summary consumes only its return bindings, memory effects, call
    // inputs and branch predicates. The IR itself must also retain every
    // observable stopped state and the expression of a frontier target.
    pub(super) fn demanded_values(
        &self,
        count: usize,
        projection: Option<&BTreeSet<u32>>,
    ) -> Vec<bool> {
        let mut deps = vec![Vec::new(); count];
        let mut work = Vec::new();
        for (&at, block) in &self.blocks {
            if projection.is_some_and(|blocks| !blocks.contains(&at)) {
                continue;
            }
            for d in &block.definitions {
                let mut op = d.op;
                op.operands(|v| deps[d.value.0 as usize].push(*v));
                if op.is_memory_effect() {
                    work.push(d.value);
                }
            }
            match &block.exit {
                Exit::Call { site } => {
                    // Preserve the full interface and all effects, even if the
                    // caller overwrites a register before observing its value.
                    work.extend(site.inputs.values().copied());
                    work.extend(site.outputs.values().copied());
                }
                Exit::Branch { condition, .. } => work.push(*condition),
                Exit::Return { outputs } => work.extend(outputs.values().copied()),
                Exit::Jump { .. } => {}
                Exit::DirectJump { image_base, .. } => work.push(*image_base),
                Exit::Finding { .. } if projection.is_some() => {}
                Exit::UnknownTarget { site } if projection.is_some() => work.extend(site.condition),
                Exit::Finding { site } => work.extend(site.inputs.values().copied()),
                Exit::UnknownTarget { site } => {
                    work.extend(site.inputs.values().copied());
                    work.extend(site.condition);
                    work.extend(site.frontier.target.operand().copied());
                }
            }
            for target in block.exit.edges(None) {
                for (loc, param) in &self.blocks[&target.rva].params {
                    deps[param.0 as usize].push(target.arguments[loc]);
                }
            }
        }
        let mut live = vec![false; count];
        while let Some(Value(n)) = work.pop() {
            if !std::mem::replace(&mut live[n as usize], true) {
                work.append(&mut deps[n as usize]);
            }
        }

        live
    }

    fn remove_dead(&mut self, count: usize, stats: &mut Optimization) {
        let live = self.live_values(count);
        // Preserve the order of the old IDs. Drop arguments to both dead
        // parameters and parameters now materialized as local constants.
        let mut next = 0;
        let ids: Vec<_> = live
            .iter()
            .map(|&keep| {
                keep.then(|| {
                    let id = Value(next);
                    next += 1;
                    id
                })
            })
            .collect();
        let rename = |v: &mut Value| *v = ids[v.0 as usize].expect("live operand");
        let mut required = BTreeSet::new();
        for (&at, block) in &mut self.blocks {
            block.params.retain(|&loc, id| {
                if live[id.0 as usize] {
                    required.insert((at, loc));
                    rename(id);
                    true
                } else {
                    stats.dead_parameters += 1;
                    false
                }
            });
            block.definitions.retain_mut(|d| {
                if live[d.value.0 as usize] {
                    rename(&mut d.value);
                    d.op.operands(rename);
                    // A cross-block store is an ordered effect, hence live.
                    if let Op::Load {
                        forwarded_from: Some(store),
                        ..
                    } = &mut d.op
                    {
                        rename(store);
                    }
                    true
                } else {
                    stats.dead_definitions += 1;
                    false
                }
            });
        }
        let edge = |t: &mut Target| {
            t.arguments
                .retain(|&loc, _| required.contains(&(t.rva, loc)));
            t.arguments.values_mut().for_each(rename);
        };
        for block in self.blocks.values_mut() {
            if let Exit::Call { site } = &mut block.exit {
                site.outputs.values_mut().for_each(rename);
            }
            block.exit.rewrite(rename, edge);
        }
    }
}
