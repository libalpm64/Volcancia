//! Forward facts at statement boundaries and local frame references.
//! Only equality on all incoming paths justifies replacing a use.
use super::*;
use std::collections::VecDeque;

#[derive(Default, Debug, Serialize)]
pub struct Optimization {
    pub constant_inputs: usize,
    pub expressions_reused: usize,
    pub loads_removed: usize,
    pub loads_to_moves: usize,
    pub stores_removed: usize,
    pub instructions_before_frame_pass: usize,
    pub instructions_after_frame_pass: usize,
}

type Edges = Vec<Vec<usize>>;

// None is an unreached vertex. An empty fact set is a *reached* vertex
// with no available facts. The initial entry also participates at a back edge.
fn propagate<T: Clone>(
    edges: &Edges,
    entry: T,
    mut transfer: impl FnMut(usize, &mut T) -> Result<()>,
    meet: impl Fn(&mut T, &T) -> bool,
) -> Result<Vec<T>> {
    let mut state = vec![None; edges.len()];
    state[0] = Some(entry);
    let mut pending = VecDeque::from([0]);
    let mut queued = vec![false; edges.len()];
    while let Some(i) = pending.pop_front() {
        queued[i] = false;
        let mut after = state[i].clone().context("missing input facts")?;
        transfer(i, &mut after)?;
        for &next in &edges[i] {
            let changed = if let Some(before) = &mut state[next] {
                meet(before, &after)
            } else {
                state[next] = Some(after.clone());
                true
            };
            if changed && !queued[next] {
                pending.push_back(next);
                queued[next] = true;
            }
        }
    }
    state
        .into_iter()
        .map(|x| x.context("unreachable program statement"))
        .collect()
}

#[derive(Clone, Copy, Default, PartialEq)]
struct Fact {
    constant: Option<u64>,
    expression: Option<usize>,
}

#[derive(Default)]
pub(super) struct Plan {
    pub constants: BTreeMap<String, u64>,
    pub known: BTreeMap<usize, u64>,
    pub reuse: Option<usize>,
}

fn expression(s: &Statement) -> Option<(&lang::Formula, &[usize])> {
    match s {
        Statement::Set {
            value: Rhs::Expression { formula, slots },
            ..
        }
        | Statement::Return(Rhs::Expression { formula, slots }) => Some((formula, slots)),
        _ => None,
    }
}

pub(super) fn analyze(p: &Procedure) -> Result<Vec<Plan>> {
    let mut keys = vec![];
    let mut ids = vec![];
    let mut edges = vec![];
    for (i, s) in p.statements.iter().enumerate() {
        edges.push(match s {
            Statement::Return(_) | Statement::Trap { .. } => vec![],
            Statement::Branch { otherwise, .. } => vec![i + 1, *otherwise],
            Statement::Jump(to) => vec![*to],
            Statement::Map { .. }
            | Statement::Set { .. }
            | Statement::Init { .. }
            | Statement::Store { .. } => vec![i + 1],
        });
        ids.push(expression(s).map(|pair| {
            keys.iter().position(|x| *x == pair).unwrap_or_else(|| {
                keys.push(pair);
                keys.len() - 1
            })
        }));
    }
    let facts = propagate(
        &edges,
        vec![Fact::default(); p.slots.len()],
        |i, facts| {
            let Statement::Set { slot, .. } = p.statements[i] else {
                return Ok(());
            };
            let mut new = Fact::default();
            if let Some(key) = ids[i] {
                let (formula, deps) = keys[key];
                if deps.iter().all(|&s| facts[s].constant.is_some()) {
                    let bindings = deps
                        .iter()
                        .map(|&s| (format!("s{s}"), facts[s].constant.unwrap().into()))
                        .collect();
                    new.constant = formula.evaluate_output("value", &bindings)?.as_u64();
                }
                // A recurrence like x = x + 1 uses the OLD x. It cannot
                // serve as a computation of x + 1 after the assignment.
                if !deps.contains(&slot) {
                    new.expression = Some(key);
                }
            }
            // Local calls cannot access a caller frame in this language.
            // A call's destination still invalidates all dependent formulas.
            for f in facts.iter_mut() {
                if f.expression.is_some_and(|id| keys[id].1.contains(&slot)) {
                    f.expression = None;
                }
            }
            facts[slot] = new;
            Ok(())
        },
        |a, b| {
            let mut changed = false;
            for (lhs, rhs) in a.iter_mut().zip(b) {
                let old = *lhs;
                if lhs.constant != rhs.constant {
                    lhs.constant = None;
                }
                if lhs.expression != rhs.expression {
                    lhs.expression = None;
                }
                changed |= *lhs != old;
            }
            changed
        },
    )?;
    Ok(ids
        .into_iter()
        .zip(facts)
        .zip(&p.statements)
        .map(|((id, facts), stmt)| {
            let Some(key) = id else {
                let mut plan = Plan::default();
                if let Statement::Set {
                    value: Rhs::Call { arguments, .. },
                    ..
                }
                | Statement::Return(Rhs::Call { arguments, .. }) = stmt
                {
                    for &a in arguments {
                        if let Atom::Local(i) = a
                            && let Some(n) = facts[i].constant
                        {
                            plan.known.insert(i, n);
                        }
                    }
                }
                return plan;
            };
            let (_, deps) = keys[key];
            let constants = deps
                .iter()
                .filter_map(|&s| Some((format!("s{s}"), facts[s].constant?)))
                .collect();
            // A constant-only expression already costs a single move.
            let reuse = if deps.is_empty() {
                None
            } else {
                facts
                    .iter()
                    .position(|f| f.expression == Some(key) && f.constant.is_none())
            };
            Plan {
                constants,
                reuse,
                ..Plan::default()
            }
        })
        .collect())
}

// The closed program emitter owns the entire frame. Only exact, aligned
// named slots are eligible. Shadow space and scalar spills never enter it.
fn slot(f: &Layout, arg: Operand) -> Option<usize> {
    let Operand::Memory { displacement, .. } = arg else {
        return None;
    };
    let i = (u32::try_from(displacement)
        .ok()?
        .checked_sub(f.shadow_bytes)?
        / 8) as usize;
    (i < f.slots.len() && f.slot(i) == arg).then_some(i)
}

fn register(arg: Operand) -> Option<usize> {
    let Operand::Register { name, bits } = arg else {
        return None;
    };
    x64::integer_view(name, bits).map(|v| v.0)
}

// Each parent register carries the set of slots whose full 64-bit
// contents it equals. Even a 32-bit write invalidates that relationship.
type Copies = [u64; 16];

fn update(f: &Layout, d: &Decoded, regs: &mut Copies) {
    if d.flow == Flow::Call {
        regs.fill(0);
    } else if d.flow == Flow::Next && d.mnemonic != "cmp" {
        let dst = d.operands[0];
        if let Some(r) = register(dst) {
            regs[r] = match (d.mnemonic, d.operands.as_slice()) {
                ("mov", [Operand::Register { bits: 64, .. }, src]) => {
                    if let Some(s) = slot(f, *src) {
                        1 << s
                    } else {
                        register(*src).map_or(0, |s| regs[s])
                    }
                }
                _ => 0,
            };
        } else if let Some(s) = slot(f, dst) {
            for mask in regs.iter_mut() {
                *mask &= !(1 << s);
            }
            if let Some(r) = register(d.operands[1]) {
                regs[r] |= 1 << s;
            }
        }
    }
}

// Bits 0..64 are slots, 64..80 are parent registers. The only flags
// consumer is a conditional jump directly following its mandatory CMP.
#[derive(Clone, Copy, Default)]
struct Effect {
    reads: u128,
    writes: u128,
    required: bool,
}

fn effect(f: &Layout, d: &Decoded, main: bool) -> Result<Effect> {
    let mut e = Effect {
        required: true,
        ..Effect::default()
    };
    let rbit = |r: usize| 1u128 << (64 + r);
    let bit = |arg: Operand| {
        register(arg)
            .map(rbit)
            .or_else(|| slot(f, arg).map(|s| 1u128 << s))
            .unwrap_or(0)
    };
    match d.flow {
        Flow::Call => {
            e.reads = ARGS.iter().fold(0, |a, &r| a | bit(reg(r)));
            e.writes = u128::from(u16::MAX) << 64;
        }
        Flow::Return => {
            e.reads = bit(reg("rax"));
            if main {
                e.reads |= u128::from(u64::MAX);
            }
        }
        Flow::Conditional | Flow::Jump | Flow::Trap => {}
        Flow::Next if matches!(d.mnemonic, "movdqu" | "pxor" | "paddd" | "paddq") => {}
        Flow::Next => {
            let args = &d.operands;
            if d.mnemonic == "cmp" {
                e.reads = bit(args[0]) | bit(args[1]);
            } else {
                ensure!(
                    d.mnemonic.starts_with("cmov")
                        || matches!(
                            d.mnemonic,
                            "mov"
                                | "add"
                                | "sub"
                                | "imul"
                                | "neg"
                                | "not"
                                | "xor"
                                | "and"
                                | "or"
                                | "shl"
                                | "shr"
                                | "sar"
                        ),
                    "unmodeled program instruction {}",
                    d.mnemonic
                );
                e.writes = bit(args[0]);
                // Never drop stack adjustments or spill transfers.
                e.required = args[0] == reg("rsp")
                    || args
                        .iter()
                        .any(|&a| matches!(a, Operand::Memory { .. }) && slot(f, a).is_none());
                if d.mnemonic != "mov" && !(d.mnemonic == "imul" && args.len() == 3) {
                    e.reads = e.writes;
                }
                for &a in &args[1..] {
                    e.reads |= bit(a);
                }
            }
        }
    }
    // An indexed store reads its index even though the memory operand
    // is a destination. Packed arrays are disjoint from scalar slots.
    for arg in &d.operands {
        if let Operand::Memory {
            index: Some(index), ..
        } = arg
        {
            e.reads |= bit(reg(index));
        }
    }
    Ok(e)
}

// Backwards demand, including the loop back edges. A dead computation
// does not make its inputs live. Both sets only grow at a fixed point.
fn demand(edges: &Edges, effects: &[Effect]) -> Vec<bool> {
    let mut pred = vec![vec![]; edges.len()];
    for (i, out) in edges.iter().enumerate() {
        for &j in out {
            pred[j].push(i);
        }
    }
    let mut live = vec![0u128; edges.len()];
    let mut keep = vec![false; edges.len()];
    let mut work: VecDeque<_> = (0..edges.len()).rev().collect();
    let mut queued = vec![true; edges.len()];
    while let Some(i) = work.pop_front() {
        queued[i] = false;
        let after = edges[i].iter().fold(0, |a, &j| a | live[j]);
        let e = effects[i];
        keep[i] = e.required || after & e.writes != 0;
        let before = if keep[i] {
            (after & !e.writes) | e.reads
        } else {
            after
        };
        if before != live[i] {
            live[i] = before;
            for &j in &pred[i] {
                if !queued[j] {
                    work.push_back(j);
                    queued[j] = true;
                }
            }
        }
    }
    keep
}

pub(super) fn frame(
    builder: &mut Builder,
    f: &mut Layout,
    first: usize,
    main: bool,
    stats: &mut Optimization,
) -> Result<()> {
    let mut code = builder.instructions.split_off(first);
    stats.instructions_before_frame_pass = code.len();
    let index: BTreeMap<_, _> = code
        .iter()
        .enumerate()
        .map(|(i, x)| (x.offset, i))
        .collect();
    let mut edges = Vec::new();
    for (i, x) in code.iter().enumerate() {
        let d = &x.decoded;
        let mut out = vec![];
        if matches!(d.flow, Flow::Conditional | Flow::Jump) {
            let target = u32::try_from(d.direct_target().context("missing branch target")?)?;
            out.push(*index.get(&target).context("bad local target")?);
            if d.flow == Flow::Conditional {
                ensure!(
                    i > 0 && code[i - 1].decoded.mnemonic == "cmp",
                    "expected cmp before branch"
                );
            }
        }
        if matches!(d.flow, Flow::Conditional | Flow::Next | Flow::Call) {
            out.push(i + 1);
        }
        edges.push(out);
    }
    let copies = propagate(
        &edges,
        [0u64; 16],
        |i, r| {
            update(f, &code[i].decoded, r);
            Ok(())
        },
        |a, b| {
            let old = *a;
            for (x, &y) in a.iter_mut().zip(b) {
                *x &= y;
            }
            *a != old
        },
    )?;
    let mut effects = Vec::new();
    for (x, regs) in code.iter_mut().zip(copies) {
        let d = &mut x.decoded;
        if d.mnemonic == "mov"
            && let Some(s) = slot(f, d.operands[1])
        {
            let dest = register(d.operands[0]).context("invalid load destination")?;
            let matches = |r: usize| regs[r] & (1 << s) != 0;
            if matches(dest) {
                stats.loads_removed += 1;
                effects.push(Effect::default());
                continue;
            }
            if let Some(r) = (0..16).find(|&r| matches(r)) {
                d.operands[1] =
                    reg(x64::register_name(r as u8).context("invalid source register")?);
                stats.loads_to_moves += 1;
            }
        }
        effects.push(effect(f, d, main)?);
    }
    // A removed assignment can share its successor's visit counter only
    // when no other path can enter that successor.
    let mut incoming = vec![0usize; code.len()];
    for &j in edges.iter().flatten() {
        incoming[j] += 1;
    }
    for &offset in f.statements.iter().skip(1) {
        let i = index[&offset];
        if incoming[i] > 1 {
            effects[i - 1].required = true;
        }
    }
    let keep = demand(&edges, &effects);
    builder.pc = f.start;
    let mut offsets = vec![];
    let mut fixups = vec![];
    for (i, x) in code.into_iter().enumerate() {
        offsets.push(builder.pc);
        if !keep[i] {
            if x.decoded.mnemonic == "mov" {
                if slot(f, x.decoded.operands[0]).is_some() {
                    stats.stores_removed += 1;
                } else if slot(f, x.decoded.operands[1]).is_some() && effects[i].writes != 0 {
                    stats.loads_removed += 1;
                }
            }
            continue;
        }
        if let Some(old) = x.decoded.direct_target() {
            fixups.push((builder.instructions.len(), u32::try_from(old)?));
        }
        builder.emit(x.decoded)?;
    }
    for (site, old) in fixups {
        let target = if old < f.start {
            old
        } else {
            offsets[index[&old]]
        };
        builder.patch(site, target)?;
    }
    for offset in &mut f.statements {
        *offset = offsets[index[offset]];
    }
    stats.instructions_after_frame_pass = builder.instructions.len() - first;
    Ok(())
}
