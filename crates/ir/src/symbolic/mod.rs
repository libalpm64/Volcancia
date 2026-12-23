//! Compositional reduction of a typed, acyclic SSA expression graph.
//! Only the private proof graph is reduced. Effects, calls, and memory
//! versions remain in the function and are inputs to this analysis.
mod bits;
mod cases;
mod columns;
mod linear;
mod range;
#[cfg(test)]
#[path = "../../../../tests/unit/ir/symbolic.rs"]
mod tests;
pub(super) use linear::{Form, Relations};

use super::{Binary, Bits, Definition, Op, Type, Value, eval};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};

// Reserve enough for one complete scalar pass before allocating the
// remaining work to decision diagrams and count enumeration.
const BASE_COST: usize = 48;
const MAX_OP_COST: usize = BASE_COST + 64;
const MAX_PASSES: usize = 5;

#[derive(Default, Serialize, Debug)]
pub(super) struct Stats {
    pub available_ops: usize,
    pub slice_ops: usize,
    pub reduced_ops: usize,
    pub bit_copies: usize,
    pub algebraic: usize,
    pub reused: usize,
    pub form_cuts: usize,
    pub budget_cut: bool,
    pub work: usize,
    pub passes: usize,
    pub boolean_copies: usize,
    pub range_facts: usize,
    pub case_facts: usize,
    pub column_rewrites: usize,
    pub column_work: usize,
    pub boolean_limit: bool,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub(super) enum Reduced {
    Op(Op),
    Copy(Value),
}

// Walk a DAG once even if the same definition is demanded by many roots.
// The caller establishes a single occurrence of each SSA ID.
pub(super) fn order(roots: &[Value], ops: &HashMap<Value, Op>) -> Vec<Value> {
    let mut result = Vec::new();
    let mut seen = HashSet::new();
    let mut stack = roots.iter().map(|&v| (v, false)).collect::<Vec<_>>();
    while let Some((v, ready)) = stack.pop() {
        if ready {
            result.push(v);
            continue;
        }
        if !seen.insert(v) {
            continue;
        }
        if let Some(mut op) = ops.get(&v).copied() {
            stack.push((v, true));
            op.operands(|arg| stack.push((*arg, false)));
        }
    }
    result
}

fn common(op: Op) -> bool {
    !op.is_memory_effect()
        && !matches!(
            op,
            Op::Undefined | Op::Divide { .. } | Op::KnownPrefix { .. }
        )
}

/// Every set bit in x is set in y. These structural proofs look through
/// short conditional chains without enumerating paths or assuming a guard.
fn subset(x: Value, y: Value, ops: &HashMap<Value, Op>, fuel: &mut u8) -> bool {
    if x == y {
        return true;
    }
    if *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    match ops.get(&x).copied() {
        Some(binary_op!(Binary::And, lhs, rhs))
            if subset(lhs, y, ops, fuel) || subset(rhs, y, ops, fuel) =>
        {
            return true;
        }
        Some(Op::Select { yes, no, .. })
            if subset(yes, y, ops, fuel) && subset(no, y, ops, fuel) =>
        {
            return true;
        }
        _ => {}
    }
    match ops.get(&y).copied() {
        Some(binary_op!(Binary::Or, lhs, rhs)) => {
            subset(x, lhs, ops, fuel) || subset(x, rhs, ops, fuel)
        }
        Some(Op::Select { yes, no, .. }) => subset(x, yes, ops, fuel) && subset(x, no, ops, fuel),
        _ => false,
    }
}

// A zero shift preserves the old flag. When that flag already tests
// the unshifted operand for zero, both arms test the shifted result.
fn shifted_zero(
    condition: Value,
    yes: Value,
    no: Value,
    slots: &[(Type, Bits)],
    ops: &HashMap<Value, Op>,
) -> Option<Value> {
    let tested = |id| {
        let &binary_op!(Binary::Eq, lhs, rhs) = ops.get(&id)? else {
            return None;
        };
        [(lhs, rhs), (rhs, lhs)].into_iter().find_map(|(v, c)| {
            let (ty, b) = slots[c.0 as usize];
            (b.concrete(ty) == Some(0)).then_some(v)
        })
    };
    let count = tested(condition)?;
    let before = tested(yes)?;
    let &binary_op!(Binary::Shl | Binary::LShr | Binary::AShr, lhs, rhs) = ops.get(&tested(no)?)?
    else {
        return None;
    };
    (rhs == count
        && (lhs == before
            || matches!(ops.get(&lhs), Some(Op::Extend{source,..}) if *source==before)))
    .then_some(no)
}

fn fold(v: Value, op: Op, slots: &mut [(Type, Bits)]) -> Op {
    let (ty, prior) = slots[v.0 as usize];
    let mut local = eval::eval(
        &Definition {
            value: v,
            ty,
            rva: 0,
            op,
        },
        slots,
    );
    let bits = |id: Value| slots[id.0 as usize].1;
    let zero = |id| bits(id).concrete(ty) == Some(0);
    let low_mask = |n: u32| 1u64.checked_shl(n).unwrap_or(0).wrapping_sub(1) & ty.mask();
    // Bounds that hold for every concrete choice of the unknown bits.
    // These local facts do not change the interpreter's definedness.
    match op {
        binary_op!(Binary::Add, lhs, rhs) if lhs == rhs => {
            let a = bits(lhs);
            local = Bits {
                value: (a.value << 1) & ty.mask(),
                known: ((a.known << 1) | 1) & ty.mask(),
            };
        }
        binary_op!(Binary::SMulHigh | Binary::UMulHigh, lhs, rhs) if zero(lhs) || zero(rhs) => {
            local = Bits {
                known: ty.mask(),
                value: 0,
            }
        }
        binary_op!(Binary::Mul, lhs, rhs) => {
            let zeros = |id| (bits(id).known & !bits(id).value).trailing_ones();
            local.known |= low_mask(zeros(lhs) + zeros(rhs));
        }
        binary_op!(kind @ (Binary::Shl | Binary::AShr | Binary::LShr), lhs, rhs) => {
            // For unsigned x, x is smaller than 2^x, even at zero.
            // IR counts saturate after any architectural count mask.
            let nonnegative = (bits(lhs).known & !bits(lhs).value) >> (ty.bits() - 1) == 1;
            if zero(lhs)
                || (lhs == rhs && (kind == Binary::LShr || (kind == Binary::AShr && nonnegative)))
            {
                local = Bits {
                    known: ty.mask(),
                    value: 0,
                };
            } else if kind == Binary::LShr {
                let least = bits(rhs).value.min(64) as u32;
                let possible = (bits(lhs).value | (!bits(lhs).known & ty.mask()))
                    .checked_shr(least)
                    .unwrap_or(0);
                if possible == 0 {
                    local = Bits {
                        known: ty.mask(),
                        value: 0,
                    };
                } else {
                    local.known |= ty.mask() & !low_mask(64 - possible.leading_zeros());
                }
            } else if kind == Binary::Shl {
                let least = bits(rhs).value.min(64) as u32;
                let input = bits(lhs);
                local.known |= low_mask(least + (input.known & !input.value).trailing_ones());
            } else if kind == Binary::AShr {
                let a = bits(lhs);
                let shift = bits(rhs).value.min(u64::from(ty.bits() - 1));
                // If even the smallest shift leaves only sign bits,
                // all possible arithmetic shifts give the same word.
                let significant = ty.mask() & !low_mask(shift as u32);
                if a.known & significant == significant
                    && (a.value & significant == significant || a.value & significant == 0)
                {
                    local = Bits {
                        known: ty.mask(),
                        value: if a.value & significant == 0 {
                            0
                        } else {
                            ty.mask()
                        },
                    };
                }
            }
        }
        Op::Count { source, .. } => {
            let max = slots[source.0 as usize].0.bits();
            local.known |= ty.mask() & !low_mask(u8::BITS - max.leading_zeros());
        }
        _ => {}
    }
    debug_assert_eq!((local.value ^ prior.value) & local.known & prior.known, 0);
    let bits = Bits {
        known: local.known | prior.known,
        value: local.value | prior.value,
    };
    slots[v.0 as usize].1 = bits;
    if let Some(bits) = bits.concrete(ty) {
        return Op::Constant { bits };
    }
    op
}

pub(super) fn reduce(
    roots: &[Value],
    ops: &mut HashMap<Value, Op>,
    slots: &mut Vec<(Type, Bits)>,
    aliases: &mut HashMap<Value, Value>,
    budget: usize,
) -> (Stats, Relations) {
    let mut stats = Stats {
        available_ops: ops.len(),
        ..Stats::default()
    };
    let mut targets = roots.to_vec();
    let mut relations = Relations::default();
    for pass in 0..MAX_PASSES {
        let visit = order(&targets, ops);
        if pass == 0 {
            stats.slice_ops = visit.len();
        }
        // The first pass removes dead chains before local Boolean reasoning.
        // Never replace an already completed pass with a partial retry.
        if pass != 0
            && (visit.is_empty() || budget.saturating_sub(stats.work) < visit.len() * MAX_OP_COST)
        {
            break;
        }
        let before = visit.len();
        let changes = stats.column_rewrites;
        stats.passes += 1;
        relations = round(visit, ops, slots, aliases, &mut stats, budget);
        targets = roots.iter().map(|v| *aliases.get(v).unwrap_or(v)).collect();
        let live = order(&targets, ops).into_iter().collect::<HashSet<_>>();
        ops.retain(|v, _| live.contains(v));
        if stats.budget_cut || (pass > 1 && before == ops.len() && changes == stats.column_rewrites)
        {
            break;
        }
    }
    stats.reduced_ops = ops.len();
    (stats, relations)
}

fn round(
    visit: Vec<Value>,
    ops: &mut HashMap<Value, Op>,
    slots: &mut Vec<(Type, Bits)>,
    aliases: &mut HashMap<Value, Value>,
    stats: &mut Stats,
    budget: usize,
) -> Relations {
    let extra = budget.saturating_sub(stats.work + visit.len() * MAX_OP_COST);
    let mut logic = super::flow::BitRelations::new(extra / 2);
    // Give copy propagation and Boolean proofs a full pass before
    // allocating work to more expensive mixed arithmetic identities.
    let residual = stats.passes > 2 && visit.len() <= 512;
    logic.full_negations = residual;
    let remaining = if residual { extra / 3 } else { 0 };
    let mut columns = columns::Columns { remaining };
    let mut cases = cases::Cases::new(extra / 2 - remaining);
    let mut copies = bits::Copies::default();
    let mut algebra = Relations::default();
    let mut reuse = HashMap::new();
    let mut replacement = HashMap::new();
    for v in visit {
        let mut op = ops[&v];
        op.operands(|x| *x = *replacement.get(x).unwrap_or(x));
        let ty = slots[v.0 as usize].0;
        let cost = ty.bits() as usize + BASE_COST;
        if stats.work + cost > budget || !common(op) {
            stats.budget_cut |= stats.work + cost > budget;
            ops.insert(v, op);
            continue;
        }
        stats.work += cost;
        op.order_operands();
        op = linear::complement(op, ty, slots, ops);
        if let Op::Select { condition, yes, no } = op
            && ty == Type::I1
            && let Some(next) = shifted_zero(condition, yes, no, slots, ops)
        {
            replacement.insert(v, next);
            stats.bit_copies += 1;
            continue;
        }
        op = fold(v, op, slots);
        match op {
            binary_op!(kind @ (Binary::Mul | Binary::SMulHigh | Binary::UMulHigh), lhs, rhs) => {
                let extra = range::product(ty, kind, lhs, rhs, slots, ops);
                let prev = &mut slots[v.0 as usize].1;
                debug_assert_eq!((prev.value ^ extra.value) & prev.known & extra.known, 0);
                if extra.known & !prev.known != 0 {
                    stats.range_facts += 1;
                }
                prev.value |= extra.value;
                prev.known |= extra.known;
            }
            binary_op!(Binary::Eq, lhs, rhs)
                if range::fits(lhs, rhs, slots, ops) || range::fits(rhs, lhs, slots, ops) =>
            {
                stats.range_facts += 1;
                op = Op::Constant { bits: 1 };
            }
            _ => {}
        }
        let before = columns.remaining;
        let first_new = slots.len();
        let candidate = columns.reduce(v, op, ops, slots, &mut reuse);
        stats.column_work += before - columns.remaining;
        stats.work += before - columns.remaining;
        for i in first_new..slots.len() {
            let id = Value(i as u32);
            algebra.reduce(id, ty, ops[&id], slots, ops, stats);
        }
        if let Some(reduced) = candidate
            && reduced != Reduced::Op(op)
        {
            stats.column_rewrites += 1;
            match reduced {
                Reduced::Copy(id) => {
                    replacement.insert(v, id);
                    continue;
                }
                Reduced::Op(canonical) => op = canonical,
            }
        }
        let prior = logic.work();
        let equivalent = if stats.passes > 1 {
            let same = logic.apply(v, op, slots);
            if same.is_none() {
                op = logic.bypass_insert(v, op, ops);
            }
            same
        } else {
            None
        };
        stats.work += logic.work() - prior;
        stats.boolean_limit |= logic.limited;
        if stats.passes > 1 && equivalent.is_none() {
            let before = cases.remaining;
            stats.case_facts += usize::from(cases.apply(v, op, slots, ops));
            stats.work += before - cases.remaining;
        }
        let mut result = if let Some(prev) = equivalent {
            stats.boolean_copies += 1;
            Reduced::Copy(prev)
        } else if !matches!(op, Op::Not { .. } | Op::Constant { .. })
            && let Some(source) = logic.inverse(v)
        {
            stats.boolean_copies += 1;
            Reduced::Op(Op::Not {
                source: *replacement.get(&source).unwrap_or(&source),
            })
        } else {
            match op {
                binary_op!(kind @ (Binary::And | Binary::Or), lhs, rhs)
                    if subset(lhs, rhs, ops, &mut 16) =>
                {
                    Reduced::Copy(if kind == Binary::And { lhs } else { rhs })
                }
                binary_op!(kind @ (Binary::And | Binary::Or), lhs, rhs)
                    if subset(rhs, lhs, ops, &mut 16) =>
                {
                    Reduced::Copy(if kind == Binary::And { rhs } else { lhs })
                }
                Op::Select { condition, yes, no }
                    if yes == no || slots[condition.0 as usize].1.known == 1 =>
                {
                    Reduced::Copy(if slots[condition.0 as usize].1.value == 1 {
                        yes
                    } else {
                        no
                    })
                }
                _ => copies.reduce(v, op, slots, ops),
            }
        };
        if result != Reduced::Op(op) {
            stats.bit_copies += 1;
        }
        if let Reduced::Op(op) = result {
            result = algebra.reduce(v, ty, op, slots, ops, stats);
        }
        if let Reduced::Op(op) = result {
            let op = fold(v, op, slots);
            if let Some(&prior) = reuse.get(&(ty, op)) {
                stats.reused += 1;
                result = Reduced::Copy(prior);
            } else {
                reuse.insert((ty, op), v);
                ops.insert(v, op);
            }
        }
        if let Reduced::Copy(src) = result {
            let id = *replacement.get(&src).unwrap_or(&src);
            debug_assert_eq!(slots[id.0 as usize].0, ty);
            replacement.insert(v, id);
        }
    }
    let resolve = |v: &Value| *replacement.get(v).unwrap_or(v);
    for v in aliases.values_mut() {
        *v = resolve(v);
    }
    aliases.extend(replacement);
    algebra
}
