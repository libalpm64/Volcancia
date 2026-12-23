//! Last-use allocation for the destructive integer instructions selected
//! here. Try register-only schedules before optional bounded stack allocation.
use super::*;
use select::{Action, Plan, Step};
use std::fmt;

const BANK: [Location; 7] = [
    Location::Rax,
    Location::R10,
    Location::R11,
    Location::Rcx,
    Location::Rdx,
    Location::R8,
    Location::R9,
];

/// Keep existing API users on the strict no-spill contract.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum SpillPolicy {
    #[default]
    Forbid,
    Allow,
}

/// Each of at most five active procedures also has at most 64 eight-byte
/// locals and 32 bytes of outgoing shadow space. With alignment and return
/// addresses this keeps the whole call chain inside 4096 guest stack bytes.
pub const MAX_SPILL_SLOTS: usize = 32;

#[derive(Debug, Serialize, Default, PartialEq, Eq)]
pub struct SpillStats {
    pub slots: usize,
    pub stores: usize,
    pub reloads: usize,
}
#[derive(Debug, Serialize)]
pub struct Allocation {
    pub spills: SpillStats,
    pub rescheduled: bool,
    pub searched_states: usize,
    pub peak_gpr: usize,
    pub reused: usize,
    /// Register at definition (or entry). Reloads can choose a new register.
    pub homes: BTreeMap<Value, Location>,
}

#[derive(Debug)]
pub struct SpillRequired {
    pub value: Value,
    pub live: BTreeMap<Location, Value>,
}

impl fmt::Display for SpillRequired {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "would spill at {} with {} occupied volatile registers in this schedule",
            self.value,
            self.live.len()
        )
    }
}
impl std::error::Error for SpillRequired {}

pub(super) struct Transfer {
    pub value: Value,
    pub register: Location,
    pub slot: usize,
    pub reload: bool,
}

pub(super) struct Assigned {
    pub transfers: Vec<Transfer>,
    pub step: Step,
    pub clear_upper: bool,
    pub dest: Location,
    pub left: Option<Location>,
    pub right: Option<Location>,
}

/// Sethi-Ullman demand is a scheduling hint for shared DAGs. A second
/// last-use walk still validates the actual homes, including all fixed inputs.
/// Only pure selected nodes participate. Never swap the operands themselves.
fn pressure_order(plan: &Plan) -> Plan {
    let mut need: BTreeMap<Value, usize> = plan.inputs.keys().map(|&v| (v, 1)).collect();
    let mut definitions = BTreeMap::new();
    for &step in &plan.steps {
        let a = step.lhs.map_or(0, |v| need[&v]);
        let b = step.rhs.map_or(0, |v| need[&v]);
        let count = if step.lhs == step.rhs && step.lhs.is_some() {
            a
        } else if a == b {
            a + 1
        } else {
            a.max(b)
        };
        need.insert(step.value, count);
        definitions.insert(step.value, step);
    }
    let mut steps = Vec::with_capacity(plan.steps.len());
    let mut work = vec![(plan.result, false)];
    while let Some((id, done)) = work.pop() {
        let Some(&step) = definitions.get(&id) else {
            continue;
        };
        if done {
            steps.push(step);
            definitions.remove(&id);
            continue;
        }
        work.push((id, true));
        if let Some(a) = step.lhs {
            if let Some(b) = step.rhs {
                let (first, second) = if need[&a] >= need[&b] { (a, b) } else { (b, a) };
                work.push((second, false));
                work.push((first, false));
            } else {
                work.push((a, false));
            }
        }
    }
    Plan {
        inputs: plan.inputs.clone(),
        result: plan.result,
        exit: plan.exit,
        steps,
    }
}

// Small shared graphs can defeat tree ordering. Work backwards from the
// return, scheduling a definition only once all its consumers are placed.
// A placed set uniquely determines its live boundary, so memoize it.
// The bounds limit both memory and work even for adversarial expressions.
fn search(plan: &Plan) -> Option<(Plan, usize)> {
    const LIMIT: usize = 4096;
    let n = plan.steps.len();
    if n == 0 || n > 96 {
        return None;
    }
    let ids: BTreeMap<_, _> = plan
        .steps
        .iter()
        .map(|s| s.value)
        .chain(plan.inputs.keys().copied())
        .enumerate()
        .map(|(i, v)| (v, 1u128 << i))
        .collect();
    let mut consumers = vec![0u128; n + plan.inputs.len()];
    let mut deps = Vec::new();
    for (i, s) in plan.steps.iter().enumerate() {
        let lhs = s.lhs.map_or(0, |v| ids[&v]);
        let rhs = s.rhs.map_or(0, |v| ids[&v]);
        for bit in [lhs, rhs] {
            if bit != 0 {
                consumers[bit.trailing_zeros() as usize] |= 1u128 << i;
            }
        }
        deps.push((lhs, rhs));
    }
    let mut visited = std::collections::BTreeSet::new();
    let mut stack = vec![(0u128, ids[&plan.result], Vec::<usize>::new())];
    let mask = (1u128 << n) - 1;
    while let Some((placed, live, path)) = stack.pop() {
        if placed == mask {
            return Some((
                Plan {
                    inputs: plan.inputs.clone(),
                    result: plan.result,
                    exit: plan.exit,
                    steps: path.into_iter().rev().map(|i| plan.steps[i]).collect(),
                },
                visited.len(),
            ));
        }
        if visited.len() >= LIMIT {
            return None;
        }
        if !visited.insert(placed) {
            continue;
        }
        let mut candidates = live & mask;
        let mut options = vec![];
        while candidates != 0 {
            let i = candidates.trailing_zeros() as usize;
            candidates &= candidates - 1;
            if consumers[i] & !placed != 0 {
                continue;
            }
            let (lhs, rhs) = deps[i];
            let before = (live & !(1u128 << i)) | lhs | rhs;
            let reuse = lhs & !live != 0 || (commutes(plan.steps[i].action) && rhs & !live != 0);
            let peak = before.count_ones() as usize + usize::from(!reuse);
            if peak <= BANK.len() {
                options.push((peak, i, before));
            }
        }
        options.sort_unstable();
        for (_, i, before) in options.into_iter().rev() {
            let mut next = path.clone();
            next.push(i);
            stack.push((placed | (1u128 << i), before, next));
        }
    }
    None
}

fn commutes(action: Action) -> bool {
    matches!(
        action,
        Action::Binary("add" | "imul" | "and" | "or" | "xor", None)
    )
}

pub(super) fn assign(plan: &Plan, policy: SpillPolicy) -> Result<(Allocation, Vec<Assigned>)> {
    match strict(plan) {
        Err(e) if policy == SpillPolicy::Allow && e.is::<SpillRequired>() => {
            let (mut allocation, assigned) = scan(&pressure_order(plan), true)?;
            allocation.rescheduled = true;
            verify_transfers(plan, &allocation, &assigned)?;
            Ok((allocation, assigned))
        }
        other => other,
    }
}

// Replay SSA identities, independently of last-use analysis. A reload
// consumes its slot. Losing a still-needed register is detected at its
// next read, even when the concrete test inputs happen to be equal.
fn verify_transfers(plan: &Plan, report: &Allocation, assigned: &[Assigned]) -> Result<()> {
    let mut registers: Registers = plan.inputs.iter().map(|(&v, &r)| (r, v)).collect();
    let mut slots = vec![None; report.spills.slots];
    let mut stores = 0;
    let mut reloads = 0;
    for op in assigned {
        for t in &op.transfers {
            let slot = slots
                .get_mut(t.slot)
                .context("spill outside allocated area")?;
            if t.reload {
                ensure!(
                    slot.take() == Some(t.value),
                    "incorrect reload of {}",
                    t.value
                );
                registers.insert(t.register, t.value);
                reloads += 1;
            } else {
                ensure!(
                    slot.is_none() && registers.remove(&t.register) == Some(t.value),
                    "invalid spill of {}",
                    t.value
                );
                *slot = Some(t.value);
                stores += 1;
            }
        }
        let read = |reg: Option<Location>| {
            reg.map(|r| {
                registers
                    .get(&r)
                    .copied()
                    .context("read of missing register")
            })
            .transpose()
        };
        let pair = (read(op.left)?, read(op.right)?);
        let step = op.step;
        ensure!(
            pair == (step.lhs, step.rhs) || commutes(step.action) && pair == (step.rhs, step.lhs),
            "wrong register operands for {}",
            step.value
        );
        ensure!(
            Some(op.dest) != op.right || op.left == op.right,
            "destructive copy at {}",
            step.value
        );
        registers.insert(op.dest, step.value);
    }
    ensure!(
        registers.get(&report.homes[&plan.result]) == Some(&plan.result)
            && slots.iter().all(Option::is_none)
            && (stores, reloads) == (report.spills.stores, report.spills.reloads),
        "inconsistent final spill state"
    );
    Ok(())
}

fn strict(plan: &Plan) -> Result<(Allocation, Vec<Assigned>)> {
    match scan(plan, false) {
        Err(e) if e.is::<SpillRequired>() => {
            let (mut allocation, assignments) = match scan(&pressure_order(plan), false) {
                Err(e) if e.is::<SpillRequired>() => {
                    let Some((ordered, count)) = search(plan) else {
                        return Err(e);
                    };
                    let (mut report, assigned) = scan(&ordered, false)?;
                    report.searched_states = count;
                    (report, assigned)
                }
                result => result?,
            };
            allocation.rescheduled = true;
            Ok((allocation, assignments))
        }
        result => result,
    }
}

type Registers = BTreeMap<Location, Value>;

#[derive(Default)]
struct Stack {
    uses: BTreeMap<Value, Vec<usize>>,
    slots: BTreeMap<Value, usize>,
    available: std::collections::BTreeSet<usize>,
    stats: SpillStats,
}

impl Stack {
    // Neither input may be evicted, including while restoring the other
    // input. Each SSA value has exactly one home at every step boundary.
    fn acquire(
        &mut self,
        regs: &mut Registers,
        step: Step,
        i: usize,
        moves: &mut Vec<Transfer>,
    ) -> Result<Location> {
        if let Some(&free) = BANK.iter().find(|r| !regs.contains_key(r)) {
            return Ok(free);
        }
        let (&register, &value) = regs
            .iter()
            .filter(|&(_, &v)| Some(v) != step.lhs && Some(v) != step.rhs)
            .max_by_key(|&(_, &v)| {
                let uses = &self.uses[&v];
                uses[uses.partition_point(|&at| at <= i)]
            })
            .context("no unpinned spill victim")?;
        let slot = if let Some(slot) = self.available.pop_first() {
            slot
        } else {
            ensure!(
                self.stats.slots < MAX_SPILL_SLOTS,
                "spill area exceeds {MAX_SPILL_SLOTS} slots at {}",
                step.value
            );
            self.stats.slots += 1;
            self.stats.slots - 1
        };
        regs.remove(&register);
        ensure!(
            self.slots.insert(value, slot).is_none(),
            "duplicate spill for {value}"
        );
        self.stats.stores += 1;
        moves.push(Transfer {
            value,
            register,
            slot,
            reload: false,
        });
        Ok(register)
    }

    fn restore(
        &mut self,
        regs: &mut Registers,
        step: Step,
        i: usize,
        moves: &mut Vec<Transfer>,
    ) -> Result<()> {
        for value in step.lhs.into_iter().chain(step.rhs) {
            if let Some(slot) = self.slots.remove(&value) {
                let register = self.acquire(regs, step, i, moves)?;
                regs.insert(register, value);
                moves.push(Transfer {
                    value,
                    register,
                    slot,
                    reload: true,
                });
                self.available.insert(slot);
                self.stats.reloads += 1;
            }
        }
        Ok(())
    }
}

fn scan(plan: &Plan, allow_spills: bool) -> Result<(Allocation, Vec<Assigned>)> {
    let mut stack = Stack::default();
    let mut last = BTreeMap::new();
    for (i, step) in plan.steps.iter().enumerate() {
        for v in step.lhs.into_iter().chain(step.rhs) {
            last.insert(v, i);
            if allow_spills {
                stack.uses.entry(v).or_default().push(i);
            }
        }
    }
    last.insert(plan.result, plan.steps.len());
    let mut occupied: BTreeMap<_, _> = plan.inputs.iter().map(|(&v, &reg)| (reg, v)).collect();
    let mut report = Allocation {
        spills: SpillStats::default(),
        rescheduled: false,
        searched_states: 0,
        peak_gpr: occupied.len(),
        reused: 0,
        homes: plan.inputs.clone(),
    };
    // Prefer RAX along the last-use chain feeding the return. A narrow
    // view alone need not touch the upper bits until a consumer widens it.
    let mut preferred = std::collections::BTreeSet::from([plan.result]);
    for (i, step) in plan.steps.iter().enumerate().rev() {
        if preferred.contains(&step.value)
            && let Some(v) = step.lhs
            && last[&v] == i
        {
            preferred.insert(v);
        }
    }
    let mut views = std::collections::BTreeSet::new();
    let mut assignments = Vec::new();
    for (i, &step) in plan.steps.iter().enumerate() {
        let mut transfers = Vec::new();
        if allow_spills {
            stack.restore(&mut occupied, step, i, &mut transfers)?;
            report.peak_gpr = report.peak_gpr.max(occupied.len());
        }
        let reg = |v: Value| {
            occupied
                .iter()
                .find_map(|(&r, &id)| (v == id).then_some(r))
                .expect("resident operand")
        };
        let (mut left, mut right) = (step.lhs.map(reg), step.rhs.map(reg));
        let dying = |v: Value| last[&v] == i;
        let reuse_left = step.lhs.is_some_and(dying);
        // For two-address subtraction the right operand must remain
        // intact through the initial copy to the destination.
        let commute = commutes(step.action);
        let reuse_right = commute && step.rhs.is_some_and(dying);
        let free = BANK.iter().copied().find(|r| !occupied.contains_key(r));
        let clear_upper =
            matches!(step.action, Action::Widen) && step.lhs.is_some_and(|v| views.contains(&v));
        let prefer_return = free == Some(Location::Rax)
            && preferred.contains(&step.value)
            && (clear_upper
                || matches!(
                    step.action,
                    Action::Binary("imul", Some(_)) | Action::Address { .. }
                )
                || (step.ty == Type::I32 && !matches!(step.action, Action::Narrow)));
        let dest = if prefer_return {
            free
        } else if reuse_right && (!reuse_left || right == Some(Location::Rax)) {
            std::mem::swap(&mut left, &mut right);
            left
        } else if reuse_left {
            left
        } else {
            free
        };
        let dest = match dest {
            Some(reg) => reg,
            None if allow_spills => stack.acquire(&mut occupied, step, i, &mut transfers)?,
            None => {
                return Err(SpillRequired {
                    value: step.value,
                    live: occupied,
                }
                .into());
            }
        };
        if matches!(step.action, Action::Narrow) && Some(dest) == left {
            views.insert(step.value);
        }
        if Some(dest) == left {
            report.reused += 1;
        }
        occupied.retain(|_, id| !dying(*id));
        ensure!(
            occupied.insert(dest, step.value).is_none(),
            "live register collision at {}",
            step.value
        );
        report.homes.insert(step.value, dest);
        report.peak_gpr = report.peak_gpr.max(occupied.len());
        assignments.push(Assigned {
            transfers,
            step,
            clear_upper,
            dest,
            left,
            right,
        });
    }
    ensure!(
        occupied.len() == 1 && occupied.values().next() == Some(&plan.result),
        "invalid final allocation"
    );
    ensure!(
        stack.slots.is_empty() && stack.stats.stores == stack.stats.reloads,
        "unbalanced spill transfers"
    );
    report.spills = stack.stats;
    Ok((report, assignments))
}
