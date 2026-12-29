//! Track dword and qword indices across explicit stores and reloads.
//! These facts bound an address only. They never establish initialization.
use super::*;

#[derive(Clone, Default, PartialEq, Eq)]
struct Facts {
    regs: State,
    // The same address may be tested at different widths. A reload
    // requires an exact key, while writes invalidate all overlapping keys.
    slots: BTreeMap<(i32, u16), Span>,
    revisions: u8,
}

impl Facts {
    fn merge(&mut self, other: &Self, local: bool) -> bool {
        // Unrelated recurrences can otherwise consume the entire budget
        // before the next loop. Drop only facts still growing at this key.
        let widen = local && self.revisions >= 32;
        let mut changed = false;
        for (r, next) in self.regs.iter_mut().zip(other.regs) {
            let mut joined = r.zip(next).map(|(x, y)| x.join(y));
            if widen && joined != *r {
                joined = None;
            }
            changed |= *r != joined;
            *r = joined;
        }
        self.slots.retain(|at, span| {
            if let Some(v) = other.slots.get(at) {
                let joined = span.join(*v);
                if widen && joined != *span {
                    changed = true;
                    return false;
                }
                changed |= joined != *span;
                *span = joined;
                true
            } else {
                changed = true;
                false
            }
        });
        if local && changed {
            self.revisions = self.revisions.saturating_add(1);
        }
        changed
    }

    // Over-approximate every byte a store could touch. An unknown
    // address invalidates every tracked slot, even for a one-byte store.
    fn store_range(&self, op: Operand) -> Option<(i64, i64)> {
        let Memory {
            base: Some("rsp"),
            index,
            scale,
            displacement,
            bits,
            address_bits: 64,
            segment: None,
        } = op
        else {
            return None;
        };
        if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
            return None;
        }
        let x = match index {
            None => Span::one(0),
            Some(name) => {
                self.regs[integer_view(name, 64)?.0]?.scale(u64::from(scale), i64::MAX as u64)?
            }
        };
        let start = i64::from(displacement);
        Some((
            start.checked_add(x.lo as i64)?,
            start
                .checked_add(x.hi as i64)?
                .checked_add(i64::from(bits / 8))?,
        ))
    }

    fn step(&mut self, i: &Decoded, wide: bool) {
        let ops = i.operands.as_slice();
        if i.flow == Flow::Call {
            self.slots.clear();
        } else if i.flow == Flow::Next {
            if i.modifier.is_some()
                || !(ops::integer(i.mnemonic)
                    || matches!(
                        i.mnemonic,
                        "cmp"
                            | "test"
                            | "nop"
                            | "imul"
                            | "cdqe"
                            | "cdq"
                            | "cqo"
                            | "mul"
                            | "div"
                            | "idiv"
                    )
                    || i.mnemonic.starts_with("cmov")
                    || i.mnemonic.starts_with("set")
                    || slots::caller_vector_move(i.mnemonic)
                    || ops::scalar_sse(i.mnemonic))
                || ops.first().is_some_and(|o| reg_num(*o) == Some(4))
            {
                self.slots.clear();
            } else if !matches!(i.mnemonic, "cmp" | "test" | "nop")
                && let [dst @ Memory { .. }, ..] = ops
            {
                if let Some((lo, hi)) = self.store_range(*dst) {
                    self.slots.retain(|&(at, w), _| {
                        i64::from(at) + i64::from(w / 8) <= lo || i64::from(at) >= hi
                    });
                } else {
                    self.slots.clear();
                }
                if let [base_mem!("rsp", at, width), src] = ops
                    && (*width == 32 || (wide && *width == 64))
                    && i.mnemonic == "mov"
                    && let Some(v) = read(*src, &self.regs)
                    && (*width == 64 || v.hi <= u64::from(u32::MAX))
                {
                    self.slots.insert((*at, *width), v);
                }
            }
        }
        // The smallest difference is obtained at the largest subtrahend.
        // A possible wrap drops the refinement, leaving the general transfer.
        if i.flow == Flow::Next
            && i.modifier.is_none()
            && i.mnemonic == "sub"
            && let [
                dst @ Register { bits: 64, .. },
                src @ Register { bits: 64, .. },
            ] = ops
            && let Some(r) = reg_num(*dst)
            && let Some(a) = read(*dst, &self.regs)
            && let Some(b) = read(*src, &self.regs)
            && let Some(lo) = a.lo.checked_sub(b.hi)
        {
            let hi = a.hi - b.lo;
            self.regs[usize::from(r)] = Some(Span {
                lo,
                hi,
                step: u64::from(hi != lo),
            });
            return;
        }
        step(i, &mut self.regs, true);
        if i.flow == Flow::Next
            && i.modifier.is_none()
            && let [dst @ Register { bits, .. }, base_mem!("rsp", at, width)] = ops
            && let Some(r) = reg_num(*dst)
            && let Some(&v) = self.slots.get(&(*at, *width))
        {
            match (i.mnemonic, bits, width) {
                ("mov", 32, 32) | ("mov", 64, 64) => self.regs[r as usize] = Some(v),
                ("movsxd", 64, 32) => self.regs[r as usize] = v.nonnegative_dword(),
                _ => {}
            }
        }
    }

    // A guarded dword recurrence can take hundreds of visits to converge.
    // At the guard widen its upper endpoint to the comparison threshold.
    // Only expand a known span. Later predecessors, including wraparound
    // and unknown writes, must still flow through the normal merge.
    fn widen_guard(&mut self, b: &cfg::Block) {
        let [.., cmp, jump] = b.instructions.as_slice() else {
            return;
        };
        let i = &cmp.instruction;
        let j = &jump.instruction;
        if i.mnemonic != "cmp"
            || i.modifier.is_some()
            || j.flow != Flow::Conditional
            || j.modifier.is_some()
            || !matches!(
                j.mnemonic,
                "ja" | "jbe" | "jae" | "jb" | "jg" | "jle" | "jge" | "jl"
            )
        {
            return;
        }
        let [base_mem!("rsp", at, 32), other] = i.operands.as_slice() else {
            return;
        };
        if let Some(limit) = read(*other, &self.regs).and_then(Span::nonnegative_dword)
            && let Some(counter) = self.slots.get_mut(&(*at, 32))
            && counter.hi < limit.hi
        {
            counter.hi = limit.hi;
            counter.step = 1;
        }
    }

    // Unsigned guards can bound an arbitrary word. A signed upper
    // guard also admits negatives, so both inputs must already be
    // nonnegative before it can justify an unsigned address bound.
    fn refine_edge(&mut self, b: &cfg::Block, kind: EdgeKind) -> bool {
        let [.., cmp, j] = b.instructions.as_slice() else {
            return true;
        };
        let (i, j) = (&cmp.instruction, &j.instruction);
        if i.mnemonic != "cmp"
            || i.modifier.is_some()
            || j.flow != Flow::Conditional
            || j.modifier.is_some()
            || !matches!(kind, EdgeKind::Taken | EdgeKind::Fallthrough)
        {
            return true;
        }
        // A bounds-failure path can call a helper that would clobber
        // the slot. Ignore that edge only when the full stored qword
        // makes the adjacent unsigned branch impossible. Any later
        // widening at the join replays the comparison with the new facts.
        if let [base_mem!("rsp", at, 64), rhs] = i.operands.as_slice()
            && let Some(x) = self.slots.get(&(*at, 64))
            && let Some(limit) = imm(*rhs)
        {
            return match (j.mnemonic, kind == EdgeKind::Taken) {
                ("jae", true) | ("jb", false) => x.hi >= limit,
                ("jae", false) | ("jb", true) => x.lo < limit,
                ("ja", true) | ("jbe", false) => x.hi > limit,
                ("ja", false) | ("jbe", true) => x.lo <= limit,
                _ => true,
            };
        }
        // The load and comparison must be adjacent and in the same block.
        // A strict unsigned upper guard at or below 2^31 excludes negative
        // sign-extended dwords. No initialization or alias fact is inferred.
        if let [.., load, _, _] = b.instructions.as_slice()
            && load.instruction.mnemonic == "movsxd"
            && load.instruction.modifier.is_none()
            && let [dst @ Register { bits: 64, .. }, base_mem!("rsp", at, 32)] =
                load.instruction.operands.as_slice()
            && reg_num(*dst).is_some_and(|r| r != 4)
            && let [tested, limit] = i.operands.as_slice()
            && tested == dst
            && let Some(n) = imm(*limit)
            && (1..=1 << 31).contains(&n)
            && matches!(
                (j.mnemonic, kind == EdgeKind::Taken),
                ("jb", true) | ("jae", false)
            )
        {
            let span = self.slots.entry((*at, 32)).or_insert(Span::cap(n - 1));
            if span.lo < n && span.hi >= n {
                span.hi = n - 1;
                span.step = u64::from(span.hi != span.lo);
            }
            return true;
        }
        let [base_mem!("rsp", at, 32), arg] = i.operands.as_slice() else {
            return true;
        };
        let Some(limit) = read(*arg, &self.regs) else {
            return true;
        };
        let mut span = self
            .slots
            .get(&(*at, 32))
            .copied()
            .unwrap_or(Span::cap(u32::MAX.into()));
        let signed = span.nonnegative_dword().is_some() && limit.nonnegative_dword().is_some();
        let bound = match (j.mnemonic, kind == EdgeKind::Taken) {
            ("jb", true) | ("jae", false) => limit.hi.checked_sub(1),
            ("jbe", true) | ("ja", false) => Some(limit.hi),
            ("jl", true) | ("jge", false) if signed => limit.hi.checked_sub(1),
            ("jle", true) | ("jg", false) if signed => Some(limit.hi),
            _ => None,
        };
        if let Some(hi) = bound
            && hi >= span.lo
            && hi < span.hi
        {
            span.hi = hi;
            span.step = u64::from(hi != span.lo);
            self.slots.insert((*at, 32), span);
        }
        true
    }
}

// The key affects precision only. Every edge is still propagated.
// Once a partition saturates, all later visits share a single state.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Phase {
    head: u32,
    latch: u32,
    visits: u16,
}

#[derive(Clone, Copy)]
pub(super) enum Partition {
    Merged,
    Guarded,
    Global,
    Local,
    Outer,
}

impl Phase {
    fn advance(self, mode: Partition, at: u32, target: u32, limit: u16) -> Self {
        match mode {
            Partition::Merged | Partition::Guarded => Self::default(),
            Partition::Global => Self {
                visits: (self.visits + u16::from(target <= at)).min(8),
                ..self
            },
            // Track the current backward edge, not the total number of
            // iterations since function entry. Leaving its address range
            // merges all histories. No reducibility assumption is needed.
            Partition::Local if target <= at => Self {
                head: target,
                latch: at,
                visits: if (self.head, self.latch) == (target, at) {
                    (self.visits + 1).min(16)
                } else {
                    1
                },
            },
            Partition::Outer => Self {
                head: target,
                latch: at,
                visits: (self.visits + 1).min(limit),
            },
            Partition::Local if target > self.latch => Self::default(),
            Partition::Local => self,
        }
    }
}

pub(super) fn solve(g: &cfg::Graph, mode: Partition) -> Option<BTreeMap<u32, (u64, u64)>> {
    solve_inner(g, mode, &BTreeMap::new())
}

pub(super) fn guarded(
    g: &cfg::Graph,
    limits: &BTreeMap<u32, Span>,
) -> Option<BTreeMap<u32, (u64, u64)>> {
    solve_inner(g, Partition::Guarded, limits)
}
fn solve_inner(
    g: &cfg::Graph,
    mode: Partition,
    limits: &BTreeMap<u32, Span>,
) -> Option<BTreeMap<u32, (u64, u64)>> {
    if g.exception.is_some()
        || !g.issues.is_empty()
        || g.edges()
            .any(|e| e.resolution == Resolution::Indirect && e.kind != EdgeKind::Call)
    {
        return None;
    }
    let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
    // Restrict this retry to one loop enclosing a frame index. Later
    // unrelated loops must not consume the same iteration counter.
    let outer = if matches!(mode, Partition::Outer) {
        let site = g
            .instructions()
            .find(|l| {
                matches!(
                    slots::memory_operand(&l.instruction),
                    Some(Memory {
                        base: Some("rbp" | "rsp"),
                        index: Some(_),
                        ..
                    })
                )
            })?
            .rva;
        Some(g.blocks.iter().find_map(|b| {
            let l = b.instructions.last()?;
            if l.instruction.flow != Flow::Conditional || l.rva < site {
                return None;
            }
            let head = u32::try_from(l.instruction.direct_target()?).ok()?;
            (head <= site && head <= b.begin_rva).then_some((b.begin_rva, head))
        })?)
    } else {
        None
    };
    // The compare is only a precision hint. It never removes an edge.
    // Merge all later visits at the limit under the same worklist budget.
    let limit = outer
        .and_then(|(latch, _)| {
            let [.., cmp, branch] = blocks.get(&latch)?.instructions.as_slice() else {
                return None;
            };
            let [Register { bits: 32 | 64, .. }, rhs] = cmp.instruction.operands.as_slice() else {
                return None;
            };
            if cmp.instruction.mnemonic != "cmp"
                || !matches!(branch.instruction.mnemonic, "jl" | "jle" | "jb" | "jbe")
            {
                return None;
            }
            u16::try_from(imm(*rhs)?).ok()
        })
        // Twenty distinct passes cover the decimal digits of a u64 when
        // the back edge tests a quotient instead of an immediate limit.
        .unwrap_or(20)
        .clamp(16, 512);
    let mut flow = Worklist::new(
        (g.range.begin_rva, Phase::default()),
        Facts::default(),
        |a, b| {
            a.merge(
                b,
                matches!(
                    mode,
                    Partition::Local | Partition::Outer | Partition::Guarded
                ),
            )
        },
    )
    .coalesced();
    let mut budget = SOLVE_BUDGET;
    // Join all visits, including an unknown result from any one path.
    // A budget failure discards the entire map before publication.
    let mut bounds: BTreeMap<u32, Option<Span>> = BTreeMap::new();
    while let Some((at, pass)) = flow.pop() {
        let b = blocks.get(&at)?;
        let mut state = flow.state((at, pass));
        let mut prior = [None; 16];
        for (pos, l) in b.instructions.iter().enumerate() {
            budget = budget.checked_sub(1 + state.slots.len())?;
            if pos + 3 == b.instructions.len() {
                prior = state.regs;
            }
            let i = &l.instruction;
            let index = match slots::memory_operand(i) {
                Some(Memory {
                    base: Some("rsp" | "rbp"),
                    index,
                    ..
                }) => index,
                _ if matches!(mode, Partition::Outer)
                    && i.mnemonic == "add"
                    && i.modifier.is_none() =>
                {
                    match i.operands.as_slice() {
                        [Register { bits: 64, .. }, Register { name, bits: 64 }] => Some(*name),
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(name) = index {
                let span = match integer_view(name, 64) {
                    Some((r, 0)) => state.regs[r],
                    _ => None,
                };
                bounds
                    .entry(l.rva)
                    .and_modify(|old| {
                        *old = old.zip(span).map(|(x, y)| x.join(y));
                    })
                    .or_insert(span);
            }
            // Preserve the budgets and results of the earlier dword passes.
            state.step(&l.instruction, matches!(mode, Partition::Guarded));
            if l.instruction.flow == Flow::Call
                && let Some(v) = limits.get(&l.rva)
            {
                state.regs[0] = Some(*v);
            }
        }
        if matches!(mode, Partition::Guarded) {
            state.widen_guard(b);
        }
        for e in &b.edges {
            if e.resolution != Resolution::Block || e.kind == EdgeKind::Call {
                continue;
            }
            budget = budget.checked_sub(16 + state.slots.len())?;
            let mut next = state.clone();
            next.revisions = 0;
            if !next.refine_edge(b, e.kind) {
                continue;
            }
            // A memory-derived span may have holes. Forget the stride
            // before branch refinement shifts its lower endpoint.
            for span in next.regs.iter_mut().flatten() {
                span.step = u64::from(span.lo != span.hi);
            }
            if constrain(b, e.kind, &mut next.regs, &prior, true) {
                let target = u32::try_from(e.target_rva?).ok()?;
                let phase = match mode {
                    Partition::Outer
                        if pass.visits > 0
                            && pass.latch == at
                            && e.kind == EdgeKind::Fallthrough =>
                    {
                        Phase::default()
                    }
                    Partition::Outer if outer != Some((at, target)) => pass,
                    _ => pass.advance(mode, at, target, limit),
                };
                flow.send((target, phase), &next);
            }
        }
    }
    Some(
        bounds
            .into_iter()
            .filter_map(|(pc, span)| span.map(|v| (pc, (v.lo, v.hi))))
            .collect(),
    )
}
