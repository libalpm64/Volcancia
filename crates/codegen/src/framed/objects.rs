//! Image-local, demand-driven effects for one borrowed Win64 argument.
//! Cache only relative fields. A binding to an actual frame never enters the cache.
use super::*;
use std::sync::{Arc, Mutex};

use provenance::Contract;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Escape {
    Borrowed,
    Returned(i32),
    Captured,
}
struct Effects {
    memory: Contract,
    escape: Escape,
}
type Key = (u32, usize, u8);
#[derive(Default)]
pub(in crate::framed) struct ObjectCache(Mutex<BTreeMap<Key, Option<Arc<Effects>>>>);
const ARGS: [usize; 4] = [1, 2, 8, 9];

impl ObjectCache {
    fn get(&self, a: &Analyzer<'_>, key: Key) -> Option<Arc<Effects>> {
        if let Some(hit) = self.0.lock().ok()?.get(&key) {
            return hit.clone();
        }
        // Never hold the lock while composing a child's summary.
        let result = self.extract(a, key).map(Arc::new);
        let mut cache = self.0.lock().ok()?;
        if cache.len() < 16384 {
            cache.insert(key, result.clone());
        }
        result
    }
    fn extract(&self, a: &Analyzer<'_>, (entry, arg, depth): Key) -> Option<Effects> {
        let g = a.at(entry).ok()?;
        if entry != g.range.begin_rva
            || !g.issues.is_empty()
            || g.exception.is_some()
            || g.blocks.len() > 128
        {
            return None;
        }
        let mut aliases = [None; 16];
        aliases[arg] = Some(0i32);
        // Keep incompatible pointer offsets in distinct partitions. Only
        // facts about the same bindings can meet at a block entry.
        let mut flow =
            Worklist::new((entry, aliases), Contract::default(), Contract::meet).coalesced();
        let mut left = 2048usize;
        let mut returned: Option<Effects> = None;
        let mut reachable = Contract::default();
        while let Some(key) = flow.pop() {
            let (pc, mut aliases) = key;
            let mut memory = flow.state(key);
            let b = g.blocks.iter().find(|b| b.begin_rva == pc)?;
            left = left.checked_sub(b.instructions.len())?;
            for (pos, loc) in b.instructions.iter().enumerate() {
                let i = &loc.instruction;
                if i.modifier.is_some() || i.repeat_width().is_some() {
                    return None;
                }
                if i.flow != Flow::Next && pos + 1 != b.instructions.len() {
                    return None;
                }
                match i.flow {
                    Flow::Return if i.mnemonic == "ret" && i.operands.is_empty() => break,
                    Flow::Conditional
                        if i.mnemonic.starts_with('j')
                            && !i.mnemonic.ends_with("cxz")
                            && i.direct_target().is_some() =>
                    {
                        break;
                    }
                    Flow::Jump if i.direct_target().is_some() => break,
                    Flow::Call => {
                        let target = u32::try_from(i.direct_target()?).ok()?;
                        let mut live = aliases
                            .iter()
                            .enumerate()
                            .filter_map(|(r, v)| v.map(|d| (r, d)));
                        let (r, at) = live.next()?;
                        if live.next().is_some() || !ARGS.contains(&r) {
                            return None;
                        }
                        let sub = self.get(a, (target, r, depth.checked_sub(1)?))?;
                        memory.compose(at, &sub.memory)?;
                        aliases[r] = None;
                        match sub.escape {
                            Escape::Borrowed => {}
                            Escape::Captured => {
                                return Some(Effects {
                                    memory,
                                    escape: Escape::Captured,
                                });
                            }
                            Escape::Returned(delta) => aliases[0] = Some(at.checked_add(delta)?),
                        }
                        break;
                    }
                    Flow::Next => {}
                    _ => return None,
                }
                let ops = i.operands.as_slice();
                if i.mnemonic == "nop" {
                    continue;
                }
                if let (
                    "mov",
                    [
                        dst @ Register { bits: 64, .. },
                        src @ Register { bits: 64, .. },
                    ],
                ) = (i.mnemonic, ops)
                {
                    let d = reg(*dst)?;
                    if d == 4 {
                        return None;
                    }
                    aliases[d] = aliases[reg(*src)?];
                    continue;
                }
                if let ("lea", [dst @ Register { bits: 64, .. }, base_mem!(name, disp, _)]) =
                    (i.mnemonic, ops)
                {
                    let d = reg(*dst)?;
                    if d == 4 {
                        return None;
                    }
                    aliases[d] = match aliases[integer_view(name, 64)?.0] {
                        Some(x) => Some(x.checked_add(*disp)?),
                        None => None,
                    };
                    continue;
                }
                if let ("mov", [Memory { .. }, src @ Register { .. }]) = (i.mnemonic, ops)
                    && aliases[reg(*src)?].is_some()
                {
                    return Some(Effects {
                        memory,
                        escape: Escape::Captured,
                    });
                }
                if let Some(base_mem!(base, disp, bits)) = slots::memory_operand(i)
                    && let Some(origin) = aliases[integer_view(base, 64)?.0]
                {
                    if !matches!(bits, 8 | 16 | 32 | 64) {
                        return None;
                    }
                    let write = match (i.mnemonic, ops) {
                        ("mov", [Memory { .. }, Register { .. } | Operand::Immediate { .. }]) => {
                            true
                        }
                        (
                            "mov" | "movzx" | "movsx" | "movsxd",
                            [dst @ Register { bits: 32 | 64, .. }, Memory { .. }],
                        ) => {
                            let d = reg(*dst)?;
                            if d == 4 {
                                return None;
                            }
                            aliases[d] = None;
                            false
                        }
                        (
                            "cmp" | "test",
                            [Memory { .. }, Operand::Immediate { .. } | Register { .. }]
                            | [Register { .. }, Memory { .. }],
                        ) => false,
                        _ => return None,
                    };
                    memory.record(origin.checked_add(disp)?, bits / 8, write)?;
                    continue;
                }
                let (uses, defs) = structural::effects(i);
                for (r, alias) in aliases.iter_mut().enumerate() {
                    if alias.is_some() && uses & (1 << r) != 0 {
                        return None;
                    }
                    if defs & (1 << r) != 0 {
                        *alias = None
                    }
                }
            }
            // A non-returning path may still read, write or capture.
            // Keep those effects separate from normal-exit guarantees.
            reachable.meet(&memory);
            if reachable.0.len() > 1024 {
                return None;
            }
            let last = &b.instructions.last()?.instruction;
            let edges = b.edges.iter().filter(|e| e.kind != cfg::EdgeKind::Call);
            match last.flow {
                Flow::Return => {
                    if !b.edges.is_empty() {
                        return None;
                    }
                    let escape = aliases[0].map_or(Escape::Borrowed, Escape::Returned);
                    if let Some(prev) = &mut returned {
                        if prev.escape != escape {
                            return None;
                        }
                        prev.memory.meet(&memory);
                    } else {
                        returned = Some(Effects { memory, escape });
                    }
                    continue;
                }
                Flow::Call | Flow::Next | Flow::Jump | Flow::Conditional => {}
                _ => return None,
            }
            let kinds: &[cfg::EdgeKind] = match last.flow {
                Flow::Conditional => &[cfg::EdgeKind::Fallthrough, cfg::EdgeKind::Taken],
                Flow::Jump => &[cfg::EdgeKind::Jump],
                Flow::Call => &[cfg::EdgeKind::Continuation],
                _ => &[cfg::EdgeKind::Fallthrough],
            };
            if edges.clone().count() != kinds.len() {
                return None;
            }
            for kind in kinds {
                let edge = edges.clone().find(|e| e.kind == *kind)?;
                if edge.resolution != cfg::Resolution::Block {
                    return None;
                }
                let next = u32::try_from(edge.target_rva?).ok()?;
                if matches!(kind, cfg::EdgeKind::Jump | cfg::EdgeKind::Taken) {
                    if last.direct_target() != Some(i64::from(next)) {
                        return None;
                    }
                } else if next != b.end_rva {
                    return None;
                }
                flow.send((next, aliases), &memory);
                if flow.len() > 256 {
                    return None;
                }
            }
        }
        let mut result = returned?;
        for (n, v) in reachable.0 {
            let dst = result.memory.0.entry(n).or_default();
            dst.required |= v.required;
            dst.may_write |= v.may_write;
        }
        Some(result)
    }

    // A temporary address in a volatile argument is a borrow only when
    // the entire, closed callee access set misses the protected slot.
    pub(super) fn disjoint_borrow(
        &self,
        a: &Analyzer<'_>,
        tail: &[cfg::Located],
        base: i32,
        slot: i32,
    ) -> bool {
        let [lea, setup @ .., call] = tail else {
            return false;
        };
        let Some(r) = lea.instruction.operands.first().copied().and_then(reg) else {
            return false;
        };
        if !ARGS.contains(&r) || !matches!(lea.instruction.operands[0], Register { bits: 64, .. }) {
            return false;
        }
        // Do not follow copies or transformations between the address
        // definition and the call. A full overwrite ends this temporary.
        for loc in setup {
            if loc.instruction.flow != Flow::Next {
                return false;
            }
            let (reads, defs) = structural::effects(&loc.instruction);
            if reads & (1 << r) != 0 {
                return false;
            }
            if defs & (1 << r) != 0 {
                return true;
            }
        }
        let Some(target) = call
            .instruction
            .direct_target()
            .and_then(|v| u32::try_from(v).ok())
        else {
            return false;
        };
        if call.instruction.flow != Flow::Call || call.instruction.modifier.is_some() {
            return false;
        }
        self.get(a, (target, r, 3)).is_some_and(|e| {
            e.escape == Escape::Borrowed
                && e.memory.0.keys().all(|n| {
                    base.checked_add(*n)
                        .and_then(|at| {
                            at.checked_add(1)
                                .map(|end| !provenance::overlaps(slot, at, end))
                        })
                        .unwrap_or(false)
                })
        })
    }

    pub(super) fn apply(
        &self,
        a: &Analyzer<'_>,
        target: u32,
        frame: &Frame,
        regs: &State,
        inputs: &Inputs,
        result: &mut Summary,
    ) {
        if [0, 10, 11].iter().any(|&r| regs[r] != Origin::Other) {
            return;
        }
        let mut bound = Contract::default();
        for arg in ARGS {
            let base = match regs[arg] {
                Origin::Other => continue,
                Origin::Stack(offset) => offset,
                Origin::Mixed
                | Origin::PairedChoice
                | Origin::MaybeStack(_)
                | Origin::LocalChoice(..) => return,
            };
            let Some(e) = self.get(a, (target, arg, 3)) else {
                return;
            };
            if e.escape != Escape::Borrowed || bound.overlay(base, &e.memory).is_none() {
                return;
            }
        }
        if bound.0.is_empty() {
            return;
        }
        let mut live = inputs.clone();
        let mut written = Inputs::default();
        for (&lo, fact) in &bound.0 {
            let Some(hi) = lo.checked_add(1) else { return };
            if lo < 32 - frame.size() || !frame.owns_local(lo, hi) {
                return;
            }
            if fact.required
                && !inputs
                    .0
                    .get(&(lo >> 6))
                    .is_some_and(|bits| bits & (1 << (lo & 63)) != 0)
            {
                return;
            }
            if fact.may_write {
                live.2.store(lo, hi)
            }
            if fact.defined {
                written.write(frame, lo, hi)
            }
            if fact.observed {
                live.2.load(lo, hi)
            }
        }
        result.initialized.include(&written);
        result.writes.include(&written);
        result.initialized.2 = live.2.returned(&result.initialized.0);
    }
}
