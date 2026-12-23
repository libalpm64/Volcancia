//! Union of modeled effects up to a particular exit, excluding that exit
//! itself. A loop contributes its sites once. Unknown calls stay visible.
use super::*;
use flow::calls::{AccessKind, CallStatus, Expression};

// Track the final byte writes of a single straight-line call. A summary
// term is local to this call. A later write must kill earlier copies even
// if it overlaps just one byte. Record only reads above the caller's frame.
fn copies(ix: &Index<'_>, at: u32) -> Option<BTreeMap<i64, i64>> {
    use AccessKind::*;
    let call = &ix.control.calls[&at];
    if call.status != CallStatus::Summarized
        || call.memory_barrier.is_some()
        || call.returns.len() != 1
        || call.return_guard.is_some()
        || call.accesses.len() > 512
    {
        return None;
    }
    let mut live = BTreeMap::new();
    for (i, a) in call.accesses.iter().enumerate() {
        if a.guard.is_some() || a.call_path.len() != 1 {
            return None;
        }
        match a.kind {
            AtomicRead | AtomicWrite | Fence => return None,
            Read | CheckReturn => continue,
            PushReturn | Write => {}
        }
        let dst = *ix.ev.call_slots.get(&(at, i))?;
        let source = || {
            let term = call.terms.get(a.term?.0 as usize)?;
            let Expression::Read {
                access,
                caller_store: None,
            } = term.source
            else {
                return None;
            };
            let read = call.accesses.get(access)?;
            let offset = *ix.ev.call_slots.get(&(at, access))?;
            (a.kind == Write
                && access < i
                && read.kind == Read
                && read.term == a.term
                && read.bytes == a.bytes
                && term.ty.bits() / 8 == a.bytes
                && offset >= 0)
                .then_some(offset)
        };
        let src = source();
        for j in 0..i64::from(a.bytes) {
            let pos = dst.checked_add(j)?;
            live.remove(&pos);
            if let Some(x) = src {
                live.insert(pos, x.checked_add(j)?);
            }
        }
    }
    Some(live)
}

fn ranges(bytes: BTreeMap<i64, i64>) -> Vec<Json> {
    let mut runs = Vec::<(i64, i64, i64)>::new();
    for (dst, src) in bytes {
        if let Some((d, s, n)) = runs.last_mut()
            && d.checked_add(*n) == Some(dst)
            && s.checked_add(*n) == Some(src)
        {
            *n += 1;
        } else {
            runs.push((dst, src, 1))
        }
    }
    runs.into_iter()
        .map(|(dst, src, n)| json!({"source":src,"destination":dst,"bytes":n}))
        .collect()
}

fn outgoing(ix: &Index<'_>, goal: u32) -> Option<Json> {
    let g = ix.control;
    let b = &ix.f.blocks[&goal];
    let Exit::UnknownTarget { site } = &b.exit else {
        return None;
    };
    if site.frontier.transfer != Transfer::IndirectCall || site.condition.is_some() {
        return None;
    }
    let &[edge] = g.incoming[&goal].as_slice() else {
        return None;
    };
    let at = g.edges[edge].from;
    let call = g.calls.get(&at)?;
    let sp = *ix.ev.transfer_rsp.get(&goal)?;
    if b.definitions.iter().any(|d| {
        matches!(
            d.op,
            Op::Store { .. }
                | Op::LFence
                | Op::Load {
                    range: RangeTag::Atomic(_),
                    ..
                }
        )
    }) {
        return None;
    }
    let map = copies(ix, at)?;
    let mut args = Vec::new();
    // Windows x64 stack argument five starts at pre-call RSP + 32.
    // These are copied locations, never a guess about the prototype.
    for (&dst, &src) in &map {
        if src >= 40
            && src % 8 == 0
            && dst.checked_sub(sp) == Some(src - 8)
            && (0..8).all(|i| map.get(&dst.wrapping_add(i)).copied() == src.checked_add(i))
        {
            args.push(src / 8);
        }
    }
    if map.is_empty() {
        return None;
    }
    Some(
        json!({"copied_by":addr(call.site),"pre_call_rsp":sp,"ranges":ranges(map),
        "same_position_stack_slots":args,
        "scope":"Source, destination and pre-call RSP use entry RSP coordinates. Slot numbers follow Windows x64 integer argument positions. Callee usage is unknown."}),
    )
}

#[derive(Default, Serialize)]
struct Accesses {
    below_rsp: usize,
    at_or_above_rsp: usize,
    unlocated: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    exceptions: Vec<Json>,
}

impl Accesses {
    fn record(&mut self, site: u32, call: Option<u32>, offset: Option<i64>, width: u8) {
        match offset.and_then(|x| x.checked_add(i64::from(width))) {
            Some(end) if end <= 0 => {
                self.below_rsp += 1;
                return;
            }
            Some(_) => self.at_or_above_rsp += 1,
            None => self.unlocated += 1,
        }
        if self.exceptions.len() < 16 {
            self.exceptions.push(json!({"site":addr(site),"through_call":call.map(addr),"offset":offset,"bytes":width}));
        }
    }
}

pub(super) fn before(ix: &Index<'_>, site: u32, stack: &Json, budget: &mut usize) -> Option<Json> {
    let g = ix.control;
    let mut blocks = ix.f.blocks.iter().filter(|(_, b)| b.exit_rva == site);
    let (&goal, _) = blocks.next()?;
    if blocks.next().is_some() || !g.incoming[&g.entry].is_empty() {
        return None;
    }
    let mut loads = Accesses::default();
    let mut stores = Accesses::default();
    let mut opaque = BTreeSet::new();
    let mut direct = BTreeSet::new();
    let mut fences = 0;
    let mut atomics = 0;
    let visited = crate::ir::dataflow::closure(vec![goal], |at, pending| {
        let b = &ix.f.blocks[&at];
        *budget = budget.checked_sub(b.definitions.len() + g.incoming[&at].len() + 1)?;
        for d in &b.definitions {
            let (group, range) = match d.op {
                Op::Store { range, .. } => (&mut stores, range),
                Op::Load { range, .. } => (&mut loads, range),
                Op::LFence => {
                    fences += 1;
                    continue;
                }
                _ => continue,
            };
            if matches!(range, RangeTag::Atomic(_)) {
                atomics += 1;
            }
            let offset = ix.ev.slots.get(&d.value).copied().or_else(|| {
                stack["reads"].get(d.value.0.to_string())?["entry_rsp_offset"].as_i64()
            });
            group.record(d.rva, None, offset, d.ty.bits() / 8);
        }
        if at != goal {
            match &b.exit {
                Exit::UnknownTarget { .. } => {
                    opaque.insert(addr(b.exit_rva));
                }
                Exit::Call { .. } => {
                    let call = g.calls.get(&at)?;
                    if !call.summarized() || !call.cycles.is_empty() {
                        opaque.insert(addr(call.site));
                    } else {
                        direct.insert(addr(call.site));
                        *budget = budget.checked_sub(call.accesses.len())?;
                        for (i, a) in call.accesses.iter().enumerate() {
                            use AccessKind::*;
                            if matches!(a.kind, AtomicRead | AtomicWrite) {
                                atomics += 1;
                            }
                            let group = match a.kind {
                                Read | AtomicRead | CheckReturn => &mut loads,
                                Write | AtomicWrite | PushReturn => &mut stores,
                                Fence => {
                                    fences += 1;
                                    continue;
                                }
                            };
                            group.record(
                                a.site,
                                Some(call.site),
                                ix.ev.call_slots.get(&(at, i)).copied(),
                                a.bytes,
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        for &id in &g.incoming[&at] {
            let edge = g.edges[id];
            if edge.from == goal {
                return None;
            }
            pending.push(edge.from);
        }
        Some(())
    })?;
    if !visited.contains(&g.entry) {
        return None;
    }
    let confined = opaque.is_empty() && stores.unlocated == 0 && stores.at_or_above_rsp == 0;
    let mut groups = BTreeMap::<Vec<(i64, i64)>, Vec<String>>::new();
    if confined && fences == 0 && atomics == 0 {
        for &at in &visited {
            if let Some(call) = g.calls.get(&at)
                && let Some(map) = copies(ix, at)
                && !map.is_empty()
            {
                groups
                    .entry(map.into_iter().collect())
                    .or_default()
                    .push(addr(call.site));
            }
        }
    }
    let forwarding = if groups.is_empty() {
        None
    } else {
        outgoing(ix, goal)
    };
    let groups = groups
        .into_iter()
        .map(|(pairs, sites)| json!({"sites":sites,"ranges":ranges(pairs.into_iter().collect())}))
        .collect::<Vec<_>>();
    Some(
        json!({"blocks":visited.len(),"summarized_calls":direct,"open_transfers":opaque,
        "writes_confined_below_entry_rsp":confined,"stack_copies":groups,"outgoing_stack":forwarding,
        "loads":loads,"stores":stores,"atomic_accesses":atomics,"fences":fences,
        "scope":"Union of modeled sites in predecessor blocks, including direct call summaries. Excludes the boundary transfer and its effects. Offsets are relative to entry RSP. Up to 16 exceptions per category."}),
    )
}
