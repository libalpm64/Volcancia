//! A local unwind from a finally funclet can enter an otherwise unreachable
//! block of the parent. Bind all such transfers together, including the
//! parent scope records that name the funclets. No single-site fallback.
use super::*;
use crate::unwind::Operation;
use Operand::*;
use anyhow::{Context, Result, ensure};

#[derive(Debug, PartialEq, Eq)]
pub struct CUnwindGroup {
    /// Owner LEA -> parent continuation.
    pub resumes: BTreeMap<u32, u32>,
    /// Finally entry -> (LEA, parent continuation).
    pub actions: BTreeMap<u32, (u32, u32)>,
}

impl CUnwindGroup {
    pub const ACTION_UNWIND: [u8; 8] = [1, 6, 2, 0, 6, 0x32, 2, 0x50];
    pub fn targets(&self) -> impl Iterator<Item = u32> + '_ {
        self.resumes
            .values()
            .copied()
            .chain(self.actions.values().map(|v| v.1))
    }
}

#[derive(Clone, Copy)]
enum TransferSite {
    Owner,
    Action,
    StaticOwner,
}

// Only the adjacent argument pair immediately consumed by a verified
// runtime helper can be rewritten. Never infer a target from an address.
fn transfer(
    a: &Analyzer<'_>,
    b: &super::super::Block,
    snapshot: u8,
    site: TransferSite,
    stable: &impl Fn(u32, u32) -> bool,
) -> Option<(u32, u32)> {
    let [.., lea, load, call] = b.instructions.as_slice() else {
        return None;
    };
    let pc = lea.rva;
    let raw = a.pe.rx_bytes(pc, b.end_rva)?;
    let reload: &[u8] = if matches!(site, TransferSite::Action) {
        &[0x48, 0x8b, 0x4d, snapshot, 0xe8]
    } else {
        &[0x48, 0x8b, 0x4c, 0x24, snapshot, 0xe8]
    };
    if raw.len() != 11 + reload.len()
        || !raw.starts_with(&[0x48, 0x8d, 0x15])
        || !raw[7..].starts_with(reload)
        || load.rva != pc + 7
        || call.rva + 5 != b.end_rva
        || call.instruction.flow != Flow::Call
    {
        return None;
    }
    let thunk = u32::try_from(call.instruction.direct_target()?).ok()?;
    if matches!(site, TransferSite::StaticOwner) {
        static_runtime::wrapper(a, thunk, stable)?;
    } else {
        import(a, thunk, "_local_unwind", stable)?;
    }
    let target = load
        .rva
        .checked_add_signed(i32::from_le_bytes(raw[3..7].try_into().ok()?))?;
    Some((pc, target))
}

fn local_ref(i: &super::super::Located, owner: &std::ops::Range<u32>) -> bool {
    i.instruction.operands.iter().any(|op| matches!(op,Memory{base:Some("rip"),displacement,..}
      if i.rva.checked_add(u32::from(i.instruction.len)).and_then(|p|p.checked_add_signed(*displacement)).is_some_and(|t|owner.contains(&t))))
}

impl Frame {
    // The owner and its returning finally can both continue at a loop
    // header. Require an ordinary jump back to that exact instruction.
    // Each iteration must preserve the saved establisher, even after the
    // last protected scope, and no code after the loop may jump back in.
    fn shared_loop(
        &self,
        g: &Graph,
        table: &ExceptionTable,
        group: &CUnwindGroup,
        body: u32,
    ) -> Result<Option<u32>> {
        let start = g.range.begin_rva;
        let Some((&site, &head)) = group.resumes.first_key_value() else {
            return Ok(None);
        };
        if head >= site
            || group.resumes.len() != 1
            || group.actions.len() != 1
            || !group.actions.values().any(|&(_, t)| t == head)
        {
            return Ok(None);
        }
        let last = table
            .ranges
            .iter()
            .map(|s| start + s.end_offset)
            .max()
            .context("missing loop scope")?;
        ensure!(
            table
                .ranges
                .iter()
                .all(|s| s.landing_offset.is_none() && start + s.start_offset > head),
            "backward resume crosses scope entry"
        );
        let latch = g
            .instructions()
            .find(|l| {
                l.rva >= last
                    && l.instruction.flow == Flow::Jump
                    && l.instruction.direct_target() == Some(i64::from(head))
            })
            .context("missing ordinary back edge")?;
        for l in g.instructions().filter(|l| l.rva >= body) {
            let i = &l.instruction;
            if l.rva > latch.rva {
                ensure!(
                    !i.direct_target()
                        .is_some_and(|t| (i64::from(start)..=i64::from(latch.rva)).contains(&t)),
                    "reentry after resume loop"
                );
            } else if !(site..site + 17).contains(&l.rva) {
                ensure!(
                    self.scalar(i, "rsp")
                        || (matches!(i.flow, Flow::Jump | Flow::Conditional)
                            && i.direct_target().is_some()),
                    "unsafe resume loop"
                );
            }
        }
        Ok(Some(head))
    }

    fn action(
        &self,
        a: &Analyzer<'_>,
        pc: u32,
        owner: &std::ops::Range<u32>,
        stable: &impl Fn(u32, u32) -> bool,
    ) -> Result<Option<(u32, u32)>> {
        let row = a.map().lookup(pc).context("missing C action")?.range;
        let end = row.end_rva;
        ensure!(
            row.begin_rva == pc && end - pc <= 4096 && stable(pc, end),
            "unstable C action"
        );
        let bytes = a.pe.rx_bytes(pc, end).context("invalid C action")?;
        let mut graph = a.at(pc)?;
        // An unmoved action can have its own local exception landing.
        // Include it when checking for references into the parent.
        if let Some(scopes) = graph
            .exception
            .as_ref()
            .and_then(|e| e.handler.as_ref())
            .and_then(|h| h.scopes.as_ref())
        {
            let roots = scopes
                .iter()
                .filter_map(|s| match s.action {
                    super::super::ScopeAction::Except { landing_rva, .. } => Some(landing_rva),
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            if !roots.is_empty() {
                graph = a.survey_with_roots(pc, &roots)?;
            }
        }
        ensure!(
            graph.issues.is_empty()
                && graph.unvisited.iter().all(|s| s.end_rva == end
                    && s.begin_rva + 1 == end
                    && bytes.last() == Some(&0xcc)),
            "incomplete C action {pc:#x}"
        );
        // A later unwind can observe the snapshot again. A direct
        // reference to it from an action must belong to its own reload.
        let touches = |l: &super::super::Located| {
            l.instruction.operands.iter().any(|op| {
                let Memory {
                    base: Some("rbp" | "ebp"),
                    index,
                    displacement,
                    bits,
                    ..
                } = op
                else {
                    return false;
                };
                let lo = i64::from(*displacement);
                let hi = lo + i64::from((*bits / 8).max(1));
                index.is_some()
                    || (lo < i64::from(self.snapshot) + 8 && hi > i64::from(self.snapshot))
            })
        };
        let mut refs = graph.instructions().filter(|i| local_ref(i, owner));
        let Some(site) = refs.next() else {
            ensure!(
                !graph.instructions().any(touches),
                "unbound action snapshot"
            );
            return Ok(None);
        };
        let x = row.unwind_rva;
        ensure!(
            refs.next().is_none()
                && pc >= owner.end
                && stable(x, x.checked_add(8).context("action unwind overflow")?)
                && a.pe.readonly_data(x, 8) == Some(&CUnwindGroup::ACTION_UNWIND)
                && bytes.starts_with(&[0x40, 0x55, 0x48, 0x83, 0xec, 32, 0x48, 0x8b, 0xea])
                && bytes.ends_with(&[0x90, 0x48, 0x83, 0xc4, 32, 0x5d, 0xc3, 0xcc]),
            "invalid C action frame"
        );
        let block = graph
            .blocks
            .iter()
            .find(|b| b.begin_rva <= site.rva && site.rva < b.end_rva)
            .context("missing action call block")?;
        let pair = transfer(a, block, self.snapshot, TransferSite::Action, stable)
            .context("invalid action unwind call")?;
        ensure!(
            pair.0 == site.rva && block.end_rva == end - 8,
            "invalid action exit"
        );
        for l in graph
            .instructions()
            .filter(|l| l.rva >= pc + 9 && l.rva < site.rva)
        {
            let i = &l.instruction;
            ensure!(
                self.scalar(i, "rbp")
                    || (i.mnemonic == "jne" && i.direct_target() == Some(i64::from(end - 7))),
                "unsafe action prefix"
            );
        }
        Ok(Some(pair))
    }
}

impl ExceptionTable {
    /// Verify the transfers on the ordinary and landing-pad walk, then
    /// repeat on the expanded graph before authorizing any relocation.
    pub fn c_unwind_group(&self, a: &Analyzer<'_>, g: &Graph) -> Result<CUnwindGroup> {
        let start = g.range.begin_rva;
        let end = g.range.end_rva;
        let owner = start..end;
        let row = a.map().lookup(start).context("missing C owner")?;
        let u = row.unwind.as_ref().context("missing unwind")?;
        let first = start
            .checked_add(u32::from(u.prologue_size))
            .context("setup overflow")?;
        let fields = a
            .cached_loader_fields()
            .context("unavailable loader fields")?;
        let stable = |lo: u32, hi: u32| {
            !fields
                .range(lo.saturating_sub(7)..hi)
                .any(|(&p, &w)| p.checked_add(w).is_none_or(|q| q > lo))
        };
        let h = g
            .exception
            .as_ref()
            .and_then(|info| info.handler.as_ref())
            .context("expected C handler")?;
        ensure!(
            self.matches_c_handler(h)
                && h.unwind
                && u.version == 1
                && u.chain.is_none()
                && u.frame_register.is_none()
                && row.range.begin_rva == start
                && row.range.end_rva == end
                && self.ranges.len() <= 512
                && stable(start, end)
                && stable(
                    row.range.unwind_rva,
                    self.data_rva
                        .checked_add(
                            4 + 16 * self.ranges.len() as u32
                                + 4 * u32::from(self.c_cookie().is_some())
                        )
                        .context("C table overflow")?
                ),
            "invalid group owner"
        );
        unguarded(a, &stable).context("guarded C unwind")?;
        let release = if self.c_cookie().is_none() && h.import_slot.is_none() {
            Some(static_runtime::owner(a, g, self, &stable)?)
        } else {
            None
        };
        if self.c_cookie().is_none() && release.is_none() {
            ensure!(
                h.import_slot.is_some()
                    && h.import_slot == import(a, h.target_rva, "__C_specific_handler", &stable),
                "unverified C handler"
            );
        }
        let mut sizes = u.codes.iter().filter_map(|c| match c.op {
            Operation::Allocate { bytes } => Some(bytes),
            _ => None,
        });
        let size = sizes.next().context("missing allocation")?;
        let &[0x48, 0x89, 0x64, 0x24, snapshot, ..] =
            a.pe.rx_bytes(first, end).context("missing snapshot")?
        else {
            anyhow::bail!("no snapshot")
        };
        let limit = self.c_cookie().map_or(size, |c| c.slot);
        ensure!(
            sizes.next().is_none()
                && limit <= size
                && (32..=120).contains(&snapshot)
                && snapshot % 8 == 0
                && u32::from(snapshot) + 8 <= limit
                && u.codes.iter().all(|c| match c.op {
                    Operation::Save { offset, .. } | Operation::SaveXmm { offset, .. } =>
                        offset >= size,
                    Operation::Allocate { .. } | Operation::Push { .. } => true,
                    _ => false,
                }),
            "unsafe snapshot"
        );
        let frame = Frame {
            size: limit,
            snapshot,
        };
        let mut group = CUnwindGroup {
            resumes: BTreeMap::new(),
            actions: BTreeMap::new(),
        };
        let mut loads = BTreeSet::new();
        let mut inspected = BTreeSet::new();
        for site in &self.ranges {
            ensure!(
                start + site.start_offset >= first + 5
                    && start + site.end_offset <= end
                    && site
                        .landing_offset
                        .is_none_or(|off| start + off >= first + 5),
                "scope crosses frame setup"
            );
            if site.action <= 1 {
                continue;
            }
            if !inspected.insert(site.action) {
                ensure!(
                    site.landing_offset.is_none() || !group.actions.contains_key(&site.action),
                    "shared unwind filter"
                );
                continue;
            }
            if let Some(pair) = frame.action(a, site.action, &owner, &stable)? {
                ensure!(site.landing_offset.is_none(), "filter with local unwind");
                group.actions.insert(site.action, pair);
            }
        }

        for b in &g.blocks {
            if b.instructions.iter().any(|l| local_ref(l, &owner)) {
                let (pc, target) = transfer(
                    a,
                    b,
                    snapshot,
                    if release.is_some() {
                        TransferSite::StaticOwner
                    } else {
                        TransferSite::Owner
                    },
                    &stable,
                )
                .context("invalid owner transfer")?;
                ensure!(
                    b.instructions
                        .iter()
                        .all(|l| !local_ref(l, &owner) || l.rva == pc),
                    "multiple local references"
                );
                group.resumes.insert(pc, target);
                loads.insert(pc + 7);
            }
        }
        if release.is_some() {
            ensure!(
                group.actions.is_empty() && group.resumes.len() == 1,
                "invalid release transfers"
            );
            let (&pc, &resume) = group
                .resumes
                .first_key_value()
                .context("missing release transfer")?;
            let first = &self.ranges[0];
            ensure!(
                pc >= start + first.start_offset
                    && pc + 17 < start + first.end_offset
                    && (start + first.end_offset..start + self.ranges[1].start_offset)
                        .contains(&resume)
                    && g.instructions().any(|i| i.rva == resume),
                "invalid release continuation"
            );
        } else if group.actions.is_empty() {
            // A dispatch landing may itself leave one or more enclosing
            // finally scopes. Its target can be inside an existing block;
            // require an instruction boundary before splitting the block.
            ensure!(
                h.dispatch && group.resumes.len() == 1,
                "no returning actions"
            );
            let (&pc, &resume) = group
                .resumes
                .first_key_value()
                .context("missing landing transfer")?;
            let (filter, outer) = self.ranges.split_first().context("missing filter")?;
            let landing = start + filter.landing_offset.context("missing landing")?;
            let skip = start + outer.first().context("missing finally")?.end_offset;
            let left = start + filter.start_offset;
            ensure!(
                landing == start + filter.end_offset
                    && landing <= pc
                    && outer.iter().all(|s| s.landing_offset.is_none()
                        && s.start_offset == filter.start_offset
                        && start + s.end_offset > pc + 17)
                    && resume >= skip
                    && g.instructions().any(|l| l.rva == resume)
                    && g.instructions()
                        .filter(|l| (skip..resume).contains(&l.rva))
                        .all(|l| frame.scalar(&l.instruction, "rsp"))
                    && g.edges().all(|e| e.resolution != Resolution::Block
                        || e.target_rva.is_some_and(|p| p > i64::from(pc))
                        || matches!(e.kind, EdgeKind::Fallthrough | EdgeKind::Continuation)),
                "invalid landing unwind"
            );
            frame
                .funclet(a, filter.action, &stable, true)
                .context("unsafe filter")?;
            for scope in outer {
                frame
                    .cleanup(a, scope.action, &stable)
                    .context("unsafe landing cleanup")?;
            }
            let mut at = first + 5;
            let mut called = false;
            let mut jumped = false;
            for l in g
                .instructions()
                .filter(|l| (first + 5..pc).contains(&l.rva))
            {
                ensure!(l.rva == at, "incomplete landing prefix");
                let i = &l.instruction;
                at += u32::from(i.len);
                if i.flow == Flow::Call
                    && !called
                    && l.rva >= left
                    && at < landing
                    && i.direct_target().is_some()
                {
                    called = true;
                } else if i.flow == Flow::Jump
                    && called
                    && at == landing
                    && i.direct_target() == Some(i64::from(skip))
                {
                    jumped = true;
                } else {
                    ensure!(
                        (!called || jumped) && frame.scalar(i, "rsp"),
                        "unsafe landing prefix"
                    );
                }
            }
            ensure!(at == pc && jumped, "missing landing branch");
        }
        let loop_head = frame.shared_loop(g, self, &group, first + 5)?;
        // A resume may remain in a surrounding finally, but cannot enter
        // a new protected interval. Require every exited action to have a
        // checked scalar body or be a separately bound group member.
        for (pc, stop, target, child) in group
            .resumes
            .iter()
            .map(|(&p, &t)| (p, p + 17, t, None))
            .chain(self.ranges.iter().filter_map(|s| {
                group.actions.get(&s.action).map(|&(_, t)| {
                    (
                        start + s.start_offset,
                        start + s.end_offset,
                        t,
                        Some(s.action),
                    )
                })
            }))
        {
            ensure!(target < end && target >= first + 5, "invalid local resume");
            if target < stop {
                ensure!(
                    target < pc && loop_head == Some(target),
                    "invalid backward resume"
                );
            }
            let mut exits = 0;
            for s in &self.ranges {
                let span = start + s.start_offset..start + s.end_offset;
                let contains = span.start <= pc && stop <= span.end;
                ensure!(
                    !span.contains(&target) || contains,
                    "resume enters protected interval"
                );
                if child.is_none() {
                    ensure!(
                        contains || span.end <= pc || span.start >= stop,
                        "split unwind arguments"
                    );
                }
                if !contains || span.contains(&target) {
                    continue;
                }
                ensure!(s.landing_offset.is_none(), "crossing exception dispatch");
                if Some(s.action) != child && Some(s.action) != release {
                    frame
                        .cleanup(a, s.action, &stable)
                        .context("unsafe intervening cleanup")?;
                }
                exits += 1;
            }
            ensure!(exits > 0, "no protected exit");
        }
        let last = group
            .targets()
            .chain(group.resumes.keys().copied())
            .chain(self.ranges.iter().map(|s| start + s.end_offset))
            .max()
            .context("no unwind sites")?;
        for l in g.instructions().filter(|l| l.rva >= first + 5) {
            let ins = &l.instruction;
            // Slot offsets refer to the established RSP until the common
            // epilogue. No intervening adjustment can change their meaning.
            if l.rva <= last {
                ensure!(
                    !matches!(ins.mnemonic, "push" | "pop" | "leave" | "enter")
                        && !matches!(
                            ins.operands.first(),
                            Some(Register {
                                name: "rsp" | "esp" | "sp" | "spl",
                                ..
                            })
                        ),
                    "changed C frame"
                );
            }
            if matches!(
                ins.operands.get(1),
                Some(Register {
                    name: "rsp" | "esp" | "sp" | "spl",
                    ..
                })
            ) && !(l.rva > last && ins.mnemonic == "xor")
            {
                let p = l.rva + u32::from(ins.len);
                ensure!(
                    ins.mnemonic == "mov"
                        && matches!(
                            ins.operands.as_slice(),
                            [
                                Register {
                                    name: "rdx",
                                    bits: 64
                                },
                                Register {
                                    name: "rsp",
                                    bits: 64
                                }
                            ]
                        )
                        && a.pe
                            .rx_bytes(p, p.checked_add(5).context("setjmp overflow")?)
                            .and_then(|b| b.strip_prefix(&[0xe8]))
                            .and_then(|d| (p + 5)
                                .checked_add_signed(i32::from_le_bytes(d.try_into().ok()?)))
                            .and_then(|pc| import(a, pc, "__intrinsic_setjmpex", &stable))
                            .is_some(),
                    "unbound frame pointer"
                );
            }
            for op in &l.instruction.operands {
                if let Memory {
                    base: Some("rsp" | "esp"),
                    displacement,
                    bits,
                    index,
                    segment,
                    address_bits,
                    ..
                } = op
                {
                    let lo = i64::from(*displacement);
                    let hi = lo + i64::from((*bits / 8).max(1));
                    ensure!(
                        index.is_none()
                            && segment.is_none()
                            && *address_bits == 64
                            && (ins.mnemonic != "lea" || lo >= i64::from(snapshot) + 8)
                            && (hi <= i64::from(snapshot)
                                || lo >= i64::from(snapshot) + 8
                                || loads.contains(&l.rva)),
                        "unverified snapshot access"
                    );
                }
            }
        }
        ensure!(
            g.edges().all(|e| e.resolution != Resolution::Block
                || e.target_rva.is_some_and(|p| p >= i64::from(first + 5))),
            "reentry through snapshot"
        );
        Ok(group)
    }
}
