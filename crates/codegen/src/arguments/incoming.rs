//! Discharge incoming argument obligations through validated sibling jumps.
use super::*;

fn replayed_branch(edge: &cfg::Edge, pc: u32, kind: EdgeKind, target: u32) -> bool {
    kind != EdgeKind::Call
        && edge.kind == kind
        && edge.from_rva == pc
        && edge.resolution == Resolution::Block
        && edge.target_rva == Some(i64::from(target))
}

fn direct_sites_match(
    calls: &BTreeSet<(u32, Option<i64>)>,
    owner: u32,
    callee: u32,
    indexed: &[Site],
) -> bool {
    let mut expected = BTreeSet::new();
    for site in indexed.iter().filter(|s| s.owner == owner) {
        if site.definition.is_some() {
            return false;
        }
        expected.insert(site.pc);
    }
    !expected.is_empty()
        && expected
            == calls
                .iter()
                .filter_map(|&(pc, target)| (target == Some(i64::from(callee))).then_some(pc))
                .collect()
}

struct ReplayedCaller {
    handler: Option<u32>,
    capacity: u32,
    sites: CallStates,
}

impl ReplayedCaller {
    fn covers_site(&self, pc: u32, slots: u8, mask: Mask) -> bool {
        self.capacity >= 8 * u32::from(slots)
            && matches!(self.sites.get(&pc),Some(Some(written)) if mask & !written == 0)
    }
}

fn covers(have: &[std::ops::Range<u32>], need: &[std::ops::Range<u32>]) -> bool {
    !need.is_empty()
        && need
            .iter()
            .all(|r| !r.is_empty() && r.clone().all(|b| have.iter().any(|s| s.contains(&b))))
}

fn volatile_copy(i: &Decoded) -> bool {
    i.flow == Flow::Next
        && i.mnemonic == "mov"
        && i.modifier.is_none()
        && matches!(i.operands.as_slice(), [dst, src] if [dst, src].iter().all(|op|
            matches!(op, Operand::Register { bits: 64, name: "rax" | "rcx" | "rdx" | "r8" | "r9" | "r10" | "r11" })))
}

impl CallerIndex<'_, '_> {
    // A sibling jump inherits the caller's home area only after a complete
    // restore. This witness gives no initialization or stack-argument credit.
    pub(in crate::framed) fn restored_home(&self, entry: u32) -> bool {
        let Some(&[(owner, site)]) = self.transfers.get(&entry).map(Vec::as_slice) else {
            return false;
        };
        let map = self.image.map();
        if owner == entry
            || !(owner == map.headers.entry_rva || map.exports.contains_key(&owner))
            || self.relays.contains_key(&entry)
            || self.sites.contains_key(&entry)
            || self.alternate.contains(&owner)
        {
            return false;
        }
        self.home_wrapper(owner, site, entry).is_some()
    }

    fn home_wrapper(&self, owner: u32, site: u32, entry: u32) -> Option<()> {
        let map = self.image.map();
        let row = map.lookup(owner)?;
        let g = self.image.at(owner).ok()?;
        let [before, after] = g.blocks.as_slice() else {
            return None;
        };
        if row.range.begin_rva != owner
            || g.origin != cfg::Origin::Runtime
            || g.range.begin_rva != owner
            || g.range.end_rva != row.range.end_rva
            || !g.issues.is_empty()
            || !g.unvisited.is_empty()
            || before.begin_rva != owner
            || before.end_rva != after.begin_rva
            || after.end_rva != row.range.end_rva
            || map
                .lookup(row.range.end_rva)
                .and_then(|r| r.unwind.as_ref())
                .is_some_and(|u| u.chain == Some(row.range))
        {
            return None;
        }
        let frame =
            Frame::checked_prefix(before.instructions.iter(), row.unwind.as_ref()?, None).ok()?;
        let (call, setup) = before.instructions.split_last()?;
        let (jump, restore) = after.instructions.split_last()?;
        let (release, copies) = restore.split_last()?;
        let target = u32::try_from(call.instruction.direct_target()?).ok()?;
        if !frame.valid_call_frame()
            || !matches!(frame.prologue.as_slice(), [code] if matches!(code.op, Operation::Allocate { .. }))
            || !setup
                .get(1..)?
                .iter()
                .chain(copies)
                .all(|l| volatile_copy(&l.instruction))
            || call.instruction.flow != Flow::Call
            || call.instruction.len != 5
            || target == entry
            || target == owner
            || !before.edges.iter().any(|e| {
                e.kind == EdgeKind::Call
                    && e.from_rva == call.rva
                    && e.target_rva == Some(i64::from(target))
                    && matches!(
                        e.resolution,
                        Resolution::OtherRange | Resolution::InferredEntry
                    )
            })
            || !before
                .edges
                .iter()
                .any(|e| replayed_branch(e, call.rva, EdgeKind::Continuation, after.begin_rva))
            || jump.rva != site
            || jump.instruction.direct_target() != Some(i64::from(entry))
            || frame
                .tail_epilogue(&[&release.instruction, &jump.instruction])
                .ok()?
                != 0
        {
            return None;
        }
        Some(())
    }

    /// A declaration can ground a leaf with no discovered callers. It cannot
    /// override a single contradictory direct site or an unverified jump.
    pub fn compile_with_tail_declarations(
        &self,
        entry: u32,
        widths: &BTreeMap<u32, &[u8]>,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        self.attempt_incoming(entry, widths, None)
    }
    pub(super) fn attempt_incoming(
        &self,
        entry: u32,
        widths: &BTreeMap<u32, &[u8]>,
        index: Option<&RangeCompiler<'_, '_>>,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        let compile = |a: &Analyzer<'_>, at, n| {
            independent::compile_indexed(a, at, n, true, true, Evidence::default(), index)
        };
        let (body, mut contract) = self.attempt(entry, compile)?;
        if let Some(c) = &mut contract
            && c.blocker == Some("alternate incoming transfer")
            && let Some(evidence) = self.prove_incoming(c, widths, &mut BTreeSet::new(), &mut 64)
        {
            let compiled = compile(self.image, entry, c.minimum_slots)?;
            c.tail_callers = evidence;
            c.blocker = None;
            return Ok((Some(compiled), contract));
        }
        Ok((body, contract))
    }

    pub(in crate::framed) fn fixed_contract(&self, entry: u32, required: u128) -> StackContract {
        let mut c = self.stack_contract(entry, required);
        if c.blocker == Some("alternate incoming transfer")
            && let Some(evidence) =
                self.prove_incoming(&c, &BTreeMap::new(), &mut BTreeSet::new(), &mut 64)
        {
            c.tail_callers = evidence;
            c.blocker = None;
        }
        c
    }

    pub(in crate::framed) fn address_taken(&self, entry: u32) -> bool {
        self.image.is_indirect_entry(entry) || self.materialized.contains(&entry)
    }

    // A discovered rel32 thunk can appear both as a relay in the direct
    // caller index and as a jump into the destination. Discharge only that
    // duplicate edge. No unrelated tail, exported relay or unknown hop.
    fn covered_relays(&self, entry: u32) -> bool {
        let map = self.image.map();
        let Some(relays) = self.relays.get(&entry) else {
            return false;
        };
        relays.iter().all(|r| {
            !map.exports.contains_key(r)
                && map.headers.entry_rva != *r
                && !self.alternate.contains(r)
        }) && self.transfers.get(&entry).is_some_and(|edges| {
            !edges.is_empty()
                && edges.iter().all(|&(owner, pc)| {
                    owner == pc
                        && relays.contains(&owner)
                        && self.image.forwarding_end(owner).ok() == Some(entry)
                })
        })
    }

    pub(in crate::framed) fn relocated_contract(
        &self,
        index: &RangeCompiler<'_, '_>,
        entry: u32,
        mask: Mask,
    ) -> StackContract {
        let mut c = self.fixed_contract(entry, mask);
        match c.blocker {
            Some("alternate incoming transfer") if self.covered_relays(entry) => {}
            Some("unverified caller frame") => {}
            _ => return c,
        }
        if !c.callers.iter().any(|s| s.caller_rva != entry) {
            return c;
        }
        // Re-run outgoing dataflow on validated cleanup-only callers. A
        // handler that can resume at a landing pad needs separate evidence.
        let mut frames = BTreeMap::new();
        for s in &mut c.callers {
            if s.blocker != Some("unverified caller frame") {
                continue;
            }
            let Some(frame) = frames
                .entry(s.caller_rva)
                .or_insert_with(|| {
                    self.cleanup_sites(s.caller_rva)
                        .or_else(|| self.inherited_sites(index, s.caller_rva, entry))
                        .or_else(|| self.slot_sites(index, s.caller_rva, entry))
                })
                .as_ref()
            else {
                return c;
            };
            if !frame.covers_site(s.site_rva, c.minimum_slots, mask) {
                return c;
            }
            s.handler_rva = frame.handler;
            s.allocation = Some(frame.capacity);
            s.missing.clear();
            s.blocker = None;
        }
        if c.callers.iter().all(|s| s.blocker.is_none()) {
            c.blocker = None;
        }
        c
    }

    // A branch between unwind rows is also recorded as an incoming
    // reference. Require the identical edge in the depth-checked graph.
    pub(in crate::framed) fn internal_child_entries(
        &self,
        g: &cfg::Graph,
        first: u32,
        end: u32,
    ) -> bool {
        let span = first..end;
        let map = self.image.map();
        if first >= end
            || first <= g.range.begin_rva
            || end != g.range.end_rva
            || span.contains(&map.headers.entry_rva)
            || map.exports.range(span.clone()).next().is_some()
            || self.sites.range(span.clone()).next().is_some()
            || self.relays.range(span.clone()).next().is_some()
            || self.materialized.range(span.clone()).next().is_some()
        {
            return false;
        }
        let Ok(discovery) = self.image.discovery() else {
            return false;
        };
        let matches = |pc, kind: Option<EdgeKind>, target| {
            let idx = g.blocks.partition_point(|b| b.end_rva <= pc);
            g.blocks.get(idx).is_some_and(|b| {
                b.begin_rva <= pc
                    && b.edges.iter().any(|edge| {
                        let sequential =
                            matches!(edge.kind, EdgeKind::Fallthrough | EdgeKind::Continuation);
                        (!sequential || target == b.end_rva)
                            && replayed_branch(edge, pc, kind.unwrap_or(edge.kind), target)
                    })
            })
        };
        let mut seen = false;
        for (target, sources) in discovery.chained_references(first..end) {
            if sources.is_empty()
                || self.address_taken(target)
                || !sources
                    .iter()
                    .all(|&(pc, kind)| matches(pc, Some(kind), target))
            {
                return false;
            }
            seen = true;
        }
        seen && self.transfers.range(span).all(|(&target, sites)| {
            sites.iter().all(|&(owner, pc)| {
                (g.range.begin_rva..end).contains(&owner) && matches(pc, None, target)
            })
        })
    }

    // Slot decoding may complete a different arm of the caller. Replay
    // all paths, but never use it to add an incoming edge behind the index.
    fn slot_sites(
        &self,
        index: &RangeCompiler<'_, '_>,
        owner: u32,
        callee: u32,
    ) -> Option<ReplayedCaller> {
        let row = self.image.map().lookup(owner)?;
        let u = row.unwind.as_ref()?;
        if row.range.begin_rva != owner
            || u.chain.is_some()
            || u.handler_rva.is_some()
            || (owner..row.range.end_rva).contains(&callee)
            || self.relays.contains_key(&callee)
        {
            return None;
        }
        let old = self.image.at(owner).ok()?;
        if old.issues.is_empty() {
            return None;
        }
        let layout = index.structural_image().slot_layout(owner).ok()?;
        let g = layout.graph();
        if g.range.begin_rva != owner
            || g.range.end_rva != row.range.end_rva
            || g.exception.is_some()
            || !g.unvisited.is_empty()
            || g.edges()
                .any(|e| e.kind != EdgeKind::Call && e.resolution != Resolution::Block)
        {
            return None;
        }
        let calls = |graph: &cfg::Graph| {
            graph
                .edges()
                .filter(|e| e.kind == EdgeKind::Call)
                .map(|e| (e.from_rva, e.target_rva))
                .collect::<BTreeSet<_>>()
        };
        let current = calls(g);
        if current != calls(&old)
            || !direct_sites_match(&current, owner, callee, self.sites.get(&callee)?)
        {
            return None;
        }
        let (capacity, sites) = analyze_outgoing(self.image, g, None, false).ok()?;
        Some(ReplayedCaller {
            handler: None,
            capacity,
            sites,
        })
    }

    fn inherited_sites(
        &self,
        index: &RangeCompiler<'_, '_>,
        owner: u32,
        callee: u32,
    ) -> Option<ReplayedCaller> {
        let caller = self.image.map().lookup(owner)?;
        if caller.range.begin_rva != owner {
            return None;
        }
        let chain;
        let single;
        let mut v2_layout = None;
        let (g, limit) = if caller.unwind.as_ref()?.chain.is_some() {
            let (layout, limit) = index.chained_caller(caller.range).ok()?;
            chain = layout;
            (chain.graph(), limit)
        } else if caller.unwind.as_ref()?.version == 2 {
            if self
                .image
                .map()
                .lookup(caller.range.end_rva)
                .and_then(|r| r.unwind.as_ref())
                .is_some_and(|next| next.chain == Some(caller.range))
            {
                return None;
            }
            let image = index.structural_image();
            chain = if caller.unwind.as_ref()?.handler_rva.is_some() {
                self.image.region_cookie_handler(caller.range).ok()?;
                let (layout, resumes) = image.chained_layout(&[caller.range]).ok()?;
                if !resumes.is_empty() {
                    return None;
                }
                layout
            } else {
                let layout = image.fixed_layout(owner).ok()?;
                if layout.graph().range.begin_rva != owner
                    || layout.graph().range.end_rva != caller.range.end_rva
                {
                    return None;
                }
                layout
            };
            v2_layout = Some(&chain);
            (chain.graph(), u32::MAX)
        } else {
            self.image.cookie_handler(caller.range).ok()?;
            let (graph, resumes) = self
                .image
                .runtime_graph_with_resumes(&[caller.range])
                .ok()?;
            if !resumes.is_empty() {
                return None;
            }
            single = graph;
            (&single, u32::MAX)
        };
        let root = g.range.begin_rva;
        if (root..g.range.end_rva).contains(&callee)
            || g.origin != cfg::Origin::Runtime
            || !g.issues.is_empty()
            || g.edges()
                .any(|e| e.kind != EdgeKind::Call && e.resolution == Resolution::Indirect)
        {
            return None;
        }
        self.image.preserved_gap_bytes(g).ok()?;
        let primary = self.image.map().lookup(root)?;
        let u = primary.unwind.as_ref()?;
        let mut prefix = u.clone();
        let mut capacity = limit;
        if u.handler_rva.is_some() {
            let cookie = self.image.region_cookie_handler(primary.range).ok()?;
            joined::checked_cookie_frame(self.image, g, u, None, primary.range, cookie).ok()?;
            capacity = capacity.min(cookie.slot);
            prefix.prologue_size = u.codes.first()?.end_offset;
        }
        let frame = if let Some(layout) = v2_layout {
            homes::v2_caller(layout, &prefix).ok()?
        } else {
            homes::linear(g, &prefix, u.handler_rva).ok()?
        };
        let start = root.checked_add(prefix.prologue_size.into())?;
        let (bytes, sites) = outgoing_in_frame(g, None, frame, start).ok()?;
        Some(ReplayedCaller {
            handler: u.handler_rva,
            capacity: bytes.min(capacity),
            sites,
        })
    }

    fn cleanup_sites(&self, owner: u32) -> Option<ReplayedCaller> {
        let row = self.image.map().lookup(owner)?.range;
        if row.begin_rva != owner {
            return None;
        }
        let (g, handler, reserved) = if let Ok(cookie) = self.image.cookie_handler(row) {
            let (g, resumes) = self.image.runtime_graph_with_resumes(&[row]).ok()?;
            if !resumes.is_empty() {
                return None;
            }
            (g, cookie.handler_rva, cookie.slot)
        } else {
            let (g, resumes, proof) = self.image.relative_eh_graph(row).ok()?;
            if !resumes.is_empty()
                || !proof.scopes.regions.is_empty()
                || !proof.scopes.continuations.is_empty()
                || proof.cookie.is_some()
            {
                return None;
            }
            let reserved = proof.fh3.as_ref().map_or(u32::MAX, |m| m.unwind_slot());
            (g, proof.handler_rva, reserved)
        };
        if !g.unvisited.is_empty()
            || g.edges()
                .any(|e| e.kind != EdgeKind::Call && e.resolution == Resolution::Indirect)
        {
            return None;
        }
        let entries = landings::Entries {
            handler,
            pads: BTreeSet::new(),
        };
        let (capacity, sites) = outgoing_sites(self.image, &g, Some(&entries), false).ok()?;
        Some(ReplayedCaller {
            handler: Some(handler),
            capacity: capacity.min(reserved),
            sites,
        })
    }

    fn prove_incoming(
        &self,
        dest: &StackContract,
        widths: &BTreeMap<u32, &[u8]>,
        path: &mut BTreeSet<u32>,
        budget: &mut usize,
    ) -> Option<Vec<TailEvidence>> {
        let at = dest.entry_rva;
        if path.len() >= 12 || !path.insert(at) || dest.callers.iter().any(|s| s.blocker.is_some())
        {
            return None;
        }
        let mut evidence = Vec::new();
        for &(owner, pc) in self.transfers.get(&at)? {
            *budget = budget.checked_sub(1)?;
            if path.contains(&owner) {
                return None;
            }
            let (body, contract) = self.attempt(owner, compile_with_boundaries).ok()?;
            let mut caller = contract?;
            let mut declared_widths = None;
            match caller.blocker {
                None => {}
                Some("alternate incoming transfer") => {
                    caller.tail_callers = self.prove_incoming(&caller, widths, path, budget)?;
                    caller.blocker = None;
                }
                Some("no independent direct caller")
                    if caller.callers.is_empty()
                        && caller.covered_by_parameters(widths.get(&owner)?) =>
                {
                    declared_widths = Some(widths[&owner].to_vec());
                }
                _ => return None,
            }
            let body = match body {
                Some(b) => b,
                None => compile_with_boundaries(self.image, owner, caller.minimum_slots).ok()?,
            };
            // Check the exact site, not just a compatible frame at some
            // other exit. The backend already verified the restored frame.
            body.tails.iter().find(|t| {
                t.site_rva == pc
                    && t.target_rva == at
                    && t.rsp_delta == 0
                    && covers(&t.required, &dest.required)
            })?;
            if !covers(&caller.required, &dest.required) {
                return None;
            }
            evidence.push(TailEvidence {
                site_rva: pc,
                caller,
                declared_widths,
            });
        }
        path.remove(&at);
        (!evidence.is_empty()).then_some(evidence)
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/arguments_incoming.rs"]
mod tests;
