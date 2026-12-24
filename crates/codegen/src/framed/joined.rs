//! An adjacent chain is one placement unit, never a set of independent entries.
use super::*;
#[path = "joined_provenance.rs"]
mod provenance;
use provenance::Origins;
pub(super) type Releases = BTreeMap<u32, (u32, i64)>;
use volcanica_core::unwind::RuntimeFunction;

// Reuse the converged register origins for a single ordinary range.
// Only exact stores through a derived address can contribute evidence.
// Ranged loop stores, saved state and atomic effects never define bytes.
pub(super) fn private_stores(
    g: &cfg::Graph,
    unwind: &UnwindInfo,
    frame: &Frame,
    events: &mut BTreeMap<u32, Vec<Access>>,
) -> Option<Vec<StackWrite>> {
    let origins = Origins::compute(g, unwind, None, &BTreeSet::new(), &BTreeSet::new()).ok()?;
    let mut writes = Vec::new();
    for block in &g.blocks {
        let ops = events.get_mut(&block.begin_rva)?;
        for loc in &block.instructions {
            let i = &loc.instruction;
            let [base_mem!(base, _, bits), _] = i.operands.as_slice() else {
                continue;
            };
            if frame.entry_base(base).is_some()
                || i.modifier.is_some()
                || !(i.mnemonic == "mov" || slots::caller_vector_move(i.mnemonic))
                || !matches!(bits, 8 | 16 | 32 | 64 | 128)
            {
                continue;
            }
            let Some(slot) = origins.slot(loc.rva) else {
                continue;
            };
            let at = i32::try_from(slot).ok()?.checked_sub(frame.size())?;
            let bytes = *bits / 8;
            if !frame.owns_local(at, at.checked_add(i32::from(bytes))?) {
                continue;
            }
            let Err(pos) = ops.binary_search_by_key(&loc.rva, |op| op.source_rva) else {
                continue;
            };
            ops.insert(
                pos,
                Access {
                    source_rva: loc.rva,
                    entry_offset: at,
                    bytes,
                    read: false,
                    write: true,
                    preserves_bytes: false,
                },
            );
            writes.push(StackWrite {
                site_rva: loc.rva,
                callee_rva: None,
                entry_offset: at,
                bytes,
                guard: None,
            });
        }
    }
    (!writes.is_empty()).then_some(writes)
}

pub struct Joined {
    pub body: FixedBody<ir::RegionSsa>,
    pub sources: Vec<RuntimeFunction>,
    pub runtime: Vec<RuntimeFunction>,
    /// Appended immediately after the aligned code span. Includes child trailers.
    pub xdata_rva: u32,
    pub xdata: Vec<u8>,
}

impl Joined {
    pub fn member(&self, begin: u32, end: u32) -> Result<&[u8]> {
        ensure!(
            self.sources
                .iter()
                .any(|r| r.begin_rva == begin && r.end_rva == end),
            "not a joined member"
        );
        let base = self.sources[0].begin_rva;
        self.body
            .fragment
            .bytes
            .get((begin - base) as usize..(end - base) as usize)
            .context("missing member bytes")
    }
}

impl RangeCompiler<'_, '_> {
    fn adjacent_rows(&self, primary: RuntimeFunction) -> Result<Vec<RuntimeFunction>> {
        let map = self.image_analyzer().map();
        let mut rows = vec![primary];
        let mut end = primary.end_rva;
        while let Some(next) = map.lookup(end) {
            if next.range.begin_rva != end
                || !next
                    .unwind
                    .as_ref()
                    .and_then(|x| x.chain)
                    .is_some_and(|p| rows.contains(&p))
            {
                break;
            }
            ensure!(
                rows.len() <= 16 && next.range.end_rva > end,
                "oversize chain"
            );
            rows.push(next.range);
            end = next.range.end_rva;
        }
        Ok(rows)
    }

    // An external tail target remains in place. Follow a conditional edge
    // across a row boundary only after proving the inherited frame and
    // child saves. The footprint walker still inspects every instruction.
    pub(super) fn chained_tail(
        &self,
        ordinary: &cfg::Graph,
    ) -> Result<structural::StructuralIr<'_>> {
        let a = self.image_analyzer();
        let map = a.map();
        let owner = map
            .lookup(ordinary.range.begin_rva)
            .filter(|r| {
                r.range.begin_rva == ordinary.range.begin_rva
                    && r.range.end_rva == ordinary.range.end_rva
            })
            .context("missing owner")?;
        let primary = owner.range;
        let u = owner.unwind.as_ref().context("missing primary")?;
        ensure!(
            u.version == 1
                && u.chain.is_none()
                && u.handler_rva.is_none()
                && u.frame_register.is_none()
                && u.stack_bytes > 0
                && u.prologue_size > 0,
            "unsupported tail owner"
        );
        let rows = self.adjacent_rows(primary)?;
        ensure!(
            ordinary.edges().any(|edge| tail::conditional(edge)
                && edge
                    .target_rva
                    .and_then(|t| u32::try_from(t).ok())
                    .is_some_and(|t| rows[1..]
                        .iter()
                        .any(|r| (r.begin_rva..r.end_rva).contains(&t)))),
            "unrelated chain"
        );
        Ok(self.verified_chain(&rows, u)?.0)
    }

    fn primary_row(&self, row: RuntimeFunction) -> Result<RuntimeFunction> {
        let map = self.image_analyzer().map();
        // A shrink-wrapped save can itself be the parent of another save.
        // Follow exact, strictly earlier triples and reject cycles or truncation.
        let mut primary = row;
        for _ in 0..16 {
            let record = map.lookup(primary.begin_rva).context("missing ancestor")?;
            ensure!(record.range == primary, "mismatched ancestor");
            let Some(parent) = record
                .unwind
                .as_ref()
                .context("missing ancestor unwind")?
                .chain
            else {
                break;
            };
            ensure!(parent.end_rva <= primary.begin_rva, "non-backward chain");
            primary = parent;
        }
        Ok(primary)
    }

    pub(super) fn chained_caller(
        &self,
        child: RuntimeFunction,
    ) -> Result<(structural::StructuralIr<'_>, u32)> {
        let a = self.image_analyzer();
        let primary = self.primary_row(child)?;
        let owner = a
            .map()
            .lookup(primary.begin_rva)
            .context("missing caller owner")?;
        let u = owner.unwind.as_ref().context("missing caller unwind")?;
        ensure!(
            owner.range == primary
                && primary != child
                && u.version == 1
                && u.chain.is_none()
                && u.frame_register.is_none()
                && u.prologue_size > 0,
            "invalid inherited caller"
        );
        if u.handler_rva.is_some() {
            a.cookie_handler(primary)?;
        }
        let rows = self.adjacent_rows(primary)?;
        ensure!(
            rows.contains(&child)
                && rows[1..]
                    .iter()
                    .all(|r| !self.callers.address_taken(r.begin_rva)),
            "unverified secondary caller entry"
        );
        let (layout, limit) = self.verified_chain(&rows, u)?;
        let first = primary.end_rva;
        let end = rows.last().context("missing child")?.end_rva;
        ensure!(
            !a.referenced_span(first, end)?
                || self
                    .callers
                    .internal_child_entries(layout.graph(), first, end),
            "unverified secondary caller entry"
        );
        Ok((layout, limit))
    }

    fn verified_chain(
        &self,
        rows: &[RuntimeFunction],
        u: &UnwindInfo,
    ) -> Result<(structural::StructuralIr<'_>, u32)> {
        let a = self.image_analyzer();
        let map = a.map();
        let (layout, resumes) = self.structural_image().chained_layout(rows)?;
        let g = layout.graph();
        let islands = layout.inherited_roots(rows, &resumes);
        ensure!(
            resumes.is_empty() && islands.is_empty() && region_probe(a, g).is_none(),
            "unsupported secondary entry"
        );
        let origins = Origins::compute(g, u, None, &resumes, &islands)?;
        let mut states = vec![Saves::default()];
        for &r in &rows[1..] {
            let child = map
                .lookup(r.begin_rva)
                .and_then(|f| f.unwind.as_ref())
                .context("missing child")?;
            let parent = rows[..states.len()]
                .iter()
                .position(|p| Some(*p) == child.chain)
                .context("missing parent")?;
            states.push(check_secondary(g, r, child, u, &states[parent], &origins)?);
        }
        verify_depth(
            g,
            rows,
            u,
            &states,
            None,
            (&resumes, &islands, layout.terminal_site()),
            &origins.releases,
        )?;
        // The child's saves occupy the parent's allocation. Even a save
        // on just one branch limits the common outgoing argument area.
        let limit = states
            .iter()
            .flat_map(|s| s.values().map(|&(slot, _)| slot))
            .min()
            .unwrap_or(u32::MAX);
        Ok((layout, limit))
    }

    pub(super) fn joined(&self, entry: u32) -> Result<CompiledRange> {
        self.joined_checked(entry, fixed::ReadCheck::Normal)
    }

    pub(super) fn joined_checked(
        &self,
        entry: u32,
        check: fixed::ReadCheck<'_>,
    ) -> Result<CompiledRange> {
        let a = self.image_analyzer();
        let map = a.map();
        let f = map.lookup(entry).context("not a runtime entry")?;
        let primary = self.primary_row(f.range)?;
        let owner = map.lookup(primary.begin_rva).context("missing owner")?;
        let u = owner.unwind.as_ref().context("missing owner unwind")?;
        ensure!(
            owner.range == primary
                && matches!(u.version, 1 | 2)
                && u.chain.is_none()
                && matches!(u.frame_register, None | Some(5))
                && u.prologue_size > 0,
            "unsupported owner"
        );
        let cookie = u
            .handler_rva
            .map(|_| a.region_cookie_handler(primary))
            .transpose()?;
        let rows = self.adjacent_rows(primary)?;
        let end = rows.last().context("empty chain")?.end_rva;
        ensure!(rows.contains(&f.range), "not contiguous");
        let retry = matches!(check, fixed::ReadCheck::Relocated(disputed) if disputed.is_empty());
        let (mut layout, resumes) = if retry && rows.len() == 1 {
            ensure!(
                cookie.is_some() && entry == primary.begin_rva,
                "invalid cookie retry"
            );
            self.structural_image().relocated_cookie(primary)?
        } else {
            self.structural_image()
                .chained_layout(&rows)
                .or_else(|err| {
                    if rows.len() > 1 && cookie.is_none() && entry != rows.last().unwrap().begin_rva
                    {
                        self.structural_image()
                            .chained_table_layout(&rows, |pc| self.callers.address_taken(pc))
                            .map_err(|_| err)
                    } else {
                        Err(err)
                    }
                })?
        };
        if retry {
            layout.relocated_forms = true;
        }
        let g = layout.graph();
        // chained_layout already proves reachability from the primary.
        // A conditional branch can enter the first child too.
        let delta = self.placement_delta()?;
        let end_dest = delta.checked_add(end).context("chain overflow")?;
        let xdata_rva = end_dest
            .checked_next_multiple_of(4)
            .context("unaligned chain")?;
        let moved = RuntimeFunction {
            begin_rva: primary.begin_rva + delta,
            end_rva: primary.end_rva + delta,
            ..primary
        };
        let mut runtime = vec![moved];
        let mut xdata = Vec::new();
        let probe = region_probe(a, g);
        let islands = layout.inherited_roots(&rows, &resumes);
        let origins = Origins::compute(g, u, probe, &resumes, &islands)?;
        if matches!(check, fixed::ReadCheck::Relocated(_)) {
            let saved = u
                .codes
                .iter()
                .any(|c| matches!(c.op, Operation::Push { register: 7 }));
            ensure!(
                g.instructions()
                    .all(|loc| loc.instruction.repeat_width().is_none()
                        || saved && origins.external_repeat(loc)),
                "unverified cookie repeat"
            );
        }
        let mut states = vec![Saves::default()];
        for &r in &rows[1..] {
            let child = map
                .lookup(r.begin_rva)
                .and_then(|f| f.unwind.as_ref())
                .context("missing child")?;
            let parent = rows[..runtime.len()]
                .iter()
                .position(|p| Some(*p) == child.chain)
                .context("missing chain parent")?;
            let moved_parent = runtime[parent];
            states.push(check_secondary(g, r, child, u, &states[parent], &origins)?);
            let unwind_rva = xdata_rva
                .checked_add(u32::try_from(xdata.len())?)
                .context("chain metadata overflow")?;
            xdata.extend_from_slice(a.chain_prefix(r)?);
            for field in [
                moved_parent.begin_rva,
                moved_parent.end_rva,
                moved_parent.unwind_rva,
            ] {
                xdata.extend(field.to_le_bytes());
            }
            runtime.push(RuntimeFunction {
                begin_rva: r.begin_rva + delta,
                end_rva: r.end_rva + delta,
                unwind_rva,
            });
        }
        xdata_rva
            .checked_add(u32::try_from(xdata.len())?)
            .context("chain metadata overflow")?;
        if let Some(c) = cookie {
            for saves in &states {
                ensure!(
                    saves
                        .iter()
                        .all(|(&id, &(slot, _))| slot != c.slot && (id < 16 || slot + 8 != c.slot)),
                    "cookie overlaps child save"
                );
            }
        }
        verify_depth(
            g,
            &rows,
            u,
            &states,
            probe,
            (&resumes, &islands, layout.terminal_site()),
            &origins.releases,
        )?;
        // A standalone cookie handler has no landing pad. The only
        // required entry may be the primary itself.
        for b in &g.blocks {
            if b.edges
                .iter()
                .any(|e| e.kind == cfg::EdgeKind::Jump && e.resolution == cfg::Resolution::Indirect)
            {
                let row = rows.partition_point(|r| r.end_rva <= b.begin_rva);
                ensure!(states[row].is_empty(), "unverified child tail restores");
            }
        }
        let ssa = if rows.len() == 1
            && resumes.is_empty()
            && islands.is_empty()
            && !layout.has_region_roots()
        {
            ensure!(cookie.is_some(), "missing handler proof");
            ir::lift_regions(g, BTreeSet::from([primary.begin_rva]))?
        } else {
            layout.lift_region_ssa()?
        };
        if rows.len() == 1 {
            return self.finish_regions(layout, ssa, u, moved.begin_rva, Some(&origins.releases));
        }
        let CompiledRange::Regions(mut result) =
            self.finish_regions(layout, ssa, u, moved.begin_rva, Some(&origins.releases))?
        else {
            bail!("expected joint regions")
        };
        // No single row may describe the entire group.
        result.fragment.runtime = None;
        Ok(CompiledRange::Joined(Box::new(Joined {
            body: *result,
            sources: rows,
            runtime,
            xdata_rva,
            xdata,
        })))
    }
}

impl RangeCompiler<'_, '_> {
    pub(super) fn compile_eh_regions(
        &self,
        entry: u32,
        check: fixed::ReadCheck<'_>,
    ) -> Result<FixedBody<ir::RegionSsa>> {
        let destination = match check {
            fixed::ReadCheck::Normal => entry,
            fixed::ReadCheck::Relocated(_) => entry
                .checked_add(self.placement_delta()?)
                .context("placement overflow")?,
            _ => bail!("unsupported EH placement"),
        };
        let a = self.image_analyzer();
        let owner = a.map().lookup(entry).context("missing EH owner")?;
        let row = owner.range;
        let u = owner.unwind.as_ref().context("missing EH record")?;
        ensure!(
            entry == row.begin_rva
                && u.prologue_size > 0
                && !a
                    .map()
                    .lookup(row.end_rva)
                    .and_then(|r| r.unwind.as_ref())
                    .is_some_and(|n| n.chain == Some(row)),
            "requires grouped EH placement"
        );
        let (layout, resumes, proof) = self
            .structural_image()
            .eh_layout(row, destination != entry)?;
        let g = layout.graph();
        let probe = region_probe(a, g);
        let origins = Origins::compute(g, u, probe, &resumes, &proof.scopes.continuations)?;
        verify_depth(
            g,
            &[row],
            u,
            &[Saves::default()],
            probe,
            (
                &resumes,
                &proof.scopes.continuations,
                layout.terminal_site(),
            ),
            &origins.releases,
        )?;
        let ssa = if resumes.is_empty() && proof.scopes.continuations.is_empty() {
            ir::lift_regions(g, BTreeSet::from([entry]))?
        } else {
            layout.lift_region_ssa()?
        };
        let CompiledRange::Regions(body) = self.finish_regions_with_handler(
            layout,
            ssa,
            u,
            destination,
            Some(&origins.releases),
            Some(&proof),
        )?
        else {
            bail!("expected EH regions")
        };
        Ok(*body)
    }
}

// Keyed by architectural register (XMM starts at 16). The value is the
// completed-frame slot and the first PC at which the unwind rule is active.
type Saves = BTreeMap<u8, (u32, u32)>;

fn check_secondary(
    g: &cfg::Graph,
    r: RuntimeFunction,
    u: &UnwindInfo,
    parent: &UnwindInfo,
    inherited: &Saves,
    origins: &Origins,
) -> Result<Saves> {
    ensure!(
        u.stack_bytes == 0
            && u.frame_register == parent.frame_register
            && u.frame_offset == parent.frame_offset
            && u.prologue_size as u32 <= r.end_rva - r.begin_rva,
        "child changes inherited frame"
    );
    let limit = r.begin_rva + u32::from(u.prologue_size);
    let mut seen = BTreeSet::new();
    let mut slots = BTreeSet::new();
    let mut cursor = 0u32;
    for c in &parent.codes {
        match c.op {
            Operation::Push { register } => {
                seen.insert(register);
                slots.insert(cursor);
                cursor = cursor.checked_add(8).context("push offset overflow")?;
            }
            Operation::Allocate { bytes } => {
                cursor = cursor.checked_add(bytes).context("allocation overflow")?
            }
            Operation::Save { register, offset } => {
                seen.insert(register);
                slots.insert(offset);
            }
            Operation::SaveXmm { register, offset } => {
                seen.insert(16 + register);
                slots.insert(offset);
                slots.insert(offset.checked_add(8).context("XMM offset overflow")?);
            }
            Operation::SetFrame if parent.frame_register == Some(5) => {}
            _ => bail!("unsupported parent frame"),
        }
    }
    ensure!(
        u64::from(cursor) == parent.stack_bytes,
        "inconsistent parent frame"
    );
    let mut state = inherited.clone();
    for (&id, &(slot, _)) in &state {
        seen.insert(id);
        slots.insert(slot);
        if id >= 16 {
            slots.insert(slot + 8);
        }
    }
    for value in state.values_mut() {
        value.1 = r.begin_rva;
    }
    let mut last = 0;
    for c in u.codes.iter().rev() {
        let (id, offset, width) = match c.op {
            Operation::Save { register, offset } if nonvolatile(register) => (register, offset, 8),
            Operation::SaveXmm { register, offset } if (6..16).contains(&register) => {
                (16 + register, offset, 16)
            }
            _ => bail!("unsupported secondary operation"),
        };
        let hi = u64::from(offset) + u64::from(width);
        ensure!(
            c.end_offset >= last
                && c.end_offset <= u.prologue_size
                && seen.insert(id)
                && offset.is_multiple_of(width)
                && slots.insert(offset)
                && (width == 8 || (hi <= parent.stack_bytes && slots.insert(offset + 8)))
                && hi <= parent.stack_bytes + 40
                && !(u64::from(offset)..hi).contains(&parent.stack_bytes),
            "invalid child save slot"
        );
        last = c.end_offset;
        state.insert(id, (offset, r.begin_rva + u32::from(last)));
    }
    ensure!(last == u.prologue_size, "unrecorded child prologue");
    let mut remaining = u
        .codes
        .iter()
        .rev()
        .filter(|c| c.end_offset != 0)
        .peekable();
    let mut pc = r.begin_rva;
    let pos = g.blocks.partition_point(|b| b.begin_rva < pc);
    for loc in g.blocks[pos..]
        .iter()
        .flat_map(|b| &b.instructions)
        .take_while(|l| l.rva < limit)
    {
        ensure!(loc.rva == pc, "gap in child prologue");
        let inst = &loc.instruction;
        pc += u32::from(inst.len);
        let c = remaining.peek().context("unrecorded save")?;
        let expected = r.begin_rva + u32::from(c.end_offset);
        ensure!(
            pc <= expected && inst.modifier.is_none(),
            "invalid chained save offset"
        );
        if pc < expected {
            // Accept only transparent instructions between recorded saves.
            // No pending register may be modified before its own save.
            // A Win64 call preserves all pending nonvolatile registers.
            // The depth and fixed-layout passes separately verify the call.
            if matches!(inst.flow, Flow::Conditional | Flow::Jump | Flow::Call) {
                continue;
            }
            // A confirmed INT3 terminates its block. Its following block
            // must have separate reachability evidence from chained_layout.
            // Do not add a fallthrough or infer that a debugger resumes.
            if inst.flow == Flow::Trap
                && inst.mnemonic == "int3"
                && inst.len == 1
                && g.blocks.binary_search_by_key(&pc, |b| b.begin_rva).is_ok()
            {
                continue;
            }
            let transparent = origins.transparent(loc, &state, &slots, parent.stack_bytes);
            ensure!(
                transparent && inst.flow == Flow::Next,
                "unverified interleaved instruction"
            );
            continue;
        }
        let [base_mem!(_, _, bits), src] = inst.operands.as_slice() else {
            bail!("invalid chained store")
        };
        let slot = origins.slot(loc.rva);
        let ok = match c.op {
            Operation::Save { register, offset } => {
                inst.mnemonic == "mov"
                    && *bits == 64
                    && reg_num(*src) == Some(register)
                    && slot == Some(offset)
            }
            Operation::SaveXmm { register, offset } => {
                matches!(
                    inst.mnemonic,
                    "movaps" | "movups" | "movdqa" | "movdqu" | "movapd" | "movupd"
                ) && *bits == 128
                    && Frame::xmm(*src) == Some(register)
                    && slot == Some(offset)
            }
            _ => false,
        };
        ensure!(ok, "chained save disagrees with unwind");
        remaining.next();
    }
    ensure!(
        pc == limit && remaining.next().is_none(),
        "incomplete child prologue"
    );
    Ok(state)
}

// Preserve inherited RSP on every entry and every cross-row edge. Never
// infer a missing depth from the child's zero-allocation unwind record.
fn verify_depth(
    g: &cfg::Graph,
    rows: &[RuntimeFunction],
    u: &UnwindInfo,
    states: &[Saves],
    probe: Option<allocate::Probe>,
    (resumes, catches, terminal): (&BTreeSet<u32>, &BTreeSet<u32>, Option<u32>),
    releases: &Releases,
) -> Result<()> {
    let start = rows[0].begin_rva;
    let inherited = -i64::try_from(u.stack_bytes)?;
    // A transfer inside a prologue is only legal in the verified
    // constant-depth suffix. decode_split checks every incoming edge
    // against the set of saves active at its exact instruction boundary.
    let early = super::frame::EntrySplit::prove(g, u).filter(|s| {
        let target = rows.partition_point(|r| r.end_rva <= s.leaf);
        rows.get(target).is_some_and(|r| s.leaf >= r.begin_rva)
            && states
                .get(target)
                .is_some_and(|required| required.is_empty())
    });
    let split = std::cell::OnceCell::new();
    let mut depths = BTreeMap::new();
    let mut pending = std::collections::VecDeque::from([(start, 0i64)]);
    pending.extend(catches.iter().map(|&pc| (pc, inherited)));
    while let Some((pc, mut sp)) = pending.pop_front() {
        if let Some(old) = depths.insert(pc, sp) {
            ensure!(old == sp, "inconsistent joined RSP");
            continue;
        }
        let b = &g.blocks[g
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .ok()
            .context("missing joined block")?];
        let row = rows.partition_point(|r| r.end_rva <= pc);
        if row > 0 && rows[row].begin_rva == pc {
            ensure!(
                sp == inherited || (sp == 0 && early.is_some_and(|s| pc == s.leaf)),
                "invalid inherited RSP"
            );
        }
        let incoming_depth = sp;
        for loc in &b.instructions {
            let i = &loc.instruction;
            sp = sp
                .checked_add(allocate::delta(
                    i,
                    loc.rva,
                    probe,
                    releases.get(&pc).copied(),
                )?)
                .context("joined RSP overflow")?;
            match i.flow {
                Flow::Return => ensure!(sp == 0, "unbalanced joined return"),
                Flow::Call if probe.is_some_and(|p| p.call == loc.rva) => {}
                Flow::Call => ensure!(allocate::valid_call_frame(sp), "invalid joined call frame"),
                _ => {}
            }
        }
        if resumes.contains(&b.end_rva) {
            ensure!(b.end_rva<rows[row].end_rva && b.end_rva>=start+u32::from(u.prologue_size)
                && b.instructions.last().is_some_and(|l|l.instruction.mnemonic=="int3" && l.instruction.len==1),
                "invalid chain resume");
            pending.push_back((b.end_rva, sp));
        }
        for edge in &b.edges {
            if edge.resolution == cfg::Resolution::Block {
                let to = u32::try_from(edge.target_rva.context("missing block")?)?;
                if edge.kind == cfg::EdgeKind::Call {
                    ensure!(to == start, "interior joined call");
                    continue;
                }
                if pc == start && sp == 0 && early.is_some_and(|s| s.leaf == to || s.setup == to) {
                    // Both arms still have entry state. The return arm has
                    // no frame accesses. Check depth agreement at its join.
                    pending.push_back((to, sp));
                    continue;
                }
                ensure!(
                    to >= start + u32::from(u.prologue_size)
                        || probe.is_some_and(|p| p.call == edge.from_rva
                            && p.subtract == to
                            && edge.kind == cfg::EdgeKind::Continuation)
                        || (probe.is_none()
                            && sp == inherited
                            && row == 0
                            && start + u32::from(u.prologue_size) <= rows[0].end_rva
                            && *split.get_or_init(|| homes::split_region(g, u).is_ok())),
                    "reentered joined prologue"
                );
                if !(rows[row].begin_rva..rows[row].end_rva).contains(&to) {
                    let released = sp == 0
                        && incoming_depth == inherited
                        && edge.kind == cfg::EdgeKind::Fallthrough
                        && early.is_some_and(|s| s.leaf == to && s.released(b, u));
                    ensure!(sp == inherited || released, "cross-region RSP mismatch");
                }
                let target = rows.partition_point(|r| r.end_rva <= to);
                let required = states.get(target).context("invalid target row")?;
                // A zero-offset code is an incoming obligation, never a
                // synthetic save. Every edge must deliver the same slot.
                for (&reg, &(slot, at)) in required {
                    if at <= to {
                        ensure!(
                            states[row]
                                .get(&reg)
                                .is_some_and(|&(saved, when)| saved == slot && when <= b.end_rva),
                            "missing incoming chained save"
                        );
                    }
                }
                pending.push_back((to, sp));
            } else if edge.kind != cfg::EdgeKind::Call {
                if edge.resolution == cfg::Resolution::RangeEnd
                    && edge.kind == cfg::EdgeKind::Fallthrough
                    && terminal == Some(edge.from_rva)
                    && b.end_rva == g.range.end_rva
                {
                    continue;
                }
                ensure!(
                    edge.kind == cfg::EdgeKind::Jump && sp == 0,
                    "unverified external joined exit"
                );
            }
        }
    }
    ensure!(depths.len() == g.blocks.len(), "missing joined depth");
    Ok(())
}

// The cookie may follow the last unwind operation or sit between
// allocation and delayed saves. Validate both against the full record.
pub(super) fn cookie_frame(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
) -> Result<Frame> {
    let primary = a
        .map()
        .lookup(g.range.begin_rva)
        .context("missing cookie owner")?
        .range;
    let c = a.region_cookie_handler(primary)?;
    verify_cookie_setup(a, g, u, probe, primary, c, true)
}
pub(super) fn checked_cookie_frame(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
    primary: RuntimeFunction,
    c: cfg::CookieHandler,
) -> Result<Frame> {
    verify_cookie_setup(a, g, u, probe, primary, c, false)
}

fn verify_cookie_setup(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
    primary: RuntimeFunction,
    c: cfg::CookieHandler,
    joint: bool,
) -> Result<Frame> {
    let mut prefix = u.clone();
    prefix.handler_rva = None;
    prefix.exception_handler = false;
    prefix.termination_handler = false;
    prefix.prologue_size = u.codes.first().context("empty cookie frame")?.end_offset;
    let interleaved = prefix.prologue_size == u.prologue_size;
    let frame = match probe {
        None if interleaved => homes::split_region(g, u)?,
        Some(p) => homes::argument_prefix(g, &prefix, Some(p.bytes))
            .and_then(|f| {
                f.check_fixed_record(&prefix, None)?;
                Ok(f)
            })
            .or_else(|_| homes::decode(g, &prefix, probe, true))?,
        None => homes::decode(g, &prefix, None, true)?,
    };
    frame.check_fixed_record(&prefix, None)?;
    ensure!(
        frame.cookie_slot_available(c.slot),
        "cookie outside allocation"
    );
    let start = primary
        .begin_rva
        .checked_add(u32::from(prefix.prologue_size))
        .context("cookie setup overflow")?;
    let end = primary
        .begin_rva
        .checked_add(u32::from(u.prologue_size))
        .context("cookie end overflow")?;
    ensure!(end <= primary.end_rva, "cookie past primary");
    let (start, end) = if interleaved {
        let allocation = u
            .codes
            .iter()
            .find(|code| matches!(code.op, Operation::Allocate { .. }))
            .context("no cookie allocation")?;
        let start = primary
            .begin_rva
            .checked_add(allocation.end_offset.into())
            .context("cookie allocation overflow")?;
        // Require one straight-line entry through the entire setup.
        // A branch into the sequence or back to it would bypass a step
        // or change the cookie after the function has begun.
        let first = g.blocks.first().context("missing cookie entry")?;
        let mut after = first
            .instructions
            .iter()
            .skip_while(|l| l.rva < start)
            .peekable();
        let mut setup = start;
        // split_region already matched each save's full address, register and
        // unwind PC. Only these consecutive stores can precede the cookie load.
        if joint {
            while let Some(loc) =
                after.next_if(|l| l.rva == setup && frame.vector_save_at(primary.begin_rva, l))
            {
                setup = setup
                    .checked_add(loc.instruction.len.into())
                    .context("cookie save overflow")?;
            }
        }
        let store = after.nth(2).context("missing cookie store")?;
        let limit = store
            .rva
            .checked_add(store.instruction.len.into())
            .context("cookie setup overflow")?;
        ensure!(
            first.begin_rva == primary.begin_rva && limit < end,
            "invalid delayed cookie"
        );
        (setup, limit)
    } else {
        (start, end)
    };
    check_cookie_store(a, g, &frame, c, start, end)?;
    Ok(frame)
}

pub(super) fn gs_cleanup_frame(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
    c: cfg::CookieHandler,
    slot: u32,
) -> Result<Frame> {
    let mut prefix = u.clone();
    prefix.prologue_size = u.codes.first().context("missing GS frame")?.end_offset;
    let mut start = g
        .range
        .begin_rva
        .checked_add(prefix.prologue_size.into())
        .context("GS setup overflow")?;
    let end = g
        .range
        .begin_rva
        .checked_add(u.prologue_size.into())
        .context("GS setup overflow")?;
    ensure!(start < end && end <= g.range.end_rva, "invalid GS setup");
    // With no delayed saves the state store follows the final unwind
    // operation. Otherwise its address must be proven inside the prefix.
    let frame = if let Ok(f) = homes::cleanup_setup(g, &prefix, probe, slot) {
        f
    } else {
        let f = homes::decode(g, &prefix, probe, true)?;
        let loc = g
            .instructions()
            .find(|l| l.rva == start)
            .context("missing FH3 initialization")?;
        ensure!(
            homes::cleanup_state(&loc.instruction, &f, slot, None),
            "invalid FH3 state initialization"
        );
        start = start
            .checked_add(loc.instruction.len.into())
            .context("GS setup overflow")?;
        f
    };
    ensure!(
        c.slot != slot && frame.cookie_slot_available(slot) && frame.cookie_slot_available(c.slot),
        "invalid GS FH3 slot"
    );
    check_cookie_store(a, g, &frame, c, start, end)?;
    Ok(frame)
}

fn check_cookie_store(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    c: cfg::CookieHandler,
    start: u32,
    end: u32,
) -> Result<()> {
    let code = a.code_bytes(start, end)?;
    let [
        0x48,
        0x8b,
        0x05,
        d0,
        d1,
        d2,
        d3,
        0x48,
        0x33,
        0xc4,
        store @ ..,
    ] = code
    else {
        bail!("unknown cookie setup")
    };
    let delta = i32::from_le_bytes([*d0, *d1, *d2, *d3]);
    ensure!(
        (start + 7).checked_add_signed(delta) == Some(c.cookie_rva),
        "cookie global mismatch"
    );
    let (bias, disp) = match store {
        [0x48, 0x89, 0x84, 0x24, d @ ..] if d.len() == 4 => (0, i32::from_le_bytes(d.try_into()?)),
        [0x48, 0x89, 0x44, 0x24, d] => (0, i32::from(*d as i8)),
        [0x48, 0x89, 0x85, d @ ..] if d.len() == 4 => (
            frame.frame_pointer.context("unknown cookie base")? + frame.size(),
            i32::from_le_bytes(d.try_into()?),
        ),
        [0x48, 0x89, 0x45, d] => (
            frame.frame_pointer.context("unknown cookie base")? + frame.size(),
            i32::from(*d as i8),
        ),
        _ => bail!("unknown cookie store"),
    };
    ensure!(
        i64::from(bias) + i64::from(disp) == i64::from(c.slot),
        "cookie store disagrees with metadata"
    );
    let pcs: Vec<_> = g
        .instructions()
        .take_while(|l| l.rva < end)
        .filter(|l| l.rva >= start)
        .map(|l| l.rva)
        .collect();
    ensure!(pcs == [start, start + 7, start + 10], "split cookie setup");
    Ok(())
}

pub(super) fn region_probe(a: &Analyzer<'_>, g: &cfg::Graph) -> Option<allocate::Probe> {
    let bytes = arguments::fixed_probe(a, g).ok()?;
    Some(allocate::Probe {
        call: g.blocks.first()?.instructions.last()?.rva,
        subtract: g.blocks.get(1)?.begin_rva,
        bytes,
    })
}
