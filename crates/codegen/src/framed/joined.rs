//! A verified chain is one placement unit, never a set of independent entries.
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
    /// Independently entered EH members, keyed by original start.
    pub funclets: BTreeMap<u32, ir::RegionSsa>,
    pub sources: Vec<RuntimeFunction>,
    pub runtime: Vec<RuntimeFunction>,
    /// Appended immediately after the aligned code span. Includes child trailers.
    pub xdata_rva: u32,
    pub xdata: Vec<u8>,
}

impl Joined {
    pub fn member(&self, begin: u32, end: u32) -> Result<&[u8]> {
        let index = self
            .sources
            .iter()
            .position(|r| r.begin_rva == begin && r.end_rva == end)
            .context("not a joined member")?;
        let placed = self.runtime.get(index).context("missing placed row")?;
        let base = self.body.fragment.begin_rva;
        let start = placed
            .begin_rva
            .checked_sub(base)
            .context("invalid placed row")?;
        let stop = placed
            .end_rva
            .checked_sub(base)
            .context("invalid placed row")?;
        ensure!(
            stop.checked_sub(start) == end.checked_sub(begin),
            "changed member length"
        );
        self.body
            .fragment
            .bytes
            .get(start as usize..stop as usize)
            .context("missing member bytes")
    }
}

// Only a successful chained_table_layout can supply the trailing data
// row. Its proof covers every byte and rules out entries into the table.
// Reject any disagreement with the graph or the caller's own row.
fn caller_code_end(
    child: RuntimeFunction,
    last: RuntimeFunction,
    table: Option<RuntimeFunction>,
    blocks: &[cfg::Block],
) -> Option<u32> {
    let Some(data) = table else {
        return Some(last.end_rva);
    };
    let range = i64::from(data.begin_rva)..i64::from(data.end_rva);
    (data == last
        && data.begin_rva < data.end_rva
        && child.end_rva <= data.begin_rva
        && blocks.iter().all(|b| {
            b.end_rva <= data.begin_rva
                && b.edges
                    .iter()
                    .all(|e| !e.target_rva.is_some_and(|pc| range.contains(&pc)))
        }))
    .then_some(data.begin_rva)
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
        Ok(self.verified_chain(&rows, u, false)?.0)
    }

    pub(super) fn primary_row(&self, row: RuntimeFunction) -> Result<RuntimeFunction> {
        let map = self.image_analyzer().map();
        // A shrink-wrapped save can itself be the parent of another save.
        // Follow exact, strictly earlier triples and reject cycles or truncation.
        let mut primary = row;
        for _ in 0..=cfg::MAX_CHAIN_DEPTH {
            let record = map.lookup(primary.begin_rva).context("missing ancestor")?;
            ensure!(record.range == primary, "mismatched ancestor");
            let Some(parent) = record
                .unwind
                .as_ref()
                .context("missing ancestor unwind")?
                .chain
            else {
                return Ok(primary);
            };
            ensure!(parent.end_rva <= primary.begin_rva, "non-backward chain");
            primary = parent;
        }
        bail!("runtime chain too deep")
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
        let (layout, limit, table) = self.verified_chain(&rows, u, true)?;
        let first = primary.end_rva;
        let last = *rows.last().context("missing child")?;
        // A standalone decode of table data can invent a fallthrough
        // inside the table. Keep the full code span for all other layouts.
        let end = caller_code_end(child, last, table, &layout.graph().blocks)
            .context("invalid caller code extent")?;
        ensure!(
            !a.referenced_span(first, end)?
                || self
                    .callers
                    .internal_child_entries(layout.graph(), first, end, None),
            "unverified secondary caller entry"
        );
        Ok((layout, limit))
    }

    // A GS target may continue through adjacent runtime records. Check
    // the inherited saves and all releases before using the combined graph.
    pub(super) fn cookie_tail(
        &self,
        row: RuntimeFunction,
        u: &UnwindInfo,
        c: cfg::CookieHandler,
    ) -> Result<(cfg::Graph, Frame, u32)> {
        ensure!(
            u.version == 1 && u.frame_register.is_none() && u.prologue_size > 0,
            "unsupported chained GS owner"
        );
        let rows = self.adjacent_rows(row)?;
        ensure!(rows.len() > 1, "single GS owner");
        let (layout, limit, _) = self.verified_chain(&rows, u, false)?;
        ensure!(
            layout.open_tables.is_empty()
                && layout.terminal_site().is_none()
                && c.slot.checked_add(8).is_some_and(|end| end <= limit),
            "unverified GS chain"
        );
        let graph = layout.into_tail_graph().0;
        let frame = cookie_frame(self.image_analyzer(), &graph, u, None)?;
        Ok((
            graph,
            frame,
            rows.last().context("missing GS child")?.end_rva,
        ))
    }

    // Reuse placement's catch roots without moving the destination. Verify
    // stack depth from every continuation before the tail walker collects
    // stack requirements over all blocks, including exceptional exits.
    pub(super) fn catch_tail(&self, row: RuntimeFunction, u: &UnwindInfo) -> Result<cfg::Graph> {
        ensure!(
            u.prologue_size > 0 && u.exception_handler,
            "unsupported EH tail"
        );
        let a = self.image_analyzer();
        // Both profiles inherit the live owner frame at every catch return.
        let check =
            |g: &cfg::Graph, resumes: &BTreeSet<u32>, catches: &BTreeSet<u32>| -> Result<()> {
                ensure!(region_probe(a, g).is_none(), "unsupported EH tail probe");
                let origins = Origins::compute(g, u, None, resumes, catches)?;
                verify_depth(
                    g,
                    &[row],
                    u,
                    &[Saves::default()],
                    None,
                    (resumes, catches, None),
                    &origins.releases,
                )
            };
        if let Ok((layout, resumes, proof)) = self.structural_image().eh_layout(row, true)
            && layout.open_tables.is_empty()
            && resumes.is_empty()
            && layout.terminal_site().is_none()
            && u.handler_rva == Some(proof.handler_rva)
            && layout
                .inherited_roots(&[row], &proof.scopes.continuations)
                .is_empty()
            && a.verify_tail_catches(&proof).is_ok()
        {
            check(layout.graph(), &resumes, &proof.scopes.continuations)?;
            return Ok(layout.into_tail_graph().0);
        }
        let (g, resumes, catches) = a.stationary_catch_graph(row)?;
        ensure!(
            g.unvisited.iter().all(|r| r.end_rva == row.end_rva
                && r.end_rva.checked_sub(r.begin_rva) == Some(1)
                && a.rx_code_bytes(r.begin_rva, r.end_rva) == Some(&[0xcc][..])),
            "unresolved catch tail"
        );
        check(&g, &resumes, &catches)?;
        Ok(g)
    }

    fn verified_chain(
        &self,
        rows: &[RuntimeFunction],
        u: &UnwindInfo,
        caller: bool,
    ) -> Result<(structural::StructuralIr<'_>, u32, Option<RuntimeFunction>)> {
        let a = self.image_analyzer();
        let map = a.map();
        let image = self.structural_image();
        let mut table = None;
        let (layout, resumes) = image.chained_layout(rows).or_else(|err| {
            if !caller || rows.len() < 3 || u.handler_rva.is_some() {
                return Err(err);
            }
            // A final chained row may consist entirely of switch data.
            // Require exact table coverage and replay every case edge.
            if let Ok(result) =
                image.chained_table_layout(rows, |pc| self.callers.address_taken(pc))
            {
                table = rows.last().copied();
                return Ok(result);
            }
            // A switch may depend on an image base set by the primary.
            // Require the same single-entry proof as joined placement.
            // chained_caller also checks every recorded cross-row entry.
            if !err.is::<structural::UnresolvedSwitches>()
                && !err.is::<structural::DisconnectedDispatch>()
                && !err.is::<structural::ChangedSwitchProof>()
            {
                return Err(err);
            }
            let Ok(result) = image.joined_image_layout(rows) else {
                return Err(err);
            };
            let end = result.0.graph().range.end_rva;
            if (rows[0].begin_rva + 1..end).any(|pc| self.callers.address_taken(pc)) {
                return Err(err);
            }
            Ok(result)
        })?;
        let g = layout.graph();
        let islands = layout.inherited_roots(rows, &resumes);
        // Only the caller replay checks the physical allocation and excludes
        // the probe call itself from the outgoing argument dataflow.
        let probe = region_probe(a, g);
        ensure!(
            resumes.is_empty() && islands.is_empty() && (caller || probe.is_none()),
            "unsupported secondary entry"
        );
        let origins = Origins::compute(g, u, probe, &resumes, &islands)?;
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
            probe,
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
        Ok((layout, limit, table))
    }

    pub(super) fn joined(&self, entry: u32) -> Result<CompiledRange> {
        self.joined_checked(entry, fixed::ReadCheck::Normal)
    }

    pub(super) fn joined_checked(
        &self,
        entry: u32,
        check: fixed::ReadCheck<'_>,
    ) -> Result<CompiledRange> {
        self.place_chain(entry, check, false)
    }

    pub(super) fn place_chain(
        &self,
        entry: u32,
        check: fixed::ReadCheck<'_>,
        split: bool,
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
            .map(|_| {
                if split {
                    a.split_cookie_descriptor(primary)
                } else {
                    a.region_cookie_handler(primary)
                }
            })
            .transpose()?;
        let rows = if split {
            self.structural_image().split_chain_rows(primary)?
        } else {
            self.adjacent_rows(primary)?
        };
        let last = rows.last().context("empty chain")?;
        ensure!(rows.contains(&f.range), "not contiguous");
        let retry = matches!(check, fixed::ReadCheck::Relocated(disputed) if disputed.is_empty());
        let (mut layout, resumes) = if split {
            let proof = self.structural_image().split_chain_layout(&rows)?;
            for (&previous, &row) in rows.iter().zip(&rows[1..]) {
                ensure!(
                    !self.callers.address_taken(row.begin_rva)
                        && self.callers.internal_child_entries(
                            proof.0.graph(),
                            row.begin_rva,
                            row.end_rva,
                            Some((previous, row))
                        ),
                    "independent split child entry"
                );
            }
            proof
        } else if retry && rows.len() == 1 {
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
                })
                .or_else(|err| {
                    if rows.len() < 2
                        || !(err.is::<structural::UnresolvedSwitches>()
                            || err.is::<structural::DisconnectedDispatch>()
                            || err.is::<structural::ChangedSwitchProof>())
                    {
                        return Err(err);
                    }
                    let Ok(proof) = self.structural_image().joined_image_layout(&rows) else {
                        return Err(err);
                    };
                    // The shared register facts are valid only for calls to
                    // the primary. Reconcile cross-row transfers after case
                    // discovery, when every local predecessor is available.
                    if (primary.begin_rva + 1..last.end_rva)
                        .any(|pc| self.callers.address_taken(pc))
                        || a.referenced_span(primary.end_rva, last.end_rva)?
                            && !self.callers.internal_child_entries(
                                proof.0.graph(),
                                primary.end_rva,
                                last.end_rva,
                                None,
                            )
                    {
                        return Err(err);
                    }
                    Ok(proof)
                })
                .or_else(|err| {
                    if rows.len() < 2 || cookie.is_some() || entry >= last.begin_rva {
                        return Err(err);
                    }
                    // Only a fully replayed graph may carry an image-base fact
                    // across a chain boundary. The last row is data, never an entry.
                    let Ok(proof) = self.structural_image().trailing_table_layout(
                        &rows,
                        |pc| self.callers.address_taken(pc),
                        true,
                    ) else {
                        return Err(err);
                    };
                    if primary.end_rva < last.begin_rva
                        && a.referenced_span(primary.end_rva, last.begin_rva)?
                        && !self.callers.internal_child_entries(
                            proof.0.graph(),
                            primary.end_rva,
                            last.begin_rva,
                            None,
                        )
                    {
                        return Err(err);
                    }
                    Ok(proof)
                })?
        };
        if retry || split {
            layout.relocated_forms = true;
        }
        let g = layout.graph();
        // chained_layout already proves reachability from the primary.
        // A conditional branch can enter the first child too.
        let delta = self.placement_delta()?;
        let destination = primary
            .begin_rva
            .checked_add(delta)
            .context("chain overflow")?;
        let placed = |r: &RuntimeFunction| -> Result<(u32, u32)> {
            let start = destination
                .checked_add(layout.placement_offset(r.begin_rva)?)
                .context("chain overflow")?;
            let stop = start
                .checked_add(r.end_rva - r.begin_rva)
                .context("chain overflow")?;
            Ok((start, stop))
        };
        let end_dest = placed(last)?.1;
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
        let probe = region_probe(a, g).or_else(|| guarded_region_probe(a, g, u));
        let islands = layout.inherited_roots(&rows, &resumes);
        let origins = Origins::with_image(g, u, probe, &resumes, &islands, Some(a))?;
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
            let (begin_rva, end_rva) = placed(&r)?;
            runtime.push(RuntimeFunction {
                begin_rva,
                end_rva,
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
            let c = cookie.context("missing handler proof")?;
            if g.instructions()
                .any(|l| matches!(l.instruction.mnemonic, "cpuid" | "xgetbv"))
            {
                verify_processor_region(a, g, u, c)?;
                ir::lift_processor_region(g)?
            } else {
                ir::lift_regions(g, BTreeSet::from([primary.begin_rva]))?
            }
        } else {
            layout.lift_region_ssa()?
        };
        // A handler-free chain can select the alternate word prefix order
        // under the ordinary SSA proof. Do not extend cookie or split retries.
        if cookie.is_none() && !split && rows.len() > 1 && matches!(check, fixed::ReadCheck::Normal)
        {
            layout.word_repeats = verified_word_repeats(g, u, &rows, &states);
        }
        if rows.len() == 1 {
            return self.finish_regions(layout, ssa, u, moved.begin_rva, Some(&origins.releases));
        }
        let CompiledRange::Regions(mut result) =
            self.finish_regions(layout, ssa, u, moved.begin_rva, Some(&origins.releases))?
        else {
            bail!("expected joint regions")
        };
        ensure!(
            result.fragment.end_rva == end_dest,
            "inconsistent joined placement"
        );
        // No single row may describe the entire group.
        result.fragment.runtime = None;
        Ok(CompiledRange::Joined(Box::new(Joined {
            body: *result,
            funclets: BTreeMap::new(),
            sources: rows,
            runtime,
            xdata_rva,
            xdata,
        })))
    }
}

fn catch_call_target(a: &Analyzer<'_>, target: u32) -> bool {
    if a.map()
        .lookup(target)
        .is_some_and(|f| f.range.begin_rva == target && f.unwind.is_some())
    {
        return true;
    }
    let Some(end) = target.checked_add(6) else {
        return false;
    };
    let Ok([0xff, 0x25, disp @ ..]) = a.code_bytes(target, end) else {
        return false;
    };
    let Ok(field) = disp.try_into() else {
        return false;
    };
    end.checked_add_signed(i32::from_le_bytes(field))
        .is_some_and(|slot| a.imports().contains_key(&slot))
}

impl RangeCompiler<'_, '_> {
    // A catch has a separate entry frame. Keep its SSA distinct, while
    // publishing code, unwind rows and HandlerTypes as one placement.
    pub(super) fn compile_rethrows(
        &self,
        owner: RuntimeFunction,
        entry: u32,
    ) -> Result<CompiledRange> {
        let (body, proof) = self.eh_body(
            owner.begin_rva,
            fixed::ReadCheck::Relocated(&BTreeSet::new()),
        )?;
        self.join_fh3(owner, entry, body, proof)
    }
    pub(super) fn compile_eh_placement(
        &self,
        owner: RuntimeFunction,
        check: fixed::ReadCheck<'_>,
    ) -> Result<CompiledRange> {
        let (body, proof) = self.eh_body(owner.begin_rva, check)?;
        if proof.fh3.as_ref().is_some_and(|m| m.frame_catch_group()) {
            return self.join_fh3(owner, owner.begin_rva, body, proof);
        }
        Ok(CompiledRange::Regions(Box::new(body)))
    }

    fn join_fh3(
        &self,
        owner: RuntimeFunction,
        entry: u32,
        mut body: FixedBody<ir::RegionSsa>,
        proof: cfg::SourceHandler,
    ) -> Result<CompiledRange> {
        let map = proof.fh3.as_ref().context("missing FH3 owner")?;
        let returning = map.has_returning_catches();
        let frag = &mut body.fragment;
        let sources = map.group_sources().context("missing rethrow group")?;
        ensure!(
            sources[0] == owner
                && ((map.frame_catch_group() && entry == owner.begin_rva)
                    || sources[1..].iter().any(|r| r.begin_rva == entry))
                && map.permits_group(owner.begin_rva, frag.begin_rva, &proof.scopes)
                && frag.end_rva - frag.begin_rva == owner.end_rva - owner.begin_rva
                && (frag.pending_unwind.is_some() != returning)
                && frag.exception_table.is_none(),
            "uncertified FH3 placement"
        );
        // A nested catch can resume in a funclet emitted later.
        let mut starts = vec![frag.begin_rva];
        let mut end = frag.end_rva;
        for row in &sources[1..] {
            let start = end
                .checked_add(row.begin_rva.wrapping_sub(end) % 16)
                .context("rethrow alignment")?;
            end = start
                .checked_add(row.end_rva - row.begin_rva)
                .context("rethrow extent")?;
            starts.push(start);
        }
        let mut funclets = BTreeMap::new();
        let a = self.image_analyzer();
        for (row, &start) in sources[1..].iter().zip(&starts[1..]) {
            let pc = row.begin_rva;
            let resume = map.catch_continuation(pc);
            ensure!(
                resume.is_some() == returning,
                "incomplete catch continuation map"
            );
            let mut g = a.at(pc)?;
            ensure!(
                g.range.begin_rva == pc
                    && g.range.end_rva == row.end_rva
                    && g.range.unwind_rva == Some(row.unwind_rva)
                    && g.issues.is_empty()
                    && g.unvisited.is_empty()
                    && g.instructions().all(|l| matches!(
                        l.instruction.flow,
                        Flow::Next | Flow::Call
                    ) || (!returning
                        && map.frame_catch_group()
                        && l.instruction.flow == Flow::Jump
                        && l.instruction.len == 2
                        && row.end_rva.checked_sub(3) == Some(l.rva)
                        && l.instruction.direct_target() == Some(i64::from(row.end_rva - 1)))
                        || (!returning
                            && map.frame_catch_group()
                            && l.instruction.flow == Flow::Trap
                            && l.instruction.mnemonic == "int3"
                            && l.rva + 1 == row.end_rva)
                        || (resume.is_some()
                            && l.instruction.flow == Flow::Return
                            && l.rva + 1 == row.end_rva)),
                "unsupported rethrow graph"
            );
            // The enclosing proof owns dispatch and proves either the terminal
            // throw or the RAX continuation. Lift ordinary edges separately.
            if resume.is_some() {
                let unwind = a
                    .map()
                    .lookup(pc)
                    .and_then(|r| r.unwind.as_ref())
                    .context("missing catch unwind")?;
                verify_depth(
                    &g,
                    &[*row],
                    unwind,
                    &[Saves::default()],
                    None,
                    (&BTreeSet::new(), &BTreeSet::new(), None),
                    &BTreeMap::new(),
                )?;
            }
            g.exception = None;
            let ssa = ir::lift_regions(&g, BTreeSet::from([pc]))?;
            let blocks = self.select_rethrow(&g, ssa.blocks())?;
            let pad = start - frag.end_rva;
            frag.end_rva = start + (row.end_rva - pc);
            frag.bytes.extend(std::iter::repeat_n(0xcc, pad as usize));
            let offset = frag.bytes.len();
            for b in blocks.blocks {
                ensure!(
                    b.begin_rva - pc == (frag.bytes.len() - offset) as u32,
                    "gap in rethrow"
                );
                frag.bytes.extend(b.bytes());
            }
            ensure!(
                frag.bytes.len() - offset == (row.end_rva - pc) as usize,
                "short rethrow"
            );
            // Only the final LEA into RAX can target the moved group.
            // All other RIP operands must still resolve in the original image.
            let mut rebound = false;
            for l in g.instructions() {
                let at = (l.rva - pc) as usize;
                let new_pc = start + (l.rva - pc);
                let bytes = &mut frag.bytes[offset + at..offset + at + l.instruction.len as usize];
                if let Some(resume) = resume
                    && let Some(Operand::Memory { displacement, .. }) =
                        l.instruction.operands.iter().find(|op| {
                            matches!(
                                op,
                                Operand::Memory {
                                    base: Some("rip"),
                                    index: None,
                                    address_bits: 64,
                                    segment: None,
                                    ..
                                }
                            )
                        })
                {
                    let target = u32::try_from(
                        i64::from(l.rva) + bytes.len() as i64 + i64::from(*displacement),
                    )?;
                    let internal = target == resume;
                    ensure!(
                        bytes.ends_with(&displacement.to_le_bytes())
                            && if internal {
                                !rebound
                                    && bytes.starts_with(&[0x48, 0x8d, 0x05])
                                    && bytes.len() == 7
                            } else {
                                !sources
                                    .iter()
                                    .any(|r| (r.begin_rva..r.end_rva).contains(&target))
                                    && ((l.instruction.mnemonic == "lea"
                                        && target < a.map().headers.image_size)
                                        || (l.instruction.flow == Flow::Call
                                            && a.imports().contains_key(&target)))
                            },
                        "unverified catch reference"
                    );
                    let dest = if internal {
                        rebound = true;
                        let (member, &dest) = sources
                            .iter()
                            .zip(&starts)
                            .find(|(r, _)| (r.begin_rva..r.end_rva).contains(&target))
                            .context("unmapped FH3 resume")?;
                        dest + (target - member.begin_rva)
                    } else {
                        target
                    };
                    let d =
                        i32::try_from(i64::from(dest) - i64::from(new_pc) - bytes.len() as i64)?;
                    let i = bytes.len() - 4;
                    bytes[i..].copy_from_slice(&d.to_le_bytes());
                    let mut expected = l.instruction.clone();
                    for op in &mut expected.operands {
                        if let Operand::Memory {
                            base: Some("rip"),
                            displacement,
                            ..
                        } = op
                        {
                            *displacement = d;
                        }
                    }
                    ensure!(
                        volcanica_x64::decode_typed(bytes, new_pc)? == expected,
                        "invalid catch relocation"
                    );
                    frag.references.push(structural::Reference {
                        source_rva: l.rva,
                        relocated_rva: new_pc,
                        target_rva: dest,
                        kind: "rip",
                    });
                    frag.changed += 1;
                } else if l.instruction.flow == Flow::Jump {
                    ensure!(
                        bytes == [0xeb, 0]
                            && volcanica_x64::decode_typed(bytes, new_pc)?.direct_target()
                                == Some(i64::from(frag.end_rva - 1)),
                        "invalid rethrow trap target"
                    );
                } else if l.instruction.flow == Flow::Call {
                    let target = u32::try_from(
                        l.instruction
                            .direct_target()
                            .context("indirect rethrow call")?,
                    )?;
                    ensure!(
                        bytes.len() == 5
                            && bytes[0] == 0xe8
                            && (resume.is_none() || catch_call_target(a, target))
                            && !sources
                                .iter()
                                .any(|r| (r.begin_rva..r.end_rva).contains(&target)),
                        "ambiguous rethrow call"
                    );
                    let delta = i32::try_from(i64::from(target) - i64::from(new_pc) - 5)?;
                    bytes[1..].copy_from_slice(&delta.to_le_bytes());
                    let decoded = volcanica_x64::decode_typed(bytes, new_pc)?;
                    ensure!(
                        decoded.flow == Flow::Call
                            && decoded.direct_target() == Some(i64::from(target)),
                        "moved rethrow call"
                    );
                    frag.references.push(structural::Reference {
                        source_rva: l.rva,
                        relocated_rva: new_pc,
                        target_rva: target,
                        kind: "external",
                    });
                    frag.changed += 1;
                } else {
                    ensure!(
                        volcanica_x64::decode_typed(bytes, new_pc)? == l.instruction,
                        "position dependent rethrow"
                    );
                }
                frag.encoded += 1;
            }
            ensure!(rebound == resume.is_some(), "missing FH3 resume reference");
            funclets.insert(pc, ssa);
        }
        let xdata_rva = frag
            .end_rva
            .checked_add(3)
            .context("rethrow unwind alignment")?
            & !3;
        let (runtime, xdata) = map.relocate_group(&starts, xdata_rva)?;
        frag.runtime = None;
        frag.pending_unwind = None;
        frag.pending_unwind_rva = None;
        Ok(CompiledRange::Joined(Box::new(Joined {
            body,
            funclets,
            sources,
            runtime,
            xdata_rva,
            xdata,
        })))
    }
    pub(super) fn compile_eh_regions(
        &self,
        entry: u32,
        check: fixed::ReadCheck<'_>,
    ) -> Result<FixedBody<ir::RegionSsa>> {
        let (body, proof) = self.eh_body(entry, check)?;
        ensure!(
            proof.fh3.as_ref().is_none_or(|m| !m.frame_catch_group()),
            "requires grouped FH3 placement"
        );
        Ok(body)
    }

    fn eh_body(
        &self,
        entry: u32,
        check: fixed::ReadCheck<'_>,
    ) -> Result<(FixedBody<ir::RegionSsa>, cfg::SourceHandler)> {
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
        let (mut layout, resumes, proof) = self
            .structural_image()
            .eh_layout(row, destination != entry)?;
        let g = layout.graph();
        // A bounded external switch may still transfer to the old owner.
        // Only local tables whose base moves with every arm are safe here.
        if proof.fh3.as_ref().is_some_and(|m| m.frame_catch_group()) {
            for b in &g.blocks {
                if b.instructions.last().is_some_and(|l| {
                    l.instruction.flow == Flow::Jump && l.instruction.direct_target().is_none()
                }) {
                    let table = layout
                        .chained_tables()?
                        .get(&b.begin_rva)
                        .context("unverified FH3 dispatch")?
                        .table;
                    ensure!(
                        (row.begin_rva..row.end_rva).contains(&table)
                            && cfg::bounds::inline_base(b, table).is_some(),
                        "external FH3 switch table"
                    );
                }
            }
        }
        let probe = region_probe(a, g);
        let releases = if aligned::owner_layout(g, u, &proof).is_some() {
            // emit_regions proves the symbolic depth and exact RBP release
            // against the decoded frame before encoding either group member.
            ensure!(
                destination != entry
                    && resumes.is_empty()
                    && layout.terminal_site().is_none()
                    && proof.scopes.continuations.len()
                        == usize::from(
                            proof
                                .fh3
                                .as_ref()
                                .is_some_and(|m| m.has_returning_catches())
                        ),
                "unexpected aligned FH3 roots"
            );
            Releases::new()
        } else {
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
            origins.releases
        };
        let ssa = if resumes.is_empty() && proof.scopes.continuations.is_empty() {
            ir::lift_regions(g, BTreeSet::from([entry]))?
        } else {
            layout.lift_region_ssa()?
        };
        if destination != entry {
            layout.word_repeats = verified_word_repeats(g, u, &[row], &[]);
        }
        let CompiledRange::Regions(body) = self.finish_regions_with_handler(
            layout,
            ssa,
            u,
            destination,
            Some(&releases),
            Some(&proof),
        )?
        else {
            bail!("expected EH regions")
        };
        Ok((*body, proof))
    }
}

// Keyed by architectural register (XMM starts at 16). The value is the
// completed-frame slot and the first PC at which the unwind rule is active.
type Saves = BTreeMap<u8, (u32, u32)>;

fn verified_word_repeats(
    g: &cfg::Graph,
    u: &UnwindInfo,
    rows: &[RuntimeFunction],
    states: &[Saves],
) -> bool {
    let mut word = false;
    for l in g.instructions() {
        if let Some(width) = l.instruction.repeat_width() {
            if !repeat_saved(l, u, rows, states) {
                return false;
            }
            word |= width == 2;
        }
    }
    word
}

// REP changes RDI and, for copies, RSI even though neither appears in
// the operand list. Require an active unwind save for each implicit write
// at its own PC. A later child save cannot protect an earlier instruction.
fn repeat_saved(
    loc: &cfg::Located,
    u: &UnwindInfo,
    rows: &[RuntimeFunction],
    states: &[Saves],
) -> bool {
    let i = &loc.instruction;
    if i.repeat_width().is_none() {
        return false;
    }
    let row = rows.partition_point(|r| r.end_rva <= loc.rva);
    let Some(r) = rows.get(row) else { return false };
    if loc.rva < r.begin_rva
        || r.end_rva - loc.rva < u32::from(i.len)
        || loc
            .rva
            .checked_sub(rows[0].begin_rva)
            .is_none_or(|disp| disp < u32::from(u.prologue_size))
    {
        return false;
    }
    let saved = |reg| {
        u.frame_register != Some(reg)
            && (u.codes.iter().any(|c| {
                matches!(c.op,
                    Operation::Push{register} | Operation::Save{register,..} if register==reg
                ) && c.end_offset <= u.prologue_size
            }) || states
                .get(row)
                .and_then(|s| s.get(&reg))
                .is_some_and(|&(_, at)| at <= loc.rva))
    };
    saved(7) && (!i.mnemonic.starts_with("movs") || saved(6))
}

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

// A tail-recursive jump re-enters the whole prologue in entry state.
// Require the recorded setup and its inverse in a single exit block.
// A zero net stack delta alone cannot establish register restoration.
fn restored_entry(g: &cfg::Graph, u: &UnwindInfo, b: &cfg::Block) -> Option<()> {
    let first = g.blocks.first()?;
    let frame = Frame::checked_prefix(first.instructions.iter(), u, u.handler_rva).ok()?;
    if frame.homes().next().is_some() || frame.size() == 0 {
        return None;
    }
    let code: Vec<_> = b.instructions.iter().map(|l| &l.instruction).collect();
    let mut before = frame.tail_epilogue(&code).ok()?;
    for c in &u.codes {
        let Operation::SaveXmm {
            register: reg,
            offset,
        } = c.op
        else {
            continue;
        };
        before = before.checked_sub(1)?;
        if frame.restore(code[before]) != Some(reg)
            || frame.xmm_slot(*code[before].operands.get(1)?) != Some(offset)
        {
            return None;
        }
    }
    Some(())
}

// A chained row consisting solely of RET may repeat a save from the
// preceding body. The entry guard has no frame to restore. Its only
// other predecessor must prove the entire physical release, including
// every repeated slot. Never propagate this exception to a live frame.
fn released_return_row(
    g: &cfg::Graph,
    u: &UnwindInfo,
    split: super::frame::EntrySplit,
    rows: &[RuntimeFunction],
    states: &[Saves],
    target: usize,
) -> Option<()> {
    let leaf = split.leaf;
    let ret = rows.get(target)?;
    let prev = target.checked_sub(1)?;
    let saved = states.get(prev)?;
    if u.version != 1
        || u.frame_register.is_some()
        || ret.begin_rva != leaf
        || leaf.checked_add(1)? != ret.end_rva
        || rows.get(prev)?.end_rva != leaf
        || !states.get(target)?.iter().all(|(reg, &(slot, at))| {
            at == leaf && saved.get(reg).is_some_and(|&(offset, _)| offset == slot)
        })
    {
        return None;
    }
    let index = g.blocks.binary_search_by_key(&leaf, |b| b.begin_rva).ok()?;
    let body = g.blocks.get(index.checked_sub(1)?)?;
    let [edge] = body.edges.as_slice() else {
        return None;
    };
    (body.begin_rva >= rows[prev].begin_rva
        && edge.kind == cfg::EdgeKind::Fallthrough
        && edge.resolution == cfg::Resolution::Block
        && edge.target_rva == Some(i64::from(leaf))
        && edge.from_rva == body.instructions.last()?.rva
        && g.edges()
            .filter(|e| e.target_rva == Some(i64::from(leaf)))
            .count()
            == 2
        && split.released(body, u, saved))
    .then_some(())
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
    let early = super::frame::EntrySplit::with_probe(g, u, probe).filter(|s| {
        let target = rows.partition_point(|r| r.end_rva <= s.leaf);
        rows.get(target).is_some_and(|r| s.leaf >= r.begin_rva)
            && (states.get(target).is_some_and(Saves::is_empty)
                || (probe.is_none()
                    && resumes.is_empty()
                    && catches.is_empty()
                    && terminal.is_none()
                    && released_return_row(g, u, *s, rows, states, target).is_some()))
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
                if to == start
                    && rows.len() == 1
                    && edge.kind == cfg::EdgeKind::Jump
                    && sp == 0
                    && incoming_depth == inherited
                    && restored_entry(g, u, b).is_some()
                {
                    pending.push_back((start, 0));
                    continue;
                }
                ensure!(
                    to >= start + u32::from(u.prologue_size)
                        || probe.is_some_and(|p| p.call == edge.from_rva
                            && p.subtract == to
                            && edge.kind == cfg::EdgeKind::Continuation)
                        || (sp == inherited
                            && row == 0
                            && start + u32::from(u.prologue_size) <= rows[0].end_rva
                            && *split.get_or_init(|| homes::split_region(g, u, probe).is_ok())),
                    "reentered joined prologue"
                );
                if !(rows[row].begin_rva..rows[row].end_rva).contains(&to) {
                    let released = sp == 0
                        && incoming_depth == inherited
                        && edge.kind == cfg::EdgeKind::Fallthrough
                        && early.is_some_and(|s| {
                            if s.leaf != to {
                                return false;
                            }
                            // Ordinary push/allocation frames already have a depth
                            // proof. Their child reloads can precede a cookie check
                            // in another block. Only the extended proof requires a
                            // contiguous suffix with every active save.
                            if probe.is_none()
                                && u.codes.iter().all(|c| {
                                    matches!(
                                        c.op,
                                        Operation::Push { .. } | Operation::Allocate { .. }
                                    )
                                })
                            {
                                s.released(b, u, &Saves::new())
                            } else {
                                s.released(b, u, &states[row])
                            }
                        });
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

// A query implicitly overwrites EAX/EDX and CPUID also overwrites EBX/ECX.
// Restrict this path to an RBX push frame with one checked exit. Do not
// reuse ordinary register origins to justify an indexed stack reference.
fn verify_processor_region(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    c: cfg::CookieHandler,
) -> Result<()> {
    use Operand::*;
    let [alloc, push] = u.codes.as_slice() else {
        bail!("unexpected query frame")
    };
    let Operation::Allocate { bytes } = alloc.op else {
        bail!("missing query allocation")
    };
    let start = g
        .range
        .begin_rva
        .checked_add(u.prologue_size.into())
        .context("query setup overflow")?;
    ensure!(
        matches!(push.op, Operation::Push { register: 3 })
            && u.frame_register.is_none()
            && c.slot >= 32
            && bytes.checked_sub(c.slot).is_some_and(|n| n >= 8)
            && g.blocks
                .first()
                .is_some_and(|b| b.begin_rva == g.range.begin_rva && b.end_rva >= start)
            && g.edges().all(|e| e.kind == cfg::EdgeKind::Call
                || e.resolution == cfg::Resolution::Block
                    && e.target_rva.is_none_or(|t| t >= i64::from(start))),
        "open query frame"
    );
    let code: Vec<_> = g.instructions().collect();
    let [.., load, mix, call, release, pop, ret] = code.as_slice() else {
        bail!("missing query exit")
    };
    let [Relative { target_rva, .. }] = call.instruction.operands.as_slice() else {
        bail!("indirect query exit")
    };
    ensure!(
        load.rva >= start
            && load.instruction.mnemonic == "mov"
            && matches!(load.instruction.operands.as_slice(),[Register{name:"rcx",bits:64},base_mem!("rsp",disp,64)] if u32::try_from(*disp)==Ok(c.slot))
            && mix.instruction.mnemonic == "xor"
            && matches!(
                mix.instruction.operands.as_slice(),
                [
                    Register {
                        name: "rcx",
                        bits: 64
                    },
                    Register {
                        name: "rsp",
                        bits: 64
                    }
                ]
            )
            && call.instruction.flow == Flow::Call
            && a.checked_cookie_slot(u32::try_from(*target_rva)?)? == c.cookie_rva
            && allocate::stack_adjustment(&release.instruction) == Some(bytes.into())
            && pop.instruction.mnemonic == "pop"
            && matches!(
                pop.instruction.operands.as_slice(),
                [Register {
                    name: "rbx",
                    bits: 64
                }]
            )
            && ret.instruction.mnemonic == "ret"
            && ret.instruction.operands.is_empty()
            && !g.edges().any(|e| e
                .target_rva
                .is_some_and(|t| t > i64::from(load.rva) && t < i64::from(g.range.end_rva))
                && !matches!(
                    e.kind,
                    cfg::EdgeKind::Fallthrough | cfg::EdgeKind::Continuation
                )),
        "invalid query exit"
    );
    for block in &g.blocks {
        let mut constants = [None::<i64>; 16];
        let mut bases = [None::<i64>; 16];
        for l in &block.instructions {
            let i = &l.instruction;
            ensure!(i.modifier.is_none(), "prefixed query instruction");
            if l.rva < start || l.rva >= load.rva {
                continue;
            }
            if matches!(i.mnemonic, "cpuid" | "xgetbv") {
                constants.fill(None);
                bases.fill(None);
                continue;
            }
            ensure!(
                matches!(i.flow, Flow::Conditional | Flow::Jump)
                    || matches!(
                        i.mnemonic,
                        "mov"
                            | "movzx"
                            | "lea"
                            | "xor"
                            | "and"
                            | "or"
                            | "imul"
                            | "shl"
                            | "test"
                            | "cmp"
                    ),
                "unknown query effect"
            );
            ensure!(
                i.mnemonic != "imul" || i.operands.len() >= 2,
                "implicit query product"
            );
            for &op in &i.operands {
                match op {
                    Register { .. } => ensure!(
                        matches!(reg_num(op), Some(0..=3 | 8..=11)),
                        "untracked query register"
                    ),
                    Memory {
                        base: Some("rip"),
                        index: None,
                        segment: None,
                        address_bits: 64,
                        ..
                    } if i.mnemonic != "lea" => (),
                    Memory {
                        base: Some(base),
                        index,
                        scale,
                        displacement,
                        bits,
                        segment: None,
                        address_bits: 64,
                    } => {
                        let base = if base == "rsp" {
                            0
                        } else {
                            bases[integer_view(base, 64).context("invalid query base")?.0]
                                .context("unknown query base")?
                        };
                        let index = if let Some(r) = index {
                            constants[integer_view(r, 64).context("invalid query index")?.0]
                                .context("unknown query index")?
                        } else {
                            0
                        };
                        let at = base + index * i64::from(scale) + i64::from(displacement);
                        ensure!(
                            at >= 0 && at + i64::from(bits.div_ceil(8)) <= i64::from(c.slot),
                            "query slot outside locals"
                        );
                    }
                    Memory { .. } => bail!("unknown query memory"),
                    _ => (),
                }
            }
            if matches!(i.mnemonic, "test" | "cmp") || i.flow != Flow::Next {
                continue;
            }
            let Some((&dst, src)) = i.operands.split_first() else {
                bail!("missing query destination")
            };
            if let Some(id) = reg_num(dst).map(usize::from) {
                constants[id] = match (i.mnemonic, dst, src) {
                    ("mov", Register { bits: 32, .. }, [Immediate { raw, .. }])
                        if *raw <= u16::MAX.into() =>
                    {
                        Some(*raw as i64)
                    }
                    ("imul", Register { bits: 64, .. }, [r, Immediate { raw, .. }])
                        if *r == dst && *raw < 128 =>
                    {
                        constants[id]
                            .and_then(|v| v.checked_mul(*raw as i64))
                            .filter(|&v| v <= i64::from(bytes))
                    }
                    _ => None,
                };
                bases[id] = match (i.mnemonic, dst, src) {
                    (
                        "lea",
                        Register { bits: 64, .. },
                        [
                            Memory {
                                base: Some("rsp"),
                                index: None,
                                displacement,
                                ..
                            },
                        ],
                    ) => Some((*displacement).into()),
                    _ => None,
                };
            }
        }
    }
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
    let c = if u.version == 2 && g.range.end_rva > primary.end_rva {
        a.split_cookie_descriptor(primary)?
    } else if u.version == 1 && g.range.end_rva > primary.end_rva {
        // Older contiguous chains retain their original descriptor checks.
        // A split primary may call a separately recorded v2 GS checker.
        a.region_cookie_handler(primary)
            .or_else(|_| a.split_cookie_descriptor(primary))?
    } else {
        a.region_cookie_handler(primary)?
    };
    verify_cookie_setup(a, g, u, probe, primary, c, true)
}
// Some functions initialize the cookie just after SizeOfProlog. The
// initialization remains part of the emitted body. Match an uninterrupted
// entry prefix, without treating any of its instructions as unwind codes.
pub(super) fn scheduled_cookie(
    g: &cfg::Graph,
    u: &UnwindInfo,
    c: cfg::CookieHandler,
    state: Option<u32>,
) -> Result<Frame> {
    let entry = g.range.begin_rva;
    let first = g.blocks.first().context("missing GS entry")?;
    let start = entry
        .checked_add(u.prologue_size.into())
        .context("GS offset overflow")?;
    ensure!(
        u.version == 1
            && first.begin_rva == entry
            && first.end_rva > start
            && u.prologue_size > 0
            && u.frame_register == state.map(|_| 5)
            && (state.is_none()
                || u.codes
                    .first()
                    .is_some_and(|op| matches!(op.op, Operation::SetFrame)))
            && u.codes.iter().all(|op| matches!(
                op.op,
                Operation::Push { .. } | Operation::Allocate { .. } | Operation::SetFrame
            )),
        "unsupported scheduled GS frame"
    );
    let frame = Frame::decode_frame(
        first.instructions.iter().map(|l| &l.instruction),
        u.codes.len(),
        None,
    )?;
    frame.check_fixed_record(u, u.handler_rva)?;
    ensure!(
        frame.cookie_slot_available(c.slot)
            && state.is_none_or(|n| n != c.slot && frame.cookie_slot_available(n)),
        "invalid scheduled GS slots"
    );
    let body = first.instructions.partition_point(|l| l.rva < start);
    let end = scheduled_store(&first.instructions[body..], start, &frame, c, state)?;
    ensure!(
        g.edges().all(|e| !e
            .target_rva
            .is_some_and(|pc| (i64::from(entry)..i64::from(end)).contains(&pc))),
        "reentered GS setup"
    );
    Ok(frame)
}

pub(super) fn rbp_caller_store(
    code: &[cfg::Located],
    pc: u32,
    frame: &Frame,
    c: cfg::CookieHandler,
) -> Result<u32> {
    cookie_sequence(
        code.get(..3).context("short RBP cookie setup")?,
        pc,
        frame,
        c,
        None,
        "rbp",
    )
}

fn scheduled_store(
    code: &[cfg::Located],
    pc: u32,
    frame: &Frame,
    c: cfg::CookieHandler,
    state: Option<u32>,
) -> Result<u32> {
    cookie_sequence(
        code,
        pc,
        frame,
        c,
        state,
        if state.is_some() { "rbp" } else { "rsp" },
    )
}

fn cookie_sequence(
    code: &[cfg::Located],
    mut pc: u32,
    frame: &Frame,
    c: cfg::CookieHandler,
    state: Option<u32>,
    base: &str,
) -> Result<u32> {
    use Operand::Register;
    let mut alias: Option<(&str, i32)> = None;
    let mut loaded = false;
    let mut mixed = false;
    let mut stored = false;
    for loc in code.iter().take(16) {
        let i = &loc.instruction;
        ensure!(
            loc.rva == pc && i.modifier.is_none() && i.flow == Flow::Next,
            "split GS setup"
        );
        pc = pc
            .checked_add(i.len.into())
            .context("GS instruction overflow")?;
        match (i.mnemonic, i.operands.as_slice()) {
            (
                "mov",
                [
                    Register {
                        name: "rax",
                        bits: 64,
                    },
                    base_mem!("rip", disp, 64),
                ],
            ) if !loaded && pc.checked_add_signed(*disp) == Some(c.cookie_rva) => loaded = true,
            (
                "xor",
                [
                    Register {
                        name: "rax",
                        bits: 64,
                    },
                    Register {
                        name: src,
                        bits: 64,
                    },
                ],
            ) if loaded && !mixed && *src == base => mixed = true,
            (
                "mov",
                [
                    base_mem!(dst, disp, 64),
                    Register {
                        name: "rax",
                        bits: 64,
                    },
                ],
            ) if mixed && !stored => {
                let offset = frame
                    .allocated_base(dst)
                    .or_else(|| alias.and_then(|(name, n)| (name == *dst).then_some(n)));
                ensure!(
                    offset
                        .and_then(|n| n.checked_add(*disp))
                        .and_then(|n| u32::try_from(n).ok())
                        == Some(c.slot),
                    "scheduled GS slot mismatch"
                );
                if state.is_none() {
                    return Ok(pc);
                }
                stored = true;
            }
            _ if stored && state.is_some_and(|slot| homes::cleanup_state(i, frame, slot, None)) => {
                return Ok(pc);
            }
            // No implicit writes, stack adjustments, stores or uses of
            // the partially computed cookie are allowed between steps.
            (
                "pxor" | "xorps" | "xorpd",
                [dst @ Register { bits: 128, .. }, Register { bits: 128, .. }],
            ) if Frame::xmm(*dst).is_none() => {}
            (
                "movss" | "movsd" | "cvtss2sd",
                [dst @ Register { bits: 128, .. }, base_mem!(src, _, 32 | 64)],
            ) if Frame::xmm(*dst).is_none() && !matches!(*src, "rax" | "rsp" | "rbp") => {}
            (
                _,
                [
                    dst @ Register {
                        name,
                        bits: 32 | 64,
                    },
                    src,
                ],
            ) => {
                let id = reg_num(*dst).context("invalid GS register")?;
                ensure!(
                    id != 0
                        && id != 4
                        && (base != "rbp" || id != 5)
                        && (!nonvolatile(id) || frame.saved.contains(&id)),
                    "GS register clobber"
                );
                // A partial register write also kills a previously derived address.
                if alias.is_some_and(|(r, _)| {
                    integer_view(r, 64).is_some_and(|(index, _)| index == usize::from(id))
                }) {
                    alias = None;
                }
                match (i.mnemonic, src) {
                    ("lea", base_mem!("rsp", disp, 0))
                        if matches!(dst, Register { bits: 64, .. }) =>
                    {
                        alias = Some((*name, *disp))
                    }
                    ("mov", Register { .. } | Operand::Immediate { .. })
                        if reg_num(*src) != Some(0) => {}
                    ("xor", _) if dst == src => {}
                    _ => bail!("unverified scheduled GS move"),
                }
            }
            _ => bail!("unverified scheduled GS instruction"),
        }
    }
    bail!("incomplete scheduled GS setup")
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
        _ if interleaved => homes::split_region(g, u, probe)?,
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
        // A verified probe splits setup exactly at the subtraction.
        // split_region rejects every other edge back to that block.
        let entry = probe.map_or(primary.begin_rva, |p| p.subtract);
        let first = g
            .blocks
            .get(usize::from(probe.is_some()))
            .context("missing cookie entry")?;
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
            first.begin_rva == entry && limit < end,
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

// Fixed-slot replay has no separate exceptional entry. Keep the guard
// free of memory reads and require a push-only prefix, a certified probe
// and its subtraction as the final unwind operation.
pub(super) fn guarded_fixed_probe(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
) -> Option<(allocate::Probe, frame::EntrySplit)> {
    let (probe, split) = guarded_setup(a, g, u)?;
    if u.version != 1
        || u.chain.is_some()
        || u.handler_rva.is_some()
        || u.frame_register.is_some()
        || !g.unvisited.is_empty()
        || g.exception.is_some()
        || !u
            .codes
            .iter()
            .all(|c| matches!(c.op, Operation::Push { .. } | Operation::Allocate { .. }))
        || g.blocks[..2].iter().flat_map(|b| &b.instructions).any(|l| {
            l.instruction
                .operands
                .iter()
                .any(|op| matches!(op, Operand::Memory { .. }))
        })
    {
        return None;
    }
    let end = g.range.begin_rva.checked_add(u.prologue_size.into())?;
    let sub = g.blocks[2].instructions.first()?;
    (sub.rva.checked_add(sub.instruction.len.into())? == end).then_some((probe, split))
}

// Both the composition walk and the access walk must use the same call
// PC, subtraction and bypass edge when accounting for stack depth.
pub(super) fn fixed_setup(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    relocated: bool,
) -> (Option<allocate::Probe>, Option<frame::EntrySplit>) {
    if let Some(p) = region_probe(a, g) {
        return (Some(p), None);
    }
    if relocated
        && let Some(u) = a
            .map()
            .lookup(g.range.begin_rva)
            .and_then(|r| r.unwind.as_ref())
    {
        if let Some((p, split)) = guarded_fixed_probe(a, g, u) {
            return (Some(p), Some(split));
        }
        return (None, frame::EntrySplit::relocated(g, u));
    }
    (None, None)
}

pub(super) fn guarded_region_probe(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
) -> Option<allocate::Probe> {
    guarded_setup(a, g, u).map(|(probe, _)| probe)
}

pub(super) fn guarded_setup(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
) -> Option<(allocate::Probe, frame::EntrySplit)> {
    if g.blocks.first()?.instructions.last()?.instruction.flow != Flow::Conditional
        || g.blocks.get(1)?.instructions.last()?.instruction.flow != Flow::Call
    {
        return None;
    }
    let probe = allocate::Probe {
        call: g.blocks[1].instructions.last()?.rva,
        subtract: g.blocks.get(2)?.begin_rva,
        bytes: arguments::guarded_probe(a, g).ok()?,
    };
    let split = frame::EntrySplit::with_probe(g, u, Some(probe))?;
    Some((probe, split))
}

pub(super) fn region_probe(a: &Analyzer<'_>, g: &cfg::Graph) -> Option<allocate::Probe> {
    let bytes = arguments::fixed_probe(a, g).ok()?;
    Some(allocate::Probe {
        call: g.blocks.first()?.instructions.last()?.rva,
        subtract: g.blocks.get(1)?.begin_rva,
        bytes,
    })
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/restored_entry.rs"]
mod restored_entry_tests;

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/scheduled_cookie.rs"]
mod scheduled_cookie_tests;

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_caller_chain.rs"]
mod caller_chain_tests;
