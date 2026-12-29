//! Demand-driven structural discovery. The ordinary analyzer remains immutable.
use super::*;
use std::sync::Mutex;

/// Replaying a case may split an existing basic block. Only the bound
/// witness may change, never the table, its interpretation or its edges.
pub(super) fn same_dispatch(
    old: &(bounds::Proof, BTreeSet<u32>),
    new: &(bounds::Proof, BTreeSet<u32>),
) -> bool {
    old.1 == new.1
        && bounds::Proof {
            producer: new.0.producer,
            branch: new.0.branch,
            ..old.0
        } == new.0
}

#[derive(Default)]
pub(super) struct Index(Mutex<BTreeMap<u32, Option<Owner>>>);

#[derive(Clone, Copy, PartialEq, Eq)]
enum HandlerMode {
    Known,
    Dispatch,
    StaticC,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SwitchMode {
    Caller,
    Local,
    Runtime,
    ChainedTable(Option<u32>),
    JoinedImage,
}

#[derive(Debug, Serialize, Clone, Copy)]
#[serde(rename_all = "snake_case")]
enum OriginRoot {
    Entry,
    LandingPad,
    ProtectedCall,
    SwitchCase,
    Export,
    ImageEntry,
    InheritedCleanup,
    ColdSibling,
    PartitionedCleanup,
}

struct Owner {
    starts: Vec<(u32, u8, u32, OriginRoot)>,
}

#[derive(Debug, Serialize)]
pub(super) struct Boundary {
    owner: u32,
    target: u32,
    length: u8,
    root: u32,
    origin: OriginRoot,
}

pub(super) struct Walk {
    pub graph: Graph,
    pub exception_table: Option<ExceptionTable>,
    pub roots: BTreeSet<u32>,
    pub protected_calls: BTreeSet<u32>,
    pub disconnected: BTreeSet<u32>,
    pub table_roots: BTreeSet<u32>,
    pub open_tables: BTreeMap<u32, u32>,
    pub bounded_sites: BTreeSet<u32>,
    pub dispatch_proofs: BTreeMap<u32, bounds::Proof>,
}

impl<'data> Image<'_, 'data> {
    // Never feed the requesting edge into its own proof. An owner expansion
    // uses only entry, parsed landing pads and independently bounded switches.
    // It does not recursively validate outgoing edges or require a movable owner.
    fn independent_owner(&self, entry: u32) -> Result<Owner> {
        ensure!(!self.findings.contains(&entry), "owner metadata finding");
        let w = self.walk(entry, true)?;
        let mut reached = BTreeMap::new();
        reached.insert(entry, (entry, OriginRoot::Entry));
        for &pc in &w.table_roots {
            reached.insert(pc, (pc, OriginRoot::SwitchCase));
        }
        for &pc in &w.disconnected {
            let kind = if pc == self.analyzer.map().headers.entry_rva {
                OriginRoot::ImageEntry
            } else if !self.analyzer.map().exports.contains_key(&pc) {
                OriginRoot::InheritedCleanup
            } else {
                OriginRoot::Export
            };
            reached.insert(pc, (pc, kind));
        }
        for &pc in &w.protected_calls {
            reached.insert(pc, (pc, OriginRoot::ProtectedCall));
        }
        for offset in w
            .exception_table
            .iter()
            .flat_map(|t| &t.ranges)
            .filter_map(|s| s.landing_offset)
        {
            reached.insert(entry + offset, (entry + offset, OriginRoot::LandingPad));
        }
        // Propagate a deterministic witness through ordinary local edges only.
        let mut queue: VecDeque<_> = reached.keys().copied().collect();
        while let Some(pc) = queue.pop_front() {
            let source = reached[&pc];
            let i = w
                .graph
                .blocks
                .binary_search_by_key(&pc, |b| b.begin_rva)
                .ok()
                .context("missing independent root")?;
            for e in &w.graph.blocks[i].edges {
                if e.resolution != Resolution::Block {
                    continue;
                }
                let target = u32::try_from(e.target_rva.context("missing local target")?)?;
                if let std::collections::btree_map::Entry::Vacant(v) = reached.entry(target) {
                    v.insert(source);
                    queue.push_back(target);
                }
            }
        }
        let mut starts = Vec::new();
        for b in &w.graph.blocks {
            let Some(&(root, origin)) = reached.get(&b.begin_rva) else {
                continue;
            };
            starts.extend(
                b.instructions
                    .iter()
                    .map(|i| (i.rva, i.instruction.len, root, origin)),
            );
        }
        Ok(Owner { starts })
    }

    pub(super) fn resolve_boundaries(
        &self,
        g: &mut Graph,
        exact_layout: bool,
    ) -> Result<BTreeMap<u32, Boundary>> {
        let mut result = BTreeMap::new();
        for e in g.blocks.iter_mut().flat_map(|b| &mut b.edges) {
            if e.resolution != Resolution::UnvisitedTarget
                || !matches!(e.kind, EdgeKind::Taken | EdgeKind::Jump)
            {
                continue;
            }
            let (Some(owner), Some(target)) = (
                e.target_owner_rva,
                e.target_rva.and_then(|t| u32::try_from(t).ok()),
            ) else {
                continue;
            };
            if owner == g.range.begin_rva || target <= owner {
                continue;
            }
            let mut index = self
                .index
                .0
                .lock()
                .map_err(|_| anyhow::anyhow!("boundary index poisoned"))?;
            let data = index
                .entry(owner)
                .or_insert_with(|| self.independent_owner(owner).ok());
            let hit = data.as_ref().and_then(|owner| {
                let pos = owner.starts.binary_search_by_key(&target, |p| p.0).ok()?;
                Some(owner.starts[pos])
            });
            drop(index);
            if let Some((_, length, root, origin)) = hit {
                result.insert(
                    e.from_rva,
                    Boundary {
                        owner,
                        target,
                        length,
                        root,
                        origin,
                    },
                );
                e.resolution = Resolution::OtherInstruction;
            } else if self.cold_case(g.range.begin_rva, target).is_some() {
                let end = self
                    .analyzer
                    .map()
                    .lookup(target)
                    .context("missing sibling owner")?
                    .range
                    .end_rva;
                let length = decode_typed(self.analyzer.code_bytes(target, end)?, target)?.len;
                result.insert(
                    e.from_rva,
                    Boundary {
                        owner,
                        target,
                        length,
                        root: target,
                        origin: OriginRoot::ColdSibling,
                    },
                );
                e.resolution = Resolution::OtherInstruction;
            } else if exact_layout
                && let Some(length) = self.cleanup_boundary(g.range.begin_rva, owner, target)
            {
                result.insert(
                    e.from_rva,
                    Boundary {
                        owner,
                        target,
                        length,
                        root: target,
                        origin: OriginRoot::PartitionedCleanup,
                    },
                );
                e.resolution = Resolution::OtherInstruction;
            }
        }
        Ok(result)
    }

    pub(crate) fn resolve_splits(&self, g: &mut Graph) -> Result<()> {
        self.resolve_boundaries(g, false)?;
        Ok(())
    }

    // Adjacent relative tables may run into one another. Derive instruction
    // boundaries independently, before considering any candidate table word.
    // Require coverage of all non-padding bytes, and retain an open frontier
    // even when every decoded case passes the stack checks.
    pub(crate) fn dispatch_footprint(&self, g: &Graph) -> Option<(Graph, BTreeMap<u32, u32>)> {
        self.propagated_walk(g, false)
            .map(|w| (w.graph, w.open_tables))
    }

    // Only a fallback for normal runtime entries. Never supply these
    // speculative roots to independent_owner or exception discovery.
    pub(super) fn switch_walk(&self, entry: u32) -> Result<Walk> {
        let g = self.analyzer.at(entry)?;
        ensure!(
            g.origin == Origin::Runtime
                && g.range.begin_rva == entry
                && g.exception.is_none()
                && g.issues.is_empty()
                && !g.unvisited.is_empty()
                && g.edges()
                    .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
                && !self
                    .fields
                    .range(entry.saturating_sub(7)..g.range.end_rva)
                    .any(|(&r, &w)| r + w > entry)
                && self.handlers.table(&g)?.is_none(),
            "ineligible switch graph"
        );
        self.propagated_walk(&g, true)
            .context("unverified switch graph")
    }

    // Candidate table words must never decide where decoding starts.
    // Decode each gap from its anchored left edge, consuming it exactly.
    fn instruction_starts(&self, g: &Graph) -> Option<BTreeSet<u32>> {
        let a = self.analyzer;
        let mut boundaries = BTreeSet::new();
        for span in &g.unvisited {
            let mut pc = span.begin_rva;
            let mut bytes = a.code_bytes(pc, span.end_rva).ok()?;
            while !bytes.is_empty() {
                let len = decode_typed(bytes, pc).ok()?.len;
                if len == 0 {
                    return None;
                }
                boundaries.insert(pc);
                pc = pc.checked_add(len.into())?;
                bytes = bytes.get(usize::from(len)..)?;
            }
        }
        boundaries.extend(g.instructions().map(|l| l.rva));
        Some(boundaries)
    }

    fn terminal_islands(&self, graph: &Graph, boundaries: &BTreeSet<u32>) -> Option<BTreeSet<u32>> {
        let a = self.analyzer;
        let mut detached = BTreeSet::new();
        // Cover the entire anchored interval. A post-terminator
        // island starts with no register facts. Its instructions
        // and exits must pass the same checks as normal arms.
        for span in &graph.unvisited {
            let pc = span.begin_rva;
            let pos = graph.blocks.binary_search_by_key(&pc, |b| b.end_rva).ok()?;
            let last = graph.blocks[pos].instructions.last()?;
            if !matches!(
                last.instruction.flow,
                Flow::Return | Flow::Jump | Flow::Trap
            ) || !boundaries.contains(&pc)
            {
                return None;
            }
            let data = a.code_bytes(pc, span.end_rva).ok()?;
            let mut rest = data;
            while !rest.is_empty() {
                let op =
                    decode_typed(rest, pc + u32::try_from(data.len() - rest.len()).ok()?).ok()?;
                if op.mnemonic != "nop" {
                    break;
                }
                rest = rest.get(usize::from(op.len)..)?;
            }
            if !rest.is_empty() {
                detached.insert(pc);
            }
        }
        Some(detached)
    }

    fn propagated_walk(&self, g: &Graph, relocating: bool) -> Option<Walk> {
        let a = self.analyzer;
        let entry = g.range.begin_rva;
        if g.range.end_rva.checked_sub(entry)? > 262144 || !g.issues.is_empty() {
            return None;
        }
        let boundaries = self.instruction_starts(g)?;
        let mut roots = BTreeSet::new();
        let mut graph = a.at(entry).ok()?;
        let mut edges = registers::Cases::new();
        let mut detached = BTreeSet::new();
        for _ in 0..12 {
            let incoming = registers::incoming(&graph, &edges, &detached)?;
            let mut next = registers::Cases::new();
            let mut sites = BTreeMap::new();
            let before = roots.len();
            for b in &graph.blocks {
                if !matches!(b.edges.as_slice(),[e] if e.kind==EdgeKind::Jump && e.resolution==Resolution::Indirect)
                {
                    continue;
                }
                // A footprint can inspect possible cases in the original
                // image. Emission may never promote a failed compare proof
                // through the register-copy recognizer.
                if relocating && bounds::has_compare_guard(&graph, b) {
                    return None;
                }
                let table = bounds::open_table(&graph, b)
                    .or_else(|| registers::table(b, *incoming.get(&b.begin_rva)?));
                let Some(table) = table else { continue };
                let mut targets = BTreeSet::new();
                for n in 0..16384 {
                    let pc = table.checked_add(4 * n)?;
                    let Some(dest) = a
                        .relative_word(pc)
                        .and_then(|d| table.checked_add_signed(d))
                    else {
                        break;
                    };
                    if dest <= entry
                        || !boundaries.contains(&dest)
                        || (b.begin_rva < dest && dest < b.end_rva)
                    {
                        break;
                    }
                    if self
                        .fields
                        .range(pc.saturating_sub(7)..pc.checked_add(4)?)
                        .any(|(&r, &w)| r + w > pc)
                    {
                        return None;
                    }
                    targets.insert(dest);
                }
                if targets.len() >= 2 {
                    sites.insert(b.begin_rva, table);
                    roots.extend(&targets);
                    next.insert(b.instructions.last()?.rva, targets);
                }
                if sites.len() > 128 || roots.len() > 16384 {
                    return None;
                }
            }
            if roots.len() == before && next == edges {
                if sites.is_empty()
                    || !graph.issues.is_empty()
                    || !graph.instructions().all(|l| boundaries.contains(&l.rva))
                {
                    return None;
                }
                if a.independent_alignment(&graph).is_ok() {
                    let table_roots = edges.values().flatten().copied().collect::<BTreeSet<_>>();
                    if !roots
                        .iter()
                        .all(|pc| table_roots.contains(pc) || detached.contains(pc))
                    {
                        return None;
                    }
                    return Some(Walk {
                        graph,
                        roots,
                        disconnected: detached,
                        table_roots,
                        open_tables: sites,
                        exception_table: None,
                        protected_calls: BTreeSet::new(),
                        bounded_sites: BTreeSet::new(),
                        dispatch_proofs: BTreeMap::new(),
                    });
                }
                let islands = self.terminal_islands(&graph, &boundaries)?;
                roots.extend(&islands);
                detached.extend(islands);
                if roots.len() == before || detached.len() > 256 {
                    return None;
                }
            }
            if edges.keys().any(|site| !next.contains_key(site)) {
                return None;
            }
            edges = next;
            graph = a.at_with_local_targets(entry, &roots).ok()?;
            if !graph.issues.is_empty() {
                return None;
            }
        }
        None
    }

    // The caller index must see the same proven switch cases as the
    // structural walker. Start at the real entry, never a detached root.
    // Rebuild from the original bytes and replay the bounds proof after
    // splitting blocks. A new predecessor can invalidate a prior bound.
    pub(crate) fn caller_switches(&self, original: &Graph) -> Option<Graph> {
        if original.origin != Origin::Runtime
            || original.exception.is_some()
            || !original.issues.is_empty()
            || original.unvisited.is_empty()
            || !original
                .edges()
                .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
        {
            return None;
        }
        let entry = original.range.begin_rva;
        if self.findings.contains(&entry)
            || self
                .fields
                .range(entry.saturating_sub(7)..original.range.end_rva)
                .any(|(&at, &width)| at + width > entry)
        {
            return None;
        }
        let a = self.analyzer;
        let mut g = a.survey_graph(entry).ok()?;
        if g.range.begin_rva != entry
            || g.range.end_rva != original.range.end_rva
            || g.exception.is_some()
            || !g.issues.is_empty()
        {
            return None;
        }
        let empty = BTreeSet::new();
        let proofs = self
            .replay_switches(
                &|cases| Ok((a.survey_with_roots(entry, cases)?, BTreeSet::new())),
                &mut g,
                &empty,
                &empty,
                SwitchMode::Caller,
            )
            .ok()?;
        if proofs.is_empty()
            || g.edges()
                .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
        {
            return None;
        }
        a.preserved_dispatch_bytes(&g, &proofs).ok()?;
        // The compact walk may know additional switch edges. Never
        // replace its evidence with a graph missing any such edge.
        let edges: BTreeSet<_> = g.edges().map(|e| (e.from_rva, e.target_rva)).collect();
        original
            .edges()
            .filter(|e| e.target_rva.is_some())
            .all(|e| edges.contains(&(e.from_rva, e.target_rva)))
            .then_some(g)
    }

    // Chained unwind rows describe one physical frame. A case is reached
    // with the dispatch site's state, never a fresh entry state.
    pub(super) fn runtime_switches(
        &self,
        walk: &volcanica_core::cfg::CaseWalk<'_>,
        graph: &mut Graph,
        roots: &BTreeSet<u32>,
        resumes: &BTreeSet<u32>,
    ) -> Result<BTreeMap<u32, bounds::Proof>> {
        // Keep an already complete layout, including independent tail
        // exits. A propagated base needs a closed graph, but failure to
        // establish that stronger property does not refute local evidence.
        let local = self.replay_switches(walk, graph, roots, resumes, SwitchMode::Local);
        if let Ok(proofs) = &local
            && (self
                .analyzer
                .preserved_dispatch_bytes(graph, proofs)
                .is_ok()
                || !graph
                    .edges()
                    .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect))
        {
            return local;
        }
        // Start from the original roots so a speculative case cannot
        // influence either the initial state or a subsequent fallback.
        if let Ok((mut candidate, stops)) = walk(&BTreeSet::new())
            && &stops == resumes
            && candidate.issues.is_empty()
            && let Ok(proofs) =
                self.replay_switches(walk, &mut candidate, roots, resumes, SwitchMode::Runtime)
            && !proofs.is_empty()
            && self
                .analyzer
                .preserved_dispatch_bytes(&candidate, &proofs)
                .is_ok()
        {
            *graph = candidate;
            return Ok(proofs);
        }
        local
    }

    pub(super) fn replay_switches(
        &self,
        walk: &volcanica_core::cfg::CaseWalk<'_>,
        graph: &mut Graph,
        roots: &BTreeSet<u32>,
        resumes: &BTreeSet<u32>,
        mode: SwitchMode,
    ) -> Result<BTreeMap<u32, bounds::Proof>> {
        let mut cases = BTreeSet::new();
        let mut prior = BTreeMap::<u32, (bounds::Proof, BTreeSet<u32>)>::new();
        for _ in 0..8 {
            let leaders = roots.union(&cases).copied().collect();
            let mut sources = BTreeMap::new();
            let mut shared = BTreeSet::new();
            for (&site, (_, targets)) in &prior {
                for &pc in targets {
                    if !roots.contains(&pc)
                        && !resumes.contains(&pc)
                        && sources.insert(pc, site).is_some()
                    {
                        shared.insert(pc);
                    }
                }
            }
            sources.retain(|pc, _| !shared.contains(pc));
            // Only use facts reachable from the actual caller entry. Replay
            // newly proved case edges before trusting a hoisted table base.
            let incoming = std::cell::OnceCell::new();
            let mut sites = BTreeMap::new();
            let mut runtime_base = false;
            let before = cases.len();
            for b in &graph.blocks {
                let [edge] = b.edges.as_slice() else { continue };
                if edge.kind != EdgeKind::Jump || edge.resolution != Resolution::Indirect {
                    continue;
                }
                let Some((Some(proof), targets)) = self
                    .dispatch(graph, b, &leaders, true, false)
                    .or_else(|| {
                        if let SwitchMode::ChainedTable(child) = mode {
                            let proof =
                                bounds::reloaded_image(graph, b, &leaders).or_else(|| {
                                    let pc = child?;
                                    if b.begin_rva <= pc
                                        || cases.contains(&pc)
                                        || !evidence::sole_fallthrough(&graph.blocks, pc)
                                    {
                                        return None;
                                    }
                                    // The unwind boundary stays a root for layout and frame checks.
                                    // Only the guarded base slice can cross the sole incoming edge.
                                    let mut slice = leaders.clone();
                                    slice.remove(&pc);
                                    bounds::guarded_image(graph, b, &slice, |p| {
                                        matches!(
                                            self.analyzer.referenced_span(p.begin_rva, p.end_rva),
                                            Ok(false)
                                        )
                                    })
                                    .filter(|p| p.remap.is_some() && p.producer >= pc)
                                })?;
                            let targets = self
                                .checked_cases_for_dispatch(graph, b, proof, false)
                                .ok()?;
                            return Some((Some(proof), targets));
                        }
                        let states = || {
                            incoming
                                .get_or_init(|| {
                                    let edges = prior
                                        .iter()
                                        .map(|(&pc, (_, targets))| (pc, targets.clone()))
                                        .collect();
                                    if mode == SwitchMode::JoinedImage {
                                        registers::joined_states(graph, &edges)
                                    } else if mode == SwitchMode::Runtime {
                                        self.analyzer.runtime_image_states(graph, &edges, roots)
                                    } else {
                                        registers::incoming(graph, &edges, roots)
                                    }
                                })
                                .as_ref()
                        };
                        if mode == SwitchMode::Runtime {
                            if let Some(proof) = bounds::runtime_image(
                                graph,
                                b,
                                &leaders,
                                |p| {
                                    matches!(
                                        self.analyzer.referenced_span(p.begin_rva, p.end_rva),
                                        Ok(false)
                                    )
                                },
                                states()?,
                            ) {
                                let targets = self
                                    .checked_cases_for_dispatch(graph, b, proof, false)
                                    .ok()?;
                                runtime_base = true;
                                return Some((Some(proof), targets));
                            }
                        }
                        if mode == SwitchMode::JoinedImage {
                            let states = states()?;
                            let prove = |block: &volcanica_core::cfg::Block| {
                                let state = states.get(&block.begin_rva)?;
                                bounds::joined_image(
                                    graph,
                                    block,
                                    &leaders,
                                    |p| {
                                        matches!(
                                            self.analyzer.referenced_span(p.begin_rva, p.end_rva),
                                            Ok(false)
                                        )
                                    },
                                    |r| state[r] == Some(registers::Value::Base(0)),
                                )
                            };
                            let proof = prove(b)
                                .or_else(|| bounds::reloaded_image(graph, b, &leaders))
                                .or_else(|| {
                                    // A delayed save may start the first child on
                                    // the guarded edge. Keep the physical root for
                                    // layout. Only the selector proof may use its
                                    // unique predecessor. Replay checks new cases.
                                    let pc = b.begin_rva;
                                    if !roots.contains(&pc)
                                        || cases.contains(&pc)
                                        || resumes.contains(&pc)
                                        || self.symbols.contains(&pc)
                                        || self.analyzer.is_indirect_entry(pc)
                                        || self.analyzer.referenced_span(pc, b.end_rva).ok()?
                                    {
                                        return None;
                                    }
                                    let mut slice = leaders.clone();
                                    slice.remove(&pc);
                                    let p = bounds::guarded_image(graph, b, &slice, |_| false);
                                    p.filter(|p| {
                                        p.branch.is_some()
                                            && p.producer < pc
                                            && p.image_load.is_some_and(|at| at >= pc)
                                    })
                                })
                                .or_else(|| {
                                    let slice = evidence::row_dispatch(graph, b, roots, &cases)?;
                                    // checked_cases_for_dispatch covers the consumer and
                                    // guard. Exclude outside entries into the extension too.
                                    if self
                                        .analyzer
                                        .referenced_span(slice.begin_rva, b.begin_rva)
                                        .ok()?
                                    {
                                        return None;
                                    }
                                    prove(&slice).filter(|p| p.branch.is_some())
                                })?;
                            let targets = self
                                .checked_cases_for_dispatch(graph, b, proof, false)
                                .ok()?;
                            return Some((Some(proof), targets));
                        }
                        if !matches!(mode, SwitchMode::Caller | SwitchMode::Runtime)
                            || b.instructions
                                .iter()
                                .filter(|l| l.instruction.mnemonic == "movsxd")
                                .count()
                                != 1
                        {
                            return None;
                        }
                        let (slots, producer, branch) = bounds::index_witness(graph, b, &leaders)?;
                        let states = states()?;
                        let table = registers::consumer(
                            b,
                            *states.get(&b.begin_rva)?,
                            mode == SwitchMode::Runtime,
                        )?;
                        // This path cannot authorize inline data relocation.
                        self.analyzer.survey_relative_slots(table, slots)?;
                        let proof = bounds::Proof {
                            table,
                            slots,
                            producer,
                            branch,
                            image_load: None,
                            remap: None,
                        };
                        let targets = self
                            .checked_cases_for_dispatch(graph, b, proof, false)
                            .ok()?;
                        runtime_base |= mode == SwitchMode::Runtime;
                        Some((Some(proof), targets))
                    })
                    .or_else(|| {
                        if sources.is_empty() {
                            return None;
                        }
                        let proof = bounds::guarded_image_from_cases(
                            graph,
                            b,
                            &leaders,
                            |p| {
                                matches!(
                                    self.analyzer.referenced_span(p.begin_rva, p.end_rva),
                                    Ok(false)
                                )
                            },
                            &sources,
                        )?;
                        let targets = self
                            .checked_cases_for_dispatch(graph, b, proof, false)
                            .ok()?;
                        Some((Some(proof), targets))
                    })
                else {
                    continue;
                };
                cases.extend(&targets);
                sites.insert(edge.from_rva, (proof, targets));
                ensure!(
                    sites.len() <= 512 && cases.len() <= 65536,
                    "runtime switch budget"
                );
            }
            ensure!(
                prior
                    .iter()
                    .all(|(pc, v)| sites.get(pc).is_some_and(|new| same_dispatch(v, new))),
                ChangedSwitchProof
            );
            // A new switch can add an incoming edge without adding a
            // new leader. Recheck all dependent bases before committing.
            // A split block may also replace the guard witness. Require
            // an identical proof on a fresh pass over all current edges.
            if before == cases.len() && prior != sites {
                prior = sites;
                continue;
            }
            if before == cases.len() {
                // An unresolved jump could supply another incoming base.
                // Require the final replay to account for every dispatch
                // before consuming propagated facts on a runtime walk.
                if runtime_base {
                    ensure!(
                        graph.edges().all(|e| e.kind != EdgeKind::Jump
                            || e.resolution != Resolution::Indirect
                            || sites.contains_key(&e.from_rva)),
                        "open runtime switch predecessor"
                    );
                }
                let mut proofs = BTreeMap::new();
                for b in &mut graph.blocks {
                    let [edge] = b.edges.as_slice() else { continue };
                    let Some((proof, targets)) = sites.remove(&edge.from_rva) else {
                        continue;
                    };
                    proofs.insert(b.begin_rva, proof);
                    b.edges = targets
                        .into_iter()
                        .map(|pc| volcanica_core::cfg::Edge {
                            resolution: Resolution::Block,
                            target_rva: Some(i64::from(pc)),
                            target_owner_rva: Some(graph.range.begin_rva),
                            ..edge.clone()
                        })
                        .collect();
                }
                ensure!(sites.is_empty(), "missing runtime switch");
                return Ok(proofs);
            }
            let (next, stops) = walk(&cases)?;
            ensure!(
                &stops == resumes && next.issues.is_empty(),
                "changed runtime resume or decode"
            );
            let starts: BTreeSet<_> = next.instructions().map(|l| l.rva).collect();
            ensure!(
                cases.is_subset(&starts) && graph.instructions().all(|l| starts.contains(&l.rva)),
                "lost runtime instruction"
            );
            *graph = next;
            prior = sites;
        }
        bail!("runtime switch round limit")
    }

    pub(super) fn dispatch(
        &self,
        g: &Graph,
        b: &volcanica_core::cfg::Block,
        roots: &BTreeSet<u32>,
        independent: bool,
        anchored: bool,
    ) -> Option<(Option<bounds::Proof>, BTreeSet<u32>)> {
        let clear = |block: &volcanica_core::cfg::Block| {
            matches!(
                self.analyzer
                    .referenced_span(block.begin_rva, block.end_rva),
                Ok(false)
            )
        };
        let direct =
            bounds::prove(g, b, roots).or_else(|| bounds::guarded_image(g, b, roots, clear));
        if let Some(p) = direct
            && let Ok(cases) = self.checked_cases_for_dispatch(g, b, p, anchored)
        {
            return Some((Some(p), cases));
        }
        if let Some(p) = bounds::guarded_relative(g, b, roots, clear).or_else(|| {
            bounds::win64_copied_relative(g, b, roots, |lo, hi| {
                matches!(self.analyzer.referenced_span(lo, hi), Ok(false))
            })
        }) {
            return Some((
                Some(p),
                self.checked_cases_for_dispatch(g, b, p, anchored).ok()?,
            ));
        }
        if direct.is_some() {
            return None;
        }
        // Existing hoisted-base proofs remain local. Never publish a fact
        // derived from an external reference or the disputed destination.
        if independent {
            return None;
        }
        crate::framed::relative_dispatch(self.analyzer, g, b).map(|t| (None, t))
    }

    pub(super) fn checked_cases_for_dispatch(
        &self,
        g: &Graph,
        b: &volcanica_core::cfg::Block,
        p: bounds::Proof,
        anchored: bool,
    ) -> std::result::Result<BTreeSet<u32>, &'static str> {
        // External roots can bypass the comparison or the index copy.
        // Intra-range targets split blocks and are checked by the slice.
        let first = if p.branch.is_some() {
            b.begin_rva
        } else {
            p.producer + 1
        };
        if self
            .analyzer
            .referenced_span(first, b.end_rva)
            .map_err(|_| "reference query")?
        {
            return Err("external index entry");
        }
        if let Some(branch) = p.branch {
            let guard = g
                .blocks
                .partition_point(|x| x.begin_rva <= branch)
                .checked_sub(1)
                .ok_or("guard owner")?;
            let block = &g.blocks[guard];
            if self
                .analyzer
                .referenced_span(block.begin_rva + 1, block.end_rva)
                .map_err(|_| "reference query")?
            {
                return Err("external guard entry");
            }
        }
        let end = p
            .table
            .checked_add((p.slots * 4) as u32)
            .ok_or("table overflow")?
            .checked_add(p.remap.map_or(0, |(_, n)| n))
            .ok_or("map overflow")?;
        if self
            .fields
            .range(p.table.saturating_sub(7)..end)
            .any(|(&r, &w)| r + w > p.table)
        {
            return Err("relocated table");
        }
        let slots = if p.image_load.is_some() {
            self.analyzer
                .inline_slots(g, p)
                .ok_or("invalid image slots")?
        } else {
            self.analyzer
                .survey_relative_slots(p.table, p.slots)
                .or_else(|| self.analyzer.inline_slots(g, p))
                .ok_or("invalid relative slots")?
        };
        let mut local = BTreeSet::new();
        for t in slots.into_iter().collect::<BTreeSet<_>>() {
            if t == g.range.begin_rva || (b.begin_rva..b.end_rva).contains(&t) {
                return Err("self target");
            }
            if (g.range.begin_rva..g.range.end_rva).contains(&t) {
                local.insert(t);
            } else if anchored {
                self.cold_case(g.range.begin_rva, t).ok_or("cold case")?;
            } else {
                return Err("non-local case");
            }
        }
        (!local.is_empty()).then_some(local).ok_or("no local cases")
    }

    // Only a contiguous prefix of read-only relative offsets, anchored
    // by the exact load/add/jump data flow. The optional partition can
    // veto a candidate, never introduce one or prove an index bound.
    pub(super) fn open_roots(
        &self,
        graph: &Graph,
        block: &volcanica_core::cfg::Block,
        table: u32,
        starts: Option<&BTreeSet<u32>>,
    ) -> Option<BTreeSet<u32>> {
        let mut targets = BTreeSet::new();
        for n in 0..16384u32 {
            let pc = table.checked_add(4 * n)?;
            let Some(delta) = self.analyzer.relative_word(pc) else {
                break;
            };
            let Some(target) = table.checked_add_signed(delta) else {
                break;
            };
            if target <= graph.range.begin_rva
                || target >= graph.range.end_rva
                || starts.is_some_and(|valid| !valid.contains(&target))
                || (block.begin_rva..block.end_rva).contains(&target)
            {
                break;
            }
            if self
                .fields
                .range(pc.saturating_sub(7)..pc + 4)
                .any(|(&r, &w)| r + w > pc)
            {
                return None;
            }
            targets.insert(target);
        }
        (targets.len() >= 2
            && targets.iter().any(|t| {
                let pos = graph.unvisited.partition_point(|s| s.end_rva <= *t);
                graph.unvisited.get(pos).is_some_and(|s| s.begin_rva <= *t)
            }))
        .then_some(targets)
    }

    pub(super) fn walk(&self, entry: u32, independent: bool) -> Result<Walk> {
        self.walk_mode(entry, independent, false, HandlerMode::Known)
    }

    pub(super) fn anchored_walk(&self, entry: u32) -> Result<Walk> {
        self.walk_mode(entry, false, true, HandlerMode::Known)
    }

    pub(crate) fn dispatch_layout(&self, entry: u32) -> Result<StructuralIr<'data>> {
        let walk = self.walk_mode(entry, false, false, HandlerMode::Dispatch)?;
        self.finish_checked(entry, walk, true)
    }
    pub(crate) fn static_c_layout(&self, entry: u32) -> Result<StructuralIr<'data>> {
        let walk = self.walk_mode(entry, false, false, HandlerMode::StaticC)?;
        self.finish_checked(entry, walk, true)
    }
    fn walk_mode(
        &self,
        entry: u32,
        independent: bool,
        anchored: bool,
        handler_mode: HandlerMode,
    ) -> Result<Walk> {
        let a = self.analyzer;
        let mut graph = a.survey_graph(entry)?;
        if anchored {
            ensure!(
                graph.origin == Origin::Runtime
                    && !graph.unvisited.is_empty()
                    && graph
                        .edges()
                        .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect),
                "no candidate switch"
            );
        }
        let end = graph.range.end_rva;
        ensure!(
            graph.range.begin_rva == entry && end > entry,
            "expected function entry"
        );
        ensure!(
            graph.issues.is_empty() && !graph.blocks.is_empty(),
            "incomplete decode"
        );
        ensure!(
            !self
                .fields
                .range(entry.saturating_sub(7)..end)
                .any(|(&r, &w)| r + w > entry),
            "loader relocation overlaps code"
        );
        // Look at unwind ownership before classifying gaps. Exception-only
        // cleanup blocks require language-specific metadata even if decoded.
        // Keep scope evidence separate until any landing-pad rewalk has
        // reconstructed the same handler. Only the checked table may relocate.
        let (exception_table, static_scopes) = match handler_mode {
            HandlerMode::StaticC => {
                let (scopes, table) = self.handlers.static_c_table(&graph, |pc, end| {
                    !self.findings.contains(&pc)
                        && !self
                            .fields
                            .range(pc.saturating_sub(7)..end)
                            .any(|(&r, &w)| r + w > pc)
                })?;
                (Some(table), Some(scopes))
            }
            HandlerMode::Dispatch => (
                Some(
                    self.handlers
                        .dispatch_only(&graph)
                        .context("handler profile mismatch")?,
                ),
                None,
            ),
            HandlerMode::Known => (self.handlers.table(&graph)?, None),
        };
        let mut roots = BTreeSet::new();
        if let Some(eh) = &exception_table {
            for site in &eh.ranges {
                if let Some(offset) = site.landing_offset {
                    roots.insert(entry + offset);
                }
            }
            ensure!(roots.len() <= 4096, "landing pad budget exceeded");
            if !roots.is_empty() {
                graph = a.survey_with_roots(entry, &roots)?;
                ensure!(graph.issues.is_empty(), "invalid landing pad decode");
            }
        }

        let mut protected_calls = BTreeSet::new();
        let mut disconnected = BTreeSet::new();
        let mut table_roots = BTreeSet::new();
        let mut bounded_sites = BTreeSet::new();
        let mut dispatch_proofs = BTreeMap::new();
        let mut open_tables = BTreeMap::new();
        if !graph.unvisited.is_empty()
            && graph.origin == Origin::Runtime
            && a.independent_alignment(&graph).is_err()
        {
            if independent {
                for span in &graph.unvisited {
                    let range = span.begin_rva..span.end_rva;
                    disconnected.extend(a.map().exports.range(range.clone()).map(|(&r, _)| r));
                    if range.contains(&a.map().headers.entry_rva) {
                        disconnected.insert(a.map().headers.entry_rva);
                    }
                }
            } else {
                disconnected = a.disconnected_entries(&graph)?;
            }
            disconnected.extend(self.cold_roots(&graph));
            // A protected interval can cover many instructions. Seed only an
            // exact, single CALL whose return PC agrees with the metadata.
            for site in exception_table.iter().flat_map(|t| &t.ranges) {
                let start = entry + site.start_offset;
                let stop = entry + site.end_offset;
                if stop - start > 15 {
                    continue;
                }
                let at = graph.unvisited.partition_point(|s| s.end_rva <= start);
                if graph
                    .unvisited
                    .get(at)
                    .is_some_and(|s| s.begin_rva <= start && stop <= s.end_rva)
                    && let Ok(d) = decode_typed(a.code_bytes(start, stop)?, start)
                    && d.flow == Flow::Call
                    && u32::from(d.len) == stop - start
                {
                    protected_calls.insert(start);
                }
            }
            roots.extend(&protected_calls);
            roots.extend(&disconnected);
            let mut tables = BTreeMap::new();
            let mut open_jumps = BTreeMap::new();
            for round in 0..8 {
                let mut additions = BTreeSet::new();
                for b in &graph.blocks {
                    if !b
                        .edges
                        .iter()
                        .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
                        || tables.contains_key(&b.begin_rva)
                    {
                        continue;
                    }
                    let Some((proof, targets)) =
                        self.dispatch(&graph, b, &roots, independent, anchored)
                    else {
                        continue;
                    };
                    if let Some(p) = proof {
                        dispatch_proofs.insert(b.begin_rva, p);
                    }
                    additions.extend(targets.iter().copied());
                    bounded_sites.insert(b.begin_rva);
                    tables.insert(b.begin_rva, targets);
                    ensure!(tables.len() <= 512, "dispatch budget exceeded");
                    ensure!(
                        additions.len() <= 65536,
                        "disconnected entry budget exceeded"
                    );
                }
                let prior = roots.len();
                roots.extend(&additions);
                table_roots.extend(additions);
                if roots.len() == prior
                    && (round > 0 || (disconnected.is_empty() && protected_calls.is_empty()))
                {
                    break;
                }
                ensure!(roots.len() <= 65536, "disconnected entry budget exceeded");
                graph = a.survey_with_roots(entry, &roots)?;
                ensure!(graph.issues.is_empty(), "invalid disconnected decode");
                for (&site, want) in &tables {
                    let i = graph
                        .blocks
                        .binary_search_by_key(&site, |b| b.begin_rva)
                        .ok()
                        .context("lost dispatch")?;
                    let (proof, got) = self
                        .dispatch(&graph, &graph.blocks[i], &roots, independent, anchored)
                        .context("changed dispatch evidence")?;
                    ensure!(
                        proof.as_ref() == dispatch_proofs.get(&site) && &got == want,
                        "changed dispatch evidence"
                    );
                }
                if graph.unvisited.is_empty() {
                    break;
                }
            }
            // The independent owner index must never use an unbounded
            // dispatch as evidence for a transfer from another function.
            if !independent {
                // With exception tables, preserve all previously validated
                // landing, protected-call and bounded switch roots. Only
                // constrain speculative open tables, never bounded tables.
                let starts = if anchored {
                    Some(
                        self.instruction_starts(&graph)
                            .context("incomplete instruction partition")?,
                    )
                } else {
                    None
                };
                for _ in 0..8 {
                    if graph.unvisited.is_empty() || a.independent_alignment(&graph).is_ok() {
                        break;
                    }
                    let before = roots.len();
                    for b in &graph.blocks {
                        if tables.contains_key(&b.begin_rva)
                            || open_tables.contains_key(&b.begin_rva)
                        {
                            continue;
                        }
                        if let Some(table) = bounds::open_table(&graph, b)
                            && let Some(targets) =
                                self.open_roots(&graph, b, table, starts.as_ref())
                        {
                            if anchored {
                                open_jumps.insert(
                                    b.instructions.last().context("missing table jump")?.rva,
                                    table,
                                );
                            }
                            open_tables.insert(b.begin_rva, table);
                            table_roots.extend(&targets);
                            roots.extend(targets);
                            ensure!(
                                open_tables.len() <= 512 && roots.len() <= 65536,
                                "open table budget"
                            );
                        }
                    }
                    // Open cases can expose additional guarded switches.
                    // Discover them before detaching any residual intervals.
                    if anchored {
                        for b in &graph.blocks {
                            if tables.contains_key(&b.begin_rva)
                                || open_tables.contains_key(&b.begin_rva)
                                || !b.edges.iter().any(|e| {
                                    e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect
                                })
                            {
                                continue;
                            }
                            if let Some((Some(proof), targets)) =
                                self.dispatch(&graph, b, &roots, false, true)
                            {
                                bounded_sites.insert(b.begin_rva);
                                dispatch_proofs.insert(b.begin_rva, proof);
                                table_roots.extend(&targets);
                                roots.extend(&targets);
                                tables.insert(b.begin_rva, targets);
                                ensure!(tables.len() <= 512, "guarded switch budget");
                            }
                        }
                    }
                    // Rewalk complete fault sequences and verified resume blocks.
                    // Retain the existing single UD2 seed for mixed islands.
                    let faults = a.fault_roots(&graph)?;
                    roots.extend(&faults);
                    disconnected.extend(faults);
                    // Unoptimized switches can leave runs of orphaned
                    // direct jumps after a terminating arm. Each is a
                    // separate SSA root, never an inferred fallthrough.
                    if !dispatch_proofs.is_empty() {
                        for span in &graph.unvisited {
                            let (lo, hi) = (span.begin_rva, span.end_rva);
                            if hi - lo > 1280
                                || !(hi - lo).is_multiple_of(5)
                                || dispatch_proofs
                                    .values()
                                    .any(|p| (lo..hi).contains(&p.table))
                                || !graph
                                    .blocks
                                    .binary_search_by_key(&lo, |b| b.end_rva)
                                    .ok()
                                    .and_then(|i| graph.blocks[i].instructions.last())
                                    .is_some_and(|l| l.instruction.flow == Flow::Jump)
                                || a.referenced_span(lo, hi)?
                            {
                                continue;
                            }
                            if a.code_bytes(lo, hi)?
                                .as_chunks::<5>()
                                .0
                                .iter()
                                .enumerate()
                                .all(|(i, bytes)| {
                                    let pc = lo + 5 * i as u32;
                                    bytes[0] == 0xe9
                                        && decode_typed(bytes, pc)
                                            .ok()
                                            .and_then(|d| d.direct_target())
                                            .and_then(|v| u32::try_from(v).ok())
                                            .is_some_and(|t| {
                                                t != entry
                                                    && graph
                                                        .blocks
                                                        .binary_search_by_key(&t, |b| b.begin_rva)
                                                        .is_ok()
                                            })
                                })
                            {
                                disconnected.extend((lo..hi).step_by(5));
                                roots.extend((lo..hi).step_by(5));
                            }
                        }
                    }
                    for span in &graph.unvisited {
                        let pc = span.begin_rva;
                        if span.end_rva - pc >= 2
                            && a.code_bytes(pc, pc + 2)? == [15, 11]
                            && graph
                                .blocks
                                .binary_search_by_key(&pc, |b| b.end_rva)
                                .ok()
                                .is_some_and(|i| {
                                    graph.blocks[i]
                                        .instructions
                                        .last()
                                        .is_some_and(|l| l.instruction.flow == Flow::Trap)
                                })
                        {
                            disconnected.insert(pc);
                            roots.insert(pc);
                        }
                    }
                    if roots.len() == before
                        && let Some(valid) = &starts
                        && (!open_tables.is_empty() || !tables.is_empty())
                    {
                        // Require independent table evidence before considering
                        // islands. A failed guard cannot become a detached case.
                        ensure!(
                            !graph
                                .blocks
                                .iter()
                                .any(|b| !tables.contains_key(&b.begin_rva)
                                    && b.edges.iter().any(|e| e.kind == EdgeKind::Jump
                                        && e.resolution == Resolution::Indirect)
                                    && bounds::has_compare_guard(&graph, b)),
                            "unproved guarded dispatch"
                        );
                        let islands = self
                            .terminal_islands(&graph, valid)
                            .context("invalid switch island")?;
                        ensure!(islands.len() <= 256, "island budget");
                        roots.extend(&islands);
                        disconnected.extend(islands);
                    }
                    if roots.len() == before {
                        break;
                    }
                    ensure!(roots.len() <= 65536, "region budget");
                    graph = a.survey_with_roots(entry, &roots)?;
                    if let Some(issue) = graph.issues.first() {
                        bail!(
                            "invalid region decode at {:#x} ({})",
                            issue.at_rva,
                            issue.reason
                        )
                    }
                    if let Some(valid) = &starts {
                        ensure!(
                            graph.instructions().all(|loc| valid.contains(&loc.rva)),
                            "inconsistent instruction partition"
                        );
                    }
                    // Case discovery may split a block before the table
                    // expression. Track the actual consumer, then prove
                    // its operands again at the new block boundary.
                    if anchored {
                        open_tables.clear();
                        for (&jump, &base) in &open_jumps {
                            let pos = graph.blocks.partition_point(|b| b.end_rva <= jump);
                            let b = graph.blocks.get(pos).context("lost switch block")?;
                            ensure!(
                                b.instructions.last().is_some_and(|l| l.rva == jump),
                                "lost switch jump"
                            );
                            open_tables.insert(b.begin_rva, base);
                        }
                    }
                    for (&site, &table) in &open_tables {
                        let pos = graph
                            .blocks
                            .binary_search_by_key(&site, |b| b.begin_rva)
                            .ok()
                            .context("lost table use")?;
                        ensure!(
                            bounds::open_table(&graph, &graph.blocks[pos]) == Some(table),
                            "split table use"
                        );
                    }
                    for (&site, want) in &tables {
                        let pos = graph
                            .blocks
                            .binary_search_by_key(&site, |b| b.begin_rva)
                            .ok()
                            .context("lost dispatch")?;
                        let (proof, got) = self
                            .dispatch(&graph, &graph.blocks[pos], &roots, false, anchored)
                            .context("changed dispatch evidence")?;
                        ensure!(
                            proof.as_ref() == dispatch_proofs.get(&site) && &got == want,
                            "changed dispatch evidence"
                        );
                    }
                }
            }
        }
        if anchored {
            ensure!(
                !open_tables.is_empty() || !bounded_sites.is_empty(),
                "no anchored table"
            );
        }
        if let Some(scopes) = static_scopes {
            let h = graph
                .exception
                .as_mut()
                .and_then(|e| e.handler.as_mut())
                .context("lost C handler")?;
            h.scopes = Some(scopes);
            ensure!(
                exception_table
                    .as_ref()
                    .is_some_and(|table| table.matches_c_handler(h)),
                "changed C handler"
            );
        }
        if independent || handler_mode == HandlerMode::StaticC {
            Self::verify_intervals(&graph, &exception_table)?;
        }
        Ok(Walk {
            bounded_sites,
            open_tables,
            graph,
            exception_table,
            roots,
            disconnected,
            protected_calls,
            table_roots,
            dispatch_proofs,
        })
    }

    pub(crate) fn verify_intervals(
        graph: &Graph,
        exception_table: &Option<ExceptionTable>,
    ) -> Result<()> {
        let entry = graph.range.begin_rva;
        if let Some(eh) = exception_table {
            let mut boundaries = BTreeSet::new();
            for i in graph.instructions() {
                boundaries.insert(i.rva - entry);
                boundaries.insert(i.rva - entry + u32::from(i.instruction.len));
            }
            for site in &eh.ranges {
                ensure!(
                    boundaries.contains(&site.start_offset)
                        && boundaries.contains(&site.end_offset),
                    "protected interval splits instruction"
                );
                if let Some(offset) = site.landing_offset {
                    ensure!(
                        graph
                            .blocks
                            .binary_search_by_key(&(entry + offset), |b| b.begin_rva)
                            .is_ok(),
                        "missing landing block"
                    );
                }
            }
        }

        Ok(())
    }
}
