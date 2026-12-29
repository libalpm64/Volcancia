//! Reconstruct an exact-slot partition without assuming that a computed
//! transfer visits a particular case. Never supply these roots to compact
//! selection, caller inference or the independent dispatch proof.
use super::*;
use std::sync::Mutex;
use volcanica_core::cfg::{MAX_CHAIN_DEPTH, MAX_SPLIT_ROWS};

#[derive(Default)]
pub(super) struct CleanupIndex(Mutex<BTreeMap<u32, BTreeMap<u32, u8>>>);

// Index immediate children once. Key by the parent start, but compare
// the complete descriptor during traversal so a stale end or xdata RVA
// invalidates the group instead of silently dropping a child.
#[derive(Default)]
pub(super) struct ChainIndex(BTreeMap<u32, Vec<(RuntimeFunction, RuntimeFunction)>>);

impl ChainIndex {
    fn collect(&self, primary: RuntimeFunction) -> Result<Vec<RuntimeFunction>> {
        let mut rows = vec![primary];
        let mut depths = [0usize; MAX_SPLIT_ROWS];
        let mut next = 0;
        while next < rows.len() {
            let parent = rows[next];
            if let Some(children) = self.0.get(&parent.begin_rva) {
                for &(link, child) in children {
                    ensure!(
                        link == parent
                            && child.begin_rva >= parent.end_rva
                            && child.end_rva > child.begin_rva
                            && rows.len() < MAX_SPLIT_ROWS
                            && depths[next] < MAX_CHAIN_DEPTH,
                        "invalid split chain link"
                    );
                    depths[rows.len()] = depths[next] + 1;
                    rows.push(child);
                }
            }
            next += 1;
        }
        rows.sort_unstable_by_key(|r| r.begin_rva);
        ensure!(
            primary.begin_rva < primary.end_rva
                && rows.windows(2).all(|p| p[0].end_rva <= p[1].begin_rva)
                && rows.windows(2).any(|p| p[0].end_rva < p[1].begin_rva),
            "expected disjoint runtime rows"
        );
        Ok(rows)
    }
}

impl<'data> Image<'_, 'data> {
    fn chain_index(&self) -> &ChainIndex {
        self.chains.get_or_init(|| {
            let mut index = ChainIndex::default();
            for f in &self.analyzer.map().functions {
                if let Some(parent) = f.unwind.as_ref().and_then(|u| u.chain) {
                    index
                        .0
                        .entry(parent.begin_rva)
                        .or_default()
                        .push((parent, f.range));
                }
            }
            index
        })
    }

    pub(crate) fn has_split_chain_candidate(&self, primary: RuntimeFunction) -> bool {
        let index = self.chain_index();
        index.0.contains_key(&primary.begin_rva) && index.collect(primary).is_ok()
    }

    pub(crate) fn split_chain_rows(
        &self,
        primary: RuntimeFunction,
    ) -> Result<Vec<RuntimeFunction>> {
        let rows = self.chain_index().collect(primary)?;
        let a = self.analyzer;
        let root = a
            .map()
            .lookup(primary.begin_rva)
            .and_then(|f| f.unwind.as_ref())
            .context("missing split primary")?;
        for (n, &row) in rows.iter().enumerate() {
            let member = a.map().lookup(row.begin_rva).context("missing split row")?;
            let u = member.unwind.as_ref().context("missing split unwind")?;
            ensure!(
                member.range == row
                    && !self.findings.contains(&row.begin_rva)
                    && u.version == root.version
                    && (u.handler_rva.is_none() || n == 0)
                    && match u.chain {
                        None => n == 0,
                        Some(parent) => rows[..n].contains(&parent),
                    },
                "invalid split chain membership"
            );
            let end = a.split_unwind_end(row)?;
            ensure!(
                !self
                    .fields
                    .range(row.unwind_rva.saturating_sub(7)..end)
                    .any(|(&p, &width)| p + width > row.unwind_rva),
                "relocated split unwind"
            );
        }
        Ok(rows)
    }

    pub(crate) fn split_chain_layout(
        &self,
        rows: &[RuntimeFunction],
    ) -> Result<(StructuralIr<'data>, BTreeSet<u32>)> {
        let primary = *rows.first().context("empty split chain")?;
        ensure!(
            self.split_chain_rows(primary)? == rows,
            "incomplete split chain"
        );
        let (graph, resumes) = self.analyzer.split_chain_slots(rows)?;
        verify_split_spans(&graph, rows)?;
        // split_unwind_end verified the complete primary descriptor.
        // Carry its identity through the ordinary v2 prologue checks.
        let handler = self
            .analyzer
            .map()
            .lookup(primary.begin_rva)
            .and_then(|f| f.unwind.as_ref())
            .and_then(|u| u.handler_rva);
        let layout = self.runtime_layout(
            rows,
            graph,
            &resumes,
            (handler, Landings::Relocated),
            None,
            BTreeMap::new(),
        )?;
        Ok((layout, resumes))
    }
}

// The graph range is only an envelope. Every byte consumed by the slot
// encoder, including retained alignment, must belong to exactly one row.
// Do not turn the intervening image bytes into alignment or a new root.
fn verify_split_spans(graph: &Graph, rows: &[RuntimeFunction]) -> Result<()> {
    let mut blocks = graph.blocks.iter().peekable();
    let mut gaps = graph.unvisited.iter().peekable();
    for row in rows {
        let mut pc = row.begin_rva;
        ensure!(
            blocks.peek().is_some_and(|b| b.begin_rva == pc),
            "missing split row leader"
        );
        while pc < row.end_rva {
            let end = if let Some(b) = blocks.next_if(|b| b.begin_rva == pc) {
                b.end_rva
            } else if let Some(g) = gaps.next_if(|g| g.begin_rva == pc) {
                g.end_rva
            } else {
                bail!("missing split bytes");
            };
            ensure!(pc < end && end <= row.end_rva, "split span crosses row");
            pc = end;
        }
    }
    ensure!(
        blocks.next().is_none() && gaps.next().is_none(),
        "unowned split bytes"
    );
    Ok(())
}

struct Partition {
    starts: BTreeSet<u32>,
    detached: BTreeSet<u32>,
    returns: BTreeSet<u32>,
}

impl Partition {
    // The same partition certifies every round. New leaders may only split
    // blocks, never alter a decoded instruction length or remove a site.
    fn validate_round(
        &self,
        g: &Graph,
        roots: &BTreeSet<u32>,
        previous: &mut BTreeSet<u32>,
    ) -> Result<()> {
        let mut reached = BTreeSet::new();
        for l in g.instructions() {
            let end = l
                .rva
                .checked_add(u32::from(l.instruction.len))
                .context("partition overflow")?;
            let expected = self
                .starts
                .range((std::ops::Bound::Excluded(l.rva), std::ops::Bound::Unbounded))
                .next()
                .copied()
                .unwrap_or(g.range.end_rva);
            ensure!(
                expected == end && reached.insert(l.rva),
                "inconsistent instruction partition"
            );
        }
        ensure!(
            previous.is_subset(&reached) && roots.is_subset(&reached),
            "lost instruction boundary"
        );
        *previous = reached;
        Ok(())
    }
}

#[derive(Debug)]
struct MissingWitness;

impl std::fmt::Display for MissingWitness {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("missing table evidence: no entry witness")
    }
}

impl std::error::Error for MissingWitness {}

impl Image<'_, '_> {
    // Start from the owner's ordinary traversal, before looking at any
    // disputed address. Require exact tiling between both known endpoints.
    fn partition(&self, g: &Graph) -> Result<Partition> {
        self.partition_code(g, None)
    }

    fn partition_code(&self, g: &Graph, tables: Option<&BTreeSet<u32>>) -> Result<Partition> {
        let mut starts: BTreeSet<_> = g.instructions().map(|l| l.rva).collect();
        let mut detached = BTreeSet::new();
        let mut returns = BTreeSet::new();
        for span in &g.unvisited {
            let mut pc = span.begin_rva;
            if let Some(tables) = tables {
                let bytes = self.analyzer.code_bytes(pc, span.end_rva)?;
                if tables.range(pc..span.end_rva).next().is_some()
                    || bytes.iter().all(|b| *b == 0xcc)
                {
                    // The gap verifier must still account for the entire span.
                    continue;
                }
                ensure!(
                    !self.analyzer.referenced_span(pc, span.end_rva)?,
                    "referenced detached code"
                );
            }
            let prev = g
                .blocks
                .binary_search_by_key(&pc, |b| b.end_rva)
                .ok()
                .context("no left anchor")?;
            let last = &g.blocks[prev]
                .instructions
                .last()
                .context("empty anchor")?
                .instruction;
            ensure!(
                matches!(last.flow, Flow::Jump | Flow::Return | Flow::Trap),
                "live gap"
            );
            let mut data = self.analyzer.code_bytes(pc, span.end_rva)?;
            let mut root = Some(pc);
            while !data.is_empty() {
                let inst = decode_typed(data, pc)?;
                ensure!(
                    inst.len > 0 && starts.insert(pc) && starts.len() <= 262144,
                    "invalid partition"
                );
                if inst.mnemonic != "nop"
                    && let Some(at) = root.take()
                {
                    detached.insert(at);
                }
                pc = pc
                    .checked_add(inst.len.into())
                    .context("partition overflow")?;
                data = data
                    .get(usize::from(inst.len)..)
                    .context("crossed right anchor")?;
                if matches!(inst.flow, Flow::Jump | Flow::Return | Flow::Trap) {
                    root = Some(pc);
                }
                if inst.flow == Flow::Call && inst.direct_target().is_some() && pc < span.end_rva {
                    returns.insert(pc);
                }
            }
        }
        Ok(Partition {
            starts,
            detached,
            returns,
        })
    }

    fn survey_partition(&self, entry: u32, p: &Partition, roots: &BTreeSet<u32>) -> Result<Graph> {
        ensure!(
            roots.len() <= 65536 && roots.is_subset(&p.starts),
            "invalid partition root"
        );
        let g = self.analyzer.survey_with_roots(entry, roots)?;
        ensure!(
            g.issues.is_empty() && g.instructions().all(|i| p.starts.contains(&i.rva)),
            "partition changed"
        );
        self.analyzer.independent_alignment(&g)?;
        Ok(g)
    }

    // This certificate concerns only the unchanged external destination.
    // Neither a proposed caller nor its transfer can introduce a root.
    fn cleanup_entries(&self, owner: u32) -> Result<BTreeMap<u32, u8>> {
        let g = self.analyzer.survey_graph(owner)?;
        ensure!(
            g.issues.is_empty() && g.range.begin_rva == owner && !g.unvisited.is_empty(),
            "invalid cleanup owner"
        );
        let eh = self.handlers.table(&g)?;
        let table = eh.as_ref().context("missing cleanup metadata")?;
        let p = self.partition(&g)?;
        let mut roots = p.detached.clone();
        roots.extend(&p.returns);
        roots.extend(
            table
                .ranges
                .iter()
                .filter_map(|s| s.landing_offset.map(|o| owner + o)),
        );
        let full = self.survey_partition(owner, &p, &roots)?;
        Self::verify_intervals(&full, &eh)?;
        Ok(full
            .blocks
            .iter()
            .filter(|b| roots.contains(&b.begin_rva))
            .filter_map(|b| Some((b.begin_rva, b.instructions.first()?.instruction.len)))
            .collect())
    }

    pub(super) fn cleanup_boundary(&self, entry: u32, owner: u32, target: u32) -> Option<u8> {
        if self.matching_owner(entry, target)? != owner {
            return None;
        }
        if let Some(entries) = self.cleanup.0.lock().ok()?.get(&owner) {
            return entries.get(&target).copied();
        }
        let entries = self.cleanup_entries(owner).unwrap_or_default();
        self.cleanup
            .0
            .lock()
            .ok()?
            .entry(owner)
            .or_insert(entries)
            .get(&target)
            .copied()
    }

    // A reached trap can be the continuation of a direct call in the
    // inherited range. The ordinary owner walk must establish the boundary
    // and the entire prefix must leave the frame active.
    fn reached_trap(&self, entry: u32, target: u32) -> Option<()> {
        let owner = self.matching_owner(entry, target)?;
        let g = self.analyzer.at(owner).ok()?;
        if !g.issues.is_empty() || g.exception.is_some() {
            return None;
        }
        for l in g.instructions() {
            let i = &l.instruction;
            if i.modifier.is_some() {
                return None;
            }
            if l.rva == target {
                return (i.flow == Flow::Trap && i.mnemonic == "ud2" && i.len == 2).then_some(());
            }
            if i.flow == Flow::Next && preserves_frame(i) {
                continue;
            }
            if i.flow != Flow::Call {
                return None;
            }
            let dest = u32::try_from(i.direct_target()?).ok()?;
            if self.analyzer.map().lookup(dest)?.range.begin_rva != dest {
                return None;
            }
        }
        None
    }

    // Check the entire guarded extent, including nonlocal arms. This
    // witnesses a table on the ordinary entry path only. New roots must
    // not inherit its base or its index bound.
    fn guarded_cases(
        &self,
        g: &Graph,
        b: &volcanica_core::cfg::Block,
        roots: &BTreeSet<u32>,
        table: u32,
        p: &Partition,
    ) -> Option<BTreeSet<u32>> {
        let slots = bounds::indexed_slots(g, b, roots)?;
        self.checked_cases(g, b, table, slots, p)
    }

    fn checked_cases(
        &self,
        g: &Graph,
        b: &volcanica_core::cfg::Block,
        table: u32,
        slots: usize,
        p: &Partition,
    ) -> Option<BTreeSet<u32>> {
        let end = table.checked_add(u32::try_from(slots * 4).ok()?)?;
        if self
            .fields
            .range(table.saturating_sub(7)..end)
            .any(|(&r, &w)| r + w > table)
            || self.analyzer.referenced_span(b.begin_rva, b.end_rva).ok()?
        {
            return None;
        }
        let mut cases = BTreeSet::new();
        for t in self
            .analyzer
            .survey_relative_slots(table, slots)?
            .into_iter()
            .collect::<BTreeSet<_>>()
        {
            if t == g.range.begin_rva || (b.begin_rva..b.end_rva).contains(&t) {
                return None;
            }
            if p.starts.contains(&t) {
                cases.insert(t);
            } else {
                self.cold_case(g.range.begin_rva, t)
                    .or_else(|| self.reached_trap(g.range.begin_rva, t))?;
            }
        }
        (cases.len() >= 2).then_some(cases)
    }

    // Exact-layout fallback only. Require a whole read-only extent to
    // corroborate an independently tiled gap. Never supply a successor
    // to the ordinary CFG, caller analysis or the bounded switch solver.
    fn layout_cases(
        &self,
        original: &Graph,
        g: &Graph,
        b: &volcanica_core::cfg::Block,
        roots: &BTreeSet<u32>,
        p: &Partition,
    ) -> Option<(u32, BTreeSet<u32>)> {
        let (table, n) = bounds::layout_extent(g, b, roots)?;
        let targets = self.checked_cases(g, b, table, n, p)?;
        targets
            .iter()
            .any(|&t| {
                let pos = original.unvisited.partition_point(|s| s.end_rva <= t);
                original
                    .unvisited
                    .get(pos)
                    .is_some_and(|s| s.begin_rva <= t)
            })
            .then_some((table, targets))
    }
    pub(super) fn partition_walk(&self, entry: u32) -> Result<Walk> {
        // Additional roots can split an already verified consumer. Preserve
        // the original fixed point and only retry a missing witness.
        match self.partition_with_extents(entry, false, false) {
            Err(e) if e.is::<MissingWitness>() => self.partition_with_extents(entry, true, false),
            result => result,
        }
    }

    pub(super) fn entry_partition(&self, entry: u32) -> Result<Walk> {
        self.partition_with_extents(entry, true, true)
    }
    fn partition_with_extents(
        &self,
        entry: u32,
        use_extents: bool,
        preserve: bool,
    ) -> Result<Walk> {
        self.reconstruct(entry, use_extents, preserve, false)
    }
    pub(super) fn stable_partition(&self, entry: u32) -> Result<Walk> {
        self.reconstruct(entry, true, true, true)
    }
    fn reconstruct(
        &self,
        entry: u32,
        use_extents: bool,
        preserve: bool,
        stable: bool,
    ) -> Result<Walk> {
        let a = self.analyzer;
        let original = a.survey_graph(entry)?;
        ensure!(
            original.origin == Origin::Runtime
                && original.range.begin_rva == entry
                && original.issues.is_empty()
                && !original.unvisited.is_empty()
                && original
                    .edges()
                    .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
                && !self
                    .fields
                    .range(entry.saturating_sub(7)..original.range.end_rva)
                    .any(|(&r, &w)| r + w > entry),
            "no partition candidate"
        );
        let exception_table = self.handlers.table(&original)?;
        let p = self.partition(&original)?;
        let mut disconnected = a.disconnected_entries(&original)?;
        disconnected.extend(&p.detached);
        let mut roots = disconnected.clone();
        roots.extend(
            exception_table
                .iter()
                .flat_map(|t| &t.ranges)
                .filter_map(|s| s.landing_offset.map(|o| entry + o)),
        );
        let mut graph = self.survey_partition(entry, &p, &roots)?;
        let initial = if preserve {
            registers::entry_state(&original)
        } else {
            registers::incoming(&original, &registers::Cases::new(), &BTreeSet::new())
        }
        .context("entry state budget")?;
        let mut witnesses = BTreeMap::new();
        let mut extents = BTreeMap::new();
        let mut original_slots = BTreeMap::new();
        for b in &original.blocks {
            if !b
                .edges
                .iter()
                .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
            {
                continue;
            }
            if use_extents
                && bounds::has_compare_guard(&original, b)
                && bounds::indexed_slots(&original, b, &roots).is_none()
                && let Some(extent) = self.layout_cases(&original, &original, b, &roots, &p)
            {
                extents.insert(b.begin_rva, extent);
            }
            let Some(table) = initial
                .get(&b.begin_rva)
                .and_then(|s| registers::consumer(b, *s, preserve))
            else {
                continue;
            };
            if preserve
                && let Some(n) = bounds::entry_extent(&original, b)
                && let Some(cases) = self.checked_cases(&original, b, table, n, &p)
                && cases.iter().any(|&t| {
                    original
                        .unvisited
                        .iter()
                        .any(|s| s.begin_rva <= t && t < s.end_rva)
                })
            {
                original_slots.insert(
                    b.instructions.last().context("missing original jump")?.rva,
                    (table, cases),
                );
            }
            let targets = if bounds::has_compare_guard(&original, b) {
                self.guarded_cases(&original, b, &roots, table, &p)
            } else {
                self.open_roots(&original, b, table, Some(&p.starts))
            };
            if let Some(targets) = targets {
                witnesses.insert(
                    b.instructions.last().context("missing dispatch")?.rva,
                    (b.begin_rva, table, targets),
                );
            }
        }
        let initial_jumps: BTreeSet<_> = original
            .edges()
            .filter(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
            .map(|e| e.from_rva)
            .collect();
        // Persistent facts are decode evidence, never a cross-round
        // runtime bound. Block starts move when new leaders are inserted.
        let mut previous: BTreeSet<u32> = original.instructions().map(|l| l.rva).collect();
        let mut history = BTreeMap::<u32, (u32, BTreeSet<u32>)>::new();
        let mut table_roots = BTreeSet::new();
        let mut open_tables = BTreeMap::new();
        let mut dispatch_proofs = BTreeMap::new();
        let mut bounded_sites = BTreeSet::new();
        for _ in 0..8 {
            if stable {
                p.validate_round(&graph, &roots, &mut previous)?;
            }
            let before = roots.len();
            let incoming = registers::incoming(&graph, &registers::Cases::new(), &roots)
                .context("region state budget")?;
            let mut witnessed = false;
            open_tables.clear();
            dispatch_proofs.clear();
            bounded_sites.clear();
            let mut cases = BTreeSet::new();
            for b in &graph.blocks {
                if !b
                    .edges
                    .iter()
                    .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
                {
                    continue;
                }
                let jump = b.instructions.last().context("missing region jump")?.rva;
                let current = self.dispatch(&graph, b, &roots, false, true);
                if stable {
                    if let Some((table, targets)) = history.get(&jump) {
                        if let Some((Some(proof), now)) = &current {
                            ensure!(
                                proof.table == *table && now == targets,
                                "conflicting dispatch evidence"
                            );
                        } else {
                            // No inherited bound at a new leader, even if the old
                            // witness was a bounded dispatch.
                            witnessed |= initial_jumps.contains(&jump);
                            open_tables.insert(b.begin_rva, *table);
                            cases.extend(targets);
                            continue;
                        }
                    }
                    if let Some((Some(proof), targets)) = &current {
                        ensure!(targets.is_subset(&p.starts), "invalid partition root");
                        history.insert(jump, (proof.table, targets.clone()));
                    }
                }
                if let Some((proof, targets)) = current {
                    if let Some(proof) = proof {
                        dispatch_proofs.insert(b.begin_rva, proof);
                    }
                    bounded_sites.insert(b.begin_rva);
                    witnessed |= initial_jumps.contains(&jump);
                    cases.extend(targets);
                } else {
                    // This proof only supplies roots, not a new bound. The
                    // partition verifier preserves every original instruction
                    // start. A split keeps the same jump site and original
                    // table, but the extra paths still have an open exit.
                    if stable
                        && let Some((_, table, targets)) = witnesses.get(&jump)
                        && !original_slots.contains_key(&jump)
                    {
                        history.insert(jump, (*table, targets.clone()));
                        witnessed = true;
                        open_tables.insert(b.begin_rva, *table);
                        cases.extend(targets);
                        continue;
                    }
                    if let Some((table, targets)) = original_slots.get(&jump) {
                        witnessed = true;
                        open_tables.insert(b.begin_rva, *table);
                        cases.extend(targets);
                        continue;
                    }
                    // A failed guard supplies no cases, even when the base
                    // is known. Other independently witnessed tables can
                    // still justify an exact-layout copy with this exit open.
                    if let Some((start, table, targets)) = witnesses.get(&jump)
                        && *start == b.begin_rva
                        && (!bounds::has_compare_guard(&graph, b)
                            || self.guarded_cases(&graph, b, &roots, *table, &p).as_ref()
                                == Some(targets))
                    {
                        witnessed = true;
                        open_tables.insert(b.begin_rva, *table);
                        cases.extend(targets);
                        continue;
                    }
                    if bounds::has_compare_guard(&graph, b) {
                        if let Some(extent) = extents.get(&b.begin_rva)
                            && self.layout_cases(&original, &graph, b, &roots, &p).as_ref()
                                == Some(extent)
                        {
                            if stable {
                                history.insert(jump, extent.clone());
                            }
                            open_tables.insert(b.begin_rva, extent.0);
                            witnessed |= initial_jumps.contains(&jump);
                            cases.extend(&extent.1);
                        }
                        continue;
                    }
                    if let Some(table) = bounds::open_table(&graph, b)
                        .or_else(|| registers::table(b, *incoming.get(&b.begin_rva)?))
                        && let Some(targets) = self.open_roots(&original, b, table, Some(&p.starts))
                    {
                        if stable {
                            history.insert(jump, (table, targets.clone()));
                        }
                        open_tables.insert(b.begin_rva, table);
                        witnessed |= initial_jumps.contains(&jump);
                        cases.extend(targets);
                    }
                }
            }
            ensure!(witnessed, MissingWitness);
            ensure!(!cases.is_empty(), "missing table evidence: no local cases");
            ensure!(
                table_roots.is_subset(&cases),
                "missing table evidence: lost case root"
            );
            ensure!(
                open_tables.len() + bounded_sites.len() <= 512,
                "region table budget"
            );
            table_roots = cases;
            if stable {
                ensure!(
                    table_roots.is_subset(&p.starts) && history.len() <= 512,
                    "invalid partition evidence"
                );
                for &site in history.keys() {
                    ensure!(
                        graph.edges().any(|e| e.from_rva == site
                            && e.kind == EdgeKind::Jump
                            && e.resolution == Resolution::Indirect),
                        "lost dispatch site"
                    );
                }
            }
            roots.extend(&table_roots);
            if roots.len() == before {
                return Ok(Walk {
                    graph,
                    exception_table,
                    roots,
                    disconnected,
                    table_roots,
                    protected_calls: BTreeSet::new(),
                    open_tables,
                    bounded_sites,
                    dispatch_proofs,
                });
            }
            graph = self.survey_partition(entry, &p, &roots)?;
        }
        bail!("unstable region partition")
    }
}

impl Image<'_, '_> {
    // A disconnected instruction stream is an additional SSA root, never
    // evidence for an ordinary edge, switch bound or external caller.
    pub(super) fn reconnect(
        &self,
        rows: &[RuntimeFunction],
        graph: &mut Graph,
        roots: &BTreeSet<u32>,
        resumes: &BTreeSet<u32>,
        proofs: &BTreeMap<u32, bounds::Proof>,
    ) -> Result<BTreeSet<u32>> {
        if graph
            .edges()
            .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
        {
            let mut leaders = roots.clone();
            for b in &graph.blocks {
                if proofs.contains_key(&b.begin_rva) {
                    leaders.extend(
                        b.edges
                            .iter()
                            .filter_map(|e| u32::try_from(e.target_rva?).ok()),
                    );
                }
            }
            let mut sites = Vec::new();
            for b in graph
                .blocks
                .iter()
                .filter(|b| {
                    b.edges
                        .iter()
                        .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
                })
                .take(32)
            {
                let Some(last) = b.instructions.last() else {
                    continue;
                };
                let reason = match bounds::prove(graph, b, &leaders)
                    .or_else(|| bounds::image_dispatch(graph, b, &leaders))
                {
                    Some(p) => self
                        .checked_cases_for_dispatch(graph, b, p, false)
                        .err()
                        .unwrap_or("changed graph"),
                    None => bounds::missing_bound(graph, b, &leaders),
                };
                sites.push(format!("{:#x} {reason}", last.rva));
            }
            bail!(UnresolvedSwitches(sites));
        }
        let tables = proofs.values().map(|p| p.table).collect();
        let p = self.partition_code(graph, Some(&tables))?;
        ensure!(
            !p.detached.is_empty() && p.detached.len() <= 256,
            "no bounded islands"
        );
        let a = self.analyzer;
        for &pc in &p.detached {
            let i = rows.partition_point(|r| r.end_rva <= pc);
            let row = rows.get(i).context("missing island owner")?;
            let u = a
                .map()
                .lookup(pc)
                .and_then(|f| f.unwind.as_ref())
                .context("missing island unwind")?;
            ensure!(
                pc > row.begin_rva && pc - row.begin_rva >= u32::from(u.prologue_size),
                "detached prologue"
            );
        }
        let walk = |cases: &BTreeSet<u32>| {
            a.runtime_graph_with_cases(rows, &cases.union(&p.detached).copied().collect())
        };
        let (mut next, stops) = walk(&BTreeSet::new())?;
        ensure!(
            &stops == resumes && next.issues.is_empty(),
            "changed detached resume"
        );
        if !proofs.is_empty() {
            let leaders = roots.union(&p.detached).copied().collect();
            let replay = self.runtime_switches(&walk, &mut next, &leaders, resumes)?;
            ensure!(&replay == proofs, "changed detached switch");
        }
        let old: BTreeSet<_> = graph.instructions().map(|l| l.rva).collect();
        let starts: BTreeSet<_> = next.instructions().map(|l| l.rva).collect();
        ensure!(
            old.is_subset(&starts) && starts.is_subset(&p.starts) && p.detached.is_subset(&starts),
            "changed island partition"
        );
        let mut rejoined = BTreeSet::new();
        let mut incoming = BTreeMap::<u32, Vec<u32>>::new();
        for b in &next.blocks {
            if old.contains(&b.begin_rva) {
                rejoined.insert(b.begin_rva);
                continue;
            }
            for l in &b.instructions {
                let i = &l.instruction;
                ensure!(
                    !old.contains(&l.rva)
                        && match i.flow {
                            Flow::Call | Flow::Conditional | Flow::Jump =>
                                i.direct_target().is_some(),
                            Flow::Next => preserves_frame(i) || volcanica_core::cfg::region_step(i),
                            _ => false,
                        },
                    "unverified detached instruction"
                );
            }
            for edge in &b.edges {
                if edge.kind == EdgeKind::Call {
                    ensure!(edge.resolution != Resolution::Block, "local detached call");
                    continue;
                }
                ensure!(
                    edge.resolution == Resolution::Block,
                    "external detached exit"
                );
                let to = u32::try_from(edge.target_rva.context("missing detached destination")?)?;
                incoming.entry(to).or_default().push(b.begin_rva);
            }
        }
        // Require a path to a previously decoded instruction for every
        // new block. The joined depth verifier checks every edge as well.
        let mut pending = VecDeque::from_iter(rejoined.iter().copied());
        while let Some(pc) = pending.pop_front() {
            for from in incoming.remove(&pc).unwrap_or_default() {
                if rejoined.insert(from) {
                    pending.push_back(from);
                }
            }
        }
        ensure!(
            rejoined.len() == next.blocks.len(),
            "detached cycle without rejoin"
        );
        a.preserved_dispatch_bytes(&next, proofs)?;
        *graph = next;
        Ok(p.detached)
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/structural_regions.rs"]
mod tests;
