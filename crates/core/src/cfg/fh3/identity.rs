//! Source identity for FH3 owners with a writable FuncInfo. The original
//! personality still consumes the original live data. Nothing from this
//! snapshot can certify a new IP, a continuation, or a copy of the tables.
use super::*;
mod leaders;
mod returned;

/// Bound to a single physical runtime row, including when the handler is
/// inherited. Use only with the complete source image at its original RVAs.
/// This evidence does not verify the contents or stability of live tables.
#[derive(Debug)]
pub struct Fh3SourceIdentity<'a> {
    row: RuntimeFunction,
    root: RuntimeFunction,
    info: u32,
    handler: u32,
    source: &'a [u8],
    leaders: BTreeSet<u32>,
}

impl Fh3SourceIdentity<'_> {
    pub fn row(&self) -> RuntimeFunction {
        self.row
    }
    pub fn root(&self) -> RuntimeFunction {
        self.root
    }
    pub fn info_rva(&self) -> u32 {
        self.info
    }
    pub fn handler_rva(&self) -> u32 {
        self.handler
    }
    pub fn source_bytes(&self) -> &[u8] {
        self.source
    }
    /// Extra decode starts used by fh3_source_graph, excluding the row
    /// entry. None are callable-entry or initialized-state certificates.
    /// Empty when requesting an identity without a graph.
    pub fn leaders(&self) -> &BTreeSet<u32> {
        &self.leaders
    }
    /// Whole-row equality only. The caller must also bind the image and base.
    pub fn check_bytes(&self, rva: u32, bytes: &[u8]) -> Result<()> {
        ensure!(
            rva == self.row.begin_rva && bytes == self.source,
            "FH3 source placement or bytes changed"
        );
        Ok(())
    }
}

impl Analyzer<'_> {
    pub(super) fn fixed_fh3_span(&self, pc: u32, n: usize, code: bool) -> Result<&[u8]> {
        let end = pc.checked_add(u32::try_from(n)?).context("FH3 extent")?;
        self.unpatched_fh3(pc, end)?;
        let span = pc.saturating_sub(7)..end;
        ensure!(
            self.imports.range(span.clone()).next().is_none()
                && self.delay_slots.range(span).next().is_none(),
            "FH3 import overlap"
        );
        if code {
            self.pe.rx_bytes(pc, end).context("expected RX FH3 source")
        } else {
            self.pe
                .readonly_data(pc, n)
                .context("mutable FH3 ownership data")
        }
    }

    // Verify the dispatch contract independently of the FuncInfo snapshot.
    fn source_fh3_handler(
        &self,
        row: RuntimeFunction,
        u: &UnwindInfo,
        at: usize,
    ) -> Result<(u32, u32)> {
        let h = u.handler_rva.context("missing FH3 handler")?;
        ensure!(
            u.exception_handler && u.termination_handler,
            "FH3 handler flags"
        );
        let wrapped = self.fh3_import(h, false).is_err();
        let n = if wrapped { 12 } else { 8 };
        let record = self.fixed_fh3_span(row.unwind_rva, at + n, false)?;
        let trailer = &record[at..];
        ensure!(word(trailer, 0) == h, "FH3 handler mismatch");
        let info = word(trailer, 1);
        ensure!(
            info.is_multiple_of(4)
                && self.pe.section_writable(info)
                && self
                    .map
                    .headers
                    .section(info)
                    .is_some_and(|s| !s.executable)
                && word(self.pe.read(info, 40)?, 0) == 0x19930522,
            "expected live FH3 descriptor"
        );
        let dispatch = if wrapped {
            let wrapper = self.forwarding_end(h)?;
            self.fixed_fh3_span(wrapper, 127, true)?;
            let (checker, dispatch) = self.gs_wrapper(wrapper)?;
            self.cookie_common_code(self.forwarding_end(checker)?, |pc, n| {
                self.fixed_fh3_span(pc, n as usize, true)
            })?;
            self.fh3_import(dispatch, true)?;
            let cookie = word(trailer, 2);
            ensure!(
                matches!(cookie & 7, 2 | 3)
                    && (u.frame_register.is_none() || cookie & 7 == 3)
                    && u64::from(cookie & !7) + 8 <= u.stack_bytes,
                "invalid FH3 GS slot"
            );
            dispatch
        } else {
            h
        };
        self.fixed_fh3_span(self.forwarding_end(dispatch)?, 6, true)?;
        Ok((h, info))
    }

    /// Establish exact ownership through the runtime directory and every
    /// immutable chain record. No pointer in writable data is followed.
    pub fn fh3_source_identity(&self, row: RuntimeFunction) -> Result<Fh3SourceIdentity<'_>> {
        // Permissions in Pe are indexed by section start. Even an empty
        // section must not share another section's permission key.
        ensure!(
            self.map
                .headers
                .sections
                .windows(2)
                .all(|s| s[0].rva < s[1].rva),
            "ambiguous FH3 section permissions"
        );
        let (pdata, size) = self.pe.directory(3)?.context("missing FH3 directory")?;
        ensure!(
            size as usize / 12 == self.map.functions.len(),
            "incomplete FH3 directory"
        );
        let table = self.fixed_fh3_span(pdata, size as usize, false)?;
        let mut current = row;
        let mut frame = None;
        for _ in 0..32 {
            let i = self
                .map
                .functions
                .binary_search_by_key(&current.begin_rva, |f| f.range.begin_rva)
                .ok()
                .context("missing FH3 runtime row")?;
            let f = &self.map.functions[i];
            ensure!(
                current == f.range && RuntimeFunction::read(&table[12 * i..]) == current,
                "FH3 runtime row mismatch"
            );
            let u = f.unwind.as_ref().context("missing FH3 unwind")?;
            let state = (u.frame_register, u.frame_offset);
            ensure!(
                u.version == 1
                    && matches!(u.frame_register, None | Some(5))
                    && frame.replace(state).is_none_or(|prior| prior == state),
                "incompatible FH3 chain frame"
            );
            let n = (current.end_rva - current.begin_rva) as usize;
            ensure!(n <= 15 * SURVEY_INSTRUCTIONS, "FH3 source extent budget");
            self.fixed_fh3_span(current.begin_rva, n, true)?;
            let at = crate::unwind::trailer_offset(self.pe.read(current.unwind_rva, 4)?[2]);
            if let Some(parent) = u.chain {
                let data = self.fixed_fh3_span(current.unwind_rva, at + 12, false)?;
                ensure!(
                    parent.end_rva <= current.begin_rva
                        && RuntimeFunction::read(&data[at..]) == parent,
                    "invalid FH3 parent"
                );
                current = parent;
                continue;
            }
            let (handler, info) = self.source_fh3_handler(current, u, at)?;
            return Ok(Fh3SourceIdentity {
                row,
                root: current,
                handler,
                info,
                source: self.pe.code(row.begin_rva, row.end_rva)?,
                leaders: BTreeSet::new(),
            });
        }
        anyhow::bail!("FH3 chain depth budget")
    }

    /// Ordinary flow only. Additional leaders come from inter-row transfers,
    /// canonical alignment, immutable jump tables or addresses returned by
    /// adjacent funclets, never live EH state.
    /// Consumers must reject unresolved decode issues and account for gaps.
    pub fn fh3_source_graph(&self, row: RuntimeFunction) -> Result<(Fh3SourceIdentity<'_>, Graph)> {
        self.source_graph_inner(row, true)
    }

    // A sibling can contain a direct edge reached only through a verified
    // table or entry. Inspect preceding contiguous members once, without
    // permitting the source of the witness to borrow sibling evidence.
    fn sibling_targets(&self, id: &Fh3SourceIdentity<'_>, gap: &Span) -> BTreeSet<u32> {
        let mut targets = BTreeSet::new();
        let mut next = id.row.begin_rva;
        for _ in 0..4 {
            if next <= id.root.begin_rva {
                break;
            }
            let Some(prev) = self.map.lookup(next - 1).map(|f| f.range) else {
                break;
            };
            if prev.end_rva != next || next - prev.begin_rva > 4096 {
                break;
            }
            let Ok((other, g)) = self.source_graph_inner(prev, false) else {
                break;
            };
            if other.root != id.root || other.info != id.info {
                break;
            }
            next = prev.begin_rva;
            if other.leaders.is_empty() || !g.issues.is_empty() || !g.unvisited.is_empty() {
                continue;
            }
            for edge in g.edges() {
                if matches!(edge.kind, EdgeKind::Jump | EdgeKind::Taken)
                    && edge.resolution == Resolution::UnvisitedTarget
                    && edge.target_owner_rva == Some(id.row.begin_rva)
                    && let Some(target) = edge.target_rva.and_then(|v| u32::try_from(v).ok())
                    && (gap.begin_rva..gap.end_rva).contains(&target)
                {
                    targets.insert(target);
                }
            }
        }
        targets
    }

    fn source_graph_inner(
        &self,
        row: RuntimeFunction,
        siblings: bool,
    ) -> Result<(Fh3SourceIdentity<'_>, Graph)> {
        let mut id = self.fh3_source_identity(row)?;
        let index = self.discovery()?;
        let mut roots = BTreeSet::new();
        for &pc in index.incoming.range(row.begin_rva..row.end_rva) {
            ensure!(roots.len() < SURVEY_INSTRUCTIONS, "FH3 root budget");
            roots.insert(pc);
        }
        let walk = |roots: &BTreeSet<u32>| {
            let mut g = Graph {
                range: row.into(),
                origin: Origin::Runtime,
                exception: None,
                blocks: vec![],
                issues: vec![],
                unvisited: vec![],
            };
            g.walk(
                id.source,
                &self.map,
                Some(index),
                roots,
                SURVEY_INSTRUCTIONS,
                x64::decode_slot,
            );
            g
        };
        let mut g = walk(&roots);
        let mut additional = BTreeSet::new();
        if !self.source_leaders(&g, &mut additional)? {
            additional.clear();
            if g.issues.is_empty()
                && let [gap] = g.unvisited.as_slice()
            {
                if self.returned_entry(&id, gap.begin_rva).is_some() {
                    additional.insert(gap.begin_rva);
                } else if siblings && id.row != id.root {
                    additional = self.sibling_targets(&id, gap);
                }
            }
        }
        if !additional.is_empty() {
            additional.extend(roots.iter().copied());
            ensure!(additional.len() <= SURVEY_INSTRUCTIONS, "FH3 root budget");
            let expanded = walk(&additional);
            // Reject speculative starts as a unit, including any hint into
            // the middle of another arm's newly decoded instruction.
            if expanded.issues.is_empty() && expanded.unvisited.is_empty() {
                roots = additional;
                g = expanded;
            }
        }
        self.classify_edges(&mut g, index);
        roots.remove(&row.begin_rva);
        id.leaders = roots;
        Ok((id, g))
    }
}
