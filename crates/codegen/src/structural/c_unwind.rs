use super::*;
use volcanica_core::cfg::CUnwindGroup;

impl<'data> Image<'_, 'data> {
    pub(crate) fn c_unwind_layout(
        &self,
        entry: u32,
    ) -> Result<(StructuralIr<'data>, CUnwindGroup)> {
        let a = self.analyzer;
        let g = a.survey_graph(entry)?;
        ensure!(
            g.range.begin_rva == entry && !self.findings.contains(&entry) && g.issues.is_empty(),
            "invalid C owner"
        );
        let static_table = || {
            self.handlers.static_c_table(&g, |pc, end| {
                !self.findings.contains(&pc)
                    && !self
                        .fields
                        .range(pc.saturating_sub(7)..end)
                        .any(|(&r, &w)| r + w > pc)
            })
        };
        let (table, scopes) = match self.handlers.table(&g) {
            Ok(Some(t)) => (t, None),
            _ => {
                let (scopes, t) = static_table()?;
                (t, Some(scopes))
            }
        };
        let mut roots: BTreeSet<_> = table
            .ranges
            .iter()
            .filter_map(|s| s.landing_offset)
            .map(|p| entry + p)
            .collect();
        let walk = |roots: &BTreeSet<u32>,
                    scopes: Option<Vec<volcanica_core::cfg::Scope>>|
         -> Result<Graph> {
            let mut next = a.survey_with_roots(entry, roots)?;
            ensure!(
                next.issues.is_empty()
                    && next.range.end_rva == g.range.end_rva
                    && roots
                        .iter()
                        .all(|r| next.blocks.binary_search_by_key(r, |b| b.begin_rva).is_ok()),
                "invalid C continuation"
            );
            if let Some(scopes) = scopes {
                let h = next
                    .exception
                    .as_mut()
                    .and_then(|e| e.handler.as_mut())
                    .context("missing C scopes")?;
                h.scopes = Some(scopes);
            }
            Ok(next)
        };
        let supplied = scopes.is_some();
        let first = walk(&roots, scopes)?;
        let group = table.c_unwind_group(a, &first)?;
        ensure!(
            group.actions.keys().all(|pc| !self.findings.contains(pc)),
            "invalid C action metadata"
        );
        let disconnected: BTreeSet<_> = group.targets().collect();
        roots.extend(&disconnected);
        // No new root may split a decoded instruction or discard an earlier edge.
        let graph = walk(
            &roots,
            if supplied {
                Some(static_table()?.0)
            } else {
                None
            },
        )?;
        let decoded: BTreeMap<_, _> = graph
            .instructions()
            .map(|l| (l.rva, &l.instruction))
            .collect();
        ensure!(
            first
                .instructions()
                .all(|l| decoded.get(&l.rva) == Some(&&l.instruction)),
            "changed owner instruction"
        );
        ensure!(
            graph.unvisited.is_empty() && table.c_unwind_group(a, &graph)? == group,
            "incomplete C continuation walk"
        );
        let exception_table = Some(table);
        Self::verify_intervals(&graph, &exception_table)?;
        let mut layout = self.finish_checked(
            entry,
            Walk {
                graph,
                exception_table,
                roots,
                disconnected,
                protected_calls: Default::default(),
                table_roots: Default::default(),
                open_tables: Default::default(),
                bounded_sites: Default::default(),
                dispatch_proofs: Default::default(),
            },
            true,
        )?;
        layout.local_unwind = group.resumes.clone();
        Ok((layout, group))
    }
}
