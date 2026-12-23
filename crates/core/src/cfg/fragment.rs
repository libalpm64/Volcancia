//! Evidence-local fragments for static hypotheses. Decode only from the
//! requested entry. Never add this entry to discovery or the ordinary CFG.
use super::*;
use anyhow::{bail, ensure};

impl Analyzer<'_> {
    pub fn fragment(&self, start: u32) -> Result<Graph> {
        let index = self.discovery()?;
        let map = self.map();
        let section = map.headers.section(start).context("outside sections")?;
        ensure!(section.executable, "non-executable section");
        let backing = section
            .rva
            .checked_add(section.size().min(section.file_size))
            .context("section overflow")?;
        let (origin, bound) = if let Some(f) = map.lookup(start) {
            ensure!(f.range.begin_rva == start, "inside recorded function");
            ensure!(
                !map.findings.iter().any(|v| v.function_rva == Some(start)),
                "recorded function has findings"
            );
            (Origin::Runtime, f.range.end_rva)
        } else {
            let gap = map
                .gaps
                .get(map.gaps.partition_point(|s| s.end_rva <= start))
                .filter(|s| s.begin_rva <= start)
                .context("outside code gaps")?;
            if let Some(c) = index.lookup(start) {
                ensure!(c.range.begin_rva == start, "inside inferred function");
                (c.origin, c.range.end_rva)
            } else {
                (Origin::LeafCandidate, gap.end_rva)
            }
        };
        let end = bound.min(backing).min(start.saturating_add(256));
        let data = self.pe.code(start, end)?;
        let mut cursor = start;
        for _ in 0..32 {
            let inst = x64::decode_typed(&data[(cursor - start) as usize..], cursor)?;
            cursor = cursor
                .checked_add(inst.len.into())
                .context("RVA overflow")?;
            ensure!(cursor <= end, "crosses fragment bound");
            match inst.flow {
                Flow::Next => continue,
                Flow::Return | Flow::Jump => {}
                _ => bail!("nonlinear or stopped fragment"),
            }
            // Fail closed if another candidate would be swallowed by the
            // speculative decoding, including the middle of an instruction.
            ensure!(
                index.candidates.range(start + 1..cursor).next().is_none()
                    && index.rejected.range(start + 1..cursor).next().is_none()
                    && index.incoming.range(start + 1..cursor).next().is_none(),
                "conflicting entry"
            );
            let graph = self.walk_range(
                CodeRange {
                    begin_rva: start,
                    end_rva: cursor,
                    unwind_rva: None,
                },
                origin,
                None,
            );
            ensure!(
                graph.issues.is_empty() && graph.blocks.len() == 1 && graph.unvisited.is_empty(),
                "incomplete fragment"
            );
            return Ok(graph);
        }
        bail!("fragment instruction limit")
    }
}
