//! A placement map for one verified function split across runtime rows.
//! All analysis stays in source RVAs. Only the final slot encoder and
//! runtime metadata builder use offsets into this compact destination.
use super::*;
use std::{borrow::Cow, ops::Range};

#[derive(Default, Debug)]
pub(super) struct Packing {
    rows: Vec<(RuntimeFunction, u32)>,
    pub(super) fill: u32,
}

impl Packing {
    pub(super) fn needed(rows: &[RuntimeFunction]) -> bool {
        rows.windows(2).any(|p| p[0].end_rva != p[1].begin_rva)
    }

    pub(super) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn member(&self, pc: u32) -> Option<(RuntimeFunction, u32)> {
        let n = self.rows.partition_point(|(r, _)| r.end_rva <= pc);
        self.rows.get(n).copied().filter(|(r, _)| r.begin_rva <= pc)
    }

    pub(super) fn prepare<'d>(
        a: &Analyzer<'d>,
        g: &Graph,
        rows: &[RuntimeFunction],
    ) -> Result<(Self, Cow<'d, [u8]>)> {
        let start = g.range.begin_rva;
        if !Self::needed(rows) {
            return Ok((
                Self::default(),
                Cow::Borrowed(a.code_bytes(start, g.range.end_rva)?),
            ));
        }
        ensure!(
            rows[0].begin_rva == start && rows.last().unwrap().end_rva == g.range.end_rva,
            "split extent"
        );
        let mut packed = Self::default();
        let mut bytes = Vec::new();
        let mut last = start;
        for &row in rows {
            ensure!(
                last <= row.begin_rva && row.begin_rva < row.end_rva,
                "invalid split order"
            );
            // Preserve each instruction's alignment without copying even
            // a single byte from an unrelated function or data section.
            let pad = (row.begin_rva - last) % 16;
            packed.fill += pad;
            bytes.resize(bytes.len() + pad as usize, 0xcc);
            packed.rows.push((row, u32::try_from(bytes.len())?));
            bytes.extend_from_slice(a.code_bytes(row.begin_rva, row.end_rva)?);
            last = row.end_rva;
        }
        // The decoder must account for every owned interval exactly once.
        // A hole between rows is never a padding certificate.
        for (lo, hi) in g
            .blocks
            .iter()
            .map(|b| (b.begin_rva, b.end_rva))
            .chain(g.unvisited.iter().map(|s| (s.begin_rva, s.end_rva)))
        {
            ensure!(
                lo < hi && packed.member(lo).is_some_and(|(r, _)| hi <= r.end_rva),
                "split interval crosses owner"
            );
        }
        for e in g.edges() {
            if matches!(e.kind, EdgeKind::Continuation | EdgeKind::Fallthrough) {
                let t = u32::try_from(e.target_rva.context("missing sequential PC")?)?;
                ensure!(
                    e.resolution == Resolution::Block
                        && packed.member(t).is_some()
                        && packed
                            .member(t.checked_sub(1).context("bad sequential PC")?)
                            .is_some(),
                    "split fallthrough"
                );
            }
        }
        Ok((packed, Cow::Owned(bytes)))
    }

    pub(super) fn translate_span(&self, base: u32, span: Range<usize>) -> Result<Range<usize>> {
        let pc = base
            .checked_add(u32::try_from(span.start)?)
            .context("invalid unwind offset")?;
        let (r, off) = self.member(pc).context("unowned unwind span")?;
        ensure!(
            span.start <= span.end && span.len() <= (r.end_rva - pc) as usize,
            "split unwind extent"
        );
        let start = (off + (pc - r.begin_rva)) as usize;
        Ok(start..start + span.len())
    }
}

impl StructuralIr<'_> {
    pub(super) fn owns_pc(&self, pc: u32) -> bool {
        if self.packing.is_empty() {
            (self.graph.range.begin_rva..self.graph.range.end_rva).contains(&pc)
        } else {
            self.packing.member(pc).is_some()
        }
    }

    pub(crate) fn placement_offset(&self, pc: u32) -> Result<u32> {
        if self.packing.is_empty() {
            return pc
                .checked_sub(self.graph.range.begin_rva)
                .context("invalid slot offset");
        }
        let (row, offset) = self.packing.member(pc).context("unowned split slot")?;
        Ok(offset + (pc - row.begin_rva))
    }
}
