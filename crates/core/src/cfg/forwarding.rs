//! Image-local evidence for direct rel32 jump stubs. Does not change
//! discovery, rewrite references or follow pointers through memory.
use super::*;
use anyhow::ensure;
use std::sync::RwLock;

#[derive(Default)]
pub(super) struct Index {
    fields: OnceLock<Option<BTreeMap<u32, u32>>>,
    symbols: OnceLock<BTreeSet<u32>>,
    ends: RwLock<BTreeMap<u32, Option<u32>>>,
}

fn walk(start: u32, mut step: impl FnMut(u32) -> Result<Option<u32>>) -> Result<u32> {
    let mut seen = BTreeSet::new();
    let mut pc = start;
    loop {
        ensure!(seen.insert(pc), "cyclic direct forwarding");
        let Some(next) = step(pc)? else { return Ok(pc) };
        ensure!(seen.len() <= 8, "direct forwarding depth");
        ensure!(
            seen.iter().all(|&s| s.abs_diff(next) >= 5),
            "overlapping direct stubs"
        );
        pc = next;
    }
}

impl Analyzer<'_> {
    pub(super) fn cached_loader_fields(&self) -> Option<&BTreeMap<u32, u32>> {
        self.forwarding
            .fields
            .get_or_init(|| self.loader_fields().ok())
            .as_ref()
    }

    /// The result is a location, not a certified entry. Callers must
    /// independently check the final handler, import or code boundary.
    pub fn forwarding_end(&self, start: u32) -> Result<u32> {
        let opcode = |pc: u32| -> Result<u8> {
            Ok(self.code_bytes(pc, pc.checked_add(1).context("stub overflow")?)?[0])
        };
        if opcode(start)? != 0xe9 {
            return Ok(start);
        }
        let cache = &self.forwarding;
        if let Some(&end) = cache.ends.read().expect("forwarding cache").get(&start) {
            return end.context("invalid direct forwarding");
        }
        let result = walk(start, |pc| {
            if opcode(pc)? != 0xe9 {
                return Ok(None);
            }
            let end = pc.checked_add(5).context("stub overflow")?;
            let bytes = self.code_bytes(pc, end)?;
            let index = self.discovery()?;
            let fields = self
                .cached_loader_fields()
                .context("unverified stub relocations")?;
            let symbols = cache
                .symbols
                .get_or_init(|| self.declared_function_entries());
            ensure!(
                // Discovery may have already delimited this exact five-byte
                // thunk. A larger or overlapping candidate is a conflict.
                (pc..end).all(|v| self.map.lookup(v).is_none()
                    && index.lookup(v).is_none_or(|c| c.range.begin_rva == pc
                        && c.range.end_rva == end
                        && c.reached.len() == 1
                        && c.reached[0].begin_rva == pc
                        && c.reached[0].end_rva == end))
                    && !self.referenced_span(pc + 1, end)?
                    && !index.gap_edge_in(pc + 1, end)
                    && symbols.range(pc + 1..end).next().is_none()
                    && index.candidates.range(pc + 1..end).next().is_none()
                    && !fields
                        .range(pc.saturating_sub(7)..end)
                        .any(|(&r, &w)| r.saturating_add(w) > pc),
                "conflicting direct stub"
            );
            Ok(Some(
                end.checked_add_signed(i32::from_le_bytes(bytes[1..].try_into()?))
                    .context("stub target overflow")?,
            ))
        });
        let mut guard = cache.ends.write().expect("forwarding cache");
        if guard.len() < 262144 {
            guard.insert(start, result.as_ref().ok().copied());
        }
        result
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_forwarding.rs"]
mod tests;
