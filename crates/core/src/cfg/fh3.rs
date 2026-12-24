//! Fixed-width MSVC FH3 cleanup maps. Catch outlines require separate rebinding.
use super::*;
use crate::unwind::{Operation, UnwindInfo};
use anyhow::ensure;

const ADAPTER: [u8; 134] = [
    0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x10, 0x48, 0x89, 0x68, 0x18, 0x48, 0x89, 0x70, 0x20, 0x57,
    0x48, 0x83, 0xec, 0x40, 0x49, 0x8b, 0x59, 0x08, 0x49, 0x8b, 0xf9, 0x49, 0x8b, 0xf0, 0x48, 0x89,
    0x50, 0x08, 0x48, 0x8b, 0xe9, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x58, 0x60, 0x48, 0x8b,
    0x5d, 0x38, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x58, 0x68, 0xe8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8b, 0x4f, 0x38, 0x4c, 0x8b, 0xcf, 0x4c, 0x8b, 0xc6, 0x8b, 0x11, 0x48, 0x8b, 0xcd, 0x48,
    0x03, 0x50, 0x60, 0x33, 0xc0, 0x88, 0x44, 0x24, 0x38, 0x48, 0x89, 0x44, 0x24, 0x30, 0x89, 0x44,
    0x24, 0x28, 0x48, 0x89, 0x54, 0x24, 0x20, 0x48, 0x8d, 0x54, 0x24, 0x50, 0xe8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x8b, 0x5c, 0x24, 0x58, 0x48, 0x8b, 0x6c, 0x24, 0x60, 0x48, 0x8b, 0x74, 0x24, 0x68,
    0x48, 0x83, 0xc4, 0x40, 0x5f, 0xc3,
];

// The shorter adapter saves RSI instead of RBP and reloads the two
// context fields after calling the thread-state accessor.
const SHORT_ADAPTER: [u8; 125] = [
    0x48, 0x89, 0x5c, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18, 0x57, 0x48, 0x83, 0xec, 0x40, 0x49,
    0x8b, 0xd9, 0x48, 0x89, 0x54, 0x24, 0x50, 0x49, 0x8b, 0xf8, 0x48, 0x8b, 0xf1, 0xe8, 0x0, 0x0,
    0x0, 0x0, 0x48, 0x8b, 0x53, 0x8, 0x48, 0x89, 0x50, 0x60, 0xe8, 0x0, 0x0, 0x0, 0x0, 0x48, 0x8b,
    0x56, 0x38, 0x48, 0x89, 0x50, 0x68, 0xe8, 0x0, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x4b, 0x38, 0x4c,
    0x8b, 0xcb, 0x4c, 0x8b, 0xc7, 0x8b, 0x11, 0x48, 0x8b, 0xce, 0x48, 0x3, 0x50, 0x60, 0x33, 0xc0,
    0x89, 0x44, 0x24, 0x38, 0x48, 0x89, 0x44, 0x24, 0x30, 0x89, 0x44, 0x24, 0x28, 0x48, 0x89, 0x54,
    0x24, 0x20, 0x48, 0x8d, 0x54, 0x24, 0x50, 0xe8, 0x0, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x5c, 0x24,
    0x58, 0x48, 0x8b, 0x74, 0x24, 0x60, 0x48, 0x83, 0xc4, 0x40, 0x5f, 0xc3,
];

fn adapter_calls(pc: u32, code: &[u8]) -> Result<[u32; 4]> {
    let (template, ends): (&[u8], _) = match code.len() {
        134 => (&ADAPTER, [42, 55, 64, 113]),
        125 => (&SHORT_ADAPTER, [34, 47, 60, 109]),
        _ => anyhow::bail!("unknown FH3 handler extent"),
    };
    let mut bytes = [0; ADAPTER.len()];
    let normalized = &mut bytes[..code.len()];
    normalized.copy_from_slice(code);
    let mut calls = [0; 4];
    for (target, end) in calls.iter_mut().zip(ends) {
        *target = cookie::relative(pc, code, end)?;
        normalized[end - 4..end].fill(0);
    }
    // Both encodings zero the final boolean argument in its own ABI slot.
    if code.len() == SHORT_ADAPTER.len() && normalized[81] == 0x88 {
        normalized[81] = 0x89;
    }
    ensure!(normalized == template, "unknown FH3 adapter");
    Ok(calls)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/fh3_adapter.rs"]
mod tests;

pub struct CleanupMap {
    start: u32,
    prefix: Vec<u8>,
    info: [u8; 40],
    ips: Vec<u8>,
}
fn word(data: &[u8], index: usize) -> u32 {
    u32::from_le_bytes(data[index * 4..index * 4 + 4].try_into().unwrap())
}
impl CleanupMap {
    /// Offset of the reserved unwind-state slot in the established frame.
    pub fn unwind_slot(&self) -> u32 {
        word(&self.info, 7)
    }

    /// Only the descriptor and IP map move. Leave the action table and funclets mapped.
    pub fn relocate(&self, destination: u32, base: u32) -> Result<Vec<u8>> {
        let delta = destination
            .checked_sub(self.start)
            .context("invalid FH3 destination")?;
        let mut out = self.prefix.clone();
        let offset = out.len();
        let header = base
            .checked_add(u32::try_from(offset)?)
            .context("FH3 info overflow")?;
        let map = header.checked_add(40).context("FH3 map overflow")?;
        ensure!(
            map.checked_add(u32::try_from(self.ips.len())?)
                .is_some_and(|end| end <= i32::MAX as u32),
            "FH3 RVA overflow"
        );
        // A GS wrapper keeps its descriptor immediately after the FuncInfo RVA.
        let field = crate::unwind::trailer_offset(self.prefix[2]) + 4;
        out[field..field + 4].copy_from_slice(&header.to_le_bytes());
        out.extend(self.info);
        out[offset + 24..offset + 28].copy_from_slice(&map.to_le_bytes());
        for pair in self.ips.as_chunks::<8>().0 {
            let ip = word(pair, 0)
                .checked_add(delta)
                .context("FH3 PC overflow")?;
            out.extend(ip.to_le_bytes());
            out.extend(&pair[4..]);
        }
        Ok(out)
    }
}
impl Analyzer<'_> {
    fn fh3_import(&self, pc: u32) -> Result<()> {
        let pc = self.forwarding_end(pc)?;
        let code = self
            .pe
            .code(pc, pc.checked_add(6).context("thunk overflow")?)?;
        ensure!(code[..2] == [0xff, 0x25], "unknown FH3 thunk");
        let slot = cookie::relative(pc, code, 6)?;
        ensure!(
            self.imports()
                .get(&slot)
                .and_then(|s| s.split_once('!'))
                .is_some_and(|(dll, name)| name == "__CxxFrameHandler3"
                    && (dll.eq_ignore_ascii_case("VCRUNTIME140.dll")
                        || dll.eq_ignore_ascii_case("VCRUNTIME140_1.dll")
                        || dll.eq_ignore_ascii_case("MSVCR120.dll")
                        || dll.eq_ignore_ascii_case("MSVCR110.dll")
                        || dll.eq_ignore_ascii_case("MSVCR100.dll")
                        || dll.eq_ignore_ascii_case("MSVCR120_CLR0400.dll")
                        || dll.eq_ignore_ascii_case("msvcrt.dll"))),
            "unsupported FH3 import"
        );
        Ok(())
    }
    pub(super) fn fh3_personality(&self, h: u32, short_adapter: bool) -> Result<()> {
        self.fh3_import(h)
            .or_else(|_| self.local_fh3(h, short_adapter))
    }
    fn local_fh3(&self, h: u32, short_adapter: bool) -> Result<()> {
        let pc = self.forwarding_end(h)?;
        let entry = |addr: u32| {
            self.map
                .lookup(addr)
                .filter(|f| f.range.begin_rva == addr && f.unwind.is_some())
                .context("unverified FH3 function")
        };
        let end = entry(pc)?.range.end_rva;
        ensure!(
            short_adapter || end - pc == ADAPTER.len() as u32,
            "unknown FH3 handler extent"
        );
        let mut calls = adapter_calls(pc, self.pe.code(pc, end)?)?;
        for target in &mut calls {
            *target = self.forwarding_end(*target)?;
        }
        let [a, b, c, dispatch] = calls;
        ensure!(
            a == b && b == c && a != dispatch && !calls.contains(&pc),
            "unknown FH3 adapter"
        );
        entry(a)?;
        entry(dispatch)?;
        Ok(())
    }
    pub(super) fn fh3_cleanup(
        &self,
        row: RuntimeFunction,
        u: &UnwindInfo,
        record: &[u8],
        info: u32,
        expand: &mut EhExpansion<'_>,
    ) -> Result<(Graph, BTreeSet<u32>, SourceHandler)> {
        let mut ranges = vec![];
        let mut read = |pc: u32, len: usize| {
            let end = pc
                .checked_add(u32::try_from(len)?)
                .context("FH3 extent overflow")?;
            ensure!(
                pc != 0
                    && pc.is_multiple_of(4)
                    && ranges.iter().all(|&(lo, hi)| end <= lo || hi <= pc),
                "invalid FH3 table placement"
            );
            ranges.push((pc, end));
            self.pe.readonly_data(pc, len).context("invalid FH3 data")
        };
        read(row.unwind_rva, record.len())?;
        let data = read(info, 40)?;
        let [
            magic,
            n,
            actions,
            tries,
            handlers,
            count,
            ips,
            slot,
            types,
            flags,
        ] = std::array::from_fn(|i| word(data, i));
        ensure!(
            magic == 0x19930522
                && tries == 0
                && handlers == 0
                && types == 0
                && matches!(flags, 1 | 5),
            "unsupported FH3 descriptor"
        );
        ensure!(
            (1..=16384).contains(&n) && (1..=16384).contains(&count),
            "invalid FH3 table count"
        );
        ensure!(slot.is_multiple_of(8) && slot>=32 && u.codes.iter().any(|c| matches!(c.op,Operation::Allocate{bytes} if slot.checked_add(8).is_some_and(|v|v<=bytes))),"invalid FH3 unwind slot");
        for (i, pair) in read(actions, n as usize * 8)?
            .as_chunks::<8>()
            .0
            .iter()
            .enumerate()
        {
            let prev = word(pair, 0);
            let action = word(pair, 1);
            ensure!(
                prev == u32::MAX || prev < i as u32,
                "invalid FH3 predecessor"
            );
            if action != 0 {
                ensure!(
                    !(row.begin_rva..row.end_rva).contains(&action),
                    "local FH3 cleanup"
                );
                self.pe.code(
                    action,
                    action.checked_add(1).context("FH3 cleanup overflow")?,
                )?;
            }
        }
        let table = read(ips, count as usize * 8)?;
        let (g, resumes) = self.eh_walk(row, &BTreeSet::new(), expand)?;
        ensure!(g.issues.is_empty(), "invalid FH3 graph");
        // These are comparison thresholds, never control-flow roots. MSVC
        // can mark the open lower bound after an instruction start as PC+1.
        // Fixed-width emission preserves both forms without rounding.
        let bounds: BTreeSet<_> = g.instructions().map(|i| i.rva).collect();
        let mut states = BTreeMap::new();
        for pair in table.as_chunks::<8>().0 {
            let pc = word(pair, 0);
            let state = word(pair, 1);
            // A one-past-end sentinel can only close the active cleanup.
            let valid = if pc == row.end_rva {
                state == u32::MAX
            } else {
                pc < row.end_rva
                    && (bounds.contains(&pc)
                        || pc.checked_sub(1).is_some_and(|v| bounds.contains(&v)))
            };
            ensure!(
                states
                    .last_key_value()
                    .map_or(pc == row.begin_rva, |(&last, _)| pc > last)
                    && valid
                    && (state == u32::MAX || state < n),
                "invalid FH3 state boundary"
            );
            states.insert(pc, (state != u32::MAX).then_some(state));
        }
        let mut scopes = ScopeMap::default();
        scopes.contributions.insert(row.begin_rva, states);
        Ok((
            g,
            resumes,
            SourceHandler {
                scopes,
                handler_rva: u.handler_rva.context("missing FH3 handler")?,
                cookie: None,
                fh3: Some(CleanupMap {
                    start: row.begin_rva,
                    prefix: record.to_vec(),
                    info: data.try_into()?,
                    ips: table.to_vec(),
                }),
            },
        ))
    }
}
