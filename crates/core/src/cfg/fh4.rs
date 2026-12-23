//! Source-pinned FH4 metadata. Each contribution owns a separate IP map.
//! Catch handlers are external unwind entries, never ordinary call edges.
use super::*;
use anyhow::ensure;

#[derive(Debug, Serialize)]
pub struct Catch {
    pub adjectives: u32,
    pub type_rva: Option<u32>,
    pub object_offset: Option<u32>,
    pub funclet: u32,
    pub continuations: Vec<u32>,
    pub from_funclet_return: bool,
}

#[derive(Debug, Serialize)]
pub struct TryRegion {
    pub first: u32,
    pub last: u32,
    pub catch_last: u32,
    pub handlers: Vec<Catch>,
}

#[derive(Debug, Default, Serialize)]
pub struct ScopeMap {
    pub regions: Vec<TryRegion>,
    pub contributions: BTreeMap<u32, BTreeMap<u32, Option<u32>>>,
    pub continuations: BTreeSet<u32>,
}

struct Reader<'a, 'b> {
    pe: &'a Pe<'b>,
    at: u32,
}
impl<'a, 'b> Reader<'a, 'b> {
    fn take(&mut self, n: usize) -> Result<&'b [u8]> {
        let start = self.at;
        self.at = start
            .checked_add(u32::try_from(n)?)
            .context("FH4 offset overflow")?;
        self.pe
            .readonly_data(start, n)
            .context("invalid FH4 metadata")
    }
    fn word(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into()?))
    }
    fn packed(&mut self) -> Result<u32> {
        let b = self
            .pe
            .readonly_data(self.at, 1)
            .context("missing FH4 integer")?[0];
        Ok(cookie::unpack(self.take(1 + b.trailing_ones().min(4) as usize)?)?.0)
    }
    fn count(&mut self, budget: &mut u32) -> Result<u32> {
        let n = self.packed()?;
        ensure!(n > 0, "empty FH4 map");
        *budget = budget.checked_sub(n).context("FH4 map budget")?;
        Ok(n)
    }
}

fn continuation_count(flags: u8) -> Result<usize> {
    ensure!(flags < 0x30, "reserved FH4 catch flags");
    Ok((flags >> 4) as usize)
}

fn interval(low: u32, high: u32, last: u32, states: u32) -> Result<()> {
    ensure!(
        low <= high && high < last && last < states,
        "invalid FH4 try interval"
    );
    Ok(())
}

impl Analyzer<'_> {
    fn fh4_reader(&self, at: u32) -> Reader<'_, '_> {
        Reader { pe: &self.pe, at }
    }
    /// A zero continuation count delegates the address to the funclet.
    /// Require every normal exit to produce a constant RIP-relative address
    /// in RAX in the same block. No execution or pointer dereference.
    fn catch_returns(&self, entry: u32) -> Result<Vec<u32>> {
        use x64::Operand::*;
        let g = self.at(entry)?;
        ensure!(
            g.range.begin_rva == entry && g.issues.is_empty() && g.instructions().count() <= 4096,
            "invalid catch body"
        );
        let mut out = BTreeSet::new();
        for b in &g.blocks {
            ensure!(
                b.edges
                    .iter()
                    .all(|e| e.kind == EdgeKind::Call || e.resolution == Resolution::Block),
                "unknown catch successor"
            );
            let (end, body) = b.instructions.split_last().context("empty catch block")?;
            if end.instruction.flow != Flow::Return {
                continue;
            }
            ensure!(
                end.instruction.mnemonic == "ret"
                    && end.instruction.modifier.is_none()
                    && end.instruction.operands.is_empty(),
                "unknown catch return"
            );
            let mut result = None;
            for l in body.iter().rev() {
                let i = &l.instruction;
                ensure!(
                    i.modifier.is_none() && i.flow == Flow::Next,
                    "modified catch epilogue"
                );
                match (i.mnemonic, i.operands.as_slice()) {
                    (
                        "pop",
                        [
                            Register {
                                name: "rbp" | "rbx" | "rsi" | "rdi" | "r12" | "r13" | "r14" | "r15",
                                bits: 64,
                            },
                        ],
                    )
                    | (
                        "add",
                        [
                            Register {
                                name: "rsp",
                                bits: 64,
                            },
                            Immediate { .. },
                        ],
                    )
                    | ("nop", _) => continue,
                    (
                        "lea",
                        [
                            Register {
                                name: "rax",
                                bits: 64,
                            },
                            Memory {
                                base: Some("rip"),
                                index: None,
                                segment: None,
                                address_bits: 64,
                                displacement,
                                ..
                            },
                        ],
                    ) => {
                        result = l
                            .rva
                            .checked_add(u32::from(i.len))
                            .and_then(|v| v.checked_add_signed(*displacement));
                    }
                    _ => {}
                }
                break;
            }
            out.insert(result.context("runtime catch continuation")?);
        }
        ensure!(
            !out.is_empty() && out.len() <= 2,
            "runtime catch continuation"
        );
        Ok(out.into_iter().collect())
    }

    fn read_tries(
        &self,
        at: u32,
        states: u32,
        row: RuntimeFunction,
        frame: u64,
        relocating: bool,
    ) -> Result<Vec<TryRegion>> {
        let mut r = self.fh4_reader(at);
        let mut budget = 65536;
        let mut regions = Vec::new();
        for _ in 0..r.count(&mut budget)? {
            let first = r.packed()?;
            let last = r.packed()?;
            let catch_last = r.packed()?;
            interval(first, last, catch_last, states)?;
            let mut h = self.fh4_reader(r.word()?);
            let mut handlers = Vec::new();
            for _ in 0..h.count(&mut budget)? {
                let flags = h.take(1)?[0];
                let count = continuation_count(flags)?;
                // A returned address or an image-relative continuation would
                // resume the original owner. Only indexed local offsets move.
                ensure!(
                    !relocating || (count > 0 && flags & 8 == 0),
                    "FH4 catch needs continuation rebinding"
                );
                let adjectives = if flags & 1 != 0 { h.packed()? } else { 0 };
                let type_rva = if flags & 2 != 0 {
                    let ty = h.word()?;
                    // TypeDescriptor may reside in writable data.
                    ensure!(
                        ty != 0 && self.pe.read(ty, 17)?[16] != 0,
                        "invalid catch type"
                    );
                    Some(ty)
                } else {
                    None
                };
                let object_offset = if flags & 4 != 0 {
                    let slot = h.packed()?;
                    ensure!(u64::from(slot) < frame, "catch object outside frame");
                    Some(slot)
                } else {
                    None
                };
                let funclet = h.word()?;
                let f = self.map.lookup(funclet).context("missing catch funclet")?;
                ensure!(
                    f.range.begin_rva == funclet
                        && funclet != row.begin_rva
                        && f.unwind
                            .as_ref()
                            .is_some_and(|u| u.version == 1 && u.chain.is_none()),
                    "invalid catch entry"
                );
                self.pe.code(funclet, f.range.end_rva)?;
                let mut continuations = if count == 0 {
                    self.catch_returns(funclet)?
                } else {
                    Vec::new()
                };
                for _ in 0..count {
                    let pc = if flags & 8 != 0 {
                        h.word()?
                    } else {
                        row.begin_rva
                            .checked_add(h.packed()?)
                            .context("catch continuation overflow")?
                    };
                    continuations.push(pc);
                }
                handlers.push(Catch {
                    adjectives,
                    type_rva,
                    object_offset,
                    funclet,
                    continuations,
                    from_funclet_return: count == 0,
                });
            }
            regions.push(TryRegion {
                first,
                last,
                catch_last,
                handlers,
            });
        }
        Ok(regions)
    }

    pub(super) fn fh4_scopes(
        &self,
        row: RuntimeFunction,
        info: u32,
        relocating: bool,
        expand: &mut EhExpansion<'_>,
    ) -> Result<(Graph, BTreeSet<u32>, ScopeMap)> {
        let mut r = self.fh4_reader(info);
        let bits = r.take(1)?[0];
        ensure!(
            bits & 0x81 == 0,
            "unsupported FH4 catch owner or reserved bit"
        );
        // Separated tables key contributions by absolute RVA. Catch records
        // are checked independently when their continuations are read.
        ensure!(!relocating || bits & 2 == 0, "FH4 needs grouped placement");
        if bits & 4 != 0 {
            r.packed()?;
        }
        let unwind = (bits & 8 != 0).then(|| r.word()).transpose()?;
        let tries = (bits & 16 != 0).then(|| r.word()).transpose()?;
        let ip = r.word()?;
        let mut budget = 65536;
        let mut states = 0;
        if let Some(at) = unwind {
            let mut actions = self.fh4_reader(at);
            let mut seen = BTreeSet::from([at]);
            states = actions.count(&mut budget)?;
            for _ in 0..states {
                let pc = actions.at;
                let tag = actions.packed()?;
                ensure!(
                    pc.checked_sub(tag >> 2).is_some_and(|v| seen.contains(&v)),
                    "invalid FH4 predecessor"
                );
                seen.insert(pc);
                if tag & 3 != 0 {
                    let a = actions.word()?;
                    ensure!(
                        !relocating || !(row.begin_rva..row.end_rva).contains(&a),
                        "FH4 local cleanup needs rebinding"
                    );
                    self.pe
                        .code(a, a.checked_add(1).context("cleanup overflow")?)?;
                    if tag & 3 != 3 {
                        actions.packed()?;
                    }
                }
            }
        }
        let owner = self
            .map
            .lookup(row.begin_rva)
            .and_then(|f| f.unwind.as_ref())
            .context("missing FH4 owner")?;
        let mut scopes = ScopeMap::default();
        if let Some(at) = tries {
            scopes.regions = self.read_tries(at, states, row, owner.stack_bytes, relocating)?;
        }
        let mut pieces = BTreeMap::new();
        if bits & 2 == 0 {
            pieces.insert(row.begin_rva, ip);
        } else {
            let mut sep = self.fh4_reader(ip);
            let mut remaining = 128;
            for _ in 0..sep.count(&mut remaining)? {
                ensure!(
                    pieces.insert(sep.word()?, sep.word()?).is_none(),
                    "duplicate FH4 contribution"
                );
            }
            ensure!(
                pieces.contains_key(&row.begin_rva),
                "missing FH4 contribution"
            );
        }
        let mut roots: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
        for pc in scopes
            .regions
            .iter()
            .flat_map(|t| &t.handlers)
            .flat_map(|h| &h.continuations)
        {
            let f = self
                .map
                .lookup(*pc)
                .context("catch continuation outside inventory")?;
            let u = f
                .unwind
                .as_ref()
                .context("missing catch continuation unwind")?;
            ensure!(
                pieces.contains_key(&f.range.begin_rva)
                    && *pc > f.range.begin_rva
                    && *pc - f.range.begin_rva >= u32::from(u.prologue_size)
                    && *pc < f.range.end_rva,
                "invalid catch continuation"
            );
            roots.entry(f.range.begin_rva).or_default().insert(*pc);
        }
        let mut output = None;
        let mut work = 2 * SURVEY_INSTRUCTIONS;
        for (start, map) in pieces {
            let f = self.map.lookup(start).context("unknown FH4 contribution")?;
            let u = f.unwind.as_ref().context("missing contribution unwind")?;
            ensure!(
                f.range.begin_rva == start
                    && u.handler_rva == owner.handler_rva
                    && u.termination_handler
                    && u.chain.is_none(),
                "foreign FH4 contribution"
            );
            if start != row.begin_rva {
                let at = f.range.unwind_rva;
                let trailer = crate::unwind::trailer_offset(self.pe.read(at, 4)?[2]);
                let data = self
                    .pe
                    .readonly_data(at, trailer + 8)
                    .context("missing contribution descriptor")?;
                ensure!(
                    data[trailer + 4..] == info.to_le_bytes(),
                    "different FH4 owner"
                );
            }
            let entries = roots.remove(&start).unwrap_or_default();
            let (g, resumes) = if start == row.begin_rva {
                self.eh_walk(f.range, &entries, expand)?
            } else {
                self.runtime_walk(&[f.range], true, &entries)?
            };
            // A map may end a state at the first byte after a terminal
            // instruction. The gap verifier still checks all padding.
            let boundaries: BTreeSet<_> = g
                .instructions()
                .map(|l| l.rva)
                .chain(g.blocks.iter().map(|b| b.end_rva))
                .chain([f.range.end_rva])
                .collect();
            work = work
                .checked_sub(boundaries.len())
                .context("FH4 graph budget")?;
            ensure!(
                g.issues.is_empty()
                    && entries
                        .iter()
                        .all(|pc| g.blocks.binary_search_by_key(pc, |b| b.begin_rva).is_ok()),
                "invalid FH4 instruction boundary"
            );
            let mut ips = self.fh4_reader(map);
            let ips = cookie::verify_ips(start, &boundaries, states, || ips.packed())?;
            scopes.contributions.insert(start, ips);
            if start == row.begin_rva {
                scopes.continuations = entries;
                output = Some((g, resumes));
            }
        }
        let (g, resumes) = output.context("missing primary graph")?;
        Ok((g, resumes, scopes))
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_fh4.rs"]
mod tests;
