//! Source-pinned FH4 metadata. Each contribution owns a separate IP map.
//! Catch handlers are external unwind entries, never ordinary call edges.
use super::*;
use anyhow::ensure;
mod rethrow;
mod stationary;

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Catch {
    pub adjectives: u32,
    pub type_rva: Option<u32>,
    pub object_offset: Option<u32>,
    pub funclet: u32,
    pub continuations: Vec<u32>,
    pub from_funclet_return: bool,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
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

fn ip_boundaries(g: &Graph) -> BTreeSet<u32> {
    g.instructions()
        .map(|l| l.rva)
        .chain(g.blocks.iter().map(|b| b.end_rva))
        .chain([g.range.end_rva])
        .collect()
}

// Only ordinary, unsplit FH4 owners with an unwind map, optionally
// followed by a try map. The remaining flags do not add descriptor fields.
fn terminal_header(bits: u8) -> bool {
    matches!(bits & !0x10, 0x08 | 0x28 | 0x68)
}

fn same_roots(g: &Graph, scopes: &ScopeMap, regions: &[TryRegion], prologue: u8) -> bool {
    if scopes.regions != regions {
        return false;
    }
    let roots: BTreeSet<_> = regions
        .iter()
        .flat_map(|t| &t.handlers)
        .flat_map(|h| h.continuations.iter().copied())
        .collect();
    roots == scopes.continuations
        && roots.iter().all(|&pc| {
            pc > g.range.begin_rva
                && pc < g.range.end_rva
                && pc - g.range.begin_rva >= u32::from(prologue)
                && g.blocks.binary_search_by_key(&pc, |b| b.begin_rva).is_ok()
        })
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
    pub(super) fn catch_returns(entry: u32, g: &Graph) -> Result<Vec<u32>> {
        use x64::Operand::*;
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

    // A one-byte empty IP map may be shared by many descriptors. It
    // cannot borrow a zero inside another field of this owner or be
    // changed by the loader. Keep the regular map reader independent.
    fn check_empty_map_extent(&self, empty: Option<u32>, start: u32, end: u32) -> Result<()> {
        if let Some(pc) = empty {
            ensure!(!(start..end).contains(&pc), "overlapping empty FH4 map");
            self.unpatched_fh3(start, end)?;
        }
        Ok(())
    }

    fn read_tries(
        &self,
        at: u32,
        states: u32,
        row: RuntimeFunction,
        frame: u64,
        usage: cookie::EhUse,
        empty: Option<u32>,
    ) -> Result<Vec<TryRegion>> {
        let mut r = self.fh4_reader(at);
        let mut budget = 65536;
        let relocating = usage != cookie::EhUse::Source;
        let mut remaining = 4096usize;
        let mut regions = Vec::new();
        for _ in 0..r.count(&mut budget)? {
            let first = r.packed()?;
            let last = r.packed()?;
            let catch_last = r.packed()?;
            interval(first, last, catch_last, states)?;
            let handlers_at = r.word()?;
            let mut h = self.fh4_reader(handlers_at);
            let mut handlers = Vec::new();
            for _ in 0..h.count(&mut budget)? {
                let flags = h.take(1)?[0];
                let count = continuation_count(flags)?;
                // A returned address or an image-relative continuation would
                // resume the original owner. Only indexed local offsets move. A
                // catch with no continuation must prove a terminal rethrow.
                let stationary = usage == cookie::EhUse::Stationary;
                // Stationary catches with no index must end in a verified throw.
                let terminal = count == 0
                    && ((usage == cookie::EhUse::Placement && matches!(flags, 1 | 7))
                        || stationary);
                ensure!(
                    !relocating || terminal || (count > 0 && flags & 8 == 0),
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
                if terminal && !stationary {
                    ensure!(
                        (flags == 1 && adjectives == 0x40)
                            || (flags == 7 && adjectives == 8 && object_offset.is_some()),
                        "FH4 catch needs continuation rebinding"
                    );
                    remaining = remaining
                        .checked_sub((f.range.end_rva - f.range.begin_rva) as usize)
                        .context("FH4 rethrow budget")?;
                    self.fh4_rethrow(row, f.range, object_offset)
                        .context("FH4 catch needs continuation rebinding")?;
                }
                let mut continuations = if count == 0 && !terminal {
                    Self::catch_returns(funclet, &self.at(funclet)?)?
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
                    from_funclet_return: count == 0 && !terminal,
                });
            }
            if handlers.iter().any(|c| {
                c.object_offset.is_some() && c.continuations.is_empty() && !c.from_funclet_return
            }) {
                self.unpatched_fh3(handlers_at, h.at)?;
            }
            if usage == cookie::EhUse::Stationary {
                self.unpatched_fh3(handlers_at, h.at)?;
            }
            self.check_empty_map_extent(empty, handlers_at, h.at)?;
            regions.push(TryRegion {
                first,
                last,
                catch_last,
                handlers,
            });
        }
        if usage == cookie::EhUse::Stationary {
            self.unpatched_fh3(at, r.at)?;
        }
        self.check_empty_map_extent(empty, at, r.at)?;
        Ok(regions)
    }

    // Recheck the public scope map against the owner's immutable descriptor.
    // Only function-relative continuations can move with the table.
    pub(super) fn fh4_terminal_table(
        &self,
        g: &Graph,
        handler: &SourceHandler,
    ) -> Option<(u32, bounds::Proof)> {
        let start = g.range.begin_rva;
        let scopes = &handler.scopes;
        let expected = scopes.contributions.get(&start)?;
        let (&pc, Some(0)) = expected.last_key_value()? else {
            return None;
        };
        let gap = g.unvisited.last()?;
        if pc <= gap.begin_rva || pc >= gap.end_rva || scopes.contributions.len() != 1 {
            return None;
        }
        let f = self.map.lookup(start)?;
        let u = f.unwind.as_ref()?;
        let at = f.range.unwind_rva;
        if f.range.begin_rva != start
            || f.range.end_rva != g.range.end_rva
            || Some(at) != g.range.unwind_rva
            || u.version != 1
            || u.chain.is_some()
            || !u.termination_handler
            || u.handler_rva != Some(handler.handler_rva)
        {
            return None;
        }
        let trail = crate::unwind::trailer_offset(self.pe.readonly_data(at, 4)?[2]);
        let data = self.pe.readonly_data(at, trail + 8)?;
        let info = u32::from_le_bytes(data[trail + 4..].try_into().ok()?);
        let mut desc = self.fh4_reader(info);
        let bits = desc.take(1).ok()?[0];
        if !terminal_header(bits) {
            return None;
        }
        let states = self.fh4_reader(desc.word().ok()?).packed().ok()?;
        let regions = if bits & 0x10 != 0 {
            self.read_tries(
                desc.word().ok()?,
                states,
                f.range,
                u.stack_bytes,
                cookie::EhUse::Placement,
                None,
            )
            .ok()?
        } else {
            Vec::new()
        };
        if !same_roots(g, scopes, &regions, u.prologue_size) {
            return None;
        }
        let mut ips = self.fh4_reader(desc.word().ok()?);
        let bounds = ip_boundaries(g);
        let actual =
            cookie::verify_ips(start, &bounds, states, || ips.packed(), |last| last == pc).ok()?;
        if &actual != expected {
            return None;
        }
        self.cleanup_terminal_table(g, pc, &scopes.continuations)
    }

    pub(super) fn fh4_scopes(
        &self,
        row: RuntimeFunction,
        info: u32,
        record_len: usize,
        usage: cookie::EhUse,
        expand: &mut EhExpansion<'_>,
    ) -> Result<(Graph, BTreeSet<u32>, ScopeMap)> {
        let relocating = usage != cookie::EhUse::Source;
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
        if usage == cookie::EhUse::Stationary {
            ensure!(bits == 0x38, "unsupported stationary FH4 header");
            self.unpatched_fh3(info, r.at)?;
            self.unpatched_fh3(
                row.unwind_rva,
                row.unwind_rva
                    .checked_add(u32::try_from(record_len)?)
                    .context("owner record overflow")?,
            )?;
        }
        // Unsplit synchronous owners can have a canonical zero count.
        // Placement preserves the original descriptor and all relative
        // offsets. An empty contribution supplies no state or entry point
        // and cannot be used as a caller footprint.
        let empty = (usage == cookie::EhUse::Placement
            && matches!(bits, 0x28 | 0x38 | 0x60 | 0x68 | 0x78)
            && ip != 0
            && self.pe.readonly_data(ip, 1) == Some(&[0][..]))
        .then_some(ip);
        if empty.is_some() {
            let at = row.unwind_rva;
            let size = record_len;
            self.check_empty_map_extent(
                empty,
                at,
                at.checked_add(u32::try_from(size)?)
                    .context("FH4 unwind overflow")?,
            )?;
            self.check_empty_map_extent(empty, info, r.at)?;
            self.unpatched_fh3(ip, ip.checked_add(1).context("FH4 IP overflow")?)?;
        }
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
                    ensure!(
                        usage != cookie::EhUse::Stationary || tag & 3 != 3,
                        "unverified stationary cleanup"
                    );
                    if tag & 3 != 3 {
                        let offset = actions.packed()?;
                        if usage == cookie::EhUse::Stationary {
                            ensure!(
                                tag & 3 == 1 && offset == 64,
                                "unverified stationary destructor"
                            );
                            self.stationary_destructor(a)?;
                        }
                    }
                }
            }
            if usage == cookie::EhUse::Stationary {
                self.unpatched_fh3(at, actions.at)?;
            }
            self.check_empty_map_extent(empty, at, actions.at)?;
        }
        let owner = self
            .map
            .lookup(row.begin_rva)
            .and_then(|f| f.unwind.as_ref())
            .context("missing FH4 owner")?;
        let mut scopes = ScopeMap::default();
        if let Some(at) = tries {
            scopes.regions = self.read_tries(at, states, row, owner.stack_bytes, usage, empty)?;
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
            let boundaries = ip_boundaries(&g);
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
            let ips = if empty == Some(map) {
                BTreeMap::new()
            } else {
                let mut ips = self.fh4_reader(map);
                // A final state-zero comparison can coincide with aligned
                // inline data. No IP map entry is ever used to seed traversal.
                let checked = cookie::verify_ips(
                    start,
                    &boundaries,
                    states,
                    || ips.packed(),
                    |pc| {
                        usage == cookie::EhUse::Placement
                            && terminal_header(bits)
                            && resumes.is_empty()
                            && self.cleanup_terminal_table(&g, pc, &entries).is_some()
                    },
                )?;
                if usage == cookie::EhUse::Stationary {
                    self.unpatched_fh3(map, ips.at)?;
                }
                checked
            };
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
