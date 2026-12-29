//! Offline FH3 candidate inventory. Pe::read is intentional here only.
//! These observations cannot construct a SourceHandler or authorize emission.
use super::*;

const ROWS: usize = 262_144;
const DESCRIPTORS: usize = 32_768;
const TABLE_BYTES: usize = 8 * 1024 * 1024;
const SITES: usize = 131_072;
const MATCHES: usize = 524_288;
const INSTRUCTIONS: usize = 4_000_000;

#[derive(Debug, Serialize)]
pub struct Fh3Member {
    pub begin_rva: u32,
    pub end_rva: u32,
    pub unwind_rva: u32,
    pub root_rva: u32,
    pub parent_rva: Option<u32>,
    pub handler_rva: u32,
    pub depth: usize,
}

#[derive(Debug, Serialize)]
pub struct Fh3Table {
    /// An unwind span covers the aligned slots and the parent tuple or
    /// FuncInfo pointer. Wrapper-specific data needs a separate proof.
    pub kind: &'static str,
    pub begin_rva: u32,
    pub end_rva: u32,
    pub writable: bool,
    pub readonly: bool,
}

#[derive(Debug, Serialize)]
pub struct Fh3Threshold {
    pub pc_rva: u32,
    pub state: Option<u32>,
    /// Containing runtime row. This is not evidence of a legal entry.
    pub owner_rva: Option<u32>,
    pub kind: &'static str,
}

#[derive(Debug, Default, Serialize)]
pub struct Fh3DescriptorReport {
    pub info_rva: u32,
    pub members: Vec<Fh3Member>,
    pub tables: Vec<Fh3Table>,
    pub thresholds: Vec<Fh3Threshold>,
    pub cleanup_rvas: BTreeSet<u32>,
    pub catch_rvas: BTreeSet<u32>,
    pub writable: bool,
    pub write_sites: BTreeSet<u32>,
    pub address_sites: BTreeSet<u32>,
    pub loader_fields: BTreeSet<u32>,
    pub obligations: BTreeSet<String>,
    pub issues: BTreeSet<String>,
}

#[derive(Debug, Default, Serialize)]
pub struct Fh3MetadataReport {
    pub descriptors: Vec<Fh3DescriptorReport>,
    /// Completion of the linear runtime-row scan only. Absence of a
    /// matching direct store never establishes immutable metadata.
    pub scan_complete: bool,
    pub scanned_instructions: usize,
    /// Potential explicit stores without a fixed target, plus repeated
    /// string operations. Excludes effects of calls and implicit stack use.
    pub unresolved_writes: usize,
    pub executable_gap_bytes: u64,
    pub skipped_rows: usize,
    pub scan_limits: BTreeSet<String>,
}

fn prefix(pe: &Pe<'_>, row: RuntimeFunction) -> Result<usize> {
    Ok(crate::unwind::trailer_offset(
        pe.read(row.unwind_rva, 4)?[2],
    ))
}

// Require exact Windows parent tuples, not just a parent entry RVA.
// Several roots can share FuncInfo. Neither the smallest RVA nor the
// first table threshold is assumed to be the only owning function.
fn candidate(a: &Analyzer<'_>, row: RuntimeFunction) -> Result<Option<(u32, Fh3Member)>> {
    let mut current = row;
    let mut parent_rva = None;
    for depth in 0..=32 {
        let u = a
            .map
            .lookup(current.begin_rva)
            .filter(|f| f.range == current)
            .and_then(|f| f.unwind.as_ref())
            .context("missing FH3 parent tuple")?;
        if let Some(parent) = u.chain {
            parent_rva.get_or_insert(parent.begin_rva);
            current = parent;
            continue;
        }
        let Some(handler_rva) = u.handler_rva else {
            return Ok(None);
        };
        let offset = prefix(&a.pe, current)?;
        let raw = a.pe.read(current.unwind_rva, offset + 8)?;
        let info = word(&raw[offset..], 1);
        if info == 0 || !a.pe.read(info, 4).is_ok_and(|s| word(s, 0) == 0x19930522) {
            return Ok(None);
        }
        return Ok(Some((
            info,
            Fh3Member {
                begin_rva: row.begin_rva,
                end_rva: row.end_rva,
                unwind_rva: row.unwind_rva,
                root_rva: current.begin_rva,
                parent_rva,
                handler_rva,
                depth,
            },
        )));
    }
    anyhow::bail!("cycle or excessive FH3 chain depth")
}

struct Tables<'a, 'b> {
    pe: &'a Pe<'b>,
    bytes: &'a mut usize,
    seen: BTreeMap<u32, (u32, &'static str)>,
    tables: &'a mut Vec<Fh3Table>,
}

impl<'b> Tables<'_, 'b> {
    fn get(&mut self, kind: &'static str, start: u32, size: usize) -> Result<&'b [u8]> {
        ensure!(
            start != 0 && start.is_multiple_of(4) && size > 0,
            "invalid FH3 table location"
        );
        let end = start
            .checked_add(u32::try_from(size)?)
            .context("FH3 extent overflow")?;
        if let Some((&lo, &(hi, label))) = self.seen.range(..end).next_back()
            && hi > start
        {
            ensure!(
                lo == start && hi == end && label == kind && kind == "unwind",
                "overlapping FH3 tables"
            );
            return self.pe.read(start, size);
        }
        *self.bytes = self
            .bytes
            .checked_sub(size)
            .context("FH3 metadata byte budget")?;
        let raw = self.pe.read(start, size)?;
        self.seen.insert(start, (end, kind));
        self.tables.push(Fh3Table {
            kind,
            begin_rva: start,
            end_rva: end,
            writable: self.pe.section_writable(start),
            readonly: self.pe.readonly_data(start, size).is_some(),
        });
        Ok(raw)
    }
}

fn inspect(a: &Analyzer<'_>, d: &mut Fh3DescriptorReport, budget: &mut usize) -> Result<()> {
    let mut t = Tables {
        pe: &a.pe,
        bytes: budget,
        seen: BTreeMap::new(),
        tables: &mut d.tables,
    };
    let raw = t.get("func_info", d.info_rva, 40)?;
    for m in &d.members {
        let row = a
            .map
            .lookup(m.begin_rva)
            .context("missing FH3 member")?
            .range;
        let offset = prefix(&a.pe, row)?;
        t.get(
            "unwind",
            m.unwind_rva,
            offset + if m.depth == 0 { 8 } else { 12 },
        )?;
    }
    let [_, n, actions, tries, regions, count, ips, _, types, flags] =
        std::array::from_fn(|i| word(raw, i));
    ensure!(
        n <= 16384 && count <= 16384 && tries <= 256 && tries <= n,
        "invalid FH3 metadata count"
    );
    ensure!(
        (tries == 0) == (regions == 0) && (n == 0) == (actions == 0) && (count == 0) == (ips == 0),
        "inconsistent FH3 metadata pointer"
    );
    if types != 0 || !matches!(flags, 1 | 5) {
        d.obligations
            .insert("validate unsupported FH3 flags or type specifications".into());
    }
    let mut targets = BTreeSet::new();
    if n > 0 {
        let pairs = t.get("unwind_actions", actions, n as usize * 8)?;
        for (i, p) in pairs.as_chunks::<8>().0.iter().enumerate() {
            let (prev, pc) = (word(p, 0), word(p, 1));
            ensure!(
                prev == u32::MAX || prev < i as u32,
                "invalid FH3 action predecessor"
            );
            if pc != 0 {
                d.cleanup_rvas.insert(pc);
                targets.insert((pc, prev));
            }
        }
    }
    if tries > 0 {
        let mut left = 256;
        for item in t
            .get("try_map", regions, tries as usize * 20)?
            .as_chunks::<20>()
            .0
        {
            let [_, _, _, k, at] = try_header(item, n, &mut left)?;
            for item in t.get("catch_map", at, k as usize * 20)?.as_chunks::<20>().0 {
                let pc = word(item, 3);
                ensure!(pc != 0, "missing FH3 catch target");
                d.catch_rvas.insert(pc);
            }
        }
        d.obligations
            .insert("verify catch entries, object slots and returned continuations".into());
    }
    let mut previous = None;
    if count > 0 {
        for pair in t.get("ip_map", ips, count as usize * 8)?.as_chunks::<8>().0 {
            let (pc, state) = (word(pair, 0), word(pair, 1));
            ensure!(
                previous.is_none_or(|p| p < pc) && (state == u32::MAX || state < n),
                "invalid FH3 state order or value"
            );
            previous = Some(pc);
            let member = d
                .members
                .partition_point(|m| m.begin_rva <= pc)
                .checked_sub(1)
                .and_then(|i| d.members.get(i))
                .filter(|m| pc < m.end_rva);
            let owner_rva = a.map.lookup(pc).map(|f| f.range.begin_rva);
            let kind = if let Some(m) = member {
                if m.parent_rva.is_some() {
                    "chained"
                } else if d.catch_rvas.contains(&m.begin_rva) {
                    "catch"
                } else {
                    "root"
                }
            } else if owner_rva == Some(pc) && targets.contains(&(pc, state)) {
                d.obligations
                    .insert("pin external cleanup entries and preserve their IP states".into());
                "external_cleanup"
            } else {
                d.obligations
                    .insert("resolve external or end-of-range IP thresholds".into());
                "unresolved"
            };
            d.thresholds.push(Fh3Threshold {
                pc_rva: pc,
                state: (state != u32::MAX).then_some(state),
                owner_rva,
                kind,
            });
        }
    }
    Ok(())
}

// A bounded index of potential direct writes, address materializations,
// and loader fixups. Explicit stores through other address forms remain
// unresolved. Calls and code outside runtime rows require separate proof.
#[derive(Clone, Copy)]
enum Kind {
    Store,
    Address,
    Loader,
}
struct Site {
    start: u32,
    end: u32,
    pc: u32,
    kind: Kind,
}

impl Fh3MetadataReport {
    fn incomplete(&mut self, why: &str) {
        self.scan_complete = false;
        self.scan_limits.insert(why.into());
    }
    fn scan(&mut self, a: &Analyzer<'_>) -> Vec<Site> {
        use x64::Operand::Memory;
        let mut sites = Vec::new();
        'scan: for f in a.map.functions.iter().take(ROWS) {
            let r = f.range;
            let Ok(bytes) = a.pe.code(r.begin_rva, r.end_rva) else {
                self.incomplete("unmapped runtime bytes");
                continue;
            };
            let mut pc = r.begin_rva;
            while pc < r.end_rva {
                if self.scanned_instructions >= INSTRUCTIONS || sites.len() >= SITES {
                    self.incomplete("runtime write scan budget");
                    break 'scan;
                }
                let Ok(i) = x64::decode_typed(&bytes[(pc - r.begin_rva) as usize..], pc) else {
                    self.incomplete("undecoded runtime bytes");
                    break;
                };
                let Some(next) = pc
                    .checked_add(u32::from(i.len))
                    .filter(|n| *n > pc && *n <= r.end_rva)
                else {
                    self.incomplete("invalid runtime instruction extent");
                    break;
                };
                self.scanned_instructions += 1;
                if i.repeat_width().is_some() {
                    self.unresolved_writes += 1;
                }
                for (n, op) in i.operands.iter().enumerate() {
                    let Memory {
                        address_bits,
                        segment,
                        base,
                        index,
                        displacement,
                        bits,
                        ..
                    } = *op
                    else {
                        continue;
                    };
                    let kind = if i.mnemonic == "lea" {
                        Kind::Address
                    } else if i.flow == Flow::Next
                        && (n == 0 || i.mnemonic == "xchg")
                        && !matches!(
                            i.mnemonic,
                            "nop" | "test" | "cmp" | "bt" | "push" | "div" | "idiv" | "mul"
                        )
                        && !i.is_prefetch()
                    {
                        Kind::Store
                    } else {
                        continue;
                    };
                    let width = u32::from(bits).div_ceil(8).max(1);
                    // A register bit index can select a different word.
                    // Retain the direct reference as a possible site too.
                    if matches!(i.mnemonic, "bts" | "btr" | "btc")
                        && matches!(i.operands.get(1), Some(x64::Operand::Register { .. }))
                        && base == Some("rip")
                    {
                        self.unresolved_writes += 1;
                    }
                    if address_bits == 64
                        && segment.is_none()
                        && base == Some("rip")
                        && index.is_none()
                        && width <= 64
                        && let Some(start) = next.checked_add_signed(displacement)
                    {
                        sites.push(Site {
                            start,
                            end: start.saturating_add(width),
                            pc,
                            kind,
                        });
                    } else if matches!(kind, Kind::Store) {
                        self.unresolved_writes += 1;
                    }
                }
                pc = next;
            }
        }
        if a.pe
            .directory(5)
            .is_ok_and(|dir| dir.is_none_or(|(_, len)| len <= 2 * 1024 * 1024))
            && let Some(fields) = a.cached_loader_fields()
        {
            for (&start, &width) in fields {
                if sites.len() >= SITES {
                    self.incomplete("loader field budget");
                    break;
                }
                sites.push(Site {
                    start,
                    end: start.saturating_add(width),
                    pc: start,
                    kind: Kind::Loader,
                });
            }
        } else {
            self.incomplete("missing or oversized relocation evidence");
        }
        sites.sort_unstable_by_key(|s| s.start);
        sites
    }
}

impl Analyzer<'_> {
    /// Inspect fixed-width FH3 candidates even in writable sections.
    /// This is evidence for analysis, never a placement certificate.
    pub fn fh3_metadata_report(&self) -> Result<Fh3MetadataReport> {
        let mut report = Fh3MetadataReport {
            scan_complete: true,
            executable_gap_bytes: self
                .map
                .gaps
                .iter()
                .map(|g| u64::from(g.end_rva - g.begin_rva))
                .sum(),
            ..Default::default()
        };
        let mut groups = BTreeMap::<u32, Fh3DescriptorReport>::new();
        for (i, f) in self.map.functions.iter().enumerate() {
            if i >= ROWS || groups.len() >= DESCRIPTORS {
                report.incomplete("FH3 member or descriptor budget");
                report.skipped_rows += self.map.functions.len() - i;
                break;
            }
            match candidate(self, f.range) {
                Ok(Some((info, m))) => {
                    let d = groups.entry(info).or_default();
                    d.info_rva = info;
                    d.members.push(m);
                }
                Ok(None) => {}
                Err(_) => {
                    report.skipped_rows += 1;
                    report.incomplete("unresolved runtime metadata");
                }
            }
        }
        if groups.is_empty() {
            return Ok(report);
        }
        let sites = report.scan(self);
        let mut budget = TABLE_BYTES;
        let mut matches = MATCHES;
        for mut d in groups.into_values() {
            d.obligations
                .insert("verify personality, complete handler trailers and physical frames".into());
            d.obligations
                .insert("validate IP boundaries, cleanup targets and relocation ownership".into());
            if d.members.len() > 1 {
                d.obligations.insert(
                    "verify complete membership and control flow across all fragments".into(),
                );
            }
            if let Err(e) = inspect(self, &mut d, &mut budget) {
                if e.to_string() == "FH3 metadata byte budget" {
                    report.incomplete("FH3 metadata byte budget");
                }
                d.issues.insert(e.to_string());
                d.obligations
                    .insert("resolve incomplete or inconsistent table data".into());
            }
            d.writable =
                self.pe.section_writable(d.info_rva) || d.tables.iter().any(|t| t.writable);
            if d.writable || d.tables.iter().any(|t| !t.readonly) {
                d.obligations.insert("prove metadata immutable for the lifetime of the relocated code, including indirect and external writes".into());
            }
            'tables: for table in &d.tables {
                let lo = sites.partition_point(|s| s.start < table.begin_rva.saturating_sub(63));
                for site in sites[lo..].iter().take_while(|s| s.start < table.end_rva) {
                    if matches == 0 {
                        report.incomplete("metadata intersection budget");
                        d.issues.insert("incomplete write intersections".into());
                        break 'tables;
                    }
                    matches -= 1;
                    if site.end <= table.begin_rva {
                        continue;
                    }
                    match site.kind {
                        Kind::Store => d.write_sites.insert(site.pc),
                        Kind::Address => d.address_sites.insert(site.pc),
                        Kind::Loader => d.loader_fields.insert(site.pc),
                    };
                }
            }
            if !d.write_sites.is_empty() || !d.address_sites.is_empty() {
                d.obligations.insert(
                    "resolve possible direct stores and materialized metadata addresses".into(),
                );
            }
            if !d.loader_fields.is_empty() {
                d.obligations
                    .insert("account for loader changes to metadata".into());
            }
            report.descriptors.push(d);
        }
        Ok(report)
    }
}

#[cfg(test)]
#[path = "../../../../../tests/unit/core/fh3_metadata.rs"]
mod tests;
