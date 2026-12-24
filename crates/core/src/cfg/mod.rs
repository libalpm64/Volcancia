//! Bounded intraprocedural control flow. Unwind metadata seeds each range.
//! Edges describe ordinary instruction flow. An unwind handler is not a normal successor.
pub mod bounds;
mod cookie;
mod fh3;
mod fh4;
pub use fh4::{Catch, ScopeMap, TryRegion};
mod discovery;
mod exception;
mod forwarding;
pub use cookie::{CookieHandler, SourceHandler};

/// Re-decode the same owner with proposed case leaders. This does not prove edges.
pub type CaseWalk<'a> = dyn Fn(&BTreeSet<u32>) -> Result<(Graph, BTreeSet<u32>)> + 'a;
/// A compiler may replay bounded dispatches before the final IP map check.
pub type EhExpansion<'a> =
    dyn FnMut(&mut Graph, &BTreeSet<u32>, &BTreeSet<u32>, &CaseWalk<'_>) -> Result<()> + 'a;
mod lsda;
pub use lsda::{ExceptionTable, HandlerIndex, ProtectedRange};
mod fragment;

pub use discovery::{Candidate, Discovery, Evidence, Origin, Rejection};
pub use discovery::{preserves_frame, region_step};
pub use exception::{ExceptionInfo, Handler, Scope, ScopeAction};

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use anyhow::{Context, Result};
use serde::Serialize;

use crate::{
    ImageMap,
    pe::Pe,
    unwind::RuntimeFunction,
    x64::{self, Decoded, Flow},
};

pub const MAX_INSTRUCTIONS: usize = 65_536;
// Opt-in survey roots only. Never broaden ordinary discovery or callees.
pub const SURVEY_INSTRUCTIONS: usize = 6 * MAX_INSTRUCTIONS;

struct IndirectEntries {
    entries: BTreeSet<u32>,
    stubs: BTreeSet<u32>,
}

pub struct Analyzer<'a> {
    pe: Pe<'a>,
    map: ImageMap,
    imports: BTreeMap<u32, String>,
    delay_slots: BTreeSet<u32>,
    index: OnceLock<Result<Discovery, String>>,
    forwarding: forwarding::Index,
    indirect_entries: OnceLock<IndirectEntries>,
}

#[derive(Debug, Clone, Copy, Serialize)]
pub struct CodeRange {
    pub begin_rva: u32,
    pub end_rva: u32,
    pub unwind_rva: Option<u32>,
}
impl From<RuntimeFunction> for CodeRange {
    fn from(r: RuntimeFunction) -> Self {
        Self {
            begin_rva: r.begin_rva,
            end_rva: r.end_rva,
            unwind_rva: Some(r.unwind_rva),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct Graph {
    pub range: CodeRange,
    pub origin: Origin,
    /// Metadata links are separate from ordinary instruction successors.
    pub exception: Option<ExceptionInfo>,
    pub blocks: Vec<Block>,
    pub issues: Vec<Issue>,
    /// Bytes not reached by this traversal. They may include code or data.
    pub unvisited: Vec<Span>,
}

#[derive(Debug, Serialize)]
pub struct Span {
    pub begin_rva: u32,
    pub end_rva: u32,
}

#[derive(Debug, Serialize)]
pub struct Block {
    pub begin_rva: u32,
    pub end_rva: u32,
    pub instructions: Vec<Located>,
    pub edges: Vec<Edge>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Located {
    pub rva: u32,
    pub instruction: Decoded,
}

#[derive(Debug, Serialize)]
pub struct Issue {
    pub at_rva: u32,
    pub reason: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EdgeKind {
    Taken,
    Fallthrough,
    Jump,
    Call,
    /// A call may never return. This edge represents the possible continuation.
    Continuation,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Resolution {
    Block,
    /// Target is the first decoded instruction of another runtime range.
    OtherRange,
    /// A reached instruction boundary inside a different runtime range.
    OtherInstruction,
    /// A recorded range contains the address but its entry traversal did not reach it.
    UnvisitedTarget,
    InsideInstruction,
    InferredEntry,
    ExecutableGap,
    Indirect,
    /// A local target could not be decoded or overlaps an existing instruction.
    Undecoded,
    Invalid,
    /// Execution would continue across the end of this runtime range.
    RangeEnd,
}

#[derive(Debug, Clone, Serialize)]
pub struct Edge {
    pub from_rva: u32,
    pub kind: EdgeKind,
    pub target_rva: Option<i64>,
    pub resolution: Resolution,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_owner_rva: Option<u32>,
    /// RIP-relative pointer location, distinct from the address stored there.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub slot_rva: Option<u32>,
}

impl Resolution {
    /// Only ordinary transfers to independently reached boundaries count as resolved.
    pub fn is_resolved(self) -> bool {
        matches!(
            self,
            Self::Block | Self::OtherRange | Self::OtherInstruction
        )
    }
}

impl Graph {
    pub fn call_ending_at(&self, return_rva: u32) -> Option<&Edge> {
        self.blocks
            .iter()
            .find(|b| b.end_rva == return_rva)?
            .edges
            .iter()
            .find(|e| e.kind == EdgeKind::Call)
    }

    pub fn instructions(&self) -> impl Iterator<Item = &Located> {
        self.blocks.iter().flat_map(|b| &b.instructions)
    }

    pub fn edges(&self) -> impl Iterator<Item = &Edge> {
        self.blocks.iter().flat_map(|b| &b.edges)
    }

    pub fn unvisited_bytes(&self) -> u32 {
        self.unvisited.iter().map(|s| s.end_rva - s.begin_rva).sum()
    }

    pub fn unresolved_edges(&self) -> usize {
        self.edges()
            .filter(|edge| !edge.resolution.is_resolved())
            .count()
    }
}

impl<'a> Analyzer<'a> {
    /// Bind the analysis and code bytes to the same image for all subsequent queries.
    pub fn new(bytes: &'a [u8]) -> Result<Self> {
        Self::bind(bytes, false)
    }

    fn bind(bytes: &'a [u8], survey: bool) -> Result<Self> {
        let pe = Pe::parse(bytes)?;
        let mut map = ImageMap::analyze_inner(bytes, survey)?;
        let imports = pe.imports().unwrap_or_else(|error| {
            map.findings.push(crate::Finding {
                function_rva: None,
                at_rva: pe.directory(1).ok().flatten().map_or(0, |(base, _)| base),
                reason: format!("import labels unavailable: {error:#}"),
            });
            BTreeMap::new()
        });
        let delay_slots = pe.delay_slots().unwrap_or_else(|error| {
            map.findings.push(crate::Finding {
                function_rva: None,
                at_rva: pe.directory(13).ok().flatten().map_or(0, |(base, _)| base),
                reason: format!("delay slots unavailable: {error:#}"),
            });
            BTreeSet::new()
        });
        Ok(Self {
            delay_slots,
            pe,
            map,
            imports,
            index: OnceLock::new(),
            forwarding: Default::default(),
            indirect_entries: OnceLock::new(),
        })
    }

    /// Declared COFF code entries. A symbol neither certifies the callee's
    /// effects nor licenses an indirect transfer.
    pub fn declared_function_entries(&self) -> BTreeSet<u32> {
        self.pe.function_entries().unwrap_or_default()
    }

    /// True when `rva` is a runtime function entry with independent PE
    /// address-taken metadata (export, GuardCF function table, or a DIR64
    /// base relocation in non-executable data such as a vtable).
    pub fn is_indirect_entry(&self, rva: u32) -> bool {
        self.indirect_targets().entries.contains(&rva)
    }

    /// DIR64 pointers to possible rel32 stubs in executable gaps. A pointer
    /// alone proves neither the stub boundary nor its destination.
    pub fn indirect_jump_stubs(&self) -> &BTreeSet<u32> {
        &self.indirect_targets().stubs
    }

    fn indirect_targets(&self) -> &IndirectEntries {
        self.indirect_entries.get_or_init(|| {
            let mut stubs = BTreeSet::new();
            let mut set: BTreeSet<u32> = self.map.exports.keys().copied().collect();
            if let Some(cf) = self.pe.guard_cf_functions() {
                set.extend(cf);
            }
            if let Ok(fields) = self.loader_fields() {
                let base = self.map.headers.preferred_base;
                for (slot, width) in fields {
                    if width != 8 || self.map.headers.section(slot).is_none_or(|s| s.executable) {
                        continue;
                    }
                    let Ok(bytes) = self.pe.read(slot, 8) else {
                        continue;
                    };
                    let va = u64::from_le_bytes(bytes.try_into().unwrap());
                    if let Some(target) = va.checked_sub(base).and_then(|v| u32::try_from(v).ok()) {
                        match self.map.lookup(target) {
                            Some(row) if row.range.begin_rva == target => {
                                set.insert(target);
                            }
                            None if self.matches_code(target, &[0xe9]) => {
                                stubs.insert(target);
                            }
                            _ => {}
                        }
                    }
                }
            }
            IndirectEntries {
                entries: set,
                stubs,
            }
        })
    }

    /// A file-backed, read-only, non-executable relative-offset table.
    /// Offsets are signed dwords relative to the start of the table.
    pub fn relative_table(&self, rva: u32, entries: usize) -> Option<BTreeSet<u32>> {
        Some(self.relative_slots(rva, entries)?.into_iter().collect())
    }

    /// Preserve repeated destinations and slot order for table relocation.
    pub fn relative_slots(&self, rva: u32, entries: usize) -> Option<Vec<u32>> {
        if entries > 512 {
            return None;
        }
        self.survey_relative_slots(rva, entries)
    }

    /// A single aligned read-only signed displacement. No bound inferred.
    pub fn relative_word(&self, rva: u32) -> Option<i32> {
        if !rva.is_multiple_of(4) {
            return None;
        }
        Some(i32::from_le_bytes(
            self.pe.readonly_data(rva, 4)?.try_into().ok()?,
        ))
    }

    /// Structural copies retain the original table. Bound the full file read
    /// separately from the deeper compiler's table relocation budget.
    pub fn survey_relative_slots(&self, rva: u32, entries: usize) -> Option<Vec<u32>> {
        if !(1..=16384).contains(&entries) || !rva.is_multiple_of(4) {
            return None;
        }
        self.pe
            .readonly_data(rva, entries * 4)?
            .as_chunks::<4>()
            .0
            .iter()
            .map(|b| rva.checked_add_signed(i32::from_le_bytes(*b)))
            .collect()
    }

    /// Read only bounded tables in the owning RX interval. Never expose
    /// executable bytes to unbounded scans or metadata readers.
    pub fn inline_slots(&self, g: &Graph, p: bounds::Proof) -> Option<Vec<u32>> {
        if !(1..=16384).contains(&p.slots) || !p.table.is_multiple_of(4) {
            return None;
        }
        let words = p.table.checked_add((4 * p.slots) as u32)?;
        let end = words.checked_add(p.remap.map_or(0, |(_, n)| n))?;
        if !g
            .unvisited
            .iter()
            .any(|s| s.begin_rva <= p.table && end <= s.end_rva)
            || self.referenced_span(p.table, end).ok()?
        {
            return None;
        }
        if p.remap.is_some() {
            let mut seen = [false; 256];
            for &index in self.pe.rx_bytes(words, end)? {
                if usize::from(index) >= p.slots {
                    return None;
                }
                seen[usize::from(index)] = true;
            }
            if p.image_load.is_none() || !seen.get(..p.slots)?.iter().all(|used| *used) {
                return None;
            }
        }
        self.pe
            .rx_bytes(p.table, words)?
            .as_chunks::<4>()
            .0
            .iter()
            .map(|w| {
                let t = if p.image_load.is_some() {
                    u32::from_le_bytes(*w)
                } else {
                    p.table.checked_add_signed(i32::from_le_bytes(*w))?
                };
                ((g.range.begin_rva..g.range.end_rva).contains(&t) && !(p.table..end).contains(&t))
                    .then_some(t)
            })
            .collect()
    }

    /// Check a complete source-layout placement, including metadata and callers.
    pub fn matches_source_file(&self, image: &[u8]) -> bool {
        self.pe.file == image
    }

    /// File-backed executable bytes, bounded by a half-open RVA interval.
    pub fn code_bytes(&self, begin: u32, end: u32) -> Result<&'a [u8]> {
        self.pe.code(begin, end)
    }

    /// Loader-patched fields, indexed by start RVA with byte widths.
    pub fn loader_fields(&self) -> Result<BTreeMap<u32, u32>> {
        let mut fields = BTreeMap::new();
        if let Some((start, size)) = self.pe.directory(5)? {
            let mut bytes = self.pe.read(start, size as usize)?;
            while !bytes.is_empty() {
                anyhow::ensure!(bytes.len() >= 8, "short base relocation header");
                let page = u32::from_le_bytes(bytes[..4].try_into()?);
                let len = u32::from_le_bytes(bytes[4..8].try_into()?) as usize;
                anyhow::ensure!(
                    page & 4095 == 0 && len >= 8 && len.is_multiple_of(4) && len <= bytes.len(),
                    "invalid base relocation block"
                );
                for &item in bytes[8..len].as_chunks::<2>().0 {
                    let word = u16::from_le_bytes(item);
                    let width = match word >> 12 {
                        0 => continue,
                        3 => 4,
                        10 => 8,
                        _ => anyhow::bail!("unsupported loader relocation"),
                    };
                    let rva = page | u32::from(word & 4095);
                    anyhow::ensure!(
                        rva.checked_add(width)
                            .is_some_and(|end| end <= self.map.headers.image_size)
                            && fields.insert(rva, width).is_none(),
                        "invalid loader field"
                    );
                }
                bytes = &bytes[len..];
            }
        }
        Ok(fields)
    }

    /// Compare a complete known instruction sequence in file-backed code.
    /// This confers no discovery or runtime binding evidence.
    pub fn matches_code(&self, start: u32, expected: &[u8]) -> bool {
        let Ok(n) = u32::try_from(expected.len()) else {
            return false;
        };
        start
            .checked_add(n)
            .and_then(|end| self.pe.code(start, end).ok())
            == Some(expected)
    }

    pub fn imports(&self) -> &BTreeMap<u32, String> {
        &self.imports
    }

    pub fn map(&self) -> &ImageMap {
        &self.map
    }

    pub fn discovery(&self) -> Result<&Discovery> {
        self.index
            .get_or_init(|| Discovery::build(self).map_err(|e| format!("{e:#}")))
            .as_ref()
            .map_err(|e| anyhow::anyhow!("{e}"))
    }

    /// Opt in to a larger, still bounded offline index for browser and toolchain benchmarks.
    /// Empty and reversed runtime rows become findings outside the denominator.
    /// Per-function limits and the reverse caller cache keep their normal budgets.
    pub fn large_survey(bytes: &'a [u8]) -> Result<Self> {
        let mut a = Self::bind(bytes, true)?;
        let index = Discovery::build_bounded(&a, 80_000_000, 524_288)?;
        a.index = OnceLock::from(Ok(index));
        Ok(a)
    }

    /// Number of empty or reversed exception table rows omitted by the large survey.
    pub fn omitted_runtime_rows(&self) -> Result<usize> {
        Ok(self
            .pe
            .directory(3)?
            .map_or(0, |(_, size)| size as usize / 12)
            - self.map.functions.len())
    }

    /// Select a runtime range or a reached byte of a conservatively inferred candidate.
    pub fn at(&self, rva: u32) -> Result<Graph> {
        self.at_with_local_targets(rva, &BTreeSet::new())
    }

    /// Additional statically proven local destinations belong to this walk
    /// alone. Leave discovery, evidence and the ordinary CFG unchanged.
    pub fn at_with_local_targets(&self, rva: u32, targets: &BTreeSet<u32>) -> Result<Graph> {
        self.at_with_budget(rva, targets, MAX_INSTRUCTIONS)
    }

    /// Accept only bounded interior alignment between a terminal transfer
    /// and a reached block. Discovery still reports these bytes as unvisited.
    pub fn alignment_bytes(&self, graph: &Graph) -> Result<u32> {
        self.check_alignment(graph, false, false)
    }

    /// Independent compilation can discard bounded canonical NOP islands
    /// with no reachable fallthrough or recorded external entry.
    pub fn independent_alignment(&self, graph: &Graph) -> Result<u32> {
        self.check_alignment(graph, true, false)
    }

    /// Only for layout-preserving emission. Unreached INT3 islands remain
    /// traps at the original offsets and may never be consumed as NOP space.
    pub fn preserved_gap_bytes(&self, graph: &Graph) -> Result<u32> {
        self.check_alignment(graph, true, true)
    }

    /// Additional decode roots only, never fallthrough edges. An INT3 may
    /// resume at the next PC. Preserve adjoining traps and independently
    /// anchored rejoin blocks without treating any of their bytes as padding.
    pub fn fault_roots(&self, graph: &Graph) -> Result<BTreeSet<u32>> {
        let mut roots = BTreeSet::new();
        for span in &graph.unvisited {
            let (lo, hi) = (span.begin_rva, span.end_rva);
            if !(1..=255).contains(&hi.saturating_sub(lo))
                || lo <= graph.range.begin_rva
                || hi > graph.range.end_rva
            {
                continue;
            }
            let Ok(n) = graph.blocks.binary_search_by_key(&lo, |b| b.end_rva) else {
                continue;
            };
            let Some(last) = graph.blocks[n].instructions.last() else {
                continue;
            };
            if last.instruction.flow != Flow::Trap
                || !matches!(last.instruction.mnemonic, "int3" | "ud1" | "ud2")
                || self.referenced_span(lo, hi)?
            {
                continue;
            }
            let bytes = self.pe.code(lo, hi)?;
            if let Some(sequence) = trap_sequence(bytes, lo) {
                roots.extend(sequence);
            } else if last.instruction.mnemonic == "int3"
                && last.instruction.len == 1
                && rejoins_decoded_block(graph, bytes, lo)
            {
                roots.insert(lo);
            }
            anyhow::ensure!(roots.len() <= 65536, "fault root budget exceeded");
        }
        Ok(roots)
    }

    fn check_alignment(&self, graph: &Graph, extended: bool, preserve: bool) -> Result<u32> {
        self.check_spans(graph, extended, preserve, &BTreeMap::new())
    }

    pub fn preserved_dispatch_bytes(
        &self,
        g: &Graph,
        proofs: &BTreeMap<u32, bounds::Proof>,
    ) -> Result<u32> {
        let mut tables = BTreeMap::new();
        for p in proofs.values().copied() {
            if !(g.range.begin_rva..g.range.end_rva).contains(&p.table) {
                continue;
            }
            let targets = self
                .inline_slots(g, p)
                .context("invalid inline switch extent")?;
            anyhow::ensure!(
                targets
                    .iter()
                    .all(|t| g.blocks.binary_search_by_key(t, |b| b.begin_rva).is_ok()),
                "missing inline switch block"
            );
            let end = p.table + (p.slots * 4) as u32 + p.remap.map_or(0, |(_, n)| n);
            anyhow::ensure!(
                tables.insert(p.table, end).is_none_or(|e| e == end),
                "inconsistent switch size"
            );
        }
        self.check_spans(g, true, true, &tables)
    }

    /// Only used for exact source FH4 placement after verifying the IP map.
    pub fn preserved_fh4_gaps(&self, g: &Graph, scopes: &ScopeMap) -> Result<u32> {
        self.preserved_eh_gaps(g, scopes, &BTreeMap::new())
    }
    pub fn preserved_eh_gaps(
        &self,
        g: &Graph,
        scopes: &ScopeMap,
        proofs: &BTreeMap<u32, bounds::Proof>,
    ) -> Result<u32> {
        let states = scopes
            .contributions
            .get(&g.range.begin_rva)
            .context("missing FH4 contribution")?;
        for span in &g.unvisited {
            let lo = span.begin_rva;
            let hi = span.end_rva;
            anyhow::ensure!(
                lo < hi
                    && scopes.continuations.range(lo..hi).next().is_none()
                    && states.range(lo + 1..hi).next().is_none(),
                "FH4 target inside gap"
            );
        }
        self.preserved_dispatch_bytes(g, proofs)
    }

    fn check_spans(
        &self,
        graph: &Graph,
        extended: bool,
        preserve: bool,
        tables: &BTreeMap<u32, u32>,
    ) -> Result<u32> {
        let mut total = 0;
        for span in &graph.unvisited {
            let lo = span.begin_rva;
            let hi = span.end_rva;
            anyhow::ensure!(
                lo > graph.range.begin_rva
                    && (hi < graph.range.end_rva || (extended && hi == graph.range.end_rva))
                    && lo < hi
                    && (if extended {
                        hi - lo <= 255 || tables.range(lo..hi).next().is_some()
                    } else {
                        hi - lo <= 31 && hi.is_multiple_of(4)
                    }),
                "unclassified gap"
            );
            let prior = graph
                .blocks
                .binary_search_by_key(&lo, |b| b.end_rva)
                .map_err(|_| anyhow::anyhow!("missing pre-gap block"))?;
            let last = graph.blocks[prior]
                .instructions
                .last()
                .context("empty pre-gap block")?;
            // A reached breakpoint still ends the path. Only a complete,
            // independently bounded table suffix can follow it here.
            let trap_table = preserve
                && extended
                && hi == graph.range.end_rva
                && last.instruction.flow == Flow::Trap
                && last.instruction.mnemonic == "int3"
                && last.instruction.len == 1
                && tables
                    .range(lo..hi)
                    .next_back()
                    .is_some_and(|(_, &end)| end == hi);
            anyhow::ensure!(
                (graph
                    .blocks
                    .get(prior + 1)
                    .is_some_and(|b| b.begin_rva == hi)
                    || (extended && hi == graph.range.end_rva && prior + 1 == graph.blocks.len()))
                    && (trap_table
                        || matches!(last.instruction.flow, Flow::Jump | Flow::Return)
                        || (extended
                            && last.instruction.flow == Flow::Trap
                            && last.instruction.mnemonic == "ud2"))
                    && !self.referenced_span(lo, hi)?,
                "referenced or unterminated gap"
            );
            let mut cursor = lo;
            for (&base, &end) in tables.range(lo..hi) {
                anyhow::ensure!(
                    base >= cursor
                        && end <= hi
                        && base - cursor <= 15
                        && (base == cursor || canonical_nops(self.pe.code(cursor, base)?)),
                    "overlapping or unaligned inline table"
                );
                cursor = end;
            }
            if cursor == hi {
                total += hi - lo;
                continue;
            }
            anyhow::ensure!(hi - cursor <= 255, "unclassified gap");
            let bytes = self.pe.code(cursor, hi)?;
            let retained_breaks = preserve
                && matches!(last.instruction.flow, Flow::Jump | Flow::Return)
                && bytes.iter().all(|&byte| byte == 0xcc);
            anyhow::ensure!(
                retained_breaks
                    || canonical_nops(bytes)
                    || (preserve && hi.is_multiple_of(16) && long_nop_alignment(bytes)),
                "non-alignment bytes"
            );
            total += hi - lo;
        }
        Ok(total)
    }

    /// Does a recorded transfer, export or PE entry name a byte in this span?
    pub fn referenced_span(&self, lo: u32, hi: u32) -> Result<bool> {
        anyhow::ensure!(lo < hi, "empty reference query");
        Ok(self.discovery()?.incoming.range(lo..hi).next().is_some()
            || self.map.exports.range(lo..hi).next().is_some()
            || (lo..hi).contains(&self.map.headers.entry_rva))
    }

    /// Independently evidenced entry points inside the ordinary traversal's holes.
    /// Do not extend global discovery or infer paths through arbitrary data.
    pub fn disconnected_entries(&self, graph: &Graph) -> Result<BTreeSet<u32>> {
        let discovery = self.discovery()?;
        let mut roots = BTreeSet::new();
        for span in &graph.unvisited {
            let range = span.begin_rva..span.end_rva;
            roots.extend(discovery.incoming.range(range.clone()).copied());
            roots.extend(self.map.exports.range(range.clone()).map(|(&r, _)| r));
            if range.contains(&self.map.headers.entry_rva) {
                roots.insert(self.map.headers.entry_rva);
            }
        }
        Ok(roots)
    }

    pub fn survey_graph(&self, rva: u32) -> Result<Graph> {
        self.at_with_budget(rva, &BTreeSet::new(), SURVEY_INSTRUCTIONS)
    }

    /// Keep the survey instruction cap when a structural walk adds roots.
    pub fn survey_with_roots(&self, rva: u32, roots: &BTreeSet<u32>) -> Result<Graph> {
        self.at_with_budget(rva, roots, SURVEY_INSTRUCTIONS)
    }

    /// Decode a single span of adjacent runtime rows with a common primary.
    /// Child starts split basic blocks. This does not certify frame operations.
    pub fn chained_graph(&self, rows: &[RuntimeFunction]) -> Result<Graph> {
        Ok(self.chained_graph_with_resumes(rows)?.0)
    }

    /// Optional debugger resumes have their own roots. They are never
    /// ordinary fallthroughs. Require a verified rejoin or an anchored exit.
    pub fn chained_graph_with_resumes(
        &self,
        rows: &[RuntimeFunction],
    ) -> Result<(Graph, BTreeSet<u32>)> {
        anyhow::ensure!(rows.len() >= 2, "invalid chain size");
        self.runtime_graph_with_resumes(rows)
    }

    /// Contiguous runtime rows, including a standalone owner. Every
    /// optional resume must pass the same reference and decode checks.
    pub fn runtime_graph_with_resumes(
        &self,
        rows: &[RuntimeFunction],
    ) -> Result<(Graph, BTreeSet<u32>)> {
        self.runtime_walk(rows, false, &BTreeSet::new())
    }
    /// Decode proposed case leaders without certifying an incoming edge.
    /// The caller must replay the table proof against the expanded graph.
    pub fn runtime_graph_with_cases(
        &self,
        rows: &[RuntimeFunction],
        cases: &BTreeSet<u32>,
    ) -> Result<(Graph, BTreeSet<u32>)> {
        anyhow::ensure!(
            cases.len() <= 65536
                && cases
                    .iter()
                    .all(|pc| rows.iter().any(|r| (r.begin_rva..r.end_rva).contains(pc))),
            "invalid runtime case"
        );
        self.runtime_walk(rows, false, cases)
    }
    fn eh_walk(
        &self,
        row: RuntimeFunction,
        entries: &BTreeSet<u32>,
        expand: &mut EhExpansion<'_>,
    ) -> Result<(Graph, BTreeSet<u32>)> {
        let (mut graph, resumes) = self.runtime_walk(&[row], true, entries)?;
        if graph.issues.is_empty()
            && graph
                .edges()
                .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
        {
            expand(&mut graph, &resumes, entries, &|cases| {
                anyhow::ensure!(
                    cases.len() <= 65536
                        && cases
                            .iter()
                            .all(|pc| (row.begin_rva..row.end_rva).contains(pc)),
                    "invalid EH case"
                );
                self.runtime_walk(&[row], true, &entries.union(cases).copied().collect())
            })?;
        }
        Ok((graph, resumes))
    }
    fn runtime_walk(
        &self,
        rows: &[RuntimeFunction],
        source_eh: bool,
        continuations: &BTreeSet<u32>,
    ) -> Result<(Graph, BTreeSet<u32>)> {
        let [first, children @ ..] = rows else {
            anyhow::bail!("missing chain owner")
        };
        anyhow::ensure!(children.len() <= 16, "invalid chain size");
        let mut end = first.begin_rva;
        let mut roots = continuations.clone();
        for (i, row) in rows.iter().enumerate() {
            anyhow::ensure!(
                row.begin_rva == end && row.end_rva > end,
                "discontinuous runtime rows"
            );
            let f = self.map.lookup(end).context("missing chain range")?;
            let u = f.unwind.as_ref().context("missing chain metadata")?;
            anyhow::ensure!(
                f.range == *row
                    && (u.version == 1
                        || (u.version == 2
                            && !source_eh
                            && (u.handler_rva.is_none() || children.is_empty())))
                    && (u.handler_rva.is_none()
                        || (i == 0
                            && (self.region_cookie_handler(*first).is_ok()
                                || (source_eh && children.is_empty()))))
                    && match u.chain {
                        None => i == 0,
                        Some(parent) => rows[..i].contains(&parent),
                    },
                "inconsistent chain ownership"
            );
            if i != 0 {
                roots.insert(end);
            }
            end = row.end_rva;
        }
        let index = self.discovery()?;
        let mut g = self.walk_from(
            CodeRange {
                end_rva: end,
                ..(*first).into()
            },
            Origin::Runtime,
            Some(index),
            &roots,
            SURVEY_INSTRUCTIONS,
        );
        let mut resumes = BTreeSet::new();
        if g.issues.is_empty() && !g.unvisited.is_empty() {
            for gap in &g.unvisited {
                let (lo, hi) = (gap.begin_rva, gap.end_rva);
                if !(1..=255).contains(&hi.saturating_sub(lo))
                    || !rows.iter().any(|r| r.begin_rva < lo && hi <= r.end_rva)
                {
                    continue;
                }
                let Ok(n) = g.blocks.binary_search_by_key(&lo, |b| b.end_rva) else {
                    continue;
                };
                if g.blocks[n].instructions.last().is_some_and(|l| {
                    l.instruction.flow == Flow::Trap
                        && l.instruction.mnemonic == "int3"
                        && l.instruction.len == 1
                }) && !self.referenced_span(lo, hi)?
                    && (chained_resume(&g, self.pe.code(lo, hi)?, lo, hi)
                        || (source_eh
                            && hi == end
                            && self.pe.code(lo, hi)? == [0xcc]
                            && terminal_trap_pair(&g, n)))
                {
                    resumes.insert(lo);
                }
            }
            anyhow::ensure!(resumes.len() <= 256, "chain resume budget");
            if !resumes.is_empty() {
                roots.extend(&resumes);
                g = self.walk_from(
                    g.range,
                    Origin::Runtime,
                    Some(index),
                    &roots,
                    SURVEY_INSTRUCTIONS,
                );
            }
        }
        for e in g.blocks.iter_mut().flat_map(|b| &mut b.edges) {
            if matches!(
                e.resolution,
                Resolution::OtherRange | Resolution::ExecutableGap
            ) && let Some(target) = e.target_rva.and_then(|v| u32::try_from(v).ok())
            {
                (e.resolution, e.target_owner_rva) = index.classify(&self.map, target);
            }
        }
        Ok((g, resumes))
    }

    /// Header, unwind slots and alignment bytes preceding the chain triple.
    pub fn chain_prefix(&self, row: RuntimeFunction) -> Result<&[u8]> {
        let f = self
            .map
            .lookup(row.begin_rva)
            .context("missing runtime row")?;
        anyhow::ensure!(
            row == f.range && f.unwind.as_ref().is_some_and(|u| u.chain.is_some()),
            "not a chain"
        );
        let n = self.pe.read(row.unwind_rva, 4)?[2];
        self.pe
            .readonly_data(row.unwind_rva, crate::unwind::trailer_offset(n))
            .context("mutable chain record")
    }

    fn at_with_budget(&self, rva: u32, targets: &BTreeSet<u32>, budget: usize) -> Result<Graph> {
        let index = self.discovery()?;
        let mut graph = if let Some(function) = self.map.lookup(rva) {
            let mut g = self.walk_from(
                function.range.into(),
                Origin::Runtime,
                Some(index),
                targets,
                budget,
            );
            if let Some(info) = &function.unwind
                && (info.chain.is_some() || info.handler_rva.is_some())
            {
                match self.exception_info(function, index, &mut g.issues) {
                    Ok(exception) => g.exception = Some(exception),
                    Err(e) => g.issues.push(Issue {
                        at_rva: function.range.unwind_rva,
                        reason: format!("exception metadata: {e:#}"),
                    }),
                }
            }
            g
        } else {
            let candidate = index.lookup(rva).with_context(|| {
                if let Some(rejection) = index.rejected.get(&rva) {
                    format!("candidate {rva:#x} rejected: {}", rejection.reason)
                } else {
                    format!("no runtime range or inferred function covers {rva:#x}")
                }
            })?;
            if candidate.table_roots.is_empty() {
                self.walk_from(candidate.range, candidate.origin, None, targets, budget)
            } else {
                let roots = targets.union(&candidate.table_roots).copied().collect();
                self.walk_from(candidate.range, candidate.origin, None, &roots, budget)
            }
        };
        self.classify_edges(&mut graph, index);
        Ok(graph)
    }

    fn classify_edges(&self, graph: &mut Graph, index: &Discovery) {
        for edge in graph.blocks.iter_mut().flat_map(|b| &mut b.edges) {
            if matches!(
                edge.resolution,
                Resolution::OtherRange | Resolution::ExecutableGap
            ) && let Some(target) = edge.target_rva.and_then(|v| u32::try_from(v).ok())
            {
                let (status, owner) = index.classify(&self.map, target);
                edge.resolution = status;
                edge.target_owner_rva = owner;
            }
        }
    }

    /// Retry a single runtime entry with exact-slot effects. Newly decoded
    /// calls never become witnesses for a different function or a sibling.
    pub fn relocation_graph(&self, entry: u32) -> Result<Graph> {
        let row = self
            .map
            .lookup(entry)
            .filter(|r| r.range.begin_rva == entry)
            .context("missing relocation entry")?;
        anyhow::ensure!(
            row.unwind
                .as_ref()
                .is_some_and(|u| u.chain.is_none() && u.handler_rva.is_none()),
            "open relocation owner"
        );
        let index = self.discovery()?;
        let mut graph = Graph {
            range: row.range.into(),
            origin: Origin::Runtime,
            exception: None,
            blocks: vec![],
            issues: vec![],
            unvisited: vec![],
        };
        let bytes = self.pe.code(entry, row.range.end_rva)?;
        graph.walk(
            bytes,
            &self.map,
            Some(index),
            &BTreeSet::new(),
            SURVEY_INSTRUCTIONS,
            x64::decode_slot,
        );
        self.classify_edges(&mut graph, index);
        Ok(graph)
    }

    /// An optional index supplies block boundaries only after entry traversal.
    fn walk_range(&self, range: CodeRange, origin: Origin, index: Option<&Discovery>) -> Graph {
        self.walk_from(range, origin, index, &BTreeSet::new(), MAX_INSTRUCTIONS)
    }

    fn walk_from(
        &self,
        range: CodeRange,
        origin: Origin,
        index: Option<&Discovery>,
        targets: &BTreeSet<u32>,
        budget: usize,
    ) -> Graph {
        let mut graph = Graph {
            range,
            origin,
            exception: None,
            blocks: vec![],
            issues: vec![],
            unvisited: vec![],
        };
        match self.pe.code(range.begin_rva, range.end_rva) {
            Ok(bytes) => graph.walk(bytes, &self.map, index, targets, budget, x64::decode_typed),
            Err(e) => {
                graph.issues.push(Issue {
                    at_rva: range.begin_rva,
                    reason: format!("{e:#}"),
                });
                graph.unvisited.push(Span {
                    begin_rva: range.begin_rva,
                    end_rva: range.end_rva,
                });
            }
        }
        graph
    }
}

// The trap provides a possible resume PC, not a normal CFG edge. A
// straight-line reload sequence can join by adjacency instead of JMP.
// Return/tail sequences need an independent boundary at their other end.
// The second walk, depth, relocation and SSA checks remain mandatory.
// A second terminal INT3 after a call is a separate trap site. The
// ordinary walk stops at the first trap. Seed the next instruction as
// a resume root so its decode, stack state and exact emission are checked.
fn terminal_trap_pair(g: &Graph, n: usize) -> bool {
    let trap = &g.blocks[n];
    if trap.instructions.len() != 1 || n == 0 {
        return false;
    }
    let prior = &g.blocks[n - 1];
    prior.end_rva == trap.begin_rva
        && prior.instructions.last().is_some_and(|l| {
            let i = &l.instruction;
            i.flow == Flow::Call
                && i.direct_target().is_some()
                && i.modifier.is_none()
                && prior.edges.iter().any(|e| {
                    e.kind == EdgeKind::Continuation
                        && e.resolution == Resolution::Block
                        && e.target_rva == Some(i64::from(trap.begin_rva))
                })
        })
}

fn chained_resume(g: &Graph, mut bytes: &[u8], mut pc: u32, end: u32) -> bool {
    if rejoins_decoded_block(g, bytes, pc) {
        return true;
    }
    if g.blocks
        .binary_search_by_key(&end, |b| b.begin_rva)
        .is_err()
    {
        return false;
    }
    let mut useful = false;
    while !bytes.is_empty() {
        let Ok(i) = x64::decode_typed(bytes, pc) else {
            return false;
        };
        bytes = &bytes[usize::from(i.len)..];
        pc += u32::from(i.len);
        match i.flow {
            Flow::Next => useful |= i.mnemonic != "nop",
            // A direct call can split an otherwise contiguous resume
            // region. The rewalk must still prove the target, continuation
            // and stack depth, just as for calls in the primary region.
            Flow::Call if external_resume_call(g, &i) => useful = true,
            Flow::Return => {
                return bytes.is_empty() && i.mnemonic == "ret" && i.operands.is_empty();
            }
            Flow::Jump if bytes.is_empty() => {
                return i.direct_target().is_some_and(|t| {
                    t < i64::from(g.range.begin_rva) || t >= i64::from(g.range.end_rva)
                });
            }
            _ => return false,
        }
    }
    useful && pc == end
}

fn external_resume_call(g: &Graph, i: &Decoded) -> bool {
    i.flow == Flow::Call
        && i.mnemonic == "call"
        && i.modifier.is_none()
        && i.direct_target()
            .and_then(|t| u32::try_from(t).ok())
            .is_some_and(|t| !(g.range.begin_rva..g.range.end_rva).contains(&t))
}

// Require two anchors: the architectural resume PC and a direct branch
// to an already decoded instruction. No inferred edges out of INT3. The
// caller rewalks this root, which may split the destination block.
fn rejoins_decoded_block(graph: &Graph, mut bytes: &[u8], mut at: u32) -> bool {
    while !bytes.is_empty() {
        let Ok(i) = x64::decode_typed(bytes, at) else {
            return false;
        };
        bytes = &bytes[usize::from(i.len)..];
        at += u32::from(i.len);
        if i.flow == Flow::Next || external_resume_call(graph, &i) {
            continue;
        }
        if i.flow != Flow::Jump || !bytes.is_empty() {
            return false;
        }
        let Some(pc) = i.direct_target().and_then(|t| u32::try_from(t).ok()) else {
            return false;
        };
        let n = graph.blocks.partition_point(|b| b.end_rva <= pc);
        return graph.blocks.get(n).is_some_and(|b| {
            b.instructions
                .binary_search_by_key(&pc, |loc| loc.rva)
                .is_ok()
        });
    }
    false
}

// Check every instruction up to the exact next boundary. No fallthrough,
// calls, relocations, or opaque bytes can be hidden in a trap sequence.
fn trap_sequence(mut bytes: &[u8], mut at: u32) -> Option<Vec<u32>> {
    let mut pcs = Vec::new();
    while !bytes.is_empty() {
        let Ok(i) = x64::decode_typed(bytes, at) else {
            return None;
        };
        if i.flow != Flow::Trap
            || i.modifier.is_some()
            || !(matches!(i.mnemonic, "ud1" | "ud2") || (!pcs.is_empty() && i.mnemonic == "int3"))
            || i.operands.iter().any(|op| {
                matches!(
                    op,
                    x64::Operand::Memory {
                        base: Some("rip" | "eip"),
                        ..
                    }
                )
            })
        {
            return None;
        }
        let Ok(enc) = x64::encode::encode(&i) else {
            return None;
        };
        if enc.bytes.len() != usize::from(i.len) || !bytes.starts_with(&enc.bytes) {
            return None;
        }
        pcs.push(at);
        at += u32::from(i.len);
        bytes = &bytes[enc.bytes.len()..];
    }
    Some(pcs)
}

// MSVC can use two or three operand-size prefixes on a long NOP.
// Limit recognition to the full zero-displacement SIB form, optionally
// preceded by a separately verified NOP. Never strip prefixes from code.
fn long_nop_alignment(bytes: &[u8]) -> bool {
    if bytes.len() > 15 {
        return false;
    }
    let Some(prefix) = bytes.strip_suffix(&[0x66, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]) else {
        return false;
    };
    let leading = prefix.strip_suffix(&[0x66]).unwrap_or(prefix);
    leading.is_empty() || canonical_nops(leading)
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_fh4_alignment.rs"]
mod fh4_alignment_tests;

fn canonical_nops(mut bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    while !bytes.is_empty() {
        let Ok(i) = x64::decode_typed(bytes, 0) else {
            return false;
        };
        if i.mnemonic != "nop" {
            return false;
        }
        let Ok(enc) = x64::encode::anchored(&i) else {
            return false;
        };
        let Some(rest) = bytes.strip_prefix(enc.bytes.as_slice()) else {
            return false;
        };
        bytes = rest;
    }
    true
}

// Keep discovery and edge emission in agreement, including a possible return from each call.
fn successors(rva: u32, inst: &Decoded) -> impl Iterator<Item = (EdgeKind, Option<i64>)> {
    use EdgeKind::*;
    let target = inst.direct_target();
    let next = Some(i64::from(rva) + i64::from(inst.len));
    let (first, second) = match inst.flow {
        Flow::Next => (Some((Fallthrough, next)), None),
        Flow::Jump => (Some((Jump, target)), None),
        Flow::Conditional => (Some((Taken, target)), Some((Fallthrough, next))),
        Flow::Call => (Some((Call, target)), Some((Continuation, next))),
        Flow::Return | Flow::Trap => (None, None),
    };
    first.into_iter().chain(second)
}

impl Graph {
    fn walk(
        &mut self,
        bytes: &[u8],
        map: &ImageMap,
        index: Option<&Discovery>,
        targets: &BTreeSet<u32>,
        budget: usize,
        decode: fn(&[u8], u32) -> Result<Decoded>,
    ) {
        let start = self.range.begin_rva;
        let end = self.range.end_rva;
        let mut pending = BTreeSet::from([start]);
        pending.extend(targets.range(start..end).copied());
        let mut leaders = pending.clone();
        let mut visited = BTreeSet::new();
        let mut decoded = BTreeMap::<u32, Decoded>::new();

        while let Some(at) = pending.pop_first() {
            if !visited.insert(at) {
                continue;
            }
            if visited.len() > budget {
                self.issues.push(Issue {
                    at_rva: at,
                    reason: "instruction budget exceeded".into(),
                });
                break;
            }
            if let Some((&before, previous)) = decoded.range(..at).next_back()
                && before + u32::from(previous.len) > at
            {
                self.issues.push(Issue {
                    at_rva: at,
                    reason: format!("target lies inside the instruction at {before:#x}"),
                });
                continue;
            }
            let offset = (at - start) as usize;
            let inst = match decode(&bytes[offset..], at) {
                Ok(inst) => inst,
                Err(error) => {
                    self.issues.push(Issue {
                        at_rva: at,
                        reason: error.to_string(),
                    });
                    continue;
                }
            };
            let next = at + u32::from(inst.len);
            if let Some((&after, _)) = decoded.range(at..next).next() {
                self.issues.push(Issue {
                    at_rva: at,
                    reason: format!("instruction overlaps previously decoded target {after:#x}"),
                });
                continue;
            }
            // An INT3 resume PC immediately followed by UD2 is an extra
            // decode root, never a normal successor of the breakpoint.
            if self.origin == Origin::FramelessRegion
                && inst.mnemonic == "int3"
                && inst.len == 1
                && bytes[offset + 1..].starts_with(&[0x0f, 0x0b])
            {
                pending.insert(next);
                leaders.insert(next);
            }
            for (_, dest) in successors(at, &inst) {
                if let Some(local) = dest.and_then(|n| u32::try_from(n).ok())
                    && (start..end).contains(&local)
                {
                    if inst.flow != Flow::Next {
                        leaders.insert(local);
                    }
                    pending.insert(local);
                }
            }
            decoded.insert(at, inst);
        }

        // Split after discovery so a backward edge can create a leader in a prior run.
        if let Some(index) = index {
            leaders.extend(index.incoming.range(start..end).copied());
        }
        leaders.retain(|rva| decoded.contains_key(rva));
        let mut cursor = start;
        let mut instructions = Vec::new();
        let mut block_start = start;
        let mut stream = decoded.into_iter().peekable();
        while let Some((rva, instruction)) = stream.next() {
            if rva != cursor {
                self.unvisited.push(Span {
                    begin_rva: cursor,
                    end_rva: rva,
                });
            }
            cursor = rva + u32::from(instruction.len);
            if instructions.is_empty() {
                block_start = rva
            }
            let is_end = instruction.flow != Flow::Next
                || leaders.contains(&cursor)
                || stream.peek().is_none_or(|(next, _)| *next != cursor);
            instructions.push(Located { rva, instruction });
            if is_end {
                let last = instructions.last().unwrap();
                let edges = successors(rva, &last.instruction)
                    .map(|(kind, target_rva)| {
                        let resolution = self.resolve(map, &leaders, target_rva, kind);
                        let slot_rva = match (resolution, last.instruction.operands.first()) {
                            (
                                Resolution::Indirect,
                                Some(x64::Operand::Memory {
                                    base: Some("rip"),
                                    segment: None,
                                    index: None,
                                    displacement,
                                    ..
                                }),
                            ) => cursor.checked_add_signed(*displacement).filter(|r| {
                                r.checked_add(8)
                                    .is_some_and(|end| end <= map.headers.image_size)
                            }),
                            _ => None,
                        };
                        Edge {
                            from_rva: rva,
                            target_owner_rva: None,
                            slot_rva,
                            kind,
                            target_rva,
                            resolution,
                        }
                    })
                    .collect();
                self.blocks.push(Block {
                    begin_rva: block_start,
                    end_rva: cursor,
                    instructions: std::mem::take(&mut instructions),
                    edges,
                });
            }
        }
        if cursor < end {
            self.unvisited.push(Span {
                begin_rva: cursor,
                end_rva: end,
            });
        }
    }

    fn resolve(
        &self,
        map: &ImageMap,
        leaders: &BTreeSet<u32>,
        target: Option<i64>,
        kind: EdgeKind,
    ) -> Resolution {
        let Some(target) = target else {
            return Resolution::Indirect;
        };
        let Ok(rva) = u32::try_from(target) else {
            return Resolution::Invalid;
        };
        if rva == self.range.end_rva
            && matches!(kind, EdgeKind::Fallthrough | EdgeKind::Continuation)
        {
            return Resolution::RangeEnd;
        }
        if (self.range.begin_rva..self.range.end_rva).contains(&rva) {
            return if leaders.contains(&rva) {
                Resolution::Block
            } else {
                Resolution::Undecoded
            };
        }
        if !map
            .headers
            .section(rva)
            .is_some_and(|s| s.executable && rva - s.rva < s.file_size)
        {
            return Resolution::Invalid;
        }
        if map.lookup(rva).is_some() {
            Resolution::OtherRange
        } else {
            Resolution::ExecutableGap
        }
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_padding.rs"]
mod padding_tests;
