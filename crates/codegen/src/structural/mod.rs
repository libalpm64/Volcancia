//! Fixed-layout machine IR. No SSA, ABI, or memory-value assumptions.
//! Fragments describe additional same-image copies. Original targets stay mapped.
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use volcanica_core::cfg::{ExceptionTable, HandlerIndex};
use volcanica_core::{
    cfg::{Analyzer, EdgeKind, Graph, Origin, Resolution, preserves_frame},
    unwind::RuntimeFunction,
};
use volcanica_x64::{Decoded, Flow, Operand, decode_typed, encode, integer_view};

use volcanica_core::cfg::bounds;
mod cold;
mod discovery;
mod evidence;
mod regions;
mod registers;
pub(crate) use registers::image_base_before;
mod terminal;
pub(crate) use terminal::no_normal_return;
mod unwind_v2;
use discovery::{Boundary, Index, Walk};

const ALL: u64 = (1 << 33) - 1;

/// Masks use x86 encoding order for GPRs, then XMM0..15 and opaque RFLAGS.
#[derive(Serialize, Debug, Default)]
pub struct Live {
    pub block_rva: u32,
    pub live_in: u64,
    pub live_out: u64,
}

pub(crate) fn mask(name: &str, bits: u16) -> u64 {
    if matches!(name, "rip" | "eip") {
        return 0;
    }
    if let Some((id, _)) = integer_view(name, bits) {
        return 1 << id;
    }
    if let Some(id) = name
        .strip_prefix("xmm")
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|i| *i < 16)
    {
        return 1 << (16 + id);
    }
    ALL
}

// Only discard a prior value on a definite full overwrite. Unknown implicit
// operands, calls and externally visible exits keep every tracked value.
pub(crate) fn effects(d: &Decoded) -> (u64, u64) {
    let assign = matches!(
        d.mnemonic,
        "mov"
            | "movsx"
            | "movsxd"
            | "movzx"
            | "lea"
            | "movaps"
            | "movups"
            | "movdqa"
            | "movdqu"
            | "movapd"
            | "movupd"
    );
    let arithmetic = matches!(
        d.mnemonic,
        "add"
            | "sub"
            | "adc"
            | "sbb"
            | "xor"
            | "or"
            | "and"
            | "not"
            | "neg"
            | "inc"
            | "dec"
            | "bswap"
    );
    if !assign
        && !arithmetic
        && !matches!(
            d.mnemonic,
            "cmp" | "test" | "nop" | "endbr64" | "bt" | "jmp"
        )
        && !(d.flow == Flow::Conditional
            && d.mnemonic.starts_with('j')
            && !d.mnemonic.ends_with("cxz"))
    {
        return (ALL, 0);
    }
    let mut uses = 1 << 32;
    let mut defs = 0;
    let zero = matches!(d.mnemonic, "xor" | "sub")
        && d.operands.len() == 2
        && d.operands[0] == d.operands[1];
    for (i, op) in d.operands.iter().enumerate() {
        match *op {
            Operand::Register { name, bits } => {
                let m = mask(name, bits);
                if m == ALL {
                    return (ALL, 0);
                }
                let full = matches!(bits, 32 | 64 | 128);
                if i == 0 && full && (assign || arithmetic) {
                    defs = m
                }
                if !(full && (zero || (assign && i == 0))) {
                    uses |= m
                }
            }
            Operand::Memory {
                base,
                index,
                address_bits,
                ..
            } => {
                for name in [base, index].into_iter().flatten() {
                    uses |= mask(name, address_bits.into())
                }
            }
            _ => {}
        }
    }
    (uses, defs)
}

fn liveness(g: &Graph) -> Result<Vec<Live>> {
    let n = g.blocks.len();
    let mut preds = vec![vec![]; n];
    let mut transfer = Vec::with_capacity(n);
    let mut live = Vec::with_capacity(n);
    for (i, b) in g.blocks.iter().enumerate() {
        let (mut uses, mut defs) = (0, 0);
        for inst in &b.instructions {
            let (read, kill) = effects(&inst.instruction);
            uses |= read & !defs;
            defs |= kill;
        }
        // The exception dispatcher can restore context at an interior PC.
        // Do not offer scratch registers across these non-ordinary edges.
        if g.exception.is_some() {
            uses = ALL;
            defs = 0;
        }
        transfer.push((uses, defs));
        let mut outside = b.edges.is_empty() || g.exception.is_some();
        for edge in &b.edges {
            if edge.resolution != Resolution::Block || edge.kind == EdgeKind::Call {
                outside = true;
                continue;
            }
            let target = edge.target_rva.context("missing local edge")?;
            let dest = g
                .blocks
                .binary_search_by_key(&target, |b| i64::from(b.begin_rva))
                .ok()
                .context("missing successor")?;
            preds[dest].push(i);
        }
        live.push(Live {
            block_rva: b.begin_rva,
            live_in: 0,
            live_out: if outside { ALL } else { 0 },
        });
    }
    let mut queue: VecDeque<_> = (0..n).rev().collect();
    let mut queued = vec![true; n];
    while let Some(i) = queue.pop_front() {
        queued[i] = false;
        let (uses, defs) = transfer[i];
        let input = uses | (live[i].live_out & !defs);
        if input == live[i].live_in {
            continue;
        }
        live[i].live_in = input;
        for &p in &preds[i] {
            if input & !live[p].live_out != 0 {
                live[p].live_out |= input;
                if !queued[p] {
                    queued[p] = true;
                    queue.push_back(p)
                }
            }
        }
    }
    Ok(live)
}

// A relocated slot can preserve redundant prefixes only when the
// independent encoding and the final decode agree with the source.
fn relocated_form(d: &Decoded) -> Option<Vec<u8>> {
    let bytes = match d.mnemonic {
        "nop" if (3..=4).contains(&d.len) => {
            let mut bytes = vec![0x66; usize::from(d.len) - 1];
            bytes.push(0x90);
            bytes
        }
        "push" | "pop" => {
            let mut bytes = encode::prefixed_stack_register(d).ok()?.bytes;
            bytes[0] = 0x48;
            bytes
        }
        _ if d.repeat_width() == Some(2) => {
            let mut bytes = encode::encode(d).ok()?.bytes;
            if !bytes.starts_with(&[0xf3, 0x66]) {
                return None;
            }
            bytes.swap(0, 1);
            bytes
        }
        _ => return None,
    };
    (decode_typed(&bytes, 0).ok()? == *d).then_some(bytes)
}

// Keep landing-only imports out of ordinary discovery. Require an exact
// RIP-relative import thunk, not a name near the target or an arbitrary jump.
pub(crate) fn thunk(a: &Analyzer<'_>, rva: u32) -> Option<u32> {
    let end = rva.checked_add(6)?;
    let bytes = a.code_bytes(rva, end).ok()?;
    if !bytes.starts_with(&[0xff, 0x25]) {
        return None;
    }
    let slot = end.checked_add_signed(i32::from_le_bytes(bytes[2..].try_into().ok()?))?;
    a.imports().contains_key(&slot).then_some(slot)
}

// GCC emits a final NOP after the non-returning resume call so its return
// PC belongs to the same unwind range. Preserve that byte in the copy.
fn padding_call(a: &Analyzer<'_>, g: &Graph, roots: &BTreeSet<u32>) -> Result<Option<(u32, u32)>> {
    let [.., caller, tail] = g.blocks.as_slice() else {
        return Ok(None);
    };
    let [nop] = tail.instructions.as_slice() else {
        return Ok(None);
    };
    if nop.instruction.mnemonic != "nop"
        || nop.instruction.len != 1
        || tail.end_rva != g.range.end_rva
        || caller.end_rva != tail.begin_rva
        || roots.contains(&tail.begin_rva)
        || a.referenced_span(tail.begin_rva, tail.end_rva)?
    {
        return Ok(None);
    }
    let mut incoming = g
        .edges()
        .filter(|e| e.target_rva == Some(i64::from(tail.begin_rva)));
    let Some(edge) = incoming.next() else {
        return Ok(None);
    };
    if edge.kind != EdgeKind::Continuation || incoming.next().is_some() {
        return Ok(None);
    }
    let Some(call) = caller
        .edges
        .iter()
        .find(|e| e.from_rva == edge.from_rva && e.kind == EdgeKind::Call)
    else {
        return Ok(None);
    };
    Ok(call
        .target_rva
        .and_then(|v| u32::try_from(v).ok())
        .map(|target| (tail.begin_rva, target)))
}

fn resume_padding(a: &Analyzer<'_>, g: &Graph, roots: &BTreeSet<u32>) -> Result<Option<u32>> {
    let Some((pc, target)) = padding_call(a, g, roots)? else {
        return Ok(None);
    };
    let slot = thunk(a, target);
    if let Some((dll, "_Unwind_Resume")) = slot
        .and_then(|s| a.imports().get(&s))
        .and_then(|n| n.split_once('!'))
        && dll.eq_ignore_ascii_case("libgcc_s_seh-1.dll")
    {
        return Ok(Some(pc));
    }
    Ok(None)
}

pub struct Image<'a, 'data> {
    analyzer: &'a Analyzer<'data>,
    handlers: HandlerIndex<'a, 'data>,
    fields: BTreeMap<u32, u32>,
    findings: BTreeSet<u32>,
    index: Index,
    cold: cold::ColdIndex,
    siblings: cold::SiblingIndex,
    cleanup: regions::CleanupIndex,
    transfers: std::sync::OnceLock<evidence::Transfers>,
    symbols: BTreeSet<u32>,
    // Cache only owner-independent endpoints. Corroborating transfers
    // and landing alignment remain specific to each caller.
    endpoints: std::sync::RwLock<BTreeMap<u32, bool>>,
}

/// Evidence for preserving an external direct transfer at its exact offset.
/// This certifies a destination boundary, never a signature or its effects.
#[derive(Serialize, Debug)]
pub struct LandingEvidence {
    pub target: u32,
    pub length: u8,
    pub padding_start: u32,
    pub corroborating_edge: Option<(u32, u32)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub forwarding_end: Option<u32>,
}

#[derive(Serialize, Debug)]
pub struct StructuralIr<'data> {
    #[serde(skip)]
    pub(crate) relocated_forms: bool,
    #[serde(skip)]
    unwind_spans: Vec<std::ops::Range<usize>>,
    graph: Graph,
    exception_table: Option<ExceptionTable>,
    /// Extra decode roots only. The copied dispatch still reads its original table.
    disconnected: BTreeSet<u32>,
    landing_import_slots: BTreeMap<u32, u32>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub(crate) landing_evidence: BTreeMap<u32, LandingEvidence>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub(crate) declared_calls: BTreeMap<u32, u32>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub(crate) declared_jumps: BTreeMap<u32, u32>,
    resume_padding: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    terminal_padding: Option<terminal::TerminalPadding>,
    table_roots: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    protected_calls: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub(crate) open_tables: BTreeMap<u32, u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    bounded_sites: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    dispatch_proofs: BTreeMap<u32, bounds::Proof>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    boundary_evidence: BTreeMap<u32, Boundary>,
    live: Vec<Live>,
    image_size: u32,
    padding: u32,
    indirect: usize,
    #[serde(skip)]
    original: &'data [u8],
}

#[derive(Clone, Copy, PartialEq)]
enum Landings {
    Declared,
    Fixed,
    Relocated,
}

impl<'a, 'data> Image<'a, 'data> {
    pub fn new(analyzer: &'a Analyzer<'data>) -> Result<Self> {
        let findings = analyzer
            .map()
            .findings
            .iter()
            .filter_map(|f| f.function_rva)
            .collect();
        Ok(Self {
            analyzer,
            handlers: HandlerIndex::new(analyzer),
            fields: analyzer.loader_fields()?,
            findings,
            index: Index::default(),
            cold: Default::default(),
            siblings: Default::default(),
            cleanup: Default::default(),
            transfers: Default::default(),
            symbols: analyzer.declared_function_entries(),
            endpoints: Default::default(),
        })
    }

    pub(crate) fn verify_declared_entry(&self, pc: u32) -> Result<()> {
        ensure!(self.symbols.contains(&pc), "unverified landing call");
        self.declared_instruction(pc, pc).map(|_| ())
    }

    pub(crate) fn declared_instruction(
        &self,
        entry: u32,
        pc: u32,
    ) -> Result<volcanica_x64::Decoded> {
        ensure!(
            pc >= entry && self.symbols.contains(&entry),
            "missing declared entry"
        );
        self.external_instruction(entry, pc)
    }
    /// Resolve only frame-neutral rel32 chains with an independent
    /// runtime entry. Discovery, relocations and overlapping labels
    /// are checked at each hop by the same walker used for landings.
    pub(crate) fn forwarded_entry(&self, entry: u32) -> Option<u32> {
        if self.analyzer.map().lookup(entry).is_some() {
            return None;
        }
        let target = self.analyzer.forwarding_end(entry).ok()?;
        let row = self.analyzer.map().lookup(target)?;
        (target != entry
            && row.range.begin_rva == target
            && row.unwind.is_some()
            && !self.findings.contains(&target))
        .then_some(target)
    }
    fn external_instruction(&self, entry: u32, pc: u32) -> Result<volcanica_x64::Decoded> {
        let a = self.analyzer;
        let section = a
            .map()
            .headers
            .section(pc)
            .context("missing code section")?;
        // A short instruction may end at the last mapped byte. File
        // alignment padding beyond VirtualSize is never instruction data.
        let available = match section.virtual_size {
            0 => section.file_size,
            size => size.min(section.file_size),
        };
        let limit = section
            .rva
            .checked_add(available)
            .context("code overflow")?
            .min(pc.saturating_add(15));
        let inst = decode_typed(a.code_bytes(pc, limit)?, pc)?;
        let end = pc + u32::from(inst.len);
        ensure!(
            section.rva <= entry
                && (pc..end).all(|byte| a.map().lookup(byte).is_none())
                && self.symbols.range(entry + 1..end).next().is_none()
                && !self
                    .fields
                    .range(pc.saturating_sub(7)..end)
                    .any(|(&r, &w)| r + w > pc),
            "conflicting COFF entry"
        );
        Ok(inst)
    }

    // Only immutable, non-relocated words can constrain a stack index.
    pub(crate) fn constant_word(&self, rva: u32) -> Option<i32> {
        let end = rva.checked_add(4)?;
        if self
            .fields
            .range(rva.saturating_sub(7)..end)
            .any(|(&p, &w)| p + w > rva)
            || self
                .analyzer
                .imports()
                .range(rva.saturating_sub(7)..end)
                .next()
                .is_some()
        {
            return None;
        }
        self.analyzer.relative_word(rva)
    }

    pub fn lift(&self, entry: u32) -> Result<StructuralIr<'data>> {
        self.primary_layout(entry).or_else(|original| {
            let retry = self
                .switch_walk(entry)
                .and_then(|walk| self.finish_walk(entry, walk));
            retry
                .or_else(|_| {
                    self.anchored_walk(entry)
                        .and_then(|walk| self.finish_walk(entry, walk))
                })
                .or_else(|_| {
                    self.partition_walk(entry)
                        .and_then(|walk| self.finish_walk(entry, walk))
                })
                .map_err(|last| last.context(original))
        })
    }
    pub(crate) fn primary_layout(&self, entry: u32) -> Result<StructuralIr<'data>> {
        self.finish_walk(entry, self.walk(entry, false)?)
    }
    fn finish_walk(&self, entry: u32, walk: Walk) -> Result<StructuralIr<'data>> {
        self.finish_checked(entry, walk, false)
    }

    // Only retry an otherwise rejected ordinary layout. Preserve the
    // original structural survey and never promote these edges globally.
    pub(crate) fn verified_partition(
        &self,
        entry: u32,
        stable: bool,
    ) -> Result<StructuralIr<'data>> {
        let walk = if stable {
            self.stable_partition(entry)?
        } else {
            self.entry_partition(entry)?
        };
        self.finish_checked(entry, walk, true)
    }

    pub(crate) fn fixed_layout(&self, entry: u32) -> Result<StructuralIr<'data>> {
        self.lift(entry).or_else(|original| {
            let diagnosis = format!("{original:#}");
            if (diagnosis.contains("missing table evidence")
                || diagnosis.contains("changed dispatch evidence"))
                && let Ok(layout) = self
                    .entry_partition(entry)
                    .and_then(|w| self.finish_checked(entry, w, true))
            {
                return Ok(layout);
            }
            if (diagnosis.contains("missing table evidence")
                || diagnosis.contains("changed dispatch evidence")
                || diagnosis.contains("invalid partition root"))
                && let Ok(layout) = self
                    .stable_partition(entry)
                    .and_then(|w| self.finish_checked(entry, w, true))
            {
                return Ok(layout);
            }
            if !diagnosis.contains("unverified landing call") {
                return Err(original);
            }
            self.walk(entry, false)
                .and_then(|w| self.finish_checked(entry, w, true))
                .or_else(|_| {
                    self.switch_walk(entry)
                        .and_then(|w| self.finish_checked(entry, w, true))
                })
                .or_else(|_| {
                    self.anchored_walk(entry)
                        .and_then(|w| self.finish_checked(entry, w, true))
                })
                .or_else(|_| {
                    self.partition_walk(entry)
                        .and_then(|w| self.finish_checked(entry, w, true))
                })
                .map_err(|_| original)
        })
    }

    fn landing(&self, owner: u32, pc: u32) -> Option<LandingEvidence> {
        self.checked_landing(owner, pc, None)
    }

    fn checked_landing(
        &self,
        owner: u32,
        pc: u32,
        via_stub: Option<(u32, u32)>,
    ) -> Option<LandingEvidence> {
        let a = self.analyzer;
        let disc = a.discovery().ok()?;
        if pc < 16 || disc.lookup(pc).is_some() {
            return None;
        }
        let inst = self.external_instruction(pc, pc).ok()?;
        let end = pc.checked_add(inst.len.into())?;
        if matches!(inst.mnemonic, "int3" | "nop")
            || disc.gap_edge_in(pc + 1, end)
            || disc.candidates.range(pc..end).next().is_some()
            || (end > pc + 1 && a.referenced_span(pc + 1, end).ok()?)
        {
            return None;
        }
        let before = a.code_bytes(pc - 15, pc).ok()?;
        let run = before.iter().rev().take_while(|&&b| b == 0xcc).count() as u32;
        // A smaller alignment alone is never evidence of a function.
        // Require both a different recorded transfer and a boundary.
        // An adjacent runtime row supplies a boundary at 8-byte alignment.
        // At 4-byte alignment also prove the entire leaf or tail transfer. The
        // aligned_end and transfer-conflict checks below still apply.
        let mut other = disc.other_landing(owner, pc).or(via_stub);
        if !pc.is_multiple_of(16) {
            if !pc.is_multiple_of(4) || other.is_none() {
                return None;
            }
            if run == 0 && !pc.is_multiple_of(8) {
                let prev = a.map().lookup(pc - 1)?;
                if prev.range.end_rva != pc {
                    return None;
                }
                self.adjacent_tail(owner, pc)
                    .or_else(|| self.packed_leaf(pc, true).map(|_| ()))?;
            }
        }
        // The last INT3 can be part of the preceding recorded function.
        // Never claim a byte belonging to that range as padding.
        let mut start = pc - run;
        if run > 0
            && let Some(prev) = a.map().lookup(start)
        {
            let boundary = prev.range.end_rva;
            if boundary > pc
                || prev.range.begin_rva == owner
                || prev.unwind.is_none()
                || self.findings.contains(&prev.range.begin_rva)
            {
                return None;
            }
            start = boundary;
        }
        if run == 0 || a.map().lookup(pc - 1).is_some() {
            start = self
                .aligned_end(owner, pc)
                .filter(|&s| pc.is_multiple_of(16) || run != 0 || s == pc)
                .filter(|&s| self.nop_span(s, pc))
                .or_else(|| {
                    if run == 0 && other.is_some() && pc.is_multiple_of(8) {
                        self.packed_boundary(owner, pc)
                    } else {
                        None
                    }
                })?;
        }
        let padding = pc - start;
        if (run == 0 || run != padding)
            && self
                .transfers
                .get_or_init(|| self.transfer_index())
                .conflicts(start, pc, end)
        {
            return None;
        }
        if (padding > 0 && a.referenced_span(start, pc).ok()?)
            || disc.gap_edge_in(start, pc)
            || (start..pc).any(|p| a.map().lookup(p).is_some() || disc.lookup(p).is_some())
            || self
                .fields
                .range(start.saturating_sub(7)..pc)
                .any(|(&r, &w)| r + w > start)
        {
            return None;
        }
        // A full maximum-length run of INT3 bytes synchronizes decoding.
        // Shorter runs need an independently recorded transfer or exact
        // end of the preceding runtime range.
        if padding < 15
            && other.is_none()
            && !a
                .map()
                .lookup(start - 1)
                .is_some_and(|f| f.range.end_rva == start)
        {
            let index = self.transfers.get_or_init(|| self.transfer_index());
            if index.conflicts(start, pc, end) {
                return None;
            }
            other = index.other(owner, pc);
            if other.is_none()
                && !self.preceding_end(owner, start)
                && !(padding > 0
                    && pc.is_multiple_of(16)
                    && self.preceding_leaves(owner, start, pc, index).is_some())
                && !(run == padding
                    && padding > 0
                    && !index.conflicts(pc - 15, pc, end)
                    && self.synchronized_traps(start, pc))
            {
                return None;
            }
        }
        Some(LandingEvidence {
            target: pc,
            length: inst.len,
            padding_start: start,
            corroborating_edge: other,
            forwarding_end: None,
        })
    }

    fn forwarded_landing(&self, owner: u32, pc: u32) -> Option<LandingEvidence> {
        let a = self.analyzer;
        let dst = a.forwarding_end(pc).ok()?;
        if pc == dst || dst == owner {
            return None;
        }
        let disc = a.discovery().ok()?;
        // A second owner's transfer to this exact direct stub also reaches
        // its unique checked endpoint. Never propagate a guessed target or
        // register an entry globally. Keep the emitted transfer to the stub.
        let other = disc.other_landing(owner, pc);
        if !self.known_endpoint(dst) && self.checked_landing(owner, dst, other).is_none() {
            return None;
        }
        Some(LandingEvidence {
            target: pc,
            length: 5,
            padding_start: pc,
            corroborating_edge: other,
            forwarding_end: Some(dst),
        })
    }

    fn known_endpoint(&self, dst: u32) -> bool {
        if let Some(&known) = self.endpoints.read().expect("endpoint index").get(&dst) {
            return known;
        }
        let Some(known) = self.check_endpoint(dst) else {
            return false;
        };
        let mut cache = self.endpoints.write().expect("endpoint index");
        if cache.len() < 262144 {
            cache.insert(dst, known);
        }
        known
    }

    fn check_endpoint(&self, dst: u32) -> Option<bool> {
        let a = self.analyzer;
        let disc = a.discovery().ok()?;
        let declared = a.map().lookup(dst).is_some_and(|f| {
            f.range.begin_rva == dst && f.unwind.is_some() && !self.findings.contains(&dst)
        }) || disc.candidates.contains_key(&dst)
            || self.verify_declared_entry(dst).is_ok();
        let import = thunk(a, dst).is_some()
            && !a.referenced_span(dst + 1, dst + 6).ok()?
            && !disc.gap_edge_in(dst + 1, dst + 6)
            && self.external_instruction(dst, dst).ok()?.len == 6;
        Some(declared || import)
    }

    pub(crate) fn connected_switch(&self, row: RuntimeFunction) -> Result<StructuralIr<'data>> {
        let (g, resumes) = self.analyzer.runtime_graph_with_resumes(&[row])?;
        ensure!(resumes.is_empty(), "switch resume");
        let layout = self.runtime_layout(
            &[row],
            g,
            &resumes,
            (None, Landings::Fixed),
            None,
            BTreeMap::new(),
        )?;
        ensure!(
            !layout.relocation_tables()?.is_empty(),
            "missing switch proof"
        );
        Ok(layout)
    }

    // Some linkers give an inline RVA table its own empty chain record.
    // Never decode that row as an entry, or omit it from relocated xdata.
    // Rebuild from the code rows and require an exact, replayed table extent.
    pub(crate) fn chained_table_layout(
        &self,
        rows: &[RuntimeFunction],
        address_taken: impl Fn(u32) -> bool,
    ) -> Result<(StructuralIr<'data>, BTreeSet<u32>)> {
        let (table, code) = rows.split_last().context("missing table row")?;
        let a = self.analyzer;
        let start = table.begin_rva;
        let end = table.end_rva;
        let tail = a.map().lookup(start).context("missing trailing row")?;
        let u = tail.unwind.as_ref().context("missing table unwind")?;
        ensure!(
            code.last().is_some_and(|r| r.end_rva == start)
                && tail.range == *table
                && u.version == 1
                && u.chain == Some(code[0])
                && u.handler_rva.is_none()
                && u.codes.is_empty()
                && u.prologue_size == 0
                && start.is_multiple_of(4)
                && (4..=65536).contains(&end.saturating_sub(start))
                && !self.findings.contains(&start)
                && !a.referenced_span(start, end)?
                && !(start..end).any(|pc| a.is_indirect_entry(pc) || self.symbols.contains(&pc))
                && code.iter().all(|r| a
                    .map()
                    .lookup(r.begin_rva)
                    .and_then(|f| f.unwind.as_ref())
                    .is_some_and(|u| u.version == 1 && u.handler_rva.is_none())),
            "not a trailing table record"
        );
        let walk = |cases: &BTreeSet<u32>| -> Result<_> {
            let (mut graph, resumes) = a.runtime_graph_with_cases(code, cases)?;
            ensure!(
                graph.issues.is_empty()
                    && graph.range.end_rva == start
                    && !graph.edges().any(|e| e
                        .target_rva
                        .is_some_and(|pc| (i64::from(start)..i64::from(end)).contains(&pc))),
                "transfer into chained table"
            );
            graph.range.end_rva = end;
            if let Some(gap) = graph.unvisited.last_mut().filter(|s| s.end_rva == start) {
                gap.end_rva = end;
            } else {
                graph.unvisited.push(volcanica_core::cfg::Span {
                    begin_rva: start,
                    end_rva: end,
                });
            }
            Ok((graph, resumes))
        };
        let (mut graph, resumes) = walk(&BTreeSet::new())?;
        let roots = code[1..]
            .iter()
            .map(|r| r.begin_rva)
            .chain(resumes.iter().copied())
            .collect();
        let child = match code {
            [parent, child]
                if parent.end_rva == child.begin_rva
                    && !address_taken(child.begin_rva)
                    && !self.symbols.contains(&child.begin_rva)
                    && !resumes.contains(&child.begin_rva)
                    && !a.referenced_span(child.begin_rva, child.begin_rva + 1)? =>
            {
                Some(child.begin_rva)
            }
            _ => None,
        };
        let proofs = self.replay_switches(
            &walk,
            &mut graph,
            &roots,
            &resumes,
            discovery::SwitchMode::ChainedTable(child),
        )?;
        ensure!(
            evidence::covers_table(*table, proofs.values()),
            "unproved trailing switch table"
        );
        a.preserved_dispatch_bytes(&graph, &proofs)?;
        let mut layout =
            self.runtime_layout(code, graph, &resumes, (None, Landings::Fixed), None, proofs)?;
        Self::add_switch_roots(&mut layout)?;
        Ok((layout, resumes))
    }

    fn add_switch_roots(layout: &mut StructuralIr<'_>) -> Result<()> {
        for b in &layout.graph.blocks {
            if !layout.dispatch_proofs.contains_key(&b.begin_rva) {
                continue;
            }
            ensure!(!b.edges.is_empty(), "missing case edges");
            for e in &b.edges {
                ensure!(
                    e.resolution == Resolution::Block && e.kind == EdgeKind::Jump,
                    "incomplete case edges"
                );
                layout
                    .table_roots
                    .insert(u32::try_from(e.target_rva.context("missing case")?)?);
            }
        }
        ensure!(
            !layout
                .graph
                .edges()
                .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect),
            "unverified switch exit"
        );
        Ok(())
    }

    pub(crate) fn chained_layout(
        &self,
        rows: &[RuntimeFunction],
    ) -> Result<(StructuralIr<'data>, BTreeSet<u32>)> {
        let (graph, resumes) = self.analyzer.runtime_graph_with_resumes(rows)?;
        let handler = self
            .analyzer
            .region_cookie_handler(rows[0])
            .ok()
            .map(|c| c.handler_rva);
        let mut layout = self.runtime_layout(
            rows,
            graph,
            &resumes,
            (handler, Landings::Fixed),
            None,
            BTreeMap::new(),
        )?;
        // One unwind row can still contain multiple SSA regions. The
        // structural graph keeps its proven edges for frame propagation.
        // SSA must visit each case even when a register jump ends a block.
        if rows.len() == 1
            && handler.is_none()
            && resumes.is_empty()
            && !layout.has_region_roots()
            && !layout.dispatch_proofs.is_empty()
        {
            Self::add_switch_roots(&mut layout)?;
        }
        ensure!(
            rows.len() > 1 || !resumes.is_empty() || handler.is_some() || layout.has_region_roots(),
            "no separate regions"
        );
        Ok((layout, resumes))
    }

    pub(crate) fn relocated_cookie(
        &self,
        row: RuntimeFunction,
    ) -> Result<(StructuralIr<'data>, BTreeSet<u32>)> {
        let handler = self.analyzer.region_cookie_handler(row)?.handler_rva;
        let (graph, resumes) = self.analyzer.runtime_graph_with_resumes(&[row])?;
        let mut layout = self.runtime_layout(
            &[row],
            graph,
            &resumes,
            (Some(handler), Landings::Relocated),
            None,
            BTreeMap::new(),
        )?;
        layout.relocated_forms = true;
        Ok((layout, resumes))
    }

    pub(crate) fn eh_layout(
        &self,
        row: RuntimeFunction,
        relocating: bool,
    ) -> Result<(
        StructuralIr<'data>,
        BTreeSet<u32>,
        volcanica_core::cfg::SourceHandler,
    )> {
        let mut dispatches = BTreeMap::new();
        let (graph, resumes, proof) = if relocating {
            self.analyzer
                .relative_eh_with_switches(row, &mut |g, resumes, entries, walk| {
                    if !g.unvisited.is_empty()
                        && self
                            .analyzer
                            .preserved_dispatch_bytes(g, &BTreeMap::new())
                            .is_err()
                    {
                        let roots = entries.union(resumes).copied().collect();
                        dispatches = self.runtime_switches(walk, g, &roots, resumes)?;
                    }
                    Ok(())
                })?
        } else {
            self.analyzer.source_eh_graph(row)?
        };
        let layout = self.runtime_layout(
            &[row],
            graph,
            &resumes,
            (Some(proof.handler_rva), Landings::Fixed),
            Some(&proof.scopes),
            dispatches,
        )?;
        Ok((layout, resumes, proof))
    }

    fn runtime_layout(
        &self,
        rows: &[RuntimeFunction],
        mut graph: Graph,
        resumes: &BTreeSet<u32>,
        (handler, mode): (Option<u32>, Landings),
        scopes: Option<&volcanica_core::cfg::ScopeMap>,
        dispatches: BTreeMap<u32, bounds::Proof>,
    ) -> Result<StructuralIr<'data>> {
        let empty = BTreeSet::new();
        let catches = scopes.map_or(&empty, |s| &s.continuations);
        let entry = graph.range.begin_rva;
        let end = graph.range.end_rva;
        ensure!(
            graph.issues.is_empty()
                && rows.iter().all(|r| !self.findings.contains(&r.begin_rva))
                && !self
                    .fields
                    .range(entry.saturating_sub(7)..end)
                    .any(|(&r, &w)| r + w > entry),
            "unsafe chained range"
        );
        let roots: BTreeSet<_> = rows[1..]
            .iter()
            .map(|r| r.begin_rva)
            .chain(resumes.iter().copied())
            .chain(catches.iter().copied())
            .collect();
        let dispatch_proofs = if scopes.is_none()
            && dispatches.is_empty()
            && !graph.unvisited.is_empty()
            && graph
                .edges()
                .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
            && self
                .analyzer
                .preserved_dispatch_bytes(&graph, &BTreeMap::new())
                .is_err()
        {
            self.runtime_switches(
                &|cases| self.analyzer.runtime_graph_with_cases(rows, cases),
                &mut graph,
                &roots,
                resumes,
            )?
        } else {
            dispatches
        };
        // An independently decoded row must also have a real incoming edge.
        let mut reached = BTreeSet::from([entry]);
        reached.extend(catches);
        let mut pending = VecDeque::from_iter(reached.iter().copied());
        while let Some(pc) = pending.pop_front() {
            let i = graph
                .blocks
                .binary_search_by_key(&pc, |b| b.begin_rva)
                .ok()
                .context("missing chain leader")?;
            let b = &graph.blocks[i];
            if resumes.contains(&b.end_rva) && reached.insert(b.end_rva) {
                ensure!(
                    b.instructions
                        .last()
                        .is_some_and(|l| l.instruction.mnemonic == "int3"
                            && l.instruction.flow == Flow::Trap),
                    "missing resume trap"
                );
                pending.push_back(b.end_rva);
            }
            for edge in &graph.blocks[i].edges {
                // A terminal indirect jump must subsequently pass joined
                // RSP and tail-epilogue checks. Never infer local successors.
                if edge.resolution == Resolution::Indirect && edge.kind != EdgeKind::Call {
                    ensure!(
                        edge.kind == EdgeKind::Jump
                            && b.edges.len() == 1
                            && b.instructions
                                .last()
                                .is_some_and(|l| l.instruction.mnemonic == "jmp"
                                    && l.instruction.direct_target().is_none()),
                        "unbounded chained dispatch"
                    );
                }
                if edge.resolution == Resolution::Block {
                    let next = u32::try_from(edge.target_rva.context("missing chain target")?)?;
                    if edge.kind == EdgeKind::Call {
                        // A direct recursive call starts a fresh frame. Its
                        // continuation alone inherits the caller's depth.
                        ensure!(
                            next == entry
                                && b.instructions.last().is_some_and(|i| i.rva == edge.from_rva
                                    && i.instruction.flow == Flow::Call
                                    && i.instruction.direct_target() == Some(i64::from(entry)))
                                && b.edges.iter().any(|e| e.kind == EdgeKind::Continuation
                                    && e.resolution == Resolution::Block
                                    && e.target_rva == Some(i64::from(b.end_rva))),
                            "local chain call"
                        );
                        continue;
                    }
                    if reached.insert(next) {
                        pending.push_back(next);
                    }
                }
            }
        }
        ensure!(
            reached.len() == graph.blocks.len() && roots.is_subset(&reached),
            "disconnected chain"
        );
        let mut roots = roots;
        if scopes.is_none()
            && !graph.unvisited.is_empty()
            && let Err(original) = self
                .analyzer
                .preserved_dispatch_bytes(&graph, &dispatch_proofs)
        {
            let islands = self
                .reconnect(rows, &mut graph, &roots, resumes, &dispatch_proofs)
                .context(original)?;
            roots.extend(islands);
        }
        let layout = self.finish_with_cookie(
            entry,
            Walk {
                graph,
                exception_table: None,
                roots: roots.clone(),
                disconnected: roots,
                table_roots: Default::default(),
                protected_calls: Default::default(),
                open_tables: Default::default(),
                bounded_sites: dispatch_proofs.keys().copied().collect(),
                dispatch_proofs,
            },
            mode,
            handler,
            scopes,
            rows,
        )?;
        Ok(layout)
    }

    fn finish_checked(&self, entry: u32, walk: Walk, fixed: bool) -> Result<StructuralIr<'data>> {
        let mode = if fixed {
            Landings::Fixed
        } else {
            Landings::Declared
        };
        self.finish_with_cookie(entry, walk, mode, None, None, &[])
    }

    pub(crate) fn slot_layout(&self, entry: u32) -> Result<StructuralIr<'data>> {
        self.slot_graph(entry, Landings::Fixed)
    }

    pub(crate) fn relocated_slots(&self, entry: u32) -> Result<StructuralIr<'data>> {
        self.slot_graph(entry, Landings::Relocated)
    }

    fn slot_graph(&self, entry: u32, mode: Landings) -> Result<StructuralIr<'data>> {
        let graph = self.analyzer.relocation_graph(entry)?;
        let end = graph.range.end_rva;
        ensure!(
            graph.issues.is_empty()
                && !graph.blocks.is_empty()
                && graph
                    .instructions()
                    .any(|l| l.instruction.is_system_effect() || l.instruction.is_streaming_store())
                && !self.findings.contains(&entry)
                && !self
                    .fields
                    .range(entry.saturating_sub(7)..end)
                    .any(|(&r, &w)| r + w > entry),
            "incomplete slot layout"
        );
        ensure!(
            self.handlers.table(&graph)?.is_none(),
            "unexpected slot handler"
        );
        let walk = Walk {
            graph,
            exception_table: None,
            roots: Default::default(),
            protected_calls: Default::default(),
            disconnected: Default::default(),
            table_roots: Default::default(),
            open_tables: Default::default(),
            bounded_sites: Default::default(),
            dispatch_proofs: Default::default(),
        };
        self.finish_with_cookie(entry, walk, mode, None, None, &[])
    }

    pub(crate) fn relocated_calls(&self, entry: u32) -> Result<StructuralIr<'data>> {
        let walk = self.walk(entry, false)?;
        ensure!(
            walk.graph.origin == Origin::Runtime
                && walk.graph.exception.is_none()
                && walk.graph.issues.is_empty()
                && walk.roots.is_empty()
                && walk.graph.unvisited.is_empty(),
            "open call layout"
        );
        self.finish_with_cookie(entry, walk, Landings::Relocated, None, None, &[])
    }

    fn finish_with_cookie(
        &self,
        entry: u32,
        walk: Walk,
        mode: Landings,
        handler: Option<u32>,
        scopes: Option<&volcanica_core::cfg::ScopeMap>,
        rows: &[RuntimeFunction],
    ) -> Result<StructuralIr<'data>> {
        let a = self.analyzer;
        let Walk {
            mut graph,
            exception_table,
            roots,
            disconnected,
            table_roots,
            protected_calls,
            open_tables,
            bounded_sites,
            dispatch_proofs,
        } = walk;
        let end = graph.range.end_rva;
        let padding = if let Some(scopes) = scopes {
            ensure!(
                mode == Landings::Fixed && handler.is_some(),
                "unexpected FH4 placement"
            );
            a.preserved_eh_gaps(&graph, scopes, &dispatch_proofs)?
        } else {
            a.preserved_dispatch_bytes(&graph, &dispatch_proofs)?
        };
        let mut landing_evidence = BTreeMap::new();
        let mut landing_import_slots = BTreeMap::new();
        let mut declared_calls = BTreeMap::new();
        let mut declared_jumps = BTreeMap::new();
        let resume_padding = if exception_table.is_some() {
            resume_padding(a, &graph, &roots)?
        } else {
            None
        };
        let terminal_padding = if resume_padding.is_none() {
            terminal::check(a, &graph, &roots)?
        } else {
            None
        };
        let boundary_evidence = self.resolve_boundaries(&mut graph, true)?;
        let mut indirect = 0;
        for edge in graph.edges() {
            match edge.resolution {
                Resolution::Block
                | Resolution::OtherRange
                | Resolution::OtherInstruction
                | Resolution::InferredEntry => {}
                Resolution::Indirect => indirect += 1,
                Resolution::ExecutableGap
                    if matches!(edge.kind, EdgeKind::Call | EdgeKind::Jump | EdgeKind::Taken) =>
                {
                    let pc = u32::try_from(edge.target_rva.context("missing call destination")?)?;
                    if let Some(slot) = thunk(a, pc) {
                        landing_import_slots.insert(edge.from_rva, slot);
                    } else if mode != Landings::Declared
                        && !self.symbols.contains(&pc)
                        && let Some(proof) = self
                            .landing(entry, pc)
                            .or_else(|| self.forwarded_landing(entry, pc))
                            .or_else(|| {
                                if mode == Landings::Relocated && edge.kind == EdgeKind::Call {
                                    let packed = if handler.is_some() {
                                        self.isolated_call(entry, pc)
                                    } else {
                                        self.packed_call(entry, pc)
                                    };
                                    packed.or_else(|| self.padded_call(entry, pc))
                                } else {
                                    None
                                }
                            })
                    {
                        landing_evidence.insert(edge.from_rva, proof);
                    } else {
                        self.verify_declared_entry(pc).map_err(|error| {
                            anyhow::anyhow!("site {:#x} to {pc:#x}", edge.from_rva).context(error)
                        })?;
                        if edge.kind == EdgeKind::Call {
                            declared_calls.insert(edge.from_rva, pc);
                        } else {
                            declared_jumps.insert(edge.from_rva, pc);
                        }
                    }
                }
                Resolution::RangeEnd
                    if edge.kind == EdgeKind::Fallthrough
                        && Some(edge.from_rva)
                            == resume_padding
                                .or_else(|| terminal_padding.as_ref().map(|t| t.site_rva)) =>
                {
                    continue;
                }
                other => bail!("unverified edge {other:?}"),
            }
            if matches!(edge.kind, EdgeKind::Fallthrough | EdgeKind::Continuation) {
                ensure!(edge.resolution == Resolution::Block, "external fallthrough");
            }
        }
        let mut unwind_spans = Vec::new();
        if let Some(record) = a.map().lookup(entry) {
            ensure!(!self.findings.contains(&entry), "metadata finding");
            let u = record.unwind.as_ref().context("missing unwind")?;
            ensure!(
                matches!(u.version, 1 | 2)
                    && u.chain.is_none()
                    && u.handler_rva == exception_table.as_ref().map(|t| t.handler_rva).or(handler),
                "handler, chain or versioned epilogue"
            );
            if rows.len() > 1 {
                ensure!(
                    rows.iter().all(|r| a
                        .map()
                        .lookup(r.begin_rva)
                        .and_then(|f| f.unwind.as_ref())
                        .is_some_and(|v| v.version == u.version)),
                    "mixed chain versions"
                );
            }
            if u.version == 2 {
                unwind_spans = unwind_v2::verify(&graph, u, a, rows)?;
            }
            let boundary = |offset: u8| {
                offset == 0
                    || graph
                        .instructions()
                        .any(|i| i.rva - entry + u32::from(i.instruction.len) == u32::from(offset))
            };
            ensure!(
                boundary(u.prologue_size)
                    && u.codes
                        .iter()
                        .all(|c| c.end_offset <= u.prologue_size && boundary(c.end_offset)),
                "invalid unwind boundary"
            );
        } else {
            ensure!(
                matches!(
                    graph.origin,
                    Origin::ImportThunk
                        | Origin::JumpThunk
                        | Origin::LeafCandidate
                        | Origin::FramelessRegion
                ) && graph.instructions().all(|i| {
                    let d = &i.instruction;
                    matches!(d.flow, Flow::Return | Flow::Conditional | Flow::Jump)
                        || (graph.origin == Origin::FramelessRegion
                            && d.flow == Flow::Trap
                            && matches!(d.mnemonic, "ud1" | "ud2" | "int3"))
                        || (d.flow == Flow::Next && preserves_frame(d))
                        || (graph.origin == Origin::FramelessRegion
                            && volcanica_core::cfg::region_step(d))
                }),
                "unverified frameless range"
            );
        }
        Self::verify_intervals(&graph, &exception_table)?;
        let original = a.code_bytes(entry, end)?;
        let live = liveness(&graph)?;
        Ok(StructuralIr {
            relocated_forms: false,
            unwind_spans,
            exception_table,
            landing_import_slots,
            landing_evidence,
            declared_calls,
            declared_jumps,
            resume_padding,
            terminal_padding,
            disconnected,
            table_roots,
            protected_calls,
            open_tables,
            bounded_sites,
            dispatch_proofs,
            boundary_evidence,
            graph,
            live,
            original,
            image_size: a.map().headers.image_size,
            padding,
            indirect,
        })
    }
}

#[derive(Debug, Serialize)]
pub struct Reference {
    pub source_rva: u32,
    pub relocated_rva: u32,
    pub target_rva: u32,
    pub kind: &'static str,
}

#[derive(Debug, Serialize)]
pub struct Fragment {
    pub begin_rva: u32,
    pub end_rva: u32,
    pub runtime: Option<RuntimeFunction>,
    /// When present, the linker must place this record before obtaining .pdata.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pending_unwind: Option<Vec<u8>>,
    /// Required placement when the pending record contains image-relative self references.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pending_unwind_rva: Option<u32>,
    pub exception_table: Option<ExceptionTable>,
    pub references: Vec<Reference>,
    pub encoded: usize,
    pub retained: usize,
    pub indirect: usize,
    pub changed: usize,
    #[serde(skip)]
    pub bytes: Vec<u8>,
}

impl Fragment {
    pub fn bind_unwind(&self, rva: u32) -> Result<RuntimeFunction> {
        let bytes = self.pending_unwind.as_ref().context("no pending record")?;
        ensure!(
            rva.is_multiple_of(4)
                && self
                    .pending_unwind_rva
                    .is_none_or(|required| required == rva)
                && rva >= self.end_rva
                && rva.checked_add(u32::try_from(bytes.len())?).is_some(),
            "invalid unwind placement"
        );
        Ok(RuntimeFunction {
            begin_rva: self.begin_rva,
            end_rva: self.end_rva,
            unwind_rva: rva,
        })
    }

    /// A single .pdata row for a linker. The source .xdata stays in place.
    pub fn pdata(&self) -> Option<[u8; 12]> {
        let r = self.runtime.as_ref()?;
        let mut bytes = [0; 12];
        for (dst, val) in
            bytes
                .as_chunks_mut::<4>()
                .0
                .iter_mut()
                .zip([r.begin_rva, r.end_rva, r.unwind_rva])
        {
            dst.copy_from_slice(&val.to_le_bytes());
        }
        Some(bytes)
    }
}

impl StructuralIr<'_> {
    pub(crate) fn terminal_site(&self) -> Option<u32> {
        self.terminal_padding.as_ref().map(|t| t.site_rva)
    }
    pub(crate) fn cleanup_resume(&self) -> Option<u32> {
        self.resume_padding
    }

    pub(crate) fn into_tail_graph(self) -> (Graph, BTreeSet<u32>, BTreeMap<u32, u32>) {
        (self.graph, self.bounded_sites, self.open_tables)
    }

    pub fn graph(&self) -> &Graph {
        &self.graph
    }
    pub fn live(&self) -> &[Live] {
        &self.live
    }

    /// Append-only placement. The caller owns section allocation and linking.
    pub fn relocate(&self, begin_rva: u32) -> Result<Fragment> {
        self.emit_slots(begin_rva, None)
    }

    pub(crate) fn inherited_roots(
        &self,
        rows: &[RuntimeFunction],
        resumes: &BTreeSet<u32>,
    ) -> BTreeSet<u32> {
        self.disconnected
            .difference(resumes)
            .copied()
            .filter(|&pc| !rows.iter().any(|r| r.begin_rva == pc))
            .collect()
    }

    pub(crate) fn relocation_tables(&self) -> Result<&BTreeMap<u32, bounds::Proof>> {
        ensure!(
            !self.has_region_roots()
                && self.open_tables.is_empty()
                && self.terminal_site().is_none()
                && self.bounded_sites.len() == self.dispatch_proofs.len()
                && self
                    .dispatch_proofs
                    .keys()
                    .all(|k| self.bounded_sites.contains(k)),
            "open relocation layout"
        );
        Ok(&self.dispatch_proofs)
    }

    pub(crate) fn has_region_roots(&self) -> bool {
        !self.disconnected.is_empty() || !self.table_roots.is_empty()
    }

    pub(crate) fn lift_region_ssa(&self) -> Result<volcanica_ir::RegionSsa> {
        let mut roots = self.disconnected.clone();
        roots.extend(&self.table_roots);
        volcanica_ir::lift_regions(&self.graph, roots)
    }

    pub(crate) fn lift_exception_ssa(&self) -> Result<volcanica_ir::ExceptionSsa> {
        let mut roots = self.disconnected.clone();
        roots.extend(&self.table_roots);
        roots.extend(&self.protected_calls);
        volcanica_ir::lift_exception_regions(
            &self.graph,
            self.exception_table
                .as_ref()
                .context("missing exception table")?,
            roots,
        )
    }

    pub(crate) fn emit_slots(
        &self,
        begin_rva: u32,
        selected: Option<&BTreeMap<u32, Decoded>>,
    ) -> Result<Fragment> {
        ensure!(begin_rva >= self.image_size, "destination overlaps image");
        self.encode_slots(begin_rva, selected)
    }

    /// No arbitrary in-image destination. Every instruction must have a
    /// selected form and the resulting source span must be unchanged.
    pub(crate) fn source_slots(&self, forms: &BTreeMap<u32, Decoded>) -> Result<Fragment> {
        let f = self.encode_slots(self.graph.range.begin_rva, Some(forms))?;
        ensure!(
            f.retained == 0
                && f.changed == 0
                && f.encoded == forms.len()
                && f.bytes == self.original,
            "nonidentity source placement"
        );
        Ok(f)
    }

    fn encode_slots(
        &self,
        begin_rva: u32,
        selected: Option<&BTreeMap<u32, Decoded>>,
    ) -> Result<Fragment> {
        let range = self.graph.range;
        let delta = begin_rva - range.begin_rva;
        ensure!(delta.is_multiple_of(16), "destination changes alignment");
        let end_rva = range
            .end_rva
            .checked_add(delta)
            .context("destination overflow")?;
        let pending_unwind = self
            .exception_table
            .as_ref()
            .map(|t| t.relocated_unwind(begin_rva))
            .transpose()?
            .flatten();
        let mut out = Fragment {
            begin_rva,
            end_rva,
            runtime: range
                .unwind_rva
                .filter(|_| pending_unwind.is_none())
                .map(|unwind_rva| RuntimeFunction {
                    begin_rva,
                    end_rva,
                    unwind_rva,
                }),
            pending_unwind,
            pending_unwind_rva: None,
            exception_table: self.exception_table.clone(),
            references: vec![],
            encoded: 0,
            retained: 0,
            indirect: self.indirect,
            changed: 0,
            bytes: self.original.to_vec(),
        };
        let mut covered = self.padding;
        let mut image_loads = BTreeMap::new();
        let mut image_tables = BTreeMap::new();
        for p in self.dispatch_proofs.values() {
            if let Some(load) = p.image_load {
                ensure!(
                    image_loads.insert(load, p.table).is_none(),
                    "duplicate table load"
                );
                image_tables.insert(p.table, p.slots);
                if let Some((pc, _)) = p.remap {
                    ensure!(
                        image_loads
                            .insert(pc, p.table + 4 * p.slots as u32)
                            .is_none(),
                        "duplicate byte remap load"
                    );
                }
            }
        }
        for p in self.dispatch_proofs.values() {
            ensure!(
                p.image_load.is_some() || !image_tables.contains_key(&p.table),
                "mixed table formats"
            );
        }
        for inst in self.graph.instructions() {
            let pc = inst.rva;
            let new_pc = pc + delta;
            let d = match selected {
                Some(forms) => {
                    let form = forms.get(&pc).context("missing SSA selection")?;
                    ensure!(form == &inst.instruction, "SSA slot differs at {pc:#x}");
                    form
                }
                None => &inst.instruction,
            };
            let len = u32::from(d.len);
            let offset = (pc - range.begin_rva) as usize;
            let dst = &mut out.bytes[offset..offset + len as usize];
            let mut desired = d.clone();
            let mut fixup = None;
            if let Some(table) = image_loads.remove(&pc) {
                let [_, Operand::Memory { displacement, .. }] = desired.operands.as_mut_slice()
                else {
                    bail!("lost RVA table load")
                };
                let target = table
                    .checked_add(delta)
                    .context("table displacement overflow")?;
                let slot = dst
                    .last_chunk_mut::<4>()
                    .context("missing table displacement")?;
                ensure!(
                    *slot == table.to_le_bytes() && u32::try_from(*displacement)? == table,
                    "wrong table displacement"
                );
                *displacement = i32::try_from(target)?;
                *slot = target.to_le_bytes();
                out.changed += usize::from(delta != 0);
                out.references.push(Reference {
                    source_rva: pc,
                    relocated_rva: new_pc,
                    target_rva: target,
                    kind: "image_table",
                });
            }
            for op in &mut desired.operands {
                let (target, kind) = match op {
                    Operand::Relative {
                        target_rva,
                        encoded_bits,
                        displacement,
                    } => {
                        let old = u32::try_from(*target_rva)?;
                        ensure!(
                            d.flow != Flow::Call || old != pc + len,
                            "call materializes PC"
                        );
                        let local = (range.begin_rva..range.end_rva).contains(&old);
                        let target = if local {
                            ensure!(
                                self.graph
                                    .blocks
                                    .binary_search_by_key(&old, |b| b.begin_rva)
                                    .is_ok(),
                                "non-block local target"
                            );
                            old + delta
                        } else {
                            old
                        };
                        *target_rva = target.into();
                        *displacement = relative(new_pc + len, target, *encoded_bits)?;
                        fixup = Some((*displacement, *encoded_bits));
                        (target, if local { "local" } else { "external" })
                    }
                    Operand::Memory {
                        base: Some("eip"), ..
                    } => bail!("address-size override"),
                    Operand::Memory {
                        base: Some("rip"),
                        displacement,
                        ..
                    } => {
                        let target = u32::try_from(i64::from(pc + len) + i64::from(*displacement))?;
                        ensure!(target < self.image_size, "ambiguous RIP reference");
                        // Only rebase the isolated LEA of a bounded
                        // LEA/MOVSXD/ADD/JMP whose entire table and all arms
                        // move by this same delta. Other local pointers may
                        // escape and remain ineligible.
                        let target = if (range.begin_rva..range.end_rva).contains(&target) {
                            let block = self
                                .graph
                                .blocks
                                .partition_point(|b| b.begin_rva <= pc)
                                .checked_sub(1)
                                .and_then(|i| self.graph.blocks.get(i))
                                .context("missing switch owner")?;
                            ensure!(
                                self.dispatch_proofs
                                    .get(&block.begin_rva)
                                    .is_some_and(|p| p.table == target)
                                    && bounds::inline_base(block, target) == Some(pc),
                                "ambiguous RIP reference"
                            );
                            target.checked_add(delta).context("inline table overflow")?
                        } else {
                            target
                        };
                        *displacement = relative(new_pc + len, target, 32)?;
                        fixup = Some((*displacement, 32));
                        (target, "rip")
                    }
                    _ => continue,
                };
                out.references.push(Reference {
                    source_rva: pc,
                    relocated_rva: new_pc,
                    target_rva: target,
                    kind,
                });
            }
            // Match the original form first. Never canonicalize prefixes or
            // substitute a different instruction in a prologue or epilogue.
            let candidates = [
                encode::encode,
                encode::anchored,
                encode::size_before_lock,
                encode::selected,
                encode::wide_displacement,
                encode::prefixed_stack_register,
                encode::wide_transfer,
            ];
            let encoded = candidates
                .into_iter()
                .take(if selected.is_some() {
                    candidates.len()
                } else {
                    3
                })
                .find_map(|emit| {
                    let source = emit(d).ok()?;
                    if source.bytes != self.original[offset..offset + len as usize] {
                        return None;
                    }
                    if desired == *d {
                        return Some(source.bytes);
                    }
                    let moved = emit(&desired).ok()?;
                    if moved.bytes.len() != dst.len() || moved.field != source.field {
                        return None;
                    }
                    Some(moved.bytes)
                });
            let encoded = encoded.or_else(|| {
                if !self.relocated_forms || selected.is_none() || delta == 0 || desired != *d {
                    return None;
                }
                let bytes = relocated_form(d)?;
                (bytes == self.original[offset..offset + len as usize]).then_some(bytes)
            });
            if let Some((value, bits)) = fixup {
                let (decoded, field) = volcanica_x64::decode_with_pc_field(dst, pc)?;
                ensure!(decoded == *d, "source mismatch");
                let start = field.context("missing PC field")?;
                let width = usize::from(bits / 8);
                let field = dst
                    .get_mut(start..start + width)
                    .context("invalid displacement field")?;
                let replacement = &value.to_le_bytes()[..width];
                out.changed += usize::from(field != replacement);
                field.copy_from_slice(replacement);
            }
            if let Some(bytes) = encoded {
                ensure!(bytes == dst, "encoder changed non-displacement bytes");
                dst.copy_from_slice(&bytes);
                out.encoded += 1;
            } else {
                ensure!(selected.is_none(), "no exact SSA encoding at {pc:#x} ({d})");
                out.retained += 1;
            }
            ensure!(
                volcanica_x64::decode_slot(dst, new_pc)? == desired,
                "relocated instruction mismatch at {pc:#x}"
            );
            covered += len;
        }
        ensure!(covered == end_rva - begin_rva, "incomplete range");
        ensure!(image_loads.is_empty(), "unselected RVA table load");
        // Only proved table words are eligible for a data relocation.
        // Check every source RVA again, including duplicate case labels.
        for (&base, &count) in &image_tables {
            for n in 0..count {
                let site = base + 4 * n as u32;
                let start = (site - range.begin_rva) as usize;
                let word = &mut out.bytes[start..start + 4];
                let old = u32::from_le_bytes(word[..].try_into()?);
                ensure!(
                    self.graph
                        .blocks
                        .binary_search_by_key(&old, |b| b.begin_rva)
                        .is_ok(),
                    "missing RVA case"
                );
                let target = old.checked_add(delta).context("RVA case overflow")?;
                word.copy_from_slice(&target.to_le_bytes());
                out.changed += usize::from(delta != 0);
                out.references.push(Reference {
                    source_rva: site,
                    relocated_rva: site + delta,
                    target_rva: target,
                    kind: "image_case",
                });
            }
        }
        for span in &self.unwind_spans {
            ensure!(
                out.bytes[span.clone()] == self.original[span.clone()],
                "changed v2 unwind span"
            );
        }
        for span in &self.graph.unvisited {
            let lo = (span.begin_rva - range.begin_rva) as usize;
            let hi = (span.end_rva - range.begin_rva) as usize;
            let mut start = lo;
            for (&base, &count) in image_tables.range(span.begin_rva..span.end_rva) {
                let pos = (base - range.begin_rva) as usize;
                ensure!(
                    start <= pos
                        && pos + 4 * count <= hi
                        && out.bytes[start..pos] == self.original[start..pos],
                    "invalid table boundary"
                );
                start = pos + 4 * count;
            }
            ensure!(
                out.bytes[start..hi] == self.original[start..hi],
                "changed preserved gap"
            );
        }
        Ok(out)
    }
}

fn relative(end: u32, target: u32, bits: u8) -> Result<i32> {
    let diff = i64::from(target) - i64::from(end);
    match bits {
        8 => Ok(i8::try_from(diff).context("rel8 overflow")?.into()),
        32 => Ok(i32::try_from(diff).context("rel32 overflow")?),
        _ => bail!("unsupported displacement width"),
    }
}

pub(crate) fn trap_sibling(a: &Analyzer<'_>, owner: u32, target: u32) -> Option<()> {
    cold::sibling_roots(a, owner)
        .contains(&target)
        .then_some(())
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/structural.rs"]
mod tests;
