//! Evidence-driven entry discovery. Never linearly sweep an executable gap.
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;

use super::{Analyzer, CodeRange, EdgeKind, Graph, Resolution, Span};
use crate::{
    ImageMap,
    x64::{Decoded, Flow, Operand},
};

const MAX_SEEDS: usize = 65_536;
const MAX_WINDOW: u32 = 4096;
const MAX_INDEX: usize = 8_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Origin {
    Runtime,
    LeafCandidate,
    ImportThunk,
    JumpThunk,
    /// A frameless region with validated tail or fault boundaries.
    /// It carries no assertion about return values or the destination ABI.
    FramelessRegion,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Evidence {
    EntryPoint,
    Export,
    DirectCall,
    DirectJump,
    /// Direct tail edge to a complete, independently delimited return slot.
    PaddedTail,
    Handler,
}

#[derive(Debug, Serialize)]
pub struct Candidate {
    pub range: CodeRange,
    pub origin: Origin,
    pub evidence: BTreeSet<Evidence>,
    pub reached: Vec<Span>,
    /// Decode roots only. The original indirect transfer stays unresolved.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub table_roots: BTreeSet<u32>,
}

#[derive(Debug, Serialize)]
pub struct Rejection {
    pub evidence: BTreeSet<Evidence>,
    pub reason: String,
}

#[derive(Debug, Default)]
pub struct Discovery {
    pub candidates: BTreeMap<u32, Candidate>,
    pub rejected: BTreeMap<u32, Rejection>,
    // Populated only from ordinary entry traversal of recorded ranges.
    boundaries: Vec<(u32, u8)>,
    pub(super) incoming: BTreeSet<u32>,
    chain_sources: BTreeMap<u32, Vec<(u32, EdgeKind)>>,
    // Direct, relative calls reached by ordinary recorded-range traversal.
    // A reverse lookup never adds a discovery seed or a runtime target.
    callers: Vec<(u32, u32, u32)>,
    callers_limited: bool,
    shifted_tables: BTreeSet<u32>,
    aligned_tails: BTreeSet<u32>,
    // Ordinary recorded-range evidence only, never populated by re-lifting
    // a speculative region. Keep bounded representatives per destination.
    // Owners only. No additional roots or destinations enter ordinary discovery.
    switch_owners: Vec<u32>,
    gap_edges: BTreeMap<u32, [(u32, u32); 2]>,
}

impl Discovery {
    /// Inferred entries whose index-width proof traversed a shift.
    pub fn shifted_dispatch(&self, entry: u32) -> bool {
        self.shifted_tables.contains(&entry) && self.candidates.contains_key(&entry)
    }

    /// A call through this entry depends on a full padding slot at
    /// the end of a frameless helper, possibly through a thunk chain.
    pub fn aligned_tail_dependency(&self, entry: u32) -> bool {
        self.aligned_tails.contains(&entry) && self.candidates.contains_key(&entry)
    }

    /// True if the bounded reverse call index omitted entries.
    pub fn callers_limited(&self) -> bool {
        self.callers_limited
    }

    pub fn callers(&self, entry: u32) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.callers
            .iter()
            .filter_map(move |&(target, owner, site)| (target == entry).then_some((owner, site)))
    }

    /// All recorded incoming destinations in the span. Only chained
    /// runtime rows retain their sources. An empty list supplies no proof.
    pub fn chained_references(
        &self,
        span: std::ops::Range<u32>,
    ) -> impl Iterator<Item = (u32, &[(u32, EdgeKind)])> {
        self.incoming.range(span).map(|&pc| {
            (
                pc,
                self.chain_sources
                    .get(&pc)
                    .map(Vec::as_slice)
                    .unwrap_or_default(),
            )
        })
    }

    pub fn switch_owners(&self) -> &[u32] {
        &self.switch_owners
    }

    pub fn other_landing(&self, owner: u32, target: u32) -> Option<(u32, u32)> {
        self.gap_edges
            .get(&target)?
            .iter()
            .copied()
            .find(|(from, _)| *from != owner)
    }
    pub fn gap_edge_in(&self, start: u32, end: u32) -> bool {
        self.gap_edges.range(start..end).next().is_some()
    }

    pub fn lookup(&self, rva: u32) -> Option<&Candidate> {
        let (_, c) = self.candidates.range(..=rva).next_back()?;
        (rva < c.range.end_rva
            && c.reached
                .iter()
                .any(|s| (s.begin_rva..s.end_rva).contains(&rva)))
        .then_some(c)
    }

    pub fn classify(&self, map: &ImageMap, target: u32) -> (Resolution, Option<u32>) {
        if let Some(f) = map.lookup(target) {
            let owner = f.range.begin_rva;
            let status = match self
                .boundaries
                .binary_search_by_key(&target, |&(start, _)| start)
            {
                Ok(_) if owner == target => Resolution::OtherRange,
                Ok(_) => Resolution::OtherInstruction,
                Err(i)
                    if i > 0 && {
                        let (at, len) = self.boundaries[i - 1];
                        target - at < u32::from(len)
                    } =>
                {
                    Resolution::InsideInstruction
                }
                Err(_) => Resolution::UnvisitedTarget,
            };
            (status, Some(owner))
        } else if self.candidates.contains_key(&target) {
            (Resolution::InferredEntry, Some(target))
        } else {
            (Resolution::ExecutableGap, None)
        }
    }

    pub(super) fn build(analyzer: &Analyzer<'_>) -> Result<Self> {
        Self::build_bounded(analyzer, MAX_INDEX, MAX_SEEDS)
    }

    pub(super) fn build_bounded(
        analyzer: &Analyzer<'_>,
        max_index: usize,
        max_seeds: usize,
    ) -> Result<Self> {
        let map = analyzer.map();
        let mut result = Self::default();
        let mut seeds = BTreeMap::<u32, BTreeSet<Evidence>>::new();
        let mut seed = |at: u32, source: Evidence| -> Result<()> {
            if at != 0
                && map.lookup(at).is_none()
                && map.headers.section(at).is_some_and(|s| s.executable)
            {
                seeds.entry(at).or_default().insert(source);
                ensure!(
                    seeds.len() <= max_seeds,
                    "gap discovery seed limit exceeded"
                );
            }
            Ok(())
        };
        seed(map.headers.entry_rva, Evidence::EntryPoint)?;
        for &at in map.exports.keys() {
            seed(at, Evidence::Export)?
        }
        for f in &map.functions {
            if let Some(u) = &f.unwind {
                if let Some(at) = u.handler_rva {
                    seed(at, Evidence::Handler)?;
                } else if let Some(parent) = u.chain
                    && let Ok(parents) =
                        crate::analysis::unwind_parents(&analyzer.pe, f.range, parent)
                    && let Some(at) = parents.last().and_then(|(_, info)| info.handler_rva)
                {
                    // The identity map reports invalid chains. Only a valid chain can supply a seed.
                    seed(at, Evidence::Handler)?;
                }
            }
            let g = analyzer.walk_range(f.range.into(), Origin::Runtime, None);
            if g.issues.is_empty()
                && !g.unvisited.is_empty()
                && g.edges()
                    .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
            {
                result.switch_owners.push(f.range.begin_rva);
            }
            result
                .boundaries
                .extend(g.instructions().map(|i| (i.rva, i.instruction.len)));
            ensure!(
                result.boundaries.len() <= max_index,
                "instruction boundary index limit exceeded"
            );
            for edge in g.edges() {
                let Some(at) = edge.target_rva.and_then(|v| u32::try_from(v).ok()) else {
                    continue;
                };
                // Incoming destinations can split reached blocks, never seed the target walk.
                if edge.resolution == Resolution::OtherRange {
                    result.incoming.insert(at);
                    if map
                        .lookup(at)
                        .and_then(|row| row.unwind.as_ref())
                        .is_some_and(|u| u.chain.is_some())
                    {
                        result
                            .chain_sources
                            .entry(at)
                            .or_default()
                            .push((edge.from_rva, edge.kind));
                    }
                    if edge.kind == EdgeKind::Call {
                        if result.callers.len() < MAX_SEEDS {
                            result.callers.push((at, f.range.begin_rva, edge.from_rva));
                        } else {
                            result.callers_limited = true;
                        }
                    }
                }
                if edge.resolution != Resolution::ExecutableGap {
                    continue;
                }
                let evidence = match edge.kind {
                    EdgeKind::Call => Evidence::DirectCall,
                    EdgeKind::Jump => Evidence::DirectJump,
                    _ => continue, // A conditional target alone is weak evidence of a new entry.
                };
                if g.issues.is_empty() {
                    let site = (f.range.begin_rva, edge.from_rva);
                    let origins = result.gap_edges.entry(at).or_insert([site; 2]);
                    if origins[0].0 != site.0 {
                        origins[1] = site;
                    }
                }
                seed(at, evidence)?;
            }
        }
        let mut seeds = seeds.into_iter().peekable();
        let mut pending = BTreeMap::new();
        let mut dependents = BTreeMap::<u32, Vec<u32>>::new();
        let mut total = result.boundaries.len();
        let mut conflict_until = 0;
        let mut extents = BTreeMap::new();
        let fields = std::cell::OnceCell::new();
        while let Some((start, evidence)) = seeds.next() {
            extents.insert(start, start);
            let next = seeds.peek().map_or(u32::MAX, |(next, _)| *next);
            let gap = map
                .gaps
                .get(map.gaps.partition_point(|g| g.end_rva <= start))
                .filter(|g| g.begin_rva <= start);
            let mut dependencies = BTreeSet::new();
            let mut has_return = false;
            let found = (|| -> Result<Candidate> {
                ensure!(
                    start >= conflict_until,
                    "entry cuts through another seed's instruction"
                );
                let gap_end = gap.context("entry outside file-backed gaps")?.end_rva;
                let bound = gap_end.min(start.saturating_add(MAX_WINDOW));
                let end = next.min(bound);
                let range = CodeRange {
                    begin_rva: start,
                    end_rva: end,
                    unwind_rva: None,
                };
                let graph = analyzer.walk_range(range, Origin::FramelessRegion, None);
                let mut table_roots = BTreeSet::new();
                let graph = if let Some((expanded, roots, shifted)) =
                    bounded_gap(analyzer, &graph, &fields, gap_end.min(next))
                {
                    total += graph.instructions().count();
                    if shifted {
                        result.shifted_tables.insert(start);
                    }
                    table_roots = roots;
                    expanded
                } else {
                    graph
                };
                // Include failed walks. A later tail witness must not reinterpret
                // the bytes of a failed seed or a truncated instruction.
                let extent = graph
                    .blocks
                    .iter()
                    .map(|b| b.end_rva)
                    .chain(graph.issues.iter().map(|i| i.at_rva.saturating_add(15)))
                    .max()
                    .unwrap_or(start);
                extents.insert(start, extent);
                total += graph.instructions().count();
                // If a seed bisects a reachable instruction, neither entry is reliable.
                if next < bound {
                    for issue in &graph.issues {
                        if next - issue.at_rva < 15
                            && let Ok(data) = analyzer.pe.code(issue.at_rva, bound)
                            && let Ok(inst) = crate::x64::decode_typed(data, issue.at_rva)
                            && issue.at_rva + u32::from(inst.len) > next
                        {
                            conflict_until = conflict_until.max(issue.at_rva + u32::from(inst.len));
                            bail!("conflicting entry at {next:#x} cuts an instruction");
                        }
                    }
                }
                let screened = result.recognize(analyzer, &graph, &mut dependencies)?;
                // These blocks were reached from the entry or a proved switch arm.
                // The only extra fault root (UD2) cannot contribute a return.
                has_return = graph
                    .instructions()
                    .any(|l| l.instruction.flow == Flow::Return);
                let origin = if table_roots.is_empty() {
                    screened
                } else {
                    Origin::FramelessRegion
                };
                let end_rva = graph
                    .blocks
                    .last()
                    .context("no reached instructions")?
                    .end_rva;
                let reached = graph
                    .blocks
                    .iter()
                    .map(|b| Span {
                        begin_rva: b.begin_rva,
                        end_rva: b.end_rva,
                    })
                    .collect();
                Ok(Candidate {
                    range: CodeRange { end_rva, ..range },
                    origin,
                    evidence: evidence.clone(),
                    reached,
                    table_roots,
                })
            })();
            ensure!(total <= max_index, "gap instruction budget exceeded");
            match found {
                Ok(candidate) if !dependencies.is_empty() => {
                    for &target in &dependencies {
                        dependents.entry(target).or_default().push(start);
                    }
                    pending.insert(start, (candidate, has_return));
                }
                Ok(candidate) => {
                    result.candidates.insert(start, candidate);
                }
                Err(error) => {
                    result.rejected.insert(
                        start,
                        Rejection {
                            evidence,
                            reason: error.to_string(),
                        },
                    );
                }
            }
        }
        // A branch alone is not entry evidence. Some linkers place tiny
        // return helpers in separate, trap-padded slots outside .pdata.
        // Prove the complete slot before using it as a terminal witness.
        for &target in dependents.keys() {
            if extents.len() >= max_seeds {
                break;
            }
            if !target.is_multiple_of(16) || extents.contains_key(&target) {
                continue;
            }
            let Some(candidate) = padded_return(analyzer, target, &extents) else {
                continue;
            };
            let Some(fields) = fields.get_or_init(|| analyzer.loader_fields().ok()) else {
                break;
            };
            if fields
                .range(target.saturating_sub(15)..target + 16)
                .any(|(&r, &w)| r.saturating_add(w) > target - 8)
            {
                continue;
            }
            total += 16;
            ensure!(total <= max_index, "gap instruction budget exceeded");
            extents.insert(target, candidate.range.end_rva);
            result.candidates.insert(target, candidate);
        }
        // Consider only explicit destinations of screened tails. Pending
        // targets are also fences, so two helpers cannot claim the same bytes.
        let tails: BTreeSet<_> = dependents.keys().copied().collect();
        for &target in &tails {
            if extents.len() >= max_seeds {
                break;
            }
            if !target.is_multiple_of(16) || extents.contains_key(&target) {
                continue;
            }
            let next = tails
                .range(target + 1..)
                .next()
                .copied()
                .unwrap_or(u32::MAX);
            let Some(fields) = fields.get_or_init(|| analyzer.loader_fields().ok()) else {
                break;
            };
            let Some((candidate, deps, returns, padded)) =
                result.tail_helper(analyzer, target, next, &extents, fields)
            else {
                continue;
            };
            if padded {
                result.aligned_tails.insert(target);
            }
            total += candidate
                .reached
                .iter()
                .map(|s| (s.end_rva - s.begin_rva) as usize)
                .sum::<usize>();
            ensure!(total <= max_index, "gap instruction budget exceeded");
            extents.insert(target, candidate.range.end_rva);
            if deps.is_empty() {
                result.candidates.insert(target, candidate);
            } else {
                for dep in deps {
                    dependents.entry(dep).or_default().push(target);
                }
                pending.insert(target, (candidate, returns));
            }
        }
        // Keep the source of the boundary evidence through forwarding
        // stubs without changing the liveness proof below.
        let mut work: Vec<_> = result.aligned_tails.iter().copied().collect();
        while let Some(site) = work.pop() {
            for &caller in dependents.get(&site).into_iter().flatten() {
                if result.aligned_tails.insert(caller) {
                    work.push(caller);
                }
            }
        }
        // Every local block already has a path to a local terminal or a
        // tail edge. First propagate real exit witnesses backwards. Then
        // invalidate every predecessor of a missing or exitless dependency.
        // A returning cycle can survive, a closed cycle cannot certify itself.
        let mut ready: Vec<_> = result.candidates.keys().copied().collect();
        ready.extend(
            pending
                .iter()
                .filter_map(|(&pc, (_, ret))| ret.then_some(pc)),
        );
        let mut live = BTreeSet::new();
        while let Some(pc) = ready.pop() {
            if live.insert(pc)
                && let Some(pred) = dependents.get(&pc)
            {
                ready.extend(pred);
            }
        }
        let mut invalid: Vec<_> = dependents
            .keys()
            .filter(|pc| !live.contains(*pc))
            .copied()
            .collect();
        while let Some(dead) = invalid.pop() {
            for pred in dependents.remove(&dead).unwrap_or_default() {
                if live.remove(&pred) {
                    invalid.push(pred);
                }
            }
        }
        for (pc, (candidate, _)) in pending {
            if live.contains(&pc) {
                result.candidates.insert(pc, candidate);
                continue;
            }
            result.rejected.insert(
                pc,
                Rejection {
                    evidence: candidate.evidence,
                    reason: "unverified or cyclic gap transfer".into(),
                },
            );
        }
        Ok(result)
    }

    // Tail-only entries need independent boundaries on both sides. Require
    // file-backed code, alignment padding or a range boundary, and exact
    // coverage between the first and last instruction. No guessed fallthrough.
    fn tail_helper(
        &self,
        a: &Analyzer<'_>,
        start: u32,
        next: u32,
        extents: &BTreeMap<u32, u32>,
        fields: &BTreeMap<u32, u32>,
    ) -> Option<(Candidate, BTreeSet<u32>, bool, bool)> {
        let gaps = &a.map().gaps;
        let gap = gaps.get(gaps.partition_point(|g| g.end_rva <= start))?;
        if start < gap.begin_rva {
            return None;
        }
        let lo = if start == gap.begin_rva {
            start
        } else {
            start.checked_sub(2)?
        };
        if lo < gap.begin_rva
            || !a.code_bytes(lo, start.checked_add(1)?).ok()?[..(start - lo) as usize]
                .iter()
                .all(|&b| b == 0xcc)
            || extents
                .range(..start)
                .next_back()
                .is_some_and(|(&r, &end)| r >= lo || end > lo)
        {
            return None;
        }
        let limit = gap
            .end_rva
            .min(next)
            .min(extents.range(start..).next().map_or(u32::MAX, |(&r, _)| r));
        let range = CodeRange {
            begin_rva: start,
            end_rva: limit.min(start.saturating_add(512)),
            unwind_rva: None,
        };
        let graph = a.walk_range(range, Origin::FramelessRegion, None);
        let mut deps = BTreeSet::new();
        self.recognize(a, &graph, &mut deps).ok()?;
        let end = graph.blocks.last()?.end_rva;
        // An aligned RET may be followed by a complete padding slot.
        // Require the entire slot to be INT3, with no loader fields, and
        // never read across a candidate or runtime boundary.
        let padded = end.is_multiple_of(16) && end != limit;
        let hi = if padded {
            end.checked_add(16)?
        } else {
            end.checked_next_multiple_of(16)?.min(limit)
        };
        if hi < end
            || hi > limit
            || (hi > end && !a.code_bytes(end, hi).ok()?.iter().all(|&b| b == 0xcc))
            || fields
                .range(lo.saturating_sub(7)..hi)
                .any(|(&r, &w)| r.saturating_add(w) > lo)
        {
            return None;
        }
        for span in &graph.unvisited {
            if span.begin_rva < end
                && !a
                    .code_bytes(span.begin_rva, span.end_rva)
                    .ok()?
                    .iter()
                    .all(|&b| b == 0xcc)
            {
                return None;
            }
        }
        let returns = graph
            .instructions()
            .any(|l| l.instruction.flow == Flow::Return);
        Some((
            Candidate {
                range: CodeRange {
                    end_rva: end,
                    ..range
                },
                origin: Origin::FramelessRegion,
                evidence: BTreeSet::from([Evidence::PaddedTail]),
                table_roots: BTreeSet::new(),
                reached: graph
                    .blocks
                    .iter()
                    .map(|b| Span {
                        begin_rva: b.begin_rva,
                        end_rva: b.end_rva,
                    })
                    .collect(),
            },
            deps,
            returns,
            padded,
        ))
    }

    fn recognize(
        &self,
        analyzer: &Analyzer<'_>,
        graph: &Graph,
        dependencies: &mut BTreeSet<u32>,
    ) -> Result<Origin> {
        if let Some(issue) = graph.issues.first() {
            bail!("at {:#x}: {}", issue.at_rva, issue.reason)
        }
        let mut body = graph
            .instructions()
            .filter(|i| !matches!(i.instruction.mnemonic, "endbr64" | "nop"));
        if let Some(first) = body.next()
            && first.instruction.flow == Flow::Jump
            && body.next().is_none()
        {
            let edge = graph
                .edges()
                .find(|e| e.kind == EdgeKind::Jump)
                .context("missing jump edge")?;
            if edge
                .slot_rva
                .is_some_and(|r| analyzer.imports().contains_key(&r))
            {
                return Ok(Origin::ImportThunk);
            }
            if let Some(target) = edge.target_rva.and_then(|v| u32::try_from(v).ok())
                && self.classify(analyzer.map(), target).0 == Resolution::OtherRange
            {
                return Ok(Origin::JumpThunk);
            }
            // Other jumps still need the same exit evidence as a region.
        }

        let mut predecessors = BTreeMap::<u32, Vec<u32>>::new();
        let mut terminals = vec![];
        let mut boundary = false;
        for (n, block) in graph.blocks.iter().enumerate() {
            for loc in &block.instructions {
                let inst = &loc.instruction;
                match inst.flow {
                    Flow::Trap => {
                        let resume_fault = inst.mnemonic == "int3"
                            && inst.len == 1
                            && graph
                                .blocks
                                .get(n + 1)
                                .and_then(|b| b.instructions.first())
                                .is_some_and(|next| {
                                    next.rva == block.end_rva
                                        && next.instruction.mnemonic == "ud2"
                                        && next.instruction.len == 2
                                });
                        ensure!(
                            inst.modifier.is_none()
                                && (matches!(inst.mnemonic, "ud1" | "ud2") || resume_fault),
                            "unsupported trap at {:#x}",
                            loc.rva
                        );
                        terminals.push(block.begin_rva);
                        boundary = true;
                    }
                    Flow::Call => {
                        bail!("{:#x}: {} in candidate", loc.rva, inst.mnemonic)
                    }
                    Flow::Next if !preserves_frame(inst) => {
                        ensure!(
                            region_step(inst),
                            "{:#x}: unverified register or stack effect of {}",
                            loc.rva,
                            inst.mnemonic
                        );
                        // These effects are only screened for fixed-layout
                        // discovery. Do not promote the region to an SSA leaf.
                        boundary = true;
                    }
                    Flow::Return if inst.operands.is_empty() => terminals.push(block.begin_rva),
                    Flow::Return => bail!("{:#x}: return with stack adjustment", loc.rva),
                    _ => {}
                }
            }
            for edge in &block.edges {
                // Only explicit transfers may leave this gap. OtherRange
                // alone includes instruction interiors during discovery.
                let known_exit = match (edge.kind, edge.resolution) {
                    (EdgeKind::Jump | EdgeKind::Taken, Resolution::OtherRange) => edge
                        .target_rva
                        .and_then(|r| u32::try_from(r).ok())
                        .is_some_and(|pc| {
                            self.classify(analyzer.map(), pc).0 == Resolution::OtherRange
                        }),
                    (EdgeKind::Jump, Resolution::Indirect) => edge.slot_rva.is_some_and(|slot| {
                        analyzer.pe.guard_dispatch_slot() == Some(slot)
                            || analyzer.imports().contains_key(&slot)
                            || analyzer.delay_slots.contains(&slot)
                    }),
                    (EdgeKind::Jump | EdgeKind::Taken, Resolution::ExecutableGap) => {
                        let target = u32::try_from(edge.target_rva.context("missing gap target")?)?;
                        dependencies.insert(target);
                        true
                    }
                    _ => false,
                };
                if known_exit {
                    boundary = true;
                    terminals.push(block.begin_rva);
                    continue;
                }
                ensure!(
                    edge.resolution == Resolution::Block,
                    "open exit at {:#x} ({:?})",
                    edge.from_rva,
                    edge.resolution
                );
                let dest = edge.target_rva.context("missing local target")? as u32;
                predecessors.entry(dest).or_default().push(block.begin_rva);
            }
        }
        // A closed local cycle cannot establish an exit.
        let mut seen = BTreeSet::new();
        while let Some(at) = terminals.pop() {
            if seen.insert(at)
                && let Some(prev) = predecessors.remove(&at)
            {
                terminals.extend(prev);
            }
        }
        ensure!(
            !seen.is_empty() && seen.len() == graph.blocks.len(),
            "no reachable terminal from every block"
        );
        Ok(if boundary {
            Origin::FramelessRegion
        } else {
            Origin::LeafCandidate
        })
    }
}

// Only use the switch proof for the local frame and termination checks.
// A case can split the guard, change its predecessors or make a new entry
// into the dispatch. Recompute the same proof after decoding all cases.
fn bounded_gap(
    analyzer: &Analyzer<'_>,
    g: &Graph,
    fields: &std::cell::OnceCell<Option<BTreeMap<u32, u32>>>,
    fence: u32,
) -> Option<(Graph, BTreeSet<u32>, bool)> {
    let mut shifted = false;
    if !g.issues.is_empty() {
        return None;
    }
    let mut roots = BTreeSet::new();
    let mut sites = BTreeMap::new();
    let mut budget = 16384usize;
    // Only a proved table can extend an ordinary window. Never cross
    // the next seeded entry or the file-backed gap boundary.
    let max_end = fence.min(g.range.begin_rva.saturating_add(4 * MAX_WINDOW));
    for b in &g.blocks {
        let [jump] = b.edges.as_slice() else { continue };
        if jump.kind != EdgeKind::Jump
            || jump.resolution != Resolution::Indirect
            || jump.slot_rva.is_some()
        {
            continue;
        }
        if sites.len() >= 32 {
            return None;
        }
        let proof = super::bounds::prove_with_evidence(g, b, &BTreeSet::new(), &mut shifted)?;
        budget = budget.checked_sub(proof.slots)?;
        let end = proof
            .table
            .checked_add(u32::try_from(proof.slots).ok()?.checked_mul(4)?)?;
        let fields = fields
            .get_or_init(|| analyzer.loader_fields().ok())
            .as_ref()?;
        if fields
            .range(proof.table.saturating_sub(7)..end)
            .any(|(&r, &w)| r.saturating_add(w) > proof.table)
        {
            return None;
        }
        let targets: BTreeSet<_> = analyzer
            .survey_relative_slots(proof.table, proof.slots)?
            .into_iter()
            .collect();
        if targets
            .iter()
            .any(|pc| !(g.range.begin_rva..max_end).contains(pc))
        {
            return None;
        }
        roots.extend(targets.iter().copied());
        if roots.len() > 2048 {
            return None;
        }
        sites.insert(jump.from_rva, (proof, targets));
    }
    if roots.is_empty() {
        return None;
    }
    let mut range = g.range;
    if *roots.last()? >= range.end_rva {
        range.end_rva = max_end;
    }
    let mut expanded = analyzer.walk_from(range, g.origin, None, &roots, super::MAX_INSTRUCTIONS);
    if !expanded.issues.is_empty() {
        return None;
    }
    // Check every dispatch against the union of the roots before adding
    // any local edges. A case of one table may bypass another table's guard.
    let mut checked = 0;
    for block in &expanded.blocks {
        let [jump] = block.edges.as_slice() else {
            continue;
        };
        let Some((proof, _)) = sites.get(&jump.from_rva) else {
            continue;
        };
        if jump.kind != EdgeKind::Jump
            || jump.resolution != Resolution::Indirect
            || super::bounds::prove(&expanded, block, &roots)? != *proof
        {
            return None;
        }
        checked += 1;
    }
    if checked != sites.len() {
        return None;
    }
    for block in &mut expanded.blocks {
        let [jump] = block.edges.as_slice() else {
            continue;
        };
        let Some((_, targets)) = sites.get(&jump.from_rva) else {
            continue;
        };
        block.edges = targets
            .iter()
            .map(|&pc| super::Edge {
                from_rva: jump.from_rva,
                kind: EdgeKind::Jump,
                target_rva: Some(i64::from(pc)),
                resolution: Resolution::Block,
                target_owner_rva: Some(g.range.begin_rva),
                slot_rva: None,
            })
            .collect();
    }
    Some((expanded, roots, shifted))
}

fn padded_return(
    analyzer: &Analyzer<'_>,
    start: u32,
    extents: &BTreeMap<u32, u32>,
) -> Option<Candidate> {
    let lo = start.checked_sub(8)?;
    let hi = start.checked_add(16)?;
    let gaps = &analyzer.map().gaps;
    let gap = gaps.get(gaps.partition_point(|g| g.end_rva <= lo))?;
    if gap.begin_rva > lo
        || gap.end_rva < hi
        || extents.range(lo..hi).next().is_some()
        || extents
            .range(..lo)
            .next_back()
            .is_some_and(|(_, end)| *end > lo)
    {
        return None;
    }
    let bytes = analyzer.code_bytes(lo, hi).ok()?;
    if bytes[..8] != [0xcc; 8] {
        return None;
    }
    let mut pc = start;
    loop {
        let inst = crate::x64::decode_typed(&bytes[(pc - lo) as usize..], pc).ok()?;
        let end = pc + u32::from(inst.len);
        if inst.flow == Flow::Return && inst.len == 1 && inst.operands.is_empty() && pc > start {
            if hi - end < 2 || !bytes[(end - lo) as usize..].iter().all(|&b| b == 0xcc) {
                return None;
            }
            return Some(Candidate {
                range: CodeRange {
                    begin_rva: start,
                    end_rva: end,
                    unwind_rva: None,
                },
                origin: Origin::FramelessRegion,
                evidence: BTreeSet::from([Evidence::PaddedTail]),
                table_roots: BTreeSet::new(),
                reached: vec![Span {
                    begin_rva: start,
                    end_rva: end,
                }],
            });
        }
        if inst.flow != Flow::Next
            || inst.modifier.is_some()
            || inst
                .operands
                .iter()
                .any(|op| matches!(op, Operand::Memory { .. }))
            || !(preserves_frame(&inst) || region_step(&inst))
        {
            return None;
        }
        pc = end;
    }
}

// Reject implicit stack effects, unmodeled destinations and writes to nonvolatile
// registers. A successful screen is evidence for a candidate, never proof of ABI safety.
pub fn preserves_frame(inst: &Decoded) -> bool {
    if inst.is_prefetch() {
        return true;
    }
    match inst.mnemonic {
        // These implicit destinations are confined to RAX and RDX. In the
        // one-operand multiply forms the explicit operand is only a source.
        "cbw" | "cwde" | "cdqe" | "cwd" | "cdq" | "cqo" => return true,
        "mul" | "imul" if inst.operands.len() == 1 => return true,
        "nop" | "endbr64" | "pause" | "test" | "cmp" | "bt" | "lfence" | "sfence" | "mfence"
        | "vzeroupper" => {
            return true;
        }
        "mov" | "movzx" | "movsx" | "movsxd" | "lea" | "add" | "sub" | "adc" | "sbb" | "xor"
        | "or" | "and" | "inc" | "dec" | "not" | "neg" | "shl" | "shr" | "sar" | "rol" | "ror"
        | "imul" | "bsf" | "bsr" | "tzcnt" | "lzcnt" | "bswap" | "movss" | "movaps" | "movups"
        | "movd" | "movq" | "pxor" | "xorps" | "xorpd" | "movapd" | "movupd" | "movsd"
        | "movdqa" | "movdqu" | "popcnt" | "bts" | "btr" | "btc" => {}
        name if name.starts_with("cmov") || name.starts_with("set") => {}
        _ => return false,
    }
    safe_destination(inst.operands.first())
}

/// Additional frame screen for an already decoded, fixed-layout region.
/// No claim about memory contents, fault behavior, or callee summaries.
pub fn region_step(inst: &Decoded) -> bool {
    if inst.flow != Flow::Next {
        return false;
    }
    let ops = inst.operands.as_slice();
    let dst = ops.first();
    match inst.mnemonic {
        "vpmovmskb" | "andnps" | "andnpd" | "vandnps" | "hsubps" | "hsubpd" | "pmuludq"
        | "pmaddwd" | "pmaddubsw" | "pmulhrsw" => safe_destination(dst),
        // Both operands are destinations, including the source register
        // of a locked memory XADD. Check partial register names too.
        "xadd" | "xchg" => {
            matches!(ops, [_, Operand::Register { .. }])
                && safe_destination(dst)
                && safe_destination(ops.get(1))
        }
        // On failure the implicit destinations are RAX (and RDX in the
        // paired forms). The explicit replacement register is read only.
        "cmpxchg" | "cmpxchg8b" | "cmpxchg16b" => safe_destination(dst),
        "div" | "idiv" | "ucomiss" | "ucomisd" | "comiss" | "comisd" => true,
        // The following operations have no implicit GPR or nonvolatile
        // vector writes. Check the actual destination (including stores),
        // never grant blanket permission based on an SSE/VEX prefix.
        "ptest" | "rdtsc" | "xgetbv" => true,
        "shld" | "shrd" | "andn" | "bzhi" | "pext" | "pdep" | "shlx" | "shrx" | "sarx" | "rorx"
        | "roundss" | "roundsd" | "roundps" | "roundpd" | "sqrtss" | "sqrtsd" | "sqrtps"
        | "rsqrtss" | "rcpss" | "rsqrtps" | "rcpps" | "sqrtpd" | "cvttpd2dq" | "cvtpd2dq"
        | "cvtps2dq" | "cvttps2dq" | "cvtdq2ps" | "cvtdq2pd" | "cvtps2pd" | "cvtpd2ps"
        | "cvtss2si" | "cvtsd2si" | "cmpss" | "cmpsd" | "cmpps" | "cmppd" | "addps" | "addpd"
        | "subps" | "subpd" | "mulps" | "mulpd" | "divps" | "divpd" | "minps" | "minpd"
        | "maxps" | "maxpd" | "minss" | "minsd" | "maxss" | "maxsd" | "haddps" | "haddpd"
        | "movddup" | "movshdup" | "movsldup" | "movlpd" | "movhpd" | "punpcklbw" | "punpcklwd"
        | "punpckldq" | "punpcklqdq" | "punpckhbw" | "punpckhwd" | "punpckhdq" | "punpckhqdq"
        | "unpcklps" | "unpckhps" | "unpcklpd" | "unpckhpd" | "packssdw" | "packsswb"
        | "packuswb" | "packusdw" | "psllw" | "psrlw" | "psraw" | "psrad" | "psubb" | "psubw"
        | "psubd" | "psubq" | "psubusb" | "psubusw" | "paddb" | "paddw" | "pavgb" | "pavgw"
        | "psadbw" | "pminub" | "pmaxub" | "palignr" | "pmullw" | "pmulld" | "pinsrb"
        | "pinsrw" | "pinsrd" | "pinsrq" | "pextrb" | "pextrw" | "pextrd" | "pextrq"
        | "insertps" | "extractps" | "pmovzxbw" | "pmovzxbd" | "pmovzxwd" | "pmovzxdq"
        | "pmovsxbd" | "pmovsxbw" | "pmovsxwd" | "pmovsxdq" | "vpxor" | "vxorps" | "vxorpd"
        | "vpcmpeqb" | "vpcmpeqw" | "vpcmpeqd" | "vpand" | "vpandn" | "vpor" | "vmovd"
        | "vmovq" | "vmovdqu" | "vmovdqa" | "vmovups" | "vmovaps" | "vmovapd" | "vmovupd"
        | "vmovsd" | "vmovss" | "vbroadcasti128" | "vpbroadcastb" | "vpbroadcastw"
        | "vpbroadcastd" | "vpbroadcastq" | "vbroadcastss" | "vbroadcastsd" => {
            safe_destination(dst)
        }
        // Explicit destination only. Unknown forms remain ineligible.
        "pcmpeqb" | "pcmpeqw" | "pcmpeqd" | "pcmpeqq" | "pcmpgtb" | "pcmpgtw" | "pcmpgtd"
        | "pshufd" | "pshuflw" | "pshufhw" | "pshufb" | "pmovmskb" | "cvtsi2sd" | "cvtsi2ss"
        | "cvttsd2si" | "cvttss2si" | "cvtss2sd" | "cvtsd2ss" | "movmskps" | "movmskpd"
        | "movlps" | "movhps" | "movlhps" | "movhlps" | "mulsd" | "mulss" | "addsd" | "addss"
        | "subss" | "subsd" | "divss" | "divsd" | "shufps" | "shufpd" | "pand" | "pandn"
        | "por" | "andps" | "andpd" | "orps" | "orpd" | "paddd" | "paddq" | "psrld" | "psllq"
        | "psrlq" | "pslld" | "psrldq" | "pslldq" => safe_destination(dst),
        _ => false,
    }
}

fn safe_destination(dst: Option<&Operand>) -> bool {
    match dst {
        Some(Operand::Register { name, .. }) => matches!(
            *name,
            "rax"
                | "eax"
                | "ax"
                | "ah"
                | "al"
                | "rcx"
                | "ecx"
                | "cx"
                | "ch"
                | "cl"
                | "rdx"
                | "edx"
                | "dx"
                | "dh"
                | "dl"
                | "r8"
                | "r8d"
                | "r8w"
                | "r8b"
                | "r9"
                | "r9d"
                | "r9w"
                | "r9b"
                | "r10"
                | "r10d"
                | "r10w"
                | "r10b"
                | "r11"
                | "r11d"
                | "r11w"
                | "r11b"
                | "xmm0"
                | "xmm1"
                | "xmm2"
                | "xmm3"
                | "xmm4"
                | "xmm5"
                | "ymm0"
                | "ymm1"
                | "ymm2"
                | "ymm3"
                | "ymm4"
                | "ymm5"
        ),
        Some(Operand::Memory { base, index, .. }) => {
            !matches!(base, Some("rsp" | "esp")) && !matches!(index, Some("rsp" | "esp"))
        }
        _ => false,
    }
}
