//! Infer a minimum Win64 stack footprint from a callee and check it against
//! every discovered direct call. No runtime binding or source types inferred.
use super::*;
use cfg::{EdgeKind, Resolution};
use std::collections::VecDeque;

// Bits 0..95 correspond to caller RSP+32..127 and callee entry RSP+40..135.
type Mask = u128;
pub(super) mod binding;
mod context;
mod home_calls;
mod incoming;
pub(super) use incoming::{positive_adjustments, rbp_setup};
mod landings;
mod outgoing;
pub(super) mod switches;
pub use context::{
    EntryFlow, EntryInventory, EntryOrigin, GlobalContext, IncomingWord, OutputProbe, Transition,
    WordState,
};

pub(super) fn bytes(start: i32, width: u16) -> Mask {
    let lo = start.clamp(0, 96);
    let hi = start.saturating_add(i32::from(width)).clamp(0, 96);
    (1u128 << hi) - (1u128 << lo)
}

pub(super) fn ranges(mask: Mask) -> Vec<std::ops::Range<u32>> {
    let mut result = vec![];
    let mut bits = mask;
    while bits != 0 {
        let start = bits.trailing_zeros();
        let len = (bits >> start).trailing_ones();
        result.push(start + 40..start + 40 + len);
        bits &= !(((1u128 << len) - 1) << start);
    }
    result
}

#[derive(Debug, Serialize)]
pub struct CallerEvidence {
    /// RVA of a verified register target materialization, if applicable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_definition: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via_stub: Option<u32>,
    pub caller_rva: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub handler_rva: Option<u32>,
    pub site_rva: u32,
    pub allocation: Option<u32>,
    /// Half-open byte ranges relative to the callee's entry RSP.
    pub missing: Vec<std::ops::Range<u32>>,
    pub blocker: Option<&'static str>,
}

#[derive(Debug, Serialize)]
pub struct StackContract {
    pub entry_rva: u32,
    /// Highest accessed slot, counting the four register positions.
    pub minimum_slots: u8,
    pub required: Vec<std::ops::Range<u32>>,
    pub callers: Vec<CallerEvidence>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub tail_callers: Vec<TailEvidence>,
    pub blocker: Option<&'static str>,
}

impl StackContract {
    /// Check a separately supplied Win64 scalar signature against every
    /// accessed byte, excluding padding inside narrow argument slots.
    /// This does not establish that any particular caller obeys the signature.
    pub fn covered_by_parameters(&self, widths: &[u8]) -> bool {
        let slots = usize::from(self.minimum_slots);
        (5..=16).contains(&slots)
            && (slots..=16).contains(&widths.len())
            && !self.required.is_empty()
            && self.required.iter().all(|span| {
                span.start >= 40
                    && span.start < span.end
                    && span.end <= 8 + 8 * slots as u32
                    && span.clone().all(|byte| {
                        let width = widths[(byte as usize - 8) / 8];
                        matches!(width, 1 | 2 | 4 | 8) && byte % 8 < u32::from(width)
                    })
            })
    }
}

#[derive(Debug, Serialize)]
pub struct TailEvidence {
    pub site_rva: u32,
    pub caller: StackContract,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub declared_widths: Option<Vec<u8>>,
}

#[derive(Debug)]
struct Site {
    definition: Option<u32>,
    handler: Option<u32>,
    owner: u32,
    pc: u32,
    allocation: Option<u32>,
    written: Mask,
    blocker: Option<&'static str>,
}

/// Bind the caller index to the same immutable image used for compilation.
pub struct CallerIndex<'a, 'image> {
    image: &'a Analyzer<'image>,
    verified: BTreeMap<u32, WriteReview>,
    sites: BTreeMap<u32, Vec<Site>>,
    // Preserve the original target for consumers that require an
    // immediate edge. Only byte-mask contracts follow these relays.
    relays: BTreeMap<u32, BTreeSet<u32>>,
    // Defer rebuilding switch and chained layouts until an unbound
    // relocated function needs evidence for its incoming slots.
    home_candidates: BTreeSet<u32>,
    home_calls: std::sync::OnceLock<BTreeMap<u32, home_calls::Evidence>>,
    materialized: BTreeSet<u32>,
    // Object-field addresses discovered in a proven leaf initializer are
    // only witnesses for conditional ABI pairing, never direct call sites.
    stored_callbacks: BTreeSet<u32>,
    alternate: BTreeSet<u32>,
    transfers: BTreeMap<u32, Vec<(u32, u32)>>,
}

impl<'a, 'image> CallerIndex<'a, 'image> {
    pub(super) fn stored_callback(&self, entry: u32) -> bool {
        self.stored_callbacks.contains(&entry)
    }
    pub(super) fn sole_transfer(&self, entry: u32) -> Option<(u32, u32)> {
        let mut found = match self.transfers.get(&entry).map(Vec::as_slice) {
            None => None,
            Some([edge]) => Some(*edge),
            _ => return None,
        };
        // Generic decoding can stop at the first BND branch. Only the
        // exact, independently checked comparator can supply that edge.
        // Do not turn this evidence into an ordinary argument contract.
        for f in &self.image.map().functions {
            let row = f.range;
            if row.begin_rva.checked_add(33) != Some(row.end_rva)
                || !self.image.matches_code(row.begin_rva, &[0x48, 0x3b, 0x0d])
                || !self.image.matches_code(row.begin_rva + 7, &[0xf2])
            {
                continue;
            }
            let pc = row.end_rva - 5;
            if self.image.cookie_failure_jump(row.begin_rva) != Some(pc) {
                continue;
            }
            let code = self.image.code_bytes(pc, row.end_rva).ok()?;
            let jump = volcanica_x64::decode_typed(code, pc).ok()?;
            if jump.direct_target() == Some(i64::from(entry)) {
                let edge = (row.begin_rva, pc);
                if found.is_some_and(|other| other != edge) {
                    return None;
                }
                found = Some(edge);
            }
        }
        found
    }

    pub fn build(image: &'a Analyzer<'image>) -> Result<Self> {
        Self::with_layout(image, &crate::structural::Image::new(image)?)
    }

    pub(super) fn with_layout(
        image: &'a Analyzer<'image>,
        layout: &crate::structural::Image<'_, 'image>,
    ) -> Result<Self> {
        let mut index = Self {
            image,
            verified: BTreeMap::new(),
            sites: BTreeMap::new(),
            relays: BTreeMap::new(),
            home_candidates: Default::default(),
            home_calls: Default::default(),
            materialized: BTreeSet::new(),
            stored_callbacks: BTreeSet::new(),
            alternate: BTreeSet::new(),
            transfers: BTreeMap::new(),
        };
        let mut stubs = image.indirect_jump_stubs().clone();
        let handlers = cfg::HandlerIndex::new(image);
        let inferred = &image.discovery()?.candidates;
        let entries = image
            .map()
            .functions
            .iter()
            .map(|f| f.range.begin_rva)
            .chain(inferred.keys().copied());
        for owner in entries {
            let g = switches::extend(image, image.at(owner)?);
            // caller_switches certifies every gap with preserved_dispatch_bytes.
            // Keep the actual spans for the delayed prologue boundary check.
            let dispatch = layout.caller_switches(&g);
            let verified_dispatch = dispatch.is_some();
            let g = dispatch.unwrap_or(g);
            let (g, landing) = if g.exception.is_some()
                && let Ok((expanded, entries)) = landings::recover(image, &handlers, &g)
            {
                (expanded, Some(entries))
            } else {
                (g, None)
            };
            // An independently decoded address materialization is evidence
            // for conditional ABI pairing only. It never binds a call site.
            if g.origin == cfg::Origin::Runtime && g.issues.is_empty() {
                for block in &g.blocks {
                    if let Some(fields) = binding::stored_callbacks(image, &g, block) {
                        index.stored_callbacks.extend(fields);
                    }
                }
                for loc in g.instructions() {
                    if let Some(target) = binding::materialized_entry(loc)
                        && target != owner
                    {
                        match image.map().lookup(target) {
                            Some(row) if row.range.begin_rva == target => {
                                index.materialized.insert(target);
                            }
                            None if image.matches_code(target, &[0xe9])
                                && layout
                                    .forwarded_entry(target)
                                    .is_some_and(|end| end != owner) =>
                            {
                                stubs.insert(target);
                            }
                            _ => {}
                        }
                    }
                }
            }
            if g.origin == cfg::Origin::LeafCandidate
                && g.issues.is_empty()
                && g.unvisited.is_empty()
                && g.exception.is_none()
                && inferred.get(&owner).is_some_and(|c| {
                    c.evidence.contains(&cfg::Evidence::DirectCall)
                        || c.evidence.contains(&cfg::Evidence::DirectJump)
                })
            {
                for block in &g.blocks {
                    index
                        .stored_callbacks
                        .extend(binding::leaf_fields(image, block));
                }
            }
            // A row-local walk can stop before the case that installs a
            // callback. Only the joined, replayed switch may expose it.
            if g.origin == cfg::Origin::Runtime
                && !g.unvisited.is_empty()
                && g.edges()
                    .any(|e| e.resolution == Resolution::Indirect && e.kind == EdgeKind::Jump)
                && let Some(parent) = image
                    .map()
                    .lookup(owner)
                    .and_then(|r| r.unwind.as_ref()?.chain)
                && parent.end_rva == owner
            {
                let mut rows = vec![parent];
                while let Some(child) = image.map().lookup(rows.last().unwrap().end_rva)
                    && child.range.begin_rva == rows.last().unwrap().end_rva
                    && child
                        .unwind
                        .as_ref()
                        .is_some_and(|u| u.chain == Some(parent))
                    && rows.len() < 16
                {
                    rows.push(child.range);
                }
                if let Ok((body, _)) = layout.joined_image_layout(&rows) {
                    let joined = body.graph();
                    for block in &joined.blocks {
                        if let Some(target) = binding::case_field(joined, block)
                            && image
                                .map()
                                .lookup(target)
                                .is_some_and(|r| r.range.begin_rva == target)
                        {
                            index.stored_callbacks.insert(target);
                        }
                    }
                }
            }
            if g.origin == cfg::Origin::Runtime
                && !g.unvisited.is_empty()
                && let Some(u) = image.map().lookup(owner).and_then(|r| r.unwind.as_ref())
                && ((g.exception.is_some() && u.chain.is_some())
                    || g.edges()
                        .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect))
            {
                index.home_candidates.insert(owner);
            }
            let mut calls = Vec::new();
            for e in g.edges() {
                let Some(target) = e.target_rva.and_then(|t| u32::try_from(t).ok()) else {
                    continue;
                };
                if e.kind == EdgeKind::Call {
                    calls.push((target, e.from_rva, None));
                } else if e.resolution != Resolution::Block {
                    index.alternate.insert(target);
                    index
                        .transfers
                        .entry(target)
                        .or_default()
                        .push((owner, e.from_rva));
                }
            }
            // Require an exact register definition along the incoming path.
            // A slot reference or Guard CF dispatch is not a callee binding.
            for block in &g.blocks {
                if let Some((target, site, definition)) = binding::reaching_call(image, &g, block)
                    && !calls.iter().any(|&(_, pc, _)| pc == site)
                {
                    calls.push((target, site, Some(definition)));
                }
            }
            if calls.is_empty() {
                continue;
            }
            let evidence = analyze_outgoing(image, &g, landing.as_ref(), verified_dispatch);
            for (target, pc, definition) in calls {
                let mut site = Site {
                    definition,
                    handler: landing.as_ref().map(|l| l.handler),
                    owner,
                    pc,
                    allocation: None,
                    written: 0,
                    blocker: None,
                };
                match &evidence {
                    Ok((allocation, mask)) => {
                        site.allocation = Some(*allocation);
                        if let Some(&Some(written)) = mask.get(&pc) {
                            site.written = written;
                        } else {
                            site.blocker = Some("unverified stack state");
                        }
                    }
                    Err(_) => site.blocker = Some("unverified caller frame"),
                }
                if !index.sites.contains_key(&target)
                    && let Some(end) = layout.forwarded_entry(target)
                {
                    index.relays.entry(end).or_default().insert(target);
                }
                index.sites.entry(target).or_default().push(site);
            }
        }
        for stub in stubs {
            if let Some(end) = layout.forwarded_entry(stub)
                && binding::single_relay(stub, image.code_bytes(stub, stub.saturating_add(5))?, end)
                && [stub, end].iter().all(|pc| {
                    !image.map().exports.contains_key(pc)
                        && image.map().headers.entry_rva != *pc
                        && !index.alternate.contains(pc)
                        && !index.sites.contains_key(pc)
                })
                && !index.relays.contains_key(&end)
            {
                index.materialized.insert(end);
            }
        }
        Ok(index)
    }

    /// Keep the four-register path unchanged. A stack-bounds failure alone
    /// enables the wider diagnostic pass. Successful inference includes its
    /// evidence. Withheld candidates return evidence and no fragment.
    pub fn compile(&self, entry: u32) -> Result<(Option<Independent>, Option<StackContract>)> {
        self.attempt(entry, compile_independent)
    }

    pub fn compile_with_tails(
        &self,
        entry: u32,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        self.attempt(entry, compile_with_tails)
    }

    pub fn compile_with_boundaries(
        &self,
        entry: u32,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        self.compile_indexed(entry, None)
    }

    fn input_mask(probe: &Independent) -> Result<Mask> {
        let mut required = 0;
        for tail in &probe.tails {
            for range in &tail.required {
                required |= bytes(range.start as i32 - 40, (range.end - range.start) as u16);
            }
        }
        for access in &probe.stack_accesses {
            if access.entry_offset >= 40 {
                required |= bytes(access.entry_offset - 40, access.bytes);
            }
        }
        // A memory-indirect call reads its operand at the boundary, so it
        // does not appear among the ordinary body load/store events.
        for call in &probe.calls {
            if let ExternalTarget::Memory {
                operand:
                    Operand::Memory {
                        base: Some(base),
                        index: None,
                        displacement,
                        ..
                    },
            } = call.target
            {
                let Some(base_offset) = probe.frame.entry_base(base) else {
                    continue;
                };
                let offset = base_offset
                    .checked_add(displacement)
                    .context("call slot overflow")?;
                if offset > 32 {
                    ensure!(
                        (40..=128).contains(&offset),
                        "call slot outside argument bounds"
                    );
                    required |= bytes(offset - 40, 8);
                }
            }
        }
        ensure!(required != 0, "no incoming stack footprint");
        Ok(required)
    }

    /// Preserve the linkage obligation. A successful body alone does not
    /// certify that any caller provided the required stack bytes.
    pub(super) fn compile_unbound(
        &self,
        entry: u32,
        index: &RangeCompiler<'_, '_>,
    ) -> Result<(Independent, StackContract)> {
        let (contract, report) = match self.attempt_incoming(entry, &BTreeMap::new(), Some(index)) {
            Ok((None, Some(contract))) => (contract, None),
            Ok(_) => bail!("no open contract"),
            Err(e) => {
                let report = e
                    .downcast::<Unproved>()?
                    .report
                    .filter(|r| r.complete && r.stop.is_none() && !r.unresolved.is_empty())
                    .context("incomplete memory report")?;
                let (None, Some(contract)) = self.attempt(entry, |a, at, n| {
                    independent::compile_indexed(
                        a,
                        at,
                        n,
                        true,
                        true,
                        Evidence {
                            paired_reads: Some(&report.unresolved),
                            ..Evidence::default()
                        },
                        Some(index),
                    )
                })?
                else {
                    bail!("no open contract")
                };
                (contract, Some(report))
            }
        };
        ensure!(
            contract.blocker == Some("no independent direct caller")
                && contract.callers.is_empty()
                && contract.tail_callers.is_empty(),
            "incoming transfer requires proof"
        );
        let mut body = independent::compile_indexed(
            self.image,
            entry,
            contract.minimum_slots,
            true,
            true,
            Evidence {
                paired_reads: report.as_ref().map(|r| &r.unresolved),
                ..Evidence::default()
            },
            Some(index),
        )?;
        ensure!(
            ranges(Self::input_mask(&body)?) == contract.required,
            "changed incoming footprint"
        );
        if report.is_some() {
            body.memory_equivalence
                .as_mut()
                .context("missing memory certificate")?
                .initialization = report;
        }
        Ok((body, contract))
    }

    pub(super) fn compile_indexed(
        &self,
        entry: u32,
        index: Option<&RangeCompiler<'_, '_>>,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        let original = match self.attempt_incoming(entry, &BTreeMap::new(), index) {
            Ok(result) => return Ok(result),
            Err(e) => e,
        };
        let Some(report) = original
            .downcast_ref::<Unproved>()
            .and_then(|u| u.report.as_deref())
            .filter(|p| p.complete && p.stop.is_none() && !p.unresolved.is_empty())
        else {
            return Err(original);
        };
        // Retry on this immutable image only. The diagnostic narrows eligibility,
        // never certifies an access. Re-run caller inference including the
        // minimum-width compile rather than returning the wide probe.
        let retry = self.attempt(entry, |a, at, n| {
            independent::compile_indexed(
                a,
                at,
                n,
                true,
                true,
                Evidence {
                    paired_reads: Some(&report.unresolved),
                    ..Evidence::default()
                },
                index,
            )
        });
        match retry {
            Ok((Some(mut body), contract)) => {
                let error = original.downcast::<Unproved>()?;
                let proof = body
                    .memory_equivalence
                    .as_mut()
                    .context("missing memory certificate")?;
                proof.initialization = error.report;
                Ok((Some(body), contract))
            }
            Ok((None, contract)) => Err(original.context(format!(
                "memory equivalence: {}",
                contract
                    .and_then(|c| c.blocker)
                    .unwrap_or("missing caller evidence")
            ))),
            Err(e) => Err(original.context(format!("memory equivalence: {e:#}"))),
        }
    }

    /// Combine an explicit Win64 declaration with the same paired-read
    /// certificate used for binary-only compilation. Never override a
    /// discovered caller, an alternate entry or an incomplete traversal.
    pub fn compile_declared_reads(
        &self,
        entry: u32,
        widths: &[u8],
    ) -> Result<Option<(Independent, StackContract)>> {
        let err = match self.attempt(entry, compile_with_boundaries) {
            Err(err) => err,
            Ok(_) => return Ok(None),
        };
        let Ok(unproved) = err.downcast::<Unproved>() else {
            return Ok(None);
        };
        let Some(report) = unproved
            .report
            .filter(|r| r.complete && r.stop.is_none() && !r.unresolved.is_empty())
        else {
            return Ok(None);
        };
        let paired = |a: &Analyzer<'_>, at, n| {
            independent::compile(
                a,
                at,
                n,
                true,
                true,
                Evidence {
                    paired_reads: Some(&report.unresolved),
                    ..Evidence::default()
                },
            )
        };
        let Ok((None, Some(contract))) = self.attempt(entry, paired) else {
            return Ok(None);
        };
        if contract.blocker != Some("no independent direct caller")
            || !contract.callers.is_empty()
            || !contract.covered_by_parameters(widths)
        {
            return Ok(None);
        }
        let mut body = paired(self.image, entry, contract.minimum_slots)?;
        body.memory_equivalence
            .as_mut()
            .context("missing declared memory certificate")?
            .initialization = Some(report);
        Ok(Some((body, contract)))
    }

    /// Validate a single image's sorted declarations before specializing
    /// the caller. Inferred argument bounds remain mandatory.
    pub fn compile_with_callbacks(
        &self,
        entry: u32,
        callbacks: &[CallbackContract],
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        self.attempt(entry, |a, e, n| compile_with_callbacks(a, e, n, callbacks))
    }

    /// Observed pairs are (one-based register argument, byte offset).
    /// Only independently verified facts can reach compilation on this image.
    pub fn review_writes(
        &mut self,
        entry: u32,
        candidates: &BTreeSet<(u8, i32)>,
    ) -> Result<&WriteReview> {
        ensure!(
            candidates.len() <= 16384
                && candidates
                    .iter()
                    .all(|(arg, n)| (1..=4).contains(arg) && (0..4096).contains(n)),
            "invalid write candidates"
        );
        let proof = outputs::paths::review(self.image, entry, candidates);
        self.verified.insert(entry, proof);
        Ok(&self.verified[&entry])
    }

    /// Retry an unresolved function using this index's checked output bytes.
    pub fn compile_reviewed(
        &self,
        entry: u32,
        callbacks: &[CallbackContract],
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        self.compile_evidence(entry, callbacks, false, None)
    }

    /// Trace missing stack bytes backward and retry with targeted path refinement.
    pub fn compile_demanded(
        &self,
        entry: u32,
        callbacks: &[CallbackContract],
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        self.compile_evidence(entry, callbacks, true, None)
    }

    fn compile_evidence(
        &self,
        entry: u32,
        callbacks: &[CallbackContract],
        demand: bool,
        probe: Option<(u32, &CallbackContract)>,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        for c in callbacks {
            c.validate()?;
        }
        ensure!(
            callbacks.windows(2).all(|w| w[0].site < w[1].site),
            "unordered callback declarations"
        );
        self.attempt(entry, |a, k, n| {
            independent::compile(
                a,
                k,
                n,
                true,
                true,
                Evidence {
                    callbacks,
                    demand,
                    paired_reads: None,
                    probe,
                    verified: (!demand).then_some(&self.verified),
                },
            )
        })
    }

    pub(super) fn attempt(
        &self,
        entry: u32,
        compile: impl Fn(&Analyzer<'_>, u32, u8) -> Result<Independent>,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        match compile(self.image, entry, 4) {
            Ok(body) => Ok((Some(body), None)),
            Err(e) if e.is::<slots::StackBounds>() => {
                let (contract, body) = self.infer_mode(entry, compile)?;
                Ok((body, Some(contract)))
            }
            Err(e) => Err(e),
        }
    }

    /// The initial wide bound is diagnostic. Only return a fragment after
    /// validating the caller evidence and recompiling with the minimum bound.
    pub fn infer(&self, entry: u32) -> Result<(StackContract, Option<Independent>)> {
        self.infer_mode(entry, compile_independent)
    }
    // Both selectors must discharge exactly the same incoming byte mask.
    pub(super) fn stack_contract(&self, entry: u32, required: Mask) -> StackContract {
        self.contract_for_extent(entry, required, required)
    }

    pub(super) fn contract_for_extent(
        &self,
        entry: u32,
        extent: Mask,
        required: Mask,
    ) -> StackContract {
        debug_assert_eq!(required & !extent, 0);
        let minimum_slots = 4 + (Mask::BITS - extent.leading_zeros()).div_ceil(8) as u8;
        let mut callers = Vec::new();
        let targets =
            std::iter::once(entry).chain(self.relays.get(&entry).into_iter().flatten().copied());
        for (target, s) in targets.flat_map(|target| {
            self.sites
                .get(&target)
                .into_iter()
                .flatten()
                .map(move |s| (target, s))
        }) {
            let missing = required & !s.written;
            let blocker = s.blocker.or_else(|| {
                if s.allocation.unwrap_or_default() < 8 * u32::from(minimum_slots) {
                    Some("insufficient outgoing space")
                } else if missing != 0 {
                    Some("missing outgoing bytes")
                } else {
                    None
                }
            });
            callers.push(CallerEvidence {
                target_definition: s.definition,
                via_stub: (target != entry).then_some(target),
                caller_rva: s.owner,
                handler_rva: s.handler,
                site_rva: s.pc,
                allocation: s.allocation,
                missing: ranges(missing),
                blocker,
            });
        }
        let map = self.image.map();
        let blocker = if map.exports.contains_key(&entry) || entry == map.headers.entry_rva {
            Some("public entry")
        } else if self.alternate.contains(&entry)
            || self.relays.get(&entry).is_some_and(|rs| {
                rs.iter().any(|r| {
                    self.alternate.contains(r)
                        || map.exports.contains_key(r)
                        || map.headers.entry_rva == *r
                })
            })
        {
            Some("alternate incoming transfer")
        } else if !callers.iter().any(|c| c.caller_rva != entry) {
            Some("no independent direct caller")
        } else {
            callers.iter().find_map(|c| c.blocker)
        };
        StackContract {
            entry_rva: entry,
            minimum_slots,
            required: ranges(required),
            callers,
            tail_callers: Vec::new(),
            blocker,
        }
    }

    fn infer_mode(
        &self,
        entry: u32,
        compile: impl Fn(&Analyzer<'_>, u32, u8) -> Result<Independent>,
    ) -> Result<(StackContract, Option<Independent>)> {
        let probe = compile(self.image, entry, 16)?;
        let required = Self::input_mask(&probe)?;
        let contract = self.stack_contract(entry, required);
        let blocker = contract.blocker;
        let minimum_slots = contract.minimum_slots;
        drop(probe);
        let body = if blocker.is_none() {
            Some(compile(self.image, entry, minimum_slots)?)
        } else {
            None
        };
        Ok((contract, body))
    }
}

type CallStates = BTreeMap<u32, Option<Mask>>;

/// A MinGW stack probe leaves RAX and RSP intact on return. Check the
/// complete instruction stream including both branch destinations. Symbol
/// names and a matching allocation alone are insufficient.
pub(super) fn probe_size(a: &Analyzer<'_>, g: &cfg::Graph) -> Result<u32> {
    probe_setup(a, g, false)
}
pub(super) fn fixed_probe(a: &Analyzer<'_>, g: &cfg::Graph) -> Result<u32> {
    // Fixed emission also checks the exact unwind operations and slots.
    probe_setup(a, g, true)
}

fn aliased_fixed_probe(a: &Analyzer<'_>, g: &cfg::Graph) -> Option<u32> {
    let row = a.map().lookup(g.range.begin_rva)?;
    let u = row.unwind.as_ref()?;
    if u.handler_rva.is_none() {
        return homes::aliased_probe(g, u);
    }
    // An ordinary GS handler can include its cookie initialization in
    // SizeOfProlog. Validate the setup up to the allocation, then require
    // the original handler and exact cookie load, mix and slot store.
    let mut physical = u.clone();
    physical.prologue_size = u.codes.first()?.end_offset;
    if physical.prologue_size >= u.prologue_size {
        return None;
    }
    physical.handler_rva = None;
    physical.exception_handler = false;
    physical.termination_handler = false;
    let bytes = homes::aliased_probe(g, &physical)?;
    let probe = allocate::Probe {
        bytes,
        call: g.blocks.first()?.instructions.last()?.rva,
        subtract: g.blocks.get(1)?.begin_rva,
    };
    super::joined::cookie_frame(a, g, u, Some(probe)).ok()?;
    Some(bytes)
}

fn probe_setup(a: &Analyzer<'_>, g: &cfg::Graph, allow_prefix: bool) -> Result<u32> {
    probe_setup_at(a, g, allow_prefix, 0)
}

// The caller must also prove the entry split and its two successors.
pub(super) fn guarded_probe(a: &Analyzer<'_>, g: &cfg::Graph) -> Result<u32> {
    probe_setup_at(a, g, true, 1)
}

fn probe_setup_at(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    allow_prefix: bool,
    start: usize,
) -> Result<u32> {
    use Operand::*;
    let first = g.blocks.get(start).context("empty probe frame")?;
    let (call, setup) = first
        .instructions
        .split_last()
        .context("missing probe call")?;
    let mut size = None;
    for item in setup {
        let i = &item.instruction;
        match (i.mnemonic, i.operands.as_slice()) {
            ("push", _) => {}
            (
                "mov",
                [
                    Register {
                        name: "eax",
                        bits: 32,
                    },
                    Immediate { raw, .. },
                ],
            ) if size.is_none() => size = Some(u32::try_from(*raw)?),
            _ if allow_prefix
                && size.is_none()
                && (homes::argument(item, None).is_some()
                    || homes::scalar_home(item).is_some()
                    || (i.mnemonic == "mov"
                        && i.modifier.is_none()
                        && matches!(i.operands.as_slice(), [base_mem!("rsp", 8|16|24|32, 64), src @ Register {bits:64,..}]
                            if reg_num(*src).is_some_and(nonvolatile)))
                    || (i.mnemonic == "lea"
                        && matches!(
                            i.operands.as_slice(),
                            [
                                Register {
                                    name: "rbp",
                                    bits: 64
                                },
                                base_mem!("rsp", _, _)
                            ]
                        ))) => {}
            _ if start == 0 && allow_prefix && size.is_none() => {
                size = aliased_fixed_probe(a, g);
                ensure!(size.is_some(), "unexpected probe setup");
                break;
            }
            _ => bail!("unexpected probe setup"),
        }
    }
    ensure!(
        call.instruction.flow == Flow::Call,
        "not a stack probe call"
    );
    let target = u32::try_from(call.instruction.direct_target().context("indirect probe")?)?;
    // Import-free incremental links may interpose a checked direct-jump
    // stub. Match the complete helper body but preserve the actual call.
    let target = a.forwarding_end(target)?;
    checked_probe_body(a, target)?;
    let next = first.end_rva;
    let bytes = size.context("missing probe size")?;
    ensure!(
        g.blocks.get(start + 1).is_some_and(|b| b.begin_rva == next
            && b.instructions
                .first()
                .is_some_and(|i| allocate::probe_subtraction(&i.instruction, bytes)
                    && (allow_prefix
                        || matches!(
                            i.instruction.operands.last(),
                            Some(Register { name: "rax", .. })
                        ))))
            && g.edges()
                .filter(|e| e.target_rva == Some(i64::from(next)))
                .all(|e| e.from_rva == call.rva && e.kind == EdgeKind::Continuation),
        "alternate stack probe continuation"
    );
    Ok(bytes)
}

fn outgoing(a: &Analyzer<'_>, g: &cfg::Graph) -> Result<(u32, CallStates)> {
    analyze_outgoing(a, g, None, false)
}

pub(super) fn limit_probe_len(a: &Analyzer<'_>, target: u32) -> Option<usize> {
    // Win64 stack-limit variant. Saves R10/R11, clamps underflow,
    // checks GS:[0x10], touches each intervening page and restores both
    // scratch registers. Preserve the helper and its exact call boundary.
    const LIMIT_PROBE: &[u8] = &[
        0x48, 0x83, 0xec, 0x10, 0x4c, 0x89, 0x14, 0x24, 0x4c, 0x89, 0x5c, 0x24, 0x08, 0x4d, 0x33,
        0xdb, 0x4c, 0x8d, 0x54, 0x24, 0x18, 0x4c, 0x2b, 0xd0, 0x4d, 0x0f, 0x42, 0xd3, 0x65, 0x4c,
        0x8b, 0x1c, 0x25, 0x10, 0x00, 0x00, 0x00, 0x4d, 0x3b, 0xd3, 0x73, 0x16, 0x66, 0x41, 0x81,
        0xe2, 0x00, 0xf0, 0x4d, 0x8d, 0x9b, 0x00, 0xf0, 0xff, 0xff, 0x41, 0xc6, 0x03, 0x00, 0x4d,
        0x3b, 0xd3, 0x75, 0xf0, 0x4c, 0x8b, 0x14, 0x24, 0x4c, 0x8b, 0x5c, 0x24, 0x08, 0x48, 0x83,
        0xc4, 0x10, 0xc3,
    ];
    // BND JAE, BND JNE and BND RET. The forward and backward
    // displacements include the extra prefixes. Match the whole helper
    // unchanged, including both scratch-register saves and restores.
    const BND_LIMIT_PROBE: &[u8] = &[
        0x48, 0x83, 0xec, 0x10, 0x4c, 0x89, 0x14, 0x24, 0x4c, 0x89, 0x5c, 0x24, 0x08, 0x4d, 0x33,
        0xdb, 0x4c, 0x8d, 0x54, 0x24, 0x18, 0x4c, 0x2b, 0xd0, 0x4d, 0x0f, 0x42, 0xd3, 0x65, 0x4c,
        0x8b, 0x1c, 0x25, 0x10, 0x00, 0x00, 0x00, 0x4d, 0x3b, 0xd3, 0xf2, 0x73, 0x17, 0x66, 0x41,
        0x81, 0xe2, 0x00, 0xf0, 0x4d, 0x8d, 0x9b, 0x00, 0xf0, 0xff, 0xff, 0x41, 0xc6, 0x03, 0x00,
        0x4d, 0x3b, 0xd3, 0xf2, 0x75, 0xef, 0x4c, 0x8b, 0x14, 0x24, 0x4c, 0x8b, 0x5c, 0x24, 0x08,
        0x48, 0x83, 0xc4, 0x10, 0xf2, 0xc3,
    ];
    [LIMIT_PROBE, BND_LIMIT_PROBE]
        .into_iter()
        .find(|code| a.matches_code(target, code))
        .map(<[u8]>::len)
}

fn checked_probe_body(a: &Analyzer<'_>, target: u32) -> Result<()> {
    // push rcx/rax, touch each page down from the caller stack with OR 0,
    // touch the final page, then pop rax/rcx and return.
    const PROBE: &[u8] = &[
        0x51, 0x50, 0x48, 0x3d, 0, 0x10, 0, 0, 0x48, 0x8d, 0x4c, 0x24, 0x18, 0x72, 0x19, 0x48,
        0x81, 0xe9, 0, 0x10, 0, 0, 0x48, 0x83, 0x09, 0, 0x48, 0x2d, 0, 0x10, 0, 0, 0x48, 0x3d, 0,
        0x10, 0, 0, 0x77, 0xe7, 0x48, 0x29, 0xc1, 0x48, 0x83, 0x09, 0, 0x58, 0x59, 0xc3,
    ];
    // A stack probe may have no runtime record. Validate every byte in
    // executable file data without promoting it to a discovered function.
    // LLVM compiler-rt probes with TEST instead of an OR read-modify-write.
    // Preserve the actual helper and its return site in either case.
    const READ_PROBE: &[u8] = &[
        0x51, 0x50, 0x48, 0x3d, 0, 0x10, 0, 0, 0x48, 0x8d, 0x4c, 0x24, 0x18, 0x72, 0x18, 0x48,
        0x81, 0xe9, 0, 0x10, 0, 0, 0x48, 0x85, 0x09, 0x48, 0x2d, 0, 0x10, 0, 0, 0x48, 0x3d, 0,
        0x10, 0, 0, 0x77, 0xe8, 0x48, 0x29, 0xc1, 0x48, 0x85, 0x09, 0x58, 0x59, 0xc3,
    ];
    ensure!(
        a.matches_code(target, PROBE)
            || a.matches_code(target, READ_PROBE)
            || limit_probe_len(a, target).is_some(),
        "unknown stack probe"
    );
    Ok(())
}

fn analyze_outgoing(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    landing: Option<&landings::Entries>,
    verified_dispatch: bool,
) -> Result<(u32, CallStates)> {
    ensure!(g.exception.is_some() == landing.is_some(), "caller graph");
    outgoing_sites(a, g, landing, verified_dispatch)
}

// Also used with a separately verified cleanup personality on a runtime
// walk. That graph carries no generic exception annotations.
fn outgoing_sites(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    landing: Option<&landings::Entries>,
    verified_dispatch: bool,
) -> Result<(u32, CallStates)> {
    let root = g.range.begin_rva;
    ensure!(
        g.origin == cfg::Origin::Runtime && g.issues.is_empty(),
        "caller graph"
    );
    let u = a
        .map()
        .lookup(root)
        .and_then(|f| f.unwind.as_ref())
        .context("caller unwind")?;
    let first = g.blocks.first().context("empty caller")?;
    ensure!(first.begin_rva == root, "caller entry");
    let handler = landing.map(|l| l.handler);
    let (frame, body_start) = match homes::call_frame(g, u, handler, verified_dispatch) {
        Ok(pair) => pair,
        Err(_)
            if handler.is_none()
                && let Some(probe) = super::joined::region_probe(a, g)
                && let Ok(frame) = homes::decode(g, u, Some(probe), false) =>
        {
            frame.check_fixed_record(u, None)?;
            (
                frame,
                root.checked_add(u32::from(u.prologue_size))
                    .context("caller prologue overflow")?,
            )
        }
        Err(_) => {
            let size = probe_size(a, g)?;
            let next = &g.blocks[1];
            let frame = Frame::decode_frame(
                first
                    .instructions
                    .iter()
                    .chain(&next.instructions)
                    .map(|i| &i.instruction),
                u.codes.len(),
                Some(size),
            )?;
            frame.check_record(u, handler)?;
            (
                frame,
                root.checked_add(u32::from(u.prologue_size))
                    .context("prologue overflow")?,
            )
        }
    };
    outgoing_in_frame(g, landing, frame, body_start)
}

fn outgoing_in_frame(
    g: &cfg::Graph,
    landing: Option<&landings::Entries>,
    frame: Frame,
    body_start: u32,
) -> Result<(u32, CallStates)> {
    replay_outgoing(g, landing, frame, body_start, None)
}

// Preserve the original index and every selected product. For a missing
// argument, replay direct callers with the additional constant transfer.
// Publish no evidence until all missing sites pass the same frame and
// all-path checks, with the original byte requirement and capacity.
pub(super) fn constant_arguments(a: &Analyzer<'_>, contract: &mut StackContract) -> Option<()> {
    if contract.blocker != Some("missing outgoing bytes") || !contract.tail_callers.is_empty() {
        return None;
    }
    let mut budget = cfg::MAX_INSTRUCTIONS;
    let mut pending = BTreeMap::<u32, Vec<&CallerEvidence>>::new();
    for s in &contract.callers {
        if s.blocker.is_none() && s.missing.is_empty() {
            continue;
        }
        if s.blocker != Some("missing outgoing bytes")
            || s.missing.is_empty()
            || s.handler_rva.is_some()
            || s.via_stub.is_some()
            || s.target_definition.is_some()
        {
            return None;
        }
        pending.entry(s.caller_rva).or_default().push(s);
    }
    if pending.is_empty() {
        return None;
    }
    for (entry, sites) in pending {
        let g = a.at(entry).ok()?;
        if g.range.begin_rva != entry
            || g.origin != cfg::Origin::Runtime
            || g.exception.is_some()
            || !g.issues.is_empty()
            || g.edges()
                .any(|e| e.resolution == Resolution::Indirect && e.kind != EdgeKind::Call)
        {
            return None;
        }
        budget = budget.checked_sub(1 + g.instructions().count())?;
        let u = a.map().lookup(entry)?.unwind.as_ref()?;
        let (frame, start) = homes::call_frame(&g, u, None, false).ok()?;
        let (capacity, masks) = replay_outgoing_with(
            &g,
            None,
            frame,
            start,
            None,
            outgoing::State::step_constants,
        )
        .ok()?;
        for s in sites {
            let written = masks.get(&s.site_rva).copied().flatten()?;
            if capacity != s.allocation?
                || capacity < 8 * u32::from(contract.minimum_slots)
                || !contract.required.iter().all(|r| {
                    r.start >= 40
                        && r.end <= 136
                        && !r.is_empty()
                        && bytes(r.start as i32 - 40, r.len() as u16) & !written == 0
                })
            {
                return None;
            }
        }
    }
    for s in &mut contract.callers {
        s.missing.clear();
        s.blocker = None;
    }
    contract.blocker = None;
    Some(())
}

fn replay_outgoing(
    g: &cfg::Graph,
    landing: Option<&landings::Entries>,
    frame: Frame,
    body_start: u32,
    adjustment: Option<&BTreeSet<u32>>,
) -> Result<(u32, CallStates)> {
    replay_outgoing_with(
        g,
        landing,
        frame,
        body_start,
        adjustment,
        outgoing::State::step,
    )
}

fn replay_outgoing_with(
    g: &cfg::Graph,
    landing: Option<&landings::Entries>,
    frame: Frame,
    body_start: u32,
    adjustment: Option<&BTreeSet<u32>>,
    step: impl Fn(outgoing::State, &Frame, &Decoded) -> Option<outgoing::State>,
) -> Result<(u32, CallStates)> {
    use outgoing::State;
    let root = g.range.begin_rva;
    ensure!(
        frame.size() % 16 == 8 && frame.usable() >= 32,
        "caller alignment"
    );
    let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
    let mut flow = Worklist::new(root, Some(State::default()), |old, new| {
        let before = *old;
        *old = old.zip(*new).map(|(a, b)| a.meet(b));
        *old != before
    });
    if let Some(l) = landing {
        for &pc in &l.pads {
            flow.seed(pc, Some(State::default()));
        }
    }
    let mut sites = BTreeMap::new();
    // Some(mask) is a reachable fixed frame. None poisons every successor
    // when an instruction may have changed the frame base. Missing entries
    // are unreachable until the first predecessor supplies a state.
    let mut budget = cfg::MAX_INSTRUCTIONS * 8;
    while let Some(at) = flow.pop() {
        let b = blocks.get(&at).context("missing caller block")?;
        budget = budget
            .checked_sub(1 + b.instructions.len())
            .context("caller dataflow budget")?;
        let mut state = flow.state(at);
        let skip = b.instructions.partition_point(|item| item.rva < body_start);
        // A tail-recursive jump after a complete release starts again
        // with the same empty outgoing mask as external entry. Check the
        // state immediately before the release, before POP poisons it.
        let restart = b.edges.iter().any(|e| {
            e.kind != EdgeKind::Call
                && e.resolution == Resolution::Block
                && e.target_rva == Some(i64::from(root))
        });
        let mut end = b.instructions.len();
        if restart {
            ensure!(
                frame
                    .prologue
                    .iter()
                    .all(|c| matches!(c.op, Operation::Push { .. } | Operation::Allocate { .. }))
                    && b.instructions
                        .last()
                        .and_then(|i| i.instruction.direct_target())
                        == Some(i64::from(root)),
                "reentered prologue"
            );
            let code: Vec<_> = b.instructions.iter().map(|i| &i.instruction).collect();
            end = frame.tail_epilogue(&code)?;
            ensure!(
                end >= skip && code[end..].iter().all(|i| i.modifier.is_none()),
                "invalid restart suffix"
            );
        }
        for item in &b.instructions[skip..end] {
            let i = &item.instruction;
            if i.flow == Flow::Call {
                sites.insert(item.rva, state.map(|s| s.written));
                // A prior call may have consumed or overwritten all outgoing slots.
                state = state.map(|_| State::default());
            } else if i.flow == Flow::Next {
                state = state.and_then(|s| match adjustment {
                    Some(pcs) if pcs.contains(&item.rva) => Some(State::default()),
                    Some(_) => s.rsp_step(&frame, i),
                    None => step(s, &frame, i),
                });
            } else if i.mnemonic.starts_with("loop") {
                state = state.map(|mut s| {
                    s.invalidate_count();
                    s
                });
            }
        }
        for e in &b.edges {
            if e.kind == EdgeKind::Call || e.resolution != Resolution::Block {
                continue;
            }
            let dest = u32::try_from(e.target_rva.context("missing successor")?)?;
            if dest == root {
                ensure!(restart && state.is_some(), "reentered prologue");
                continue;
            }
            flow.send(dest, &state);
        }
    }
    Ok((frame.usable(), sites))
}

// Track the frame bases and definite outgoing bytes only. The separate
// output summarizer needs a stricter operation set to track pointer values.
pub(super) fn outgoing_transfer(frame: &Frame, i: &Decoded, mask: Mask) -> Option<Mask> {
    use Operand::*;
    if let Some(next) = explicit_transfer(frame, i, mask) {
        return Some(next);
    }
    // The fixed-region screen checks explicit and implicit destinations.
    // This proves only frame preservation. Discard all outgoing values on
    // possible writes. Do not use this rule to infer pointer contents.
    if cfg::region_step(i) {
        return Some(if matches!(i.operands.first(), Some(Memory { .. })) {
            0
        } else {
            mask
        });
    }
    None
}

pub(super) fn explicit_transfer(frame: &Frame, i: &Decoded, mask: Mask) -> Option<Mask> {
    use Operand::*;
    if let Some(next) = transfer(frame, i, mask) {
        return Some(next);
    }
    if i.modifier == Some("lock")
        && i.mnemonic == "cmpxchg"
        && matches!(i.operands.first(), Some(Memory { .. }))
    {
        return Some(0);
    }
    if i.modifier.is_some() {
        return None;
    }
    if matches!(i.mnemonic, "fld" | "fninit" | "cpuid" | "xgetbv") {
        return Some(mask);
    }
    if i.mnemonic == "fstp" {
        return Some(0);
    }
    if i.mnemonic == "xchg"
        && i.operands
            .iter()
            .all(|op| !matches!(reg_num(*op), Some(4 | 5)))
    {
        return Some(0);
    }
    if matches!(i.mnemonic, "shld" | "shrd" | "rorx") {
        return match i.operands.first()? {
            Memory { .. } => Some(0),
            dst @ Register { .. } if !matches!(reg_num(*dst), Some(4 | 5)) => Some(mask),
            _ => None,
        };
    }
    None
}

pub(super) fn transfer(frame: &Frame, i: &Decoded, mask: Mask) -> Option<Mask> {
    use Operand::*;
    if slots::identity_barrier(i) {
        return Some(mask);
    }
    if i.repeat_width().is_some() {
        return Some(0);
    }
    if i.modifier.is_some() {
        return None;
    }
    if i.is_prefetch() {
        return Some(mask);
    }
    let op = i.mnemonic;
    if matches!(
        op,
        "cmp"
            | "test"
            | "bt"
            | "nop"
            | "endbr64"
            | "cdqe"
            | "cwde"
            | "cqo"
            | "cdq"
            | "cwd"
            | "cbw"
            | "mul"
            | "div"
            | "idiv"
            | "vzeroupper"
    ) {
        return Some(mask);
    }
    let store = op == "mov" || slots::caller_vector_move(op) || op.starts_with("set");
    if !store
        && !slots::caller_vector_compute(op)
        && !ops::scalar_sse(op)
        && !op.starts_with("cmov")
        && !(ops::integer(op)
            || matches!(
                op,
                "imul" | "bts" | "btc" | "btr" | "shlx" | "shrx" | "sarx"
            ))
    {
        return None;
    }
    match i.operands.first()? {
        r @ Register { .. } => {
            let n = reg_num(*r);
            if n == Some(4) || (n == Some(5) && frame.frame_pointer.is_some()) {
                None
            } else {
                Some(mask)
            }
        }
        base_mem!(base, displacement, bits) => {
            let offset = match *base {
                "rsp" => *displacement,
                "rbp" if frame.frame_pointer.is_some() => {
                    frame.allocated_base(base)?.checked_add(*displacement)?
                }
                _ => return Some(0),
            };
            let region = bytes(offset.checked_sub(32)?, bits / 8);
            Some(if store { mask | region } else { mask & !region })
        }
        Memory { .. } => Some(0),
        _ => None,
    }
}
