//! Identity SSA selection at the original instruction offsets. The original
//! handler, language data, frame layout and image must remain mapped.
use super::fixed::ReadCheck;
use super::*;
use crate::structural;

// Preserve the preferred product. Evidence from a failed attempt can
// schedule another verifier but can never certify its result.
#[derive(Default)]
struct Selection {
    layout: bool,
    retry_layout: bool,
    residual: bool,
    effects: bool,
    disputed: BTreeSet<u32>,
}
impl Selection {
    fn observe(&mut self, stage: &str, err: &anyhow::Error) {
        if stage == "compact"
            && let Some(read) = err.downcast_ref::<Unproved>()
        {
            self.disputed.insert(read.site);
            if let Some(report) = &read.report {
                self.disputed.extend(&report.unresolved);
            }
        }
        self.layout |= stage == "layout";
        if stage == "layout" {
            let reason = err.to_string();
            self.retry_layout |=
                reason.contains("unverified landing call") || reason == "incomplete decode";
        }
        self.residual |= err.is::<Unproved>()
            || homes::missing_read(err)
            || matches!(
                err.to_string().as_str(),
                "uninitialized caller home slot" | "missing outgoing bytes"
            );
        self.effects |= self.residual
            || matches!(
                err.to_string().as_str(),
                "atomic fixed memory trace" | "stack spill live at call"
            );
    }
}

#[derive(Debug)]
struct RelocationObligations;
impl std::fmt::Display for RelocationObligations {
    fn fmt(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        fmt.write_str("relocation obligations")
    }
}

fn pending_tail(t: &TailCall) -> bool {
    !t.open_successors.is_empty()
        || !t.open_continuations.is_empty()
        || !t.open_dispatches.is_empty()
}

pub type ExceptionBody = FixedBody<ir::ExceptionSsa>;
pub struct FixedBody<S> {
    /// Block RVA to original table RVA. No runtime index bound is implied.
    pub open_tables: BTreeMap<u32, u32>,
    pub landing_evidence: BTreeMap<u32, structural::LandingEvidence>,
    pub declared_jumps: BTreeMap<u32, u32>,
    pub declared_calls: BTreeMap<u32, u32>,
    /// Incoming bytes verified on every discovered direct caller of a fixed body.
    pub input_contract: Option<StackContract>,
    /// Reads of arbitrary initial bytes paired at the same instruction offsets.
    /// Only single-entry fixed SSA can carry this certificate.
    pub paired_reads: Vec<Access>,
    /// A read of the return PC requires this exact caller placement.
    /// The linker must validate the caller before publishing the body.
    pub pinned_return: Option<PinnedReturn>,
    /// Conditional equivalence at unchanged direct calls, never a definition.
    pub paired_call_reads: Vec<PairedCallRead>,
    /// Scratch addresses use the dynamic RSP, never a guessed entry offset.
    pub aligned_contract: Option<AlignedContract>,
    /// Direct fixed-offset exits and their transitive incoming obligations.
    pub tails: Vec<TailCall>,
    /// Callee output evidence used to establish definite initialization.
    pub stack_writes: Vec<StackWrite>,
    pub ssa: S,
    pub fragment: structural::Fragment,
    pub allocation: Allocation,
    pub frame: Frame,
}

/// A re-encoded body that still needs linker evidence remains excluded.
/// compile_traced exposes these obligations without exporting the bytes.
#[derive(Debug, Serialize)]
pub struct PendingFixedTails {
    pub entry_rva: u32,
    pub calls: Vec<TailCall>,
}
impl std::fmt::Display for PendingFixedTails {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("open fixed tail")
    }
}
impl std::error::Error for PendingFixedTails {}

pub enum CompiledRange {
    Joined(Box<Joined>),
    Independent(Box<Independent>, Option<StackContract>),
    /// Verified single-entry SSA, re-encoded at the original slot offsets.
    Fixed(Box<FixedBody<ir::Function>>),
    Exception(Box<ExceptionBody>),
    Regions(Box<FixedBody<ir::RegionSsa>>),
}

/// One immutable image and caller index. Exception-bearing ranges have
/// different linker obligations, so carry their original unwind reference.
pub struct RangeCompiler<'a, 'data> {
    analyzer: &'a Analyzer<'data>,
    image: structural::Image<'a, 'data>,
    pub(super) effects: outputs::EffectCache,
    pub(super) tail_cache: tail::TailCache,
    pub(super) objects: homes::ObjectCache,
    pub(super) read_only: homes::ReadOnlyCache,
    pub(super) private_cache: tail::PrivateCache,
    pub(super) callers: CallerIndex<'a, 'data>,
}
impl<'a, 'data> RangeCompiler<'a, 'data> {
    pub(super) fn placement_delta(&self) -> Result<u32> {
        self.analyzer
            .map()
            .headers
            .image_size
            .checked_next_multiple_of(65536)
            .context("placement overflow")
    }

    pub(super) fn constant_word(&self, rva: u32) -> Option<i32> {
        self.image.constant_word(rva)
    }

    pub(super) fn image_analyzer(&self) -> &Analyzer<'data> {
        self.analyzer
    }
    pub fn new(a: &'a Analyzer<'data>) -> Result<Self> {
        let image = structural::Image::new(a)?;
        let callers = CallerIndex::with_layout(a, &image)?;
        Ok(Self {
            analyzer: a,
            image,
            effects: Default::default(),
            tail_cache: Default::default(),
            objects: Default::default(),
            read_only: Default::default(),
            private_cache: Default::default(),
            callers,
        })
    }
    /// Share the immutable structural index with offline coverage surveys.
    pub fn structural_image(&self) -> &structural::Image<'a, 'data> {
        &self.image
    }

    /// Separate compilation only. Linkers must discharge the returned
    /// contract before accepting the fragment for a specific caller.
    pub fn compile_unbound(&self, entry: u32) -> Result<(Independent, StackContract)> {
        self.callers.compile_unbound(entry, self)
    }
    pub fn compile(&self, entry: u32) -> Result<CompiledRange> {
        self.compile_traced(entry, |_, _| {})
    }

    /// Report failed alternatives even when a later selection succeeds.
    /// The returned result remains authoritative for the final path.
    pub fn compile_traced(
        &self,
        entry: u32,
        mut rejected: impl FnMut(&'static str, &anyhow::Error),
    ) -> Result<CompiledRange> {
        let mut plan = Selection::default();
        let mut retry_xmm = false;
        let mut retry_constants = false;
        let mut result = self.single_range(entry, |stage, err| {
            if stage == "fixed SSA" {
                match err.to_string().as_str() {
                    "unresolved stack arithmetic" => retry_xmm = true,
                    "missing outgoing bytes" => retry_constants = true,
                    _ => {}
                }
            }
            plan.observe(stage, err);
            rejected(stage, err);
        });
        // Keep counter and scalar retries behind every previous product,
        // including the saved-register implementation at its original RVA.
        let mut final_retry = None;
        let mut argument_retry = None;
        let mut memory_candidate = None;
        let relocate = |range: volcanica_core::unwind::RuntimeFunction,
                        u: &UnwindInfo,
                        gs_cookie: bool,
                        retry: fixed::Retry|
         -> Result<(CompiledRange, bool)> {
            let layout = if gs_cookie {
                self.image.chained_layout(&[range])?.0
            } else {
                self.relocation_layout(range)?
            };
            ensure!(
                layout.open_tables.is_empty() && layout.terminal_site().is_none(),
                "open relocation layout"
            );
            let extended = layout.graph().instructions().any(|l| {
                l.instruction.mnemonic == "lfence" || fixed::extended_memory(&l.instruction)
            });
            let body = self.checked_layout(
                layout,
                u,
                entry
                    .checked_add(self.placement_delta()?)
                    .context("placement overflow")?,
                None,
                Some(ReadCheck::Relocated(&plan.disputed)),
                retry,
            )?;
            ensure!(
                !body.tails.iter().any(pending_tail)
                    && body
                        .input_contract
                        .as_ref()
                        .is_none_or(|c| c.blocker.is_none()),
                "open relocation contract"
            );
            Ok((CompiledRange::Fixed(Box::new(body)), extended))
        };
        if result.is_err()
            && let Some(f) = self.analyzer.map().lookup(entry)
            && f.range.begin_rva == entry
        {
            let group = f.unwind.as_ref().is_some_and(|u| u.chain.is_some())
                || self
                    .analyzer
                    .map()
                    .lookup(f.range.end_rva)
                    .and_then(|n| n.unwind.as_ref())
                    .is_some_and(|u| u.chain == Some(f.range));
            if !group
                && plan.disputed.is_empty()
                && f.unwind.is_none()
                && let Ok((u, _)) = self.analyzer.rbp_cookie_caller(f.range)
            {
                match self.dynamic_region(f.range, &u) {
                    Ok(body) => return Ok(body),
                    Err(e) => rejected("dynamic frame", &e),
                }
            }
            let mut retry_cookie = false;
            if group
                || self.analyzer.region_cookie_handler(f.range).is_ok()
                || (plan.layout
                    && self.analyzer.at(entry).is_ok_and(|g| {
                        !g.unvisited.is_empty()
                            && (g.instructions().any(|l| l.instruction.mnemonic == "int3")
                                || (f.unwind.as_ref().is_some_and(|u| u.handler_rva.is_none())
                                    && self.analyzer.independent_alignment(&g).is_err()))
                    }))
            {
                match self.joined(entry) {
                    Ok(body) => return Ok(body),
                    Err(e) => {
                        let reason = e.to_string();
                        if group
                            && reason.contains("no exact SSA encoding")
                            && plan.disputed.is_empty()
                        {
                            match self.joined_checked(entry, ReadCheck::Relocated(&plan.disputed)) {
                                Ok(body) => return Ok(body),
                                Err(error) => rejected("chain encoding", &error),
                            }
                        }
                        retry_cookie = !group
                            && (reason.contains("unverified landing call")
                                || reason.contains("no exact SSA encoding"));
                        rejected(
                            if group {
                                "joint attempt"
                            } else {
                                "runtime regions"
                            },
                            &e,
                        )
                    }
                }
            }
            if !group
                && f.unwind
                    .as_ref()
                    .is_some_and(|u| u.handler_rva.is_some() && u.termination_handler)
            {
                match self.compile_eh_placement(f.range, ReadCheck::Relocated(&plan.disputed)) {
                    Ok(body) => return Ok(body),
                    Err(e) => rejected("FH4 relative", &e),
                }
            }
            let gs_cookie = !group && self.analyzer.cookie_handler(f.range).is_ok();
            if !group
                && let Some(u) = f
                    .unwind
                    .as_ref()
                    .filter(|u| u.handler_rva.is_none() || gs_cookie)
            {
                let destination = || {
                    entry
                        .checked_add(self.placement_delta()?)
                        .context("placement overflow")
                };
                if u.handler_rva.is_none() {
                    for (enabled, stage, compose) in [
                        (plan.residual, "residual replay", false),
                        (plan.effects, "composed memory", true),
                    ] {
                        if !enabled {
                            continue;
                        }
                        let attempt = || -> Result<CompiledRange> {
                            let layout = self.image.fixed_layout(entry)?;
                            ensure!(
                                !layout.has_region_roots()
                                    && layout.open_tables.is_empty()
                                    && layout.terminal_site().is_none(),
                                "open residual layout"
                            );
                            let body = self.checked_layout(
                                layout,
                                u,
                                destination()?,
                                None,
                                Some(if compose {
                                    ReadCheck::Composed(&plan.disputed)
                                } else {
                                    ReadCheck::Definite(&plan.disputed)
                                }),
                                fixed::Retry::default(),
                            )?;
                            ensure!(body.fragment.retained == 0, "retained residual instruction");
                            Ok(CompiledRange::Fixed(Box::new(body)))
                        };
                        match attempt() {
                            Ok(body) => return Ok(body),
                            Err(e) => rejected(stage, &e),
                        }
                    }
                }
                if (!plan.layout || plan.retry_layout) && matches!(u.frame_register, None | Some(5))
                {
                    match relocate(f.range, u, gs_cookie, fixed::Retry::default()) {
                        Ok((b, false)) => return Ok(b),
                        // Keep the existing saved-register and partitioned
                        // placements ahead of new memory forms and load fences.
                        Ok((b, true)) => memory_candidate = Some(b),
                        Err(e) => {
                            if e.is::<RelocationObligations>() {
                                if matches!(
                                    e.root_cause().to_string().as_str(),
                                    "missing outgoing bytes"
                                        | "unverified caller frame"
                                        | "alternate incoming transfer"
                                ) {
                                    argument_retry = Some((f.range, u, gs_cookie));
                                }
                                final_retry =
                                    Some((f.range, u, gs_cookie, e.is::<fixed::UnknownIndex>()));
                            }
                            rejected("relocation retry", &e);
                        }
                    }
                }
                if u.handler_rva.is_none() && plan.layout && plan.disputed.is_empty() {
                    for stable in [false, true] {
                        let attempt = || -> Result<CompiledRange> {
                            let layout = self.image.verified_partition(entry, stable)?;
                            ensure!(
                                layout.has_region_roots()
                                    && layout.open_tables.is_empty()
                                    && layout.terminal_site().is_none(),
                                "no closed secondary roots"
                            );
                            let ssa = layout.lift_region_ssa()?;
                            self.finish_regions(layout, ssa, u, destination()?, None)
                        };
                        match attempt() {
                            Ok(b) => return Ok(b),
                            Err(e) => rejected(
                                if stable {
                                    "stable partition"
                                } else {
                                    "entry partition"
                                },
                                &e,
                            ),
                        }
                    }
                }
            }
            if retry_cookie
                && plan.disputed.is_empty()
                && self.analyzer.region_cookie_handler(f.range).is_ok()
            {
                match self.joined_checked(entry, ReadCheck::Relocated(&plan.disputed)) {
                    Ok(body) => return Ok(body),
                    Err(e) => rejected("cookie relocation", &e),
                }
            }
            // Preserve every existing selection. A disjoint chain has a
            // distinct placement map and must prove the whole group.
            if plan.disputed.is_empty()
                && let Ok(primary) = self.primary_row(f.range)
                && self.image.has_split_chain_candidate(primary)
            {
                match self.place_chain(entry, ReadCheck::Normal, true) {
                    Ok(body) => return Ok(body),
                    Err(e) => rejected("split chain", &e),
                }
            }
        }
        if result.is_err()
            && self.analyzer.map().lookup(entry).is_none()
            && plan.disputed.is_empty()
        {
            match independent::compile_bound(
                self.analyzer,
                entry,
                4,
                true,
                true,
                Evidence::default(),
                (
                    Some(self),
                    independent::Boundary::Adapter(ReadCheck::Relocated(&plan.disputed)),
                ),
            ) {
                Ok(body) => return Ok(CompiledRange::Independent(Box::new(body), None)),
                Err(e) => rejected("frameless tail", &e),
            }
        }
        if result
            .as_ref()
            .is_err_and(|e| e.is::<homes::ExtendedExit>())
            && plan.disputed.is_empty()
            && self
                .image
                .fixed_layout(entry)
                .is_ok_and(|l| !l.has_region_roots())
        {
            // Repeat caller inference at the minimum proven width. Do
            // not use an unbound product or infer any callee effects.
            let retry = || -> Result<CompiledRange> {
                let (body, contract) = self.callers.attempt(entry, |a, at, n| {
                    independent::compile_bound(
                        a,
                        at,
                        n,
                        true,
                        true,
                        Evidence::default(),
                        (Some(self), independent::Boundary::HomeCalls),
                    )
                })?;
                if let Some(reason) = contract.as_ref().and_then(|c| c.blocker) {
                    bail!(reason);
                }
                let body = body.context("missing saved-register caller proof")?;
                ensure!(!body.calls.is_empty(), "missing local call continuation");
                Ok(CompiledRange::Independent(Box::new(body), contract))
            };
            result = retry().inspect_err(|e| rejected("saved-register calls", e));
        }
        if result.is_err()
            && let Some((range, u, gs_cookie, reloads)) = final_retry
        {
            // Keep existing placements first. Rebuild the proof from
            // scratch and try definite reloads before any scalar pairing.
            for scalar in [false, true] {
                if !scalar && !reloads {
                    continue;
                }
                if let Ok((body, _)) = relocate(
                    range,
                    u,
                    gs_cookie,
                    fixed::Retry {
                        scalar,
                        reloads,
                        ..Default::default()
                    },
                ) {
                    return Ok(body);
                }
            }
        }
        if result.is_err()
            && let Some(body) = memory_candidate
        {
            return Ok(body);
        }
        // Each retry must start with fresh slot, alias and caller ledgers.
        let retry_fixed = |retry| -> Result<_> {
            let row = self
                .analyzer
                .map()
                .lookup(entry)
                .context("missing fixed owner")?;
            let unwind = row.unwind.as_ref().context("missing fixed unwind")?;
            let layout = self.image.fixed_layout(entry)?;
            ensure!(!layout.has_region_roots(), "multiple fixed roots");
            let destination = entry
                .checked_add(self.placement_delta()?)
                .context("placement overflow")?;
            let body = self.checked_layout(layout, unwind, destination, None, None, retry)?;
            ensure!(!body.tails.iter().any(pending_tail), "open fixed tail");
            Ok(CompiledRange::Fixed(Box::new(body)))
        };
        if result.is_err()
            && retry_xmm
            && let Ok(body) = retry_fixed(fixed::Retry {
                xmm: true,
                ..Default::default()
            })
        {
            return Ok(body);
        }
        if result.is_err()
            && plan.disputed.is_empty()
            && let Some(parent) = self.analyzer.fh3_catch_candidate(entry)
        {
            match self.compile_rethrows(parent, entry) {
                Ok(group) => return Ok(group),
                Err(e) => rejected("FH3 catch group", &e),
            }
        }
        // Additional caller evidence must never replace a previous
        // product. Retry both verification modes with fresh ledgers.
        if result.is_err()
            && let Some((range, u, gs_cookie)) = argument_retry
        {
            for scalar in [false, true] {
                if let Ok((body, _)) = relocate(
                    range,
                    u,
                    gs_cookie,
                    fixed::Retry {
                        arguments: true,
                        scalar,
                        ..Default::default()
                    },
                ) {
                    return Ok(body);
                }
            }
        }
        if result.is_err()
            && plan.disputed.is_empty()
            && let Some(f) = self
                .analyzer
                .map()
                .lookup(entry)
                .filter(|f| f.range.begin_rva == entry)
            && let Some(u) = f.unwind.as_ref().filter(|u| {
                u.termination_handler && u.chain.is_none() && u.frame_register.is_none()
            })
            && entry
                .checked_add(u32::from(u.prologue_size))
                .and_then(|p| p.checked_add(5).map(|q| (p, q)))
                .is_some_and(|(p, q)| {
                    q <= f.range.end_rva
                        && self
                            .analyzer
                            .code_bytes(p, q)
                            .is_ok_and(|b| b.starts_with(&[0x48, 0x89, 0x64, 0x24]))
                })
        {
            if let Ok(group) = self.c_unwind_group(entry, u) {
                return Ok(group);
            }
        }
        // Keep previously selected products, including their paired inputs.
        // Replay constant stores only after every earlier selection failed.
        if result.is_err()
            && retry_constants
            && let Ok(body) = retry_fixed(fixed::Retry {
                arguments: true,
                ..Default::default()
            })
        {
            return Ok(body);
        }
        result
    }

    fn single_range(
        &self,
        entry: u32,
        mut rejected: impl FnMut(&'static str, &anyhow::Error),
    ) -> Result<CompiledRange> {
        let a = self.analyzer;
        let dest = || {
            entry
                .checked_add(self.placement_delta()?)
                .context("placement overflow")
        };
        let u = a.map().lookup(entry).and_then(|f| f.unwind.as_ref());
        if u.is_some_and(|u| u.handler_rva.is_some() || u.chain.is_some()) {
            return Ok(CompiledRange::Exception(Box::new(
                self.compile_exception(entry, dest()?)?,
            )));
        }
        // Keep the existing fixed-slot product for home saves whenever
        // available. Neither strategy can discharge the other's obligations.
        let prefer_fixed = u.is_some_and(|u| {
            u.prologue_size != 0
                && u.codes
                    .iter()
                    .any(|c| matches!(c.op, Operation::Save { .. }))
        });
        let compact = || self.callers.compile_indexed(entry, Some(self));
        let first = (!prefer_fixed).then(compact);
        let mut single_root = false;
        let mut landings = BTreeMap::new();
        // A newly verified frameless target can make compact lowering
        // available to a formerly fixed caller. Keep the caller's offsets
        // when the independent fixed proof also succeeds.
        let preserve_offsets = matches!(&first, Some(Ok((Some(body),_))) if body.calls.iter().any(|c|
            matches!(c.target, ExternalTarget::Direct{rva} if a.discovery().is_ok_and(|d|d.shifted_dispatch(rva) || d.aligned_tail_dependency(rva)))));
        if preserve_offsets || !matches!(first, Some(Ok(_))) {
            if let Some(Err(original)) = &first {
                rejected("compact", original);
            }
            // A failed caller proof stays failed. Reuse the fixed-slot
            // emitter only for a separately verified identity lowering.
            if let Some(u) = u
                && let Ok(layout) = self
                    .image
                    .fixed_layout(entry)
                    .inspect_err(|e| rejected("layout", e))
            {
                if !layout.has_region_roots()
                    && first.as_ref().is_none_or(
                        |r| matches!(r, Err(e) if e.is::<independent::MissingCallBoundary>() || e.is::<independent::ReplayRequired>()),
                    )
                {
                    single_root = true;
                    landings.extend(
                        layout
                            .landing_evidence
                            .iter()
                            .map(|(&site, p)| (site, p.target)),
                    );
                }
                if layout.has_region_roots() {
                    if !preserve_offsets
                        && let Ok(ssa) = layout
                            .lift_region_ssa()
                            .inspect_err(|e| rejected("region SSA", e))
                    {
                        return self.finish_regions(layout, ssa, u, dest()?, None);
                    }
                } else if !matches!(&first, Some(Err(e)) if e.is::<Unproved>())
                    && let Ok(body) = self
                        .single_layout(layout, u, dest()?, None)
                        .inspect_err(|e| rejected("fixed SSA", e))
                {
                    if body.tails.iter().any(pending_tail) {
                        let error = anyhow::Error::new(PendingFixedTails {
                            entry_rva: entry,
                            calls: body.tails,
                        });
                        rejected("fixed SSA", &error);
                    } else {
                        return Ok(CompiledRange::Fixed(Box::new(body)));
                    }
                }
            }
        }
        // Keep successful products stable. Only retry compact lowering
        // for verified gap destinations or paired atomic and trap instructions. Run both
        // argument-width inference and the normal emitted-call replay.
        let (body, contract) = first
            .unwrap_or_else(|| compact().inspect_err(|e| rejected("compact", e)))
            .or_else(|original| {
                if !(original.is::<independent::MissingCallBoundary>() && !landings.is_empty()
                    || original.is::<independent::ReplayRequired>() && single_root)
                {
                    return Err(original);
                }
                self.callers
                    .attempt(entry, |a, at, n| {
                        independent::compile_bound(
                            a,
                            at,
                            n,
                            true,
                            true,
                            Evidence::default(),
                            (Some(self), independent::Boundary::Landings(&landings)),
                        )
                    })
                    .inspect_err(|e| rejected("compact landing", e))
            })?;
        // Both compact exceptions prefer independently proven secondary roots.
        // An extended tail alone permits fallback on emission failure.
        // An actual stack XOR requires the region result, including its error.
        let extended = body
            .as_ref()
            .is_some_and(|b| b.tails.iter().any(|t| !t.extended_frames.is_empty()));
        let check_xor = body.as_ref().is_none_or(|b| {
            b.fragment
                .instructions
                .iter()
                .any(|i| allocate::stack_xor(&i.decoded))
        });
        if let Some(u) = u
            && (extended || check_xor)
            && let Ok(graph) = a.at(entry)
            && !graph.unvisited.is_empty()
        {
            let required = check_xor
                && graph
                    .instructions()
                    .any(|l| allocate::stack_xor(&l.instruction));
            if (extended || required)
                && let Ok(layout) = self.image.lift(entry)
                && layout.has_region_roots()
                && let Ok(ssa) = layout.lift_region_ssa()
            {
                let regions = self.finish_regions(layout, ssa, u, dest()?, None);
                if required || regions.is_ok() {
                    return regions;
                }
            }
        }
        if let Some(reason) = contract.as_ref().and_then(|c| c.blocker) {
            let error = anyhow::anyhow!(reason);
            rejected("compact contract", &error);
            // A new compact footprint can expose an unbound stack input
            // where selection previously stopped earlier. Keep the fixed
            // region path available on the same independently proven holes.
            // Never return the unbound compact fragment here.
            if reason == "no independent direct caller"
                && self
                    .image
                    .primary_layout(entry)
                    .inspect_err(|e| rejected("primary layout", e))
                    .is_ok()
                && let Ok(fixed) = self
                    .compile_regions(entry, dest()?)
                    .inspect_err(|e| rejected("fixed regions", e))
            {
                return Ok(fixed);
            }
            return Err(error);
        }
        let body = body.context("missing SSA body")?;
        // The frame-local retry is a fallback. Keep a verified multi-root
        // layout ahead of it so secondary entry offsets remain stable.
        if body
            .read_proof
            .as_ref()
            .or_else(|| body.memory_equivalence.as_ref()?.initialization.as_deref())
            .is_some_and(|p| p.strategy == Some("frame-local"))
            && let Ok(fixed) = self.compile_regions(entry, dest()?)
        {
            return Ok(fixed);
        }
        Ok(CompiledRange::Independent(Box::new(body), contract))
    }

    /// Reproduce the fixed-slot SSA product when a linker needs stable
    /// offsets even though compact selection is also available.
    pub fn compile_regions(&self, entry: u32, destination: u32) -> Result<CompiledRange> {
        let a = self.analyzer;
        let record = a
            .map()
            .lookup(entry)
            .filter(|r| r.range.begin_rva == entry)
            .context("missing region entry")?;
        let u = record.unwind.as_ref().context("missing region unwind")?;
        ensure!(
            u.handler_rva.is_none() && u.chain.is_none(),
            "requires exception compilation"
        );
        let graph = a.at(entry)?;
        ensure!(
            !graph.unvisited.is_empty() && a.independent_alignment(&graph).is_err(),
            "no separate regions"
        );
        let layout = self.image.lift(entry)?;
        let ssa = layout.lift_region_ssa()?;
        self.finish_regions(layout, ssa, u, destination, None)
    }

    // Validate exactly one restored sibling exit. Re-enter only the fixed
    // verifier with argument retries disabled, so the owner cannot build
    // its own input contract by recursively requesting this proof.
    pub(super) fn fixed_tail_caller(
        &self,
        owner: u32,
        site: u32,
        entry: u32,
    ) -> Option<FixedBody<ir::Function>> {
        let a = self.image_analyzer();
        let row = a.map().lookup(owner)?;
        let u = row.unwind.as_ref()?;
        if row.range.begin_rva != owner
            || owner == entry
            || u.chain.is_some()
            || u.handler_rva.is_some()
            || a.map()
                .lookup(row.range.end_rva)
                .and_then(|n| n.unwind.as_ref())
                .is_some_and(|n| n.chain == Some(row.range))
            || a.cookie_failure_jump(owner).is_some()
        {
            return None;
        }
        let layout = self.relocation_layout(row.range).ok()?;
        if layout.has_region_roots()
            || !layout.open_tables.is_empty()
            || layout.terminal_site().is_some()
        {
            return None;
        }
        let g = layout.graph();
        if g.edges().any(|e| e.kind == cfg::EdgeKind::Call) {
            return None;
        }
        {
            let mut exits = g.edges().filter(|e| e.resolution != cfg::Resolution::Block);
            let edge = exits.next()?;
            if !tail::is_direct(edge)
                || edge.from_rva != site
                || edge.target_rva != Some(i64::from(entry))
                || exits.next().is_some()
            {
                return None;
            }
        }
        let body = self
            .checked_layout(
                layout,
                u,
                owner.checked_add(self.placement_delta().ok()?)?,
                None,
                Some(ReadCheck::Relocated(&BTreeSet::new())),
                fixed::Retry::default(),
            )
            .ok()?;
        let [tail] = body.tails.as_slice() else {
            return None;
        };
        if !body.paired_reads.is_empty()
            || !body.paired_call_reads.is_empty()
            || body.aligned_contract.is_some()
            || body.pinned_return.is_some()
            || pending_tail(tail)
            || !tail.return_reads.is_empty()
            || tail.site_rva != site
            || tail.target_rva != entry
            || tail.rsp_delta != 0
        {
            return None;
        }
        Some(body)
    }

    // The checker has no stack effects on either path. Its failure jump still
    // targets the original reporter, which sees the exact incoming return PC.
    // Use the reporter's independent proof only for this specific edge.
    pub(super) fn diagnostic_tail(
        &self,
        entry: u32,
        site: u32,
        target: u32,
        budget: &mut usize,
    ) -> Option<Vec<u32>> {
        let a = self.image_analyzer();
        // A fixed caller may itself jump to this unchanged checker after
        // restoring its frame. Follow at most this one recognized leaf.
        let (checker, jump, reporter) = if a.cookie_failure_jump(entry) == Some(site) {
            (entry, site, target)
        } else {
            let jump = a.cookie_failure_jump(target)?;
            let bytes = a.code_bytes(jump, jump.checked_add(5)?).ok()?;
            let i = volcanica_x64::decode_typed(bytes, jump).ok()?;
            (target, jump, u32::try_from(i.direct_target()?).ok()?)
        };

        let row = a.map().lookup(reporter)?;
        let u = row.unwind.as_ref()?;
        if row.range.begin_rva != reporter || u.chain.is_some() || u.handler_rva.is_some() {
            return None;
        }
        let layout = self.relocation_layout(row.range).ok()?;
        // Reject outgoing tails before re-entering the fixed verifier.
        if layout.has_region_roots()
            || !layout.open_tables.is_empty()
            || layout.terminal_site().is_some()
            || layout
                .graph()
                .edges()
                .any(|e| e.kind != cfg::EdgeKind::Call && e.resolution != cfg::Resolution::Block)
        {
            return None;
        }
        *budget = budget.checked_sub(layout.graph().instructions().count())?;
        let body = self
            .checked_layout(
                layout,
                u,
                reporter.checked_add(self.placement_delta().ok()?)?,
                None,
                Some(ReadCheck::Relocated(&BTreeSet::new())),
                fixed::Retry::default(),
            )
            .ok()?;
        let pin = body.pinned_return?;
        (body.tails.is_empty()
            && body.input_contract.is_none()
            && pin.is_tail()
            && pin.caller_rva() == checker
            && pin.call_rva() == jump)
            .then(|| pin.read_rvas().to_vec())
    }

    pub(super) fn single_layout(
        &self,
        layout: structural::StructuralIr<'_>,
        u: &UnwindInfo,
        destination: u32,
        input: Option<stable::ReturnInput>,
    ) -> Result<FixedBody<ir::Function>> {
        self.checked_layout(layout, u, destination, input, None, fixed::Retry::default())
    }
    fn checked_layout(
        &self,
        mut layout: structural::StructuralIr<'_>,
        u: &UnwindInfo,
        destination: u32,
        input: Option<stable::ReturnInput>,
        replay: Option<ReadCheck<'_>>,
        retry: fixed::Retry,
    ) -> Result<FixedBody<ir::Function>> {
        let residual = replay.is_some();
        layout.relocated_forms = matches!(replay, Some(ReadCheck::Relocated(_)));
        let graph = layout.graph();
        let gs_cookie = matches!(replay, Some(ReadCheck::Relocated(_)))
            && u.handler_rva.is_some()
            && self
                .analyzer
                .map()
                .lookup(graph.range.begin_rva)
                .is_some_and(|f| {
                    f.range.begin_rva == graph.range.begin_rva
                        && f.range.end_rva == graph.range.end_rva
                        && self.analyzer.cookie_handler(f.range).is_ok()
                });
        if residual {
            if matches!(replay, Some(ReadCheck::Relocated(_))) {
                paired_calls::closure_relocated(graph, gs_cookie)?;
            } else {
                paired_calls::closure(graph, true)?;
            }
        }
        ensure!(
            graph.origin == cfg::Origin::Runtime
                && (graph.exception.is_none() || gs_cookie)
                && (u.prologue_size > 0 || u.codes.is_empty()),
            "not an ordinary entry"
        );
        ensure!(
            input.is_some() == (destination == graph.range.begin_rva),
            "wrong placement for return input"
        );
        let ssa = if matches!(replay, Some(ReadCheck::Relocated(_))) {
            super::fixed::lift_relocated(graph)?
        } else {
            ir::lift_independent(graph)?
        };
        ensure!(
            ssa.blocks.len() == graph.blocks.len(),
            "uncovered fixed block"
        );
        let aligned = if input.is_none() && layout.terminal_site().is_none() && !gs_cookie {
            aligned::prove(self, graph, u, &ssa)?
        } else {
            None
        };
        let setup = if matches!(replay, Some(ReadCheck::Relocated(_))) && !layout.has_region_roots()
        {
            homes::physical_setup(graph, u)
        } else {
            None
        };
        let u = setup.as_ref().unwrap_or(u);
        let (mut fragment, allocation, frame) = self.emit_regions(
            &layout,
            &ssa.blocks,
            u,
            (
                gs_cookie.then_some(u.handler_rva).flatten(),
                None,
                aligned.as_ref(),
                if matches!(replay, Some(ReadCheck::Relocated(_))) && !layout.has_region_roots() {
                    homes::relocated_frame(&layout, u)
                } else {
                    None
                },
            ),
            destination,
            None,
        )?;
        if residual {
            // Only verified guest traps can end the paired trace.
            // Do not invent a continuation or assume a preceding call diverges.
            for b in &graph.blocks {
                for l in b
                    .instructions
                    .iter()
                    .filter(|l| l.instruction.flow == Flow::Trap)
                {
                    let offset = l
                        .rva
                        .checked_sub(graph.range.begin_rva)
                        .context("trap offset")?;
                    let relocated = matches!(replay, Some(ReadCheck::Relocated(_)));
                    let encoding = super::fixed::terminal_encoding(&l.instruction, relocated);
                    let offset = offset as usize;
                    ensure!(
                        l.rva.checked_add(l.instruction.len.into()) == Some(b.end_rva)
                            && (super::fixed::verified_breakpoint(graph, &ssa, b, relocated)
                                || (relocated && super::fixed::verified_fault(&ssa, b)))
                            && encoding.is_some_and(|bytes| fragment
                                .bytes
                                .get(offset..offset + bytes.len())
                                == Some(bytes)),
                        "unverified residual trap {}",
                        l.instruction.mnemonic
                    );
                }
            }
        }
        if matches!(replay, Some(ReadCheck::Relocated(_))) {
            ensure!(
                aligned.as_ref().is_none_or(|c| c.conditional.is_some()),
                "aligned relocation"
            );
            equivalence::repair::emit(self, &layout, &mut fragment)?;
            equivalence::verify_relocation(self, &layout, &ssa, &frame, &fragment)?;
        }
        let pinned_return = if matches!(replay, Some(ReadCheck::Relocated(_)))
            && layout.terminal_site().is_none()
            && layout.open_tables.is_empty()
            && !layout.has_region_roots()
            && fragment.retained == 0
        {
            PinnedReturn::prove(self, graph, &ssa, &frame, destination)
        } else {
            None
        };
        let mut tails = tail::FixedTransfers::default();
        let mut aligned_contract = None;
        let (input_contract, paired_reads, stack_writes, paired_call_reads) = if let Some(cert) =
            aligned
        {
            if let Some(contract) = cert.conditional {
                ensure!(
                    matches!(replay,Some(ReadCheck::Relocated(required)) if required.is_subset(&contract.checked_reads))
                        && !cert.calls.is_empty()
                        && pinned_return.is_none()
                        && !layout.has_region_roots(),
                    "aligned calls require relocation replay"
                );
                aligned_contract = Some(contract);
            } else {
                ensure!(!residual, "unverified aligned replay");
            }
            (cert.contract, vec![], vec![], cert.calls)
        } else {
            let verify = |input, check, tails: &mut tail::FixedTransfers| {
                super::fixed::verify(
                    self,
                    input,
                    graph,
                    &ssa,
                    &frame,
                    (layout.terminal_site(), check, pinned_return.as_ref(), retry),
                    tails,
                )
            };
            if let Some(ReadCheck::Relocated(required)) = replay {
                let mut proof = verify(None, ReadCheck::Relocated(required), &mut tails)
                    .context(RelocationObligations)?;
                // A completed scalar walk can be paired by a residual
                // read even without an opaque call. Require actual
                // evidence before adding pins or replaying padding.
                if retry.scalar {
                    ensure!(
                        !proof.1.is_empty() || !proof.3.is_empty(),
                        "missing paired scalar obligation"
                    );
                }
                if let Some(pin) = &pinned_return {
                    ensure!(tails.calls.is_empty(), "return observer tail");
                    proof.1.extend(pin.accesses());
                }
                ensure!(
                    !tails.calls.iter().any(pending_tail),
                    "open relocation tail"
                );
                // Padding certifies layout only. A paired read can sometimes
                // be discharged by the definite replay's callee summaries.
                // Start that replay from scratch, never carrying paired call,
                // tail or return-observer assumptions into the new proof.
                let padded = graph
                    .unvisited
                    .last()
                    .is_some_and(|gap| gap.end_rva == graph.range.end_rva)
                    && layout.relocation_tables()?.is_empty();
                let retry = padded && !proof.1.is_empty();
                if padded {
                    ensure!(
                        proof.3.is_empty()
                            && (!retry || (pinned_return.is_none() && tails.calls.is_empty())),
                        "conditional memory before return padding"
                    );
                }
                if retry || (proof.1.is_empty() && proof.3.is_empty()) {
                    tails = tail::FixedTransfers::default();
                    let definite = verify(None, ReadCheck::RelocatedDefinite(required), &mut tails)
                        .context(if retry {
                            "conditional memory before return padding"
                        } else {
                            "relocation ordinary replay"
                        })?;
                    ensure!(
                        definite.1.is_empty()
                            && definite.3.is_empty()
                            && (!retry || tails.calls.is_empty()),
                        "unresolved relocation replay"
                    );
                    definite
                } else {
                    proof
                }
            } else if let Some(ReadCheck::Composed(required)) = replay {
                let proof = verify(None, ReadCheck::Composed(required), &mut tails)?;
                ensure!(
                    proof.1.is_empty() && proof.3.is_empty(),
                    "unresolved composed memory"
                );
                ensure!(!tails.calls.iter().any(pending_tail), "open fixed tail");
                proof
            } else if let Some(ReadCheck::Definite(required)) = replay {
                let candidate = verify(None, ReadCheck::Paired, &mut tails)?;
                if candidate.1.is_empty() && candidate.3.is_empty() {
                    // The compact allocator failed before trying the ordinary
                    // fixed proof. Rebuild evidence from scratch without the
                    // paired caller allowance. Only a definite result can win.
                    tails = tail::FixedTransfers::default();
                    let proof = verify(None, ReadCheck::Definite(required), &mut tails)?;
                    ensure!(
                        proof.1.is_empty() && proof.3.is_empty(),
                        "conditional initialization replay"
                    );
                    ensure!(!tails.calls.iter().any(pending_tail), "open fixed tail");
                    proof
                } else {
                    ensure!(tails.calls.is_empty(), "paired residual tail");
                    candidate
                }
            } else {
                verify(input, ReadCheck::Normal, &mut tails)?
            }
        };
        if !paired_call_reads.is_empty() {
            ensure!(
                layout.open_tables.is_empty() && fragment.retained == 0,
                "open paired call layout"
            );
            paired_calls::verify(
                self.analyzer,
                graph,
                &ssa,
                &fragment,
                &paired_call_reads,
                &frame,
                aligned_contract.is_none() && matches!(replay, Some(ReadCheck::Relocated(_))),
            )?;
        }
        Ok(FixedBody {
            aligned_contract,
            paired_call_reads,
            tails: tails.calls,
            input_contract,
            paired_reads,
            pinned_return,
            stack_writes,
            ssa,
            fragment,
            allocation,
            frame,
            open_tables: layout.open_tables,
            landing_evidence: layout.landing_evidence,
            declared_calls: layout.declared_calls,
            declared_jumps: layout.declared_jumps,
        })
    }

    pub(super) fn finish_regions(
        &self,
        layout: structural::StructuralIr<'_>,
        ssa: ir::RegionSsa,
        u: &UnwindInfo,
        destination: u32,
        releases: Option<&joined::Releases>,
    ) -> Result<CompiledRange> {
        self.finish_regions_with_handler(layout, ssa, u, destination, releases, None)
    }
    pub(super) fn finish_regions_with_handler(
        &self,
        layout: structural::StructuralIr<'_>,
        ssa: ir::RegionSsa,
        u: &UnwindInfo,
        destination: u32,
        releases: Option<&joined::Releases>,
        proof: Option<&cfg::SourceHandler>,
    ) -> Result<CompiledRange> {
        let (mut fragment, allocation, frame) = self.emit_regions(
            &layout,
            ssa.blocks(),
            u,
            (None, proof, None, None),
            destination,
            releases,
        )?;
        if let Some(map) = proof
            .and_then(|p| p.fh3.as_ref())
            .filter(|m| !m.has_returning_catches())
        {
            ensure!(
                fragment.pending_unwind.is_none() && fragment.runtime.is_some(),
                "conflicting cleanup record"
            );
            let base = fragment
                .end_rva
                .checked_next_multiple_of(4)
                .context("cleanup placement overflow")?;
            fragment.pending_unwind = Some(map.relocate(fragment.begin_rva, base)?);
            fragment.pending_unwind_rva = Some(base);
            fragment.runtime = None;
            fragment.bind_unwind(base)?;
        }
        Ok(CompiledRange::Regions(Box::new(FixedBody {
            input_contract: None,
            paired_call_reads: vec![],
            aligned_contract: None,
            paired_reads: vec![],
            pinned_return: None,
            tails: vec![],
            stack_writes: vec![],
            ssa,
            open_tables: layout.open_tables,
            declared_jumps: layout.declared_jumps,
            landing_evidence: layout.landing_evidence,
            declared_calls: layout.declared_calls,
            fragment,
            allocation,
            frame,
        })))
    }

    pub(super) fn declared_entry(&self, pc: u32) -> bool {
        self.image.verify_declared_entry(pc).is_ok()
    }

    /// A frameless adapter may forward a Win64 argument through plain
    /// pointer loads. Its final indirect transfer stays an open obligation.
    pub(super) fn declared_adapter(&self, entry: u32) -> Option<ExternalTail> {
        let mut available = BTreeSet::from(["rcx", "rdx", "r8", "r9"]);
        let mut pc = entry;
        for _ in 0..16 {
            let inst = self.image.declared_instruction(entry, pc).ok()?;
            let pointer = |op: &Operand| match op {
                Operand::Register { name, bits: 64 } => available.contains(name),
                base_mem!(base, _, 64) => available.contains(base),
                _ => false,
            };
            match (inst.flow, inst.mnemonic, inst.operands.as_slice()) {
                (Flow::Next, "mov", [Operand::Register { name, bits: 64 }, src])
                    if inst.modifier.is_none() && cfg::preserves_frame(&inst) && pointer(src) =>
                {
                    available.insert(*name);
                }
                (Flow::Jump, "jmp", [op]) if pointer(op) => {
                    let target = independent::target(self.analyzer, entry, pc, &inst).ok()?;
                    return Some(ExternalTail {
                        site_rva: pc,
                        target,
                    });
                }
                _ => return None,
            }
            pc = pc.checked_add(u32::from(inst.len))?;
        }
        None
    }

    pub(super) fn resolve_splits(&self, g: &mut cfg::Graph) -> Result<()> {
        self.image.resolve_splits(g)?;
        // Compact selection independently compares the decoded live
        // Frame to the target record in continuation::matching_frame.
        for edge in g.blocks.iter_mut().flat_map(|b| &mut b.edges) {
            if matches!(edge.kind, cfg::EdgeKind::Taken | cfg::EdgeKind::Jump)
                && edge.resolution == cfg::Resolution::UnvisitedTarget
                && let Some(owner) = edge.target_owner_rva
                && owner != g.range.begin_rva
                && let Some(target) = edge.target_rva.and_then(|r| u32::try_from(r).ok())
                && structural::trap_sibling(self.analyzer, owner, target).is_some()
            {
                edge.resolution = cfg::Resolution::OtherInstruction;
            }
        }
        Ok(())
    }
    pub(super) fn dispatch_footprint(
        &self,
        g: &cfg::Graph,
    ) -> Option<(cfg::Graph, BTreeMap<u32, u32>)> {
        self.image.dispatch_footprint(g)
    }

    pub(super) fn tail_layout(&self, entry: u32) -> Result<structural::StructuralIr<'_>> {
        // Include every protected interval and landing pad in the stack
        // footprint. A normal-entry-only graph would miss exceptional reads.
        self.image.primary_layout(entry)
    }

    pub fn compile_exception(&self, entry: u32, destination: u32) -> Result<ExceptionBody> {
        let a = self.analyzer;
        let mut layout = self.image.lift(entry).or_else(|original| {
            if destination != entry
                && matches!(
                    original.to_string().as_str(),
                    "unsupported handler flags" | "unrecognized exception personality"
                )
                && let Ok(layout) = self.image.static_c_layout(entry)
            {
                return Ok(layout);
            }
            if !a
                .map()
                .lookup(entry)
                .and_then(|f| f.unwind.as_ref())
                .is_some_and(|u| u.exception_handler && !u.termination_handler && u.chain.is_none())
            {
                return Err(original);
            }
            self.image.dispatch_layout(entry).map_err(|error| {
                if error.to_string() == "handler profile mismatch" {
                    original
                } else {
                    error
                }
            })
        })?;
        let u = a
            .map()
            .lookup(entry)
            .and_then(|f| f.unwind.as_ref())
            .context("missing unwind")?;
        if destination != entry {
            layout.bind_local_unwind(a);
        }
        self.emit_exception_layout(layout, u, destination)
    }

    pub(super) fn emit_exception_layout(
        &self,
        layout: structural::StructuralIr<'_>,
        u: &UnwindInfo,
        destination: u32,
    ) -> Result<ExceptionBody> {
        let a = self.analyzer;
        let entry = layout.graph().range.begin_rva;
        let ssa = layout.lift_exception_ssa()?;
        let emit = |frame| {
            self.emit_regions(
                &layout,
                ssa.blocks(),
                u,
                (Some(ssa.table().handler_rva), None, None, frame),
                destination,
                None,
            )
        };
        let (fragment, allocation, frame) = emit(None).or_else(|original| {
            if destination == entry
                || !matches!(
                    original.to_string().as_str(),
                    "unsupported frame operation" | "invalid home prefix"
                )
                || joined::region_probe(a, layout.graph()).is_some()
            {
                return Err(original);
            }
            let Some(frame) = homes::dispatch_setup(&layout, u, ssa.table()) else {
                return Err(original);
            };
            let result = emit(Some(frame))?;
            let reference = layout.relocate(destination)?;
            ensure!(
                result.0.bytes == reference.bytes
                    && result.0.runtime.is_none()
                    && result.0.pending_unwind.is_some()
                    && result.0.pending_unwind == reference.pending_unwind,
                "changed C handler placement"
            );
            Ok(result)
        })?;
        Ok(FixedBody {
            input_contract: None,
            paired_call_reads: vec![],
            aligned_contract: None,
            paired_reads: vec![],
            pinned_return: None,
            tails: vec![],
            stack_writes: vec![],
            open_tables: layout.open_tables,
            declared_jumps: layout.declared_jumps,
            landing_evidence: layout.landing_evidence,
            declared_calls: layout.declared_calls,
            ssa,
            fragment,
            allocation,
            frame,
        })
    }

    pub(super) fn emit_regions(
        &self,
        layout: &structural::StructuralIr<'_>,
        blocks: &BTreeMap<u32, ir::Block>,
        u: &UnwindInfo,
        (handler, proof, aligned, relocated_base): (
            Option<u32>,
            Option<&cfg::SourceHandler>,
            Option<&aligned::Certificate>,
            Option<Frame>,
        ),
        destination: u32,
        releases: Option<&joined::Releases>,
    ) -> Result<(structural::Fragment, Allocation, Frame)> {
        let a = self.analyzer;
        let graph = layout.graph();
        let joined = releases.is_some();
        let fixed_replay = layout.relocated_forms
            && !joined
            && !layout.has_region_roots()
            && handler.is_none()
            && aligned.is_none()
            && proof.is_none()
            && destination != graph.range.begin_rva
            && u.version == 1
            && u.handler_rva.is_none()
            && u.chain.is_none()
            && u.frame_register.is_none()
            && graph.unvisited.is_empty();
        let guarded = if fixed_replay {
            joined::guarded_fixed_probe(a, graph, u)
        } else {
            None
        };
        let probe = joined::region_probe(a, graph)
            .or(guarded.map(|(p, _)| p))
            .or_else(|| {
                if joined {
                    joined::guarded_region_probe(a, graph, u)
                } else {
                    None
                }
            });
        let inherited = u.prologue_size == 0 && !u.codes.is_empty();
        let mut physical;
        let original_u = u;
        let u = if let Some(p) = proof {
            ensure!(
                joined
                    && handler.is_none()
                    && (destination == graph.range.begin_rva
                        || (p.scopes.contributions.len() == 1
                            && p.scopes.contributions.contains_key(&graph.range.begin_rva))
                        || p.fh3.as_ref().is_some_and(|m| {
                            m.permits_group(graph.range.begin_rva, destination, &p.scopes)
                        }))
                    && u.handler_rva == Some(p.handler_rva),
                "unverified handler placement"
            );
            // Separate physical frame decoding from the checked personality.
            physical = u.clone();
            physical.handler_rva = None;
            physical.exception_handler = false;
            physical.termination_handler = false;
            &physical
        } else {
            u
        };
        let cookie = (joined || layout.biased_cookie.is_some()) && u.handler_rva.is_some();
        let gs = proof.and_then(|p| p.cookie).or_else(|| layout.c_cookie());
        let delayed = || {
            if joined {
                homes::split_region(graph, u, probe)
            } else {
                homes::decode_split(graph, u)
            }
        };
        let fh3_slot = proof
            .and_then(|p| p.fh3.as_ref())
            .map(|m| m.unwind_slot())
            .filter(|_| destination != graph.range.begin_rva && u.frame_register.is_none());
        let anchored_owner = proof.filter(|p| aligned::owner_layout(graph, u, p).is_some());
        let frame = if let Some(owner) = anchored_owner {
            ensure!(
                joined && !cookie && gs.is_none() && destination != graph.range.begin_rva,
                "invalid aligned owner placement"
            );
            let frame = Frame::decode_frame(
                graph.instructions().map(|l| &l.instruction),
                u.codes.len(),
                probe.map(|p| p.bytes),
            )?;
            aligned::verify_catch_owner(a, graph, u, &frame, owner, probe)?;
            frame
        } else if let Some(offsets) = proof.and_then(|p| p.cookie_alignment) {
            ensure!(
                joined && destination != graph.range.begin_rva && !cookie && handler.is_none(),
                "unsupported aligned cookie placement"
            );
            aligned::aligned_cookie(
                a,
                graph,
                u,
                probe,
                gs.context("missing aligned cookie")?,
                offsets,
            )?
        } else if let Some(c) = layout.biased_cookie {
            ensure!(
                !joined
                    && cookie
                    && proof.is_none()
                    && destination != graph.range.begin_rva
                    && aligned.is_none()
                    && handler.is_none()
                    && original_u.handler_rva == Some(c.handler_rva),
                "invalid dynamic placement"
            );
            dynamic::prove(a, graph, original_u, c)?
        } else if let (Some(map), Some(c), Some(5)) =
            (proof.and_then(|p| p.fh3.as_ref()), gs, u.frame_register)
        {
            ensure!(
                destination != graph.range.begin_rva && probe.is_none(),
                "unsupported GS FH3 placement"
            );
            joined::scheduled_cookie(graph, u, c, Some(map.unwind_slot()))?
        } else if let (Some(slot), Some(c)) = (fh3_slot, gs) {
            joined::gs_cleanup_frame(a, graph, u, probe, c, slot)?
        } else if let Some(c) = gs {
            let row = a
                .map()
                .lookup(graph.range.begin_rva)
                .context("missing source EH owner")?
                .range;
            joined::checked_cookie_frame(a, graph, original_u, probe, row, c)?
        } else if cookie {
            joined::cookie_frame(a, graph, u, probe).or_else(|original| {
                if destination == graph.range.begin_rva || probe.is_some() {
                    return Err(original);
                }
                let row = a
                    .map()
                    .lookup(graph.range.begin_rva)
                    .context("missing GS owner")?
                    .range;
                let c = a.region_cookie_handler(row)?;
                joined::scheduled_cookie(graph, u, c, None).map_err(|_| original)
            })?
        } else if inherited {
            Frame::inherited_record(
                u,
                graph
                    .instructions()
                    .any(|i| i.instruction.flow == Flow::Call),
                handler,
            )?
        } else if let Some((_, split)) = guarded {
            let frame = homes::decode(graph, u, probe, true)?;
            frame
                .release_paths(graph, Some(split))
                .context("incomplete guarded probe release")?;
            frame
        } else if let Some(base) = relocated_base {
            base
        } else if layout.relocated_forms
            && !joined
            && !layout.has_region_roots()
            && handler.is_none()
            && let Some(frame) = homes::scalar_setup(graph, u, probe)
        {
            frame
        } else if let Some(slot) = fh3_slot
            && let Ok(frame) = homes::cleanup_setup(graph, u, probe, slot)
        {
            frame
        } else if fh3_slot.is_some()
            && let Some(frame) = homes::scalar_cleanup_prefix(graph, u, probe)
        {
            frame
        } else if fh3_slot.is_some()
            && probe.is_none()
            && let Some(frame) = homes::working_cleanup_prefix(graph, u)
        {
            frame
        } else if !joined
            && !layout.has_region_roots()
            && probe.is_none()
            && (handler.is_none()
                || (layout.terminal_site().is_some() && graph.exception.is_some()))
            && u.codes
                .iter()
                .any(|c| matches!(c.op, Operation::Save { .. }))
            && let Ok(setup) = homes::linear(graph, u, handler)
        {
            setup
        } else if u.version == 1
            && !u.codes.is_empty()
            && !u
                .codes
                .iter()
                .any(|c| matches!(c.op, Operation::Save { .. }))
            && graph
                .instructions()
                .next()
                .is_some_and(|l| homes::argument(l, None).is_some())
        {
            if joined
                && destination != graph.range.begin_rva
                && handler.is_none()
                && proof.is_none()
                && probe.is_none()
                && let Some(frame) = homes::relocated_rbp(graph, u)
            {
                frame
            } else {
                homes::argument_prefix(graph, u, probe.map(|p| p.bytes)).or_else(|err| {
                    if handler.is_none()
                        && (joined || probe.is_none() && !layout.has_region_roots())
                        && u.codes
                            .iter()
                            .any(|c| matches!(c.op, Operation::SaveXmm { .. }))
                    {
                        delayed()
                    } else {
                        Err(err)
                    }
                })?
            }
        } else if handler.is_none()
            && u.frame_register.is_none()
            // A disconnected parent with adjacent chained saves needs
            // the joint placement proof before using the wider decoder.
            && (joined || !layout.has_region_roots()
                || !a.map().lookup(graph.range.end_rva)
                    .and_then(|n| n.unwind.as_ref()).and_then(|n|n.chain)
                    .is_some_and(|r| r.begin_rva==graph.range.begin_rva && r.end_rva==graph.range.end_rva))
            && (joined
                || homes::starts_with_argument(graph)
                || probe.is_some()
                || u.codes.iter().any(|c| matches!(c.op,Operation::SaveXmm{..}))
                || u.codes
                    .iter()
                    .any(|c| matches!(c.op, Operation::Save { .. }))
                || graph
                    .instructions()
                    .take_while(|l| l.rva - graph.range.begin_rva < u32::from(u.prologue_size))
                    .any(|l| l.instruction.mnemonic == "lea"))
            && let Ok(frame) = homes::decode(graph, u, probe, joined).or_else(|err|{
                if u.version == 1 && (joined || probe.is_none() && !layout.has_region_roots()) {
                    delayed()
                }else{Err(err)}
            })
        {
            frame
        } else if fixed_replay && let Ok(frame) = homes::split_region(graph, u, probe) {
            // A save can follow a call or a short return path. Check every
            // incoming edge against the saves completed at its target PC.
            // The fixed verifier still checks the intervening body.
            frame
        } else {
            Frame::decode_frame(
                graph.instructions().map(|i| &i.instruction),
                u.codes.len(),
                probe.map(|p| p.bytes),
            )?
        };
        if !cookie && gs.is_none() {
            frame
                .check_fixed_record(original_u, handler.or_else(|| proof.map(|p| p.handler_rva)))
                .or_else(|original| {
                    if let (Some(slot), Some(p)) = (fh3_slot, proof) {
                        homes::cleanup_trailer(graph, &frame, original_u, slot, p.handler_rva)
                            .map_err(|_| original)
                    } else {
                        Err(original)
                    }
                })?;
        }
        let mut allocation = Allocation {
            frame_pointer: frame.frame_pointer.is_some(),
            inherited_stack: if inherited {
                i64::from(frame.size())
            } else {
                0
            },
            ..Default::default()
        };
        let mut forms = BTreeMap::new();
        let vector_homes = allocate::vector_homes(graph);
        for src in &graph.blocks {
            let block = blocks.get(&src.begin_rva).context("missing SSA block")?;
            if joined
                && src.edges.iter().any(|e| {
                    e.kind == cfg::EdgeKind::Jump && e.resolution == cfg::Resolution::Indirect
                })
            {
                ensure!(
                    matches!(&block.exit,Exit::UnknownTarget{site} if site.frontier.transfer==ir::Transfer::IndirectJump && site.condition.is_none() && site.dispatch.is_empty() && site.continuation.is_none())
                        && frame.xmm_saves().next().is_none(),
                    "unverified joined dispatch"
                );
                let prefix = frame.tail_epilogue(
                    &src.instructions
                        .iter()
                        .map(|l| &l.instruction)
                        .collect::<Vec<_>>(),
                )?;
                let mut homes: BTreeSet<_> = frame.homes().map(|(r, _)| r).collect();
                for l in src.instructions[..prefix].iter().rev() {
                    let Some(r) = frame.home_restore(&l.instruction) else {
                        break;
                    };
                    homes.remove(&r);
                }
                ensure!(homes.is_empty(), "unverified joined home restores");
            }
            let (tiles, exit) =
                select::cover_layout(a, block, src, true, None, layout.terminal_site())?;
            // Lockstep allocation forbids copy folding. Padding NOPs have no
            // values, but still need encoder output at the source PC.
            for t in &tiles {
                if t.code.inst.mnemonic == "nop" {
                    forms.insert(t.code.sources[0], t.code.inst.clone());
                }
            }
            let mut selected =
                allocate::assign_tiles(block, tiles, &mut allocation, 14, vector_homes, true)?;
            let last = src.instructions.last().context("empty region")?;
            if let Some(exit) = exit {
                if last.instruction.mnemonic == "nop"
                    && last.instruction.flow == Flow::Next
                    && src.end_rva == graph.range.end_rva
                {
                    // The sole final NOP is a validated terminal call return
                    // PC. Preserve its width instead of widening to a jump.
                    ensure!(
                        src.instructions.len() == 1
                            && last.instruction.len == 1
                            && matches!(block.exit, Exit::UnknownTarget { .. }),
                        "invalid resume boundary"
                    );
                    selected.push(Selected::new(
                        last.rva,
                        instruction("nop", Flow::Next, vec![]),
                    ));
                } else {
                    selected.push(exit);
                }
            } else if last.instruction.flow == Flow::Jump {
                // Compact lowering elides a direct jump to its successor.
                // In protected code the transfer itself occupies a fixed slot.
                let (Exit::Jump { target } | Exit::DirectJump { target, .. }) = &block.exit else {
                    bail!("missing local transfer")
                };
                ensure!(
                    target.rva == src.end_rva
                        && last.instruction.direct_target() == Some(i64::from(target.rva)),
                    "unexpected elided jump"
                );
                let mut j =
                    Selected::new(last.rva, instruction("jmp", Flow::Jump, vec![relative(8)]));
                j.reference = Some(Reference::Local {
                    block_rva: target.rva,
                });
                selected.push(j);
            }
            let release = if let Some(releases) = releases {
                releases.get(&src.begin_rva).copied()
            } else if handler.is_some() && layout.c_cookie().is_some() {
                frame.scoped_home_release(src)
            } else if handler.is_none() && !layout.has_region_roots() {
                frame.home_release(src).map(|proof| proof.delta())
            } else {
                None
            };
            if aligned.is_some() || anchored_owner.is_some() || layout.biased_cookie.is_some() {
                aligned::verify_sequence(src, &selected)?;
            } else {
                allocate::verify_fixed_sequence(src, &selected, probe, release)?;
            }
            super::partial::bind_forms(src, selected, &mut forms)?;
        }
        let source = (proof.is_some() && destination == graph.range.begin_rva)
            || destination == graph.range.begin_rva
                && !joined
                && handler.is_none()
                && !layout.has_region_roots()
                && u.handler_rva.is_none()
                && u.chain.is_none();
        let fragment = if source {
            layout.source_slots(&forms)?
        } else {
            layout.emit_slots(destination, Some(&forms))?
        };
        ensure!(
            fragment.encoded == forms.len() && fragment.retained == 0,
            "incomplete region emission"
        );
        // The slot encoder checks operands, prefixes, source positions,
        // branch targets and re-decoding. Compare the complete product too.
        if source {
            let original = a
                .map()
                .lookup(destination)
                .context("missing source owner")?
                .range;
            ensure!(
                fragment.runtime == Some(original)
                    && fragment.pending_unwind.is_none()
                    && fragment.bytes == a.code_bytes(original.begin_rva, original.end_rva)?,
                "source layout mismatch"
            );
        } else if handler.is_none() {
            let reference = layout.relocate(destination)?;
            ensure!(
                fragment.bytes == reference.bytes && fragment.runtime == reference.runtime,
                "fixed layout mismatch"
            );
        }
        Ok((fragment, allocation, frame))
    }
}
