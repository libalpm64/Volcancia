//! Verified exits to other runtime ranges. Target inspection needs no
//! selection or inlining, and follows only bounded, direct tail chains.
use super::*;
use cfg::{EdgeKind, Resolution};
#[path = "tail_bounds.rs"]
pub(super) mod bounds;
#[path = "tail_cleanup.rs"]
mod tail_cleanup;
#[path = "tail_filter.rs"]
mod tail_filter;

/// Open continuation of an external tail callee following its last call.
/// Only the footprint up to this boundary has been inspected.
#[derive(Debug, Clone, Serialize)]
pub struct TailContinuation {
    pub owner_rva: u32,
    pub site_rva: u32,
    pub resume_rva: u32,
    pub rsp_delta: i64,
}

/// A table consumer with an unproved index bound keeps its current
/// frame. It does not establish an ABI exit or a complete footprint.
#[derive(Debug, Clone, Serialize)]
pub struct OpenDispatch {
    pub owner_rva: u32,
    pub site_rva: u32,
    pub table_rva: u32,
    pub rsp_delta: i64,
}

#[derive(Debug, Serialize)]
pub struct TailCall {
    /// Destination footprints that rely on a checked frameless region,
    /// guarded private index, aligned double-precision XMM save, verified
    /// non-resuming handler or conditional frame setup.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub extended_frames: Vec<u32>,
    /// Return-slot observations in the original reporter, valid only for
    /// this frame-neutral jump. These are not stack arguments.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub return_reads: Vec<u32>,
    pub site_rva: u32,
    pub target_rva: u32,
    pub offset: u32,
    pub rsp_delta: i64,
    /// Fixed stack bytes at this target or its transitive tail destinations.
    pub required: Vec<std::ops::Range<u32>>,
    /// Signature obligations that cannot be reduced to a fixed byte mask.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub open_successors: Vec<ExternalTail>,
    /// Exact import contracts with no arguments beyond the Win64 registers.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub register_imports: Vec<ExternalTail>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub open_continuations: Vec<TailContinuation>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub open_dispatches: Vec<OpenDispatch>,
}

pub(super) fn is_direct(e: &cfg::Edge) -> bool {
    e.kind == EdgeKind::Jump && e.resolution == Resolution::OtherRange && e.target_rva.is_some()
}

/// This transfer leaves the known call graph. Neither its concrete target
/// nor the number of additional stack arguments it consumes is known.
#[derive(Debug, Clone, Serialize)]
pub struct ExternalTail {
    pub site_rva: u32,
    pub target: ExternalTarget,
}

pub(super) fn conditional(e: &cfg::Edge) -> bool {
    e.kind == EdgeKind::Taken
        && matches!(
            e.resolution,
            Resolution::OtherRange | Resolution::OtherInstruction | Resolution::InferredEntry
        )
        && e.target_rva.is_some()
}

// Refine this compilation's copy only. Do not promote the destination
// into the global discovery ledger or infer a signature from its symbol.
pub(super) fn classify_adapters(index: &RangeCompiler<'_, '_>, graph: &mut cfg::Graph) {
    for edge in graph.blocks.iter_mut().flat_map(|b| &mut b.edges) {
        if matches!(edge.kind, EdgeKind::Jump | EdgeKind::Taken)
            && edge.resolution == Resolution::ExecutableGap
            && let Some(pc) = edge.target_rva.and_then(|t| u32::try_from(t).ok())
            && index.declared_adapter(pc).is_some()
        {
            edge.resolution = Resolution::InferredEntry;
            edge.target_owner_rva = Some(pc);
        }
    }
}

pub(super) fn external_edge(e: &cfg::Edge) -> bool {
    conditional(e)
        || e.kind == EdgeKind::Jump
            && matches!(
                e.resolution,
                Resolution::InferredEntry | Resolution::OtherInstruction | Resolution::Indirect
            )
}

// The optional REX.W byte changes the RIP base by one. Accept only
// this exact encoding in addition to the ordinary six-byte slot jump.
fn rex_import_jump(bytes: &[u8]) -> bool {
    matches!(bytes, [0x48, 0xff, 0x25, _, _, _, _])
}

pub(super) fn import_stub(a: &Analyzer<'_>, g: &cfg::Graph) -> Result<ExternalTail> {
    let at = g.range.begin_rva;
    let c = a
        .discovery()?
        .candidates
        .get(&at)
        .context("no discovered stub")?;
    ensure!(
        g.origin == cfg::Origin::ImportThunk
            && c.origin == g.origin
            && c.range.end_rva == g.range.end_rva
            && g.issues.is_empty()
            && g.exception.is_none()
            && g.unvisited.is_empty()
            && a.map().lookup(at).is_none()
            && g.instructions().count() == 1,
        "unverified import stub"
    );
    let item = g.instructions().next().context("missing import jump")?;
    let target = independent::target(a, at, at, &item.instruction)?;
    ensure!(
        item.rva == at
            && item.instruction.flow == Flow::Jump
            && g.range.end_rva.checked_sub(at) == Some(u32::from(item.instruction.len))
            && (item.instruction.len == 6
                || (item.instruction.len == 7
                    && item.instruction.modifier.is_none()
                    && a.rx_code_bytes(at, g.range.end_rva)
                        .is_some_and(rex_import_jump)))
            && matches!(&target,ExternalTarget::Slot{rva,symbol:Some(_)} if g.edges().any(|e|e.resolution==Resolution::Indirect && e.slot_rva==Some(*rva))),
        "expected exact import slot jump"
    );
    Ok(ExternalTail {
        site_rva: at,
        target,
    })
}

// A frameless callback can use a Win64 argument directly or load an
// unindexed pointer. Arithmetic dispatch and table lookups stay out.
fn leaf_callback(g: &cfg::Graph, b: &cfg::Block, name: &str) -> bool {
    let Some((reg, _)) = integer_view(name, 64) else {
        return false;
    };
    // Every incoming path must supply a pointer from a plain load or
    // an unmodified Win64 pointer argument. A scaled table lookup or
    // arithmetic on the target is not a callback proof.
    let mut seen = BTreeSet::new();
    let mut pending = vec![b.begin_rva];
    let mut grounded = false;
    'block: while let Some(at) = pending.pop() {
        if !seen.insert(at) {
            continue;
        }
        if seen.len() > 128 {
            return false;
        }
        let Ok(n) = g.blocks.binary_search_by_key(&at, |x| x.begin_rva) else {
            return false;
        };
        for loc in g.blocks[n].instructions.iter().rev() {
            let i = &loc.instruction;
            if matches!(i.flow, Flow::Jump | Flow::Conditional)
                || matches!(i.mnemonic, "cmp" | "test" | "bt" | "nop")
            {
                continue;
            }
            if i.flow != Flow::Next
                || i.modifier.is_some()
                || !(ops::basic_integer(i.mnemonic)
                    || i.mnemonic.starts_with("cmov")
                    || i.mnemonic.starts_with("set"))
            {
                return false;
            }
            if i.operands.first().and_then(|&o| reg_num(o)) != Some(reg as u8) {
                continue;
            }
            if i.mnemonic != "mov"
                || !matches!(i.operands.as_slice(),
                [Operand::Register{name:dst,bits:64},base_mem!(base, _, 64)]
                if *dst==name && !matches!(*base,"rsp"|"rbp"))
            {
                return false;
            }
            grounded = true;
            continue 'block;
        }
        if at == g.range.begin_rva {
            if !matches!(name, "rcx" | "rdx" | "r8" | "r9") {
                return false;
            }
            grounded = true;
        }
        for pred in &g.blocks {
            if pred
                .edges
                .iter()
                .any(|e| e.resolution == Resolution::Block && e.target_rva == Some(i64::from(at)))
            {
                pending.push(pred.begin_rva);
            }
        }
    }
    grounded
}

pub(super) fn indirect(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    b: &cfg::Block,
    frame: &Frame,
) -> Result<ExternalTail> {
    let item = b.instructions.last().context("empty indirect tail")?;
    let target = independent::target(a, g.range.begin_rva, item.rva, &item.instruction)?;
    // Do not interpret arbitrary dispatches (including indexed jump tables)
    // as ABI exits. The source and generated frames must both be restored.
    ensure!(
        matches!(b.edges.as_slice(),[edge] if edge.kind==EdgeKind::Jump && edge.resolution==Resolution::Indirect && edge.target_rva.is_none())
            && match &target {
                ExternalTarget::Slot { rva, .. } =>
                    b.edges[0].slot_rva == Some(*rva)
                        && rva
                            .checked_add(8)
                            .is_some_and(|end| end <= a.map().headers.image_size),
                ExternalTarget::Memory {
                    operand:
                        Operand::Memory {
                            base: Some(reg),
                            index: None,
                            ..
                        },
                } => !matches!(*reg, "rsp" | "rbp"),
                ExternalTarget::Register { name } =>
                    (frame.size() > 0 || leaf_callback(g, b, name))
                        && matches!(*name, "rax" | "rcx" | "rdx" | "r8" | "r9" | "r10" | "r11"),
                _ => false,
            },
        "unverified indirect tail shape"
    );
    Ok(ExternalTail {
        site_rva: item.rva,
        target,
    })
}

fn check_indirect(
    a: &Analyzer<'_>,
    old: &cfg::Graph,
    src: &cfg::Block,
    dst: &mut cfg::Block,
    body: &Body,
) -> Result<ExternalTail> {
    let expected = indirect(a, old, src, &body.frame)?;
    let f = &body.fragment;
    let item = dst.instructions.last().context("empty generated tail")?;
    let i = &item.instruction;
    let actual = independent::target(a, f.entry_rva, item.rva, i)?;
    ensure!(
        actual == expected.target
            && i.flow == Flow::Jump
            && dst.edges.len() == 1
            && dst.edges[0].kind == EdgeKind::Jump
            && dst.edges[0].target_rva.is_none()
            && f.rsp_deltas[&src.begin_rva] == 0,
        "changed indirect tail"
    );
    let end = dst.end_rva - f.entry_rva;
    let mut fixes = f.fixups.iter().filter(|fix| fix.relative_to_end == end);
    if let ExternalTarget::Slot { rva, symbol } = &actual {
        let fix = fixes.next().context("missing tail slot relocation")?;
        ensure!(
            fix.bits == 32
                && fix.offset + 4 == end
                && match (&fix.target, symbol) {
                    (Reference::Image { rva: addr }, None) => *addr == i64::from(*rva),
                    (
                        Reference::Import {
                            slot_rva,
                            symbol: actual,
                        },
                        Some(name),
                    ) => slot_rva == rva && actual == name,
                    _ => false,
                },
            "wrong tail slot relocation"
        );
        dst.edges[0].slot_rva = Some(*rva);
    }
    ensure!(fixes.next().is_none(), "extra tail fixup");
    dst.edges[0].resolution = Resolution::Indirect;
    Ok(expected)
}

#[derive(Clone, Default)]
pub(super) struct Footprint {
    extended_frames: Vec<u32>,
    required: u128,
    open: Vec<ExternalTail>,
    resumes: Vec<TailContinuation>,
    dispatches: Vec<OpenDispatch>,
}

#[derive(Default)]
pub(super) struct Transfers {
    pub direct: Vec<TailCall>,
    pub indirect: Vec<ExternalTail>,
    pub split: Vec<RangeContinuation>,
}

pub(super) fn validate(
    a: &Analyzer<'_>,
    old: &cfg::Graph,
    new: &mut cfg::Graph,
    body: &Body,
    argc: u8,
    external: bool,
    index: Option<&RangeCompiler<'_, '_>>,
) -> Result<Transfers> {
    let f = &body.fragment;
    if !old.edges().any(|e| is_direct(e) || external_edge(e)) {
        return Ok(Transfers::default());
    }
    // The frame decoder and unwind checks have already validated the
    // prologue stores. A matching XMM restore is a private save-slot load.
    let prologue_bytes = body
        .frame
        .prologue
        .last()
        .map_or(0, |c| u32::from(c.end_offset));
    for loc in old.instructions() {
        if loc.rva - old.range.begin_rva < prologue_bytes
            || body.frame.restore(&loc.instruction).is_some()
        {
            continue;
        }
        // Indexed frame references are outside the fixed-slot proof. Calls
        // using a stack operand need the same bounds as ordinary loads.
        let mask = fixed_arguments(&body.frame, &loc.instruction)?;
        ensure!(
            mask >> (8 * argc.saturating_sub(4)) == 0,
            slots::StackBounds
        );
    }
    let mut transfers = Transfers::default();
    let mut summaries = BTreeMap::<u32, Footprint>::new();
    let mut budget = cfg::MAX_INSTRUCTIONS;
    for (src, dst) in old.blocks.iter().zip(&mut new.blocks) {
        let Some(edge) = src
            .edges
            .iter()
            .find(|e| is_direct(e) || (external && external_edge(e)))
        else {
            continue;
        };
        if edge.resolution == Resolution::Indirect {
            transfers
                .indirect
                .push(check_indirect(a, old, src, dst, body)?);
            continue;
        }
        let target = u32::try_from(edge.target_rva.context("missing tail target")?)?;
        let emitted = dst.instructions.last().context("empty tail block")?;
        let jump = &emitted.instruction;
        let offset = emitted.rva - f.entry_rva;
        let end = dst.end_rva - f.entry_rva;
        let rsp = f.rsp_deltas[&src.begin_rva];
        let guarded = conditional(edge);
        let count = if guarded { 2 } else { 1 };
        ensure!(
            src.edges.len() == count
                && dst.edges.len() == count
                && dst.edges[0].kind == edge.kind
                && jump.direct_target() == edge.target_rva
                && if guarded {
                    jump.flow == Flow::Conditional
                        && jump.len == 6
                        && jump.mnemonic
                            == src
                                .instructions
                                .last()
                                .context("missing conditional")?
                                .instruction
                                .mnemonic
                        && dst.edges[1].kind == EdgeKind::Fallthrough
                        && dst.edges[1].target_rva == Some(i64::from(dst.end_rva))
                        && f.blocks.get(&src.end_rva) == Some(&end)
                } else {
                    jump.flow == Flow::Jump && jump.mnemonic == "jmp" && jump.len == 5
                },
            "changed tail destination"
        );
        let mut fixups = f.fixups.iter().filter(|fix| fix.relative_to_end == end);
        let fix = fixups.next().context("missing tail relocation")?;
        ensure!(
            fixups.next().is_none()
                && fix.offset + 4 == end
                && fix.bits == 32
                && matches!(fix.target,Reference::Image{rva} if rva==i64::from(target)),
            "wrong tail relocation"
        );
        dst.edges[0].resolution = edge.resolution;
        dst.edges[0].target_owner_rva = edge.target_owner_rva.or(Some(target));
        if (guarded || rsp != 0) && body.frame.size() > 0 {
            ensure!(
                rsp == -i64::from(body.frame.size()),
                "split frame depth changed"
            );
            continuation::inherits(a, target, &body.frame)?;
            transfers.split.push(RangeContinuation {
                site_rva: edge.from_rva,
                resume_rva: target,
                offset,
                rsp_delta: rsp,
                unconditional: !guarded,
            });
            continue;
        }
        ensure!(
            edge.resolution != Resolution::OtherInstruction && rsp == 0,
            "unbalanced tail frame"
        );
        let info = match summaries.entry(target) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => {
                e.insert(footprint(a, target, &mut budget, external, index)?)
            }
        };
        let mask = info.required;
        ensure!(
            mask >> (8 * argc.saturating_sub(4)) == 0,
            slots::StackBounds
        );
        transfers
            .direct
            .push(info.contract(edge.from_rva, target, offset, rsp));
    }
    Ok(transfers)
}

impl Footprint {
    fn contract(&self, site_rva: u32, target_rva: u32, offset: u32, rsp_delta: i64) -> TailCall {
        TailCall {
            extended_frames: self.extended_frames.clone(),
            return_reads: Vec::new(),
            site_rva,
            target_rva,
            offset,
            rsp_delta,
            required: arguments::ranges(self.required),
            open_successors: self.open.clone(),
            register_imports: Vec::new(),
            open_continuations: self.resumes.clone(),
            open_dispatches: self.dispatches.clone(),
        }
    }
}
#[derive(Default)]
pub(super) struct FixedTransfers {
    pub calls: Vec<TailCall>,
    pub mask: u128,
    known: BTreeMap<u32, Footprint>,
}
fn register_import(name: &str) -> bool {
    let Some((dll, symbol)) = name.split_once('!') else {
        return false;
    };
    // A checked import slot with a fixed Win64 signature can discharge
    // the tail's incoming stack arguments. This says nothing about the
    // pointees, memory effects, or exception behavior of the import.
    // Keep module and export paired. Variadic and private entries stay open.
    match dll.to_ascii_lowercase().as_str() {
        "kernel32.dll" => matches!(
            symbol,
            "LeaveCriticalSection"
                | "ReleaseSRWLockExclusive"
                | "SetEvent"
                | "ResetEvent"
                | "ReleaseMutex"
                | "SetConsoleMode"
        ),
        "api-ms-win-core-synch-l1-1-0.dll" => matches!(
            symbol,
            "LeaveCriticalSection" | "SetEvent" | "ResetEvent" | "ReleaseMutex"
        ),
        "api-ms-win-crt-runtime-l1-1-0.dll" => {
            matches!(symbol, "_seh_filter_dll" | "_seh_filter_exe")
        }
        "api-ms-win-crt-stdio-l1-1-0.dll" => symbol == "fflush",
        "api-ms-win-crt-heap-l1-1-0.dll" => symbol == "free",
        "msvcrt.dll" => matches!(symbol, "fflush" | "free"),
        "ucrtbased.dll" => symbol == "free",
        "ucrtbase.dll" => matches!(
            symbol,
            "fflush" | "free" | "_seh_filter_dll" | "_seh_filter_exe"
        ),
        "vcruntime140.dll" => matches!(symbol, "memcpy" | "memmove" | "memset"),
        _ => false,
    }
}

fn checked_register_import(imports: &BTreeMap<u32, String>, target: &ExternalTarget) -> bool {
    matches!(target, ExternalTarget::Slot { rva, symbol: Some(name) }
        if imports.get(rva) == Some(name) && register_import(name))
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_tail_imports.rs"]
mod import_tests;

impl FixedTransfers {
    // Keep the original jump target in the emitted contract while
    // deriving its footprint from the checked frame-neutral relay.
    #[allow(clippy::too_many_arguments)]
    pub fn record(
        &mut self,
        index: &RangeCompiler<'_, '_>,
        entry: u32,
        site: u32,
        target: u32,
        budget: &mut usize,
        landing: bool,
        relocated: bool,
    ) -> Result<()> {
        let owner = if landing {
            index
                .structural_image()
                .forwarded_entry(target)
                .context("unverified fixed tail")?
        } else {
            target
        };
        let result = self.record_owner(index, entry, site, target, owner, budget, relocated);
        if result.is_err()
            && relocated
            && !landing
            && let Some(reads) = index.diagnostic_tail(entry, site, target, budget)
        {
            // Never cache an edge-specific certificate by target alone.
            let offset = site
                .checked_sub(entry)
                .context("invalid fixed tail offset")?;
            let mut call = Footprint::default().contract(site, target, offset, 0);
            call.return_reads = reads;
            self.calls.push(call);
            return Ok(());
        }
        result
    }

    #[allow(clippy::too_many_arguments)]
    fn record_owner(
        &mut self,
        index: &RangeCompiler<'_, '_>,
        entry: u32,
        site: u32,
        target: u32,
        owner: u32,
        budget: &mut usize,
        relocated: bool,
    ) -> Result<()> {
        let info = match self.known.entry(target) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => e.insert(if relocated {
                walk_footprint_relocated(
                    index.image_analyzer(),
                    owner,
                    budget,
                    true,
                    Some(index),
                    false,
                    true,
                )?
            } else {
                footprint(index.image_analyzer(), owner, budget, true, Some(index))?
            }),
        };
        self.mask |= info.required;
        let mut call = info.contract(
            site,
            target,
            site.checked_sub(entry)
                .context("invalid fixed tail offset")?,
            0,
        );
        if relocated && !call.open_successors.is_empty() {
            (call.register_imports, call.open_successors) =
                call.open_successors.into_iter().partition(|edge| {
                    checked_register_import(index.image_analyzer().imports(), &edge.target)
                });
        }
        self.calls.push(call);
        Ok(())
    }

    /// Relocated-only fallback for direct tail jumps into executable gaps:
    /// resolves verified E9 thunk chains to inferred candidates or proves
    /// a frameless leaf with zero stack references (e.g. CFG indirect dispatch).
    pub fn record_gap_leaf(
        &mut self,
        index: &RangeCompiler<'_, '_>,
        entry: u32,
        site: u32,
        target: u32,
        budget: &mut usize,
    ) -> Result<()> {
        let a = index.image_analyzer();
        let dest = a.forwarding_end(target).context("unverified fixed tail")?;
        if dest != target && a.discovery()?.candidates.contains_key(&dest) {
            return self.record_owner(index, entry, site, target, dest, budget, true);
        }
        let mut seen = BTreeSet::new();
        self.mask |= verify_gap_leaf_mask(index, dest, budget, 0, &mut seen)?;
        Ok(())
    }
}

fn verify_gap_leaf_mask(
    index: &RangeCompiler<'_, '_>,
    dest: u32,
    budget: &mut usize,
    depth: usize,
    seen: &mut BTreeSet<u32>,
) -> Result<u128> {
    let mut mask = 0u128;
    ensure!(depth <= 2 && seen.insert(dest), "unverified fixed tail");
    let a = index.image_analyzer();
    ensure!(a.map().lookup(dest).is_none(), "unverified fixed tail");
    let section = a
        .map()
        .headers
        .section(dest)
        .context("unverified fixed tail")?;
    let available = match section.virtual_size {
        0 => section.file_size,
        size => size.min(section.file_size),
    };
    let sec_end = section
        .rva
        .checked_add(available)
        .context("unverified fixed tail")?;
    let next_pdata = a
        .map()
        .functions
        .get(
            a.map()
                .functions
                .partition_point(|f| f.range.begin_rva <= dest),
        )
        .map_or(sec_end, |f| f.range.begin_rva);
    let gap_end = sec_end.min(next_pdata).min(dest.saturating_add(4096));
    ensure!(dest < gap_end, "unverified fixed tail");

    let mut pending = vec![dest];
    let mut visited = BTreeSet::new();
    let mut external_targets = Vec::new();
    let mut count = 0usize;
    while let Some(pc) = pending.pop() {
        if !visited.insert(pc) {
            continue;
        }
        ensure!(
            visited.len() <= 16 && pc >= dest && pc < gap_end,
            "unverified fixed tail"
        );
        let mut cur = pc;
        loop {
            count += 1;
            ensure!(count <= 64, "unverified fixed tail");
            *budget = budget.checked_sub(1).context("tail footprint budget")?;
            let limit = gap_end.min(cur.saturating_add(15));
            let inst = volcanica_x64::decode_typed(a.code_bytes(cur, limit)?, cur)
                .context("unverified fixed tail")?;
            let next = cur
                .checked_add(u32::from(inst.len))
                .filter(|&e| e <= gap_end)
                .context("unverified fixed tail")?;
            ensure!(
                (cur..next).all(|r| a.map().lookup(r).is_none()) && !touches_stack_reg(&inst),
                "unverified fixed tail"
            );
            match inst.flow {
                Flow::Next => {
                    ensure!(
                        cfg::preserves_frame(&inst) || cfg::region_step(&inst),
                        "unverified fixed tail"
                    );
                    ensure!(next < gap_end, "unverified fixed tail");
                    cur = next;
                }
                Flow::Return => {
                    ensure!(inst.operands.is_empty(), "unverified fixed tail");
                    break;
                }
                Flow::Trap => {
                    ensure!(
                        inst.modifier.is_none() && matches!(inst.mnemonic, "ud1" | "ud2" | "int3"),
                        "unverified fixed tail"
                    );
                    break;
                }
                Flow::Conditional => {
                    ensure!(next < gap_end, "unverified fixed tail");
                    pending.push(next);
                    let t = u32::try_from(inst.direct_target().context("unverified fixed tail")?)
                        .context("unverified fixed tail")?;
                    if (dest..gap_end).contains(&t) {
                        pending.push(t);
                    } else {
                        external_targets.push(t);
                    }
                    break;
                }
                Flow::Jump => {
                    if let Some(raw) = inst.direct_target() {
                        let t = u32::try_from(raw).context("unverified fixed tail")?;
                        if (dest..gap_end).contains(&t) {
                            pending.push(t);
                        } else {
                            external_targets.push(t);
                        }
                    } else {
                        ensure!(
                            valid_gap_indirect_tail(a, cur, &inst),
                            "unverified fixed tail"
                        );
                    }
                    break;
                }
                Flow::Call => bail!("unverified fixed tail"),
            }
        }
    }
    for ext in external_targets {
        let ext_end = a.forwarding_end(ext).context("unverified fixed tail")?;
        if a.map()
            .lookup(ext_end)
            .is_some_and(|r| r.range.begin_rva == ext_end)
            || a.discovery()?.candidates.contains_key(&ext_end)
        {
            let info = footprint(a, ext_end, budget, true, Some(index))?;
            ensure!(
                info.open.is_empty() && info.resumes.is_empty() && info.dispatches.is_empty(),
                "unverified fixed tail"
            );
            mask |= info.required;
        } else {
            mask |= verify_gap_leaf_mask(index, ext_end, budget, depth + 1, seen)?;
        }
    }
    Ok(mask)
}

fn touches_stack_reg(inst: &volcanica_x64::Decoded) -> bool {
    let is_sp = |r: &str| {
        matches!(
            r,
            "rsp" | "esp" | "sp" | "spl" | "rbp" | "ebp" | "bp" | "bpl"
        )
    };
    inst.operands.iter().any(|op| match op {
        Operand::Register { name, .. } => is_sp(name),
        Operand::Memory { base, index, .. } => base.is_some_and(is_sp) || index.is_some_and(is_sp),
        _ => false,
    })
}

fn valid_gap_indirect_tail(a: &Analyzer<'_>, cur: u32, inst: &volcanica_x64::Decoded) -> bool {
    match inst.operands.as_slice() {
        [Operand::Register { name, bits: 64 }] => {
            matches!(*name, "rax" | "rcx" | "rdx" | "r8" | "r9" | "r10" | "r11")
        }
        [
            Operand::Memory {
                base: Some("rip"),
                index: None,
                displacement,
                bits: 64,
                ..
            },
        ] => cur
            .checked_add(u32::from(inst.len))
            .and_then(|next| next.checked_add_signed(*displacement))
            .and_then(|slot| slot.checked_add(8))
            .is_some_and(|end| end <= a.map().headers.image_size),
        [
            Operand::Memory {
                base: Some(reg),
                index: None,
                ..
            },
        ] => !matches!(*reg, "rsp" | "rbp" | "rip"),
        _ => false,
    }
}

// Only cache full, image-local traversals. The root argument mask and
// all unresolved successor contracts are still checked by each caller.
pub(super) type TailCache = std::sync::Mutex<BTreeMap<u32, (usize, Footprint)>>;

fn footprint(
    a: &Analyzer<'_>,
    target: u32,
    budget: &mut usize,
    external: bool,
    index: Option<&RangeCompiler<'_, '_>>,
) -> Result<Footprint> {
    let Some(idx) = index.filter(|i| external && std::ptr::eq(i.image_analyzer(), a)) else {
        return walk_footprint(a, target, budget, external, index, false);
    };
    if let Some((cost, info)) = idx
        .tail_cache
        .lock()
        .expect("tail cache poisoned")
        .get(&target)
    {
        *budget = budget.checked_sub(*cost).context("tail footprint budget")?;
        return Ok(info.clone());
    }
    let before = *budget;
    let info = walk_footprint(a, target, budget, external, index, false)?;
    if before - *budget >= 8 {
        let mut cache = idx.tail_cache.lock().expect("tail cache poisoned");
        if cache.len() < 32768 {
            cache.insert(target, (before - *budget, info.clone()));
        }
    }
    Ok(info)
}

// Closed frame footprints have stronger requirements than tail contracts.
// Cache only successful proofs, scoped to one immutable image. Charge the
// same walk cost on a hit so parallel scheduling cannot change acceptance.
#[derive(Default)]
pub(super) struct PrivateCache(std::sync::Mutex<BTreeMap<u32, (usize, i32)>>);

impl PrivateCache {
    pub(super) fn boundary(
        &self,
        index: &RangeCompiler<'_, '_>,
        target: u32,
        budget: &mut usize,
    ) -> Option<i32> {
        if let Some(&(cost, start)) = self.0.lock().ok()?.get(&target)
            && cost <= *budget
        {
            *budget = budget.checked_sub(cost)?;
            return Some(start);
        }
        let before = *budget;
        let start = private_start(index, target, budget)?;
        let mut cache = self.0.lock().ok()?;
        if cache.len() < 32768 {
            cache.insert(target, (before - *budget, start));
        }
        Some(start)
    }
}

// A conditional leaf can use the Win64 home slots without moving RSP.
// Prove the two ways into the shared RET and match every stack access
// to a recorded save or its restore. No claim about non-stack memory.
fn guarded_home_leaf(g: &cfg::Graph, u: &UnwindInfo) -> Option<i32> {
    if u.version != 1
        || u.handler_rva.is_some()
        || u.chain.is_some()
        || u.frame_register.is_some()
        || u.stack_bytes != 0
        || u.codes.is_empty()
        || g.exception.is_some()
        || !g.unvisited.is_empty()
    {
        return None;
    }
    let split = frame::EntrySplit::prove(g, u)?;
    let setup = &g.blocks[1];
    let start = g.range.begin_rva;
    let end = start.checked_add(u.prologue_size.into())?;
    let frame = homes::decode(g, u, None, true).ok()?;
    let mut saves: BTreeSet<_> = frame.homes().map(|(reg, _)| reg).collect();
    let stores = &setup.instructions[..setup.instructions.partition_point(|loc| loc.rva < end)];
    if stores.len() != u.codes.len() || stores.len() != saves.len() || setup.end_rva < end {
        return None;
    }
    for (loc, c) in stores.iter().zip(u.codes.iter().rev()) {
        let Operation::Save { register, offset } = c.op else {
            return None;
        };
        let i = &loc.instruction;
        if !matches!(offset, 8 | 16 | 24 | 32)
            || i.mnemonic != "mov"
            || i.modifier.is_some()
            || loc.rva.checked_add(i.len.into())? != start.checked_add(c.end_offset.into())?
            || !matches!(i.operands.as_slice(),[base_mem!("rsp",disp,64),src@Operand::Register{bits:64,..}] if *disp==offset as i32 && reg_num(*src)==Some(register))
        {
            return None;
        }
    }
    let exit = g.blocks.iter().find(|b| b.end_rva == split.leaf)?;
    let first_restore = exit.instructions.len().checked_sub(saves.len())?;
    for loc in &exit.instructions[first_restore..] {
        if !saves.remove(&frame.home_restore(&loc.instruction)?) {
            return None;
        }
    }
    if first_restore == 0 && exit.begin_rva == setup.begin_rva {
        return None;
    }
    for b in &g.blocks {
        if b.begin_rva == split.leaf {
            continue;
        }
        if b.edges.is_empty()
            || b.edges.iter().any(|e| {
                e.resolution != Resolution::Block
                    || e.kind == EdgeKind::Call
                    || (e.target_rva == Some(i64::from(split.leaf))
                        && b.begin_rva != start
                        && (b.begin_rva != exit.begin_rva || e.kind != EdgeKind::Fallthrough))
            })
        {
            return None;
        }
        for (pos, loc) in b.instructions.iter().enumerate() {
            if b.begin_rva == setup.begin_rva && pos < stores.len()
                || b.begin_rva == exit.begin_rva && pos >= first_restore
            {
                continue;
            }
            let i = &loc.instruction;
            if i.modifier.is_some()
                || !matches!(i.flow, Flow::Next | Flow::Jump | Flow::Conditional)
                || (i.flow == Flow::Next
                    && !cfg::preserves_frame(i)
                    && arguments::explicit_transfer(&frame, i, 0).is_none())
                || i.operands.iter().any(|op| {
                    matches!(
                        op,
                        Operand::Register {
                            name: "rsp" | "esp" | "sp" | "spl",
                            ..
                        } | Operand::Memory {
                            base: Some("rsp" | "esp"),
                            ..
                        } | Operand::Memory {
                            index: Some("rsp" | "esp"),
                            ..
                        }
                    )
                })
            {
                return None;
            }
        }
    }
    Some(32)
}

// A guarded entry may capture the unadjusted RSP for home stores.
// EntrySplit checks that this alias is killed before any read or transfer.
// The only subsequent stack reads must be the recorded restores.
pub(super) fn guarded_private(a: &Analyzer<'_>, target: u32, budget: &mut usize) -> Option<i32> {
    let row = a.map().lookup(target)?;
    let u = row.unwind.as_ref()?;
    let g = a.at(target).ok()?;
    *budget = budget.checked_sub(g.instructions().count())?;
    if g.range.begin_rva != target
        || !g.issues.is_empty()
        || a.map()
            .findings
            .iter()
            .any(|x| x.function_rva == Some(target))
    {
        return None;
    }
    if u.stack_bytes == 0 {
        return guarded_home_leaf(&g, u);
    }
    let split = frame::EntrySplit::relocated(&g, u)?;
    let f = homes::decode(&g, u, None, true).ok()?;
    f.check_fixed_record(u, None).ok()?;
    if !f.valid_call_frame() || f.homes().next().is_none() || f.frame_pointer.is_some() {
        return None;
    }
    let ends = f.release_paths(&g, Some(split))?;
    let start = target.checked_add(u.prologue_size.into())?;
    for b in &g.blocks {
        if b.edges
            .iter()
            .any(|e| e.kind != EdgeKind::Call && e.resolution != Resolution::Block)
        {
            return None;
        }
        let end = *ends.get(&b.begin_rva)?;
        if b.begin_rva == split.leaf {
            continue;
        }
        if b.instructions.last()?.instruction.flow == Flow::Return {
            return None;
        }
        let body = if end < b.instructions.len() {
            if !split.released(b, u, &BTreeMap::new()) {
                return None;
            }
            end.checked_sub(f.homes().count())?
        } else {
            end
        };
        for loc in &b.instructions[..body] {
            if loc.rva < start {
                continue;
            }
            let i = &loc.instruction;
            let touches_stack = i.operands.iter().any(|op| {
                matches!(
                    op,
                    Operand::Register {
                        name: "rsp" | "esp" | "sp" | "spl",
                        ..
                    } | Operand::Memory {
                        base: Some("rsp" | "esp"),
                        ..
                    } | Operand::Memory {
                        index: Some("rsp" | "esp"),
                        ..
                    }
                )
            });
            if touches_stack
                || (i.flow == Flow::Next
                    && arguments::explicit_transfer(&f, i, 0).is_none()
                    && !cfg::preserves_frame(i))
            {
                return None;
            }
        }
    }
    Some(32)
}
// A minimum incoming mask alone cannot prove disjointness. Require a
// closed tail chain and exclude all escapes of the target's frame base.
fn private_start(index: &RangeCompiler<'_, '_>, target: u32, budget: &mut usize) -> Option<i32> {
    let info = walk_footprint(
        index.image_analyzer(),
        target,
        budget,
        false,
        Some(index),
        true,
    )
    .ok()?;
    if !info.open.is_empty() || !info.resumes.is_empty() || !info.dispatches.is_empty() {
        return None;
    }
    let bytes = 128 - info.required.leading_zeros();
    Some(32 + bytes.next_multiple_of(8) as i32)
}

// A relocated tail keeps its original destination and unwind metadata.
// Cleanup-only handlers need just their ordinary graph. Returning catches
// require additional evidence for both funclets and continuations. GS
// handlers must agree with the physical cookie initialization.
fn cleanup_tail(
    index: &RangeCompiler<'_, '_>,
    entry: u32,
    budget: &mut usize,
) -> Result<(cfg::Graph, Option<Frame>)> {
    let a = index.image_analyzer();
    let row = a.map().lookup(entry).context("missing cleanup owner")?;
    let u = row.unwind.as_ref().context("missing cleanup unwind")?;
    ensure!(
        row.range.begin_rva == entry && u.chain.is_none() && u.termination_handler,
        "unverified handler row"
    );
    let image = index.structural_image();
    let mut expected_end = row.range.end_rva;
    let (g, frame) = if let Ok(c) = a.region_cookie_handler(row.range) {
        if let Ok((layout, resumes)) = image.chained_layout(&[row.range]) {
            ensure!(
                resumes.is_empty()
                    && !layout.has_region_roots()
                    && layout.open_tables.is_empty()
                    && layout.terminal_site().is_none(),
                "alternate GS entries"
            );
            let g = layout.into_tail_graph().0;
            let frame = joined::cookie_frame(a, &g, u, None)
                .or_else(|_| joined::scheduled_cookie(&g, u, c, None))?;
            (g, Some(frame))
        } else {
            let (g, frame, end) = index.cookie_tail(row.range, u, c)?;
            expected_end = end;
            (g, Some(frame))
        }
    } else if u.frame_register.is_none()
        && u.stack_bytes == 328
        && u.prologue_size == 25
        && let Ok(layout) = image.static_c_layout(entry)
        && let Some(cookie) = layout.c_cookie()
    {
        let g = layout.graph();
        ensure!(
            layout.open_tables.is_empty() && layout.terminal_site().is_none() && u.codes.len() == 1,
            "unsupported jump buffer frame"
        );
        let frame = joined::checked_cookie_frame(a, g, u, None, row.range, cookie)?;
        let ssa = layout.lift_exception_ssa()?;
        ssa.table()
            .verify_jump_actions(a, g, budget)
            .context("unverified jump actions")?;
        let mut graph = layout.into_tail_graph().0;
        graph.exception = None;
        (graph, Some(frame))
    } else if let Ok((g, proof)) = image.cleanup_caller_graph(row.range) {
        ensure!(u.handler_rva == Some(proof.handler_rva), "wrong EH handler");
        (g, None)
    } else {
        (index.catch_tail(row.range, u)?, None)
    };
    ensure!(
        g.exception.is_none()
            && g.range.begin_rva == entry
            && g.range.end_rva == expected_end
            && g.edges()
                .all(|e| e.kind == EdgeKind::Call || e.resolution != Resolution::Indirect),
        "unverified target dispatch"
    );
    Ok((g, frame))
}
fn walk_footprint(
    a: &Analyzer<'_>,
    target: u32,
    budget: &mut usize,
    external: bool,
    index: Option<&RangeCompiler<'_, '_>>,
    closed_stack: bool,
) -> Result<Footprint> {
    walk_footprint_relocated(a, target, budget, external, index, closed_stack, false)
}

#[allow(clippy::too_many_arguments)]
fn walk_footprint_relocated(
    a: &Analyzer<'_>,
    target: u32,
    budget: &mut usize,
    external: bool,
    index: Option<&RangeCompiler<'_, '_>>,
    closed_stack: bool,
    relocated: bool,
) -> Result<Footprint> {
    let mut open = vec![];
    let mut resumes = vec![];
    let mut dispatches = vec![];
    let mut extended_frames = BTreeSet::new();
    let mut pending = vec![target];
    let mut seen = BTreeSet::new();
    let mut required = 0;
    while let Some(entry) = pending.pop() {
        if !seen.insert(entry) {
            continue;
        }
        ensure!(seen.len() <= 32, "tail chain limit");
        let inferred = if external {
            a.discovery()?.candidates.get(&entry)
        } else {
            None
        };
        if inferred.is_some_and(|c| c.origin == cfg::Origin::ImportThunk) {
            open.push(import_stub(a, &a.at(entry)?)?);
            continue;
        }
        if external && inferred.is_none() && a.map().lookup(entry).is_none() {
            open.push(
                index
                    .and_then(|i| i.declared_adapter(entry))
                    .context("unrecorded tail target")?,
            );
            continue;
        }
        let unwind = a.map().lookup(entry).and_then(|r| r.unwind.as_ref());
        let handler = unwind.and_then(|u| u.handler_rva);
        let mut landing = None;
        let mut terminal = None;
        let mut counted_home = false;
        let mut delayed_homes = false;
        let mut cleanup = false;
        let mut cookie_frame = None;
        let (mut g, bounded, tables) = if external && handler.is_some() {
            let owner = index.context("unverified tail target")?;
            match owner.tail_layout(entry) {
                Ok(layout) => {
                    if relocated
                        && !layout.has_region_roots()
                        && layout.open_tables.is_empty()
                        && unwind.is_some_and(|u| {
                            u.exception_handler != u.termination_handler
                                && u.codes
                                    .iter()
                                    .any(|c| matches!(c.op, Operation::Save { .. }))
                        })
                    {
                        landing = layout.lift_exception_ssa().ok();
                        terminal = layout.terminal_site();
                    }
                    layout.into_tail_graph()
                }
                Err(err) => {
                    if !relocated || closed_stack {
                        return Err(err);
                    }
                    if let Ok((graph, frame)) = cleanup_tail(owner, entry, budget) {
                        cleanup = true;
                        cookie_frame = frame;
                        extended_frames.insert(entry);
                        (graph, BTreeSet::new(), BTreeMap::new())
                    } else {
                        // Only the non-resuming static C profile may supply this
                        // fallback. Verify every action before accepting the tail.
                        let Some(layout) = unwind
                            .filter(|u| {
                                u.termination_handler
                                    && !u.exception_handler
                                    && u.frame_register.is_none()
                                    && u.codes
                                        .iter()
                                        .any(|c| matches!(c.op, Operation::Save { .. }))
                            })
                            .and_then(|_| owner.structural_image().static_c_layout(entry).ok())
                            .filter(|l| {
                                !l.has_region_roots()
                                    && l.open_tables.is_empty()
                                    && l.terminal_site().is_none()
                            })
                        else {
                            return Err(err);
                        };
                        landing = Some(layout.lift_exception_ssa()?);
                        layout.into_tail_graph()
                    }
                }
            }
        } else {
            let ordinary = arguments::switches::extend(a, a.at(entry)?);
            if (external || closed_stack)
                && inferred.is_none()
                && ordinary.edges().any(conditional)
                && let Some(index) = index
                && let Ok(layout) = index.chained_tail(&ordinary)
            {
                extended_frames.insert(entry);
                layout.into_tail_graph()
            } else if (external || closed_stack)
                && !ordinary.unvisited.is_empty()
                && ordinary
                    .edges()
                    .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
                && let Some(layout) = index.and_then(|i| i.tail_layout(entry).ok())
                && (!layout.open_tables.is_empty()
                    || layout.graph().blocks.len() > ordinary.blocks.len())
            {
                layout.into_tail_graph()
            } else if external
                && handler.is_none()
                && !ordinary.unvisited.is_empty()
                && ordinary
                    .edges()
                    .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
                && let Some((expanded, tables)) =
                    index.and_then(|i| i.dispatch_footprint(&ordinary))
            {
                (expanded, BTreeSet::new(), tables)
            } else {
                (ordinary, BTreeSet::new(), BTreeMap::new())
            }
        };
        if external && let Some(index) = index {
            classify_adapters(index, &mut g);
        }
        ensure!(
            (!closed_stack || tables.is_empty())
                && g.issues.is_empty()
                && g.exception.is_some() == (handler.is_some() && !cleanup)
                && (external || handler.is_none())
                && !a
                    .map()
                    .findings
                    .iter()
                    .any(|x| x.function_rva == Some(entry)),
            "unverified tail target"
        );
        *budget = budget
            .checked_sub(g.instructions().count())
            .context("tail footprint budget")?;
        let first = g.blocks.first().context("empty target")?;
        ensure!(first.begin_rva == entry, "tail target entry");
        let mut body_pc = entry;
        let mut split_setup = false;
        let mut guarded_release = None;
        let frame = if let Some(candidate) = inferred {
            // Discovery verifies frameless leaves and single-hop thunks.
            // Their stack arguments still belong to the original caller.
            ensure!(
                (matches!(
                    g.origin,
                    cfg::Origin::LeafCandidate | cfg::Origin::JumpThunk
                ) || (g.origin == cfg::Origin::FramelessRegion
                    && independent::frameless(a, &g, false)))
                    && candidate.origin == g.origin
                    && candidate.range.end_rva == g.range.end_rva
                    && a.map().lookup(entry).is_none(),
                "unverified inferred tail"
            );
            a.independent_alignment(&g)?;
            Frame::decode(std::iter::empty(), 0)?
        } else {
            let record = a
                .map()
                .lookup(entry)
                .filter(|r| r.range.begin_rva == entry && g.origin == cfg::Origin::Runtime)
                .context("unrecorded tail target")?;
            let unwind = record.unwind.as_ref().context("tail target unwind")?;
            let (f, start) = if let Some(f) = cookie_frame {
                (
                    f,
                    entry
                        .checked_add(unwind.prologue_size.into())
                        .context("GS prologue overflow")?,
                )
            } else {
                homes::call_frame(&g, unwind, handler, false)
                    .or_else(|err| {
                        if relocated
                            && handler.is_none()
                            && g.unvisited.is_empty()
                            && let Some((frame, end)) = probed_target(a, &g, unwind)
                        {
                            split_setup = true;
                            extended_frames.insert(entry);
                            return Ok((frame, end));
                        }
                        if relocated
                            && external
                            && !closed_stack
                            && handler.is_none()
                            && let Some((frame, end, guard)) = home_probe_target(a, &g, unwind)
                        {
                            split_setup = true;
                            guarded_release = guard;
                            extended_frames.insert(entry);
                            return Ok((frame, end));
                        }
                        // The guard can return without allocating. Prove that every
                        // framed path releases the full stack before the shared RET.
                        // The setup block contains only verified unwind operations.
                        if relocated
                            && external
                            && !closed_stack
                            && handler.is_none()
                            && let Some(split) = frame::EntrySplit::relocated(&g, unwind)
                            && let Ok(f) = homes::decode(&g, unwind, None, true)
                            && (f.homes().next().is_none() || !split.captured)
                            && f.check_fixed_record(unwind, None).is_ok()
                            && let Some(ends) = f.release_paths(&g, Some(split))
                        {
                            let start = entry
                                .checked_add(unwind.prologue_size.into())
                                .context("guard overflow")?;
                            split_setup = true;
                            guarded_release = Some(GuardedRelease { split, ends });
                            extended_frames.insert(entry);
                            return Ok((f, start));
                        }
                        Err(err)
                    })
                    .context("tail target frame")?
            };
            if landing.as_ref().is_some_and(|ssa| {
                ssa.table()
                    .ranges
                    .iter()
                    .any(|r| r.landing_offset.is_none())
            }) || f.homes().next().is_some()
                || homes::captures_entry(&g)
                || f.frame_pointer.map(|_| 5) != unwind.frame_register
            {
                let standalone =
                    relocated && external && !closed_stack && !split_setup && handler.is_none();
                let complete = start - entry == u32::from(unwind.prologue_size);
                // Only call_frame's split decoder can stop at the allocation.
                // It matches every later save and checks the completed save
                // set on every edge. Walk the intervening body from start,
                // including paths that return before a register is saved.
                delayed_homes = standalone
                    && start - entry < u32::from(unwind.prologue_size)
                    && f.homes().next().is_some()
                    && f.frame_pointer.is_none()
                    && !homes::captures_entry(&g)
                    && f.xmm_saves().next().is_none();
                ensure!(
                    delayed_homes
                        || ((cleanup || handler.is_none() || landing.is_some())
                            && complete
                            && (f.homes().next().is_some()
                                || (standalone && working_rbp_target(&g, &f, unwind, start)))),
                    "tail requires incoming save proof"
                );
                counted_home = verify_saved_target(
                    a,
                    &g,
                    &f,
                    start,
                    (landing.as_ref(), terminal),
                    guarded_release.as_ref(),
                    budget,
                )?;
                extended_frames.insert(entry);
            } else {
                terminal = None;
            }
            body_pc = start;
            if start - entry != u32::from(unwind.prologue_size)
                || first.instructions.partition_point(|l| l.rva < start) != f.prologue.len()
            {
                extended_frames.insert(entry);
            }
            f
        };
        if g.origin == cfg::Origin::FramelessRegion
            || first
                .instructions
                .iter()
                .take(frame.prologue.len())
                .any(|l| l.instruction.mnemonic == "movapd")
        {
            extended_frames.insert(entry);
        }
        if closed_stack {
            ensure!(
                frame.frame_pointer.is_none()
                    && !homes::captures_entry(&g)
                    && g.exception.is_none(),
                "unbounded incoming frame"
            );
        }
        let stack_bounds = fixed::invariants::Bounds::default();
        let shared = if external {
            guarded_release
                .map(|g| g.ends)
                .or_else(|| frame.shared_epilogues(&g))
        } else {
            None
        };
        for b in &g.blocks {
            let mut tail = false;
            for edge in &b.edges {
                if edge.kind == EdgeKind::Call {
                    continue;
                }
                // All decoded case blocks are checked below, including
                // their real returns and the incoming slots they reference.
                if external
                    && edge.kind == EdgeKind::Jump
                    && edge.resolution == Resolution::Indirect
                {
                    if bounded.contains(&b.begin_rva) {
                        continue;
                    }
                    if let Some(&table_rva) = tables.get(&b.begin_rva) {
                        dispatches.push(OpenDispatch {
                            owner_rva: entry,
                            site_rva: edge.from_rva,
                            table_rva,
                            rsp_delta: -i64::from(frame.size()),
                        });
                        continue;
                    }
                }
                // An exceptional landing pad may jump to a shared cleanup
                // with the same physical saves and personality. Validate the
                // original unwind-resume call, retaining its return PC.
                if external
                    && shared.is_none()
                    && is_direct(edge)
                    && let Some(personality) = handler
                    && let Some(dst) = edge.target_rva.and_then(|t| u32::try_from(t).ok())
                    && let Some(record) = a.map().lookup(dst).filter(|r| r.range.begin_rva == dst)
                    && let Some(info) = record.unwind.as_ref()
                    && continuation::matching_frame(a, dst, &frame, Some(personality)).is_ok()
                    && let Some(layout) = index.and_then(|i| i.tail_layout(dst).ok())
                    && let Some(resume) = layout.cleanup_resume()
                {
                    Frame::inherited_record(info, true, handler)?;
                    let cold = layout.graph();
                    *budget = budget
                        .checked_sub(cold.instructions().count())
                        .context("tail footprint budget")?;
                    ensure!(
                        cold.edges().all(|e| e.kind == EdgeKind::Call
                            || continuation::is_end(e)
                            || e.resolution == Resolution::Block),
                        "branch in shared cleanup"
                    );
                    for loc in cold.instructions() {
                        let op = &loc.instruction;
                        ensure!(
                            matches!(op.flow, Flow::Call | Flow::Jump | Flow::Conditional)
                                || (op.flow == Flow::Next
                                    && arguments::outgoing_transfer(&frame, op, 0).is_some()),
                            "unknown cleanup frame state"
                        );
                        required |= fixed_arguments(&frame, op)?;
                    }
                    resumes.push(TailContinuation {
                        owner_rva: dst,
                        site_rva: resume,
                        resume_rva: cold.range.end_rva,
                        rsp_delta: -i64::from(frame.size()),
                    });
                    continue;
                }
                // Inspect fixed reads in the inherited body before accepting its exit.
                if external
                    && shared.is_none()
                    && edge.resolution == Resolution::OtherRange
                    && (conditional(edge) || is_direct(edge))
                    && let Some(dst) = edge.target_rva.and_then(|t| u32::try_from(t).ok())
                    && continuation::inherits(a, dst, &frame).is_ok()
                    && let Some(info) = a.map().lookup(dst).and_then(|r| r.unwind.as_ref())
                {
                    let cold = a.at(dst)?;
                    ensure!(
                        cold.issues.is_empty()
                            && Frame::cold(&cold, info).is_ok()
                            && cold.blocks.last().is_some_and(|b| b
                                .instructions
                                .last()
                                .is_some_and(|i| i.instruction.mnemonic == "ud2")
                                || continuation::eligible(a, &cold, b)),
                        "unknown split footprint"
                    );
                    *budget = budget
                        .checked_sub(cold.instructions().count())
                        .context("tail footprint budget")?;
                    for loc in cold.instructions() {
                        if frame.restore(&loc.instruction).is_none() {
                            required |= fixed_arguments(&frame, &loc.instruction)?;
                        }
                    }
                    if let Some(last) = cold.blocks.last()
                        && continuation::eligible(a, &cold, last)
                    {
                        resumes.push(TailContinuation {
                            owner_rva: dst,
                            site_rva: last.begin_rva,
                            resume_rva: cold.range.end_rva,
                            rsp_delta: -i64::from(frame.size()),
                        });
                    }
                    continue;
                }
                // As for a root, retain the active frame and precise
                // continuation. A return from the final call is possible.
                if external && continuation::is_end(edge) && continuation::eligible(a, &g, b) {
                    if landing.is_some() && terminal == Some(edge.from_rva) {
                        continue;
                    }
                    resumes.push(TailContinuation {
                        owner_rva: entry,
                        site_rva: b.begin_rva,
                        resume_rva: g.range.end_rva,
                        rsp_delta: -i64::from(frame.size()),
                    });
                    continue;
                }
                if external && conditional(edge) {
                    ensure!(frame.size() == 0, "conditional tail with a live frame");
                    pending.push(u32::try_from(
                        edge.target_rva.context("missing conditional destination")?,
                    )?);
                } else if external && external_edge(edge) && edge.resolution == Resolution::Indirect
                {
                    open.push(indirect(a, &g, b, &frame)?);
                    tail = true;
                } else if is_direct(edge) || (external && external_edge(edge)) {
                    pending.push(u32::try_from(
                        edge.target_rva.context("missing tail target")?,
                    )?);
                    tail = true;
                } else if relocated
                    && external
                    && edge.kind == EdgeKind::Jump
                    && edge.resolution == Resolution::ExecutableGap
                {
                    let raw = u32::try_from(edge.target_rva.context("missing tail target")?)?;
                    let dest = a.forwarding_end(raw).context("unknown tail successor")?;
                    if a.map()
                        .lookup(dest)
                        .is_some_and(|r| r.range.begin_rva == dest)
                        || a.discovery()?.candidates.contains_key(&dest)
                    {
                        pending.push(dest);
                    } else {
                        let mut seen_gap = BTreeSet::new();
                        required |= verify_gap_leaf_mask(
                            index.context("unknown tail successor")?,
                            dest,
                            budget,
                            0,
                            &mut seen_gap,
                        )
                        .context("unknown tail successor")?;
                    }
                    tail = true;
                } else {
                    ensure!(
                        edge.resolution == Resolution::Block,
                        "unknown tail successor"
                    );
                    ensure!(
                        frame.prologue.is_empty() || edge.target_rva != Some(i64::from(entry)),
                        "target reenters frame"
                    );
                }
            }
            let code = b
                .instructions
                .iter()
                .map(|i| &i.instruction)
                .collect::<Vec<_>>();
            let start = if b.begin_rva == entry || (split_setup && b.begin_rva < body_pc) {
                b.instructions.partition_point(|l| l.rva < body_pc)
            } else {
                0
            };
            let end = if let Some(ends) = &shared {
                ends[&b.begin_rva]
            } else if tail {
                frame.tail_epilogue(&code)?
            } else if code.last().is_some_and(|i| i.flow == Flow::Return) {
                saved_return_prefix(&frame, b, &code)?
            } else {
                code.len()
            };
            for (offset, i) in code
                .get(start..end)
                .context("split target frame")?
                .iter()
                .enumerate()
            {
                if closed_stack {
                    ensure!(
                        !i.operands.iter().any(|op| matches!(
                            op,
                            Operand::Register {
                                name: "rsp" | "esp" | "sp" | "spl",
                                ..
                            } | Operand::Memory {
                                index: Some("rsp" | "esp"),
                                ..
                            } | Operand::Memory {
                                base: Some("rsp" | "esp"),
                                bits: 0,
                                ..
                            }
                        )),
                        "derived incoming frame"
                    );
                }
                // Reuse the caller analysis's conservative frame-write check.
                if i.flow == Flow::Next
                    && arguments::explicit_transfer(&frame, i, 0).is_none()
                    && !(frame.frame_pointer.is_none() && cfg::preserves_frame(i))
                {
                    ensure!(cfg::region_step(i), "unknown target stack state");
                    // Keep verified secondary roots when only the region proof
                    // makes a compact tail eligible.
                    extended_frames.insert(entry);
                }
                if i.flow == Flow::Call {
                    ensure!(
                        frame.valid_call_frame(),
                        "invalid call frame in tail target"
                    );
                }
                // Only matched saves and restores are outside the target's
                // argument footprint. verify_saved_target checked all other
                // accesses for overlap with the integer save slots.
                let loc = &b.instructions[start + offset];
                if (delayed_homes
                    && (frame.late_home(entry, loc) || frame.home_restore(i).is_some()))
                    || frame.vector_save_at(entry, loc)
                    || frame.restore(i).is_some()
                {
                    if i.mnemonic == "movapd" {
                        extended_frames.insert(entry);
                    }
                } else if bounds::private(&frame, &g, b, start + offset)
                    || counted_home
                        && indexed_home_store(
                            &frame,
                            &g,
                            &b.instructions[start + offset],
                            &stack_bounds,
                        )
                        .is_some()
                {
                    extended_frames.insert(entry);
                } else {
                    required |= fixed_arguments(&frame, i)?;
                }
            }
        }
    }
    Ok(Footprint {
        extended_frames: extended_frames.into_iter().collect(),
        required,
        open,
        resumes,
        dispatches,
    })
}

// The probe returns to the allocation instruction with RAX unchanged.
// Skip that one continuation only after matching the whole unwind prefix.
fn probed_target(a: &Analyzer<'_>, g: &cfg::Graph, u: &UnwindInfo) -> Option<(Frame, u32)> {
    if u.version != 1
        || !u
            .codes
            .iter()
            .all(|c| matches!(c.op, Operation::Push { .. } | Operation::Allocate { .. }))
    {
        return None;
    }
    let bytes = arguments::probe_size(a, g).ok()?;
    let sub = g.blocks.get(1)?.instructions.first()?;
    let end = sub.rva.checked_add(sub.instruction.len.into())?;
    if g.range.begin_rva.checked_add(u.prologue_size.into())? != end {
        return None;
    }
    let frame = Frame::decode_frame(
        g.instructions().map(|l| &l.instruction),
        u.codes.len(),
        Some(bytes),
    )
    .ok()?;
    frame.check_fixed_record(u, None).ok()?;
    Some((frame, end))
}

// The helper and its unique continuation are verified by the region probe
// check. Only skip the prefix through SUB when every home store and push
// also agrees with the unwind record. Saved homes still need the full
// restore and overlap proof in verify_saved_target.
fn home_probe_target(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
) -> Option<(Frame, u32, Option<GuardedRelease>)> {
    if u.version != 1 || !g.unvisited.is_empty() || g.exception.is_some() {
        return None;
    }
    let first = g.blocks.first()?;
    let (probe, split) = match first.instructions.last()?.instruction.flow {
        Flow::Conditional => {
            if first.instructions.iter().any(|l| {
                l.instruction
                    .operands
                    .iter()
                    .any(|op| matches!(op, Operand::Memory { .. }))
            }) {
                return None;
            }
            let (p, s) = joined::guarded_setup(a, g, u)?;
            (p, Some(s))
        }
        Flow::Call => (joined::region_probe(a, g)?, None),
        _ => return None,
    };
    let index = usize::from(split.is_some());
    let sub = g.blocks.get(index + 1)?.instructions.first()?;
    let end = sub.rva.checked_add(sub.instruction.len.into())?;
    if g.range.begin_rva.checked_add(u.prologue_size.into())? != end
        || g.blocks[index]
            .instructions
            .iter()
            .any(|l| homes::capture(&l.instruction).is_some())
    {
        return None;
    }
    let frame = homes::decode(g, u, Some(probe), true).ok()?;
    if frame.frame_pointer.is_some() {
        return None;
    }
    let guard = if let Some(split) = split {
        Some(GuardedRelease {
            split,
            ends: frame.release_paths(g, Some(split))?,
        })
    } else {
        None
    };
    Some((frame, end, guard))
}

// The CRT filter saves the establisher frame in RBP but never dereferences
// it. Its two arguments come from the exception record in RCX.
fn independent_filter(a: &Analyzer<'_>, entry: u32) -> Option<()> {
    let row = a.map().lookup(entry)?;
    let u = row.unwind.as_ref()?;
    let g = a.at(entry).ok()?;
    if row.range.begin_rva != entry
        || g.exception.is_some()
        || !g.issues.is_empty()
        || g.blocks.len() != 2
        || g.unvisited.iter().any(|gap| {
            gap.end_rva != row.range.end_rva
                || gap.end_rva - gap.begin_rva != 1
                || a.code_bytes(gap.begin_rva, gap.end_rva).ok() != Some(&[0xcc][..])
        })
    {
        return None;
    }
    let frame = Frame::checked_prefix(g.blocks[0].instructions.iter(), u, None).ok()?;
    let code: Vec<_> = g.instructions().map(|l| &l.instruction).collect();
    let end = frame.epilogue(&code).ok()?;
    let [base, record, context, status, call, nop] =
        code.get(frame.body_start(&g.blocks[0])..end)?
    else {
        return None;
    };
    if !frame.valid_call_frame()
        || frame.saved != [5]
        || frame.size() != 40
        || frame.prologue.len() != 2
        || frame.frame_pointer.is_some()
        || ![base, record, context, status]
            .iter()
            .all(|i| i.mnemonic == "mov" && i.modifier.is_none())
        || !matches!(
            base.operands.as_slice(),
            [
                Operand::Register {
                    name: "rbp",
                    bits: 64
                },
                Operand::Register {
                    name: "rdx",
                    bits: 64
                }
            ]
        )
        || !matches!(
            record.operands.as_slice(),
            [
                Operand::Register {
                    name: "rax",
                    bits: 64
                },
                base_mem!("rcx", 0, 64)
            ]
        )
        || !matches!(
            context.operands.as_slice(),
            [
                Operand::Register {
                    name: "rdx",
                    bits: 64
                },
                Operand::Register {
                    name: "rcx",
                    bits: 64
                }
            ]
        )
        || !matches!(
            status.operands.as_slice(),
            [
                Operand::Register {
                    name: "ecx",
                    bits: 32
                },
                base_mem!("rax", 0, 32)
            ]
        )
        || call.flow != Flow::Call
        || call.modifier.is_some()
        || nop.mnemonic != "nop"
        || nop.len != 1
    {
        return None;
    }
    let target = u32::try_from(call.direct_target()?).ok()?;
    let slot = crate::structural::thunk(a, target)?;
    let (dll, symbol) = a.imports().get(&slot)?.split_once('!')?;
    (matches!(
        dll.to_ascii_lowercase().as_str(),
        "api-ms-win-crt-runtime-l1-1-0.dll" | "ucrtbase.dll"
    ) && symbol == "_seh_filter_exe")
        .then_some(())
}

// A pushed RBP can address a fixed frame without UWOP_SET_FPREG. call_frame
// decoded the physical setup, including any argument stores. Only use that
// bias after the complete setup. The ordinary exit and argument walks below
// still check the pops, every direct access and the transitive byte mask.
fn working_rbp_target(g: &cfg::Graph, f: &Frame, u: &UnwindInfo, start: u32) -> bool {
    if f.frame_pointer.is_none()
        || !f.saved.contains(&5)
        || u.frame_register.is_some()
        || f.check_fixed_record(u, None).is_err()
        || homes::captures_entry(g)
        || !g.unvisited.is_empty()
        || g.edges().any(|e| {
            e.kind != EdgeKind::Call
                && e.resolution == Resolution::Block
                && e.target_rva.is_none_or(|to| to < i64::from(start))
        })
    {
        return false;
    }
    g.instructions().filter(|l| l.rva >= start).all(|l| {
        let i = &l.instruction;
        i.operands.iter().all(|op| match *op {
            Operand::Register {
                name: "rbp" | "ebp" | "bp" | "bpl",
                ..
            } => i.mnemonic == "pop",
            Operand::Memory {
                base: Some(base @ ("rsp" | "rbp")),
                displacement,
                ..
            } if i.mnemonic == "lea" => f
                .entry_base(base)
                .and_then(|offset| offset.checked_add(displacement))
                .is_some_and(|at| {
                    (-f.size()..f.private_end()).contains(&at) || (8..40).contains(&at)
                }),
            _ => true,
        })
    })
}

// A dedicated R11 epilogue has no body instructions. Only exclude it
// when the block proves every home restore, the exact stack delta,
// the ordered pops and RET. The saved-register flow still visits it.
fn saved_return_prefix(frame: &Frame, b: &cfg::Block, code: &[&Decoded]) -> Result<usize> {
    if frame.scoped_home_release(b).is_some() {
        return Ok(0);
    }
    frame.epilogue(code)
}

struct GuardedRelease {
    split: frame::EntrySplit,
    ends: BTreeMap<u32, usize>,
}

// A tail inherits the caller's home area. Before treating a restore
// as private, check every overlapping access and every path to an exit.
// Incoming argument ownership is still checked by walk_footprint.
fn verify_saved_target(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    start: u32,
    (landing, terminal): (Option<&ir::ExceptionSsa>, Option<u32>),
    guard: Option<&GuardedRelease>,
    budget: &mut usize,
) -> Result<bool> {
    let ordinary = landing
        .is_none()
        .then(|| ir::lift_independent(g))
        .transpose()?;
    let mut termination = false;
    let blocks = if let Some(ssa) = landing {
        let h = g
            .exception
            .as_ref()
            .and_then(|e| e.handler.as_ref())
            .context("missing saved target handler")?;
        let table = ssa.table();
        let entry = g.range.begin_rva;
        if h.unwind {
            termination = true;
            tail_cleanup::verify(a, g, frame, start, ssa)
                .context("unverified termination action")?;
        } else {
            ensure!(
                table.matches_c_handler(h)
                    && h.dispatch
                    && !h.unwind
                    && !table.ranges.is_empty()
                    && table.ranges.iter().all(|r| {
                        r.start_offset >= start - entry
                            && r.landing_offset.is_some_and(|p| p >= start - entry)
                    }),
                "unverified saved target scopes"
            );
            for action in table
                .ranges
                .iter()
                .map(|r| r.action)
                .collect::<BTreeSet<_>>()
            {
                ensure!(
                    if homes::captures_entry(g) {
                        tail_filter::verify(a, g, frame, start, action, budget).is_some()
                    } else {
                        action == 1 || independent_filter(a, action).is_some()
                    },
                    "unverified saved target filter"
                );
            }
            ensure!(
                ssa.entries().iter().all(|&pc| pc == entry || pc >= start)
                    && frame.frame_pointer.is_none()
                    && g.edges().all(|e| e.kind == EdgeKind::Call
                        || (e.resolution == Resolution::Block
                            && e.target_rva.is_some_and(|to| to >= i64::from(start)))
                        || (continuation::is_end(e) && terminal == Some(e.from_rva))),
                "unsupported saved target handler"
            );
        }
        ssa.blocks()
    } else {
        &ordinary.as_ref().context("missing ordinary tail")?.blocks
    };
    ensure!(blocks.len() == g.blocks.len(), "incomplete saved target");
    let mut events = BTreeMap::new();
    let mut bodies = BTreeMap::new();
    for b in &g.blocks {
        let first = b.instructions.partition_point(|l| l.rva < start);
        let code: Vec<_> = b.instructions.iter().map(|l| &l.instruction).collect();
        let end = match &blocks[&b.begin_rva].exit {
            // EntrySplit proved that this block is exactly RET. The release
            // walk checked every framed predecessor before the shared exit.
            Exit::Return { .. } if guard.is_some_and(|s| s.split.leaf == b.begin_rva) => 0,
            _ if landing.is_some()
                && terminal == Some(b.begin_rva)
                && continuation::eligible(a, g, b) =>
            {
                code.len()
            }
            Exit::Return { .. } => saved_return_prefix(frame, b, &code)?,
            Exit::Branch { .. } | Exit::Jump { .. } => code.len(),
            Exit::UnknownTarget { site }
                if site.condition.is_none()
                    && site.frontier.transfer == ir::Transfer::DirectJump =>
            {
                frame.tail_epilogue(&code)?
            }
            Exit::UnknownTarget { site }
                if matches!(
                    site.frontier.transfer,
                    ir::Transfer::DirectCall | ir::Transfer::IndirectCall
                ) && site.continuation.is_some() =>
            {
                code.len()
            }
            // The target stays at its original address. An explicit
            // trailing breakpoint ends this path under the same trap
            // semantics as other pinned tails, even if a call returns.
            Exit::Finding { site }
                if termination
                    && site.finding.kind == ir::FindingKind::Trap
                    && site.finding.mnemonic == "int3"
                    && site.finding.instruction_len == 1
                    && site.finding.site_rva.checked_add(1) == Some(g.range.end_rva)
                    && b.edges.is_empty()
                    && code.last().is_some_and(|op| {
                        op.flow == Flow::Trap && op.modifier.is_none() && op.mnemonic == "int3"
                    }) =>
            {
                code.len()
            }
            _ => bail!("open saved target"),
        };
        // Account for the full body up to the first physical release.
        let end = if let Some(g) = guard {
            end.min(*g.ends.get(&b.begin_rva).context("missing guarded end")?)
        } else {
            end
        };
        let mut accesses = homes::argument_events(b, first);
        for item in b
            .instructions
            .get(first..end)
            .context("split saved target")?
        {
            if item.instruction.flow == Flow::Next
                && frame.home_restore(&item.instruction).is_none()
                && !frame.late_home(g.range.begin_rva, item)
                && let Some(access) = slots::fixed_access(frame, item, 16)?
            {
                accesses.push(access);
            }
        }
        events.insert(b.begin_rva, accesses);
        bodies.insert(b.begin_rva, first..end);
    }
    if let Some(ssa) = landing {
        let active = terminal.into_iter().collect();
        ensure!(
            !homes::verify_entries(
                frame,
                g,
                blocks,
                &events,
                &active,
                None,
                (!termination).then_some(ssa.entries())
            )? || (termination && tail_cleanup::captured_clear(g, frame, start).is_some()),
            "alias in landing frame"
        );
    } else if let Some(ordinary) = ordinary
        && homes::verify_guarded(
            frame,
            g,
            &ordinary,
            &events,
            &BTreeSet::new(),
            guard.map(|g| g.split),
        )?
    {
        ensure!(guard.is_none(), "alias in guarded tail");
        let views = match homes::resolve(a, frame, g, &ordinary, &bodies, None) {
            Ok(views) => views,
            Err(original) => {
                // The R11 release proof permits a second, closed walk for
                // local word buffers. Keep the home-byte proof independent.
                let scoped = g
                    .blocks
                    .iter()
                    .any(|b| frame.scoped_home_release(b).is_some());
                let bounds = fixed::invariants::Bounds::default();
                if !scoped
                    && !g
                        .instructions()
                        .any(|loc| indexed_home_store(frame, g, loc, &bounds).is_some())
                {
                    return Err(original);
                }
                let Ok(views) = homes::resolve_counted_tail(a, frame, g, &ordinary, &bodies) else {
                    return Err(original);
                };
                ensure!(views.is_empty(), "alias in counted target");
                return Ok(true);
            }
        };
        ensure!(views.is_empty(), "alias in saved target");
    }
    Ok(false)
}

// A tail inherits the caller's four home slots. Check the full hull
// against the homes for bytes or against private locals for words.
// This proves no incoming read. It never establishes initialization.
fn indexed_home_store(
    frame: &Frame,
    g: &cfg::Graph,
    loc: &cfg::Located,
    bounds: &fixed::invariants::Bounds,
) -> Option<()> {
    let i = &loc.instruction;
    if frame.homes().next().is_none()
        || i.mnemonic != "mov"
        || i.modifier.is_some()
        || frame.frame_pointer.is_some()
        || i.flow != Flow::Next
    {
        return None;
    }
    if let [
        Operand::Memory {
            base: Some("rsp"),
            index: Some(index),
            address_bits: 64,
            segment: None,
            scale: 2,
            bits: 16,
            displacement,
        },
        Operand::Register { bits: 16, .. } | Operand::Immediate { .. },
    ] = i.operands.as_slice()
    {
        if integer_view(index, 64)?.0 == 4 {
            return None;
        }
        let (lo, hi) = bounds.range(g, loc.rva, true)?;
        let base = displacement.checked_sub(frame.size())?;
        let from = base.checked_add(i32::try_from(lo.checked_mul(2)?).ok()?)?;
        let to = base
            .checked_add(i32::try_from(hi.checked_mul(2)?).ok()?)?
            .checked_add(2)?;
        return (lo <= hi && from >= 32 - frame.size() && frame.owns_local(from, to)).then_some(());
    }
    let [
        Operand::Memory {
            base: Some("rsp"),
            index: Some(index),
            address_bits: 64,
            segment: None,
            scale: 1,
            bits: 8,
            displacement,
        },
        Operand::Register { bits: 8, .. } | Operand::Immediate { .. },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    let (reg, 0) = integer_view(index, 64)? else {
        return None;
    };
    if reg == 4 {
        return None;
    }
    let base = displacement.checked_sub(frame.size())?;
    let (lo, hi) = bounds.range(g, loc.rva, true)?;
    let from = base.checked_add(i32::try_from(lo).ok()?)?;
    let to = base.checked_add(i32::try_from(hi).ok()?)?.checked_add(1)?;
    (lo <= hi
        && from >= 8
        && to <= 40
        && frame
            .homes()
            .all(|(_, at)| to <= at || at.checked_add(8).is_some_and(|end| end <= from)))
    .then_some(())
}

fn fixed_arguments(frame: &Frame, i: &Decoded) -> Result<u128> {
    let mut required = 0;
    if i.is_prefetch() {
        return Ok(0);
    }
    for operand in &i.operands {
        let Operand::Memory {
            base,
            index,
            address_bits,
            segment,
            displacement,
            bits,
            ..
        } = *operand
        else {
            continue;
        };
        let framed = frame.frame_pointer.is_some();
        ensure!(
            !(framed && matches!(index, Some("rbp" | "ebp"))),
            "dynamic frame index"
        );
        let origin = match base {
            Some("rsp" | "esp") => -frame.size(),
            Some("rbp" | "ebp") if framed => frame.frame_pointer.unwrap(),
            _ => continue,
        };
        ensure!(
            address_bits == 64 && segment.is_none() && index.is_none(),
            "dynamic stack slot"
        );
        let pos = origin
            .checked_add(displacement)
            .context("tail slot overflow")?;
        if bits == 0 {
            ensure!(pos < 40, "address of incoming tail argument");
            continue;
        }
        let high = pos
            .checked_add(i32::from(bits / 8))
            .context("tail slot overflow")?;
        let local = pos >= -frame.size() && high <= frame.private_end();
        let home = pos >= 8 && high <= 40;
        if !local && !home {
            ensure!(
                pos >= 40 && high <= 136,
                "protected or out-of-bounds tail slot"
            );
            required |= arguments::bytes(pos - 40, bits / 8);
        }
    }
    Ok(required)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_guarded_leaf.rs"]
mod framed_guarded_leaf_tests;
