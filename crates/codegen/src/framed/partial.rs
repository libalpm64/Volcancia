//! Block-scoped, source-pinned identity emission. A block has no standalone
//! entry contract. Every predecessor, successor and unwind owner stays put.
use super::*;
use volcanica_x64::encode;

#[derive(Debug, Serialize)]
pub struct PartialBlock {
    pub begin_rva: u32,
    pub end_rva: u32,
    pub edges: Vec<cfg::Edge>,
    #[serde(skip)]
    bytes: Vec<u8>,
}
impl PartialBlock {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

#[derive(Debug, Serialize)]
pub struct PartialBody {
    pub entry: u32,
    pub blocks: Vec<PartialBlock>,
    pub excluded: BTreeMap<u32, String>,
}

impl RangeCompiler<'_, '_> {
    /// Emit only whole basic blocks that independently re-encode at the
    /// original PC. This API cannot yield a relocatable CompiledRange.
    pub fn compile_partial(&self, entry: u32) -> Result<PartialBody> {
        let a = self.image_analyzer();
        let g = a.survey_graph(entry)?;
        ensure!(
            g.origin == cfg::Origin::Runtime && g.range.begin_rva == entry && g.issues.is_empty(),
            "unverified partial owner"
        );
        let ssa = ir::lift_independent(&g)?;
        ssa.verify()?;
        self.select_blocks(&g, &ssa)
    }
    fn select_blocks(&self, g: &cfg::Graph, ssa: &ir::Function) -> Result<PartialBody> {
        self.select_at_source(g, &ssa.blocks, None, false)
    }

    pub(super) fn select_rethrow(
        &self,
        g: &cfg::Graph,
        blocks: &BTreeMap<u32, ir::Block>,
    ) -> Result<PartialBody> {
        self.select_at_source(g, blocks, None, true)
    }
    fn select_at_source(
        &self,
        g: &cfg::Graph,
        blocks: &BTreeMap<u32, ir::Block>,
        pinned: Option<&cfg::Fh3SourceIdentity<'_>>,
        rethrow: bool,
    ) -> Result<PartialBody> {
        let whole_row = pinned.is_some();
        let a = self.image_analyzer();
        let entry = g.range.begin_rva;
        let mut result = PartialBody {
            entry,
            blocks: vec![],
            excluded: BTreeMap::new(),
        };
        let vectors = allocate::vector_homes(g);
        let mut end = entry;
        for src in &g.blocks {
            ensure!(
                end <= src.begin_rva
                    && src.begin_rva < src.end_rva
                    && src.end_rva <= g.range.end_rva,
                "overlapping partial blocks"
            );
            end = src.end_rva;
            let attempt = || -> Result<PartialBlock> {
                let block = blocks.get(&src.begin_rva).context("missing partial SSA")?;
                let (tiles, mut exit) = select::cover_bound(a, block, src, true, pinned)?;
                let mut forms = BTreeMap::new();
                // Only the verified nonreturning throw has a dead final
                // NOP. A generic moved range must still jump to its successor.
                if rethrow
                    && src.end_rva == g.range.end_rva
                    && !src.instructions.last().is_some_and(|l| {
                        l.instruction.flow == Flow::Return
                            || (l.instruction.flow == Flow::Trap
                                && l.instruction.mnemonic == "int3"
                                && l.instruction.len == 1)
                    })
                {
                    ensure!(matches!(src.instructions.as_slice(),[l] if l.instruction.mnemonic=="nop" && l.instruction.len==1)
                        && tiles.is_empty() && exit.as_ref().is_some_and(|e|e.inst.flow==Flow::Jump
                           && matches!(e.reference,Some(Reference::Image{rva}) if rva==i64::from(src.end_rva))),"unverified throw terminator");
                    let mut nop = instruction("nop", Flow::Next, vec![]);
                    nop.len = 1;
                    forms.insert(src.begin_rva, nop);
                    exit = None;
                }
                for tile in &tiles {
                    if tile.code.inst.mnemonic == "nop" {
                        forms.insert(tile.code.sources[0], tile.code.inst.clone());
                    }
                }
                let mut selected = allocate::assign_tiles(
                    block,
                    tiles,
                    &mut Allocation::default(),
                    14,
                    vectors,
                    true,
                )?;
                if let Some(exit) = exit {
                    selected.push(exit);
                }
                if let Some(id) = pinned {
                    let rbp = a
                        .map()
                        .lookup(id.root().begin_rva)
                        .and_then(|f| f.unwind.as_ref())
                        .is_some_and(|u| u.frame_register == Some(5));
                    allocate::verify_source_sequence(src, &selected, rbp)?;
                } else {
                    allocate::verify_fixed_sequence(src, &selected, None, None)?;
                }
                // Selection elides a jump to the next block. The terminal
                // catch still owns that two-byte slot before its final trap.
                if rethrow
                    && src.end_rva.checked_add(1) == Some(g.range.end_rva)
                    && let [l] = src.instructions.as_slice()
                    && matches!(&block.exit,ir::Exit::Jump{target} if target.rva==src.end_rva)
                    && l.instruction.flow == Flow::Jump
                    && l.instruction.len == 2
                    && l.instruction.direct_target() == Some(i64::from(src.end_rva))
                    && a.code_bytes(l.rva, g.range.end_rva)? == [0xeb, 0, 0xcc]
                    && selected.is_empty()
                {
                    forms.insert(l.rva, l.instruction.clone());
                }
                bind_forms(src, selected, &mut forms)?;
                ensure!(
                    forms.len() == src.instructions.len(),
                    "incomplete partial selection"
                );
                let mut bytes = vec![];
                for loc in &src.instructions {
                    let pc = loc.rva;
                    ensure!(
                        pc.checked_sub(src.begin_rva) == Some(u32::try_from(bytes.len())?),
                        "noncontiguous partial selection"
                    );
                    let form = forms.get(&pc).context("missing partial instruction")?;
                    if whole_row && *form != loc.instruction {
                        bail!(
                            "changed FH3 form at {pc:#x} ({} to {form})",
                            loc.instruction
                        );
                    }
                    ensure!(*form == loc.instruction, "changed partial instruction");
                    let raw = a.code_bytes(
                        pc,
                        pc.checked_add(u32::from(form.len))
                            .context("partial end overflow")?,
                    )?;
                    let encoded = [
                        encode::encode,
                        encode::anchored,
                        encode::size_before_lock,
                        encode::selected,
                        encode::wide_displacement,
                        encode::prefixed_stack_register,
                        encode::wide_transfer,
                    ]
                    .into_iter()
                    .find_map(|emit| emit(form).ok().filter(|enc| enc.bytes == raw))
                    .context("no exact block encoding")?;
                    ensure!(
                        if whole_row {
                            volcanica_x64::decode_slot(&encoded.bytes, pc)?
                        } else {
                            volcanica_x64::decode_typed(&encoded.bytes, pc)?
                        } == *form,
                        "partial round trip"
                    );
                    bytes.extend(encoded.bytes);
                }
                ensure!(
                    bytes.len() == (src.end_rva - src.begin_rva) as usize,
                    "partial length mismatch"
                );
                Ok(PartialBlock {
                    begin_rva: src.begin_rva,
                    end_rva: src.end_rva,
                    edges: src.edges.clone(),
                    bytes,
                })
            };
            match attempt() {
                Ok(block) => result.blocks.push(block),
                Err(e) if whole_row || rethrow => return Err(e),
                Err(e) => {
                    result.excluded.insert(src.begin_rva, e.to_string());
                }
            }
        }
        ensure!(!result.blocks.is_empty(), "no independently encoded block");
        Ok(result)
    }
}

pub(super) fn bind_forms(
    src: &cfg::Block,
    selected: Vec<Selected>,
    forms: &mut BTreeMap<u32, Decoded>,
) -> Result<()> {
    for code in selected {
        let [pc] = code.sources.as_slice() else {
            bail!("merged protected instruction")
        };
        let pos = src
            .instructions
            .binary_search_by_key(pc, |i| i.rva)
            .ok()
            .context("lost provenance")?;
        let old = &src.instructions[pos].instruction;
        let mut form = code.inst;
        if let Some(target) = old.direct_target() {
            let resolved = match code.reference {
                Some(Reference::Local { block_rva }) => i64::from(block_rva),
                Some(Reference::Image { rva }) => rva,
                _ => bail!("missing transfer reference"),
            };
            ensure!(resolved == target, "changed transfer target");
            form.operands.clone_from(&old.operands);
        } else if old.is_ret_imm_zero() {
            // SSA normalizes both zero-cleanup return encodings. Bind the
            // original immediate back only to the same selected near RET.
            ensure!(
                form.flow == Flow::Return
                    && form.mnemonic == "ret"
                    && form.modifier.is_none()
                    && form.operands.is_empty()
                    && code.reference.is_none(),
                "changed return form"
            );
            form.operands.clone_from(&old.operands);
        }
        if old.is_bnd_transfer() {
            // The fixed verifier has checked the selected predicate and target.
            // Rebind the prefix only to the same control-flow operation.
            ensure!(
                form.flow == old.flow
                    && form.mnemonic == old.mnemonic
                    && form.modifier.is_none()
                    && form.operands == old.operands,
                "changed BND transfer"
            );
            form.modifier = old.modifier;
        }
        form.len = old.len;
        ensure!(forms.insert(*pc, form).is_none(), "duplicate selection");
    }
    Ok(())
}

/// Exact SSA re-encoding of a single runtime row in an unchanged PE.
/// The IR models ordinary control flow in that row. Dispatch, other
/// fragments and mutable handler tables remain external, in place.
/// This type exposes no relocation, mutation or unwind binding operation.
pub struct SourceFh3Body {
    function: ir::RegionSsa,
    bytes: Vec<u8>,
    root_rva: u32,
    info_rva: u32,
    instructions: usize,
}
impl SourceFh3Body {
    pub fn ssa(&self) -> &ir::RegionSsa {
        &self.function
    }
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn root_rva(&self) -> u32 {
        self.root_rva
    }
    pub fn info_rva(&self) -> u32 {
        self.info_rva
    }
    pub fn instruction_count(&self) -> usize {
        self.instructions
    }
}

impl StablePlacement<'_, '_, '_> {
    /// Verify identity at the original address without specializing the
    /// contents of writable FuncInfo. Do not join independently decoded
    /// rows or use this result as a callable function contract.
    pub fn compile_fh3_identity(&self, entry: u32) -> Result<SourceFh3Body> {
        let a = self.index.image_analyzer();
        let row = a
            .map()
            .lookup(entry)
            .filter(|f| f.range.begin_rva == entry)
            .context("expected exact FH3 row entry")?
            .range;
        let (proof, g) = a.fh3_source_graph(row)?;
        ensure!(
            g.origin == cfg::Origin::Runtime
                && g.range.begin_rva == entry
                && g.range.end_rva == row.end_rva
                && g.range.unwind_rva == Some(row.unwind_rva)
                && g.exception.is_none()
                && g.issues.is_empty()
                && g.unvisited.is_empty(),
            "incomplete FH3 source graph"
        );
        let mut leaders = proof.leaders().clone();
        leaders.insert(entry);
        let function = ir::lift_slot_regions(&g, leaders)?;
        let parts = self
            .index
            .select_at_source(&g, function.blocks(), Some(&proof), false)?;
        ensure!(
            parts.excluded.is_empty() && parts.blocks.len() == function.blocks().len(),
            "unselected FH3 source blocks"
        );
        let mut next = entry;
        let mut bytes = Vec::new();
        for block in parts.blocks {
            ensure!(block.begin_rva == next, "gap between FH3 blocks");
            bytes.extend(block.bytes);
            next = block.end_rva;
        }
        ensure!(next == row.end_rva, "truncated FH3 source");
        proof.check_bytes(entry, &bytes)?;
        Ok(SourceFh3Body {
            function,
            bytes,
            root_rva: proof.root().begin_rva,
            info_rva: proof.info_rva(),
            instructions: g.instructions().count(),
        })
    }
}

/// An identity-only composition at the original image base. This does not
/// establish initialized inputs or authorize relocation or transformation.
pub struct ComposedBody {
    function: ir::Function,
    bytes: Vec<u8>,
    instructions: usize,
    calls: usize,
}
impl ComposedBody {
    pub fn ssa(&self) -> &ir::Function {
        &self.function
    }
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn instruction_count(&self) -> usize {
        self.instructions
    }
    pub fn call_count(&self) -> usize {
        self.calls
    }
}

impl StablePlacement<'_, '_, '_> {
    /// Re-select every block from the same verified graph. Never trust an
    /// externally supplied list of successful blocks or its edge inventory.
    pub fn compose(&self, entry: u32) -> Result<ComposedBody> {
        let index = self.index;
        let a = index.image_analyzer();
        let owner = a
            .map()
            .lookup(entry)
            .filter(|r| r.range.begin_rva == entry)
            .context("missing composition owner")?;
        let u = owner
            .unwind
            .as_ref()
            .context("missing composition unwind")?;
        ensure!(
            u.chain.is_none()
                && u.handler_rva.is_none()
                && u.frame_register.is_none()
                && !a
                    .map()
                    .lookup(owner.range.end_rva)
                    .and_then(|n| n.unwind.as_ref())
                    .is_some_and(|n| n.chain == Some(owner.range)),
            "grouped or nonstandard frame"
        );
        let layout = index.structural_image().fixed_layout(entry)?;
        let g = layout.graph();
        ensure!(
            g.origin == cfg::Origin::Runtime
                && g.range.begin_rva == entry
                && g.range.end_rva == owner.range.end_rva
                && g.issues.is_empty()
                && g.unvisited.is_empty()
                && !layout.has_region_roots()
                && layout.open_tables.is_empty()
                && layout.terminal_site().is_none(),
            "open composition layout"
        );
        let function = ir::lift_independent(g)?;
        function.verify()?;
        let parts = index.select_blocks(g, &function)?;
        ensure!(
            parts.excluded.is_empty() && parts.blocks.len() == function.blocks.len(),
            "incomplete composition"
        );
        let mut bytes = Vec::new();
        let mut next = entry;
        for part in parts.blocks {
            ensure!(next == part.begin_rva, "gap in composition");
            bytes.extend(part.bytes);
            next = part.end_rva;
        }
        ensure!(
            next == owner.range.end_rva && bytes == a.code_bytes(entry, next)?,
            "composition source mismatch"
        );
        let (fragment, _, frame) = index.emit_regions(
            &layout,
            &function.blocks,
            u,
            (None, None, None, None),
            entry,
            None,
        )?;
        ensure!(
            fragment.begin_rva == entry
                && fragment.bytes == bytes
                && fragment.encoded == g.instructions().count(),
            "composition replay mismatch"
        );
        let calls = verify_links(index, g, &function, &frame, false)?;
        Ok(ComposedBody {
            function,
            bytes,
            instructions: fragment.encoded,
            calls,
        })
    }
}

pub(super) fn verify_links(
    index: &RangeCompiler<'_, '_>,
    g: &cfg::Graph,
    f: &ir::Function,
    frame: &Frame,
    relocated: bool,
) -> Result<usize> {
    let root = g.range.begin_rva;
    let (probe, guard) = joined::fixed_setup(index.image_analyzer(), g, relocated);
    let shared = if probe.is_none() || guard.is_some() {
        frame.release_paths(g, guard)
    } else {
        None
    };
    let mut depths = BTreeMap::from([(root, 0i64)]);
    let mut pending = vec![root];
    let mut blocks = BTreeMap::new();
    let mut traps = BTreeSet::new();
    let mut release_vectors = BTreeMap::new();
    let mut calls = 0;
    while let Some(pc) = pending.pop() {
        let n = g
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .ok()
            .context("missing composed successor")?;
        let b = &g.blocks[n];
        let ir = f.blocks.get(&pc).context("missing composed SSA block")?;
        let mut depth = depths[&pc];
        let last = b.instructions.last().context("empty composed block")?;
        let release = frame.home_release(b).map(|proof| {
            let delta = proof.delta();
            release_vectors.extend(proof.vectors);
            delta
        });
        let mut expected = Vec::new();
        let mut call_edges = 0;
        let mut external_tail = false;
        let mut indirect_tail = false;
        for e in &b.edges {
            if e.kind == cfg::EdgeKind::Call {
                ensure!(e.from_rva == last.rva, "misplaced call");
                call_edges += 1;
            } else if e.kind == cfg::EdgeKind::Jump
                && e.from_rva == last.rva
                && b.edges.len() == 1
                && last.instruction.flow == Flow::Jump
                && last.instruction.mnemonic == "jmp"
                && last.instruction.direct_target().is_some()
                && matches!(
                    e.resolution,
                    cfg::Resolution::OtherRange
                        | cfg::Resolution::InferredEntry
                        | cfg::Resolution::ExecutableGap
                )
            {
                external_tail = true;
            } else if e.kind == cfg::EdgeKind::Jump
                && e.from_rva == last.rva
                && b.edges.len() == 1
                && last.instruction.flow == Flow::Jump
                && last.instruction.mnemonic == "jmp"
                && last.instruction.direct_target().is_none()
                && e.resolution == cfg::Resolution::Indirect
            {
                indirect_tail = true;
            } else {
                ensure!(
                    e.resolution == cfg::Resolution::Block,
                    "nonlocal composition edge"
                );
                expected.push(u32::try_from(e.target_rva.context("unknown successor")?)?);
            }
        }
        let mut actual: Vec<_> = ir.exit.edges(None).map(|t| t.rva).collect();
        expected.sort_unstable();
        actual.sort_unstable();
        ensure!(expected == actual, "inconsistent composed successors");
        for loc in &b.instructions {
            depth = depth
                .checked_add(allocate::delta(&loc.instruction, loc.rva, probe, release)?)
                .context("stack depth overflow")?;
            ensure!(
                (-i64::from(frame.size())..=0).contains(&depth),
                "outside composition frame"
            );
        }
        let i = &last.instruction;
        ensure!(
            call_edges == usize::from(i.flow == Flow::Call),
            "inconsistent call edge"
        );
        match i.flow {
            Flow::Call if probe.is_some_and(|p| p.call == last.rva) => {
                ensure!(actual == [b.end_rva], "unverified composition probe");
                calls += 1;
            }
            Flow::Call => {
                ensure!(
                    depth == -i64::from(frame.size())
                        && frame.valid_call_frame()
                        && allocate::valid_call_frame(depth),
                    "invalid composition call frame"
                );
                independent::target(index.image_analyzer(), root, last.rva, i)?;
                ensure!(actual==[b.end_rva] && ir.ordered_effects().any(|(at,_,e)| at==last.rva && matches!(e,
                    ir::MemoryEffect::OpaqueCall{transfer:ir::Transfer::DirectCall|ir::Transfer::IndirectCall,target,continuation:Some(c)}
                    |ir::MemoryEffect::Call{target,continuation:Some(c)} if c==b.end_rva && target.map(i64::from)==i.direct_target()
                )),"unverified composition continuation");
                calls += 1;
            }
            Flow::Return => {
                ensure!(
                    depth == 0 && actual.is_empty() && matches!(ir.exit, ir::Exit::Return { .. }),
                    "unbalanced composition return"
                );
                if release.is_none() && shared.as_ref().is_none_or(|ends| !ends.contains_key(&pc)) {
                    fixed::return_prefix(
                        frame,
                        &b.instructions
                            .iter()
                            .map(|l| &l.instruction)
                            .collect::<Vec<_>>(),
                        relocated,
                    )?;
                }
            }
            Flow::Jump if external_tail => {
                ensure!(
                    depth == 0 && actual.is_empty(),
                    "unbalanced composition tail"
                );
                independent::target(index.image_analyzer(), root, last.rva, i)?;
                if release.is_none() && shared.as_ref().is_none_or(|ends| !ends.contains_key(&pc)) {
                    frame.tail_epilogue(
                        &b.instructions
                            .iter()
                            .map(|l| &l.instruction)
                            .collect::<Vec<_>>(),
                    )?;
                }
            }
            Flow::Jump if indirect_tail => {
                ensure!(
                    depth == 0 && actual.is_empty(),
                    "unbalanced composition indirect tail"
                );
                tail::indirect(index.image_analyzer(), g, b, frame)?;
                if release.is_none() && shared.as_ref().is_none_or(|ends| !ends.contains_key(&pc)) {
                    frame.tail_epilogue(
                        &b.instructions
                            .iter()
                            .map(|l| &l.instruction)
                            .collect::<Vec<_>>(),
                    )?;
                }
            }
            Flow::Trap => {
                ensure!(
                    actual.is_empty()
                        && (fixed::verified_breakpoint(g, f, b, true)
                            || (relocated && fixed::verified_fault(f, b))),
                    "unverified composition trap"
                );
                traps.insert(pc);
            }
            _ => ensure!(!actual.is_empty(), "missing composition exit"),
        }
        blocks.insert(
            pc,
            b.instructions
                .iter()
                .map(|l| Selected::new(l.rva, l.instruction.clone()))
                .collect(),
        );
        for to in actual {
            if let Some(old) = depths.insert(to, depth) {
                ensure!(old == depth, "inconsistent stack depths");
            } else {
                pending.push(to);
            }
        }
    }
    ensure!(
        blocks.len() == g.blocks.len(),
        "unreachable composition block"
    );
    frame.verify_restores(f, &blocks, &traps, &release_vectors)?;
    Ok(calls)
}
