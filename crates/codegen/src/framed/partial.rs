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
                let block = ssa
                    .blocks
                    .get(&src.begin_rva)
                    .context("missing partial SSA")?;
                let (tiles, exit) = select::cover_mode(a, block, src, true)?;
                let mut forms = BTreeMap::new();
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
                allocate::verify_fixed_sequence(src, &selected, None, None)?;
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
                        volcanica_x64::decode_typed(&encoded.bytes, pc)? == *form,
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
        }
        form.len = old.len;
        ensure!(forms.insert(*pc, form).is_none(), "duplicate selection");
    }
    Ok(())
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
    let probe = joined::region_probe(index.image_analyzer(), g);
    let shared = if probe.is_none() {
        let guard = if relocated {
            index
                .image_analyzer()
                .map()
                .lookup(root)
                .and_then(|row| frame::EntrySplit::relocated(g, row.unwind.as_ref()?))
        } else {
            None
        };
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
                    frame.epilogue(
                        &b.instructions
                            .iter()
                            .map(|l| &l.instruction)
                            .collect::<Vec<_>>(),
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
