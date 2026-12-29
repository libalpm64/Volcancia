//! Select and re-encode one function. Native calls remain real calls.
//! The interpreter observes the pre-call state, without invoking a callee or
//! carrying it across an opaque call. Continuations remain structurally live.
use super::*;
use cfg::{EdgeKind, Resolution};

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ExternalTarget {
    Direct {
        rva: u32,
    },
    Recursive {
        rva: u32,
    },
    Thunk {
        rva: u32,
        slot_rva: u32,
        symbol: String,
    },
    Register {
        name: &'static str,
    },
    Slot {
        rva: u32,
        symbol: Option<String>,
    },
    Memory {
        operand: Operand,
    },
}

#[derive(Debug, Serialize)]
pub struct ExternalCall {
    pub site_rva: u32,
    pub continuation_rva: u32,
    pub offset: u32,
    pub return_offset: u32,
    pub rsp_delta: i64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub probe_bytes: Option<u32>,
    pub target: ExternalTarget,
}

/// Separate from a closed Body. Neither memory validity nor external return
/// effects are proven. No interprocedural optimization consumes these edges.
#[derive(Debug)]
pub struct Independent {
    pub fragment: Fragment,
    pub frame: Frame,
    pub unwind_bytes: Vec<u8>,
    pub calls: Vec<ExternalCall>,
    pub switches: Vec<SwitchTable>,
    pub tails: Vec<TailCall>,
    pub indirect_tails: Vec<ExternalTail>,
    pub range_continuation: Option<RangeContinuation>,
    pub split_branches: Vec<RangeContinuation>,
    pub alignment_bytes: u32,
    pub backward_edges: usize,
    pub stack_accesses: Vec<Access>,
    pub stack_writes: Vec<StackWrite>,
    pub read_proof: Option<ReadProof>,
    pub memory_equivalence: Option<MemoryEquivalence>,
    pub source: Function,
    pub generated: Function,
}

pub(super) fn target(a: &Analyzer<'_>, root: u32, pc: u32, i: &Decoded) -> Result<ExternalTarget> {
    use ExternalTarget::*;
    ensure!(
        matches!(
            (i.flow, i.mnemonic),
            (Flow::Call, "call") | (Flow::Jump, "jmp")
        ) && i.modifier.is_none(),
        "missing transfer"
    );
    Ok(match i.operands.as_slice() {
        [
            Operand::Relative {
                target_rva,
                encoded_bits: 32,
                ..
            },
        ] => {
            let rva = u32::try_from(*target_rva)?;
            if rva == root {
                Recursive { rva }
            } else if a
                .discovery()?
                .candidates
                .get(&rva)
                .is_some_and(|c| c.origin == cfg::Origin::ImportThunk)
            {
                let thunk = a.at(rva)?;
                let slot_rva = thunk
                    .edges()
                    .find(|e| e.kind == EdgeKind::Jump)
                    .and_then(|e| e.slot_rva)
                    .context("missing import slot")?;
                Thunk {
                    rva,
                    slot_rva,
                    symbol: a
                        .imports()
                        .get(&slot_rva)
                        .context("missing import")?
                        .clone(),
                }
            } else {
                Direct { rva }
            }
        }
        [Operand::Register { name, bits: 64 }] => Register { name },
        [base_mem!("rip", displacement, 64)] => {
            let rva = u32::try_from(i64::from(pc) + i64::from(i.len) + i64::from(*displacement))?;
            Slot {
                rva,
                symbol: a.imports().get(&rva).cloned(),
            }
        }
        [
            op @ Operand::Memory {
                segment: None,
                bits: 64,
                address_bits: 64,
                ..
            },
        ] => Memory { operand: *op },
        _ => bail!("unsupported call shape"),
    })
}

fn validate_calls(
    a: &Analyzer<'_>,
    old: &cfg::Graph,
    new: &mut cfg::Graph,
    f: &Fragment,
) -> Result<Vec<ExternalCall>> {
    let root = f.entry_rva;
    let mut result = vec![];
    ensure!(new.blocks.len() == old.blocks.len(), "changed block count");
    if let Ok(bytes) = arguments::probe_size(a, old) {
        ensure!(
            arguments::probe_size(a, new)? == bytes,
            "generated probe changed"
        );
    }
    for (src, dst) in old.blocks.iter().zip(&mut new.blocks) {
        ensure!(
            dst.begin_rva == root + f.blocks[&src.begin_rva],
            "changed block order"
        );
        let original = src.instructions.last().context("empty block")?;
        let emitted = dst.instructions.last().context("empty output block")?;
        if original.instruction.flow != Flow::Call {
            ensure!(emitted.instruction.flow != Flow::Call, "extra call");
            continue;
        }
        let call = src
            .edges
            .iter()
            .find(|e| e.kind == EdgeKind::Call)
            .context("missing source call")?;
        let expected = target(a, root, original.rva, &original.instruction)?;
        let actual = target(a, root, emitted.rva, &emitted.instruction)?;
        ensure!(
            expected == actual && emitted.instruction.len == original.instruction.len,
            "changed call operand"
        );
        let offset = emitted.rva - root;
        let return_offset = dst.end_rva - root;
        ensure!(
            f.blocks.get(&src.end_rva) == Some(&return_offset),
            "changed continuation"
        );
        let mut fixes = f
            .fixups
            .iter()
            .filter(|fix| fix.relative_to_end == return_offset);
        let binding = match &expected {
            ExternalTarget::Direct { rva }
            | ExternalTarget::Recursive { rva }
            | ExternalTarget::Thunk { rva, .. }
            | ExternalTarget::Slot { rva, .. } => Some(*rva),
            _ => None,
        };
        if let Some(rva) = binding {
            let fix = fixes.next().context("missing call fixup")?;
            ensure!(
                fix.bits == 32
                    && fix.offset + 4 == return_offset
                    && match &fix.target {
                        Reference::Image { rva: addr } => *addr == i64::from(rva),
                        Reference::Import { slot_rva, symbol } =>
                            *slot_rva == rva && a.imports().get(slot_rva) == Some(symbol),
                        _ => false,
                    },
                "wrong call fixup"
            );
        }
        ensure!(fixes.next().is_none(), "extra call fixup");
        // Once the operand has been independently checked, retain the original
        // discovery classification (e.g. an inferred import thunk).
        let edge = dst
            .edges
            .iter_mut()
            .find(|e| e.kind == EdgeKind::Call)
            .context("missing generated call")?;
        edge.resolution = call.resolution;
        let rsp_delta = f.rsp_deltas[&src.begin_rva];
        let probe_bytes = if src.begin_rva == root {
            arguments::probe_size(a, old).ok()
        } else {
            None
        };
        ensure!(
            probe_bytes.is_some() || allocate::valid_call_frame(rsp_delta),
            "bad call alignment"
        );
        result.push(ExternalCall {
            site_rva: original.rva,
            continuation_rva: src.end_rva,
            offset,
            return_offset,
            rsp_delta,
            probe_bytes,
            target: expected,
        });
    }
    ensure!(
        result.len() == f.allocation.checked_calls,
        "call count drift"
    );
    Ok(result)
}

/// Compile a recorded integer function without lifting any of its callees.
/// Argument count bounds direct incoming stack accesses. Pointer validity,
/// call signatures, return effects and external linkage remain obligations.
pub fn compile_independent(a: &Analyzer<'_>, entry: u32, arguments: u8) -> Result<Independent> {
    compile(a, entry, arguments, false, false, Evidence::default())
}

/// Permit direct tail transfers to verified runtime-range entries, subject
/// to frame restoration and a bounded stack footprint at every destination.
pub fn compile_with_tails(a: &Analyzer<'_>, entry: u32, arguments: u8) -> Result<Independent> {
    compile(a, entry, arguments, true, false, Evidence::default())
}

/// Preserve external tail operands and leave their runtime signatures open.
/// A discovered import stub is eligible only as a verified single-instruction leaf.
pub fn compile_with_boundaries(a: &Analyzer<'_>, entry: u32, arguments: u8) -> Result<Independent> {
    compile(a, entry, arguments, true, true, Evidence::default())
}

/// Like compile_with_boundaries, with explicit assumptions for indirect calls.
/// Callers must bind these declarations to the exact image and ensure every
/// permitted implementation satisfies the declared successful-write contract.
pub fn compile_with_callbacks(
    a: &Analyzer<'_>,
    entry: u32,
    arguments: u8,
    callbacks: &[CallbackContract],
) -> Result<Independent> {
    for c in callbacks {
        c.validate()?;
    }
    ensure!(
        callbacks.windows(2).all(|w| w[0].site < w[1].site),
        "callback sites must be strictly sorted"
    );
    compile(
        a,
        entry,
        arguments,
        true,
        true,
        Evidence {
            callbacks,
            verified: None,
            probe: None,
            demand: false,
            paired_reads: None,
        },
    )
}

pub(super) fn compile(
    a: &Analyzer<'_>,
    entry: u32,
    arguments: u8,
    tails: bool,
    external: bool,
    evidence: Evidence<'_>,
) -> Result<Independent> {
    compile_indexed(a, entry, arguments, tails, external, evidence, None)
}

// Discovery alone is insufficient. Recheck the exact extent, frame and
// all successors before using an empty frame with no unwind record.
pub(super) fn frameless(a: &Analyzer<'_>, g: &cfg::Graph, local: bool) -> bool {
    matches!(
        g.origin,
        cfg::Origin::FramelessRegion | cfg::Origin::LeafCandidate
    ) && empty_frame(a, g, local)
}

fn empty_frame(a: &Analyzer<'_>, g: &cfg::Graph, local: bool) -> bool {
    let entry = g.range.begin_rva;
    g.range.unwind_rva.is_none()
        && a.map().lookup(entry).is_none()
        && a.discovery().is_ok_and(|d| {
            d.candidates
                .get(&entry)
                .is_some_and(|c| c.origin == g.origin && c.range.end_rva == g.range.end_rva)
        })
        && g.exception.is_none()
        && g.issues.is_empty()
        && a.independent_alignment(g).is_ok()
        && (!local
            || (g.edges().all(|e| e.resolution == Resolution::Block)
                && g.instructions().any(|l| l.instruction.flow == Flow::Return)))
        && g.instructions()
            .all(|l| frameless_instruction(&l.instruction))
}

fn frameless_instruction(i: &Decoded) -> bool {
    i.modifier.is_none()
        && i.mnemonic != "xchg"
        && !i.operands.iter().any(|op| {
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
        && match i.flow {
            Flow::Next => cfg::preserves_frame(i) || cfg::region_step(i),
            Flow::Jump | Flow::Conditional => true,
            Flow::Return => i.mnemonic == "ret" && i.operands.is_empty(),
            _ => false,
        }
}

pub(super) fn compile_indexed(
    a: &Analyzer<'_>,
    entry: u32,
    arguments: u8,
    tails: bool,
    external: bool,
    evidence: Evidence<'_>,
    index: Option<&RangeCompiler<'_, '_>>,
) -> Result<Independent> {
    compile_bound(
        a,
        entry,
        arguments,
        tails,
        external,
        evidence,
        (index, Boundary::Ordinary),
    )
}

pub(super) enum Boundary<'a> {
    Ordinary,
    HomeCalls,
    Landings(&'a BTreeMap<u32, u32>),
    Adapter(fixed::ReadCheck<'a>),
}

fn adapter(a: &Analyzer<'_>, g: &cfg::Graph) -> bool {
    let mut exits = 0;
    for e in g.edges().filter(|e| e.resolution != Resolution::Block) {
        if e.kind != EdgeKind::Jump
            || !(tail::is_direct(e)
                || matches!(
                    e.resolution,
                    Resolution::InferredEntry | Resolution::Indirect
                ))
        {
            return false;
        }
        exits += 1;
    }
    exits > 0
        && g.unvisited.is_empty()
        && (g.origin == cfg::Origin::FramelessRegion
            || (g.origin == cfg::Origin::JumpThunk && g.instructions().count() == 1))
        && empty_frame(a, g, false)
}

#[derive(Debug)]
pub(super) struct ReplayRequired(&'static str);
impl std::fmt::Display for ReplayRequired {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}
impl std::error::Error for ReplayRequired {}

#[derive(Debug)]
pub(super) struct MissingCallBoundary;
impl std::fmt::Display for MissingCallBoundary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("unverified direct call destination")
    }
}
impl std::error::Error for MissingCallBoundary {}

// Layout evidence is scoped to this compilation and this exact call site.
// It does not supply a callee summary, stack contract or memory effects.
pub(super) fn compile_bound(
    a: &Analyzer<'_>,
    entry: u32,
    arguments: u8,
    tails: bool,
    external: bool,
    evidence: Evidence<'_>,
    (index, boundary): (Option<&RangeCompiler<'_, '_>>, Boundary<'_>),
) -> Result<Independent> {
    ensure!(arguments <= 16, "too many arguments");
    let graph = a.at(entry)?;
    let mut graph = if external && a.independent_alignment(&graph).is_err() {
        arguments::switches::extend_compact(a, graph)?
    } else {
        graph
    };
    let mode = if index.is_some() && !matches!(boundary, Boundary::HomeCalls) {
        Lowering::PreferExisting
    } else {
        Lowering::Independent
    };
    let (layout, inferred) = match boundary {
        Boundary::Ordinary | Boundary::HomeCalls => (None, false),
        Boundary::Landings(sites) => (Some(sites), false),
        Boundary::Adapter(fixed::ReadCheck::Relocated(reads)) if reads.is_empty() => (None, true),
        Boundary::Adapter(_) => bail!("unverified adapter reads"),
    };
    ensure!(
        graph.range.begin_rva == entry
            && if inferred {
                external && tails && arguments == 4 && adapter(a, &graph)
            } else {
                graph.origin == cfg::Origin::Runtime
                    || (external
                        && (tail::import_stub(a, &graph).is_ok() || frameless(a, &graph, true)))
            },
        "missing runtime entry"
    );
    ensure!(graph.issues.is_empty(), "graph issue");
    ensure!(graph.exception.is_none(), "handler or chain");
    ensure!(
        !a.map()
            .findings
            .iter()
            .any(|x| x.function_rva == Some(entry)),
        "image finding"
    );
    if external {
        a.independent_alignment(&graph)?;
    } else {
        a.alignment_bytes(&graph)?;
    }
    if external && let Some(index) = index {
        tail::classify_adapters(index, &mut graph);
        index.resolve_splits(&mut graph)?;
    }
    for edge in graph.edges() {
        if edge.kind == EdgeKind::Call {
            ensure!(
                matches!(
                    edge.resolution,
                    Resolution::OtherRange | Resolution::InferredEntry | Resolution::Indirect
                ) || (external
                    && edge.resolution == Resolution::ExecutableGap
                    && edge
                        .target_rva
                        .and_then(|r| u32::try_from(r).ok())
                        .is_some_and(|pc| index.is_some_and(|i| i.declared_entry(pc))
                            || layout.and_then(|l| l.get(&edge.from_rva)) == Some(&pc)))
                    || (edge.resolution == Resolution::Block
                        && edge.target_rva == Some(i64::from(entry)))
                    || (graph.blocks[0]
                        .instructions
                        .last()
                        .is_some_and(|i| i.rva == edge.from_rva)
                        && arguments::probe_size(a, &graph).is_ok()),
                MissingCallBoundary
            );
        } else {
            ensure!(
                edge.resolution == Resolution::Block
                    || (tails && tail::is_direct(edge))
                    || (external && (tail::external_edge(edge) || continuation::is_end(edge))),
                "nonlocal exit"
            );
        }
    }
    let locked: BTreeSet<_> = graph
        .instructions()
        .filter(|l| slots::locked_update(&l.instruction))
        .map(|l| l.rva)
        .collect();
    let breakpoint = graph
        .instructions()
        .any(|l| l.instruction.mnemonic == "int3");
    if !locked.is_empty() || breakpoint {
        ensure!(
            external && layout.is_some(),
            ReplayRequired(if breakpoint {
                "unsupported exit"
            } else {
                "modified operation"
            })
        );
    }
    let source = ir::lift_independent(&graph)?;
    let args = BTreeMap::from([(entry, arguments)]);
    let (body, pending) = lower(a, &graph, &source, &args, None, mode, evidence)?;
    let f = &body.fragment;
    let mut decoded = replay::graph(f)?;
    let calls = validate_calls(a, &graph, &mut decoded, f)?;
    if let Some(sites) = layout {
        for call in &calls {
            if let Some(&target) = sites.get(&call.site_rva) {
                ensure!(
                    entry.checked_add(call.offset) == Some(call.site_rva)
                        && matches!(call.target, ExternalTarget::Direct{rva} if rva == target),
                    "changed external landing"
                );
            }
        }
    }
    let switches = arguments::switches::validate(a, &graph, &mut decoded, f)?;
    let transfers = tail::validate(a, &graph, &mut decoded, &body, arguments, external, index)?;
    let range_continuation = continuation::validate(a, &graph, &mut decoded, &body)?;
    if inferred {
        // A tail may forward an external signature, but it cannot introduce
        // a known caller stack requirement without a separate caller proof.
        ensure!(
            calls.is_empty()
                && switches.is_empty()
                && transfers.split.is_empty()
                && range_continuation.is_none()
                && body.accesses.is_empty()
                && transfers.direct.iter().all(|t| t.required.is_empty())
                && transfers.direct.len() + transfers.indirect.len()
                    == graph
                        .edges()
                        .filter(|e| e.resolution != Resolution::Block)
                        .count(),
            "incomplete adapter proof"
        );
    }
    decoded.origin = graph.origin;
    let mut generated = ir::lift_independent(&decoded)?;
    replay::relabel(&mut generated, f, graph.range, |_, _| {
        bail!("unexpected inline call")
    })?;
    for (at, block) in &source.blocks {
        let out = generated
            .blocks
            .get_mut(at)
            .context("missing generated block")?;
        ensure!(
            block
                .exit
                .edges(None)
                .map(|e| e.rva)
                .eq(out.exit.edges(None).map(|e| e.rva)),
            "successor changed"
        );
        match (&block.exit, &mut out.exit) {
            (Exit::UnknownTarget { site: x }, Exit::UnknownTarget { site: y })
                if x.frontier.transfer == ir::Transfer::DirectJump =>
            {
                ensure!(
                    x.frontier == y.frontier
                        && x.condition.is_some() == y.condition.is_some()
                        && y.instruction_len == if x.condition.is_some() { 6 } else { 5 },
                    "tail frontier changed"
                );
                // The decoded rel32 was already verified in generated coordinates.
                // Restore the source span when the original jump was rel8.
                y.instruction_len = x.instruction_len;
            }
            (Exit::UnknownTarget { site: x }, Exit::UnknownTarget { site: y })
                if x.frontier.transfer == ir::Transfer::IndirectJump =>
            {
                ensure!(
                    x.frontier.site_rva == y.frontier.site_rva
                        && x.frontier.transfer == y.frontier.transfer
                        && x.frontier.kind == y.frontier.kind
                        && y.continuation.is_none(),
                    "indirect tail changed"
                );
                // Equivalent register and memory forms may omit redundant REX.W.
                // Operand and fixup agreement was checked in emitted coordinates.
                y.instruction_len = x.instruction_len;
            }
            (Exit::UnknownTarget { site: x }, Exit::UnknownTarget { site: y }) => ensure!(
                x.frontier.site_rva == y.frontier.site_rva
                    && x.frontier.transfer == y.frontier.transfer
                    && x.frontier.kind == y.frontier.kind
                    && x.frontier.continuation_rva == y.frontier.continuation_rva,
                "call frontier changed"
            ),
            (Exit::Finding { site: x }, Exit::Finding { site: y })
                if x.finding == y.finding && matches!(x.finding.mnemonic, "ud2" | "int3") => {}
            (Exit::Return { .. }, Exit::Return { .. })
            | (Exit::Branch { .. }, Exit::Branch { .. })
            | (Exit::Jump { .. }, Exit::Jump { .. }) => {}
            _ => bail!("changed exit"),
        }
    }
    generated.verify()?;
    // Stack atomics have bounded, checked slots rather than external
    // pointer obligations. Pair each locked load after re-decoding.
    let mut replay_sites = locked;
    replay_sites.extend(
        graph
            .instructions()
            .filter(|l| slots::locked_stack(&l.instruction) || slots::bit_string(&l.instruction))
            .map(|l| l.rva),
    );
    if !replay_sites.is_empty() || breakpoint {
        // Compare every instruction, including LOCK, operand widths, order,
        // branch destinations and source provenance, after encoding.
        equivalence::compare_stream(
            &graph,
            &decoded,
            f,
            &replay_sites,
            &switches,
            range_continuation.as_ref(),
        )?;
    }
    let memory_equivalence = evidence
        .paired_reads
        .or_else(|| (!pending.is_empty()).then_some(&pending))
        .map(|sites| {
            equivalence::certify(
                &graph,
                &decoded,
                f,
                sites,
                &switches,
                range_continuation.as_ref(),
            )
        })
        .transpose()?;
    Ok(Independent {
        memory_equivalence,
        fragment: body.fragment,
        frame: body.frame,
        unwind_bytes: body.unwind_bytes,
        calls,
        switches,
        tails: transfers.direct,
        indirect_tails: transfers.indirect,
        split_branches: transfers.split,
        range_continuation,
        alignment_bytes: body.alignment_bytes,
        backward_edges: body.backward_edges,
        stack_accesses: body.accesses,
        stack_writes: body.stack_writes,
        read_proof: body.read_proof,
        source,
        generated,
    })
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_independent.rs"]
mod tests;
