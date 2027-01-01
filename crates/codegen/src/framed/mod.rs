//! Closed Windows x64 modules with fixed integer frames. Selection uses
//! native operand shapes matched against SSA, never a source byte fallback.
//! External references are not resolved here. The client supplies the exact
//! set of local functions and their Win64 integer argument counts.
use super::*;
use anyhow::bail;
use volcanica_core::{
    cfg,
    unwind::{Code, Operation, UnwindInfo},
};
use volcanica_ir as ir;
use volcanica_x64::integer_view;

// Exact register views used in frame proofs. Checking the name alone would
// also admit malformed operands with an inconsistent width.
mod gpr {
    use super::Operand;

    const fn reg(name: &'static str, bits: u16) -> Operand {
        Operand::Register { name, bits }
    }

    pub(super) const R11: Operand = reg("r11", 64);
    pub(super) const RAX: Operand = reg("rax", 64);
    pub(super) const RBP: Operand = reg("rbp", 64);
    pub(super) const RBX: Operand = reg("rbx", 64);
    pub(super) const RCX: Operand = reg("rcx", 64);
    pub(super) const RDI: Operand = reg("rdi", 64);
    pub(super) const RDX: Operand = reg("rdx", 64);
    pub(super) const RSI: Operand = reg("rsi", 64);
    pub(super) const RSP: Operand = reg("rsp", 64);
    pub(super) const EAX: Operand = reg("eax", 32);
    pub(super) const ECX: Operand = reg("ecx", 32);
    pub(super) const ESI: Operand = reg("esi", 32);
    pub(super) const R8D: Operand = reg("r8d", 32);
    pub(super) const AL: Operand = reg("al", 8);
    pub(super) const CL: Operand = reg("cl", 8);
}

mod aligned;
mod c_unwind;
mod dynamic;
pub use aligned::AlignedContract;
mod dataflow;
mod ops;
mod provenance;
use dataflow::Worklist;

#[path = "../arguments/mod.rs"]
mod arguments;
pub use arguments::switches::SwitchTable;
pub(crate) use arguments::switches::table as relative_dispatch;
pub use arguments::{
    CallerEvidence, CallerIndex, EntryFlow, EntryInventory, EntryOrigin, GlobalContext,
    IncomingWord, OutputProbe, StackContract, TailEvidence, Transition, WordState,
};
mod buffers;
mod mixed;
pub use mixed::MixedRead;
mod fixed;
mod return_pc;
mod stable;
pub use return_pc::PinnedReturn;
pub use stable::{StableBody, StableDiagnostic, StablePlacement};
mod frame;
mod homes;
pub mod interfaces;
mod paired_calls;
mod partial;
pub use frame::Frame;
pub use paired_calls::PairedCallRead;
pub use partial::{ComposedBody, PartialBlock, PartialBody, SourceFh3Body};
mod continuation;
pub use continuation::RangeContinuation;
mod equivalence;
mod exception;
mod joined;
pub use exception::{CompiledRange, ExceptionBody, FixedBody, PendingFixedTails, RangeCompiler};
pub use joined::Joined;
mod independent;
pub use equivalence::MemoryEquivalence;
pub use independent::{
    ExternalCall, ExternalTarget, Independent, compile_independent, compile_with_boundaries,
    compile_with_callbacks, compile_with_tails,
};
mod library;
pub use buffers::Buffer;
pub use library::{MemoryCall, MemoryImport, memory_import};
#[path = "../outputs/mod.rs"]
mod outputs;
mod replay;
mod slots;
use outputs::paths::Evidence;
pub use outputs::paths::{
    CallbackContract, CallbackWhen, Demand, ReadProof, Unproved, WriteReview,
};
pub use outputs::{Guard, StackWrite};
mod tail;
pub use replay::replay_pair;
pub use tail::{ExternalTail, OpenDispatch, TailCall, TailContinuation};

#[derive(Debug, Serialize)]
pub struct Body {
    pub fragment: Fragment,
    pub frame: Frame,
    /// Canonical AMD64 UNWIND_INFO, including alignment padding.
    pub unwind_bytes: Vec<u8>,
    pub accesses: Vec<Access>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub stack_writes: Vec<StackWrite>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub read_proof: Option<ReadProof>,
    pub backward_edges: usize,
    pub alignment_bytes: u32,
    /// Required regions indexed by zero-based Win64 argument position.
    pub buffers: BTreeMap<u8, Buffer>,
    /// Direct conditional import sites keyed by their original call RVA.
    pub memory_calls: BTreeMap<u32, MemoryCall>,
    /// Includes copy preconditions inherited from local callees.
    pub disjoint_buffers: bool,
    /// Argument index -> maximum accepted unsigned byte count.
    pub length_limits: BTreeMap<u8, u32>,
}

#[derive(Debug, Serialize, PartialEq, Eq, Clone)]
pub struct Access {
    /// A stack fence reads and writes the same bytes without defining them.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub preserves_bytes: bool,
    pub source_rva: u32,
    pub entry_offset: i32,
    pub bytes: u16,
    pub read: bool,
    pub write: bool,
}

/// Reconstruct the whole declared call set or return an error. Calls must
/// bind to the corresponding rebuilt body, including its volatile effects.
/// This API produces fragments, without modifying or executing an image.
pub fn compile_module(
    a: &Analyzer<'_>,
    arguments: &BTreeMap<u32, u8>,
) -> Result<BTreeMap<u32, Body>> {
    compile(a, arguments, false, false)
}

/// Infer required extents for pointer arguments. The caller must establish
/// that these regions are initialized ordinary memory, writable where
/// indicated, disjoint from active stack frames, and valid through all calls.
pub fn compile_with_buffers(
    a: &Analyzer<'_>,
    arguments: &BTreeMap<u32, u8>,
) -> Result<BTreeMap<u32, Body>> {
    compile(a, arguments, true, false)
}

/// Opt in to exact declared CRT thunk contracts. The caller must establish
/// the bindings, ordinary return, clear DF, valid argument regions and
/// pairwise disjoint buffer extents whenever disjoint_buffers is set, and
/// the range preconditions recorded in length_limits.
pub fn compile_with_memory_contracts(
    a: &Analyzer<'_>,
    arguments: &BTreeMap<u32, u8>,
) -> Result<BTreeMap<u32, Body>> {
    compile(a, arguments, true, true)
}

fn compile(
    a: &Analyzer<'_>,
    arguments: &BTreeMap<u32, u8>,
    allow_buffers: bool,
    allow_imports: bool,
) -> Result<BTreeMap<u32, Body>> {
    ensure!(!arguments.is_empty(), "empty module");
    let mut graphs = BTreeMap::new();
    let mut imports = BTreeMap::new();
    let mut signatures = arguments.clone();
    for (&at, &count) in arguments {
        ensure!(count <= 16, "too many arguments");
        let graph = a.at(at)?;
        ensure!(
            graph.range.begin_rva == at
                && graph.origin == cfg::Origin::Runtime
                && graph.issues.is_empty()
                && graph.exception.is_none(),
            "incomplete, inferred or exception-bearing range at {at:#x}"
        );
        ensure!(
            !a.map().findings.iter().any(|x| x.function_rva == Some(at)),
            "image finding"
        );
        a.alignment_bytes(&graph)?;
        if allow_imports {
            for edge in graph.edges().filter(|e| {
                e.kind == cfg::EdgeKind::Call && e.resolution == cfg::Resolution::InferredEntry
            }) {
                let target = u32::try_from(edge.target_rva.context("missing import thunk")?)?;
                let decl = memory_import(a, target).context("unsupported import thunk")?;
                signatures.insert(target, 3);
                imports.insert(target, decl.routine);
            }
        }
        graphs.insert(at, graph);
    }
    let mut bodies = BTreeMap::new();
    // Summarize callees first. A cycle cannot supply a closed summary.
    let mut pending = graphs.keys().copied().collect::<BTreeSet<_>>();
    while !pending.is_empty() {
        let at = pending
            .iter()
            .copied()
            .find(|at| {
                graphs[at]
                    .edges()
                    .filter(|edge| edge.kind == cfg::EdgeKind::Call)
                    .all(|edge| {
                        edge.target_u32().is_some_and(|rva| {
                            bodies.contains_key(&rva) || imports.contains_key(&rva)
                        })
                    })
            })
            .context("missing or recursive callee")?;
        pending.remove(&at);
        let graph = &graphs[&at];
        let f = ir::lift_module_with_contracts(&graphs, at, &imports)
            .with_context(|| format!("lifting {at:#x}"))?;
        let (body, pending) = lower(
            a,
            graph,
            &f,
            &signatures,
            allow_buffers.then_some(&bodies),
            Lowering::Module,
            Evidence::default(),
        )
        .with_context(|| format!("frame at {at:#x}"))?;
        ensure!(pending.is_empty(), "unverified module memory");
        bodies.insert(at, body);
    }
    Ok(bodies)
}

fn nonvolatile(reg: u8) -> bool {
    matches!(reg, 3 | 5 | 6 | 7 | 12..=15)
}

fn reg_num(op: Operand) -> Option<u8> {
    if let Operand::Register { name, bits } = op {
        integer_view(name, bits).map(|(n, _)| n as u8)
    } else {
        None
    }
}

// The dividend survives scheduling only across explicit single-output
// operations. Partial aliases of either half count as writes.
fn preserves_dividend(i: &Decoded, signed: bool) -> bool {
    use Operand::*;
    if i.flow != Flow::Next || i.modifier.is_some() {
        return false;
    }
    if matches!(i.mnemonic, "test" | "cmp" | "bt" | "nop") {
        return true;
    }
    let Some((&dst, src)) = i.operands.split_first() else {
        return false;
    };
    if !(ops::integer(i.mnemonic)
        || i.mnemonic.starts_with("set")
        || i.mnemonic.starts_with("cmov")
        || (i.mnemonic == "imul" && !src.is_empty())
        || ops::scalar_sse(i.mnemonic)
        || slots::caller_vector_move(i.mnemonic)
        || matches!(i.mnemonic, "cvtdq2ps" | "cvtps2pd"))
    {
        return false;
    }
    matches!(dst, Memory { .. })
        || matches!(dst,Register{name,..} if name.starts_with("xmm")||name.starts_with("ymm"))
        || reg_num(dst).is_some_and(|r| r != 2 && (!signed || r != 0))
}
fn dividend_prepared(prior: &[Selected], divide: &Decoded) -> bool {
    use Operand::*;
    // Byte division consumes AX, not DX:AX. Demand a width-matched
    // producer immediately before each narrow division. Even a partial
    // intervening write can invalidate the sign or zero extension.
    if let [
        Register {
            bits: width @ (8 | 16),
            ..
        },
    ] = divide.operands.as_slice()
    {
        let Some(last) = prior.last().map(|p| &p.inst) else {
            return false;
        };
        if last.flow != Flow::Next || last.modifier.is_some() {
            return false;
        }
        return match (
            divide.mnemonic,
            *width,
            last.mnemonic,
            last.operands.as_slice(),
        ) {
            ("idiv", 8, "cbw", []) | ("idiv", 16, "cwd", []) => true,
            (
                "div",
                8,
                "movzx",
                [
                    Register {
                        name: "ax" | "eax" | "rax",
                        ..
                    },
                    Register { bits: 8, .. },
                ],
            ) => true,
            (
                "div",
                16,
                "xor" | "sub",
                [
                    a @ Register {
                        name: "dx" | "edx" | "rdx",
                        ..
                    },
                    b,
                ],
            ) => a == b,
            _ => false,
        };
    }
    if divide.mnemonic == "idiv" {
        // Scheduling can separate CDQ/CQO from IDIV. Step over only
        // instructions that cannot write either half of the dividend.
        return prior
            .iter()
            .rev()
            .find(|p| !preserves_dividend(&p.inst, true))
            .is_some_and(|p| {
                matches!(
                    (p.inst.mnemonic, divide.operands.as_slice()),
                    ("cdq", [Register { bits: 32, .. } | Memory { bits: 32, .. }])
                        | ("cqo", [Register { bits: 64, .. } | Memory { bits: 64, .. }])
                )
            });
    }
    for s in prior.iter().rev() {
        let i = &s.inst;
        if i.flow != Flow::Next
            || matches!(i.mnemonic, "div" | "idiv" | "mul" | "cdq" | "cwd" | "cqo")
            || (i.mnemonic == "imul" && i.operands.len() == 1)
        {
            return false;
        }
        if matches!(i.mnemonic, "test" | "cmp" | "bt" | "nop" | "push") {
            continue;
        }
        if let Some(&dst) = i.operands.first()
            && reg_num(dst) == Some(2)
        {
            return matches!(dst, Register { bits: 32 | 64, .. })
                && match (i.mnemonic, i.operands.as_slice()) {
                    ("mov", [_, Immediate { raw: 0, .. }]) => true,
                    ("xor" | "sub", [a, b]) => a == b,
                    _ => false,
                };
        }
    }
    false
}

enum Lowering {
    Module,
    Independent,
    PreferExisting,
}

fn lower(
    a: &Analyzer<'_>,
    graph: &cfg::Graph,
    f: &Function,
    args: &BTreeMap<u32, u8>,
    callees: Option<&BTreeMap<u32, Body>>,
    mode: Lowering,
    evidence: Evidence<'_>,
) -> Result<(Body, BTreeSet<u32>)> {
    let independent = !matches!(mode, Lowering::Module);
    let at = f.range.begin_rva;
    let locked = independent
        && graph
            .instructions()
            .any(|l| slots::locked_update(&l.instruction) || slots::locked_stack(&l.instruction));
    let bit_strings = independent
        && graph
            .instructions()
            .any(|l| slots::bit_string(&l.instruction));
    let breakpoint = independent
        && graph
            .instructions()
            .any(|l| l.instruction.mnemonic == "int3");
    let probe = independent
        .then(|| arguments::probe_size(a, graph).ok())
        .flatten()
        .map(|bytes| allocate::Probe {
            call: graph.blocks[0].instructions.last().unwrap().rva,
            subtract: graph.blocks[1].begin_rva,
            bytes,
        });
    let stub = independent && graph.origin == cfg::Origin::ImportThunk;
    let mut inherited = false;
    let mut setup = None;
    let mut home_calls = false;
    let mut call_bases = false;
    // compile_bound checks discovery and the empty frame before lowering.
    let leaf = independent && !stub && graph.origin != cfg::Origin::Runtime;
    let frame = if leaf {
        Frame::decode(std::iter::empty(), 0)?
    } else if stub {
        tail::import_stub(a, graph)?;
        Frame::decode(std::iter::empty(), 0)?
    } else {
        let unwind = a
            .map()
            .lookup(at)
            .and_then(|r| r.unwind.as_ref())
            .context("missing unwind")?;
        inherited = independent && unwind.prologue_size == 0 && !unwind.codes.is_empty();
        let frame = if inherited {
            Frame::cold(graph, unwind)?
        } else if independent
            && probe.is_none()
            && unwind
                .codes
                .iter()
                .any(|c| matches!(c.op, Operation::Save { .. }))
        {
            ensure!(
                evidence.paired_reads.is_none(),
                "unverified compact home read"
            );
            let frame = homes::linear(graph, unwind, None)?;
            if !graph.blocks.iter().all(|b| {
                matches!(
                    f.blocks[&b.begin_rva].exit,
                    Exit::Return { .. } | Exit::Jump { .. } | Exit::Branch { .. }
                )
            }) {
                if matches!(mode, Lowering::PreferExisting) {
                    return Err(homes::ExtendedExit.into());
                }
                call_bases = homes::returning_calls(&frame, graph, f)?;
                home_calls = true;
            }
            setup = Some(unwind);
            frame
        } else {
            Frame::decode_frame(
                graph.instructions().map(|i| &i.instruction),
                unwind.codes.len(),
                probe.map(|p| p.bytes),
            )?
        };
        // linear() already checked the physical record. A working RBP
        // without SET_FPREG must leave the unwind base at RSP.
        if home_calls {
            frame.check_unwind(unwind)?;
        } else {
            frame.check_record(unwind, None)?;
        }
        frame
    };
    if independent
        && let Some(site) = f.blocks.values().find_map(|b| match &b.exit {
            Exit::Finding { site } if site.finding.kind != ir::FindingKind::Trap => Some(site),
            _ => None,
        })
    {
        anyhow::bail!(
            "unsupported {:?} at {:#x} ({})",
            site.finding.kind,
            site.finding.site_rva,
            site.finding.mnemonic
        );
    }
    ensure!(
        graph.blocks.len() == f.blocks.len(),
        "unreachable source blocks"
    );
    let mut allocation = Allocation {
        inherited_stack: if inherited {
            i64::from(frame.size())
        } else {
            0
        },
        frame_pointer: frame.frame_pointer.is_some(),
        ..Default::default()
    };
    let mut memory_calls = BTreeMap::new();
    let mut disjoint_buffers = false;
    let mut blocks = BTreeMap::new();
    let mut backward_edges = 0;
    let mut events = BTreeMap::new();
    let mut completed_exits = 0;
    let mut instructions = BTreeMap::new();
    let mut body_ranges = BTreeMap::new();
    let mut releases = BTreeMap::new();
    let mut release_vectors = BTreeMap::new();
    let mut live_continuations = BTreeSet::new();
    let shared = if independent && !inherited && probe.is_none() {
        frame.shared_epilogues(graph)
    } else {
        None
    };
    let frame_release = independent
        && !inherited
        && setup.is_none()
        && probe.is_none()
        && frame.frame_pointer.is_some()
        && shared.is_none()
        && frame.allocation != 0
        && graph
            .instructions()
            .any(|l| allocate::rbp_release(&l.instruction).is_some());
    let vector_homes = allocate::vector_homes(graph);
    for src in &graph.blocks {
        let start = src.begin_rva;
        let b = f.blocks.get(&start).context("missing block")?;
        for edge in b.exit.edges(None) {
            if edge.rva <= start {
                ensure!(
                    edge.rva != at || frame.prologue.is_empty(),
                    "loop reenters prologue"
                );
                backward_edges += 1;
            }
        }
        let begin = if let Some(p) = probe {
            let end = at
                .checked_add(u32::from(
                    frame
                        .prologue
                        .last()
                        .context("empty probe prologue")?
                        .end_offset,
                ))
                .context("probe wraps")?;
            ensure!(
                start == at || start == p.subtract || start >= end,
                "split probe prologue"
            );
            src.instructions.partition_point(|i| i.rva < end)
        } else if start == at && !inherited {
            if setup.is_some() {
                frame.body_start(src)
            } else {
                frame.prologue.len()
            }
        } else {
            0
        };
        let mut code = src
            .instructions
            .iter()
            .map(|l| &l.instruction)
            .collect::<Vec<_>>();
        let release = if home_calls && matches!(b.exit, Exit::Return { .. }) {
            frame.home_release(src)
        } else {
            None
        };
        let mut split_jump = false;
        let end = match &b.exit {
            Exit::Return { .. } => {
                completed_exits += 1;
                if let Some(proof) = &release {
                    let (pc, delta) = proof.delta();
                    releases.insert(pc, delta);
                    release_vectors.extend(&proof.vectors);
                    proof.index
                } else if let Some(ends) = &shared {
                    ends[&start]
                } else {
                    frame.return_prefix(&code, frame_release)?
                }
            }
            Exit::Branch { .. } | Exit::Jump { .. } => {
                shared.as_ref().map_or(code.len(), |ends| ends[&start])
            }
            Exit::UnknownTarget { site } if independent && !site.dispatch.is_empty() => {
                code.len() - 1
            }
            Exit::Finding { site }
                if independent
                    && site.finding.vector == Some(3)
                    && fixed::verified_breakpoint(graph, f, src, false) =>
            {
                // A breakpoint can leave a frame active. Its resume PC is
                // compared with the source after encoding, never inferred.
                live_continuations.insert(src.begin_rva);
                completed_exits += 1;
                code.len() - 1
            }
            Exit::Finding { site }
                if independent
                    && site.finding.kind == ir::FindingKind::Trap
                    && site.finding.mnemonic == "ud2" =>
            {
                // UD2 terminates this path at its current stack depth. It
                // neither returns nor proves that a preceding call diverges.
                ensure!(
                    src.instructions
                        .last()
                        .is_some_and(|i| i.rva == site.finding.site_rva
                            && i.instruction.flow == Flow::Trap
                            && i.instruction.mnemonic == "ud2"
                            && i.instruction.len == 2),
                    "invalid trap site"
                );
                completed_exits += 1;
                code.len() - 1
            }
            Exit::UnknownTarget { site }
                if independent
                    && site.frontier.transfer == ir::Transfer::DirectJump
                    && site.condition.is_some() =>
            {
                ensure!(
                    site.otherwise.is_none()
                        && src.edges.iter().any(tail::conditional)
                        && site
                            .continuation
                            .as_ref()
                            .is_some_and(|t| t.rva == src.end_rva),
                    "unsupported conditional transfer"
                );
                completed_exits += 1;
                code.len()
            }
            Exit::UnknownTarget { site }
                if independent
                    && site.frontier.kind == ir::FrontierKind::Gap
                    && site.frontier.transfer == ir::Transfer::DirectJump =>
            {
                ensure!(
                    site.continuation.is_none()
                        && site.condition.is_none()
                        && site.otherwise.is_none()
                        && continuation::eligible(a, graph, src),
                    "unverified range fallthrough"
                );
                live_continuations.insert(src.begin_rva);
                completed_exits += 1;
                code.len()
            }
            Exit::UnknownTarget { site }
                if independent
                    && matches!(
                        site.frontier.transfer,
                        ir::Transfer::DirectJump | ir::Transfer::IndirectJump
                    ) =>
            {
                ensure!(
                    site.continuation.is_none()
                        && site.condition.is_none()
                        && site.otherwise.is_none()
                        && matches!(
                            site.frontier.kind,
                            ir::FrontierKind::CrossRange
                                | ir::FrontierKind::InferredEntry
                                | ir::FrontierKind::IndirectJump
                        ),
                    "unsupported tail boundary"
                );
                completed_exits += 1;
                match frame.tail_epilogue(&code) {
                    Err(_) if shared.is_some() => shared.as_ref().unwrap()[&start],
                    Ok(end) => end,
                    Err(err) => {
                        let Some(target) = code
                            .last()
                            .and_then(|j| j.direct_target())
                            .and_then(|t| u32::try_from(t).ok())
                        else {
                            return Err(err);
                        };
                        if continuation::inherits(a, target, &frame).is_err() {
                            return Err(err);
                        }
                        live_continuations.insert(src.begin_rva);
                        split_jump = true;
                        code.len() - 1
                    }
                }
            }
            Exit::UnknownTarget { site } if independent => {
                ensure!(
                    matches!(
                        site.frontier.transfer,
                        ir::Transfer::DirectCall | ir::Transfer::IndirectCall
                    ) && site
                        .continuation
                        .as_ref()
                        .is_some_and(|t| t.rva == src.end_rva)
                        && site.condition.is_none()
                        && code
                            .last()
                            .is_some_and(|i| i.flow == Flow::Call && i.modifier.is_none()),
                    "unsupported external exit"
                );
                ensure!(
                    probe.is_some_and(|p| p.call == b.exit_rva) || frame.valid_call_frame(),
                    "invalid external call frame"
                );
                allocation.checked_calls += 1;
                code.len()
            }
            Exit::Call { site } => {
                ensure!(
                    site.preferred_base.is_none()
                        && args.contains_key(&site.target_rva)
                        && site.continuation.rva == src.end_rva,
                    "non-local call"
                );
                if site.callee.origin == cfg::Origin::ImportThunk {
                    let import =
                        memory_import(a, site.target_rva).context("lost import binding")?;
                    let bytes = library::length(b, site)?;
                    disjoint_buffers |=
                        import.routine == ir::MemoryRoutine::Memcpy && bytes != Some(0);
                    memory_calls.insert(b.exit_rva, MemoryCall { import, bytes });
                } else if let Some(done) = callees {
                    disjoint_buffers |= done[&site.target_rva].disjoint_buffers;
                }
                code.len()
            }
            _ => bail!("unsupported exit"),
        };
        let mut accesses = if setup.is_some() && start == at {
            homes::argument_events(src, begin)
        } else {
            vec![]
        };
        let body = src
            .instructions
            .get(begin..end)
            .context("split frame boundary")?;
        if call_bases {
            body_ranges.insert(start, begin..end);
        }
        instructions.insert(start, body);
        for (position, item) in body.iter().enumerate() {
            if bit_strings && slots::bit_string(&item.instruction) {
                accesses.push(slots::home_bits(&frame, &body[..position], item)?);
                continue;
            }
            if setup.is_some()
                && (frame.home_restore(&item.instruction).is_some()
                    || release_vectors.contains_key(&item.rva))
            {
                continue;
            }
            let access = if home_calls {
                slots::home_call_access(&frame, item, args[&at])
            } else {
                slots::access(
                    &frame,
                    item,
                    args[&at],
                    callees.is_some() || independent,
                    independent,
                )
            };
            if let Some(mut access) = access? {
                access.preserves_bytes = independent
                    && slots::identity_barrier(&item.instruction)
                    && slots::flags_unused(graph, start, item.rva);
                accesses.push(access);
            }
        }
        let (tiles, exit) = select::cover_mode(a, b, src, independent)?;
        let mut selected = allocate::assign_tiles(
            b,
            tiles,
            &mut allocation,
            14,
            vector_homes,
            locked
                || bit_strings
                || breakpoint
                || evidence.paired_reads.is_some()
                || inherited
                || setup.is_some(),
        )?;
        selected.extend(exit);
        // Preserve a distinct trace address for an alignment-only block or
        // a fallthrough whose only definition was a redundant copy.
        if selected.is_empty() {
            ensure!(
                matches!(&b.exit,Exit::Jump{target} if target.rva==src.end_rva),
                "empty non-fallthrough block"
            );
            selected.push(Selected::new(start, instruction("nop", Flow::Next, vec![])));
        }
        if let Some(proof) = &release {
            allocate::verify_fixed_sequence(src, &selected, probe, Some(proof.delta()))?;
        } else if frame_release {
            allocate::verify_source_sequence(src, &selected, true)?;
        } else {
            allocate::verify_stack_sequence(src, &selected, probe)?;
        }
        code = selected.iter().map(|s| &s.inst).collect();
        if shared.is_some() || release.is_some() {
            // The stack verifier compares source RVAs and deltas. Also
            // preserve each pop destination, including the final shared one.
            let expected = src
                .instructions
                .iter()
                .filter(|l| l.instruction.mnemonic == "pop")
                .map(|l| (l.rva, &l.instruction.operands));
            let actual = selected
                .iter()
                .filter(|s| s.inst.mnemonic == "pop")
                .map(|s| (s.sources[0], &s.inst.operands));
            ensure!(expected.eq(actual), "changed shared restore");
        } else if matches!(b.exit, Exit::Return { .. }) {
            frame.return_prefix(&code, frame_release)?;
        } else if !split_jump
            && matches!(&b.exit,Exit::UnknownTarget{site} if site.dispatch.is_empty() && site.condition.is_none() && site.frontier.kind!=ir::FrontierKind::Gap && matches!(site.frontier.transfer,ir::Transfer::DirectJump|ir::Transfer::IndirectJump))
        {
            frame.tail_epilogue(&code)?;
        }
        // Retain the original faulting operation. Check the high-half
        // preparation on the actual selected stream, with no crossing calls.
        for (n, s) in selected.iter().enumerate() {
            if matches!(s.inst.mnemonic, "div" | "idiv") {
                ensure!(
                    independent && dividend_prepared(&selected[..n], &s.inst),
                    "unproven high half before division"
                );
            }
        }
        // Do not allow selection to remove or reorder any stack access.
        let actual: Vec<_> = selected
            .iter()
            .filter_map(|s| slots::memory_operand(&s.inst).map(|op| (s.sources[0], op)))
            .collect();
        let expected: Vec<_> = src
            .instructions
            .iter()
            .filter_map(|i| slots::memory_operand(&i.instruction).map(|op| (i.rva, op)))
            .collect();
        ensure!(actual == expected, "memory trace changed");
        events.insert(start, accesses);
        blocks.insert(start, selected);
    }
    ensure!(completed_exits != 0, "no normal return");
    ensure!(
        independent || frame.xmm_saves().next().is_none(),
        "unsupported frame operation"
    );
    // Inherited fragments have no local return or epilogue. Their only
    // exits are the original trap or the unchanged call continuation.
    if !inherited {
        frame.verify_restores(f, &blocks, &live_continuations, &release_vectors)?;
    }
    if setup.is_some() {
        let aliases = homes::verify(&frame, graph, f, &events, &live_continuations)?;
        if call_bases {
            homes::verify_call_bases(a, &frame, graph, f, &body_ranges, &mut events, args[&at])?;
            // No conditional replay or inferred output may discharge a
            // load from a newly reconstructed alias on this path.
            slots::check(f, &frame, args, &events)?;
        } else {
            ensure!(!aliases, "compact frame needs alias proof");
        }
    }
    if independent {
        if !call_bases
            && frame.frame_pointer.is_none()
            && graph.instructions().any(|l| {
                l.instruction.flow == Flow::Call
                    && matches!(l.instruction.operands.as_slice(), [base_mem!("rbp", _, 64)])
            })
        {
            // With no frame register and no explicit stack address in the
            // data flow, RBP is an ordinary preserved GPR. Otherwise prove
            // its origin at the call and reject any unaccounted stack view.
            let exposed = graph.instructions().any(|l| {
                let i = &l.instruction;
                i.operands.iter().any(|&op| match op {
                    Operand::Register { .. } if reg_num(op) == Some(4) => {
                        !matches!(i.mnemonic, "sub" | "add")
                            || !matches!(
                                i.operands.as_slice(),
                                [
                                    Operand::Register { name: "rsp", .. },
                                    Operand::Immediate { .. }
                                ]
                            )
                    }
                    Operand::Memory {
                        base: Some("rsp" | "esp"),
                        ..
                    } => i.mnemonic == "lea",
                    _ => false,
                })
            });
            if exposed {
                let mut ranges = BTreeMap::new();
                for block in &graph.blocks {
                    let body = instructions[&block.begin_rva];
                    let start = body
                        .first()
                        .map_or(0, |l| block.instructions.partition_point(|x| x.rva < l.rva));
                    ranges.insert(block.begin_rva, start..start + body.len());
                }
                ensure!(
                    homes::resolve(a, &frame, graph, f, &ranges, None)?.is_empty(),
                    "compact call has stack aliases"
                );
            }
        }
        // A call target must be definite even under paired-memory replay.
        let slots: BTreeSet<_> = graph
            .instructions()
            .filter(|l| {
                l.instruction.flow == Flow::Call
                    && matches!(l.instruction.operands.as_slice(), [base_mem!("rsp", _, 64)])
            })
            .map(|l| l.rva)
            .collect();
        if !slots.is_empty() {
            let mut unknown = BTreeSet::new();
            slots::check_reads(f, &frame, args, &events, &[], Some(&mut unknown))?;
            let witnessed: BTreeSet<_> = events
                .values()
                .flatten()
                .filter(|op| op.read && op.bytes == 8 && !op.preserves_bytes)
                .map(|op| op.source_rva)
                .collect();
            ensure!(
                slots.is_disjoint(&unknown) && slots.is_subset(&witnessed),
                "unproven compact call slot"
            );
        }
    }
    let mut stack_writes = Vec::new();
    let mut read_proof = None;
    let mut pending = BTreeSet::new();
    if bit_strings {
        // The wider footprint is a may-write, never a source of new
        // definitions. Require the entire span initialized on every path
        // before any update. Do not admit conditional memory replay.
        ensure!(
            evidence.paired_reads.is_none(),
            "conditional bit string input"
        );
        slots::check(f, &frame, args, &events)?;
    }
    if locked {
        // Carry every unresolved read to emitted replay. No guessed call
        // effects or initialization facts may cross an atomic alias.
        ensure!(evidence.paired_reads.is_none(), "unpaired atomic input");
        slots::check_reads(f, &frame, args, &events, &[], Some(&mut pending))?;
        if !pending.is_empty() {
            ensure!(
                !inherited
                    && setup.is_none()
                    && probe.is_none()
                    && !graph
                        .edges()
                        .any(|e| e.resolution == cfg::Resolution::Indirect
                            && e.kind != cfg::EdgeKind::Call),
                "open atomic replay"
            );
            equivalence::eligible(&frame, &events, &pending)?;
            let mut seen = BTreeSet::new();
            for op in events
                .values()
                .flatten()
                .filter(|op| op.read && pending.contains(&op.source_rva))
            {
                ensure!(
                    op.entry_offset < 0 && seen.insert(op.source_rva),
                    "ambiguous or nonprivate atomic read"
                );
            }
            fixed::atomic_trace::<true>(
                &frame,
                &events,
                a,
                graph,
                f,
                &pending,
                &BTreeMap::new(),
                false,
            )?;
        }
    } else if let Some(sites) = evidence.paired_reads {
        ensure!(
            independent && !inherited && !sites.is_empty(),
            "unsupported memory proof frame"
        );
        let err = slots::check(f, &frame, args, &events)
            .err()
            .context("missing stack obligation")?;
        ensure!(err.is::<Unproved>(), "different stack check failure");
        equivalence::eligible(&frame, &events, sites)?;
    } else if let Err(original) = slots::check(f, &frame, args, &events) {
        if !independent {
            return Err(original);
        }
        // Preserve ordinary evidence and only split return cases on failure.
        for conditional in [false, true] {
            let mut augmented = events.clone();
            if let Ok(mut proof) = outputs::recover(a, graph, &frame, &mut augmented, conditional)
                && !proof.is_empty()
                && slots::check_guarded(f, &frame, args, &augmented, &proof).is_ok()
            {
                // Only cite branch evidence if the unconditional facts alone fail.
                if conditional && slots::check(f, &frame, args, &augmented).is_ok() {
                    proof.retain(|w| w.guard.is_none());
                }
                stack_writes = proof;
                break;
            }
        }
        if stack_writes.is_empty() {
            let Some(first) = original.downcast_ref::<Unproved>() else {
                return Err(original);
            };
            let mut proof =
                outputs::paths::prove(a, graph, &frame, &events, args[&at], first.site, evidence);
            // Retry from scratch using the exact instruction slices whose
            // stack sequences and memory events were checked above.
            if !proof.complete && evidence == Evidence::default() {
                proof = outputs::paths::prove_local(
                    a,
                    graph,
                    &frame,
                    &events,
                    args[&at],
                    first.site,
                    &instructions,
                );
            }
            if !proof.complete || !proof.unresolved.is_empty() {
                // Retain the baseline site in the report, but point the
                // diagnostic at an outstanding obligation once it closes.
                let site = if proof.complete && !proof.unresolved.contains(&first.site) {
                    proof.unresolved.first().copied().unwrap_or(first.site)
                } else {
                    first.site
                };
                return Err(Unproved {
                    site,
                    report: Some(Box::new(proof)),
                }
                .into());
            }
            read_proof = Some(proof);
        }
    }
    let buffers::Requirements {
        buffers,
        length_limits,
    } = match callees {
        None => buffers::Requirements::default(),
        Some(done) => buffers::infer(f, &frame, args, done, &events, &instructions, &memory_calls)?,
    };
    let mut deltas = if frame_release {
        allocate::frame_stack(f, &blocks, &frame)?
    } else if !releases.is_empty() {
        allocate::fixed_stack(f, &blocks, 0, probe, &releases)?
    } else {
        allocate::stack(f, &blocks, 0, probe)?
    };
    if inherited {
        for d in deltas.values_mut() {
            ensure!(*d == 0, "inherited RSP changed");
            *d = -allocation.inherited_stack;
        }
    }
    let fragment = layout::emit(f, blocks, graph.instructions().count(), allocation, deltas)?;
    ensure!(
        (fragment.boundaries.is_empty()
            || (independent
                && fragment.boundaries.values().all(|b| matches!(
                    b,
                    Boundary::Trap {
                        mnemonic: "ud2",
                        vector: None
                    } | Boundary::Trap {
                        mnemonic: "int3",
                        vector: Some(3)
                    }
                ))))
            && fragment.fixups.iter().all(|fix| match fix.target {
                Reference::Local { .. } => true,
                Reference::Image { rva } => u32::try_from(rva)
                    .is_ok_and(|v| args.contains_key(&v)
                        || (independent && v < a.map().headers.image_size)),
                Reference::Import { .. } => independent,
                _ => false,
            }),
        "open reference"
    );
    let rebuilt = if inherited {
        // Nothing inside this range establishes the frame. Preserve
        // the validated entry contract and compare the memory operation
        // itself even when the normal replay cannot map its address.
        ensure!(
            fragment.instructions.len() == graph.instructions().count(),
            "changed inherited range"
        );
        for (src, item) in graph.instructions().zip(&fragment.instructions) {
            let original = &src.instruction;
            let emitted = &item.decoded;
            ensure!(item.sources == [src.rva], "changed cold provenance");
            // Call and terminal NOP bindings are checked by validate_calls
            // and continuation::validate after decoding the fragment.
            if original.flow == Flow::Call
                || (original.mnemonic == "nop" && emitted.flow == Flow::Jump)
            {
                continue;
            }
            ensure!(
                original.mnemonic == emitted.mnemonic
                    && equivalence::paired_instruction(
                        src,
                        &cfg::Located {
                            rva: fragment.entry_rva + item.offset,
                            instruction: emitted.clone()
                        },
                        &fragment
                    )
                    && original.modifier == emitted.modifier,
                "changed cold operation"
            );
        }
        frame
    } else if let Some(u) = setup {
        // Tied saves are keyed by byte offset, not instruction count.
        // Match every decoded operation and independently reconstruct the
        // emitted setup before reusing the unwind offsets.
        let emitted = replay::graph(&fragment)?;
        ensure!(
            graph.instructions().count() == fragment.instructions.len(),
            "changed home instruction count"
        );
        for (src, item) in graph.instructions().zip(&fragment.instructions) {
            ensure!(
                item.sources == [src.rva]
                    && equivalence::paired_instruction(
                        src,
                        &cfg::Located {
                            rva: fragment.entry_rva + item.offset,
                            instruction: item.decoded.clone()
                        },
                        &fragment
                    ),
                "changed home instruction"
            );
            if src.rva - at < u32::from(u.prologue_size) {
                ensure!(
                    item.offset == src.rva - at && item.decoded.len == src.instruction.len,
                    "moved unwind operation"
                );
            }
        }
        let rebuilt = homes::linear(&emitted, u, None)?;
        if home_calls {
            ensure!(
                rebuilt.frame_pointer == frame.frame_pointer,
                "changed working frame base"
            );
            for block in &emitted.blocks {
                if let Some(proof) = rebuilt.home_release(block) {
                    let (pc, amount) = proof.delta();
                    let item = fragment
                        .instructions
                        .binary_search_by_key(&(pc - at), |i| i.offset)
                        .map_err(|_| anyhow::anyhow!("missing emitted release"))?;
                    ensure!(
                        releases.remove(&fragment.instructions[item].sources[0]) == Some(amount),
                        "changed emitted frame release"
                    );
                }
            }
            ensure!(releases.is_empty(), "missing emitted frame release");
        } else {
            rebuilt.check_record(u, None)?;
        }
        rebuilt
    } else {
        let rebuilt = Frame::decode_frame(
            fragment.instructions.iter().map(|i| &i.decoded),
            frame.prologue.len(),
            probe.map(|p| p.bytes),
        )?;
        ensure!(
            rebuilt.frame_pointer == frame.frame_pointer
                && rebuilt.frame_offset == frame.frame_offset
                && rebuilt
                    .prologue
                    .iter()
                    .zip(&frame.prologue)
                    .all(|(a, b)| a.op == b.op),
            "frame shape changed"
        );
        rebuilt
    };
    Ok((
        Body {
            fragment,
            unwind_bytes: if stub || leaf {
                vec![]
            } else {
                rebuilt.encode_unwind()?
            },
            frame: rebuilt,
            read_proof,
            stack_writes,
            accesses: events.into_values().flatten().collect(),
            backward_edges,
            alignment_bytes: graph.unvisited_bytes(),
            buffers,
            memory_calls,
            disjoint_buffers,
            length_limits,
        },
        pending,
    ))
}
