//! Extra eligibility checks for single-entry fixed-slot identity emission.
//! A successful re-encoding alone is insufficient evidence of a valid frame.
use super::*;
use cfg::{EdgeKind, Resolution};

pub(super) fn lift_relocated(g: &cfg::Graph) -> Result<Function> {
    if !g
        .instructions()
        .any(|l| matches!(l.instruction.mnemonic, "cpuid" | "xgetbv"))
    {
        if g.instructions().any(|l| l.instruction.is_streaming_store()) {
            ensure!(
                g.exception.is_none()
                    && g.edges().all(|e| e.resolution == Resolution::Block)
                    && g.instructions()
                        .all(|l| external_repeat_frame(&l.instruction)),
                "open streaming frame"
            );
            return ir::lift_slot_effects(g);
        }
        if g.instructions().any(|l| l.instruction.is_system_effect()) {
            return ir::lift_slot_effects(g);
        }
        return ir::lift_independent(g);
    }
    let frame_base = g
        .instructions()
        .any(|l| homes::copies_stack_base(&l.instruction));
    // No address or bounds fact may survive an unmodeled implicit register
    // write. Limit queries to closed leaves with direct stack and image slots.
    ensure!(
        g.exception.is_none()
            && g.edges().all(|e| e.resolution == Resolution::Block)
            && g.instructions()
                .all(|l| query_instruction(&l.instruction, frame_base)),
        "open processor query"
    );
    ir::lift_processor_leaf(g)
}

fn query_instruction(i: &Decoded, frame_base: bool) -> bool {
    if homes::copies_stack_base(i) {
        return frame_base;
    }
    i.flow != Flow::Call
        && i.modifier.is_none()
        && i.operands.iter().all(|op| match op {
            Operand::Memory {
                base,
                index,
                segment,
                address_bits,
                ..
            } => {
                *address_bits == 64
                    && segment.is_none()
                    && if i.mnemonic == "lea" {
                        ![base, index].into_iter().any(|r| {
                            matches!(r, Some("rsp" | "esp"))
                                || (frame_base && matches!(r, Some("rbp" | "ebp")))
                        })
                    } else {
                        index.is_none()
                            && (matches!(base, Some("rsp" | "rip"))
                                || (frame_base && *base == Some("rbp")))
                    }
            }
            Operand::Register {
                name: "rsp" | "esp" | "sp" | "spl",
                ..
            } => {
                matches!(i.mnemonic, "add" | "sub")
                    && matches!(
                        i.operands.as_slice(),
                        [
                            Operand::Register {
                                name: "rsp",
                                bits: 64
                            },
                            Operand::Immediate { .. }
                        ]
                    )
            }
            _ => true,
        })
}

// A repeated memory effect has implicit operands and can advance both
// indices in either direction. No explicit frame address may feed it.
fn external_repeat_frame(i: &Decoded) -> bool {
    i.operands.iter().all(|op| match op {
        Operand::Register {
            name: "rsp" | "esp" | "sp" | "spl",
            ..
        } => {
            matches!(i.mnemonic, "add" | "sub")
                && matches!(
                    i.operands.as_slice(),
                    [
                        Operand::Register {
                            name: "rsp",
                            bits: 64
                        },
                        Operand::Immediate { .. }
                    ]
                )
        }
        Operand::Memory { base, index, .. } if i.mnemonic == "lea" => ![base, index]
            .into_iter()
            .any(|r| matches!(r, Some("rsp" | "esp"))),
        _ => true,
    })
}

// New memory forms remain eligible only at identical instruction offsets,
// with identical decoded operands, order and modifiers. Fixed stack slots
// still require the ordinary bounds and initialization checks.
fn access(frame: &Frame, loc: &cfg::Located, argc: u8, slot_proof: bool) -> Result<Option<Access>> {
    let i = &loc.instruction;
    if frame.home_restore(i).is_some() {
        return Ok(None);
    }
    if i.mnemonic == "pause" && i.operands.is_empty() {
        return Ok(None);
    }
    if let Some(Operand::Memory {
        base,
        index,
        segment,
        address_bits,
        ..
    }) = slots::memory_operand(i)
    {
        let stack = [base, index].into_iter().flatten().any(|r| {
            matches!(r, "rsp" | "esp")
                || (frame.frame_pointer.is_some() && matches!(r, "rbp" | "ebp"))
        });
        ensure!(
            !stack || (index.is_none() && address_bits == 64 && segment.is_none()),
            "unverified indexed frame"
        );
        if i.modifier == Some("lock")
            && !stack
            && matches!(i.operands.first(), Some(Operand::Memory { .. }))
            && matches!(
                i.mnemonic,
                "cmpxchg" | "xadd" | "add" | "sub" | "or" | "xor" | "and" | "inc" | "dec" | "xchg"
            )
        {
            if matches!(i.mnemonic, "xadd" | "xchg")
                && let Some(reg) = i.operands.get(1).and_then(|r| reg_num(*r))
            {
                ensure!(
                    reg != 4
                        && (!nonvolatile(reg)
                            || (frame.saved.contains(&reg) || frame.home_slot(reg).is_some()))
                        && !(reg == 5 && frame.frame_pointer.is_some()),
                    "unpreserved atomic result"
                );
            }
            return Ok(None);
        }
    }
    if slot_proof {
        slots::relocated_access(frame, loc, argc)
    } else {
        slots::fixed_access(frame, loc, argc)
    }
}

// Classify only the eight-byte memory read before CALL pushes the return PC.
// Selection, SSA effects and the actual instruction remain unchanged.
pub(super) fn call_slot(frame: &Frame, loc: &cfg::Located, argc: u8) -> Result<Access> {
    let i = &loc.instruction;
    ensure!(
        i.mnemonic == "call"
            && i.flow == Flow::Call
            && i.modifier.is_none()
            && matches!(i.operands.as_slice(), [base_mem!("rsp", _, 64)]),
        "invalid indirect slot"
    );
    let mut view = loc.clone();
    view.instruction.flow = Flow::Next;
    view.instruction.mnemonic = "mov";
    view.instruction.operands.insert(
        0,
        Operand::Register {
            name: "rax",
            bits: 64,
        },
    );
    let op = access(frame, &view, argc, false)?.context("missing call slot read")?;
    ensure!(
        op.read
            && !op.write
            && op.bytes == 8
            && (op.entry_offset >= 40
                || frame.owns_local(
                    op.entry_offset,
                    op.entry_offset.checked_add(8).context("slot overflow")?
                )),
        "call slot outside locals or arguments"
    );
    Ok(op)
}

// Only bounded stores into unsaved home bytes may cross an opaque call.
// They carry no read obligation and establish no definite initialization.
fn opaque_home_store(access: &Access) -> bool {
    !access.read
        && !access.write
        && !access.preserves_bytes
        && access.bytes > 0
        && access.entry_offset >= 8
        && access
            .entry_offset
            .checked_add(i32::from(access.bytes))
            .is_some_and(|end| end <= 40)
}

// Validate all usual operand/ABI checks at the lowest address. The
// selector and emitter still consume the original indexed instruction.
#[allow(clippy::too_many_arguments)]
fn bounded_access(
    compiler: &RangeCompiler<'_, '_>,
    bounds: &invariants::Bounds,
    frame: &Frame,
    g: &cfg::Graph,
    b: &cfg::Block,
    n: usize,
    relocated: bool,
) -> Result<Access> {
    let (shift, extra) = tail::bounds::extent(frame, g, b, n, Some(compiler))
        .map(|extra| (0i32, extra))
        .or_else(|| {
            let loc = &b.instructions[n];
            let i = &loc.instruction;
            if i.modifier.is_some()
                || !(matches!(
                    i.mnemonic,
                    "mov"
                        | "movzx"
                        | "movsx"
                        | "movsxd"
                        | "cmp"
                        | "test"
                        | "and"
                        | "or"
                        | "xor"
                        | "add"
                        | "sub"
                        | "inc"
                        | "dec"
                ) || slots::caller_vector_move(i.mnemonic))
            {
                return None;
            }
            let Operand::Memory {
                base: Some(base @ ("rsp" | "rbp")),
                index: Some(_),
                address_bits: 64,
                segment: None,
                bits,
                scale,
                displacement,
                ..
            } = slots::memory_operand(i)?
            else {
                return None;
            };
            let rsp_offset = match base {
                "rsp" => displacement,
                "rbp" => frame
                    .frame_pointer?
                    .checked_add(frame.size())?
                    .checked_add(displacement)?,
                _ => return None,
            };
            let (lo, hi) = bounds.range(g, loc.rva, relocated)?;
            let scale_u64 = u64::from(scale);
            let hi_bytes = hi.checked_mul(scale_u64)?;
            let (shift, extra) = if rsp_offset >= 0 {
                (0i32, hi_bytes)
            } else if relocated {
                let lo_bytes = lo.checked_mul(scale_u64)?;
                let shift = i32::try_from(lo_bytes).ok()?;
                let low_rsp = rsp_offset.checked_add(shift)?;
                if low_rsp < 0 {
                    return None;
                }
                (shift, hi_bytes.checked_sub(lo_bytes)?)
            } else {
                return None;
            };
            let end = u64::try_from(rsp_offset.checked_add(shift)?)
                .ok()?
                .checked_add(extra)?
                .checked_add(u64::from(bits / 8))?;
            if end > u64::from(frame.usable()) {
                let first = rsp_offset.checked_sub(frame.size())?;
                let last = i32::try_from(end).ok()?.checked_sub(frame.size())?;
                if !relocated
                    || base != "rsp"
                    || shift != 0
                    || i.mnemonic != "mov"
                    || !matches!(
                        i.operands.first(),
                        Some(Operand::Memory {
                            bits: 8 | 16 | 32 | 64,
                            ..
                        })
                    )
                    || !equivalence::paired_home(frame, first, last)
                {
                    return None;
                }
            }
            Some((shift, u32::try_from(extra).ok()?))
        })
        .context("unverified indexed frame")?;
    let mut low = cfg::Located {
        rva: b.instructions[n].rva,
        instruction: b.instructions[n].instruction.clone(),
    };
    for op in &mut low.instruction.operands {
        if let Operand::Memory {
            index,
            scale,
            displacement,
            ..
        } = op
        {
            *index = None;
            *scale = 1;
            if shift != 0 {
                *displacement = displacement
                    .checked_add(shift)
                    .context("indexed displacement overflow")?;
            }
        }
    }
    let mut event = access(frame, &low, 4, false)?.context("missing indexed access")?;
    if extra != 0 || event.entry_offset >= 8 {
        event.bytes = event
            .bytes
            .checked_add(extra.try_into()?)
            .context("indexed span overflow")?;
        // Check every possibly read byte. A variable store is retained by
        // the selector but initializes no definite byte in this analysis.
        event.write = false;
    }
    Ok(event)
}

pub(super) fn terminal_encoding(i: &Decoded, relocated: bool) -> Option<&'static [u8]> {
    if i.flow != Flow::Trap || i.modifier.is_some() {
        return None;
    }
    match (i.mnemonic, i.len, i.operands.as_slice()) {
        ("int3", 1, []) => Some(&[0xcc]),
        ("ud2", 2, []) if relocated => Some(&[0x0f, 0x0b]),
        // Win64 fast fail is a terminal finding, unlike an arbitrary software interrupt.
        (
            "int",
            2,
            [
                Operand::Immediate {
                    raw: 0x29,
                    encoded_bits: 8,
                    sign_extended: false,
                },
            ],
        ) if relocated => Some(&[0xcd, 0x29]),
        _ => None,
    }
}

pub(super) fn verified_fault(f: &Function, b: &cfg::Block) -> bool {
    let Some(last) = b.instructions.last() else {
        return false;
    };
    let vector = match last.instruction.mnemonic {
        "ud2" => None,
        "int" => Some(0x29),
        _ => return false,
    };
    terminal_encoding(&last.instruction, true).is_some()
        && last.rva.checked_add(2) == Some(b.end_rva)
        && b.edges.is_empty()
        && matches!(f.blocks.get(&b.begin_rva).map(|block| &block.exit),
            Some(Exit::Finding {site}) if site.finding.kind == ir::FindingKind::Trap
                && site.finding.site_rva == last.rva
                && site.finding.mnemonic == last.instruction.mnemonic
                && site.finding.vector == vector
                && site.finding.instruction_len == 2)
}

// A direct call may return to a boundary breakpoint. The fixed emitter
// retains both instructions at their original offsets. Stop at the guest
// trap, with no assumption about callee divergence or debugger resumption.
pub(super) fn verified_breakpoint(
    g: &cfg::Graph,
    f: &Function,
    b: &cfg::Block,
    relocated: bool,
) -> bool {
    let Some(trap) = b.instructions.last() else {
        return false;
    };
    let pc = trap.rva;
    if pc.checked_add(1) != Some(b.end_rva)
        || trap.instruction.flow != Flow::Trap
        || trap.instruction.mnemonic != "int3"
        || trap.instruction.len != 1
        || trap.instruction.modifier.is_some()
        || !b.edges.is_empty()
        || !matches!(f.blocks.get(&b.begin_rva).map(|block| &block.exit),
            Some(Exit::Finding {site}) if site.finding.kind == ir::FindingKind::Trap
                && site.finding.site_rva == pc && site.finding.mnemonic == "int3"
                && site.finding.instruction_len == 1)
    {
        return false;
    }
    // An interior trap is terminal. Its following instruction must already
    // be a distinct verified leader, never an inferred fallthrough.
    if b.end_rva < g.range.end_rva {
        return g
            .blocks
            .binary_search_by_key(&b.end_rva, |next| next.begin_rva)
            .is_ok()
            && f.blocks.contains_key(&b.end_rva);
    }
    if b.end_rva != g.range.end_rva || pc != b.begin_rva {
        return false;
    }
    let mut incoming = g.edges().filter(|e| e.target_rva == Some(i64::from(pc)));
    let Some(edge) = incoming.next() else {
        return false;
    };
    edge.kind == EdgeKind::Continuation
        && edge.resolution == Resolution::Block
        && incoming.next().is_none()
        && g.call_ending_at(pc).is_some_and(|call| {
            call.from_rva == edge.from_rva
                && (call.target_rva.is_some() || (relocated && call.slot_rva.is_some()))
        })
}

// The fixed emitter has already compared the selected instructions, their
// offsets, and relocation bytes. The IR verifier pairs every atomic load
// and store. No arbitrary private byte may be carried across a possibly
// aliasing atomic event, including via a backedge. A plain RIP-relative
// operand wholly inside the mapped image cannot name a stack byte.
#[path = "fixed_invariants.rs"]
mod invariants;
#[path = "fixed_provenance.rs"]
mod provenance;
#[allow(clippy::too_many_arguments)]
pub(super) fn atomic_trace<const PATHS: bool>(
    frame: &Frame,
    events: &BTreeMap<u32, Vec<Access>>,
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    f: &Function,
    reads: &BTreeSet<u32>,
    slots_at: &BTreeMap<u32, i32>,
    relocated: bool,
) -> Result<()> {
    let mut barriers = BTreeMap::<u32, Vec<u32>>::new();
    let mut proof = provenance::Aliases::new(a, g, frame, events, reads, relocated);
    for b in &g.blocks {
        for (n, loc) in b.instructions.iter().enumerate() {
            let i = &loc.instruction;
            if i.modifier != Some("lock")
                && !(i.mnemonic == "xchg" && slots::memory_operand(i).is_some())
            {
                continue;
            }
            let Some(Operand::Memory {
                base,
                index,
                address_bits: 64,
                segment: None,
                displacement,
                bits,
                ..
            }) = slots::memory_operand(i)
            else {
                bail!("atomic fixed memory trace")
            };
            ensure!(matches!(bits, 8 | 16 | 32 | 64), "invalid atomic width");
            // The access verifier already translated a direct frame operand
            // into an entry-relative byte interval. Use the same witness for
            // aliasing, even when no output-call summary was recoverable.
            if index.is_none()
                && let Some(ops) = events.get(&b.begin_rva)
                && let Some(at) =
                    provenance::direct_slot(frame, ops, loc.rva, base, displacement, bits / 8)
                && proof.private_slot(at, bits / 8)
            {
                continue;
            }
            if let Some(&offset) = slots_at.get(&loc.rva)
                && proof.private_slot(offset, bits / 8)
            {
                continue;
            }
            if index.is_some() || !proof.disjoint(b, n, base, displacement, bits / 8) {
                barriers.entry(b.begin_rva).or_default().push(loc.rva);
            }
        }
    }
    provenance::after_barriers(f, events, reads, &barriers, PATHS.then_some(-frame.size()))
}

fn constant_update(i: &Decoded) -> bool {
    let [
        Operand::Memory {
            bits: width @ (32 | 64),
            index: None,
            address_bits: 64,
            segment: None,
            ..
        },
        Operand::Immediate {
            raw,
            encoded_bits,
            sign_extended,
        },
    ] = i.operands.as_slice()
    else {
        return false;
    };
    i.modifier.is_none()
        && i.flow == Flow::Next
        && matches!(encoded_bits, 8 | 32)
        && match i.mnemonic {
            "and" => *raw == 0,
            "or" => {
                (*sign_extended || u16::from(*encoded_bits) == *width)
                    && *raw == (1u64 << *encoded_bits) - 1
            }
            _ => false,
        }
}

type Verified = (
    Option<StackContract>,
    Vec<Access>,
    Vec<StackWrite>,
    Vec<PairedCallRead>,
);
#[derive(Clone, Copy)]
pub(super) enum ReadCheck<'a> {
    Normal,
    Paired,
    Definite(&'a BTreeSet<u32>),
    Composed(&'a BTreeSet<u32>),
    Relocated(&'a BTreeSet<u32>),
    RelocatedDefinite(&'a BTreeSet<u32>),
}
pub(super) fn verify(
    index: &RangeCompiler<'_, '_>,
    return_input: Option<stable::ReturnInput>,
    g: &cfg::Graph,
    f: &Function,
    frame: &Frame,
    (terminal_site, check): (Option<u32>, ReadCheck<'_>),
    tails: &mut tail::FixedTransfers,
) -> Result<Verified> {
    let residual = matches!(check, ReadCheck::Paired | ReadCheck::Relocated(_));
    let gs_cookie = matches!(check, ReadCheck::Relocated(_))
        && g.exception.is_some()
        && index
            .image_analyzer()
            .map()
            .lookup(g.range.begin_rva)
            .is_some_and(|f| {
                f.range.begin_rva == g.range.begin_rva
                    && f.range.end_rva == g.range.end_rva
                    && index.image_analyzer().cookie_handler(f.range).is_ok()
            });
    let slot_proof = matches!(
        check,
        ReadCheck::Relocated(_) | ReadCheck::RelocatedDefinite(_)
    );
    let mut call_slots = BTreeSet::new();
    let mut indirect_tails = BTreeSet::new();
    let repeat = slot_proof
        && g.instructions()
            .any(|l| l.instruction.repeat_width().is_some());
    if repeat {
        ensure!(
            g.exception.is_none()
                && frame.frame_pointer.is_none()
                && g.instructions().all(|l| {
                    // The origin walk seeds the captured register at entry and
                    // rejects any stack value reaching a string operand.
                    external_repeat_frame(&l.instruction)
                        || (l.rva == g.range.begin_rva
                            && homes::captures_entry(g)
                            && frame.body_start(&g.blocks[0]) > 0
                            && frame.homes().next().is_some())
                }),
            "stack address in repeat frame"
        );
    }
    if slot_proof
        && g.instructions()
            .any(|l| matches!(l.instruction.mnemonic, "cpuid" | "xgetbv"))
    {
        let first = &g.blocks[0];
        let prefix = &first.instructions[..frame.body_start(first)];
        for l in g
            .instructions()
            .filter(|l| homes::copies_stack_base(&l.instruction))
        {
            ensure!(
                frame.frame_pointer.is_some() && prefix.iter().any(|loc| loc.rva == l.rva),
                "unverified processor frame base"
            );
        }
    }
    let processor = slot_proof
        && g.instructions()
            .any(|l| l.instruction.reads_processor_pair() || l.instruction.mnemonic == "wrmsr");
    let mut check_origins = repeat || processor;
    let a = index.image_analyzer();
    let entry = g.range.begin_rva;
    let relocated = return_input.is_none();
    let mut pending_input = return_input.map(|v| v.site());
    let mut blocks = BTreeMap::new();
    let mut breakpoints = BTreeSet::new();
    let mut active_exits = BTreeSet::new();
    let mut events = BTreeMap::new();
    let mut indexed = BTreeSet::new();
    let mut indexed_homes_only = true;
    let bounds = invariants::Bounds::default();
    let probe = joined::region_probe(a, g);
    let guard = if slot_proof && probe.is_none() {
        a.map()
            .lookup(entry)
            .and_then(|row| frame::EntrySplit::relocated(g, row.unwind.as_ref()?))
    } else {
        None
    };
    let shared = if probe.is_none() {
        frame.release_paths(g, guard)
    } else {
        None
    };
    let mut budget = cfg::MAX_INSTRUCTIONS;

    let mut releases = BTreeMap::new();
    let mut release_vectors = BTreeMap::new();
    let mut bodies = BTreeMap::new();
    let mut exits = 0;
    for b in &g.blocks {
        let pc = b.begin_rva;
        let start = if let Some(probe) = probe {
            let end = entry
                .checked_add(u32::from(
                    frame
                        .prologue
                        .last()
                        .context("empty probe frame")?
                        .end_offset,
                ))
                .context("wrapped probe")?;
            ensure!(
                pc == entry || pc == probe.subtract || pc >= end,
                "split fixed probe"
            );
            b.instructions.partition_point(|l| l.rva < end)
        } else if guard.is_some_and(|s| pc == s.setup) {
            frame.prologue.len()
        } else if pc == entry {
            frame.body_start(b)
        } else {
            0
        };
        let code: Vec<_> = b.instructions.iter().map(|l| &l.instruction).collect();
        let last = code.last().context("empty fixed block")?;
        let mut end = code.len();
        let release = frame.home_release(b).map(|proof| {
            let (site, amount) = proof.delta();
            release_vectors.extend(proof.vectors);
            releases.insert(site, amount);
            proof.index
        });
        if last.flow == Flow::Return {
            exits += 1;
            end = match (release, &shared) {
                (Some(index), _) => index,
                (_, Some(ends)) => ends[&pc],
                _ => frame.epilogue(&code)?,
            };
        } else if last.flow == Flow::Trap {
            if verified_breakpoint(
                g,
                f,
                b,
                matches!(
                    check,
                    ReadCheck::Relocated(_) | ReadCheck::RelocatedDefinite(_)
                ),
            ) || (matches!(
                check,
                ReadCheck::Relocated(_) | ReadCheck::RelocatedDefinite(_)
            ) && verified_fault(f, b))
            {
                breakpoints.insert(pc);
            } else {
                ensure!(
                    matches!((last.mnemonic, last.len), ("ud2", 2) | ("ud1", 3..=15)),
                    "unsupported trap"
                );
            }
            // A hardware fault stops with the frame active. Require the
            // exact terminal instruction in both the CFG and the lifted exit.
            if last.mnemonic == "ud1" {
                let site_rva = b.instructions.last().context("missing fault")?.rva;
                ensure!(
                    b.edges.is_empty()
                        && site_rva.checked_add(last.len.into()) == Some(b.end_rva)
                        && matches!(&f.blocks[&pc].exit, Exit::Finding{site} if site.finding.kind==ir::FindingKind::Trap && site.finding.mnemonic=="ud1" && site.finding.site_rva==site_rva && site.finding.instruction_len==last.len),
                    "unverified UD1 exit"
                );
                active_exits.insert(pc);
            }
            exits += 1;
            end -= 1;
        }
        for edge in &b.edges {
            if edge.kind == EdgeKind::Call {
                if probe.is_some_and(|p| p.call == edge.from_rva) {
                    continue;
                }
                ensure!(frame.valid_call_frame(), "invalid fixed call frame");
                let call = independent::target(a, entry, edge.from_rva, last)?;
                if let ExternalTarget::Memory {
                    operand: Operand::Memory { base, index, .. },
                } = call
                {
                    if slot_proof
                        && index.is_none()
                        && matches!(
                            last.operands.as_slice(),
                            [Operand::Memory {
                                address_bits: 64,
                                bits: 64,
                                segment: None,
                                ..
                            }]
                        )
                    {
                        match base {
                            Some("rbp") if frame.frame_pointer.is_none() => {
                                // Require the origin walk even on frames without home saves.
                                // A stack-derived or merged base fails at the indirect call.
                                check_origins = true;
                                continue;
                            }
                            Some("rsp") => {
                                call_slots.insert(edge.from_rva);
                                continue;
                            }
                            _ => {}
                        }
                    }
                    ensure!(
                        ![base, index]
                            .into_iter()
                            .flatten()
                            .any(|r| matches!(r, "rsp" | "esp" | "rbp" | "ebp")),
                        "unverified fixed call slot"
                    );
                }
                continue;
            }
            if edge.resolution == Resolution::Block {
                ensure!(
                    frame.prologue.is_empty() || edge.target_rva != Some(entry.into()),
                    "reentered fixed prologue"
                );
                continue;
            }
            if continuation::is_end(edge) && Some(edge.from_rva) == terminal_site {
                exits += 1;
                continue;
            }
            ensure!(edge.kind == EdgeKind::Jump, "unverified fixed boundary");
            end = match (release, &shared) {
                (Some(index), _) => index,
                (_, Some(ends)) => ends[&pc],
                _ => frame.tail_epilogue(&code)?,
            };
            if edge.resolution == Resolution::Indirect {
                tail::indirect(a, g, b, frame)?;
                indirect_tails.insert(edge.from_rva);
            } else {
                ensure!(
                    matches!(
                        edge.resolution,
                        Resolution::OtherRange
                            | Resolution::InferredEntry
                            | Resolution::ExecutableGap
                    ),
                    "unverified fixed tail"
                );
                let target = u32::try_from(edge.target_rva.context("missing tail")?)?;
                let relocated_tail = matches!(
                    check,
                    ReadCheck::Relocated(_) | ReadCheck::RelocatedDefinite(_)
                );
                if edge.resolution == Resolution::ExecutableGap
                    && relocated_tail
                    && index.structural_image().forwarded_entry(target).is_none()
                {
                    tails.record_gap_leaf(index, entry, edge.from_rva, target, &mut budget)?;
                } else {
                    tails.record(
                        index,
                        entry,
                        edge.from_rva,
                        target,
                        &mut budget,
                        edge.resolution == Resolution::ExecutableGap,
                        relocated_tail,
                    )?;
                }
            }
            exits += 1;
        }
        if let Some(ends) = &shared {
            end = end.min(ends[&pc]);
        }
        let selected: Vec<_> = b
            .instructions
            .iter()
            .map(|l| Selected::new(l.rva, l.instruction.clone()))
            .collect();
        let mut accesses = if pc == entry {
            homes::argument_events(b, start)
        } else {
            Vec::new()
        };
        for (n, loc) in b.instructions.iter().enumerate().take(end).skip(start) {
            if pending_input == Some(loc.rva) {
                ensure!(
                    pc == entry
                        && frame.size() > 0
                        && matches!(loc.instruction.operands.as_slice(),
                    [Operand::Register{bits:64,..},Operand::Memory{displacement,..}] if *displacement==frame.size()),
                    "return input frame mismatch"
                );
                // The prevalidated input is carried in the SSA and the
                // source-placement certificate, never as private memory.
                pending_input = None;
                continue;
            }
            if frame.vector_save_at(entry, loc)
                || frame.late_home(entry, loc)
                || release_vectors.contains_key(&loc.rva)
            {
                continue;
            }
            if matches!(loc.instruction.mnemonic, "div" | "idiv") {
                ensure!(
                    dividend_prepared(&selected[..n], &loc.instruction),
                    "unproven high half"
                );
            }
            if matches!(
                slots::memory_operand(&loc.instruction),
                Some(Operand::Memory {
                    base: Some(base),
                    index: Some(_),
                    ..
                }) if base == "rsp"
                    || (base == "rbp"
                        && frame.frame_pointer.is_some()
                        && matches!(
                            check,
                            ReadCheck::Relocated(_) | ReadCheck::RelocatedDefinite(_)
                        ))
            ) {
                indexed.insert(loc.rva);
                let event = bounded_access(
                    index,
                    &bounds,
                    frame,
                    g,
                    b,
                    n,
                    matches!(
                        check,
                        ReadCheck::Relocated(_) | ReadCheck::RelocatedDefinite(_)
                    ),
                )?;
                indexed_homes_only &= opaque_home_store(&event);
                accesses.push(event);
                continue;
            }
            if call_slots.contains(&loc.rva) {
                accesses.push(call_slot(frame, loc, 16)?);
                continue;
            }
            // The relocation audit already matched every inline slot to
            // the lifted successors. The final register jump accesses no memory.
            if slot_proof
                && n + 1 == code.len()
                && last.flow == Flow::Jump
                && matches!(
                    last.operands.as_slice(),
                    [Operand::Register { bits: 64, .. }]
                )
                && matches!(&f.blocks[&pc].exit, Exit::UnknownTarget { site } if !site.dispatch.is_empty())
                && b.edges
                    .iter()
                    .all(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Block)
            {
                continue;
            }
            if slot_proof && matches!(loc.instruction.mnemonic, "cpuid" | "xgetbv") {
                ensure!(
                    loc.instruction.mnemonic != "cpuid"
                        || frame.saved.contains(&3)
                        || frame.home_slot(3).is_some(),
                    "unpreserved CPUID result"
                );
                continue;
            }
            if let Some(op) = access(frame, loc, 16, slot_proof)? {
                accesses.push(op);
            }
        }
        ensure!(start <= end, "split fixed frame");
        bodies.insert(pc, start..end);
        events.insert(pc, accesses);
        blocks.insert(pc, selected);
    }
    if repeat {
        ensure!(
            indexed.is_empty()
                && probe.is_none()
                && tails.calls.is_empty()
                && indirect_tails.is_empty()
                && g.blocks
                    .iter()
                    .all(|b| b.instructions.iter().enumerate().all(|(pos, l)| l
                        .instruction
                        .repeat_width()
                        .is_none()
                        || bodies[&b.begin_rva].contains(&pos))),
            "unverified repeat frame"
        );
    }
    // An implicit EDX:EAX overwrite invalidates register bounds established earlier.
    ensure!(
        !processor || indexed.is_empty(),
        "indexed slot across processor access"
    );
    ensure!(pending_input.is_none(), "missing source return input");
    ensure!(exits > 0, "no verified fixed exit");
    active_exits.extend(&breakpoints);
    frame.verify_restores(f, &blocks, &active_exits, &release_vectors)?;
    // Caller capacity is an independent proof. Public, alternate and
    // incomplete incoming interfaces cannot supply this witness.
    let witness = residual
        .then(|| index.callers.contract_for_extent(entry, 0, 0))
        .filter(|c| c.blocker.is_none());
    let linked = witness.is_some();
    let mut paired_calls = vec![];
    let mut possible_reads = BTreeSet::new();
    let mut borrowed_inputs = 0u128;
    let aliases = if homes::verify_guarded(frame, g, f, &events, &active_exits, guard)?
        || check_origins
    {
        let aliases =
            match homes::resolve(a, frame, g, f, &bodies, Some((index, &mut borrowed_inputs))) {
                Ok(v) => v,
                Err(original)
                    if matches!(
                        check,
                        ReadCheck::Composed(_)
                            | ReadCheck::Relocated(_)
                            | ReadCheck::RelocatedDefinite(_)
                    ) && relocated
                        && terminal_site.is_none()
                        && probe.is_none()
                        && indexed.is_empty()
                        && tails.calls.is_empty() =>
                {
                    homes::compose(index, frame, g, f, &bodies, &original).or_else(|e| {
                        if !matches!(check, ReadCheck::Relocated(_))
                            || !paired_calls::closed_relocated(g, &indirect_tails, gs_cookie)
                        {
                            return Err(e);
                        }
                        if homes::missing_read(&e)
                            && indirect_tails.is_empty()
                            && let Ok(v) = homes::resolve_paired(
                                index,
                                frame,
                                g,
                                f,
                                &bodies,
                                &mut paired_calls,
                                (linked, true),
                            )
                        {
                            return Ok(v);
                        }
                        homes::resolve_opaque_relocated(
                            index,
                            frame,
                            g,
                            f,
                            &bodies,
                            (&mut paired_calls, &mut possible_reads),
                            (linked, true),
                        )
                    })?
                }
                Err(_)
                    if matches!(check, ReadCheck::Relocated(_))
                        && relocated
                        && terminal_site.is_none()
                        && probe.is_none()
                        && (if indexed.is_empty() {
                            !tails.calls.is_empty()
                        } else {
                            indexed_homes_only && tails.calls.is_empty()
                        })
                        && tails.calls.iter().all(|t| {
                            t.open_successors.is_empty()
                                && t.open_continuations.is_empty()
                                && t.open_dispatches.is_empty()
                        })
                        && paired_calls::closed_relocated(g, &indirect_tails, gs_cookie) =>
                {
                    homes::resolve_opaque_relocated(
                        index,
                        frame,
                        g,
                        f,
                        &bodies,
                        (&mut paired_calls, &mut possible_reads),
                        (linked, true),
                    )?
                }
                Err(original)
                    if homes::missing_read(&original)
                        && relocated
                        && terminal_site.is_none()
                        && probe.is_none()
                        && indexed.is_empty()
                        && tails.calls.is_empty()
                        && paired_calls::closed(g) =>
                {
                    homes::resolve_paired(
                        index,
                        frame,
                        g,
                        f,
                        &bodies,
                        &mut paired_calls,
                        (linked, false),
                    )
                    .map_err(|reason| if residual { reason } else { original })?
                }
                Err(e) => return Err(e),
            };
        for block in &g.blocks {
            let ops = events
                .get_mut(&block.begin_rva)
                .context("missing fixed events")?;
            for loc in &block.instructions {
                if let Some(view) = aliases.get(&loc.rva) {
                    if slot_proof && block.begin_rva == entry && frame.late_home(entry, view) {
                        continue;
                    }
                    ensure!(
                        !indexed.contains(&loc.rva)
                            && frame.home_restore(&view.instruction).is_none(),
                        "ambiguous alias restore"
                    );
                    let op =
                        access(frame, view, 16, slot_proof)?.context("unclassified stack alias")?;
                    let at = ops
                        .binary_search_by_key(&loc.rva, |x| x.source_rva)
                        .err()
                        .context("duplicate stack access")?;
                    ops.insert(at, op);
                }
            }
        }
        homes::check_overlap(frame, &events)?;
        aliases
    } else {
        BTreeMap::new()
    };
    allocate::fixed_stack(f, &blocks, 0, probe, &releases)?;
    // The 16-slot discovery window is never itself a binding contract.
    // Count writes too, since the caller must own all touched bytes.
    let mask = events
        .values()
        .flatten()
        .filter(|op| op.entry_offset >= 40)
        .fold(tails.mask | borrowed_inputs, |m, op| {
            m | arguments::bytes(op.entry_offset - 40, op.bytes)
        });
    let mut contract = (mask != 0).then(|| {
        let full = if matches!(
            check,
            ReadCheck::Relocated(_) | ReadCheck::RelocatedDefinite(_)
        ) {
            index.callers.relocated_contract(index, entry, mask)
        } else {
            index.callers.fixed_contract(entry, mask)
        };
        if full.blocker == Some("missing outgoing bytes")
            && g.exception.is_none()
            && let Some(need) = incoming_reads(g, f, &events, tails.mask | borrowed_inputs)
            && need != mask
            && need & !mask == 0
        {
            return index.callers.contract_for_extent(entry, mask, need);
        }
        full
    });
    if contract.is_none() {
        contract = witness;
    }
    let mut paired_args = BTreeSet::new();
    if linked
        && contract
            .as_ref()
            .is_some_and(|c| c.blocker == Some("missing outgoing bytes"))
        && borrowed_inputs == 0
        && tails.calls.is_empty()
        && indexed.is_empty()
        && probe.is_none()
    {
        let missing = contract
            .as_ref()
            .unwrap()
            .callers
            .iter()
            .flat_map(|c| &c.missing)
            .fold(0u128, |m, r| {
                m | arguments::bytes(r.start as i32 - 40, r.len() as u16)
            });
        let capacity = index
            .callers
            .contract_for_extent(entry, mask, mask & !missing);
        let mut covered = 0;
        for op in events
            .values()
            .flatten()
            .filter(|op| op.entry_offset >= 40 && op.read)
        {
            let touched = arguments::bytes(op.entry_offset - 40, op.bytes) & missing;
            if touched != 0 {
                ensure!(
                    !op.write && !op.preserves_bytes,
                    "unpaired incoming mutation"
                );
                paired_args.insert(op.source_rva);
                covered |= touched;
            }
        }
        if missing != 0 && covered == missing && capacity.blocker.is_none() {
            contract = Some(capacity);
        } else {
            paired_args.clear()
        }
    }
    let mut abi_indirect = false;
    if matches!(check, ReadCheck::Relocated(_))
        && contract.as_ref().is_some_and(|c| {
            c.blocker == Some("no independent direct caller")
                && c.callers.is_empty()
                && c.tail_callers.is_empty()
        })
        && index.callers.address_taken(entry)
        && borrowed_inputs == 0
        && indexed.is_empty()
        && probe.is_none()
        && paired_calls::closed_relocated(g, &indirect_tails, gs_cookie)
    {
        let mut ok = true;
        let mut sites_in = BTreeSet::new();
        for op in events.values().flatten().filter(|op| op.entry_offset >= 40) {
            let end = op.entry_offset.checked_add(i32::from(op.bytes));
            if !op.read || op.write || op.preserves_bytes || end.is_none_or(|e| e > 136) {
                ok = false;
                break;
            }
            sites_in.insert(op.source_rva);
        }
        if ok && !sites_in.is_empty() {
            paired_args.extend(sites_in);
            if let Some(c) = &mut contract {
                c.blocker = None;
            }
            abi_indirect = true;
        }
    }
    if let Some(reason) = contract.as_ref().and_then(|c| c.blocker) {
        bail!("{reason}")
    }
    let argc = contract.as_ref().map_or(4, |c| c.minimum_slots);
    if mask != 0 {
        for block in &g.blocks {
            for op in &events[&block.begin_rva] {
                let pos = block
                    .instructions
                    .binary_search_by_key(&op.source_rva, |l| l.rva)
                    .ok()
                    .context("missing fixed access")?;
                if block.begin_rva == entry
                    && pos < frame.body_start(block)
                    && homes::argument_events(block, frame.body_start(block)).contains(op)
                {
                    continue;
                }
                ensure!(
                    if call_slots.contains(&op.source_rva) {
                        call_slot(frame, &block.instructions[pos], argc)? == *op
                    } else if indexed.contains(&op.source_rva) {
                        bounded_access(
                            index,
                            &bounds,
                            frame,
                            g,
                            block,
                            pos,
                            matches!(
                                check,
                                ReadCheck::Relocated(_) | ReadCheck::RelocatedDefinite(_)
                            ),
                        )? == *op
                    } else {
                        access(
                            frame,
                            aliases
                                .get(&op.source_rva)
                                .unwrap_or(&block.instructions[pos]),
                            argc,
                            slot_proof,
                        )?
                        .as_ref()
                            == Some(op)
                    },
                    "changed fixed footprint"
                );
            }
        }
    }
    // Annotate only after replaying the original byte footprint. Preserve
    // both events and never infer initialization from the RMW.
    let register_barriers = slots::proven_barriers(g, f);
    let mut constant_updates = BTreeSet::new();
    for block in &g.blocks {
        for op in events
            .get_mut(&block.begin_rva)
            .context("missing fixed block")?
        {
            let pos = block
                .instructions
                .binary_search_by_key(&op.source_rva, |l| l.rva)
                .map_err(|_| anyhow::anyhow!("missing atomic source"))?;
            // AND zero and OR all ones still read memory. Keep both events
            // in the relocated contract even though the result is constant.
            if matches!(check, ReadCheck::Relocated(_))
                && op.read
                && op.write
                && (8..40).contains(&op.entry_offset)
                && constant_update(&block.instructions[pos].instruction)
            {
                constant_updates.insert(op.source_rva);
            }
            if (slots::identity_barrier(&block.instructions[pos].instruction)
                || register_barriers.contains(&op.source_rva))
                && slots::flags_unused(g, block.begin_rva, op.source_rva)
            {
                op.preserves_bytes = true;
            }
        }
    }
    if let ReadCheck::Definite(required)
    | ReadCheck::Composed(required)
    | ReadCheck::Relocated(required)
    | ReadCheck::RelocatedDefinite(required) = check
    {
        // Account for every disputed instruction before adding any inferred
        // stores. Excluded prologue operations and fences are not reads here.
        let covered: BTreeSet<_> = events
            .values()
            .flatten()
            .filter(|op| op.read && !op.preserves_bytes && op.bytes != 0)
            .map(|op| op.source_rva)
            .collect();
        ensure!(
            (!required.is_empty()
                || matches!(
                    check,
                    ReadCheck::Composed(_)
                        | ReadCheck::Relocated(_)
                        | ReadCheck::RelocatedDefinite(_)
                ))
                && required.is_subset(&covered),
            "missing compact read witness"
        );
    }
    let args = BTreeMap::from([(entry, argc)]);
    let mut sites = BTreeSet::new();
    slots::check_reads(f, frame, &args, &events, &[], Some(&mut sites))?;
    if !call_slots.is_empty() {
        let witnessed: BTreeSet<_> = events
            .values()
            .flatten()
            .filter(|op| op.read && !op.preserves_bytes)
            .map(|op| op.source_rva)
            .collect();
        ensure!(
            sites.is_disjoint(&call_slots) && call_slots.is_subset(&witnessed),
            "unproven call slot"
        );
    }
    sites.extend(&paired_args);
    sites.extend(&possible_reads);
    if sites.is_empty() {
        return Ok((contract, vec![], vec![], paired_calls));
    }
    // Try actual initialization first. Use a separate event stream so a
    // failed summary can never supply facts to the identity proof.
    let mut augmented = events.clone();
    let mut proven_writes = vec![];
    if paired_args.is_empty()
        && possible_reads.is_empty()
        && indexed.is_empty()
        && probe.is_none()
        && let Ok(writes) = outputs::recover_until(
            a,
            g,
            frame,
            &mut augmented,
            true,
            &breakpoints,
            outputs::Mode::Fixed,
        )
        && !writes.is_empty()
    {
        // A completed must-write proof can resolve a subset of sites.
        // Pair only the remainder, preserving the evidence for both.
        let mut remaining = BTreeSet::new();
        if slots::check_reads(f, frame, &args, &augmented, &writes, Some(&mut remaining)).is_ok()
            && remaining.is_subset(&sites)
        {
            if remaining.is_empty() {
                return Ok((contract, vec![], writes, paired_calls));
            }
            if remaining.len() < sites.len() {
                sites = remaining;
                proven_writes = writes;
            }
        }
    }

    if matches!(
        check,
        ReadCheck::Composed(_) | ReadCheck::RelocatedDefinite(_)
    ) {
        ensure!(
            paired_calls.is_empty() && indexed.is_empty() && probe.is_none(),
            "unsupported composed trace"
        );
        // Each variant starts from the original access sequence. Never union
        // discoveries made under different path or call assumptions.
        let mut slots_at = BTreeMap::new();
        for mode in [
            outputs::Mode::WithEffects(&index.effects),
            outputs::Mode::Origins(&index.effects, &mut slots_at),
        ] {
            let mut enriched = events.clone();
            if let Ok(writes) =
                outputs::recover_until(a, g, frame, &mut enriched, true, &breakpoints, mode)
                && !writes.is_empty()
                && slots::check_reads(f, frame, &args, &enriched, &writes, None).is_ok()
            {
                return Ok((contract, vec![], writes, vec![]));
            }
        }
        bail!("incomplete composed writes")
    }
    // emit_regions already required exact selection at every PC, a complete
    // re-encode, and agreement with independent relocation. Thus under the
    // paired entry/call contract even residual bytes are read in lockstep.
    // No equivalence claim for open dispatch or range-end resumptions.
    ensure!(
        terminal_site.is_none()
            && !g.edges().any(|e| e.resolution == Resolution::Indirect
                && e.kind != EdgeKind::Call
                && !(matches!(check, ReadCheck::Relocated(_))
                    && e.kind == EdgeKind::Jump
                    && indirect_tails.contains(&e.from_rva))),
        "open fixed memory trace"
    );
    // Caller storage also needs an independent capacity witness. Never
    // discard an incoming read obligation in the local must-write retry.
    let relocated_atomic = matches!(check, ReadCheck::Relocated(_));
    if let Err(original) = atomic_trace::<false>(
        frame,
        &events,
        a,
        g,
        f,
        &sites,
        &BTreeMap::new(),
        relocated_atomic,
    ) {
        // Retry from the original observations. No facts from the failed
        // summary or a speculative caller can enter the new proof.
        if !possible_reads.is_empty()
            || !paired_args.is_empty()
            || !indexed.is_empty()
            || probe.is_some()
        {
            return Err(original);
        }
        let mut deferred = None;
        let mut retry = |origins: bool| {
            let mut slots_at = BTreeMap::new();
            let mode = if origins {
                outputs::Mode::Origins(&index.effects, &mut slots_at)
            } else {
                outputs::Mode::WithEffects(&index.effects)
            };
            let mut enriched = events.clone();
            let mut remaining = BTreeSet::new();
            let writes =
                outputs::recover_until(a, g, frame, &mut enriched, true, &breakpoints, mode)
                    .ok()?;
            if writes.is_empty() && slots_at.is_empty() {
                return None;
            }
            slots::check_reads(f, frame, &args, &enriched, &writes, Some(&mut remaining)).ok()?;
            if !remaining.is_subset(&sites) {
                return None;
            }
            if !remaining.is_empty() {
                // A checked output or alias store can cut the path from an
                // atomic to a residual load on only some predecessors. Replay
                // the converged unconditional writes in source order. The
                // original reads and all alias barriers stay in the trace.
                if atomic_trace::<false>(
                    frame,
                    &events,
                    a,
                    g,
                    f,
                    &remaining,
                    &slots_at,
                    relocated_atomic,
                )
                .is_err()
                {
                    if deferred.is_none()
                        && atomic_trace::<true>(
                            frame,
                            &enriched,
                            a,
                            g,
                            f,
                            &remaining,
                            &slots_at,
                            relocated_atomic,
                        )
                        .is_ok()
                    {
                        deferred = Some((remaining, writes));
                    }
                    return None;
                }
            }
            Some((remaining, writes))
        };
        // Prefer an initialization proof over paired memory. Only retry
        // with path-sensitive barriers when both call summaries fail.
        let (remaining, writes) = retry(false)
            .or_else(|| retry(true))
            .or_else(|| {
                atomic_trace::<true>(
                    frame,
                    &events,
                    a,
                    g,
                    f,
                    &sites,
                    &BTreeMap::new(),
                    relocated_atomic,
                )
                .ok()?;
                Some((sites.clone(), proven_writes.clone()))
            })
            .or(deferred)
            .or_else(|| {
                let row = a.map().lookup(entry)?;
                let unwind = row.unwind.as_ref()?;
                if row.range.begin_rva != entry
                    || row.range.end_rva != g.range.end_rva
                    || unwind.chain.is_some()
                    || unwind.handler_rva.is_some()
                    || unwind.stack_bytes != frame.size() as u64
                    || !breakpoints.is_empty()
                {
                    return None;
                }
                let mut enriched = events.clone();
                let writes = joined::private_stores(g, unwind, frame, &mut enriched)?;
                let mut remaining = BTreeSet::new();
                slots::check_reads(f, frame, &args, &enriched, &writes, Some(&mut remaining))
                    .ok()?;
                if !remaining.is_subset(&sites) {
                    return None;
                }
                if !remaining.is_empty() {
                    atomic_trace::<true>(
                        frame,
                        &enriched,
                        a,
                        g,
                        f,
                        &remaining,
                        &BTreeMap::new(),
                        relocated_atomic,
                    )
                    .ok()?;
                }
                Some((remaining, writes))
            })
            .ok_or(original)?;
        if remaining.is_empty() {
            return Ok((contract, vec![], writes, paired_calls));
        }
        sites = remaining;
        proven_writes = writes;
    }
    equivalence::eligible_with_inputs(
        frame,
        &events,
        &sites,
        if paired_args.is_empty() { 0 } else { mask },
    )?;
    let reads: Vec<_> = events
        .into_values()
        .flatten()
        .filter(|op| op.read && sites.contains(&op.source_rva))
        .collect();
    ensure!(reads.len() == sites.len(), "ambiguous fixed load");
    let indirect_home = matches!(check, ReadCheck::Relocated(_))
        && !linked
        && !a.map().exports.contains_key(&entry)
        && entry != a.map().headers.entry_rva
        && {
            let c0 = index.callers.contract_for_extent(entry, 0, 0);
            c0.blocker != Some("public entry")
                && (!c0.callers.is_empty()
                    || index.callers.address_taken(entry)
                    || (mask == 0
                        && reads.iter().any(|op| op.entry_offset >= 8)
                        && index.callers.restored_home(entry)))
        };
    ensure!(
        reads.iter().all(|op| op.entry_offset < 0
            || ((linked || indirect_home)
                && (8..40).contains(&op.entry_offset)
                && (!op.write || constant_updates.contains(&op.source_rva)))
            || ((linked || abi_indirect || indirect_home)
                && !op.write
                && op.entry_offset >= 40
                && paired_args.contains(&op.source_rva))),
        "uninitialized caller home slot"
    );
    Ok((contract, reads, proven_writes, paired_calls))
}

/// Separate caller storage capacity from initialization. Only unconditional
/// scalar stores to exact stack addresses can supply bytes on every path.
fn incoming_reads(
    g: &cfg::Graph,
    f: &Function,
    events: &BTreeMap<u32, Vec<Access>>,
    mut need: u128,
) -> Option<u128> {
    let root = f.range.begin_rva;
    let mut flow = Worklist::new(root, 0u128, dataflow::intersect);
    let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
    let mut budget = cfg::MAX_INSTRUCTIONS * 8;
    while let Some(pc) = flow.pop() {
        let mut written = flow.state(pc);
        let ops = events.get(&pc)?;
        budget = budget.checked_sub(1 + ops.len())?;
        for op in ops.iter().filter(|o| o.entry_offset >= 40) {
            let mask = arguments::bytes(op.entry_offset - 40, op.bytes);
            let b = blocks.get(&pc)?;
            let i = &b.instructions[b
                .instructions
                .binary_search_by_key(&op.source_rva, |l| l.rva)
                .ok()?]
            .instruction;
            if op.write
                && !op.read
                && !op.preserves_bytes
                && i.mnemonic == "mov"
                && i.modifier.is_none()
                && matches!(i.operands.first(),Some(base_mem!("rsp", _, bits)) if *bits==op.bytes*8)
            {
                written |= mask;
            } else {
                need |= mask & !written;
            }
        }
        for e in f.blocks.get(&pc)?.exit.edges(None) {
            flow.send(e.rva, &written);
        }
    }
    (flow.len() == events.len() && events.keys().all(|pc| flow.reached(*pc))).then_some(need)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_fixed.rs"]
mod tests;
