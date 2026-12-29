//! Extra eligibility checks for single-entry fixed-slot identity emission.
//! A successful re-encoding alone is insufficient evidence of a valid frame.
use super::*;
use cfg::{EdgeKind, Resolution};

#[path = "home_outputs.rs"]
mod home_outputs;
#[path = "fixed_indexed.rs"]
mod indexed;

// VZEROUPPER has no stack effect. Only exact-offset replay can keep it
// between the last restore and RET, including its original unwind position.
// Exclude it from the stack pattern alone. SSA and encoding still cover it.
pub(super) fn return_prefix(frame: &Frame, code: &[&Decoded], relocated: bool) -> Result<usize> {
    if relocated
        && let [prior @ .., zero, ret] = code
        && prior.last().is_some_and(|i| i.mnemonic == "pop")
        && zero.mnemonic == "vzeroupper"
        && zero.len == 3
        && zero.flow == Flow::Next
        && zero.modifier.is_none()
        && zero.operands.is_empty()
    {
        let mut stack_code = prior.to_vec();
        stack_code.push(ret);
        return frame.epilogue(&stack_code);
    }
    frame.epilogue(code)
}

pub(super) fn lift_relocated(g: &cfg::Graph) -> Result<Function> {
    if !g
        .instructions()
        .any(|l| matches!(l.instruction.mnemonic, "cpuid" | "xgetbv"))
    {
        if g.instructions()
            .any(|l| l.instruction.mnemonic == "pcmpistri")
        {
            // The implicit ECX result must never preserve a stack alias or
            // serve as evidence for a previously bounded stack index.
            ensure!(
                g.exception.is_none()
                    && g.edges().all(|e| e.resolution == Resolution::Block)
                    && g.instructions()
                        .all(|l| external_repeat_frame(&l.instruction)
                            && !l.instruction.operands.iter().any(|op| matches!(
                                op,
                                Operand::Memory {
                                    base: Some("rsp" | "rbp"),
                                    index: Some(_),
                                    ..
                                }
                            ))),
                "open string comparison frame"
            );
        }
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
        if g.instructions().any(|l| {
            l.instruction.is_bnd_transfer()
                || l.instruction.is_system_effect()
                || l.instruction.mnemonic == "pcmpistri"
                || l.instruction.scan_width().is_some()
        }) {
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

// A stackless REP leaf can temporarily borrow RSI/RDI by saving them
// in volatile registers. Track full-width copies through one basic block,
// including the implicit definitions of the string operation. No edge may
// enter midway, and the ordinary pointer and repeat checks still run.
fn register_saved_copy(body: &[&Decoded]) -> bool {
    let mut source = std::array::from_fn::<_, 16, _>(|n| n as u8);
    let mut copied = false;
    for i in body {
        if !copied && i.repeat_width().is_some() && i.mnemonic.starts_with("movs") {
            for r in [1, 6, 7] {
                source[r] = u8::MAX;
            }
            copied = true;
            continue;
        }
        let [
            dst @ Operand::Register { bits: 64, .. },
            src @ Operand::Register { bits: 64, .. },
        ] = i.operands.as_slice()
        else {
            return false;
        };
        let (Some(to), Some(from)) = (reg_num(*dst), reg_num(*src)) else {
            return false;
        };
        if i.flow != Flow::Next
            || i.modifier.is_some()
            || i.mnemonic != "mov"
            || !matches!(to, 0..=2 | 6..=11)
            || from == 4
            || from > 15
        {
            return false;
        }
        source[to as usize] = source[from as usize];
    }
    copied && source[6] == 6 && source[7] == 7
}

// The fixed frame decoder validates setup and the R11 release separately.
// A direct LEA in the body enters the origin walk like any other local
// pointer. That walk is mandatory for REP and checks the implicit operands
// on every incoming path, including pointers reloaded from spills.
fn repeat_frame(g: &cfg::Graph, frame: &Frame) -> bool {
    let entry = g.range.begin_rva;
    for b in &g.blocks {
        let release = frame.home_release(b);
        let prefix = if b.begin_rva == entry {
            frame.body_start(b)
        } else {
            0
        };
        for (n, l) in b.instructions.iter().enumerate() {
            let i = &l.instruction;
            if release.as_ref().is_some_and(|r| r.stack_transfer(l.rva)) {
                continue;
            }
            if l.rva == entry
                && prefix > 0
                && frame.homes().next().is_some()
                && homes::captures_entry(g)
            {
                continue;
            }
            if frame.frame_pointer.is_some() {
                if n < prefix
                    && matches!(i.mnemonic, "mov" | "lea")
                    && matches!(
                        i.operands.as_slice(),
                        [
                            Operand::Register {
                                name: "rbp",
                                bits: 64
                            },
                            _
                        ]
                    )
                {
                    continue;
                }
                if !matches!(i.mnemonic, "pop" | "push")
                    && i.operands.iter().any(|op| match op {
                        Operand::Register {
                            name: "rbp" | "ebp" | "bp" | "bpl",
                            ..
                        } => true,
                        Operand::Memory {
                            base,
                            index: Some(index),
                            ..
                        } if i.mnemonic == "lea" => {
                            matches!(base, Some("rbp" | "ebp")) || matches!(*index, "rbp" | "ebp")
                        }
                        _ => false,
                    })
                {
                    return false;
                }
            }
            if !external_repeat_frame(i)
                && !(i.mnemonic == "lea"
                    && i.modifier.is_none()
                    && n >= prefix
                    && matches!(i.operands.as_slice(),[dst @ Operand::Register{bits:64,..},base_mem!("rsp",_,_)] if reg_num(*dst)!=Some(4)))
            {
                return false;
            }
        }
    }
    true
}

// New memory forms remain eligible only at identical instruction offsets,
// with identical decoded operands, order and modifiers. Fixed stack slots
// still require the ordinary bounds and initialization checks.
pub(super) fn extended_memory(i: &Decoded) -> bool {
    slots::indexed_bit_word(i) || paired_calls::extended_exchange(i)
}

fn access(frame: &Frame, loc: &cfg::Located, argc: u8, slot_proof: bool) -> Result<Option<Access>> {
    let i = &loc.instruction;
    if frame.home_restore(i).is_some() {
        return Ok(None);
    }
    // The prefixed short branch has only a relative operand. The RET
    // remains part of the checked epilogue.
    if slot_proof && i.flow == Flow::Conditional && i.is_bnd_transfer() {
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
            && (i.locked_bit_update()
                || matches!(
                    i.mnemonic,
                    "cmpxchg"
                        | "xadd"
                        | "add"
                        | "sub"
                        | "or"
                        | "xor"
                        | "and"
                        | "inc"
                        | "dec"
                        | "xchg"
                ))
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
    checked_call_slot(frame, loc, argc, &[])
}

// Slot offsets use the entry stack pointer even when the instruction
// uses a biased RBP. A home is usable only after a full argument save.
// The read still needs a definite witness in the final stack check.
fn checked_call_slot(
    frame: &Frame,
    loc: &cfg::Located,
    argc: u8,
    arguments: &[Access],
) -> Result<Access> {
    let i = &loc.instruction;
    ensure!(
        i.mnemonic == "call"
            && i.flow == Flow::Call
            && i.modifier.is_none()
            && (matches!(i.operands.as_slice(), [base_mem!("rsp", _, 64)])
                || frame.frame_pointer.is_some()
                    && matches!(i.operands.as_slice(), [base_mem!("rbp", _, 64)])),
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
                || (matches!(op.entry_offset, 8 | 16 | 24 | 32)
                    && equivalence::paired_home(frame, op.entry_offset, op.entry_offset + 8)
                    && arguments.iter().any(|a| a.entry_offset == op.entry_offset
                        && a.bytes == 8
                        && a.write
                        && !a.read
                        && !a.preserves_bytes
                        && a.source_rva < loc.rva))
                || frame.owns_local(
                    op.entry_offset,
                    op.entry_offset.checked_add(8).context("slot overflow")?
                )),
        "call slot outside locals or arguments"
    );
    Ok(op)
}

// A zero definition may dominate an unsigned divide through several
// direct blocks. Walk every incoming edge backwards, stopping only at
// a full EDX/RDX zero definition. Never assume a value at an entry.
fn inherited_zero_high(g: &cfg::Graph, block: &cfg::Block, n: usize) -> bool {
    use Operand::*;
    let div = &block.instructions[n].instruction;
    if div.mnemonic != "div"
        || !matches!(
            div.operands.as_slice(),
            [Register { bits: 32 | 64, .. } | Memory { bits: 32 | 64, .. }]
        )
        || g.exception.is_some()
        || !g.issues.is_empty()
        || g.edges()
            .any(|e| e.resolution == Resolution::Indirect && e.kind != EdgeKind::Call)
    {
        return false;
    }
    let mut incoming = BTreeMap::<_, Vec<_>>::new();
    for b in &g.blocks {
        for e in &b.edges {
            if e.resolution == Resolution::Block && e.kind != EdgeKind::Call {
                let Some(target) = e.target_rva.and_then(|x| u32::try_from(x).ok()) else {
                    return false;
                };
                incoming.entry(target).or_default().push(b);
            }
        }
    }
    let mut todo = vec![(block, n)];
    let mut seen = BTreeSet::new();
    let mut producer = false;
    'path: while let Some((b, stop)) = todo.pop() {
        for loc in b.instructions[..stop].iter().rev() {
            let i = &loc.instruction;
            if matches!(i.flow, Flow::Jump | Flow::Conditional) && i.mnemonic.starts_with("j") {
                continue;
            }
            if preserves_dividend(i, false) {
                continue;
            }
            if i.flow == Flow::Next
                && i.modifier.is_none()
                && matches!(
                    i.operands.first(),
                    Some(Register {
                        name: "edx" | "rdx",
                        ..
                    })
                )
                && match (i.mnemonic, i.operands.as_slice()) {
                    ("xor" | "sub", [a, b]) => a == b,
                    ("mov", [_, Immediate { raw: 0, .. }]) => true,
                    _ => false,
                }
            {
                producer = true;
                continue 'path;
            }
            return false;
        }
        if b.begin_rva == g.range.begin_rva {
            return false;
        }
        let Some(preds) = incoming.get(&b.begin_rva) else {
            return false;
        };
        for &p in preds {
            if seen.insert(p.begin_rva) {
                todo.push((p, p.instructions.len()))
            }
        }
    }
    producer
}
// The index solver has already checked the full hull. Pair only private
// scalar array accesses outside the call home area and the save slots.
// A variable store must stay a may-write, never a source of initialization.
// The ordinary provenance walk still checks the index and live spills.
fn opaque_private_array(frame: &Frame, i: &Decoded, access: &Access) -> bool {
    if i.flow != Flow::Next
        || i.modifier.is_some()
        || access.write
        || access.preserves_bytes
        || access.bytes == 0
        || access.entry_offset < 32 - frame.size()
        || access
            .entry_offset
            .checked_add(i32::from(access.bytes))
            .is_none_or(|end| end > frame.private_end())
    {
        return false;
    }
    let Some(Operand::Memory {
        base: Some("rsp" | "rbp"),
        index: Some(_),
        address_bits: 64,
        segment: None,
        bits,
        ..
    }) = slots::memory_operand(i)
    else {
        return false;
    };
    match (i.mnemonic, i.operands.as_slice()) {
        (
            "mov" | "movsxd" | "movzx" | "movsx",
            [Operand::Register { .. }, Operand::Memory { .. }],
        ) => access.read,
        ("cmp" | "test", [_, _]) => access.read,
        (
            "mov",
            [
                Operand::Memory { .. },
                Operand::Immediate { .. } | Operand::Register { .. },
            ],
        ) => matches!(bits, 8 | 16 | 32) && !access.read && access.bytes > bits / 8,
        _ => false,
    }
}

// Bounded stores into unsaved home bytes may also cross an opaque call.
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

#[derive(Debug)]
pub(super) struct UnknownIndex;
impl std::fmt::Display for UnknownIndex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("unverified indexed frame")
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct Retry {
    pub xmm: bool,
    pub scalar: bool,
    pub reloads: bool,
    pub arguments: bool,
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
            let scalar = indexed::scalar_read(i);
            if i.modifier.is_some()
                || !(scalar
                    || matches!(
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
                    )
                    || slots::caller_vector_move(i.mnemonic))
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
            let direct = bounds.range(g, loc.rva, relocated);
            let (lo, hi) =
                if relocated && direct.is_none_or(|(_, hi)| hi > u64::from(frame.usable())) {
                    let reload = bounds.reloaded(g, loc.rva);
                    if reload.is_none_or(|(_, hi)| hi > u64::from(frame.usable())) {
                        let early = bounds.early_iterations(g, loc.rva);
                        if early.is_none_or(|(_, hi)| hi > u64::from(frame.usable())) {
                            let previous = bounds
                                .local_iterations(g, loc.rva)
                                .or(early)
                                .or(reload)
                                .or(direct);
                            if previous.is_none_or(|(_, hi)| hi > u64::from(frame.usable())) {
                                bounds
                                    .guarded(compiler.image_analyzer(), g, loc.rva)
                                    .or(previous)?
                            } else {
                                previous?
                            }
                        } else {
                            early?
                        }
                    } else {
                        reload?
                    }
                } else {
                    direct?
                };
            // A negative displacement can still address private bytes.
            // The ordinary path must prove the full normalized interval.
            if scalar || (!relocated && rsp_offset < 0) {
                return indexed::private_span(frame, rsp_offset, bits, scale, (lo, hi));
            }
            // Only a single proven private address can initialize a slot.
            // A non-singleton is still handled below as a may-access.
            if let Some(shift) =
                indexed::private_singleton(frame, rsp_offset, bits, scale, (lo, hi))
            {
                return Some((shift, 0));
            }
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
            // Both verified frame bases are now relative to RSP. Check
            // the entire home interval against unwind saves. The event
            // keeps read obligations and never credits a home write.
            if end > u64::from(frame.usable()) {
                let first = rsp_offset.checked_sub(frame.size())?;
                let last = i32::try_from(end).ok()?.checked_sub(frame.size())?;
                if !relocated
                    || shift != 0
                    || !matches!(
                        i.mnemonic,
                        "mov" | "movzx" | "movsx" | "movsxd" | "cmp" | "test"
                    )
                    || !matches!(bits, 8 | 16 | 32 | 64)
                    || !equivalence::paired_home(frame, first, last)
                {
                    return None;
                }
            }
            Some((shift, u32::try_from(extra).ok()?))
        })
        .context(UnknownIndex)?;
    indexed::event(frame, &b.instructions[n], shift, extra)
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
pub(super) mod invariants;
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

// A merged pointer can select different locations on different paths.
// The normalized operand describes only the lowest address. Both the
// discovery walk and the caller-contract replay must charge the whole
// interval, including gaps, to the same read site.
fn choice_read(frame: &Frame, mut op: Access, extra: u16) -> Result<Access> {
    ensure!(
        op.read && !op.write && !op.preserves_bytes,
        "invalid choice read"
    );
    op.bytes = op
        .bytes
        .checked_add(extra)
        .context("choice extent overflow")?;
    let lo = op.entry_offset;
    let hi = lo
        .checked_add(i32::from(op.bytes))
        .context("choice offset overflow")?;
    ensure!(
        frame.owns_local(lo, hi) || equivalence::paired_home(frame, lo, hi),
        "unpaired choice access"
    );
    Ok(op)
}

pub(super) fn constant_update(i: &Decoded) -> bool {
    let [
        Operand::Memory {
            bits: width @ (8 | 16 | 32 | 64),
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
        && matches!(encoded_bits, 8 | 16 | 32)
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
    (
        terminal_site,
        check,
        pin,
        Retry {
            scalar,
            reloads,
            arguments,
            xmm,
        },
    ): (Option<u32>, ReadCheck<'_>, Option<&PinnedReturn>, Retry),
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
    // Share the same verified prefix between discovery and contract replay.
    let call_arguments = std::cell::OnceCell::new();
    let verified_call = |loc: &cfg::Located, argc: u8| {
        let args = call_arguments.get_or_init(|| {
            let entry = &g.blocks[0];
            homes::argument_events(entry, frame.body_start(entry))
        });
        checked_call_slot(frame, loc, argc, args)
    };
    let mut indirect_tails = BTreeSet::new();
    let scan = slot_proof
        && g.instructions()
            .any(|l| l.instruction.scan_width().is_some());
    let repeat = scan
        || slot_proof
            && g.instructions()
                .any(|l| l.instruction.repeat_width().is_some());
    if repeat {
        ensure!(
            g.exception.is_none() && repeat_frame(g, frame),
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
        && g.instructions().any(|l| {
            l.instruction.reads_processor_pair()
                || matches!(l.instruction.mnemonic, "wrmsr" | "read_cr8" | "write_cr8")
        });
    // The home-slot fast path can omit provenance entirely when there are
    // no incoming saves. A vector address through an ordinary GPR can still
    // alias a private save, including one reached through a copied RSP.
    // Force the full origin walk before accepting external vector memory.
    let vector_memory = slot_proof
        && g.instructions().any(|l| {
            let i = &l.instruction;
            i.mnemonic.starts_with('v')
                && slots::memory_operand(i).is_some()
                && frame.restore(i).is_none()
        });
    let barrier_leaf = slot_proof
        && frame.size() == 0
        && frame.prologue.is_empty()
        && g.exception.is_none()
        && g.edges().all(|e| e.resolution == Resolution::Block)
        && g.instructions().all(|loc| {
            let i = &loc.instruction;
            i.flow != Flow::Call
                && (slots::identity_barrier(i)
                    || i.operands.iter().all(|op| match op {
                        Operand::Register {
                            name: "rsp" | "esp" | "sp" | "spl",
                            ..
                        } => false,
                        Operand::Memory { base, index, .. } => ![base, index]
                            .into_iter()
                            .any(|r| matches!(r, Some("rsp" | "esp"))),
                        _ => true,
                    }))
        });
    // A SIB component or an exchange base can be a copy of RSP even
    // in a leaf without home saves. Require provenance for these forms.
    let mut check_origins = repeat
        || processor
        || vector_memory
        || (slot_proof && g.instructions().any(|l| extended_memory(&l.instruction)));
    let mut outgoing_stores = BTreeSet::new();
    let a = index.image_analyzer();
    let entry = g.range.begin_rva;
    let relocated = return_input.is_none();
    let mut pending_input = return_input.map(|v| v.site());
    let mut pending_pin = pin.map_or(&[][..], PinnedReturn::read_rvas);
    let mut blocks = BTreeMap::new();
    let mut breakpoints = BTreeSet::new();
    let mut active_exits = BTreeSet::new();
    let mut events = BTreeMap::new();
    let mut indexed = BTreeSet::new();
    let mut indexed_homes_only = true;
    let mut private_array = reloads && pin.is_none() && g.exception.is_none();
    let bounds = invariants::Bounds::new(reloads);
    let (probe, guard) = joined::fixed_setup(a, g, slot_proof);
    let shared = if probe.is_none() || guard.is_some() {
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
            // Delayed saves extend SizeOfProlog past live code. Start
            // checking accesses immediately after allocation in that case.
            let last = frame.prologue.last().context("empty probe frame")?;
            let setup_end = if slot_proof
                && matches!(last.op, Operation::Save { .. } | Operation::SaveXmm { .. })
            {
                frame
                    .prologue
                    .iter()
                    .find(|c| matches!(c.op, Operation::Allocate { .. }))
                    .context("missing probe allocation")?
            } else {
                last
            };
            let end = entry
                .checked_add(u32::from(setup_end.end_offset))
                .context("wrapped probe")?;
            ensure!(
                pc == entry
                    || guard.is_some_and(|s| pc == s.setup)
                    || pc == probe.subtract
                    || pc >= end,
                "split fixed probe"
            );
            b.instructions.partition_point(|l| l.rva < end)
        } else if let Some(split) = guard.filter(|s| pc == s.setup) {
            frame.prologue.len() + usize::from(split.captured)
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
                _ => return_prefix(frame, &code, slot_proof)?,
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
                            Some("rsp" | "rbp") => {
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
            check_origins |= homes::pushed_capture(&b.instructions[..start]).is_some();
            homes::argument_events(b, start)
        } else {
            Vec::new()
        };
        let saved_copy = repeat
            && frame.size() == 0
            && frame.saved.is_empty()
            && start == 0
            && end + 1 == code.len()
            && last.flow == Flow::Return
            && register_saved_copy(&code[..end]);
        for (n, loc) in b.instructions.iter().enumerate().take(end).skip(start) {
            if saved_copy {
                continue;
            }
            if pending_pin.first() == Some(&loc.rva) {
                // This exact load is certified separately from every local
                // and home byte. It cannot seed initialization or a spill.
                ensure!(
                    relocated && matches!(check, ReadCheck::Relocated(_)),
                    "unpaired return observation"
                );
                pending_pin = &pending_pin[1..];
                continue;
            }
            if pending_input == Some(loc.rva) {
                ensure!(
                    (pc == entry || matches!(check, ReadCheck::Relocated(_)))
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
                    dividend_prepared(&selected[..n], &loc.instruction)
                        || inherited_zero_high(g, b, n),
                    "unproven high half"
                );
            }
            if slot_proof && homes::zero_index_lea(frame, &b.instructions[start..=n]).is_some() {
                check_origins = true;
                continue;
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
                if pin.is_some()
                    && let Some(event) = return_pc::observers::constant_store(frame, b, n)
                {
                    accesses.push(event);
                    continue;
                }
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
                private_array &= opaque_private_array(frame, &loc.instruction, &event);
                accesses.push(event);
                continue;
            }
            if call_slots.contains(&loc.rva) {
                accesses.push(verified_call(loc, 16)?);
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
            if slot_proof
                && probe.is_none()
                && !repeat
                && !processor
                && g.exception.is_none()
                && let Some(stores) = homes::outgoing_capture(frame, g, &b.instructions[n..end])
            {
                check_origins = true;
                outgoing_stores.extend(stores);
                continue;
            }
            if barrier_leaf && let Some(op) = slots::leaf_barrier(g, b, f, loc) {
                accesses.push(op);
                continue;
            }
            if let Some(op) = access(frame, loc, 16, slot_proof)? {
                accesses.push(op);
            }
        }
        // Both instructions still passed the ordinary slot, register and
        // encoding checks. Only the origin walk may omit the dead RBP value.
        let start = if pc == entry
            && slot_proof
            && start == 2
            && frame.saved == [5]
            && frame.frame_pointer.is_none()
            && frame.allocation == 32
        {
            a.map()
                .lookup(entry)
                .and_then(|row| row.unwind.as_ref())
                .and_then(|u| homes::unused_aligned_rbp(g, u))
                .unwrap_or(start)
        } else {
            start
        };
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
                    .all(|b| b.instructions.iter().enumerate().all(|(pos, l)| (l
                        .instruction
                        .repeat_width()
                        .is_none()
                        && l.instruction.scan_width().is_none())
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
    ensure!(pending_pin.is_empty(), "missing pinned return input");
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
    let mut choice_spans = BTreeMap::new();
    let mut variable_spans = BTreeMap::new();
    let mut possible_reads = BTreeSet::new();
    let mut borrowed_inputs = 0u128;
    // These direct entry loads already require the full caller extent.
    // Collect before adding any normalized pointer views or inferred facts.
    let entry_dwords = events
        .get(&entry)
        .into_iter()
        .flatten()
        .filter(|op| {
            op.read
                && !op.write
                && !op.preserves_bytes
                && matches!(op.bytes, 4 | 8)
                && (40..=132).contains(&op.entry_offset)
                && op.entry_offset % 8 == 0
        })
        .fold(0u128, |m, op| m | arguments::bytes(op.entry_offset - 40, 4));
    let mut scratch_replay = false;
    let aliases = if homes::verify_guarded(frame, g, f, &events, &active_exits, guard)?
        || check_origins
    {
        let borrowed_mask = &mut borrowed_inputs;
        let aliases =
            match homes::resolve(a, frame, g, f, &bodies, Some((index, borrowed_mask, xmm)))
                .or_else(|original| {
                    // An incoming scalar can become a temporary buffer after its
                    // last use. Start empty and track only explicit store bytes.
                    if relocated
                        && slot_proof
                        && g.exception.is_none()
                        && probe.is_none()
                        && indexed.is_empty()
                        && terminal_site.is_none()
                        && tails.calls.is_empty()
                        && pin.is_none()
                        && paired_calls::closed_relocated(g, &indirect_tails, gs_cookie, scalar)
                    {
                        let extent = events
                            .iter()
                            .flat_map(|(&pc, ops)| ops.iter().map(move |op| (pc, op)))
                            .filter(|&(pc, op)| scalar_overwrite(g, frame, pc, op))
                            .fold(0, |m, (_, op)| {
                                m | arguments::bytes(op.entry_offset - 40, op.bytes)
                            });
                        if extent != 0
                            && let Ok(v) =
                                homes::resolve_scratch(index, frame, g, f, &bodies, extent)
                        {
                            scratch_replay = true;
                            return Ok(v);
                        }
                    }
                    if scalar
                        && matches!(check, ReadCheck::Relocated(_))
                        && relocated
                        && probe.is_none()
                        && indexed.is_empty()
                        && terminal_site.is_none()
                        && tails.calls.is_empty()
                        && g.blocks.iter().any(|b| {
                            b.edges.iter().any(|e| {
                                e.kind == EdgeKind::Taken
                                    && e.target_rva == Some(i64::from(b.begin_rva))
                            })
                        })
                        && paired_calls::closed_relocated(g, &indirect_tails, gs_cookie, scalar)
                        && let Ok(v) = homes::resolve_copies(
                            index,
                            frame,
                            g,
                            f,
                            &bodies,
                            (&mut variable_spans, &mut paired_calls),
                            linked,
                        )
                    {
                        return Ok(v);
                    }
                    Err(original)
                }) {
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
                    homes::compose(index, frame, g, f, &bodies, &original, slot_proof).or_else(
                        |e| {
                            if !matches!(check, ReadCheck::Relocated(_))
                                || !paired_calls::closed_relocated(
                                    g,
                                    &indirect_tails,
                                    gs_cookie,
                                    scalar,
                                )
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
                                    (linked, true, xmm),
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
                                (&mut paired_calls, &mut choice_spans),
                                (
                                    linked,
                                    homes::BarrierScope::Incoming(borrowed_mask),
                                    pin,
                                    entry_dwords,
                                    scalar,
                                ),
                            )
                        },
                    )?
                }
                // The probe is part of frame setup. No paired call
                // obligation can rely on its effects or precede completion
                // of the fixed allocation. Only retry pointer obligations:
                // decoder, nested probe and frame failures remain fatal.
                Err(original)
                    if matches!(check, ReadCheck::Relocated(_))
                        && relocated
                        && terminal_site.is_none()
                        && probe.is_some()
                        && indexed.is_empty()
                        && tails.calls.is_empty()
                        && (original.is::<homes::LiveSpill>()
                            || homes::probe_pointer_obligation(&original, frame))
                        && paired_calls::closed_relocated(g, &indirect_tails, gs_cookie, false) =>
                {
                    let mut calls = vec![];
                    let mut reads = BTreeMap::new();
                    match homes::resolve_opaque_relocated(
                        index,
                        frame,
                        g,
                        f,
                        &bodies,
                        (&mut calls, &mut reads),
                        (
                            linked,
                            if homes::probe_pointer_obligation(&original, frame) {
                                homes::BarrierScope::ProbePointers
                            } else {
                                homes::BarrierScope::General
                            },
                            pin,
                            entry_dwords,
                            scalar,
                        ),
                    ) {
                        Ok(views)
                            if reads.is_empty()
                                && !calls.is_empty()
                                && pin.is_none()
                                && g.exception.is_none()
                                && probe.is_some_and(|p| post_probe_calls(g, frame, p, &calls)) =>
                        {
                            paired_calls = calls;
                            views
                        }
                        Err(error) => {
                            return Err(match error.downcast::<MixedRead>() {
                                Ok(read) => original.context(read),
                                Err(_) => original,
                            });
                        }
                        _ => return Err(original),
                    }
                }
                Err(_)
                    if matches!(check, ReadCheck::Relocated(_))
                        && relocated
                        && terminal_site.is_none()
                        && probe.is_none()
                        && (if indexed.is_empty() {
                            !tails.calls.is_empty()
                        } else {
                            (indexed_homes_only || private_array) && tails.calls.is_empty()
                        })
                        && tails.calls.iter().all(|t| {
                            t.open_successors.is_empty()
                                && t.open_continuations.is_empty()
                                && t.open_dispatches.is_empty()
                        })
                        && paired_calls::closed_relocated(g, &indirect_tails, gs_cookie, false) =>
                {
                    homes::resolve_opaque_relocated(
                        index,
                        frame,
                        g,
                        f,
                        &bodies,
                        (&mut paired_calls, &mut choice_spans),
                        (
                            linked,
                            homes::BarrierScope::General,
                            pin,
                            entry_dwords,
                            scalar,
                        ),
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
                        (linked, false, xmm),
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
                    let mut op =
                        access(frame, view, 16, slot_proof)?.context("unclassified stack alias")?;
                    if let Some(&extra) = variable_spans.get(&loc.rva) {
                        ensure!(
                            op.bytes == 16 && !op.preserves_bytes && op.read != op.write,
                            "unexpected copy effect"
                        );
                        op.bytes = op.bytes.checked_add(extra).context("copy width overflow")?;
                        op.write = false;
                        if op.read {
                            choice_spans.insert(loc.rva, extra);
                            possible_reads.insert(loc.rva);
                        }
                    } else if let Some(&extra) = choice_spans.get(&loc.rva) {
                        ensure!(
                            op.read != op.write && !op.preserves_bytes,
                            "invalid choice access"
                        );
                        if op.write {
                            ensure!(extra != 0, "missing choice store extent");
                            op = indexed::event(frame, view, 0, u32::from(extra))?;
                            variable_spans.insert(loc.rva, extra);
                        } else {
                            possible_reads.insert(loc.rva);
                            op = choice_read(frame, op, extra)?;
                        }
                    }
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
    ensure!(
        outgoing_stores.iter().all(|pc| aliases.contains_key(pc)),
        "unclassified outgoing store"
    );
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
        } else if arguments {
            index.callers.fixed_constant_contract(entry, mask)
        } else {
            index.callers.fixed_contract(entry, mask)
        };
        // A switch can reveal additional direct callers only during frame
        // replay. Recheck every site against the live inputs, retaining the
        // original slot capacity even for bytes overwritten before any read.
        if scratch_replay
            && full.blocker == Some("unverified caller frame")
            && let Some(need) = incoming_reads(g, f, &events, tails.mask | borrowed_inputs)
            && need != mask
            && need & !mask == 0
            && let retry = index.callers.relocated_contract(index, entry, need)
            && retry.blocker.is_none()
            && retry.minimum_slots == full.minimum_slots
        {
            return retry;
        }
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
    // Relocated callers can have a proven allocation but incomplete
    // definite writes. Keep this witness local to incoming reads. It
    // cannot establish home slots, pointer effects or a tail contract.
    let mut replayed_inputs = false;
    if matches!(check, ReadCheck::Relocated(_))
        && borrowed_inputs == 0
        && tails.calls.is_empty()
        && tails.mask == 0
        && indexed.is_empty()
        && probe.is_none()
        && let Some(c) = &mut contract
        && let Some(sites) = c.pair_replayed_reads(
            mask,
            events.iter().flat_map(|(&pc, ops)| {
                ops.iter()
                    .filter(move |op| !scalar_overwrite(g, frame, pc, op))
            }),
        )
    {
        paired_args = sites;
        replayed_inputs = true;
    }
    let mut abi_indirect = false;
    if matches!(check, ReadCheck::Relocated(_))
        && contract.as_ref().is_some_and(|c| {
            c.blocker == Some("no independent direct caller")
                && c.callers.is_empty()
                && c.tail_callers.is_empty()
        })
        && (index.callers.address_taken(entry)
            || index.callers.stored_callback(entry)
            || index.recovered_call(entry, mask))
        && borrowed_inputs == 0
        && indexed.is_empty()
        && probe.is_none_or(|p| {
            index.callers.address_taken(entry)
                && tails.mask == 0
                && paired_calls.is_empty()
                && choice_spans.is_empty()
                && probed_inputs(g, frame, p, &events, mask)
        })
        && paired_calls::closed_relocated(g, &indirect_tails, gs_cookie, false)
    {
        if let Some(sites_in) = indirect_reads(g, frame, &events, f)
            && !sites_in.is_empty()
        {
            paired_args.extend(sites_in);
            if let Some(c) = &mut contract {
                c.blocker = None;
            }
            abi_indirect = true;
        }
    }
    if scalar
        && matches!(check, ReadCheck::Relocated(_))
        && let Some(c) = &mut contract
    {
        let _ = arguments::constant_arguments(a, c);
    }
    if arguments
        && slot_proof
        && mask != 0
        && contract.as_ref().is_some_and(|c| {
            matches!(
                c.blocker,
                Some(
                    "missing outgoing bytes"
                        | "unverified caller frame"
                        | "alternate incoming transfer"
                )
            )
        })
        && let Some(verified) = index.callers.combined_contract(index, entry, mask)
    {
        contract = Some(verified);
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
                        verified_call(&block.instructions[pos], argc)? == *op
                    } else if pin.is_some()
                        && let Some(event) = return_pc::observers::constant_store(frame, block, pos)
                    {
                        event == *op
                    } else if let Some(&extra) = variable_spans.get(&op.source_rva) {
                        let view = aliases
                            .get(&op.source_rva)
                            .context("missing variable access view")?;
                        indexed::event(frame, view, 0, u32::from(extra))? == *op
                    } else if let Some(&extra) = choice_spans.get(&op.source_rva) {
                        let view = aliases.get(&op.source_rva).context("missing choice view")?;
                        let low = access(frame, view, argc, slot_proof)?
                            .context("missing choice read")?;
                        choice_read(frame, low, extra)? == *op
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
    let zero_updates = if matches!(check, ReadCheck::Relocated(_))
        && events
            .values()
            .flatten()
            .any(|op| op.read && op.write && (8..40).contains(&op.entry_offset))
    {
        slots::zero_updates(g, f)
    } else {
        BTreeSet::new()
    };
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
                && (constant_update(&block.instructions[pos].instruction)
                    || zero_updates.contains(&op.source_rva))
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
    // Only the outer fixed trace checks locked updates. Never carry
    // callee read obligations through that relaxation. Local reads still
    // pass atomic_trace below, including the path-sensitive alias check.
    if scalar
        && g.instructions().any(|l| {
            l.instruction.modifier == Some("lock") && !slots::identity_barrier(&l.instruction)
        })
    {
        ensure!(
            paired_calls.iter().all(|read| read.opaque_barrier),
            "residual callee read across atomic update"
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
    // Only loads require a paired read witness. Variable stores have
    // already been widened and contribute no definite writes.
    sites.extend(possible_reads);
    if sites.is_empty() {
        return Ok((contract, vec![], vec![], paired_calls));
    }
    // Try actual initialization first. Use a separate event stream so a
    // failed summary can never supply facts to the identity proof.
    let mut augmented = events.clone();
    let mut proven_writes = vec![];
    if paired_args.is_empty()
        && choice_spans.is_empty()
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
        if !choice_spans.is_empty()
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
                    || abi_indirect
                    || (mask == 0
                        && reads.iter().any(|op| op.entry_offset >= 8)
                        && (index.callers.restored_home(entry)
                            // An exact callback field is independent entry
                            // evidence only. Keep every home read paired.
                            || (c0.blocker == Some("no independent direct caller")
                                && c0.tail_callers.is_empty()
                                && (index.callers.stored_callback(entry)
                                    || index.recovered_call(entry, 0)))))
                    || (mask == 0
                        && (c0.blocker == Some("no independent direct caller")
                            || (c0.blocker == Some("alternate incoming transfer")
                                && constant_updates.is_empty()
                                && index.callers.private_home_wrapper(entry)))
                        && g.exception.is_none()
                        && tails.calls.is_empty()
                        && (home_outputs::covers(a, g, f, frame, &reads, &constant_updates)
                            || home_outputs::paired_homes(
                                g,
                                f,
                                frame,
                                &reads,
                                &constant_updates,
                                &paired_calls,
                                a.imports(),
                            ))))
        };
    ensure!(
        reads.iter().all(|op| op.entry_offset < 0
            || ((linked || indirect_home)
                && (8..40).contains(&op.entry_offset)
                && (!op.write || constant_updates.contains(&op.source_rva)))
            || ((linked || abi_indirect || indirect_home || replayed_inputs)
                && (!op.write || abi_indirect)
                && op.entry_offset >= 40
                && paired_args.contains(&op.source_rva))),
        "uninitialized caller home slot"
    );
    Ok((contract, reads, proven_writes, paired_calls))
}

// MOV overwrites the addressed bytes without consuming them. Keep the
// store in the fixed footprint and require the full incoming extent.
// Only other reads can discharge the paired-byte obligation.
fn scalar_overwrite(g: &cfg::Graph, frame: &Frame, block: u32, op: &Access) -> bool {
    if !op.write || g.exception.is_some() {
        return false;
    }
    let Ok(n) = g.blocks.binary_search_by_key(&block, |b| b.begin_rva) else {
        return false;
    };
    let code = &g.blocks[n].instructions;
    let Ok(j) = code.binary_search_by_key(&op.source_rva, |i| i.rva) else {
        return false;
    };
    scalar_store(frame, &code[j].instruction, op)
}

fn scalar_store(frame: &Frame, i: &Decoded, op: &Access) -> bool {
    if !op.write
        || op.read
        || op.preserves_bytes
        || !matches!(op.bytes, 1 | 2 | 4)
        || op.entry_offset < 40
        || op.entry_offset > 136 - i32::from(op.bytes)
    {
        return false;
    }
    if i.flow != Flow::Next || i.mnemonic != "mov" || i.modifier.is_some() {
        return false;
    }
    let [base_mem!(base, d, width), src] = i.operands.as_slice() else {
        return false;
    };
    *width == op.bytes * 8
        && frame.entry_base(base).and_then(|x| x.checked_add(*d)) == Some(op.entry_offset)
        && (matches!(src, Operand::Immediate { .. })
            || matches!(src,Operand::Register{bits,..} if bits==width))
}

// Only exact, aligned, scalar accesses can reuse a callback input.
// A read-modify-write remains a paired read, including the flags.
fn paired_update(frame: &Frame, i: &Decoded, at: i32, read: bool) -> bool {
    let [mem, src] = i.operands.as_slice() else {
        return false;
    };
    let offset = match mem {
        base_mem!("rsp", d, 32) => d.checked_sub(frame.size()),
        base_mem!("rbp", d, 32) => frame.frame_pointer.and_then(|base| base.checked_add(*d)),
        _ => None,
    };
    (40..=132).contains(&at)
        && at % 8 == 0
        && offset == Some(at)
        && i.flow == Flow::Next
        && i.modifier.is_none()
        && matches!(
            (read, i.mnemonic, src),
            (false, "mov", Operand::Register { bits: 32, .. })
                | (true, "add", Operand::Immediate { .. })
        )
}

// A smaller MOV may reuse the low bytes of an incoming argument.
// Require the original, unindexed frame operand. The all-path check
// below still has to establish a prior full-width read of this slot.
fn narrow_update(frame: &Frame, i: &Decoded, op: &Access) -> bool {
    let [mem, Operand::Register { bits, .. }] = i.operands.as_slice() else {
        return false;
    };
    let offset = match mem {
        base_mem!("rsp", d, w) if w == bits => d.checked_sub(frame.size()),
        base_mem!("rbp", d, w) if w == bits => frame.frame_pointer.and_then(|b| b.checked_add(*d)),
        _ => None,
    };
    !op.read
        && op.write
        && !op.preserves_bytes
        && matches!(op.bytes, 1 | 2)
        && *bits == op.bytes * 8
        && (40..=128).contains(&op.entry_offset)
        && op.entry_offset % 8 == 0
        && offset == Some(op.entry_offset)
        && i.flow == Flow::Next
        && i.mnemonic == "mov"
        && i.modifier.is_none()
}

// Only the probe continuation may enter the allocation sequence. No
// backedge may bypass the checked size or repeat the subtraction.
fn post_probe_calls(
    g: &cfg::Graph,
    frame: &Frame,
    p: allocate::Probe,
    calls: &[PairedCallRead],
) -> bool {
    let Some(end) = probed_body_start(g, frame, p) else {
        return false;
    };
    calls
        .iter()
        .all(|c| c.opaque_barrier && c.callee_rva != 0 && c.call_rva >= end)
        && g.edges()
            .filter(|e| e.resolution == cfg::Resolution::Block)
            .all(|e| {
                e.target_rva.is_some_and(|to| {
                    to >= i64::from(end)
                        || (e.from_rva == p.call
                            && to == i64::from(p.subtract)
                            && e.kind == cfg::EdgeKind::Continuation)
                })
            })
}

fn probed_body_start(g: &cfg::Graph, frame: &Frame, probe: allocate::Probe) -> Option<u32> {
    let end = frame
        .prologue
        .last()
        .and_then(|c| g.range.begin_rva.checked_add(u32::from(c.end_offset)))?;
    if frame.allocation != probe.bytes
        || probe.bytes == 0
        || probe.call >= probe.subtract
        || probe.subtract >= end
        || !g
            .blocks
            .get(1)
            .is_some_and(|b| b.begin_rva == probe.subtract && b.end_rva >= end)
    {
        return None;
    }
    Some(end)
}

// A checked probe touches the new allocation below the caller. It does
// not supply any incoming bytes. Pair only explicit reads after setup,
// keeping the exact extent and the conditional ABI obligation.
fn probed_inputs(
    g: &cfg::Graph,
    frame: &Frame,
    probe: allocate::Probe,
    events: &BTreeMap<u32, Vec<Access>>,
    mask: u128,
) -> bool {
    let Some(end) = probed_body_start(g, frame, probe) else {
        return false;
    };
    let mut reads = 0;
    for op in events.values().flatten().filter(|op| op.entry_offset >= 40) {
        if !op.read
            || op.write
            || op.preserves_bytes
            || op.source_rva < end
            || !matches!(op.bytes, 1 | 2 | 4 | 8)
            || op.entry_offset > 136 - i32::from(op.bytes)
        {
            return false;
        }
        reads |= arguments::bytes(op.entry_offset - 40, op.bytes);
    }
    reads != 0 && reads == mask
}

// Keep the full extent obligation even when a loop updates an incoming
// argument. A dword update normally requires an earlier matching read.
// For a countdown, the ADD itself pairs the incoming read and write.
// A higher aligned argument must already have been read on every path,
// proving the extent without claiming the counter is initialized.
// Wider stores still require the straight-line witness.
fn indirect_reads(
    g: &cfg::Graph,
    frame: &Frame,
    events: &BTreeMap<u32, Vec<Access>>,
    f: &Function,
) -> Option<BTreeSet<u32>> {
    let mut updates = BTreeMap::new();
    let mut sites = BTreeSet::new();
    let mut counters = BTreeSet::new();
    for (&pc, ops) in events {
        let mut reads = BTreeMap::new();
        for op in ops.iter().filter(|op| op.entry_offset >= 40) {
            let start = op.entry_offset;
            if op.preserves_bytes || op.bytes == 0 || start.checked_add(op.bytes.into())? > 136 {
                return None;
            }
            if op.read && !op.write {
                sites.insert(op.source_rva);
                reads.insert((start, op.bytes), op.source_rva);
                continue;
            }
            if op.write && matches!(op.bytes, 1 | 2 | 4) && start % 8 == 0 && g.exception.is_none()
            {
                let b = &g.blocks[g.blocks.binary_search_by_key(&pc, |b| b.begin_rva).ok()?];
                let i = &b.instructions[b
                    .instructions
                    .binary_search_by_key(&op.source_rva, |l| l.rva)
                    .ok()?]
                .instruction;
                if narrow_update(frame, i, op) {
                    updates.insert(op.source_rva, arguments::bytes(start - 40, op.bytes));
                    continue;
                }
                if op.bytes == 4 && paired_update(frame, i, start, op.read) {
                    updates.insert(op.source_rva, arguments::bytes(start - 40, 4));
                    if op.read
                        && matches!(
                            i.operands.last(),
                            Some(Operand::Immediate {
                                raw: 255,
                                encoded_bits: 8,
                                sign_extended: true
                            })
                        )
                        && let [.., decrement, branch] = b.instructions.as_slice()
                        && decrement.rva == op.source_rva
                        && branch.instruction.flow == Flow::Conditional
                        && matches!(branch.instruction.mnemonic, "jne" | "jnz")
                        && branch
                            .instruction
                            .direct_target()
                            .is_some_and(|to| to < i64::from(op.source_rva))
                    {
                        counters.insert(op.source_rva);
                    }
                    if op.read {
                        sites.insert(op.source_rva);
                    }
                    continue;
                }
            }
            if op.read
                || !op.write
                || !matches!(op.bytes, 4 | 8)
                || start % 8 != 0
                || g.exception.is_some()
            {
                return None;
            }
            let prior = reads.remove(&(start, op.bytes))?;
            let block = g.blocks.iter().find(|b| b.begin_rva == pc)?;
            let at = |rva| {
                block
                    .instructions
                    .binary_search_by_key(&rva, |l| l.rva)
                    .ok()
            };
            let (lo, hi) = (at(prior)?, at(op.source_rva)?);
            let code = block.instructions.get(lo..=hi)?;
            let load = &code.first()?.instruction;
            let store = &code.last()?.instruction;
            let disp = start.checked_add(frame.size())?;
            if load.mnemonic != "mov"
                || store.mnemonic != "mov"
                || load.modifier.is_some()
                || store.modifier.is_some()
                || !matches!(load.operands.as_slice(), [Operand::Register {..}, base_mem!("rsp", d, bits)] if *d == disp && *bits == op.bytes * 8)
                || !matches!(store.operands.as_slice(), [base_mem!("rsp", d, bits), Operand::Register {..}] if *d == disp && *bits == op.bytes * 8)
                || !code.iter().all(|l| l.instruction.flow == Flow::Next)
            {
                return None;
            }
        }
    }
    if !updates.is_empty() {
        let mut flow = Worklist::new(g.range.begin_rva, (0u128, 0u128), |old, new| {
            let before = *old;
            old.0 &= new.0;
            old.1 &= new.1;
            *old != before
        });
        let mut budget = cfg::MAX_INSTRUCTIONS * 8;
        while let Some(pc) = flow.pop() {
            let (mut read, mut full) = flow.state(pc);
            let ops = events.get(&pc)?;
            budget = budget.checked_sub(1 + ops.len())?;
            for op in ops {
                if let Some(mask) = updates.get(&op.source_rva)
                    && mask & !(if op.bytes < 4 { full } else { read }) != 0
                    && !(counters.contains(&op.source_rva)
                        && read.leading_zeros() < mask.leading_zeros())
                {
                    return None;
                }
                if op.read
                    && !op.write
                    && op.entry_offset >= 40
                    && op.entry_offset % 8 == 0
                    && matches!(op.bytes, 4 | 8)
                {
                    if op.bytes == 4 {
                        read |= arguments::bytes(op.entry_offset - 40, 4);
                    }
                    full |= arguments::bytes(op.entry_offset - 40, op.bytes);
                }
            }
            for edge in f.blocks.get(&pc)?.exit.edges(None) {
                flow.send(edge.rva, &(read, full));
            }
        }
        if flow.len() != events.len() || !events.keys().all(|pc| flow.reached(*pc)) {
            return None;
        }
    }
    Some(sites)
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
