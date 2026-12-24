//! Fixed-layout Win64 saves in the incoming shadow space. SAVE_NONVOL
//! describes a store relative to the completed frame, not a push.
use super::*;

#[path = "homes_calls.rs"]
mod calls;
pub(super) fn missing_read(e: &anyhow::Error) -> bool {
    e.is::<calls::ReadObligation>()
}
pub(super) use calls::{ObjectCache, ReadOnlyCache};
#[path = "homes_delayed.rs"]
mod delayed;
pub(super) use delayed::{decode_split, split_region};
#[path = "homes_origins.rs"]
mod origins;
use Operand::{Memory, Register};
pub(super) use origins::{compose, resolve, resolve_opaque_relocated, resolve_paired};

fn capture(i: &Decoded) -> Option<&'static str> {
    if i.mnemonic == "mov"
        && i.modifier.is_none()
        && let [
            Register {
                name: name @ ("rax" | "r11"),
                bits: 64,
            },
            Register {
                name: "rsp",
                bits: 64,
            },
        ] = i.operands.as_slice()
    {
        return Some(name);
    }
    None
}

// Volatile argument stores have no unwind operation. Record only the
// bytes actually written to that argument's own home slot.
pub(super) fn argument(l: &cfg::Located, alias: Option<&str>) -> Option<Access> {
    let i = &l.instruction;
    if i.mnemonic != "mov" || i.modifier.is_some() {
        return None;
    }
    let [
        base_mem!(base, displacement, bits),
        src @ Register { bits: width, .. },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    if bits != width
        || !matches!(*bits, 8 | 16 | 32 | 64)
        || (*base != "rsp" && Some(*base) != alias)
    {
        return None;
    }
    let entry_offset = match reg_num(*src)? {
        1 => 8,
        2 => 16,
        8 => 24,
        9 => 32,
        _ => return None,
    };
    (*displacement == entry_offset).then_some(Access {
        source_rva: l.rva,
        entry_offset,
        bytes: bits / 8,
        read: false,
        write: true,
        preserves_bytes: false,
    })
}

/// Positional scalar arguments may be homed before a stack probe.
/// Do not propagate any value from the XMM register as a GPR alias.
pub(super) fn scalar_home(l: &cfg::Located) -> Option<i32> {
    let i = &l.instruction;
    let [
        base_mem!("rsp", displacement, bits),
        Register { name, bits: 128 },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    (i.modifier.is_none()
        && matches!((i.mnemonic, *bits), ("movss", 32) | ("movsd", 64))
        && matches!(
            (*name, *displacement),
            ("xmm0", 8) | ("xmm1", 16) | ("xmm2", 24) | ("xmm3", 32)
        ))
    .then_some(*displacement)
}

pub(super) fn captures_entry(g: &cfg::Graph) -> bool {
    g.instructions()
        .next()
        .is_some_and(|l| capture(&l.instruction).is_some())
}

pub(super) fn starts_with_argument(g: &cfg::Graph) -> bool {
    g.instructions()
        .next()
        .is_some_and(|l| argument(l, None).is_some() || capture(&l.instruction).is_some())
}

pub(super) fn argument_events(b: &cfg::Block, start: usize) -> Vec<Access> {
    let alias = capture(&b.instructions[0].instruction);
    b.instructions
        .iter()
        .take(start)
        .filter_map(|l| argument(l, alias))
        .collect()
}

// A working RBP is an address calculation, never an implicit grant of
// stack ownership. Compilers bias it above entry RSP for short negative
// displacements. Require representable coordinates in both bases and
// leave each access subject to the usual slot and argument bounds.
fn working_base(bias: i32, size: u64) -> bool {
    i32::try_from(size)
        .ok()
        .and_then(|n| bias.checked_add(n))
        .is_some_and(|offset| offset >= 0)
}

pub(super) fn copies_stack_base(i: &Decoded) -> bool {
    i.mnemonic == "mov"
        && i.modifier.is_none()
        && matches!(
            i.operands.as_slice(),
            [
                Register {
                    name: "rbp",
                    bits: 64
                },
                Register {
                    name: "rsp",
                    bits: 64
                }
            ]
        )
}

fn entry_capture(prefix: &[cfg::Located]) -> Option<&'static str> {
    let first = prefix.iter().find(|l| argument(l, None).is_none())?;
    capture(&first.instruction)
}

// SizeOfProlog may include initialization after the last unwind operation.
// Keep that code in the verified body. The emitted range still references
// the original record, including its full prologue length.
pub(super) fn physical_setup(g: &cfg::Graph, u: &UnwindInfo) -> Option<UnwindInfo> {
    let last = u.codes.first()?;
    let Operation::Allocate { bytes } = last.op else {
        return None;
    };
    if u.version != 1
        || u.handler_rva.is_some()
        || u.chain.is_some()
        || u.frame_register.is_some()
        || last.end_offset == 0
        || last.end_offset >= u.prologue_size
        || !u.codes[1..]
            .iter()
            .all(|c| matches!(c.op, Operation::Push { .. }))
    {
        return None;
    }
    let first = g.blocks.first()?;
    let begin = g.range.begin_rva.checked_add(last.end_offset.into())?;
    let end = g.range.begin_rva.checked_add(u.prologue_size.into())?;
    if first.begin_rva != g.range.begin_rva || first.end_rva < end {
        return None;
    }
    let saved_rbp = u
        .codes
        .iter()
        .any(|c| matches!(c.op, Operation::Push { register: 5 }));
    let mut next = begin;
    for l in first
        .instructions
        .iter()
        .filter(|l| (begin..end).contains(&l.rva))
    {
        if l.rva != next || !initialization(&l.instruction, bytes, saved_rbp) {
            return None;
        }
        next = next.checked_add(l.instruction.len.into())?;
    }
    if next != end {
        return None;
    }
    let mut setup = u.clone();
    setup.prologue_size = last.end_offset;
    Some(setup)
}

fn initialization(i: &Decoded, allocation: u32, saved_rbp: bool) -> bool {
    if i.flow != Flow::Next || i.modifier.is_some() {
        return false;
    }
    match (i.mnemonic, i.operands.as_slice()) {
        (
            "mov",
            [
                Register {
                    name: "rax",
                    bits: 64,
                },
                base_mem!("rip", _, 64),
            ],
        ) => true,
        (
            "mov",
            [
                base_mem!("rsp", disp, 64),
                Register {
                    name: "rax",
                    bits: 64,
                },
            ],
        ) => u32::try_from(*disp)
            .ok()
            .and_then(|n| n.checked_add(8))
            .is_some_and(|end| end <= allocation),
        (
            "lea",
            [
                Register {
                    name: "rbp",
                    bits: 64,
                },
                base_mem!("rcx" | "rdx" | "r8" | "r9", _, _),
            ],
        ) => saved_rbp,
        _ => false,
    }
}

pub(super) fn relocated_frame(
    layout: &structural::StructuralIr<'_>,
    u: &UnwindInfo,
) -> Option<Frame> {
    let g = layout.graph();
    if let Some(split) = frame::EntrySplit::relocated(g, u) {
        let frame = decode(g, u, None, true).ok()?;
        frame.check_fixed_record(u, None).ok()?;
        frame.release_paths(g, Some(split))?;
        return Some(frame);
    }
    relocated_setup(g, u).or_else(|| {
        if u.version != 1
            || u.handler_rva.is_some()
            || u.chain.is_some()
            || u.frame_register.is_some()
            || !matches!(
                u.codes.first()?.op,
                Operation::SaveXmm { .. } | Operation::Save { .. }
            )
        {
            return None;
        }
        layout.relocation_tables().ok()?;
        delayed::split_frame(g, u, delayed::Split::Relocated).ok()
    })
}

fn protected_after_setup(ranges: &[cfg::ProtectedRange], prefix: u8, unwind: bool) -> bool {
    let end = u32::from(prefix);
    end > 0
        && !ranges.is_empty()
        && ranges.iter().all(|r| {
            r.start_offset >= end
                && r.start_offset < r.end_offset
                && r.landing_offset.map_or(unwind, |pc| pc >= end)
        })
}

pub(super) fn dispatch_setup(
    layout: &structural::StructuralIr<'_>,
    u: &UnwindInfo,
    table: &cfg::ExceptionTable,
) -> Option<Frame> {
    let g = layout.graph();
    let h = g.exception.as_ref()?.handler.as_ref()?;
    if u.version != 1
        || !(u.exception_handler || u.termination_handler)
        || u.chain.is_some()
        || u.frame_register.is_some()
        || u.handler_rva != Some(h.target_rva)
        || !table.matches_c_handler(h)
        || h.owner_rva != g.range.begin_rva
        || !protected_after_setup(&table.ranges, u.prologue_size, u.termination_handler)
        || !u
            .codes
            .iter()
            .any(|c| matches!(c.op, Operation::Save { .. }))
        || !layout.open_tables.is_empty()
        || layout.terminal_site().is_some()
        || g.blocks.first()?.end_rva < g.range.begin_rva.checked_add(u.prologue_size.into())?
    {
        return None;
    }
    linear(g, u, u.handler_rva).ok().or_else(|| {
        let mut physical = u.clone();
        physical.exception_handler = false;
        physical.termination_handler = false;
        physical.handler_rva = None;
        relocated_setup(g, &physical)
    })
}

fn relocated_setup(g: &cfg::Graph, u: &UnwindInfo) -> Option<Frame> {
    relocated_rbp(g, u).or_else(|| {
        let b = g.blocks.first()?;
        let alias = entry_capture(&b.instructions)?;
        let end = b.begin_rva.checked_add(u.prologue_size.into())?;
        let alloc = u.codes.iter().find(|c| matches!(c.op, Operation::Allocate { .. }))?;
        let first = b.begin_rva.checked_add(alloc.end_offset.into())?;
        let mut prefix = b.instructions.iter().take_while(|l| l.rva < first)
            .skip_while(|l| argument(l, None).is_some());
        if u.version != 1 || u.handler_rva.is_some() || end > b.end_rva
            || capture(&prefix.next()?.instruction) != Some(alias)
            || prefix.next()?.instruction.mnemonic != "sub" || prefix.next().is_some()
            || !b.instructions.iter().take_while(|l| l.rva < end).any(|l|
                matches!(l.instruction.operands.as_slice(), [base_mem!(base, _, 64), _] if *base == alias))
        {
            return None;
        }
        delayed::split_frame(g, u, delayed::Split::Captured(alias)).ok()
    })
}

// No UWOP_SET_FPREG. Treat the copy as a working base only after
// matching the complete physical setup against the RSP unwind record.
pub(super) fn relocated_rbp(g: &cfg::Graph, u: &UnwindInfo) -> Option<Frame> {
    if u.frame_register.is_some()
        || u.handler_rva.is_some()
        || !g
            .instructions()
            .take_while(|l| l.rva - g.range.begin_rva < u32::from(u.prologue_size))
            .any(|l| copies_stack_base(&l.instruction))
    {
        return None;
    }
    linear(g, u, None)
        .ok()
        .filter(|f| f.frame_pointer.is_some())
}

// Volatile home writes have no unwind slots. Keep them in the instruction
// and memory traces while measuring every unwind offset from the true entry.
pub(super) fn argument_prefix(g: &cfg::Graph, u: &UnwindInfo, probe: Option<u32>) -> Result<Frame> {
    let b = g.blocks.first().context("missing prologue")?;
    let entry = g.range.begin_rva;
    let stop = entry
        .checked_add(u.prologue_size.into())
        .context("frame end overflow")?;
    let limit = if probe.is_some() {
        g.blocks
            .get(1)
            .context("missing probe continuation")?
            .end_rva
    } else {
        b.end_rva
    };
    ensure!(
        b.begin_rva == entry && limit >= stop,
        "split argument home prologue"
    );
    let mut slots = BTreeSet::new();
    let mut bytes = 0u8;
    let mut stream = Vec::new();
    let mut working = None;
    let mut offset = 0u8;
    let mut positions = BTreeMap::new();
    let mut pushes = 0i32;
    let mut pushed_rbp = false;
    for loc in g.instructions().take_while(|l| l.rva < stop) {
        let i = &loc.instruction;
        ensure!(
            i.modifier.is_none() && loc.rva + u32::from(i.len) <= stop,
            "invalid home instruction"
        );
        if stream.is_empty()
            && let Some(slot) = argument(loc, None)
                .map(|a| a.entry_offset)
                .or_else(|| scalar_home(loc))
        {
            ensure!(slots.insert(slot), "duplicate argument home");
            bytes = bytes
                .checked_add(i.len)
                .context("argument prefix overflow")?;
            continue;
        }
        // RBP can be an ordinary local base established *before* allocation.
        // It contributes no unwind code when there is no frame register.
        if u.frame_register.is_none()
            && i.mnemonic == "lea"
            && let [
                Register {
                    name: "rbp",
                    bits: 64,
                },
                base_mem!("rsp", displacement, _),
            ] = i.operands.as_slice()
        {
            ensure!(
                pushed_rbp && working.is_none() && stream.len() == pushes as usize,
                "invalid working RBP"
            );
            let bias = displacement
                .checked_sub(pushes * 8)
                .context("RBP bias overflow")?;
            ensure!(working_base(bias, u.stack_bytes), "RBP outside frame");
            working = Some(bias);
            continue;
        }
        if i.mnemonic == "push" {
            ensure!(working.is_none(), "push after working RBP");
            pushes += 1;
            pushed_rbp |= matches!(
                i.operands.as_slice(),
                [Register {
                    name: "rbp",
                    bits: 64
                }]
            );
        }
        stream.push(i);
        offset = offset.checked_add(i.len).context("frame prefix overflow")?;
        positions.insert(offset, u8::try_from(loc.rva - entry + u32::from(i.len))?);
    }
    ensure!(
        (bytes > 0 || (probe.is_some() && working.is_some())) && bytes < u.prologue_size,
        "invalid home prefix"
    );
    let mut frame = Frame::decode_frame(stream.into_iter(), u.codes.len(), probe)?;
    for c in &mut frame.prologue {
        c.end_offset = *positions
            .get(&c.end_offset)
            .context("missing frame position")?;
    }
    if let Some(bias) = working {
        ensure!(frame.frame_pointer.is_none(), "duplicate RBP");
        frame.frame_pointer = Some(bias);
    }
    Ok(frame)
}

/// Cross-call footprint proof. Only skip physical stack operations,
/// incoming homes and saves whose exact offsets match the unwind record.
/// Outgoing aliases are discarded unless explicitly established in the body.
/// Validate the setup once for both incoming and outgoing contracts.
/// Split frames start observable execution immediately after allocation.
pub(super) fn call_frame(
    g: &cfg::Graph,
    u: &UnwindInfo,
    handler: Option<u32>,
    verified_dispatch: bool,
) -> Result<(Frame, u32)> {
    let first = g.blocks.first().context("empty boundary")?;
    let root = g.range.begin_rva;
    ensure!(first.begin_rva == root, "invalid boundary");
    if let Ok(f) = Frame::checked_prefix(first.instructions.iter(), u, handler)
        .or_else(|_| linear(g, u, handler))
    {
        return Ok((
            f,
            root.checked_add(u.prologue_size.into())
                .context("boundary overflow")?,
        ));
    }
    let mut physical = u.clone();
    physical.handler_rva = None;
    physical.exception_handler = false;
    physical.termination_handler = false;
    let f = delayed::split_frame(
        g,
        &physical,
        if verified_dispatch {
            delayed::Split::VerifiedCaller
        } else {
            delayed::Split::Ordinary
        },
    )?;
    // The delayed decoder requires a contiguous prefix and rejects
    // body gaps unless dispatch evidence covers them. Reuse the same
    // physical proof on a fully visited graph, including working RBP.
    ensure!(
        verified_dispatch || g.unvisited.is_empty(),
        "unverified body gaps"
    );
    ensure!(u.version == 1, "requires fixed layout for unwind version 2");
    f.check_fixed_record(u, handler)?;
    let alloc = f
        .prologue
        .iter()
        .find(|c| matches!(c.op, Operation::Allocate { .. }))
        .context("missing allocation")?;
    let start = root
        .checked_add(alloc.end_offset.into())
        .context("boundary overflow")?;
    ensure!(first.end_rva >= start, "split allocation prefix");
    let prefix = &first.instructions[..first.instructions.partition_point(|l| l.rva < start)];
    check_setup_prefix(&f, u, root, prefix)?;
    Ok((f, start))
}

/// One straight-line interpretation of physical setup. SAVE_NONVOL may
/// take effect later than its store. Decode against the completed depth,
/// then bind the original handler, offsets and unwind order. A consumer
/// may skip only the setup prefix, never interleaved body instructions.
pub(super) fn linear(g: &cfg::Graph, u: &UnwindInfo, handler: Option<u32>) -> Result<Frame> {
    ensure!(u.version == 1, "split boundary prologue");
    linear_setup(g, u, handler)
}

pub(super) fn v2_caller(layout: &structural::StructuralIr<'_>, u: &UnwindInfo) -> Result<Frame> {
    ensure!(
        u.version == 2 && !u.epilogues.is_empty(),
        "missing v2 epilogues"
    );
    layout.relocation_tables()?;
    linear_setup(layout.graph(), u, u.handler_rva)
}

fn linear_setup(g: &cfg::Graph, u: &UnwindInfo, handler: Option<u32>) -> Result<Frame> {
    let b = g.blocks.first().context("empty boundary")?;
    let root = g.range.begin_rva;
    let end = root
        .checked_add(u.prologue_size.into())
        .context("boundary overflow")?;
    ensure!(
        b.begin_rva == root
            && end <= b.end_rva
            && u.handler_rva == handler
            && u.chain.is_none()
            // A recursive CALL starts a fresh frame. A branch back into
            // setup, or even a call to its interior, is not equivalent.
            && g.edges().all(|e| e.resolution != cfg::Resolution::Block
                || (e.kind == cfg::EdgeKind::Call && e.target_rva == Some(i64::from(root)))
                || !e
                    .target_rva
                    .is_some_and(|t| (i64::from(root)..i64::from(end)).contains(&t))),
        "split boundary prologue"
    );
    let mut physical = u.clone();
    physical.handler_rva = None;
    physical.exception_handler = false;
    physical.termination_handler = false;
    let frame =
        decode(g, &physical, None, false).or_else(|_| argument_prefix(g, &physical, None))?;
    frame.check_fixed_record(u, handler)?;
    let prefix = &b.instructions[..b.instructions.partition_point(|l| l.rva < end)];
    ensure!(frame.body_start(b) == prefix.len(), "interleaved setup");
    check_setup_prefix(&frame, u, root, prefix)?;
    Ok(frame)
}

// Both prefix decoders have already matched each physical store to
// the unwind record. Only skip instructions that belong to setup.
fn check_setup_prefix(
    frame: &Frame,
    u: &UnwindInfo,
    root: u32,
    prefix: &[cfg::Located],
) -> Result<()> {
    let alias = prefix.first().and_then(|l| capture(&l.instruction));
    for l in prefix {
        let i = &l.instruction;
        let at = l.rva - root + u32::from(i.len);
        // A tied unwind offset cannot identify the earlier store. Its
        // register, slot, depth and ordering have already passed decode.
        let save = matches!(i.operands.as_slice(), [base_mem!(_, _, 64),src]
            if i.mnemonic=="mov" && reg_num(*src).is_some_and(|r|frame.home_slot(r).is_some()));
        let working_base = frame.frame_pointer.is_some()
            && u.frame_register.is_none()
            && matches!(i.mnemonic, "mov" | "lea")
            && matches!(
                i.operands.first(),
                Some(Register {
                    name: "rbp",
                    bits: 64
                })
            );
        ensure!(
            i.flow == Flow::Next
                && i.modifier.is_none()
                && (save
                    || working_base
                    || (l.rva == root && alias.is_some())
                    || argument(l, alias).is_some()
                    || frame.prologue.iter().any(|c| u32::from(c.end_offset) == at
                        && !matches!(c.op, Operation::Save { .. }))),
            "unmodeled boundary operation"
        );
    }
    Ok(())
}

pub(super) fn decode(
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
    region: bool,
) -> Result<Frame> {
    decode_setup(g, u, probe, region, None)
}

pub(super) fn cleanup_setup(
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
    slot: u32,
) -> Result<Frame> {
    let frame = decode_setup(g, u, probe, true, Some(slot))?;
    ensure!(frame.cookie_slot_available(slot), "overlapping FH3 state");
    Ok(frame)
}

pub(super) fn cleanup_state(i: &Decoded, frame: &Frame, slot: u32, alias: Option<&str>) -> bool {
    let [
        base_mem!(base, disp, 64),
        Operand::Immediate {
            raw: 0xffff_fffe,
            encoded_bits: 32,
            sign_extended: true,
        },
    ] = i.operands.as_slice()
    else {
        return false;
    };
    let bias = match *base {
        "rsp" => 0,
        name if Some(name) == alias => frame.size(),
        "rbp" => match frame.frame_pointer {
            Some(off) => off + frame.size(),
            None => return false,
        },
        _ => return false,
    };
    i.mnemonic == "mov"
        && i.modifier.is_none()
        && i64::from(bias) + i64::from(*disp) == i64::from(slot)
}

fn decode_setup(
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
    region: bool,
    mut cleanup: Option<u32>,
) -> Result<Frame> {
    ensure!(
        u.frame_register.is_none()
            && u.chain.is_none()
            && u.handler_rva.is_none()
            && u.prologue_size > 0
            && u.stack_bytes
                <= if probe.is_some() {
                    i32::MAX as u64 - 128
                } else {
                    4096 + 64
                },
        "unsupported home save frame"
    );
    let b = g.blocks.first().context("empty frame")?;
    let end = g
        .range
        .begin_rva
        .checked_add(u.prologue_size.into())
        .context("frame overflow")?;
    let split = if region && probe.is_none() && b.end_rva < end {
        super::frame::EntrySplit::prove(g, u)
    } else {
        None
    };
    let setup = split.map_or(b.begin_rva, |s| s.setup);
    let limit = if let Some(p) = probe {
        let second = g.blocks.get(1).context("missing home probe continuation")?;
        ensure!(
            p.subtract == second.begin_rva
                && p.subtract == b.end_rva
                && p.subtract < end
                && b.instructions.last().is_some_and(|l| l.rva == p.call),
            "invalid home probe boundary"
        );
        second.end_rva
    } else if split.is_some() {
        g.blocks[1].end_rva
    } else {
        b.end_rva
    };
    ensure!(
        b.begin_rva == g.range.begin_rva && limit >= end,
        "split home save prologue"
    );
    let mut frame = Frame {
        saved: vec![],
        allocation: 0,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut alias = None;
    let mut stores = BTreeMap::new();
    let mut occupied = BTreeSet::new();
    let mut depth = 0i32;
    let mut loaded = false;
    let mut called = false;
    for loc in g
        .instructions()
        .skip_while(|l| l.rva < setup)
        .take_while(|l| l.rva < end)
    {
        let i = &loc.instruction;
        let at = loc.rva + u32::from(i.len);
        ensure!(
            i.modifier.is_none() && at <= end,
            "invalid home save boundary"
        );
        // The verified helper leaves RAX intact. Its argument and the
        // unique continuation must agree with the allocation metadata.
        if let Some(p) = probe {
            if loc.rva == p.call {
                ensure!(
                    loaded && !called && i.flow == Flow::Call,
                    "invalid home probe call"
                );
                called = true;
                continue;
            }
            if matches!(i.operands.as_slice(), [Register{name:"eax",bits:32}, Operand::Immediate{raw,..}] if *raw==u64::from(p.bytes))
                && i.mnemonic == "mov"
            {
                ensure!(!loaded && at == p.call, "ambiguous home probe size");
                loaded = true;
                alias = None;
                continue;
            }
        }
        if (loc.rva == b.begin_rva || (region && depth == 0 && alias.is_none()))
            && let Some(name) = capture(i)
        {
            alias = Some(name);
            continue;
        }
        // XMM0..3 can initialize their own positional home on Win64.
        // This is only a footprint check in exact region emission.
        if region
            && depth == 0
            && let [
                base_mem!(base, displacement, bits),
                Register { name, bits: 128 },
            ] = i.operands.as_slice()
            && matches!((i.mnemonic, *bits), ("movss", 32) | ("movsd", 64))
            && (*base == "rsp" || Some(*base) == alias)
        {
            ensure!(
                matches!(
                    (*name, *displacement),
                    ("xmm0", 8) | ("xmm1", 16) | ("xmm2", 24) | ("xmm3", 32)
                ) && occupied.insert(*displacement),
                "invalid scalar argument home"
            );
            continue;
        }
        if depth == 0
            && let Some(arg) = argument(loc, alias)
        {
            ensure!(occupied.insert(arg.entry_offset), "duplicate argument home");
            continue;
        }
        // Some prologues use RBP as a fixed base without UWOP_SET_FPREG.
        // Only accept an already pushed RBP. The unwind base stays RSP.
        if let [
            Register {
                name: "rbp",
                bits: 64,
            },
            src,
        ] = i.operands.as_slice()
        {
            let bias = match (i.mnemonic, src) {
                (
                    "mov",
                    Register {
                        name: "rsp",
                        bits: 64,
                    },
                ) => -depth,
                ("lea", base_mem!(base, displacement, _)) => {
                    let origin = if *base == "rsp" {
                        -depth
                    } else {
                        ensure!(Some(*base) == alias, "unknown RBP base");
                        0
                    };
                    origin
                        .checked_add(*displacement)
                        .context("RBP displacement overflow")?
                }
                _ => bail!("unsupported RBP definition"),
            };
            ensure!(
                frame.saved.contains(&5)
                    && frame.frame_pointer.is_none()
                    && working_base(bias, u.stack_bytes),
                "invalid RBP alias"
            );
            frame.frame_pointer = Some(bias);
            continue;
        }
        let end_offset = (at - b.begin_rva) as u8;
        let scheduled = frame.allocation != 0
            && i.flow == Flow::Next
            && (region
                || (probe.is_none()
                    && u.codes.iter().any(|c| {
                        c.end_offset > end_offset && matches!(c.op, Operation::SaveXmm { .. })
                    })));
        // The unwind state can be initialized between the allocation and
        // delayed saves. It is neither a saved register nor an argument home.
        if scheduled && cleanup.is_some_and(|slot| cleanup_state(i, &frame, slot, alias)) {
            cleanup = None;
            continue;
        }
        let op = match (i.mnemonic, i.operands.as_slice()) {
            (
                "mov",
                [
                    base_mem!(base, displacement, 64),
                    src @ Register { bits: 64, .. },
                ],
            ) => {
                let register = reg_num(*src).context("non-GPR save")?;
                let bias = if *base == "rsp" {
                    -depth
                } else {
                    ensure!(Some(*base) == alias, "unverified save base");
                    0
                };
                let slot = displacement
                    .checked_add(bias)
                    .context("save displacement overflow")?;
                ensure!(
                    nonvolatile(register)
                        && !frame.saved.contains(&register)
                        && matches!(slot, 8 | 16 | 24 | 32)
                        && occupied.insert(slot)
                        && stores.insert(register, (slot, end_offset)).is_none(),
                    "invalid or overlapping home save"
                );
                continue;
            }
            ("push", [r @ Register { bits: 64, .. }]) => {
                let register = reg_num(*r).context("invalid push")?;
                ensure!(
                    nonvolatile(register)
                        && !stores.contains_key(&register)
                        && !frame.saved.contains(&register)
                        && frame.allocation == 0,
                    "duplicate or misplaced push"
                );
                frame.saved.push(register);
                depth += 8;
                Operation::Push { register }
            }
            (
                "sub",
                [
                    Register {
                        name: "rsp",
                        bits: 64,
                    },
                    _,
                ],
            ) => {
                let bytes = if let Some(p) = probe {
                    ensure!(
                        called && p.subtract == loc.rva && p.bytes <= i32::MAX as u32 - 128,
                        "invalid home probe subtraction"
                    );
                    u32::try_from(-allocate::delta(i, loc.rva, Some(p), None)?)?
                } else {
                    allocate::stack_adjustment(i)
                        .and_then(|d| u32::try_from(-d).ok())
                        .filter(|n| *n <= 4096)
                        .context("invalid frame subtraction")?
                };
                ensure!(
                    frame.allocation == 0 && bytes >= 8 && bytes.is_multiple_of(8),
                    "unsupported home frame allocation"
                );
                frame.allocation = bytes;
                depth += bytes as i32;
                Operation::Allocate { bytes }
            }
            (
                "movaps" | "movapd" | "movdqa" | "movups" | "movdqu",
                [base_mem!(base, displacement, 128), src],
            ) => {
                let register = Frame::xmm(*src).context("invalid home vector register")?;
                let bias = match *base {
                    "rsp" => 0,
                    "rbp" => frame.frame_pointer.context("unknown vector base")? + depth,
                    name if Some(name) == alias => depth,
                    _ => bail!("unknown vector save address"),
                };
                let offset = u32::try_from(
                    bias.checked_add(*displacement)
                        .context("vector offset overflow")?,
                )?;
                ensure!(
                    u.stack_bytes == depth as u64
                        && depth % 16 == 8
                        && offset.is_multiple_of(16)
                        && offset
                            .checked_add(16)
                            .is_some_and(|end| end <= frame.allocation)
                        && !frame
                            .xmm_saves()
                            .any(|(r, slot)| r == register || slot == offset),
                    "invalid home vector save"
                );
                Operation::SaveXmm { register, offset }
            }
            // Scheduled work follows a completed allocation. Keep it in
            // the single-entry body trace, including all reads and writes.
            ("cmp" | "test" | "nop", _) if scheduled => continue,
            (
                "mov" | "movzx" | "movsx" | "movsxd" | "lea" | "xor" | "add" | "sub" | "and" | "or"
                | "movsd" | "movss" | "movd" | "movq" | "movaps" | "movups" | "movapd" | "movdqa"
                | "xorps" | "pxor",
                [dst @ Register { .. }, _],
            ) if scheduled => {
                if let Register { name, bits: 128 } = dst {
                    ensure!(
                        matches!(*name, "xmm0" | "xmm1" | "xmm2" | "xmm3" | "xmm4" | "xmm5")
                            || Frame::xmm(*dst)
                                .is_some_and(|r| frame.xmm_saves().any(|(saved, _)| saved == r)),
                        "vector clobber before save"
                    );
                    continue;
                }
                let reg = reg_num(*dst).context("unknown scheduled destination")?;
                let saved_home = stores.contains_key(&reg)
                    && u.codes.iter().any(|c| {
                        matches!(c.op,Operation::Save{register,..} if register==reg)
                            && c.end_offset <= end_offset - i.len
                    });
                ensure!(
                    reg != 4
                        && reg != 5
                        && (!nonvolatile(reg) || frame.saved.contains(&reg) || saved_home),
                    "clobber before unwind save"
                );
                if matches!((alias, reg), (Some("rax"), 0) | (Some("r11"), 11)) {
                    alias = None;
                }
                continue;
            }
            _ => bail!("unsupported home prologue operation"),
        };
        frame.prologue.push(Code { end_offset, op });
    }
    ensure!(
        probe.is_none() || (called && frame.allocation > 0),
        "missing probe subtraction"
    );
    ensure!(u.stack_bytes == depth as u64, "home frame depth mismatch");
    ensure!(cleanup.is_none(), "missing FH3 state initialization");
    // A save may be recorded at the allocation boundary rather than the
    // store PC. Until then the source register must still have its entry value.
    // A working RBP must already have been pushed and cannot also have a slot save.
    let mut stack_ops = std::mem::take(&mut frame.prologue).into_iter();
    for c in u.codes.iter().rev() {
        let code = if let Operation::Save { register, offset } = c.op {
            let (slot, written) = stores.remove(&register).context("missing home save")?;
            ensure!(
                offset == (slot + depth) as u32
                    && written <= c.end_offset
                    // In unwind order all stores must be restored before
                    // any operation changes RSP, even at tied PC offsets.
                    && stack_ops.as_slice().iter().all(|c|matches!(c.op,Operation::SaveXmm{..})),
                "home save disagrees with unwind data"
            );
            Code {
                end_offset: c.end_offset,
                op: Operation::Save { register, offset },
            }
        } else {
            stack_ops.next().context("missing frame operation")?
        };
        frame.prologue.push(code);
    }
    ensure!(
        stores.is_empty() && stack_ops.next().is_none(),
        "unrecorded frame operation"
    );
    frame.check_fixed_record(u, None)?;
    Ok(frame)
}

impl Frame {
    pub(super) fn cookie_slot_available(&self, slot: u32) -> bool {
        slot >= 32
            && slot.is_multiple_of(8)
            && slot
                .checked_add(8)
                .is_some_and(|end| end <= self.allocation)
            && self
                .homes()
                .all(|(_, at)| i64::from(at) + i64::from(self.size()) != i64::from(slot))
            && self
                .xmm_saves()
                .all(|(_, off)| slot + 8 <= off || u64::from(slot) >= u64::from(off) + 16)
    }

    pub(super) fn homes(&self) -> impl Iterator<Item = (u8, i32)> + '_ {
        self.prologue.iter().filter_map(|c| match c.op {
            Operation::Save { register, offset } if c.end_offset != 0 => {
                Some((register, offset as i32 - self.size()))
            }
            _ => None,
        })
    }
    pub(super) fn home_slot(&self, r: u8) -> Option<i32> {
        self.homes().find_map(|(reg, at)| (reg == r).then_some(at))
    }
    pub(super) fn body_start(&self, b: &cfg::Block) -> usize {
        let size = self.prologue.last().map_or(0, |c| c.end_offset);
        if size == 0 {
            return self.prologue.len();
        }
        let end = b
            .instructions
            .partition_point(|l| l.rva - b.begin_rva < u32::from(size));
        if let Some(alloc) = self
            .prologue
            .iter()
            .find(|c| matches!(c.op, Operation::Allocate { .. }))
            && self.prologue.iter().any(|c| {
                matches!(c.op, Operation::SaveXmm { .. } | Operation::Save { .. })
                    && c.end_offset > alloc.end_offset
            })
            && !self
                .prologue
                .iter()
                .any(|c| matches!(c.op, Operation::SetFrame))
        {
            for (pos, l) in b.instructions[..end].iter().enumerate() {
                if l.rva - b.begin_rva >= u32::from(alloc.end_offset)
                    && !self.vector_save_at(b.begin_rva, l)
                {
                    return pos;
                }
            }
        }
        end
    }
    /// Used only after exact opcode, register, address and unwind matching.
    pub(super) fn vector_save_at(&self, entry: u32, l: &cfg::Located) -> bool {
        let Some(end) = l
            .rva
            .checked_sub(entry)
            .and_then(|n| n.checked_add(l.instruction.len.into()))
        else {
            return false;
        };
        self.prologue.iter().any(|c| {
            u32::from(c.end_offset)==end && matches!(c.op,Operation::SaveXmm{register, ..}
                if matches!(l.instruction.operands.as_slice(), [Memory{bits:128,..},src] if Frame::xmm(*src)==Some(register)))
        })
    }
    pub(super) fn home_restore(&self, i: &Decoded) -> Option<u8> {
        if i.mnemonic == "mov"
            && i.modifier.is_none()
            && let [
                dst @ Register { bits: 64, .. },
                base_mem!(base, displacement, 64),
            ] = i.operands.as_slice()
        {
            let r = reg_num(*dst)?;
            let bias = self.entry_base(base)?;
            return (self.home_slot(r)? == displacement.checked_add(bias)?
                && !(r == 5 && self.frame_pointer.is_some()))
            .then_some(r);
        }
        None
    }
}

// The general liveness model treats unfamiliar opcodes as reading all
// registers. For scheduling around a release we only need to exclude
// RSP and R11, including partial registers and address components.
fn independent_of_release(i: &Decoded) -> bool {
    const PAIR: u64 = (1 << 4) | (1 << 11);
    if i.flow != Flow::Next || i.modifier.is_some() || i.repeat_width().is_some() {
        return false;
    }
    let (uses, defs) = structural::effects(i);
    if (uses | defs) & PAIR == 0 {
        return true;
    }
    if i.operands.len() < 2 && !i.mnemonic.starts_with("set") {
        return false;
    }
    if !(ops::scalar_sse(i.mnemonic)
        || matches!(
            i.mnemonic,
            "movss"
                | "movsd"
                | "movd"
                | "movq"
                | "xorps"
                | "xorpd"
                | "pxor"
                | "unpcklps"
                | "unpcklpd"
                | "shufps"
                | "shufpd"
        )
        || i.mnemonic.starts_with("set")
        || i.mnemonic.starts_with("cmov"))
    {
        return false;
    }
    i.operands.iter().all(|op| match *op {
        Register { name, bits } => structural::mask(name, bits) & PAIR == 0,
        Memory {
            base,
            index,
            address_bits,
            ..
        } => [base, index]
            .into_iter()
            .flatten()
            .all(|name| structural::mask(name, address_bits.into()) & PAIR == 0),
        Operand::Immediate { .. } => true,
        _ => false,
    })
}

// A release via R11 is valid only in a single straight-line suffix.
// Keep the original instructions and supply just the proven RSP delta.
pub(super) struct Release {
    pub(super) index: usize,
    site: u32,
    definition: u32,
    bytes: u32,
    restores: BTreeMap<u32, u8>,
    pub(super) vectors: BTreeMap<u32, u8>,
}
impl Release {
    pub(super) fn delta(&self) -> (u32, i64) {
        (self.site, i64::from(self.bytes))
    }
}

impl Frame {
    pub(super) fn home_release(&self, b: &cfg::Block) -> Option<Release> {
        if self.allocation == 0
            || (self.homes().next().is_none() && self.xmm_saves().next().is_none())
        {
            return None;
        }
        let (exit, code) = b.instructions.split_last()?;
        let i = &exit.instruction;
        // A direct external tail has the same release obligations as a
        // return. The fixed transfer verifier still validates its target.
        let external_tail = i.flow == Flow::Jump
            && i.mnemonic == "jmp"
            && i.direct_target().is_some()
            && matches!(b.edges.as_slice(), [e] if e.from_rva == exit.rva
                && e.kind == cfg::EdgeKind::Jump
                && matches!(e.resolution, cfg::Resolution::OtherRange | cfg::Resolution::InferredEntry));
        if i.modifier.is_some() || !(external_tail || i.mnemonic == "ret" && i.operands.is_empty())
        {
            return None;
        }
        let index = code.len().checked_sub(self.saved.len() + 1)?;
        let site = &code[index];
        if site.instruction.mnemonic != "mov"
            || site.instruction.modifier.is_some()
            || !matches!(
                site.instruction.operands.as_slice(),
                [
                    Register {
                        name: "rsp",
                        bits: 64
                    },
                    Register {
                        name: "r11",
                        bits: 64
                    }
                ]
            )
        {
            return None;
        }
        for (op, &reg) in code[index + 1..].iter().rev().zip(&self.saved) {
            if op.instruction.mnemonic != "pop"
                || op.instruction.modifier.is_some()
                || !matches!(op.instruction.operands.as_slice(),[a @ Register{bits:64,..}] if reg_num(*a)==Some(reg))
            {
                return None;
            }
        }
        let mut restores = BTreeMap::new();
        let mut vectors = BTreeMap::new();
        let base = self.allocation as i32 - self.size();
        for l in code[..index].iter().rev() {
            let i = &l.instruction;
            if i.modifier.is_some() || i.flow != Flow::Next {
                return None;
            }
            match (i.mnemonic, i.operands.as_slice()) {
                (
                    "lea",
                    [
                        Register {
                            name: "r11",
                            bits: 64,
                        },
                        base_mem!(name, displacement, _),
                    ],
                ) => {
                    let origin = self.entry_base(name)?;
                    if origin.checked_add(*displacement)? != base {
                        return None;
                    }
                    return Some(Release {
                        index,
                        site: site.rva,
                        definition: l.rva,
                        bytes: self.allocation,
                        restores,
                        vectors,
                    });
                }
                (
                    "mov",
                    [
                        r @ Register { bits: 64, .. },
                        base_mem!("r11", displacement, 64),
                    ],
                ) => {
                    let reg = reg_num(*r)?;
                    if self.home_slot(reg)? != base.checked_add(*displacement)? {
                        return None;
                    }
                    restores.insert(l.rva, reg);
                }
                (
                    "movaps" | "movapd" | "movups" | "movdqa" | "movdqu",
                    [dst, base_mem!("r11", displacement, 128)],
                ) => {
                    // The LEA below must prove R11 equals post-allocation
                    // RSP + allocation. Compare in unwind coordinates.
                    let reg = Frame::xmm(*dst)?;
                    let offset = self.allocation.checked_add_signed(*displacement)?;
                    if !self.xmm_saves().any(|pair| pair == (reg, offset)) {
                        return None;
                    }
                    vectors.insert(l.rva, reg);
                }
                // Scheduled GPR and SIMD restores can read the original RSP
                // between the release LEA and MOV. Only exact unwind slots
                // qualify. Normal restore dataflow checks the final value.
                _ if self.restore(i).is_some() || self.home_restore(i).is_some() => {}
                _ if independent_of_release(i) => {}
                _ => return None,
            }
        }
        None
    }
}

fn writes(i: &Decoded) -> u16 {
    if i.mnemonic == "out" {
        return 0;
    }
    if i.mnemonic == "cpuid" {
        return 0xf;
    }
    if i.mnemonic == "xgetbv" || i.reads_processor_pair() {
        return 0x5;
    }
    if i.flow != Flow::Next
        || matches!(i.mnemonic, "cmp" | "test" | "bt" | "mul" | "div" | "idiv")
        || (i.mnemonic == "imul" && i.operands.len() == 1)
    {
        return 0;
    }
    if i.repeat_width().is_some() {
        return (1 << 6) | (1 << 7);
    }
    let n = if matches!(i.mnemonic, "xchg" | "xadd") {
        2
    } else {
        1
    };
    i.operands
        .iter()
        .take(n)
        .filter_map(|op| reg_num(*op))
        .fold(0, |m, r| m | (1 << r))
}

pub(super) fn check_overlap(frame: &Frame, events: &BTreeMap<u32, Vec<Access>>) -> Result<()> {
    for event in events.values().flatten() {
        let end = event
            .entry_offset
            .checked_add(i32::from(event.bytes))
            .context("home access overflow")?;
        ensure!(
            frame
                .homes()
                .all(|(_, slot)| end <= slot || event.entry_offset >= slot + 8),
            "overlapping saved home slot"
        );
    }
    Ok(())
}

pub(super) fn verify(
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    events: &BTreeMap<u32, Vec<Access>>,
    active: &BTreeSet<u32>,
) -> Result<bool> {
    verify_guarded(frame, g, f, events, active, None)
}

pub(super) fn verify_guarded(
    frame: &Frame,
    g: &cfg::Graph,
    f: &Function,
    events: &BTreeMap<u32, Vec<Access>>,
    active: &BTreeSet<u32>,
    guard: Option<frame::EntrySplit>,
) -> Result<bool> {
    verify_entries(frame, g, &f.blocks, events, active, guard, None)
}

pub(super) fn verify_entries(
    frame: &Frame,
    g: &cfg::Graph,
    blocks: &BTreeMap<u32, ir::Block>,
    events: &BTreeMap<u32, Vec<Access>>,
    active: &BTreeSet<u32>,
    guard: Option<frame::EntrySplit>,
    entries: Option<&BTreeSet<u32>>,
) -> Result<bool> {
    let required = frame.homes().fold(0u16, |m, (r, _)| m | (1 << r));
    let b = &g.blocks[0];
    let alias = entry_capture(&b.instructions[..frame.body_start(b).max(1)]);
    if required == 0 && alias.is_none() {
        return Ok(false);
    }
    // Retain the cheap path for already verified frames. A use outside
    // that proof requires a full origin walk before accepting the frame.
    let mut needs_origins = false;
    let crosses_call = g.edges().any(|e| e.kind == cfg::EdgeKind::Call);
    check_overlap(frame, events)?;
    let root = g.range.begin_rva;
    let mut flow = Worklist::new(root, (0u16, alias.is_some()), |old, new| {
        let before = *old;
        old.0 &= new.0;
        old.1 |= new.1;
        *old != before
    });
    // An exceptional entry inherits the active frame, but no restore
    // or register alias from the path that raised the exception.
    if let Some(entries) = entries {
        ensure!(
            alias.is_none() && guard.is_none(),
            "ambiguous landing frame"
        );
        for &pc in entries {
            ensure!(blocks.contains_key(&pc), "missing landing block");
            flow.seed(pc, (0, false));
        }
    }
    while let Some(pc) = flow.pop() {
        let (mut restored, mut captured) = flow.state(pc);
        let block = &g.blocks[g
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .ok()
            .context("missing home block")?];
        let skip = if guard.is_some_and(|s| pc == s.setup) {
            frame.prologue.len()
        } else if pc == root {
            frame.body_start(block)
        } else {
            0
        };
        let release = frame.home_release(block);
        for l in &block.instructions[skip..] {
            let i = &l.instruction;
            if captured {
                let reg = integer_view(alias.unwrap(), 64).unwrap().0;
                // Do not let the temporary escape into another address or
                // value. A full-width overwrite kills the stack origin.
                let (reads, defs) = structural::effects(i);
                if i.flow == Flow::Call && i.direct_target().is_some() {
                    captured = false;
                } else if i.flow != Flow::Return {
                    // Unknown liveness for vector or flag operations is not a
                    // read of every GPR. The listed forms have no implicit
                    // RAX/R11 input. Check both address components as well.
                    let explicit = matches!(
                        i.mnemonic,
                        "pxor"
                            | "xorps"
                            | "xorpd"
                            | "movd"
                            | "movq"
                            | "movsd"
                            | "movss"
                            | "movaps"
                            | "movups"
                            | "movdqa"
                            | "movdqu"
                            | "movapd"
                            | "movupd"
                            | "shl"
                            | "shr"
                            | "sar"
                            | "rol"
                            | "ror"
                            | "bt"
                            | "adc"
                            | "sbb"
                            | "neg"
                            | "not"
                            | "nop"
                            | "prefetcht0"
                            | "prefetcht1"
                            | "pop"
                    ) || (i.mnemonic == "imul" && i.operands.len() > 1);
                    let touches = i.operands.iter().any(|&op| match op {
                        Memory {
                            base,
                            index,
                            address_bits,
                            ..
                        } => [base, index].into_iter().flatten().any(|name| {
                            integer_view(name, address_bits.into()).is_some_and(|(id, _)| id == reg)
                        }),
                        _ => reg_num(op) == Some(reg as u8),
                    });
                    needs_origins |= reads & (1 << reg) != 0 && (!explicit || touches);
                    captured = defs & (1 << reg) == 0;
                }
            }
            if i.mnemonic == "lea"
                && !release.as_ref().is_some_and(|p| p.definition == l.rva)
                && let Some(Memory {
                    base: Some(base),
                    index,
                    displacement,
                    ..
                }) = i.operands.get(1)
                && let Some(bias) = match *base {
                    "rsp" => Some(-frame.size()),
                    "rbp" => frame.frame_pointer,
                    _ => None,
                }
            {
                // Even private slots need a byte proof when a derived
                // address can reach a call.
                needs_origins |= crosses_call
                    || index.is_some()
                    || i64::from(*displacement) + i64::from(bias) >= 0
                    || frame.homes().any(|(_, slot)| slot < 0);
            }
            if let Some(r) = frame
                .home_restore(i)
                .or_else(|| release.as_ref()?.restores.get(&l.rva).copied())
            {
                restored |= 1 << r;
            } else {
                restored &= !writes(i);
            }
        }
        let mut edges = blocks[&pc].exit.edges(None).peekable();
        if edges.peek().is_none()
            && !active.contains(&pc)
            && block.instructions.last().unwrap().instruction.flow != Flow::Trap
        {
            // Only the exact common-prefix return verified in decode_split
            // can leave a deferred register in its untouched entry state.
            let mut pending = 0;
            if block
                .instructions
                .last()
                .is_some_and(|l| l.instruction.flow == Flow::Return)
            {
                let end = block
                    .end_rva
                    .checked_sub(root)
                    .context("return before entry")?;
                for c in &frame.prologue {
                    if let Operation::Save { register, .. } = c.op
                        && end < u32::from(c.end_offset)
                    {
                        pending |= 1u16 << register;
                    }
                }
            }
            ensure!(
                restored | pending == required,
                "missing home register restore"
            );
        }
        for edge in edges {
            // The guard reads registers only. No home has been touched
            // on the edge that skips setup and goes straight to RET.
            let outgoing = if pc == root && guard.is_some_and(|s| s.leaf == edge.rva) {
                required
            } else {
                restored
            };
            flow.send(edge.rva, &(outgoing, captured));
        }
    }
    ensure!(flow.len() == g.blocks.len(), "unvisited home restore state");
    Ok(needs_origins)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_homes.rs"]
mod tests;
