//! Prove an interleaved suffix of Win64 home saves after allocation.
//! Every local edge must carry the same completed save set as its target PC.
use super::*;

fn store(l: &cfg::Located, code: &Code) -> bool {
    let Operation::Save { register, offset } = code.op else {
        return false;
    };
    let i = &l.instruction;
    i.mnemonic == "mov"
        && i.modifier.is_none()
        && matches!(i.operands.as_slice(),
 [base_mem!("rsp", displacement, 64),src@Register{bits:64,..}]
 if u32::try_from(*displacement)==Ok(offset) && reg_num(*src)==Some(register))
}
pub(super) fn captured_store(i: &Decoded, code: &Code, alias: Option<&str>, size: i32) -> bool {
    let Operation::Save { register, offset } = code.op else {
        return false;
    };
    i.mnemonic == "mov"
        && i.modifier.is_none()
        && matches!(i.operands.as_slice(),
        [base_mem!(base, displacement, 64),src@Register{bits:64,..}]
        if Some(*base) == alias && reg_num(*src) == Some(register)
            && displacement.checked_add(size).and_then(|s| u32::try_from(s).ok()) == Some(offset))
}

pub(super) fn direct_tail(b: &cfg::Block) -> bool {
    let [edge] = b.edges.as_slice() else {
        return false;
    };
    edge.kind == cfg::EdgeKind::Jump
        && edge.resolution == cfg::Resolution::OtherRange
        && b.instructions.last().is_some_and(|l| {
            l.rva == edge.from_rva
                && l.instruction.flow == Flow::Jump
                && l.instruction.direct_target().is_some()
                && l.instruction.direct_target() == edge.target_rva
        })
}

impl Frame {
    pub(in crate::framed) fn late_home(&self, entry: u32, l: &cfg::Located) -> bool {
        let Some(end) = l
            .rva
            .checked_sub(entry)
            .and_then(|n| n.checked_add(l.instruction.len.into()))
        else {
            return false;
        };
        self.prologue
            .iter()
            .any(|c| u32::from(c.end_offset) == end && store(l, c))
    }
}

pub(in crate::framed) fn decode_split(g: &cfg::Graph, u: &UnwindInfo) -> Result<Frame> {
    split_frame(g, u, Split::Ordinary)
}

// Only for region emission after any handler has been independently
// identified. Handler bytes and the original unwind record stay intact.
// The caller must verify the helper first. Decode the prefix with its
// exact size, call PC and subtraction, then check the delayed suffix.
pub(in crate::framed) fn split_region(
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
) -> Result<Frame> {
    let mut physical = u.clone();
    physical.handler_rva = None;
    physical.exception_handler = false;
    physical.termination_handler = false;
    split_frame(g, &physical, Split::Region(probe))
}

// A divisor is read, not written. The dividend proof runs again over
// the full block in fixed::verify, including any intervening instructions.
pub(super) fn dividend_writes(i: &Decoded) -> Option<u16> {
    match (i.mnemonic, i.operands.as_slice()) {
        ("cdq" | "cqo", []) => Some(1 << 2),
        ("idiv" | "div", [Register { bits: 32 | 64, .. } | Memory { bits: 32 | 64, .. }]) => {
            Some((1 << 0) | (1 << 2))
        }
        _ => None,
    }
}

pub(super) enum Split<'a> {
    Ordinary,
    Region(Option<allocate::Probe>),
    VerifiedCaller,
    Captured(&'a str),
    Relocated,
}

pub(super) fn split_frame(g: &cfg::Graph, u: &UnwindInfo, mode: Split<'_>) -> Result<Frame> {
    let region = matches!(mode, Split::Region(_));
    let probe = if let Split::Region(p) = mode { p } else { None };
    let verified_dispatch = matches!(mode, Split::VerifiedCaller | Split::Relocated);
    let relocated_capture = if let Split::Captured(alias) = mode {
        Some(alias)
    } else {
        None
    };
    let entry = g.range.begin_rva;
    let alloc = u
        .codes
        .iter()
        .find(|c| matches!(c.op, Operation::Allocate { .. }))
        .context("no fixed allocation")?
        .end_offset;
    let split = u.codes.partition_point(|c| c.end_offset > alloc);
    let end = entry
        .checked_add(u.prologue_size.into())
        .context("frame overflow")?;
    // Region emission and the caller index can independently verify
    // body gaps. Dispatch evidence never authorizes region-only opcodes
    // or a gap inside the frame setup.
    ensure!(
        split > 0
            && u.codes[0].end_offset == u.prologue_size
            && g.unvisited
                .iter()
                .all(|gap| (region || verified_dispatch) && gap.begin_rva >= end),
        "no complete delayed frame"
    );
    let mut prefix = u.clone();
    prefix.codes.drain(..split);
    prefix.prologue_size = alloc;
    let mut frame = decode(g, &prefix, probe, region || relocated_capture.is_some())?;
    let first = entry.checked_add(alloc.into()).context("frame overflow")?;
    let mut sites = BTreeMap::new();
    // Low half tracks integer saves, high half tracks XMM6..15.
    // A bit identifies one immutable unwind slot within this frame.
    let mut pending = 0u32;
    for c in u.codes[..split].iter().rev() {
        let bit = match c.op {
            Operation::Save { register, offset } => {
                let slot = i32::try_from(offset)? - frame.size();
                ensure!(
                    nonvolatile(register)
                        && !frame.saved.contains(&register)
                        && (matches!(slot, 8 | 16 | 24 | 32)
                            || offset.is_multiple_of(8)
                                && frame.owns_local(
                                    slot,
                                    slot.checked_add(8).context("save overflow")?
                                ))
                        && frame.homes().all(|(r, s)| r != register && s != slot),
                    "conflicting delayed save"
                );
                1u32 << register
            }
            Operation::SaveXmm { register, offset } => {
                ensure!(
                    (6..16).contains(&register)
                        && frame.size() % 16 == 8
                        && offset.is_multiple_of(16)
                        && offset
                            .checked_add(16)
                            .is_some_and(|end| end <= frame.allocation)
                        && frame.xmm_saves().all(|(r, s)| r != register && s != offset),
                    "conflicting delayed vector save"
                );
                let start = i32::try_from(offset)? - frame.size();
                ensure!(
                    frame.owns_local(start, start + 16),
                    "overlapping delayed register saves"
                );
                1u32 << (16 + register)
            }
            _ => bail!("non-save deferred operation"),
        };
        ensure!(
            sites
                .insert(entry + u32::from(c.end_offset), (c, bit))
                .is_none(),
            "duplicate save PC"
        );
        pending |= bit;
        frame.prologue.push(c.clone());
    }
    let completed = |pc: u32| {
        sites
            .range(..=pc)
            .fold(0u32, |mask, (_, (_, bit))| mask | bit)
    };
    // A save scheduled after the early exit has no restore obligation
    // on that path. Keep prefix saves separate from the full record.
    let prefix_vectors = prefix
        .codes
        .iter()
        .any(|c| matches!(c.op, Operation::SaveXmm { .. }));
    let prefix_homes = prefix.codes.iter().fold(0u16, |mask, c| match c.op {
        Operation::Save { register, .. } => mask | (1 << register),
        _ => mask,
    });
    let mut early_releases = BTreeSet::new();
    for b in &g.blocks {
        let from = b.end_rva;
        let tail = region && direct_tail(b);
        if from < end
            && (tail
                || b.instructions
                    .last()
                    .is_some_and(|l| l.instruction.flow == Flow::Return))
        {
            // A shrink-wrapped path can exit before the first delayed
            // save. Require an exact release of the common prefix and
            // prove all pending registers untouched up to that release.
            ensure!(
                completed(from) == 0
                    && (frame.xmm_saves().next().is_none() || region && !prefix_vectors)
                    && (b.edges.is_empty() || tail),
                "partial delayed return"
            );
            let code: Vec<_> = b.instructions.iter().map(|l| &l.instruction).collect();
            let release = if tail {
                let release = frame.tail_epilogue(&code)?;
                // The tail must reload every prefix save from its own
                // unwind slot immediately before the physical release.
                // A deferred register cannot substitute for a prefix save.
                let start = release
                    .checked_sub(prefix_homes.count_ones() as usize)
                    .context("missing prefix restores")?;
                let mut remaining = prefix_homes;
                for ins in &code[start..release] {
                    let r = frame.home_restore(ins).context("invalid prefix restore")?;
                    ensure!(remaining & (1 << r) != 0, "unexpected prefix restore");
                    remaining &= !(1 << r);
                }
                ensure!(remaining == 0, "missing prefix restore");
                release
            } else {
                frame.epilogue(&code)?
            };
            ensure!(
                b.instructions[release].rva >= first,
                "early release before allocation"
            );
            early_releases.extend(b.instructions[release..].iter().map(|l| l.rva));
            continue;
        }
        // A terminal breakpoint contributes no successor. Region layout
        // proves reachability separately and forbids resuming inside setup.
        if region
            && from < end
            && b.edges.is_empty()
            && b.instructions.last().is_some_and(|l| {
                l.instruction.mnemonic == "int3"
                    && l.instruction.flow == Flow::Trap
                    && l.instruction.len == 1
            })
        {
            continue;
        }
        if b.begin_rva < end {
            ensure!(
                b.edges.iter().all(
                    |e| e.kind == cfg::EdgeKind::Call || e.resolution == cfg::Resolution::Block
                ) && (from >= end
                    || b.edges
                        .iter()
                        .any(|e| e.resolution == cfg::Resolution::Block)),
                "exit before delayed save"
            );
        }
        for edge in &b.edges {
            if edge.resolution == cfg::Resolution::Block {
                let to = u32::try_from(edge.target_rva.context("missing frame successor")?)?;
                // The probe returns just before the allocation. Every
                // other local edge must stay past it, even a back edge
                // targeting that same subtraction.
                if probe.is_some_and(|p| {
                    edge.kind == cfg::EdgeKind::Continuation
                        && edge.from_rva == p.call
                        && to == p.subtract
                }) {
                    continue;
                }
                ensure!(
                    edge.kind != cfg::EdgeKind::Call
                        && to >= first
                        && completed(from) == completed(to),
                    "edge crosses delayed save"
                );
            }
        }
    }
    let mut next = first;
    let mut alias = relocated_capture.or_else(|| {
        if probe.is_some() {
            return None;
        }
        g.blocks[0]
            .instructions
            .first()
            .and_then(|l| capture(&l.instruction))
    });
    for l in g.instructions().filter(|l| l.rva >= first && l.rva < end) {
        let i = &l.instruction;
        if early_releases.contains(&l.rva) {
            ensure!(l.rva == next, "split early release");
            next += u32::from(i.len);
            alias = None;
            continue;
        }
        ensure!(
            l.rva == next && allocate::delta(i, l.rva, None, None)? == 0,
            "split frame depth"
        );
        next += u32::from(i.len);
        if let Some(&(c, bit)) = sites.get(&next) {
            let exact = match (&c.op, i.operands.as_slice()) {
                (Operation::SaveXmm { register, offset }, [mem, src]) => {
                    (matches!(
                        i.mnemonic,
                        "movaps" | "movapd" | "movups" | "movdqa" | "movdqu"
                    ) || (matches!(mode, Split::Relocated) && i.mnemonic == "movupd"))
                        && i.modifier.is_none()
                        && Frame::xmm(*src) == Some(*register)
                        && (frame.xmm_slot(*mem) == Some(*offset)
                            || matches!(mem,
                            base_mem!(base, displacement,128) if Some(*base)==alias &&
                            displacement.checked_add(frame.size())==i32::try_from(*offset).ok()))
                }
                (
                    Operation::Save { register, offset },
                    [
                        base_mem!("rbp", displacement, 64),
                        src @ Register { bits: 64, .. },
                    ],
                ) if region => {
                    i.modifier.is_none()
                        && i.mnemonic == "mov"
                        && reg_num(*src) == Some(*register)
                        && frame
                            .allocated_base("rbp")
                            .and_then(|base| base.checked_add(*displacement))
                            .is_some_and(|slot| u32::try_from(slot) == Ok(*offset))
                }
                _ if relocated_capture.is_some() && captured_store(i, c, alias, frame.size()) => {
                    true
                }
                _ => store(l, c),
            };
            ensure!(exact, "delayed save differs from unwind");
            pending &= !bit;
            continue;
        }
        if region && i.flow == Flow::Trap && i.mnemonic == "int3" && i.len == 1 {
            alias = None;
            continue;
        }
        // In a verified region a call retains its native target operand.
        // The frame proof needs only its Win64 nonvolatile preservation.
        // An atomic register exchange writes the explicit source too.
        let exchange = region
            && matches!(i.mnemonic, "xadd" | "xchg")
            && matches!(
                i.operands.as_slice(),
                [Operand::Memory { .. }, Register { .. }]
            );
        let compare = matches!(i.mnemonic, "comiss" | "comisd" | "ucomiss" | "ucomisd");
        let implicit = if region || matches!(mode, Split::Relocated) {
            dividend_writes(i)
        } else {
            None
        };
        let explicit = region
            && (exchange
                || compare
                || matches!(i.mnemonic, "bsf" | "bsr" | "cmovs" | "cmovns")
                || i.is_prefetch()
                || i.mnemonic.starts_with("set")
                || matches!(i.mnemonic, "bt" | "btr" | "bts" | "btc")
                || (slots::vector_compute(i.mnemonic)
                    && matches!(i.operands.first(), Some(Register { bits: 128, .. }))));
        ensure!(
            matches!(
                i.flow,
                Flow::Next | Flow::Call | Flow::Jump | Flow::Conditional
            ) && (i.flow == Flow::Next
                || i.direct_target().is_some()
                // The outgoing stack analysis discards the entire call
                // mask on return. It requires only a fixed-depth Win64
                // call here, and never infers the indirect destination.
                || ((region || verified_dispatch) && i.flow == Flow::Call && i.mnemonic == "call"))
                && writes(i) & (1 << 4) == 0
                && (frame.frame_pointer.is_none() || writes(i) & (1 << 5) == 0)
                && (i.modifier.is_none()
                    || slots::identity_barrier(i)
                    || (exchange && i.modifier == Some("lock")))
                && (explicit
                    || implicit.is_some()
                    || matches!(
                        i.mnemonic,
                        "mov"
                            | "movzx"
                            | "movsx"
                            | "movsxd"
                            | "cmp"
                            | "test"
                            | "lea"
                            | "xor"
                            | "or"
                            | "and"
                            | "add"
                            | "sub"
                            | "nop"
                            | "call"
                            | "jmp"
                            | "movapd"
                            | "movsd"
                            | "movss"
                            | "movq"
                            | "movd"
                            | "xorps"
                            | "xorpd"
                            | "pxor"
                            | "addsd"
                            | "subsd"
                            | "mulsd"
                            | "divsd"
                            | "addss"
                            | "subss"
                            | "mulss"
                            | "divss"
                            | "inc"
                            | "dec"
                            | "shl"
                            | "shr"
                            | "sar"
                            | "imul"
                            | "neg"
                            | "not"
                            | "movaps"
                            | "movups"
                            | "movdqa"
                            | "movdqu"
                            | "shufps"
                            | "shufpd"
                            | "movlhps"
                            | "movhlps"
                            | "unpcklps"
                            | "unpckhps"
                            | "andps"
                            | "orps"
                            | "addps"
                            | "subps"
                            | "mulps"
                            | "divps"
                            | "cvtsi2ss"
                            | "cvtsi2sd"
                            | "cvtss2sd"
                            | "cvtsd2ss"
                            | "cmova"
                            | "cmovae"
                            | "cmovb"
                            | "cmovbe"
                            | "cmove"
                            | "cmovne"
                            | "cmovg"
                            | "cmovge"
                            | "cmovl"
                            | "cmovle"
                    ))
                || i.flow == Flow::Conditional && i.direct_target().is_some(),
            "unknown operation before delayed save"
        );
        let mut changed = u32::from(implicit.unwrap_or_else(|| writes(i)));
        if i.flow != Flow::Next
            || alias
                .is_some_and(|r| integer_view(r, 64).is_some_and(|(n, _)| changed & (1 << n) != 0))
            || (i.mnemonic == "imul" && i.operands.len() == 1)
        {
            alias = None;
        }
        if !compare
            && let Some(Register { name, .. }) = i.operands.first()
            && let Some(r) = name.strip_prefix("xmm")
        {
            let r = r.parse::<u8>()?;
            ensure!(r < 16, "invalid delayed lane");
            changed |= 1 << (16 + r);
        }
        ensure!(changed & pending == 0, "clobber before delayed save");
    }
    ensure!(next == end && pending == 0, "incomplete delayed saves");
    frame.check_fixed_record(u, None)?;
    Ok(frame)
}
