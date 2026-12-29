//! A sufficient, intentionally narrow equivalence test for independent fragments.
//! Induction hypothesis at each paired leader: registers, flags and memory
//! agree, including arbitrary residual bytes. Matching operations preserve
//! this relation through partial stores, aliases, faults and loop backedges.
//! Call boundaries require a paired environment (see backend-contract.md).
use super::*;

#[path = "dispatch_repair.rs"]
pub(super) mod repair;

#[derive(Debug, Serialize)]
pub struct MemoryEquivalence {
    pub blocks: usize,
    pub paired_instructions: usize,
    pub paired_calls: usize,
    /// Original load RVA to generated instruction offset, not a value claim.
    pub reads: BTreeMap<u32, u32>,
    /// The original diagnostic is retained even on successful compilation.
    pub initialization: Option<Box<ReadProof>>,
}

// The return PC and every saved register remain outside the relation.
// Match byte intervals, including unaligned accesses straddling two slots.
pub(super) fn paired_home(frame: &Frame, start: i32, end: i32) -> bool {
    start >= 8
        && start < end
        && end <= 40
        && frame.prologue.iter().all(|c| {
            let (offset, width) = match c.op {
                Operation::Save { offset, .. } => (offset, 8),
                Operation::SaveXmm { offset, .. } => (offset, 16),
                _ => return true,
            };
            let lo = i64::from(offset) - i64::from(frame.size());
            i64::from(end) <= lo || i64::from(start) >= lo + width
        })
}
pub(super) fn eligible(
    frame: &Frame,
    events: &BTreeMap<u32, Vec<Access>>,
    sites: &BTreeSet<u32>,
) -> Result<()> {
    eligible_with_inputs(frame, events, sites, 0)
}
pub(super) fn eligible_with_inputs(
    frame: &Frame,
    events: &BTreeMap<u32, Vec<Access>>,
    sites: &BTreeSet<u32>,
    inputs: u128,
) -> Result<()> {
    let mut found = BTreeSet::new();
    for a in events
        .values()
        .flatten()
        .filter(|a| sites.contains(&a.source_rva) && a.read)
    {
        let start = a.entry_offset;
        let end = start
            .checked_add(i32::from(a.bytes))
            .context("stack range overflow")?;
        ensure!(
            a.bytes > 0
                && !a.preserves_bytes
                && (frame.owns_local(start, end)
                    || paired_home(frame, start, end)
                    || (start >= 40
                        && end <= 136
                        && arguments::bytes(start - 40, a.bytes) & !inputs == 0)),
            "unpaired stack range"
        );
        found.insert(a.source_rva);
    }
    ensure!(&found == sites, "unmapped stack obligation");
    Ok(())
}

fn paired_operand(
    left: Operand,
    right: Operand,
    old_end: u32,
    new_end: u32,
    flow: Flow,
    f: &Fragment,
) -> bool {
    use Operand::*;
    match (left, right) {
        (Relative { target_rva: a, .. }, Relative { target_rva: b, .. }) => {
            if flow == Flow::Call {
                return a == b;
            }
            let local = u32::try_from(a).ok().and_then(|r| f.blocks.get(&r));
            b == local.map_or(a, |offset| i64::from(f.entry_rva) + i64::from(*offset))
        }
        (
            Memory {
                base: Some("rip"),
                displacement: a,
                ..
            },
            Memory {
                base: Some("rip"),
                displacement: b,
                ..
            },
        ) => {
            let mut normalized = right;
            if let Memory { displacement, .. } = &mut normalized {
                *displacement = a;
            }
            left == normalized
                && i64::from(old_end) + i64::from(a) == i64::from(new_end) + i64::from(b)
        }
        _ => left == right,
    }
}

pub(super) fn paired_instruction(a: &cfg::Located, b: &cfg::Located, f: &Fragment) -> bool {
    let (x, y) = (&a.instruction, &b.instruction);
    x.mnemonic == y.mnemonic
        && x.modifier == y.modifier
        && x.flow == y.flow
        && x.operands.len() == y.operands.len()
        && x.operands.iter().zip(&y.operands).all(|(&l, &r)| {
            paired_operand(
                l,
                r,
                a.rva + u32::from(x.len),
                b.rva + u32::from(y.len),
                x.flow,
                f,
            )
        })
}

fn padding(i: &cfg::Located) -> bool {
    i.instruction.mnemonic == "nop"
        && i.instruction.flow == Flow::Next
        && i.instruction.modifier.is_none()
}

pub(super) fn certify(
    old: &cfg::Graph,
    new: &cfg::Graph,
    f: &Fragment,
    sites: &BTreeSet<u32>,
    tables: &[SwitchTable],
    continuation: Option<&RangeContinuation>,
) -> Result<MemoryEquivalence> {
    ensure!(!sites.is_empty(), "unpaired read");
    compare_stream(old, new, f, sites, tables, continuation)
}

pub(super) fn compare_stream(
    old: &cfg::Graph,
    new: &cfg::Graph,
    f: &Fragment,
    sites: &BTreeSet<u32>,
    tables: &[SwitchTable],
    continuation: Option<&RangeContinuation>,
) -> Result<MemoryEquivalence> {
    ensure!(
        old.blocks.len() == new.blocks.len() && !old.blocks.is_empty(),
        "unpaired blocks"
    );
    let mut paired_faults = 0;
    // A relocated table can change the actual values loaded before dispatch.
    ensure!(
        tables.is_empty(),
        "switch data requires a separate relocation proof"
    );
    let mut proof = MemoryEquivalence {
        blocks: old.blocks.len(),
        paired_instructions: 0,
        paired_calls: 0,
        reads: BTreeMap::new(),
        initialization: None,
    };
    for (a, b) in old.blocks.iter().zip(&new.blocks) {
        ensure!(
            f.entry_rva.checked_add(f.blocks[&a.begin_rva]) == Some(b.begin_rva),
            "wrong paired leader"
        );
        let mut emitted = b.instructions.iter().filter(|i| !padding(i));
        for x in a.instructions.iter().filter(|i| !padding(i)) {
            // Selection can elide a direct jump to the immediate successor.
            // The independent exit check has already compared both CFGs.
            if x.instruction.flow == Flow::Jump
                && x.instruction.direct_target() == Some(i64::from(a.end_rva))
                && f.blocks.contains_key(&a.end_rva)
                && b.end_rva == f.entry_rva + f.blocks[&a.end_rva]
                && emitted.clone().next().is_none()
            {
                continue;
            }
            let y = emitted.next().context("missing paired operation")?;
            ensure!(
                paired_instruction(x, y, f),
                "operation changed at {:#x} ({} -> {})",
                x.rva,
                x.instruction,
                y.instruction
            );
            let offset = y.rva - f.entry_rva;
            let idx = f
                .instructions
                .binary_search_by_key(&offset, |item| item.offset)
                .map_err(|_| anyhow::anyhow!("missing generated site"))?;
            ensure!(
                f.instructions[idx].sources == [x.rva],
                "ambiguous paired instruction"
            );
            if x.instruction.flow == Flow::Trap {
                let len = u32::from(x.instruction.len);
                ensure!(
                    replay::guest_trap(&x.instruction, f.boundaries.get(&offset))
                        && x.instruction.len == y.instruction.len
                        && a.end_rva == x.rva + len
                        && b.end_rva == y.rva + len
                        && a.edges.is_empty()
                        && b.edges.is_empty(),
                    "unpaired fault"
                );
                if x.instruction.mnemonic == "int3" {
                    // After a breakpoint RIP points to the next byte. Keep
                    // the original position and following leader or range end.
                    ensure!(
                        x.rva == y.rva
                            && if a.end_rva == old.range.end_rva {
                                b.end_rva == new.range.end_rva
                            } else {
                                f.blocks.get(&a.end_rva) == Some(&(offset + 1))
                            },
                        "changed breakpoint resume address"
                    );
                }
                paired_faults += 1;
            }
            proof.paired_instructions += 1;
            proof.paired_calls += usize::from(x.instruction.flow == Flow::Call);
            if sites.contains(&x.rva) {
                ensure!(
                    slots::memory_operand(&y.instruction).is_some()
                        && proof.reads.insert(x.rva, offset).is_none(),
                    "missing or duplicate paired load"
                );
            }
        }
        // A one-byte range-end NOP can become the verified jump to the
        // very same resume address. Never generalize to arbitrary jumps.
        if let Some(op) = emitted.next() {
            ensure!(
                continuation.is_some_and(|c| c.site_rva == a.begin_rva
                    && a.instructions.len() == 1
                    && padding(&a.instructions[0])
                    && op.rva == f.entry_rva + c.offset
                    && op.instruction.flow == Flow::Jump
                    && op.instruction.direct_target() == Some(i64::from(c.resume_rva))
                    && c.resume_rva == old.range.end_rva)
                    && emitted.next().is_none(),
                "extra generated operation"
            );
        }
    }
    ensure!(paired_faults == f.boundaries.len(), "unpaired boundary");
    ensure!(
        proof.reads.len() == sites.len() && (!sites.is_empty() || paired_faults > 0),
        "unpaired read"
    );
    Ok(proof)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_equivalence.rs"]
mod tests;

// Moving an image-RVA table changes the jump register and the ADD flags.
// Require both differences to die before any observable use in every arm.
fn check_dispatch_scratch(
    g: &cfg::Graph,
    b: &cfg::Block,
    load: u32,
    targets: &BTreeSet<u32>,
) -> Result<()> {
    let [.., mov, add, jump] = b.instructions.as_slice() else {
        bail!("short image dispatch")
    };
    let [dst] = jump.instruction.operands.as_slice() else {
        bail!("invalid dispatch")
    };
    let r = reg_num(*dst).context("missing dispatch register")?;
    ensure!(
        mov.rva == load
            && mov.instruction.mnemonic == "mov"
            && mov.instruction.operands.first().copied().and_then(reg_num) == Some(r)
            && add.instruction.mnemonic == "add"
            && add.instruction.operands.first() == Some(dst)
            && jump.instruction.mnemonic == "jmp",
        "unverified dispatch scratch"
    );
    let mut pending: BTreeSet<_> = targets
        .iter()
        .map(|&pc| (pc, (1u64 << r) | DISPATCH_FLAGS))
        .collect();
    while let Some((pc, dirty)) = pending.pop_first() {
        let n = g
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .ok()
            .context("missing switch case")?;
        let block = &g.blocks[n];
        let (last, prefix) = block
            .instructions
            .split_last()
            .context("empty switch case")?;
        let i = &last.instruction;
        let code = if matches!(i.flow, Flow::Conditional | Flow::Jump) {
            prefix
        } else {
            &block.instructions
        };
        let rest = dispatch_remainder(code, dirty).context("live relocated dispatch state")?;
        if rest == 0 {
            continue;
        }
        // A join may receive different subsets of the two differences. Visit
        // each subset separately, and only follow forward, verified local edges.
        ensure!(
            g.exception.is_none() && i.modifier.is_none(),
            "live relocated dispatch state"
        );
        let next = block.end_rva;
        let edge = |kind, target| {
            block.edges.iter().any(|e| {
                e.kind == kind
                    && e.from_rva == last.rva
                    && e.resolution == cfg::Resolution::Block
                    && e.target_rva == Some(i64::from(target))
            })
        };
        let mut count = 0;
        if matches!(i.flow, Flow::Next | Flow::Conditional) {
            ensure!(
                next > pc && edge(cfg::EdgeKind::Fallthrough, next),
                "unverified dispatch fallthrough"
            );
            pending.insert((next, rest));
            count += 1;
        }
        if matches!(i.flow, Flow::Jump | Flow::Conditional) {
            let target = i
                .direct_target()
                .and_then(|t| u32::try_from(t).ok())
                .context("indirect dispatch successor")?;
            let kind = if i.flow == Flow::Jump {
                ensure!(i.mnemonic == "jmp", "unverified dispatch jump");
                cfg::EdgeKind::Jump
            } else {
                ensure!(
                    rest & DISPATCH_FLAGS == 0
                        && i.mnemonic.starts_with('j')
                        && !i.mnemonic.ends_with("cxz"),
                    "live relocated dispatch flags"
                );
                cfg::EdgeKind::Taken
            };
            ensure!(
                target >= next && edge(kind, target),
                "unverified dispatch successor"
            );
            pending.insert((target, rest));
            count += 1;
        }
        ensure!(
            count > 0 && block.edges.len() == count,
            "open dispatch successor"
        );
    }
    Ok(())
}

const DISPATCH_FLAGS: u64 = 1 << 32;

fn dispatch_remainder(code: &[cfg::Located], mut dirty: u64) -> Option<u64> {
    for l in code {
        let i = &l.instruction;
        if i.flow != Flow::Next || i.modifier.is_some() {
            return None;
        }
        let (reads, writes) = crate::structural::effects(i);
        if reads & dirty & !DISPATCH_FLAGS != 0 {
            return None;
        }
        dirty &= !writes;
        match i.mnemonic {
            "add" | "sub" | "cmp" | "test" | "and" | "or" | "xor" => dirty &= !DISPATCH_FLAGS,
            "mov" | "movzx" | "movsx" | "movsxd" | "lea" | "nop" => {}
            _ => return None,
        }
        if dirty == 0 {
            break;
        }
    }
    Some(dirty)
}

fn interior_gap(start: u32, end: u32, gap: &cfg::Span) -> bool {
    start < gap.begin_rva && gap.begin_rva < gap.end_rva && gap.end_rva < end
}

pub(super) fn recursive_call(i: &Decoded, entry: u32) -> bool {
    i.flow == Flow::Call
        && i.mnemonic == "call"
        && i.len == 5
        && i.modifier.is_none()
        && matches!(i.operands.as_slice(),
            [Operand::Relative { encoded_bits: 32, target_rva, .. }]
                if *target_rva == i64::from(entry))
}

// Verify the inverse mapping independently of the slot encoder. This only
// certifies instruction and control correspondence. The caller still has
// to establish every stack, alias, ABI and call obligation.
pub(super) fn verify_relocation(
    index: &RangeCompiler<'_, '_>,
    layout: &crate::structural::StructuralIr<'_>,
    ssa: &ir::Function,
    frame: &Frame,
    out: &crate::structural::Fragment,
) -> Result<()> {
    let g = layout.graph();
    let a = index.image_analyzer();
    let start = g.range.begin_rva;
    let end = g.range.end_rva;
    let owner = a.map().lookup(start).context("missing relocation owner")?;
    let u = owner.unwind.as_ref().context("missing relocation unwind")?;
    let delta = out
        .begin_rva
        .checked_sub(start)
        .context("negative displacement")?;
    ensure!(
        delta == index.placement_delta()?
            && out.begin_rva >= a.map().headers.image_size
            && end.checked_add(delta) == Some(out.end_rva)
            && start == owner.range.begin_rva
            && end == owner.range.end_rva
            && matches!(u.frame_register, None | Some(5))
            && u.chain.is_none()
            && (u.handler_rva.is_none() || a.cookie_handler(owner.range).is_ok())
            && out.runtime.is_some_and(|r| r.begin_rva == out.begin_rva
                && r.end_rva == out.end_rva
                && r.unwind_rva == owner.range.unwind_rva)
            && out.pending_unwind.is_none()
            && out.pending_unwind_rva.is_none()
            && out.exception_table.is_none()
            && out.retained == 0
            && out.bytes.len() == (end - start) as usize,
        "relocation owner mismatch"
    );
    let proofs = layout.relocation_tables()?;
    // The last block in address order may jump back into the same
    // function. Require its instruction, sole edge and SSA destination to
    // agree before allowing a short NOP suffix. No indirect or tail jumps.
    let local_jump = |block: &cfg::Block| {
        let (Some(last), [edge]) = (block.instructions.last(), block.edges.as_slice()) else {
            return false;
        };
        let i = &last.instruction;
        i.flow == Flow::Jump
            && i.mnemonic == "jmp"
            && i.modifier.is_none()
            && matches!(
                i.operands.as_slice(),
                [Operand::Relative {
                    encoded_bits: 8 | 32,
                    ..
                }]
            )
            && edge.kind == cfg::EdgeKind::Jump
            && edge.resolution == cfg::Resolution::Block
            && edge.from_rva == last.rva
            && edge.target_rva == i.direct_target()
            && edge
                .target_rva
                .and_then(|t| u32::try_from(t).ok())
                .is_some_and(|pc| {
                    (start..block.end_rva).contains(&pc) && ssa.blocks.contains_key(&pc)
                })
            && a.discovery()
                .is_ok_and(|d| !d.gap_edge_in(block.end_rva, end))
    };
    // A single retained INT3 may also follow a direct jump to the entry
    // of a decoded external function. A separate tail contract must prove
    // the release and every successor. The byte is never a destination.
    let direct_tail = |block: &cfg::Block| {
        let (Some(last), [edge]) = (block.instructions.last(), block.edges.as_slice()) else {
            return false;
        };
        let i = &last.instruction;
        i.flow == Flow::Jump
            && i.mnemonic == "jmp"
            && i.modifier.is_none()
            && matches!(
                i.operands.as_slice(),
                [Operand::Relative {
                    encoded_bits: 32,
                    ..
                }]
            )
            && edge.kind == cfg::EdgeKind::Jump
            && edge.from_rva == last.rva
            && edge.target_rva == i.direct_target()
            && edge
                .target_rva
                .and_then(|t| u32::try_from(t).ok())
                .is_some_and(|pc| {
                    !(start..end).contains(&pc)
                        && match edge.resolution {
                            cfg::Resolution::OtherRange => {
                                a.map().lookup(pc).is_some_and(|r| r.range.begin_rva == pc)
                            }
                            cfg::Resolution::InferredEntry => {
                                a.discovery().is_ok_and(|d| d.candidates.contains_key(&pc))
                            }
                            _ => false,
                        }
                })
            && a.discovery()
                .is_ok_and(|d| !d.gap_edge_in(block.end_rva, end))
            && a.referenced_span(block.end_rva, end).is_ok_and(|v| !v)
    };
    // Exclude address-taken bytes even inside a multi-byte tile. The gap
    // check below also validates alignment and compares emitted bytes.
    let terminal_pad = |gap: &cfg::Span| {
        gap.end_rva == end
            && (1..=15).contains(&end.saturating_sub(gap.begin_rva))
            && (gap.begin_rva..end).all(|pc| !index.callers.address_taken(pc))
            && g.blocks.last().is_some_and(|b| {
                let ret = b.edges.is_empty()
                    && b.instructions.last().is_some_and(|l| {
                        l.instruction.flow == Flow::Return && l.instruction.mnemonic == "ret"
                    });
                b.end_rva == gap.begin_rva
                    && a.code_bytes(gap.begin_rva, end).is_ok_and(|bytes| {
                        (bytes == [0xcc] && (ret || direct_tail(b)))
                            || (end.is_multiple_of(16)
                                && !bytes.contains(&0xcc)
                                && (ret || local_jump(b)))
                    })
            })
    };
    ensure!(
        ssa.blocks.len() == g.blocks.len()
            && (!proofs.is_empty()
                || g.unvisited
                    .iter()
                    .all(|gap| interior_gap(start, end, gap) || terminal_pad(gap))),
        "incomplete relocation graph"
    );
    ssa.verify()?;
    // An anchored dynamic frame has no single constant stack delta.
    // Recheck its closed edges and exits under every allowed alignment.
    if aligned::call_certificate(index, g, u, ssa, frame)?.is_none() {
        super::partial::verify_links(index, g, ssa, frame, true)?;
    }
    let raw = a.code_bytes(start, end)?;
    let mut loads = BTreeMap::new();
    let mut gaps = g.unvisited.iter().peekable();
    if !g.unvisited.is_empty() || !proofs.is_empty() {
        // Check every gap against the source, including any final pad.
        a.preserved_dispatch_bytes(g, proofs)?;
        let mut expected = raw.to_vec();
        for (&site, &p) in proofs {
            let b = &g.blocks[g
                .blocks
                .binary_search_by_key(&site, |b| b.begin_rva)
                .ok()
                .context("missing relocation dispatch")?];
            let load = p
                .image_load
                .context("unsupported relocation table format")?;
            ensure!(
                loads.insert(load, p.table).is_none(),
                "duplicate relocation load"
            );
            let slots = a
                .inline_slots(g, p)
                .context("unverified inline relocation slots")?;
            if let Some((pc, _)) = p.remap {
                ensure!(
                    loads.insert(pc, p.table + 4 * slots.len() as u32).is_none(),
                    "duplicate remap"
                );
            }
            let targets: BTreeSet<_> = slots.iter().copied().collect();
            ensure!(
                !targets.is_empty()
                    && b.edges.len() == targets.len()
                    && b.edges.iter().all(|e| e.kind == cfg::EdgeKind::Jump
                        && e.resolution == cfg::Resolution::Block
                        && e.target_rva
                            .and_then(|t| u32::try_from(t).ok())
                            .is_some_and(|t| targets.contains(&t))),
                "relocation dispatch mismatch"
            );
            let plan = repair::plan(index, layout, b, load, &targets)?;
            plan.write(start, &mut expected)?;
            for (n, target) in slots.into_iter().enumerate() {
                let pos = (p.table - start) as usize + 4 * n;
                plan.verify(out, delta, b, load, p.table + 4 * n as u32, target)?;
                let moved = plan
                    .target(p.table + 4 * n as u32, target)
                    .checked_add(delta)
                    .context("relocated case overflow")?;
                expected[pos..pos + 4].copy_from_slice(&moved.to_le_bytes());
            }
        }
        for gap in &g.unvisited {
            let span = (gap.begin_rva - start) as usize..(gap.end_rva - start) as usize;
            ensure!(
                out.bytes[span.clone()] == expected[span],
                "changed relocation table or padding"
            );
        }
    }
    let mut offset = 0;
    let mut count = 0;
    for l in g.instructions() {
        let pc = l.rva;
        let i = &l.instruction;
        if let Some(gap) = gaps.next_if(|r| r.begin_rva == start + offset as u32) {
            offset = (gap.end_rva - start) as usize;
        }
        ensure!(
            start.checked_add(u32::try_from(offset)?) == Some(pc),
            "gap in relocation"
        );
        let next = offset + usize::from(i.len);
        let bytes = out.bytes.get(offset..next).context("short relocation")?;
        let original = &raw[offset..next];
        let moved = volcanica_x64::decode_slot(bytes, pc + delta)?;
        let mut expected = i.clone();
        let mut fixup = None;
        if let Some(table) = loads.remove(&pc) {
            let [_, Operand::Memory { displacement, .. }] = expected.operands.as_mut_slice() else {
                bail!("missing image table operand")
            };
            ensure!(u32::try_from(*displacement)? == table, "wrong source table");
            *displacement = i32::try_from(table.checked_add(delta).context("table overflow")?)?;
            fixup = Some((*displacement, 0usize));
        }
        for op in &mut expected.operands {
            match op {
                Operand::Relative {
                    target_rva,
                    displacement,
                    encoded_bits,
                } => {
                    let target = u32::try_from(*target_rva)?;
                    if recursive_call(i, start) {
                        // verify_links checked the fresh call frame and continuation.
                        // Moving both ends leaves the entire rel32 instruction unchanged.
                        *target_rva = i64::from(out.begin_rva);
                    } else if i.flow == Flow::Call
                        || (i.flow == Flow::Jump && !ssa.blocks.contains_key(&target))
                    {
                        ensure!(
                            !(start..end).contains(&target) && *encoded_bits == 32,
                            "local or narrow relocated call"
                        );
                        *displacement = i32::try_from(i64::from(*displacement) - i64::from(delta))?;
                        ensure!(
                            fixup.replace((*displacement, 0usize)).is_none(),
                            "multiple relocation fields"
                        );
                    } else {
                        ensure!(
                            matches!(i.flow, Flow::Jump | Flow::Conditional)
                                && ssa.blocks.contains_key(&target),
                            "open relocated branch"
                        );
                        *target_rva += i64::from(delta);
                    }
                }
                Operand::Memory {
                    base: Some("rip"),
                    displacement,
                    address_bits: 64,
                    index: None,
                    segment: None,
                    ..
                } => {
                    let target = i64::from(pc) + i64::from(i.len) + i64::from(*displacement);
                    ensure!(
                        (0..i64::from(a.map().headers.image_size)).contains(&target)
                            && !(i64::from(start)..i64::from(end)).contains(&target),
                        "self or external RIP data"
                    );
                    *displacement = i32::try_from(i64::from(*displacement) - i64::from(delta))?;
                    ensure!(
                        fixup.replace((*displacement, 0usize)).is_none(),
                        "multiple relocation fields"
                    );
                }
                Operand::Memory {
                    base: Some("rip" | "eip"),
                    ..
                } => bail!("unsupported PC addressing"),
                Operand::Immediate { encoded_bits, .. } => {
                    if let Some((_, tail)) = &mut fixup {
                        *tail += usize::from(*encoded_bits) / 8;
                    }
                }
                _ => {}
            }
        }
        ensure!(moved == expected, "relocated instruction mismatch");
        if let Some((disp, tail)) = fixup {
            let at = bytes
                .len()
                .checked_sub(4 + tail)
                .context("relocation field outside slot")?;
            ensure!(
                bytes[..at] == original[..at]
                    && bytes[at..at + 4] == disp.to_le_bytes()
                    && bytes[at + 4..] == original[at + 4..],
                "unexpected relocation edit"
            );
        } else {
            ensure!(bytes == original, "unexpected slot edit");
        }
        offset = next;
        count += 1;
    }
    if let Some(gap) = gaps.next_if(|r| r.begin_rva == start + offset as u32) {
        offset = (gap.end_rva - start) as usize;
    }
    ensure!(
        gaps.next().is_none() && loads.is_empty() && offset == raw.len() && count == out.encoded,
        "incomplete relocation stream"
    );
    Ok(())
}
/// Audit instruction slots and runtime ownership of an append-only copy.
/// This proves neither caller contracts nor initialization. Only compile()
/// can promote an independently checked fragment into a compiled range.
impl RangeCompiler<'_, '_> {
    pub(super) fn relocation_layout(
        &self,
        row: volcanica_core::unwind::RuntimeFunction,
    ) -> Result<crate::structural::StructuralIr<'_>> {
        let image = self.structural_image();
        let layout = image.fixed_layout(row.begin_rva).or_else(|err| {
            if err.to_string().contains("unverified landing call") {
                image.relocated_calls(row.begin_rva)
            } else if err.to_string() == "incomplete decode" {
                image.relocated_slots(row.begin_rva)
            } else {
                Err(err)
            }
        })?;
        ensure!(
            layout.open_tables.is_empty() && layout.terminal_site().is_none(),
            "open relocation layout"
        );
        if !layout.has_region_roots() {
            return Ok(layout);
        }
        // Rebuild with real dispatch edges so each case inherits the
        // predecessor frame and must pass entry-reachability verification.
        let closed = image.connected_switch(row)?;
        ensure!(
            closed
                .graph()
                .instructions()
                .map(|l| l.rva)
                .eq(layout.graph().instructions().map(|l| l.rva)),
            "changed relocation partition"
        );
        Ok(closed)
    }

    pub fn verify_relocation_slots(
        &self,
        entry: u32,
        out: &crate::structural::Fragment,
    ) -> Result<()> {
        let a = self.image_analyzer();
        let row = a
            .map()
            .lookup(entry)
            .filter(|r| r.range.begin_rva == entry)
            .context("missing relocation owner")?;
        ensure!(
            !a.map()
                .lookup(row.range.end_rva)
                .and_then(|n| n.unwind.as_ref())
                .is_some_and(|n| n.chain == Some(row.range)),
            "grouped relocation"
        );
        let mut layout = self.relocation_layout(row.range)?;
        layout.relocated_forms = true;
        let g = layout.graph();
        let u = row.unwind.as_ref().context("missing unwind")?;
        let f = super::fixed::lift_relocated(g)?;
        let setup = if layout.has_region_roots() {
            None
        } else {
            homes::physical_setup(g, u)
        };
        let u = setup.as_ref().unwrap_or(u);
        let aligned = aligned::prove(self, g, u, &f)?.filter(|cert| cert.conditional.is_some());
        let (_, _, frame) = self.emit_regions(
            &layout,
            &f.blocks,
            u,
            (
                None,
                None,
                aligned.as_ref(),
                homes::relocated_frame(&layout, u),
            ),
            out.begin_rva,
            None,
        )?;
        verify_relocation(self, &layout, &f, &frame, out)
    }
}
