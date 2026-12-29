//! Exact-layout v2 records. Keep the original unwind RVA. Each epilogue
//! distance is relative to EndAddress, so neither its offset nor the range
//! length may change. Code before a POP suffix can include the frame release.
use super::*;
use std::ops::Range;
use volcanica_core::cfg::{Edge, Located};
use volcanica_core::unwind::{Operation, UnwindInfo};

// A split child's delayed saves can straddle ordinary non-stack
// instructions. Permit only a trailing disp32 that the slot encoder
// independently rewrites and re-decodes against its exact destination.
fn secondary_disp32(loc: &Located, bytes: &[u8], edges: &[Edge], rows: &[RuntimeFunction]) -> bool {
    let i = &loc.instruction;
    if i.modifier.is_some()
        || usize::from(i.len) != bytes.len()
        || ![encode::encode, encode::anchored]
            .into_iter()
            .any(|emit| emit(i).is_ok_and(|source| source.bytes == bytes))
        || !matches!(volcanica_x64::decode_with_pc_field(bytes, loc.rva),
            Ok((ref source, Some(field))) if source == i && field + 4 == bytes.len())
    {
        return false;
    }
    let owns = |pc| rows.iter().any(|r| (r.begin_rva..r.end_rva).contains(&pc));
    match (i.flow, i.mnemonic, i.operands.as_slice()) {
        (Flow::Next, "mov" | "movzx" | "lea" | "cmp", [a, b]) => {
            let (mem, reg) = if i.mnemonic == "cmp" { (a, b) } else { (b, a) };
            let Operand::Memory {
                base: Some("rip"),
                index: None,
                segment: None,
                address_bits: 64,
                displacement,
                ..
            } = mem
            else {
                return false;
            };
            matches!(reg, Operand::Register {name,bits: bits @ (32 | 64)}
                if integer_view(name,*bits).is_some_and(|(r,_)|r!=4))
                && loc
                    .rva
                    .checked_add(i.len.into())
                    .and_then(|end| end.checked_add_signed(*displacement))
                    .is_some_and(|pc| !owns(pc))
        }
        (
            Flow::Conditional | Flow::Call,
            _,
            [
                Operand::Relative {
                    encoded_bits: 32,
                    target_rva,
                    ..
                },
            ],
        ) => {
            let Ok(pc) = u32::try_from(*target_rva) else {
                return false;
            };
            let (kind, resolution) = match bytes {
                [0xe8, _, _, _, _] if i.flow == Flow::Call && !owns(pc) => {
                    (EdgeKind::Call, Resolution::OtherRange)
                }
                [0x0f, 0x80..=0x8f, _, _, _, _] if i.flow == Flow::Conditional && owns(pc) => {
                    (EdgeKind::Taken, Resolution::Block)
                }
                _ => return false,
            };
            edges.iter().any(|e| {
                e.kind == kind
                    && e.from_rva == loc.rva
                    && e.target_rva == Some(*target_rva)
                    && e.resolution == resolution
            })
        }
        _ => false,
    }
}

pub(super) fn cookie_load(pc: u32, bytes: &[u8], target: u32) -> bool {
    let [0x48, 0x8b, 0x05, d0, d1, d2, d3, 0x48, 0x33, 0xc4] = bytes else {
        return false;
    };
    let disp = i32::from_le_bytes([*d0, *d1, *d2, *d3]);
    pc.checked_add(7)
        .and_then(|end| end.checked_add_signed(disp))
        == Some(target)
}

pub(super) fn verify(
    graph: &Graph,
    u: &UnwindInfo,
    a: &Analyzer<'_>,
    rows: &[RuntimeFunction],
    table: Option<&ExceptionTable>,
) -> Result<Vec<Range<usize>>> {
    // A scoped GS descriptor follows the last protected range. Use only
    // the proof retained by the checked C table, never its leading count
    // as a standalone stack slot. The remaining placement checks are shared.
    let cookie = if let Some(c) = table.and_then(ExceptionTable::c_cookie) {
        ensure!(
            rows.is_empty() && u.exception_handler && u.termination_handler,
            "invalid scoped v2 owner"
        );
        Some(c)
    } else if let [row, ..] = rows
        && u.handler_rva.is_some()
    {
        Some(if Packing::needed(rows) {
            a.split_cookie_descriptor(*row)?
        } else {
            a.region_cookie_handler(*row)?
        })
    } else {
        None
    };
    let handler = match (cookie, table) {
        (None, Some(t)) if rows.is_empty() => Some(t.native_v2_dispatch(a, graph)?),
        _ => cookie.map(|c| c.handler_rva),
    };
    ensure!(
        u.handler_rva == handler
            && u.chain.is_none()
            && (!u.epilogues.is_empty() || rows.len() > 1),
        "unsupported v2 handler, chain or missing epilogue"
    );
    let base = graph.range.begin_rva;
    let owns = |target: i64| {
        if rows.is_empty() {
            (i64::from(base)..i64::from(graph.range.end_rva)).contains(&target)
        } else {
            rows.iter()
                .any(|row| (i64::from(row.begin_rva)..i64::from(row.end_rva)).contains(&target))
        }
    };
    let prologue_end = base
        .checked_add(u.prologue_size.into())
        .context("v2 prologue overflow")?;
    ensure!(
        graph.unvisited.iter().all(|s| s.begin_rva >= prologue_end),
        "gap in v2 prologue"
    );
    let mut spans = Vec::with_capacity(u.epilogues.len() + 1);
    if let Some(c) = cookie {
        let offset = u.codes.first().context("missing cookie frame")?.end_offset;
        let start = base
            .checked_add(offset.into())
            .context("cookie PC overflow")?;
        let stop = start.checked_add(10).context("cookie load overflow")?;
        ensure!(
            stop <= prologue_end
                && !(base..graph.range.end_rva).contains(&c.cookie_rva)
                && graph
                    .instructions()
                    .any(|l| l.rva == start && l.instruction.len == 7)
                && cookie_load(start, a.code_bytes(start, stop)?, c.cookie_rva),
            "unverified v2 cookie load"
        );
        // Only this disp32 moves. The slot encoder re-decodes the RIP load
        // against the same cookie global, including after placement.
        spans.push(0..usize::from(offset) + 3);
        spans.push(usize::from(offset) + 7..usize::from(u.prologue_size));
    } else {
        spans.push(0..usize::from(u.prologue_size));
    }
    let mut pushed = Vec::new();
    for code in &u.codes {
        match code.op {
            Operation::Push { register } => pushed.push(register),
            Operation::MachineFrame { .. } => bail!("v2 machine frame"),
            _ => {}
        }
    }
    let mut terminators = BTreeSet::new();
    // Every distance belongs to the individual runtime row. Restores,
    // however, must undo the primary pushes, even in a child record.
    let mut lower = base;
    for n in 0..rows.len().max(1) {
        let (info, mut upper) = if let Some(row) = rows.get(n) {
            let member = a.map().lookup(row.begin_rva).context("missing v2 row")?;
            let info = member.unwind.as_ref().context("missing v2 unwind")?;
            ensure!(
                member.range == *row
                    && (lower == row.begin_rva || (n > 0 && lower < row.begin_rva))
                    && row.begin_rva < row.end_rva
                    && info.version == 2
                    // Children inherit the primary handler through their
                    // complete parent triple and may not own a second one.
                    && info.handler_rva == if n == 0 { handler } else { None }
                    && (n == 0
                        || (info.chain.is_some_and(|parent| rows[..n].contains(&parent))
                            && info.stack_bytes == 0
                            && info.codes.iter().all(|c| matches!(
                                c.op,
                                Operation::Save { .. } | Operation::SaveXmm { .. }
                            )))),
                "invalid v2 ownership"
            );
            // A separated child starts at its own BeginAddress. Spans
            // remain source-relative until the slot encoder packs them.
            lower = row.begin_rva;
            (info, row.end_rva)
        } else {
            (u, graph.range.end_rva)
        };
        let next = upper;
        let limit = lower
            .checked_add(info.prologue_size.into())
            .context("v2 row overflow")?;
        ensure!(
            limit <= upper
                && !graph
                    .unvisited
                    .iter()
                    .any(|gap| gap.begin_rva < limit && gap.end_rva > lower),
            "gap in v2 row setup"
        );
        if n > 0 && lower < limit {
            let mut pinned = lower;
            if Packing::needed(rows) {
                let first = graph.blocks.partition_point(|b| b.end_rva <= lower);
                for block in graph.blocks[first..]
                    .iter()
                    .take_while(|b| b.begin_rva < limit)
                {
                    for loc in block.instructions.iter().take_while(|l| l.rva < limit) {
                        let stop = loc
                            .rva
                            .checked_add(loc.instruction.len.into())
                            .context("v2 setup overflow")?;
                        // Never carve out a save or an instruction crossing
                        // a recorded save boundary, even for tied offsets.
                        if loc.rva >= pinned
                            && stop <= limit
                            && !info.codes.iter().any(|c| {
                                let end = u32::from(c.end_offset);
                                loc.rva - lower < end && end <= stop - lower
                            })
                            && secondary_disp32(
                                loc,
                                a.code_bytes(loc.rva, stop)?,
                                &block.edges,
                                rows,
                            )
                        {
                            spans.push((pinned - base) as usize..(stop - base - 4) as usize);
                            pinned = stop;
                        }
                    }
                }
            }
            if pinned < limit {
                spans.push((pinned - base) as usize..(limit - base) as usize);
            }
        }
        // Explicit offsets can list exits in either strict address order.
        // Check the highest address first to bound each complete terminator
        // by its neighbor. Never reorder the original unwind slots. A mixed
        // order, duplicate or overlap still fails the shrinking upper bound.
        let exits = &info.epilogues;
        let ascending = matches!(exits.as_slice(), [a,b,..] if a.begin_rva < b.begin_rva);
        for i in 0..exits.len() {
            let ep = &exits[if ascending { exits.len() - 1 - i } else { i }];
            let start = ep.begin_rva;
            let end = start
                .checked_add(u32::from(ep.size))
                .context("v2 epilogue overflow")?;
            ensure!(
                start >= limit && start < end && end <= upper,
                "invalid v2 epilogue order or overlap"
            );
            // A basic-block boundary can split the suffix. Walk the exact
            // consecutive instruction addresses, never bridge an undecoded byte.
            let blocks = &graph.blocks[graph.blocks.partition_point(|b| b.end_rva <= start)..];
            let mut code = blocks
                .iter()
                .flat_map(|b| b.instructions.iter())
                .skip_while(|i| i.rva < start);
            let mut pc = start;
            for &expected in &pushed {
                let op = code.next().context("short v2 restore sequence")?;
                ensure!(
                    op.rva == pc
                        && op.instruction.mnemonic == "pop"
                        && op.instruction.modifier.is_none()
                        && matches!(op.instruction.operands.as_slice(), [Operand::Register{name,bits:64}] if integer_view(name,64).is_some_and(|(id,_)|id==usize::from(expected))),
                    "v2 restore order or boundary"
                );
                pc = pc
                    .checked_add(u32::from(op.instruction.len))
                    .context("v2 restore overflow")?;
            }
            let last = code.next().context("missing v2 epilogue terminator")?;
            ensure!(last.rva == pc, "v2 terminator boundary");
            let i = &last.instruction;
            let stop = pc
                .checked_add(u32::from(i.len))
                .context("v2 tail overflow")?;
            // The descriptor may include just the first byte of a tail
            // transfer, or the full instruction. In either form the entire
            // transfer must lie in this row before the next epilogue.
            ensure!(
                stop <= upper && (end == pc + 1 || end == stop),
                "invalid v2 terminator extent"
            );
            let immutable = match i.flow {
                Flow::Return if i.mnemonic == "ret" && i.len == 1 && i.operands.is_empty() => 1,
                Flow::Jump if i.mnemonic == "jmp" && i.modifier.is_none() => {
                    let block = blocks
                        .iter()
                        .find(|b| b.end_rva == stop)
                        .context("missing v2 tail block")?;
                    let [edge] = block.edges.as_slice() else {
                        bail!("ambiguous v2 tail");
                    };
                    ensure!(
                        edge.from_rva == pc && edge.kind == EdgeKind::Jump,
                        "invalid v2 tail edge"
                    );
                    // Only the trailing disp32 can change. The slot encoder
                    // independently re-decodes its original destination. All
                    // frame release and caller obligations stay with SSA.
                    match (a.code_bytes(pc, stop)?, edge.resolution) {
                        ([0xe9, _, _, _, _], Resolution::OtherRange)
                            if edge.target_rva == i.direct_target()
                                && edge.target_rva.is_some_and(|t| !owns(t)) =>
                        {
                            1
                        }
                        ([0x48, 0xff, 0x25, _, _, _, _], Resolution::Indirect)
                            if edge
                                .slot_rva
                                .is_some_and(|slot| a.imports().contains_key(&slot)) =>
                        {
                            3
                        }
                        _ => bail!("unsupported v2 tail destination"),
                    }
                }
                _ => bail!("unsupported v2 epilogue terminator"),
            };
            upper = start;
            terminators.insert(pc);
            spans.push((start - base) as usize..(pc - base) as usize + immutable);
        }
        lower = next;
    }
    ensure!(
        lower == graph.range.end_rva && !terminators.is_empty(),
        "incomplete v2 group"
    );
    ensure!(
        graph
            .instructions()
            .all(|i| i.instruction.flow != Flow::Return || terminators.contains(&i.rva)),
        "unlisted v2 return"
    );
    Ok(spans)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/structural_unwind_v2.rs"]
mod tests;
