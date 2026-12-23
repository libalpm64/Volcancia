//! Exact-layout v2 records. Keep the original unwind RVA. Each epilogue
//! distance is relative to EndAddress, so neither its offset nor the range
//! length may change. Code before a POP suffix can include the frame release.
use super::*;
use std::ops::Range;
use volcanica_core::unwind::{Operation, UnwindInfo};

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
) -> Result<Vec<Range<usize>>> {
    let cookie = if let [row] = rows
        && u.handler_rva.is_some()
    {
        Some(a.region_cookie_handler(*row)?)
    } else {
        None
    };
    let handler = cookie.map(|c| c.handler_rva);
    ensure!(
        u.handler_rva == handler
            && u.chain.is_none()
            && (!u.epilogues.is_empty() || rows.len() > 1),
        "unsupported v2 handler, chain or missing epilogue"
    );
    let base = graph.range.begin_rva;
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
    let mut returns = BTreeSet::new();
    // Every distance belongs to the individual runtime row. Restores,
    // however, must undo the primary pushes, even in a child record.
    let mut lower = base;
    for n in 0..rows.len().max(1) {
        let (info, mut upper) = if let Some(row) = rows.get(n) {
            let member = a.map().lookup(row.begin_rva).context("missing v2 row")?;
            let info = member.unwind.as_ref().context("missing v2 unwind")?;
            ensure!(
                member.range == *row
                    && lower == row.begin_rva
                    && info.version == 2
                    && info.handler_rva == handler
                    && (n == 0
                        || (info.chain.is_some_and(|parent| rows[..n].contains(&parent))
                            && info.stack_bytes == 0
                            && info.codes.iter().all(|c| matches!(
                                c.op,
                                Operation::Save { .. } | Operation::SaveXmm { .. }
                            )))),
                "invalid v2 ownership"
            );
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
            spans.push((lower - base) as usize..(limit - base) as usize);
        }
        for ep in &info.epilogues {
            let start = ep.begin_rva;
            let end = start
                .checked_add(u32::from(ep.size))
                .context("v2 epilogue overflow")?;
            ensure!(
                start >= limit && start < end && end <= upper,
                "invalid v2 epilogue order or overlap"
            );
            upper = start;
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
            ensure!(
                last.rva == pc
                    && last.rva == end - 1
                    && last.instruction.mnemonic == "ret"
                    && last.instruction.len == 1
                    && last.instruction.operands.is_empty(),
                "unsupported v2 epilogue terminator"
            );
            returns.insert(last.rva);
            spans.push((start - base) as usize..(end - base) as usize);
        }
        lower = next;
    }
    ensure!(
        lower == graph.range.end_rva && !returns.is_empty(),
        "incomplete v2 group"
    );
    ensure!(
        graph
            .instructions()
            .all(|i| i.instruction.flow != Flow::Return || returns.contains(&i.rva)),
        "unlisted v2 return"
    );
    Ok(spans)
}
