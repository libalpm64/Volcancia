//! C dispatch filter with an established Win64 parent and a six-argument helper.
use super::*;

// Match the complete filter body. Offsets are relative to the completed
// establisher frame in RDX. Only the LEA and CALL take relative targets.
fn decode(code: &[u8], entry: u32, size: i32) -> Option<(u32, u32)> {
    let body = match code {
        [body @ .., 0xcc] => body,
        _ => code,
    };
    // Push RBP, allocate 48 bytes, copy RDX to RBP. Load the exception
    // record and status. Store pointer and status beyond the helper's
    // shadow space, then materialize its fourth register argument.
    if size < 0 || body.len() != 53
        || body[..26] != [
            0x40, 0x55, 0x48, 0x83, 0xec, 0x30, 0x48, 0x8b, 0xea,
            0x48, 0x8b, 0x01, 0x8b, 0x10, 0x48, 0x89, 0x4c, 0x24, 0x28,
            0x89, 0x54, 0x24, 0x20, 0x4c, 0x8d, 0x0d,
        ]
        // Reload R8, EDX and RCX from the three corresponding homes.
        || body[30..42] != [
            0x4c, 0x8b, 0x45, i8::try_from(size.checked_add(24)?).ok()? as u8,
            0x8b, 0x55, i8::try_from(size.checked_add(16)?).ok()? as u8,
            0x48, 0x8b, 0x4d, i8::try_from(size.checked_add(8)?).ok()? as u8, 0xe8,
        ]
        || body[46..] != [0x90, 0x48, 0x83, 0xc4, 0x30, 0x5d, 0xc3]
    {
        return None;
    }
    let relative = |at: usize| {
        let offset = i32::from_le_bytes(body[at..at + 4].try_into().ok()?);
        entry.checked_add(at as u32 + 4)?.checked_add_signed(offset)
    };
    Some((relative(26)?, relative(42)?))
}

fn supplied(fp: &Footprint) -> bool {
    // Only the low DWORD of argument five is initialized. Argument six
    // is the full pointer. Do not export these bytes as parent inputs.
    fp.required == (arguments::bytes(0, 4) | arguments::bytes(8, 8))
        && fp.resumes.is_empty()
        && fp.dispatches.is_empty()
        && matches!(fp.open.as_slice(), [ExternalTail { target: ExternalTarget::Slot { symbol:Some(name), .. }, .. }]
            if name.split_once('!').is_some_and(|(_,s)| s=="_seh_filter_dll") && register_import(name))
}

pub(super) fn verify(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    start: u32,
    action: u32,
    budget: &mut usize,
) -> Option<()> {
    let first = g.blocks.first()?;
    let n = first.instructions.partition_point(|l| l.rva < start);
    // These stores are checked against the parent's unwind setup. They
    // precede every protected PC. Home overlap is checked on all entries.
    let homes = homes::argument_events(first, n);
    if !homes::captures_entry(g)
        || frame.frame_pointer.is_some()
        || !frame.valid_call_frame()
        || ![(8, 8), (16, 4), (24, 8)].into_iter().all(|(slot, width)| {
            homes
                .iter()
                .any(|h| h.entry_offset == slot && h.bytes == width)
        })
    {
        return None;
    }
    let row = a.map().lookup(action)?;
    let end = row.range.end_rva;
    if row.range.begin_rva != action || !matches!(end.checked_sub(action)?, 53 | 54) {
        return None;
    }
    let (callback, helper) = decode(a.code_bytes(action, end).ok()?, action, frame.size())?;
    let helper = a.forwarding_end(helper).ok()?;
    let f = a.at(action).ok()?;
    *budget = budget.checked_sub(f.instructions().count())?;
    let unwind = row.unwind.as_ref()?;
    let prefix = Frame::checked_prefix(f.blocks.first()?.instructions.iter(), unwind, None).ok()?;
    if f.exception.is_some()
        || !f.issues.is_empty()
        || f.blocks.len() != 2
        || f.instructions().count() != 16
        || f.unvisited
            .iter()
            .any(|gap| gap.end_rva != end || gap.begin_rva != action + 53)
        || unwind.chain.is_some()
        || prefix.saved != [5]
        || prefix.size() != 56
        || prefix.frame_pointer.is_some()
        || !prefix.valid_call_frame()
        || a.map().lookup(callback)?.range.begin_rva != callback
        || a.map().lookup(helper)?.range.begin_rva != helper
    {
        return None;
    }
    // A nested walk without a compiler index rejects handlers and
    // unverified adapters, so it cannot re-enter this filter proof.
    let fp = walk_footprint(a, helper, budget, true, None, false).ok()?;
    if !supplied(&fp) {
        return None;
    }
    let stub = fp.open.first()?;
    if !checked_register_import(a.imports(), &stub.target) {
        return None;
    }
    let fields = a.loader_fields().ok()?;
    for (lo, hi) in [
        (g.range.begin_rva, g.range.end_rva),
        (action, end),
        (helper, a.map().lookup(helper)?.range.end_rva),
        (stub.site_rva, stub.site_rva.checked_add(6)?),
    ] {
        if fields
            .range(lo.saturating_sub(7)..hi)
            .any(|(&at, &len)| at.checked_add(len).is_none_or(|e| e > lo))
        {
            return None;
        }
    }
    Some(())
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/tail_filter.rs"]
mod tail_filter_tests;
