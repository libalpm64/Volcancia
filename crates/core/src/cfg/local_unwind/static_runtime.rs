//! Static CRT local unwind. Keep both helpers at their original addresses.
//! Only the owner's continuation and the protected intervals move.
use super::super::ScopeAction;
use super::*;
use anyhow::{Context, Result, ensure};

fn fixed<'a>(
    a: &'a Analyzer<'_>,
    pc: u32,
    n: u32,
    unwind: &[u8],
    stable: &impl Fn(u32, u32) -> bool,
) -> Option<&'a [u8]> {
    let row = a.map().lookup(pc)?.range;
    let end = pc.checked_add(n)?;
    let x = row.unwind_rva;
    if row.begin_rva != pc
        || row.end_rva != end
        || !stable(pc, end)
        || !stable(x, x.checked_add(u32::try_from(unwind.len()).ok()?)?)
        || a.pe.readonly_data(x, unwind.len())? != unwind
    {
        return None;
    }
    a.pe.rx_bytes(pc, end)
}

// The only variable field in either helper is the direct call displacement.
fn target(base: u32, code: &[u8], prefix: &[u8], suffix: &[u8]) -> Option<u32> {
    let field = code
        .strip_prefix(prefix)?
        .strip_suffix(suffix)?
        .strip_prefix(&[0xe8])?;
    base.checked_add(u32::try_from(prefix.len()).ok()?)?
        .checked_add(5)?
        .checked_add_signed(i32::from_le_bytes(field.try_into().ok()?))
}

fn unwind_call(pc: u32, code: &[u8]) -> Option<u32> {
    target(
        pc,
        code,
        &[
            0x48, 0x81, 0xec, 0xd8, 4, 0, 0, 0x4d, 0x33, 0xc0, 0x4d, 0x33, 0xc9, 0x48, 0x89, 0x64,
            0x24, 32, 0x4c, 0x89, 0x44, 0x24, 40,
        ],
        &[0x48, 0x81, 0xc4, 0xd8, 4, 0, 0, 0xc3],
    )
}

fn release_call(pc: u32, code: &[u8], slot: u8) -> Option<u32> {
    target(
        pc,
        code,
        &[
            0x40, 0x55, 0x48, 0x83, 0xec, 32, 0x48, 0x8b, 0xea, 0x48, 0x8b, 0x4d, slot,
        ],
        &[0x90, 0x48, 0x83, 0xc4, 32, 0x5d, 0xc3, 0xcc],
    )
}

// RCX and RDX pass through unchanged. R8, R9 and HistoryTable are null.
// ContextRecord points at the private allocation of this exact wrapper.
pub(super) fn wrapper(a: &Analyzer<'_>, pc: u32, stable: &impl Fn(u32, u32) -> bool) -> Option<()> {
    let code = fixed(a, pc, 36, &[1, 7, 2, 0, 7, 1, 0x9b, 0], stable)?;
    named_import(
        a,
        unwind_call(pc, code)?,
        "KERNEL32.dll",
        "RtlUnwindEx",
        stable,
    )?;
    Some(())
}

// Prove that the cleanup reloads the argument saved in its parent's
// home area and only releases the embedded critical section.
fn release(
    a: &Analyzer<'_>,
    action: u32,
    slot: u8,
    stable: &impl Fn(u32, u32) -> bool,
) -> Option<()> {
    let code = fixed(a, action, 26, &group::CUnwindGroup::ACTION_UNWIND, stable)?;
    let adapter = release_call(action, code, slot)?;
    let jump = adapter.checked_add(5)?;
    if a.pe.rx_bytes(adapter, jump)? != [0x48, 0x83, 0xc1, 48, 0x48]
        || !stable(adapter, jump)
        || (adapter..jump).any(|p| a.map().lookup(p).is_some())
    {
        return None;
    }
    named_import(a, jump, "KERNEL32.dll", "LeaveCriticalSection", stable)?;
    Some(())
}

// The establisher is 56 bytes below the incoming RSP after pushing
// RDI and allocating 48 bytes. The argument and saved RBX cannot alias.
fn release_home(code: &[u8], unwind: &[u8]) -> Option<u8> {
    let [0x48, 0x89, 0x5c, 0x24, save, ..] = code else {
        return None;
    };
    let arg = match code.get(5..10)? {
        [0x48, 0x89, 0x4c, 0x24, 8] => 8,
        [0x48, 0x89, 0x54, 0x24, 16] => 16,
        _ => return None,
    };
    if !matches!(*save, 8 | 16 | 24 | 32)
        || *save == arg
        || code.get(10..20)? != [0x57, 0x48, 0x83, 0xec, 48, 0x48, 0x89, 0x64, 0x24, 32]
    {
        return None;
    }
    let saved = (56 + save) / 8;
    (unwind == [17, 15, 4, 0, 15, 0x34, saved, 0, 15, 0x52, 11, 0x70]).then_some(56 + arg)
}

pub(super) fn owner(
    a: &Analyzer<'_>,
    g: &Graph,
    table: &ExceptionTable,
    stable: &impl Fn(u32, u32) -> bool,
) -> Result<u32> {
    let start = g.range.begin_rva;
    let [first, second] = table.ranges.as_slice() else {
        anyhow::bail!("expected two release scopes")
    };
    ensure!(
        first.end_offset < second.start_offset
            && first.action == second.action
            && first.landing_offset.is_none()
            && second.landing_offset.is_none(),
        "invalid release scopes"
    );
    // Reconstruct the original static personality proof independently of
    // any caller-supplied scopes on the expanded graph.
    let original = a.survey_graph(start)?;
    let (scopes, cookie) = a.static_c_proof(&original, stable)?;
    let handler = original
        .exception
        .as_ref()
        .and_then(|e| e.handler.as_ref())
        .context("missing static handler")?;
    ensure!(
        cookie.is_none()
            && !handler.dispatch
            && handler.unwind
            && handler.target_rva == table.handler_rva
            && scopes.len() == table.ranges.len(),
        "inconsistent static release table"
    );
    for (s, r) in scopes.iter().zip(&table.ranges) {
        let ScopeAction::Finally { routine_rva } = s.action else {
            anyhow::bail!("expected release action")
        };
        ensure!(
            s.begin_rva.checked_sub(start) == Some(r.start_offset)
                && s.end_rva.checked_sub(start) == Some(r.end_offset)
                && routine_rva == r.action,
            "changed release scope"
        );
    }
    let code =
        a.pe.rx_bytes(start, g.range.end_rva)
            .context("missing static owner")?;
    let record = g.range.unwind_rva.context("missing release unwind")?;
    let unwind =
        a.pe.readonly_data(record, 12)
            .context("invalid release record")?;
    let slot = release_home(code, unwind).context("invalid release home")?;
    for l in g.instructions().filter(|l| l.rva >= start + 20) {
        for operand in &l.instruction.operands {
            if let Operand::Memory {
                base: Some("rsp" | "esp"),
                displacement,
                bits,
                ..
            } = operand
            {
                let lo = i64::from(*displacement);
                ensure!(
                    l.instruction.mnemonic != "lea"
                        && (lo + i64::from((*bits / 8).max(1)) <= i64::from(slot)
                            || lo >= i64::from(slot) + 8),
                    "overlapping release home"
                );
            }
        }
    }
    release(a, first.action, slot, stable).context("invalid release action")?;
    Ok(first.action)
}

#[cfg(test)]
#[path = "../../../../../tests/unit/core/static_runtime.rs"]
mod tests;
