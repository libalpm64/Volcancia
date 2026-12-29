//! Turn a stabilized index into a precise private byte footprint. The
//! instruction and its SSA effects stay indexed. Only the verification
//! event is normalized, then replayed by the fixed frame checker.
use super::*;

// Only an explicit register result and one typed memory source. Exclude
// implicit RDX:RAX products and memory destinations. The caller proves
// the entire private byte interval before applying ordinary slot checks.
pub(super) fn scalar_read(i: &Decoded) -> bool {
    let [
        dst @ Operand::Register { bits: width, .. },
        Operand::Memory {
            bits: bits @ (32 | 64),
            base: Some("rsp" | "rbp"),
            index: Some(_),
            address_bits: 64,
            segment: None,
            ..
        },
        rest @ ..,
    ] = i.operands.as_slice()
    else {
        return false;
    };
    i.flow == Flow::Next
        && i.modifier.is_none()
        && ((ops::scalar_sse(i.mnemonic) && rest.is_empty())
            || (i.mnemonic == "imul"
                && width == bits
                && reg_num(*dst).is_some()
                && matches!(rest, [] | [Operand::Immediate { .. }])))
}

pub(super) fn private_singleton(
    frame: &Frame,
    rsp_offset: i32,
    bits: u16,
    scale: u8,
    (lo, hi): (u64, u64),
) -> Option<i32> {
    let (shift, 0) = private_span(frame, rsp_offset, bits, scale, (lo, hi))? else {
        return None;
    };
    Some(shift)
}

// The full hull, including any holes in a strided index, is charged as
// a read. Never credit a write based on a non-singleton footprint.
pub(super) fn private_span(
    frame: &Frame,
    rsp_offset: i32,
    bits: u16,
    scale: u8,
    (lo, hi): (u64, u64),
) -> Option<(i32, u32)> {
    if lo > hi || !matches!(scale, 1 | 2 | 4 | 8) || !matches!(bits, 8 | 16 | 32 | 64 | 128) {
        return None;
    }
    let shift = i32::try_from(lo.checked_mul(u64::from(scale))?).ok()?;
    let start = u32::try_from(rsp_offset.checked_add(shift)?).ok()?;
    let extra = u32::try_from((hi - lo).checked_mul(u64::from(scale))?).ok()?;
    let bytes = u32::from(bits / 8).checked_add(extra)?;
    u16::try_from(bytes).ok()?;
    let end = start.checked_add(bytes)?;
    (end <= frame.usable()).then_some((shift, extra))
}

pub(super) fn event(frame: &Frame, loc: &cfg::Located, shift: i32, extra: u32) -> Result<Access> {
    let mut low = cfg::Located {
        rva: loc.rva,
        instruction: loc.instruction.clone(),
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

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_indexed.rs"]
mod tests;
