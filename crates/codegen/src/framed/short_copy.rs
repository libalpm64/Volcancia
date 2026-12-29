//! A counted adapter can pass a clipped byte count to a small-copy
//! dispatch. Prove the complete count hull, never the general copy loop.
use super::*;

// Only the low dword of incoming R8 is bounded. Propagate unsigned
// maxima along the sole path to the call. All other definitions kill
// their destination. CMP/CMOVB can narrow a bound, never enlarge it.
fn maximum<'a>(code: impl Iterator<Item = &'a cfg::Located>, cap: u8) -> Option<u8> {
    let mut max = [None::<u8>; 16];
    let mut incoming = true;
    let mut cmp = None;
    for loc in code {
        let i = &loc.instruction;
        if i.modifier.is_some() {
            return None;
        }
        let prior = cmp.take();
        if i.flow == Flow::Conditional && i.mnemonic.starts_with('j') {
            continue;
        }
        if i.flow != Flow::Next {
            return None;
        }
        let ops = i.operands.as_slice();
        if i.mnemonic == "cmp" {
            if let [
                lhs @ Register { bits: 64, .. },
                rhs @ Register { bits: 64, .. },
            ] = ops
            {
                cmp = Some((reg(*lhs)?, reg(*rhs)?));
            }
            continue;
        }
        if i.mnemonic == "push" {
            continue;
        }
        if !matches!(
            i.mnemonic,
            "mov" | "movsxd" | "lea" | "and" | "sub" | "cmovb"
        ) {
            return None;
        }
        let [dst, src] = ops else { return None };
        if matches!(dst, Memory { .. }) {
            continue;
        }
        let out = reg(*dst)?;
        let limit = match (i.mnemonic, dst, src) {
            (
                "movsxd",
                Register { bits: 64, .. },
                Register {
                    name: "r8d",
                    bits: 32,
                },
            ) if incoming => Some(cap),
            ("mov", Register { bits: 64, .. }, Register { bits: 64, .. }) => max[reg(*src)?],
            ("cmovb", Register { bits: 64, .. }, Register { bits: 64, .. }) => {
                let (left, right) = prior?;
                if left != reg(*src)? {
                    return None;
                }
                // Taken implies left < right (unsigned). A non-taken
                // move keeps the old value, which must also be bounded.
                Some(max[out]?.max(max[right]?))
            }
            (
                "lea",
                Register { bits: 64, .. },
                Memory {
                    base: Some(base),
                    index: Some(index),
                    scale: 1,
                    displacement: 0,
                    address_bits: 64,
                    segment: None,
                    ..
                },
            ) if base == index => max[integer_view(base, 64)?.0]?.checked_mul(2),
            _ => None,
        };
        if out == 8 {
            incoming = false;
        }
        max[out] = if out == 4 { None } else { limit };
    }
    max[8].filter(|n| *n <= 16)
}

// Check the exact short cases, including their register bindings. All
// reads must precede any stores so overlap cannot change the source.
fn case(mut bytes: &[u8], n: u8) -> Option<usize> {
    if n > 16 {
        return None;
    }
    // The full-width case is one unaligned load, store and return.
    if n == 16 {
        return bytes
            .starts_with(&[0xf3, 0x0f, 0x6f, 0x02, 0xf3, 0x0f, 0x7f, 0x00, 0xc3])
            .then_some(9);
    }
    let mut used = 0;
    let mut loaded = [None; 16];
    let mut read = 0u16;
    let mut written = 0u16;
    let full = ((1u32.checked_shl(n.into())?) - 1) as u16;
    for _ in 0..=8 {
        let i = volcanica_x64::decode_typed(bytes, 0).ok()?;
        used += usize::from(i.len);
        bytes = bytes.get(usize::from(i.len)..)?;
        if i.modifier.is_some() {
            return None;
        }
        if i.mnemonic == "ret" && i.len == 1 {
            return (read == full && written == full).then_some(used);
        }
        if i.flow != Flow::Next {
            return None;
        }
        // Some schedules copy the original destination back to RCX.
        if read == full
            && written == full
            && i.mnemonic == "mov"
            && matches!(
                i.operands.as_slice(),
                [
                    Register {
                        name: "rcx",
                        bits: 64
                    },
                    Register {
                        name: "r11",
                        bits: 64
                    }
                ]
            )
        {
            continue;
        }
        let (load, r, at, bits) = match (i.mnemonic, i.operands.as_slice()) {
            (
                "mov" | "movzx",
                [
                    dst @ Register { bits: 32 | 64, .. },
                    base_mem!("rdx", at, bits),
                ],
            ) => (true, *dst, *at, *bits),
            (
                "mov",
                [
                    base_mem!("rax", at, bits),
                    src @ Register { bits: width, .. },
                ],
            ) if bits == width => (false, *src, *at, *bits),
            _ => return None,
        };
        let id = reg(r)?;
        if !matches!(id, 1 | 8 | 9 | 10)
            || !matches!(bits, 8 | 16 | 32 | 64)
            || at < 0
            || at.checked_add(i32::from(bits / 8))? > i32::from(n)
        {
            return None;
        }
        if let Register {
            name: "ah" | "ch" | "dh" | "bh",
            ..
        } = r
        {
            return None;
        }
        let mask = ((1u16 << (bits / 8)) - 1) << at;
        if load {
            if written != 0 || read & mask != 0 {
                return None;
            }
            read |= mask;
            loaded[id] = Some(mask);
        } else {
            if loaded[id] != Some(mask) || written & mask != 0 {
                return None;
            }
            written |= mask;
        }
    }
    None
}

fn dispatch<'a>(target: u32, max: u8, read: impl Fn(u32, u32) -> Option<&'a [u8]>) -> Option<()> {
    // MOV R11,RCX / MOV R10,RDX / CMP R8,16 / JBE short
    let start = read(target, 16)?;
    if max > 16
        || start[..12]
            != [
                0x4c, 0x8b, 0xd9, 0x4c, 0x8b, 0xd2, 0x49, 0x83, 0xf8, 16, 0x0f, 0x86,
            ]
    {
        return None;
    }
    let short = target
        .checked_add(16)?
        .checked_add_signed(i32::from_le_bytes(start[12..].try_into().ok()?))?;
    // RAX is the destination. R9 is the image base. The table holds
    // zero-extended RVAs and can be unaligned within the RX section.
    let code = read(short, 23)?;
    if code[..6] != [0x48, 0x8b, 0xc1, 0x4c, 0x8d, 0x0d]
        || short
            .checked_add(10)?
            .checked_add_signed(i32::from_le_bytes(code[6..10].try_into().ok()?))?
            != 0
        || code[10..14] != [0x43, 0x8b, 0x8c, 0x81]
        || code[18..] != [0x49, 0x03, 0xc9, 0xff, 0xe1]
    {
        return None;
    }
    let table = u32::try_from(i32::from_le_bytes(code[14..18].try_into().ok()?)).ok()?;
    for n in 0..=max {
        let slot = table.checked_add(u32::from(n) * 4)?;
        let pc = u32::from_le_bytes(read(slot, 4)?.try_into().ok()?);
        case(read(pc, 48)?, n)?;
    }
    Some(())
}

pub(super) fn prove(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    cap: u8,
    source: Origin,
    budget: &mut usize,
) -> Option<(u32, u8)> {
    let Origin::Stack(at) = source else {
        return None;
    };
    let first = g.blocks.first()?;
    if first.begin_rva != g.range.begin_rva
        || g.exception.is_some()
        || g.blocks.len() > 64
        || g.edges()
            .any(|e| e.target_rva == Some(i64::from(first.begin_rva)))
        || g.instructions().any(|l| l.instruction.flow == Flow::Trap)
    {
        return None;
    }
    if first.instructions.last()?.instruction.flow != Flow::Conditional {
        return None;
    }
    let mut calls = g.blocks.iter().filter(|b| {
        b.instructions
            .last()
            .is_some_and(|l| l.instruction.flow == Flow::Call)
    });
    let b = calls.next()?;
    if calls.next().is_some() {
        return None;
    }
    let (call, setup) = b.instructions.split_last()?;
    let target = u32::try_from(call.instruction.direct_target()?).ok()?;
    let mut incoming = g
        .edges()
        .filter(|e| e.target_rva == Some(i64::from(b.begin_rva)));
    let edge = incoming.next()?;
    if incoming.next().is_some()
        || edge.from_rva != first.instructions.last()?.rva
        || edge.kind != cfg::EdgeKind::Taken
        || edge.resolution != cfg::Resolution::Block
    {
        return None;
    }
    let n = maximum(first.instructions.iter().chain(setup), cap)?;
    // The parent has already verified ownership in units of one byte
    // for homes and two bytes for private locals.
    if n > cap.checked_mul(if at < 0 { 2 } else { 1 })? {
        return None;
    }
    let remaining = budget.checked_sub(32 + 10 * usize::from(n))?;
    let fields = a.loader_fields().ok()?;
    let read = |pc: u32, len: u32| {
        let end = pc.checked_add(len)?;
        let span = pc.saturating_sub(7)..end;
        if fields
            .range(span.clone())
            .any(|(&r, &w)| r.saturating_add(w) > pc)
            || a.imports().range(span).next().is_some()
        {
            return None;
        }
        a.rx_code_bytes(pc, end)
    };
    for block in [first, b] {
        read(block.begin_rva, block.end_rva.checked_sub(block.begin_rva)?)?;
    }
    dispatch(target, n, read)?;
    *budget = remaining;
    Some((call.rva, n))
}

pub(super) fn applies(
    proof: Option<(u32, u8)>,
    pc: u32,
    source: Origin,
    state: &State,
    known: &Inputs,
) -> bool {
    let (Some((site, n)), Origin::Stack(start)) = (proof, source) else {
        return false;
    };
    site == pc
        && state[2] == source
        && [0, 1, 8, 9, 10, 11]
            .into_iter()
            .all(|r| state[r] == Origin::Other)
        && (0..i32::from(n)).all(|i| {
            start.checked_add(i).is_some_and(|at| {
                known
                    .0
                    .get(&(at >> 6))
                    .is_some_and(|bits| bits & (1u64 << (at & 63)) != 0)
            })
        })
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_short_copy.rs"]
mod framed_short_copy_tests;
