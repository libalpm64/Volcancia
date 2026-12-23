//! Bound indexed accesses in fixed bodies and MOV footprints in tail callees. This does
//! not prove initialization, or authorize moving any memory operation.
use super::*;
#[path = "bounds_loads.rs"]
mod loads;
use Operand::{Immediate, Memory, Register};

fn gpr(op: Operand) -> Option<u8> {
    match op {
        Register { bits: 64, .. } => reg_num(op),
        _ => None,
    }
}

// A fallthrough after CMP reg,limit and JA/JAE establishes an unsigned
// upper bound. If the comparison uses a temporary equal to index-1,
// wraparound at zero fails the guard. Only stores may intervene.
fn guard(b: &cfg::Block, index: u8, low: bool) -> Option<u64> {
    let [before @ .., cmp, branch] = b.instructions.as_slice() else {
        return None;
    };
    let j = &branch.instruction;
    let i = &cmp.instruction;
    if j.flow != Flow::Conditional
        || j.modifier.is_some()
        || i.mnemonic != "cmp"
        || i.modifier.is_some()
    {
        return None;
    }
    let [
        key,
        Immediate {
            raw, encoded_bits, ..
        },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    if *raw > i32::MAX as u64 || (*encoded_bits == 8 && *raw > 127) {
        return None;
    }
    let limit = match j.mnemonic {
        "ja" => *raw,
        "jae" => raw.checked_sub(1)?,
        _ => return None,
    };
    if low && matches!(key, Register { bits: 32, .. }) && reg_num(*key) == Some(index) {
        return Some(limit);
    }
    let k = gpr(*key)?;
    if k == index {
        return Some(limit);
    }
    for item in before.iter().rev() {
        let ins = &item.instruction;
        if ins.modifier.is_some() {
            return None;
        }
        match (ins.mnemonic, ins.operands.as_slice()) {
            ("mov", [Memory { .. }, _]) => continue,
            ("lea", [dst, base_mem!(base, -1, _)])
                if gpr(*dst) == Some(k) && integer_view(base, 64)?.0 == usize::from(index) =>
            {
                return limit.checked_add(1);
            }
            _ => return None,
        }
    }
    None
}

// A single edge can bound the value even when it crosses a merge.
// The caller still takes the maximum over every incoming path.
fn taken_limit(pred: &cfg::Block, index: u8, low: bool) -> Option<u64> {
    let [.., cmp, j] = pred.instructions.as_slice() else {
        return None;
    };
    let (i, branch) = (&cmp.instruction, &j.instruction);
    if branch.flow != Flow::Conditional || branch.modifier.is_some() || i.modifier.is_some() {
        return None;
    }
    let [r @ Register { bits, .. }, v] = i.operands.as_slice() else {
        return None;
    };
    if reg_num(*r) != Some(index) || !(*bits == 64 || (low && *bits == 32)) {
        return None;
    }
    if i.mnemonic == "test" && r == v && branch.mnemonic == "je" {
        return Some(0);
    }
    let Immediate {
        raw, encoded_bits, ..
    } = v
    else {
        return None;
    };
    if i.mnemonic != "cmp" || *raw > i32::MAX as u64 || (*encoded_bits == 8 && *raw > 127) {
        return None;
    }
    match branch.mnemonic {
        "je" | "jbe" => Some(*raw),
        "jb" => raw.checked_sub(1),
        _ => None,
    }
}

fn upper(
    g: &cfg::Graph,
    b: &cfg::Block,
    prior: &[cfg::Located],
    (mut index, mut low, image): (u8, bool, Option<&RangeCompiler<'_, '_>>),
    depth: u8,
    budget: &mut usize,
) -> Option<u64> {
    let extended = image.is_some();
    if depth > 8 {
        return None;
    }
    let mut scale = 1u64;
    for (pos, l) in prior.iter().enumerate().rev() {
        *budget = budget.checked_sub(1)?;
        let i = &l.instruction;
        if i.modifier.is_some() {
            return None;
        }
        if matches!(i.flow, Flow::Jump | Flow::Conditional) || i.mnemonic == "nop" {
            continue;
        }
        if !extended && matches!(i.mnemonic, "rol" | "ror" | "not" | "movsxd" | "movsx") {
            return None;
        }
        if !matches!(
            i.mnemonic,
            "mov"
                | "xor"
                | "inc"
                | "shl"
                | "lea"
                | "and"
                | "add"
                | "sub"
                | "movzx"
                | "movsxd"
                | "movsx"
                | "shr"
                | "rol"
                | "ror"
                | "not"
                | "cmp"
                | "test"
        ) {
            return None;
        }
        let dst = i.operands.first()?;
        if (extended && matches!(i.mnemonic, "cmp" | "test")) || reg_num(*dst) != Some(index) {
            continue;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            (
                "mov" | "movsxd" | "and",
                [
                    Register { bits: 32 | 64, .. },
                    mem @ Memory { bits: 32 | 64, .. },
                ],
            ) if extended => {
                let image = image?;
                let value = loads::integer(image, prior, pos, *mem, budget)
                    .or_else(|| loads::across(image, g, b, &prior[..=pos], *mem, budget, 0))?;
                if i.mnemonic == "movsxd" && value > i32::MAX as u64 {
                    return None;
                }
                return value.checked_mul(scale);
            }
            ("shr", [a @ Register { bits: 32 | 64, .. }, Immediate { raw, .. }]) if extended => {
                let narrow = matches!(a, Register { bits: 32, .. });
                // Count zero can preserve upper bits.
                if *raw == 0 || *raw >= if narrow { 32 } else { 64 } {
                    return None;
                }
                let max = upper(
                    g,
                    b,
                    &prior[..pos],
                    (index, narrow, image),
                    depth + 1,
                    budget,
                )?;
                return (max >> raw).checked_mul(scale);
            }
            ("mov", [Register { bits: 32, .. }, src @ Register { bits: 32, .. }]) if extended => {
                index = reg_num(*src)?;
                low = true;
            }
            ("and", [Register { bits: 32 | 64, .. }, src @ Register { bits, .. }]) if extended => {
                let cap = upper(
                    g,
                    b,
                    &prior[..pos],
                    (reg_num(*src)?, *bits == 32, image),
                    depth + 1,
                    budget,
                )?;
                return cap.checked_mul(scale);
            }
            // A 32-bit result clears the upper half. Negative masks
            // and sign-extended immediates are not unsigned caps.
            (
                "and" | "mov",
                [
                    Register { bits: 32 | 64, .. },
                    Immediate {
                        raw, encoded_bits, ..
                    },
                ],
            ) if extended && *raw <= i32::MAX as u64 && (*encoded_bits != 8 || *raw < 128) => {
                return raw.checked_mul(scale);
            }
            (
                "movzx",
                [
                    Register { bits: 32 | 64, .. },
                    Register { bits: 8, .. } | Memory { bits: 8, .. },
                ],
            ) if extended => return scale.checked_mul(255),
            ("xor", [a @ Register { bits: 32 | 64, .. }, c]) if a == c => return Some(0),
            ("shl", [a, Immediate { raw, .. }]) if gpr(*a).is_some() && *raw < 64 => {
                scale = scale.checked_mul(1u64 << raw)?
            }
            ("mov", [a, c]) if gpr(*a).is_some() => index = gpr(*c)?,
            _ => return None,
        }
    }
    if b.begin_rva == g.range.begin_rva {
        return None;
    }
    let mut max = None;
    for pred in &g.blocks {
        *budget = budget.checked_sub(1)?;
        for e in &pred.edges {
            if e.target_rva != Some(b.begin_rva.into()) {
                continue;
            }
            if e.resolution != Resolution::Block
                || !matches!(
                    e.kind,
                    EdgeKind::Jump | EdgeKind::Fallthrough | EdgeKind::Taken
                )
            {
                return None;
            }
            let bound = if extended && e.kind == EdgeKind::Taken {
                taken_limit(pred, index, low)
            } else if e.kind == EdgeKind::Fallthrough && pred.end_rva == b.begin_rva {
                guard(pred, index, low).or_else(|| {
                    extended
                        .then(|| loads::zero_guard(pred, index, low))
                        .flatten()
                })
            } else {
                None
            };
            let n = match bound {
                Some(n) => n,
                None => upper(
                    g,
                    pred,
                    &pred.instructions,
                    (index, low, image),
                    depth + 1,
                    budget,
                )?,
            };
            max = Some(n.max(max.unwrap_or(0)));
        }
    }
    max?.checked_mul(scale)
}

pub(super) fn private(frame: &Frame, g: &cfg::Graph, b: &cfg::Block, n: usize) -> bool {
    b.instructions[n].instruction.mnemonic == "mov" && extent(frame, g, b, n, None).is_some()
}

// Maximum extra displacement, in bytes. This does not prove the index
// takes every value, and it must never turn a may-write into a must-write.
pub(in crate::framed) fn extent(
    frame: &Frame,
    g: &cfg::Graph,
    b: &cfg::Block,
    n: usize,
    image: Option<&RangeCompiler<'_, '_>>,
) -> Option<u32> {
    let i = &b.instructions[n].instruction;
    if !(matches!(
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
    ) || slots::caller_vector_move(i.mnemonic))
        || i.modifier.is_some()
    {
        return None;
    }
    let Some(Memory {
        base: Some(base @ ("rsp" | "rbp")),
        index: Some(index),
        segment: None,
        address_bits: 64,
        displacement,
        scale,
        bits,
    }) = slots::memory_operand(i)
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
    let Some((reg, 0)) = integer_view(index, 64) else {
        return None;
    };
    if rsp_offset < 0
        || !matches!(bits, 8 | 16 | 32 | 64 | 128)
        || !matches!(scale, 1 | 2 | 4 | 8)
    {
        return None;
    }
    let mut budget = 65536;
    let extra = upper(
        g,
        b,
        &b.instructions[..n],
        (reg as u8, false, image),
        0,
        &mut budget,
    )?
    .checked_mul(scale.into())?;
    let end = extra.checked_add(rsp_offset as u64 + u64::from(bits / 8))?;
    (end <= u64::from(frame.usable())).then_some(extra as u32)
}
