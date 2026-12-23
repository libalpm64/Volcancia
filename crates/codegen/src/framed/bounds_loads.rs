//! Backward address slice. Image addresses and numeric offsets have
//! different types. A stack spill preserves the type only on an exact,
//! unaliased full-width round trip on every incoming path.
use super::*;
enum Value {
    Image(u32),
    Number(u64),
}

pub(super) fn zero_guard(b: &cfg::Block, index: u8, low: bool) -> Option<u64> {
    let [.., test, j] = b.instructions.as_slice() else {
        return None;
    };
    let i = &test.instruction;
    if i.modifier.is_some() || j.instruction.modifier.is_some() || j.instruction.mnemonic != "jne" {
        return None;
    }
    let [r @ Register { bits, .. }, v] = i.operands.as_slice() else {
        return None;
    };
    if reg_num(*r) != Some(index) || !(*bits == 64 || low && *bits == 32) {
        return None;
    }
    (i.mnemonic == "test" && r == v || i.mnemonic == "cmp" && matches!(v, Immediate { raw: 0, .. }))
        .then_some(0)
}

pub(super) fn integer(
    image: &RangeCompiler<'_, '_>,
    prior: &[cfg::Located],
    pos: usize,
    mem: Operand,
    budget: &mut usize,
) -> Option<u64> {
    match load(image, prior, pos, mem, budget, 0)? {
        Value::Number(n) => Some(n),
        _ => None,
    }
}

// Extend only a failed local slice. Walk every direct predecessor and
// require agreement before a reloaded slot can constrain a frame address.
// A call, unknown store or partial overlap still stops the local slice.
pub(super) fn across(
    image: &RangeCompiler<'_, '_>,
    g: &cfg::Graph,
    b: &cfg::Block,
    suffix: &[cfg::Located],
    mem: Operand,
    budget: &mut usize,
    depth: u8,
) -> Option<u64> {
    if depth >= 8 || suffix.len() > 64 || b.begin_rva == g.range.begin_rva || g.exception.is_some()
    {
        return None;
    }
    let mut agreed = None;
    for p in &g.blocks {
        *budget = budget.checked_sub(1 + p.edges.len())?;
        for edge in &p.edges {
            if edge.resolution == Resolution::Indirect && edge.kind != EdgeKind::Call {
                return None;
            }
            if edge.target_rva != Some(b.begin_rva.into()) {
                continue;
            }
            if edge.resolution != Resolution::Block
                || !matches!(
                    edge.kind,
                    EdgeKind::Fallthrough | EdgeKind::Taken | EdgeKind::Jump
                )
            {
                return None;
            }
            let (last, rest) = p.instructions.split_last()?;
            let i = &last.instruction;
            let prefix = match i.flow {
                Flow::Jump | Flow::Conditional
                    if i.mnemonic.starts_with('j') && i.modifier.is_none() =>
                {
                    rest
                }
                Flow::Next => p.instructions.as_slice(),
                _ => return None,
            };
            let prefix = &prefix[prefix.len().saturating_sub(64)..];
            *budget = budget.checked_sub(prefix.len() + suffix.len())?;
            let path = [prefix, suffix].concat();
            let val = integer(image, &path, path.len() - 1, mem, budget)
                .or_else(|| across(image, g, p, &path, mem, budget, depth + 1))?;
            if agreed.is_some_and(|old| old != val) {
                return None;
            }
            agreed = Some(val);
        }
    }
    agreed
}

fn reg(
    image: &RangeCompiler<'_, '_>,
    prior: &[cfg::Located],
    mut r: u8,
    budget: &mut usize,
    depth: u8,
) -> Option<Value> {
    if depth > 8 || r == 4 {
        return None;
    }
    for (n, l) in prior.iter().enumerate().rev().take(64) {
        *budget = budget.checked_sub(1)?;
        let i = &l.instruction;
        if !simple(i) {
            return None;
        }
        if matches!(i.mnemonic, "test" | "cmp" | "nop") || reg_num(*i.operands.first()?) != Some(r)
        {
            continue;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            ("lea", [Register { bits: 64, .. }, base_mem!("rip", displacement, _)]) => {
                return Some(Value::Image(
                    l.rva
                        .checked_add(i.len.into())?
                        .checked_add_signed(*displacement)?,
                ));
            }
            ("mov", [Register { bits: 64, .. }, src @ Register { bits: 64, .. }]) => {
                r = gpr(*src)?;
                if r == 4 {
                    return None;
                }
            }
            ("mov", [Register { bits: 32 | 64, .. }, Immediate { raw, .. }])
                if *raw <= i32::MAX as u64 =>
            {
                return Some(Value::Number(*raw));
            }
            ("mov", [Register { bits: 32 | 64, .. }, mem @ Memory { .. }]) => {
                return load(image, prior, n, *mem, budget, depth + 1);
            }
            _ => return None,
        }
    }
    None
}
fn simple(i: &Decoded) -> bool {
    i.modifier.is_none()
        && i.flow == Flow::Next
        && matches!(
            i.mnemonic,
            "mov"
                | "lea"
                | "movzx"
                | "movsx"
                | "movsxd"
                | "test"
                | "cmp"
                | "nop"
                | "add"
                | "sub"
                | "xor"
                | "and"
                | "or"
                | "inc"
                | "dec"
        )
}

fn load(
    image: &RangeCompiler<'_, '_>,
    prior: &[cfg::Located],
    pos: usize,
    mem: Operand,
    budget: &mut usize,
    depth: u8,
) -> Option<Value> {
    if depth > 8 {
        return None;
    }
    let base_mem!(base, displacement, bits @ (32 | 64)) = mem else {
        return None;
    };
    let l = &prior[pos];
    let before = &prior[..pos];
    if base != "rsp" {
        let origin = if base == "rip" {
            l.rva.checked_add(l.instruction.len.into())?
        } else {
            let Value::Image(rva) = reg(
                image,
                before,
                integer_view(base, 64)?.0 as u8,
                budget,
                depth + 1,
            )?
            else {
                return None;
            };
            rva
        };
        let addr = origin.checked_add_signed(displacement)?;
        let mut word = image.constant_word(addr)? as u32 as u64;
        if bits == 64 {
            word |= (image.constant_word(addr.checked_add(4)?)? as u32 as u64) << 32;
        }
        return Some(Value::Number(word));
    }
    let end = displacement.checked_add(i32::from(bits / 8))?;
    for (n, l) in before.iter().enumerate().rev().take(64) {
        *budget = budget.checked_sub(1)?;
        let i = &l.instruction;
        if !simple(i) {
            return None;
        }
        if matches!(i.mnemonic, "test" | "cmp" | "nop") {
            continue;
        }
        let dst = i.operands.first()?;
        if reg_num(*dst) == Some(4) {
            return None;
        }
        let Memory {
            base,
            index,
            segment,
            address_bits,
            displacement: off,
            bits: w,
            ..
        } = dst
        else {
            continue;
        };
        if *base != Some("rsp")
            || index.is_some()
            || segment.is_some()
            || *address_bits != 64
            || *w == 0
        {
            return None;
        }
        if *off >= end || off.checked_add(i32::from(w / 8))? <= displacement {
            continue;
        }
        if *off != displacement || *w != bits || i.mnemonic != "mov" {
            return None;
        }
        return match i.operands.get(1)? {
            Immediate { raw, .. } if *raw <= i32::MAX as u64 => Some(Value::Number(*raw)),
            src @ Register { bits: 64, .. } => {
                reg(image, &before[..n], gpr(*src)?, budget, depth + 1)
            }
            _ => None,
        };
    }
    None
}
