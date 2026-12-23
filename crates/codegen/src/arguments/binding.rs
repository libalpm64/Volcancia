//! Static call-site evidence through verified register definitions.
use super::*;
use Operand::Register;

// Do not use a transitive forwarding endpoint for conditional argument
// reads. An intermediate stub could have independent public callers.
pub(super) fn single_relay(pc: u32, code: &[u8], target: u32) -> bool {
    let [0xe9, d0, d1, d2, d3] = code else {
        return false;
    };
    pc.checked_add(5)
        .and_then(|next| next.checked_add_signed(i32::from_le_bytes([*d0, *d1, *d2, *d3])))
        == Some(target)
}

pub(super) fn materialized_entry(loc: &cfg::Located) -> Option<u32> {
    let i = &loc.instruction;
    let [Register { bits: 64, .. }, base_mem!("rip", disp, _)] = i.operands.as_slice() else {
        return None;
    };
    (i.mnemonic == "lea" && i.modifier.is_none() && i.flow == Flow::Next).then_some(())?;
    loc.rva
        .checked_add(u32::from(i.len))?
        .checked_add_signed(*disp)
}

pub(super) fn register_call(block: &cfg::Block) -> Option<(u32, u32, u32)> {
    let (call, earlier) = block.instructions.split_last()?;
    let inst = &call.instruction;
    if inst.flow != Flow::Call || inst.modifier.is_some() {
        return None;
    }
    let [op @ Register { bits: 64, .. }] = inst.operands.as_slice() else {
        return None;
    };
    let mut reg = reg_num(*op)?;
    for item in earlier.iter().rev().take(32) {
        let i = &item.instruction;
        if i.flow != Flow::Next || i.modifier.is_some() {
            return None;
        }
        match i.mnemonic {
            "test" | "cmp" | "nop" | "endbr64" => continue,
            "lea" | "mov" | "movzx" | "movsx" | "movsxd" | "and" | "add" | "sub" | "xor" | "or"
            | "inc" | "dec" => {}
            _ => return None,
        }
        if reg_num(*i.operands.first()?) != Some(reg) {
            continue;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            ("mov", [Register { bits: 64, .. }, src @ Register { bits: 64, .. }]) => {
                reg = reg_num(*src)?
            }
            ("lea", [Register { bits: 64, .. }, base_mem!("rip", displacement, _)]) => {
                let target = item
                    .rva
                    .checked_add(u32::from(i.len))?
                    .checked_add_signed(*displacement)?;
                return Some((target, call.rva, item.rva));
            }
            _ => return None,
        }
    }
    None
}

// A bound address is evidence for the call contract only. The machine
// instruction stays indirect. Stop at any unresolved entry, join or call.
pub(in crate::framed) fn reaching_call(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    b: &cfg::Block,
) -> Option<(u32, u32, u32)> {
    if let Some(site) = register_call(b) {
        return Some(site);
    }
    let (call, body) = b.instructions.split_last()?;
    let [r @ Register { bits: 64, .. }] = call.instruction.operands.as_slice() else {
        return None;
    };
    if call.instruction.flow != Flow::Call
        || call.instruction.modifier.is_some()
        || g.exception.is_some()
        || !g.issues.is_empty()
        || g.blocks.len() > 512
        || g.edges()
            .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
    {
        return None;
    }
    let mut reg = reg_num(*r)?;
    let mut current = b;
    let mut code = body;
    let mut budget = 96usize;
    for _ in 0..8 {
        let first = current.begin_rva + u32::from(current.begin_rva == g.range.begin_rva);
        if first < current.end_rva && a.referenced_span(first, current.end_rva).ok()? {
            return None;
        }
        for l in code.iter().rev() {
            budget = budget.checked_sub(1)?;
            let d = &l.instruction;
            if d.flow != Flow::Next || d.modifier.is_some() {
                return None;
            }
            if cfg::bounds::vector_only(d)
                || matches!(d.mnemonic, "cmp" | "test" | "nop" | "endbr64")
            {
                continue;
            }
            if !matches!(
                d.mnemonic,
                "mov"
                    | "lea"
                    | "movzx"
                    | "movsx"
                    | "movsxd"
                    | "and"
                    | "or"
                    | "xor"
                    | "add"
                    | "sub"
                    | "inc"
                    | "dec"
            ) {
                return None;
            }
            if reg_num(*d.operands.first()?) != Some(reg) {
                continue;
            }
            match (d.mnemonic, d.operands.as_slice()) {
                ("mov", [Register { bits: 64, .. }, src @ Register { bits: 64, .. }]) => {
                    reg = reg_num(*src)?
                }
                ("lea", [Register { bits: 64, .. }, base_mem!("rip", off, _)]) => {
                    let dest = l.rva.checked_add(d.len.into())?.checked_add_signed(*off)?;
                    return Some((dest, call.rva, l.rva));
                }
                _ => return None,
            }
        }
        if current.begin_rva == g.range.begin_rva {
            return None;
        }
        let mut preds = g
            .blocks
            .iter()
            .flat_map(|p| p.edges.iter().map(move |e| (p, e)))
            .filter(|(_, e)| e.target_rva == Some(i64::from(current.begin_rva)));
        let (p, e) = preds.next()?;
        let (last, prior) = p.instructions.split_last()?;
        if preds.next().is_some()
            || e.resolution != Resolution::Block
            || last.rva != e.from_rva
            || last.instruction.modifier.is_some()
        {
            return None;
        }
        code = match (last.instruction.flow, e.kind) {
            (Flow::Next, EdgeKind::Fallthrough) if p.end_rva == current.begin_rva => {
                &p.instructions
            }
            (Flow::Conditional, EdgeKind::Fallthrough | EdgeKind::Taken)
                if last.instruction.mnemonic.starts_with('j') =>
            {
                prior
            }
            (Flow::Jump, EdgeKind::Jump) if last.instruction.direct_target() == e.target_rva => {
                prior
            }
            _ => return None,
        };
        current = p;
    }
    None
}

#[cfg(test)]
include!("../../../../tests/unit/codegen/arguments_binding.rs");
