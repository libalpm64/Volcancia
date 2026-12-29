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

// A discovered leaf can install a method without a runtime row of its
// own. Require the definition and the aligned field store to be adjacent
// in one basic block. This witnesses an address, never a call or a write
// to the outgoing argument area.
pub(super) fn leaf_fields<'a>(
    image: &'a Analyzer<'_>,
    block: &'a cfg::Block,
) -> impl Iterator<Item = u32> + 'a {
    block.instructions.windows(2).filter_map(move |pair| {
        let [lea, store] = pair else { return None };
        let target = materialized_entry(lea)?;
        let i = &store.instruction;
        let [
            base_mem!(base, offset, 64),
            reg @ Register {
                name: "rax" | "r10" | "r11",
                bits: 64,
            },
        ] = i.operands.as_slice()
        else {
            return None;
        };
        if lea.rva.checked_add(lea.instruction.len.into())? != store.rva
            || lea.instruction.operands.first() != Some(reg)
            || i.mnemonic != "mov"
            || i.modifier.is_some()
            || i.flow != Flow::Next
            || !matches!(*base, "rcx" | "rdx" | "r8" | "r9")
            || *offset < 0
            || *offset % 8 != 0
        {
            return None;
        }
        let row = image.map().lookup(target)?.range;
        if row.begin_rva != target {
            return None;
        }
        image.rx_code_bytes(target, row.end_rva)?;
        image.rx_code_bytes(lea.rva, store.rva.checked_add(i.len.into())?)?;
        Some(target)
    })
}

// Multiple case arms may feed the same field store. Follow only
// a direct, local jump with no intervening register definitions.
pub(super) fn case_field(g: &cfg::Graph, b: &cfg::Block) -> Option<u32> {
    let [lea, jmp] = b.instructions.as_slice() else {
        return None;
    };
    let [e] = b.edges.as_slice() else { return None };
    let target = materialized_entry(lea)?;
    let pc = u32::try_from(jmp.instruction.direct_target()?).ok()?;
    if jmp.instruction.flow != Flow::Jump
        || e.kind != EdgeKind::Jump
        || e.resolution != Resolution::Block
        || e.target_rva != Some(i64::from(pc))
    {
        return None;
    }
    let dest = &g.blocks[g.blocks.binary_search_by_key(&pc, |b| b.begin_rva).ok()?];
    let i = &dest.instructions.first()?.instruction;
    let [base_mem!(base, off, 64), src @ Register { bits: 64, .. }] = i.operands.as_slice() else {
        return None;
    };
    if i.flow != Flow::Next
        || i.mnemonic != "mov"
        || i.modifier.is_some()
        || *off < 0
        || *off % 8 != 0
        || !matches!(
            *base,
            "rcx" | "rbx" | "rsi" | "rdi" | "r12" | "r13" | "r14" | "r15"
        )
        || !matches!(
            src,
            Register {
                name: "rax" | "r10" | "r11",
                ..
            }
        )
        || lea.instruction.operands.first() != Some(src)
    {
        return None;
    }
    Some(target)
}

// A runtime dispatcher materializes, caches and tail-jumps to the same
// initializer. Follow only this proven jump, never scan gaps for LEAs.
// The result is a set of stored callback addresses, not call edges.
pub(super) fn stored_callbacks(
    image: &Analyzer<'_>,
    g: &cfg::Graph,
    block: &cfg::Block,
) -> Option<Vec<u32>> {
    let code = &block.instructions;
    let jump = &code.last()?.instruction;
    let [
        reg @ Register {
            name: "rax" | "r10" | "r11",
            bits: 64,
        },
    ] = jump.operands.as_slice()
    else {
        return None;
    };
    if jump.flow != Flow::Jump || jump.mnemonic != "jmp" || g.exception.is_some() {
        return None;
    }
    let row = image.map().lookup(g.range.begin_rva)?;
    let frame = Frame::checked_prefix(
        g.blocks.first()?.instructions.iter(),
        row.unwind.as_ref()?,
        None,
    )
    .ok()?;
    let tail: Vec<_> = code.iter().map(|l| &l.instruction).collect();
    let before = frame.tail_epilogue(&tail).ok()?;
    let [.., lea, cache] = code.get(..before)? else {
        return None;
    };
    let [base_mem!("rip", disp, 64), src] = cache.instruction.operands.as_slice() else {
        return None;
    };
    if cache.instruction.mnemonic != "mov"
        || cache.instruction.modifier.is_some()
        || src != reg
        || lea.instruction.operands.first() != Some(reg)
        || frame.frame_pointer.is_some()
        || frame.xmm_saves().next().is_some()
    {
        return None;
    }
    let slot = cache
        .rva
        .checked_add(u32::from(cache.instruction.len))?
        .checked_add_signed(*disp)?;
    let data = image.map().headers.section(slot)?;
    if data.executable || !data.contains(slot.checked_add(7)?) || !slot.is_multiple_of(8) {
        return None;
    }
    image.rx_code_bytes(g.range.begin_rva, g.range.end_rva)?;
    let start = materialized_entry(lea)?;
    if image.map().lookup(start).is_some() {
        return None;
    }
    initializer_fields(image, start)
}

// Decode the complete straight-line leaf up to a plain RET. RCX remains
// the object base, all field writes are disjoint and each callback pointer
// comes from the immediately preceding RIP-relative address definition.
fn initializer_fields(image: &Analyzer<'_>, mut pc: u32) -> Option<Vec<u32>> {
    let mut fields = Vec::new();
    let mut writes: Vec<std::ops::Range<i32>> = Vec::new();
    let mut pending = None;
    // A bounded witness search is sufficient. Incomplete initializers
    // contribute no facts.
    for _ in 0..64 {
        let bytes = image.rx_code_bytes(pc, pc.checked_add(15)?)?;
        let i = volcanica_x64::decode_typed(bytes, pc).ok()?;
        let next = pc.checked_add(u32::from(i.len))?;
        if i.modifier.is_some()
            || (pc..next).any(|p| image.map().lookup(p).is_some())
            || volcanica_x64::encode::selected(&i).ok()?.bytes != bytes[..usize::from(i.len)]
        {
            return None;
        }
        if i.flow == Flow::Return && i.mnemonic == "ret" && i.len == 1 {
            return (pending.is_none() && !fields.is_empty()).then_some(fields);
        }
        if i.flow != Flow::Next {
            return None;
        }
        let ops = i.operands.as_slice();
        if let Some((reg, target)) = pending.take() {
            if !matches!((i.mnemonic,ops),("mov",[base_mem!("rcx",off,64),src]) if *src==reg && *off % 8 == 0)
            {
                return None;
            }
            fields.push(target);
        }
        match (i.mnemonic, ops) {
            (
                "lea",
                [
                    r @ Register {
                        name: "rax" | "r10" | "r11",
                        bits: 64,
                    },
                    base_mem!("rip", disp, 0),
                ],
            ) => {
                let target = next.checked_add_signed(*disp)?;
                let range = image.map().lookup(target)?.range;
                if range.begin_rva != target {
                    return None;
                }
                image.rx_code_bytes(target, range.end_rva)?;
                pending = Some((*r, target));
            }
            (
                "mov",
                [
                    Register {
                        name: "rax" | "r10" | "r11",
                        bits: 64,
                    },
                    Operand::Immediate { .. },
                ],
            ) => {}
            ("mov" | "vmovss" | "vmovups", [base_mem!("rcx", off, width), Register { .. }])
                if *off >= 0 =>
            {
                let end = off.checked_add(i32::from(*width / 8))?;
                if writes
                    .iter()
                    .any(|slot| *off < slot.end && end > slot.start)
                {
                    return None;
                }
                writes.push(*off..end);
            }
            (
                "vmovss" | "vbroadcastss" | "vmulss" | "vmaxss" | "vdivss",
                [
                    Register {
                        name: "xmm0" | "xmm1" | "xmm2" | "xmm3" | "xmm4" | "xmm5",
                        bits: 128,
                    },
                    rest @ ..,
                ],
            ) => {
                for op in rest {
                    match op {
                        Register { bits: 128, .. } => {}
                        base_mem!("rip", disp, 32) => {
                            image.relative_word(next.checked_add_signed(*disp)?)?;
                        }
                        _ => return None,
                    }
                }
            }
            _ => return None,
        }
        pc = next;
    }
    None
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
