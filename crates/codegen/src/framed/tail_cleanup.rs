//! Incoming stack proof for a tail into a C termination-only owner.
//! The target and its cleanup code remain at their original addresses.
use super::*;

fn stable(fields: &BTreeMap<u32, u32>, start: u32, end: u32) -> bool {
    !fields
        .range(start.saturating_sub(7)..end)
        .any(|(&pc, &width)| pc.checked_add(width).is_none_or(|hi| hi > start))
}

// Both adapters pass a single register argument and leave RSP untouched.
// Bind the actual RIP operand to the import, including the optional REX.W.
fn release_adapter(
    a: &Analyzer<'_>,
    fields: &BTreeMap<u32, u32>,
    pc: u32,
    indexed: bool,
) -> Option<()> {
    let n = if indexed { 18 } else { 4 };
    let jump = pc.checked_add(n)?;
    let setup = a.code_bytes(pc, jump).ok()?;
    if indexed {
        // movsxd rax,ecx / lea rcx,[rax+rax*4] / lea rax,[rip+disp32]
        // lea rcx,[rax+rcx*8]
        if setup[..10] != [0x48, 0x63, 0xc1, 0x48, 0x8d, 0x0c, 0x80, 0x48, 0x8d, 0x05]
            || setup[14..] != [0x48, 0x8d, 0x0c, 0xc8]
        {
            return None;
        }
    } else if !setup.starts_with(&[0x48, 0x83, 0xc1]) {
        return None; // expected add rcx,imm8
    }
    let op = if a.code_bytes(jump, jump.checked_add(1)?).ok()? == [0x48] {
        jump.checked_add(1)?
    } else {
        jump
    };
    if !stable(fields, pc, op.checked_add(6)?) {
        return None;
    }
    let slot = crate::structural::thunk(a, op)?;
    let (module, name) = a.imports().get(&slot)?.split_once('!')?;
    (module.eq_ignore_ascii_case("kernel32.dll") && name == "LeaveCriticalSection").then_some(())
}

// A cleanup can run at any PC in its interval. Search every path still
// lacking the full store, stopping only after the argument is initialized.
fn initialized(g: &cfg::Graph, start: u32, slot: i32, bits: u16, lo: u32, hi: u32) -> bool {
    let mut pending = vec![g.range.begin_rva];
    let mut seen = BTreeSet::new();
    'walk: while let Some(pc) = pending.pop() {
        if !seen.insert(pc) {
            continue;
        }
        let Ok(n) = g.blocks.binary_search_by_key(&pc, |b| b.begin_rva) else {
            return false;
        };
        let b = &g.blocks[n];
        for l in &b.instructions {
            if (lo..hi).contains(&l.rva) {
                return false;
            }
            let i = &l.instruction;
            if l.rva >= start
                && i.modifier.is_none()
                && i.mnemonic == "mov"
                && matches!(i.operands.as_slice(),
                [base_mem!("rsp",at,mem),Operand::Register{bits:reg,..}] if *at==slot && *mem==bits && *reg==bits)
            {
                continue 'walk;
            }
        }
        for e in &b.edges {
            if e.kind == EdgeKind::Call {
                continue;
            }
            let Some(next) = e.target_rva.and_then(|v| u32::try_from(v).ok()) else {
                return false;
            };
            pending.push(next);
        }
    }
    true
}

// Two small static CRT cleanup helpers. Check the entire helper including
// the destinations of its calls. Neither has an incoming stack argument.
fn crt_helper(a: &Analyzer<'_>, fields: &BTreeMap<u32, u32>, pc: u32, flag: bool) -> Option<()> {
    let row = a.map().lookup(pc)?;
    let u = row.unwind.as_ref()?;
    let end = row.range.end_rva;
    if row.range.begin_rva != pc
        || u.version != 1
        || u.handler_rva.is_some()
        || u.chain.is_some()
        || u.frame_register.is_some()
        || u.stack_bytes != 40
        || !stable(fields, pc, end)
    {
        return None;
    }
    let code = a.rx_code_bytes(pc, end)?;
    let size = a.map().headers.image_size;
    let leaf = crt_leaf(pc, code, u, flag, size)?;
    let end = leaf.checked_add(if flag { 12 } else { 3 })?;
    if !stable(fields, leaf, end) {
        return None;
    }
    let body = a.rx_code_bytes(leaf, end)?;
    if !flag {
        return (body == [0xb0, 1, 0xc3]).then_some(());
    }
    let flag_rva = leaf
        .checked_add(8)?
        .checked_add_signed(i32::from_le_bytes(body[4..8].try_into().ok()?))?;
    (body[..4] == [0x33, 0xc0, 0x39, 0x05]
        && body[8..] == [0x0f, 0x95, 0xc0, 0xc3]
        && flag_rva.checked_add(4)? <= size)
        .then_some(())
}

fn crt_leaf(pc: u32, code: &[u8], u: &UnwindInfo, flag: bool, size: u32) -> Option<u32> {
    let target = |off: usize| {
        pc.checked_add(off as u32)?
            .checked_add_signed(i32::from_le_bytes(code.get(off - 4..off)?.try_into().ok()?))
    };
    // Two calls to the same register-only success stub.
    if !flag {
        if code.len() != 20
            || code[..7] != [0x48, 0x83, 0xec, 0x28, 0x33, 0xc9, 0xe8]
            || code[11..16] != [0x48, 0x83, 0xc4, 0x28, 0xe9]
            || target(11)? != target(20)?
            || u.codes.len() != 1
            || !matches!(u.codes[0].op, Operation::Allocate { bytes: 40 })
            || u.codes[0].end_offset != 4
            || u.prologue_size != 4
        {
            return None;
        }
        return target(11);
    }
    // Save BL, query a static flag, optionally exchange a RIP-relative
    // global, then restore RBX. Both branches reach the same epilogue.
    if code.len() != 36
        || code[..9] != [0x40, 0x53, 0x48, 0x83, 0xec, 0x20, 0x8a, 0xd9, 0xe8]
        || code[13..26]
            != [
                0x33, 0xd2, 0x85, 0xc0, 0x74, 0x0b, 0x84, 0xdb, 0x75, 0x07, 0x48, 0x87, 0x15,
            ]
        || target(30)?.checked_add(8)? > size
        || code[30..] != [0x48, 0x83, 0xc4, 0x20, 0x5b, 0xc3]
        || u.codes.len() != 2
        || !matches!(u.codes[0].op, Operation::Allocate { bytes: 32 })
        || !matches!(u.codes[1].op, Operation::Push { register: 3 })
        || u.prologue_size != 6
        || u.codes[0].end_offset != 6
        || u.codes[1].end_offset != 2
    {
        return None;
    }
    target(13)
}

fn action(
    a: &Analyzer<'_>,
    fields: &BTreeMap<u32, u32>,
    g: &cfg::Graph,
    parent: &Frame,
    start: u32,
    r: &cfg::ProtectedRange,
) -> Option<()> {
    let pc = r.action;
    let row = a.map().lookup(pc)?;
    let func = a.at(pc).ok()?;
    if row.range.begin_rva != pc
        || !stable(fields, pc, row.range.end_rva)
        || !func.issues.is_empty()
        || func.exception.is_some()
        || func.unvisited.iter().any(|p| {
            p.end_rva != row.range.end_rva
                || p.end_rva - p.begin_rva != 1
                || a.code_bytes(p.begin_rva, p.end_rva).ok() != Some(&[0xcc][..])
        })
    {
        return None;
    }
    let first = func.blocks.first()?;
    if first.begin_rva != pc || row.unwind.as_ref()?.chain.is_some() {
        return None;
    }
    let f = Frame::checked_prefix(first.instructions.iter(), row.unwind.as_ref()?, None).ok()?;
    if f.size() != 40
        || f.saved != [5]
        || f.frame_pointer.is_some()
        || f.prologue.len() != 2
        || !f.valid_call_frame()
    {
        return None;
    }
    let code: Vec<_> = func.instructions().map(|l| &l.instruction).collect();
    let prefix = f.body_start(first);
    let last = *code.last()?;
    let short = last.flow == Flow::Jump
        && func.blocks.len() == 1
        && f.tail_epilogue(&code).ok()? == prefix + 1;
    let call = match last.flow {
        Flow::Return if func.blocks.len() == 2 => {
            let end = f.epilogue(&code).ok()?;
            let [call, nop] = code.get(prefix + 2..end)? else {
                return None;
            };
            if call.flow != Flow::Call || nop.len != 1 || nop.mnemonic != "nop" {
                return None;
            }
            *call
        }
        Flow::Jump
            if short || (func.blocks.len() == 1 && f.tail_epilogue(&code).ok()? == prefix + 2) =>
        {
            last
        }
        _ => return None,
    };
    let to = u32::try_from(call.direct_target()?).ok()?;
    let base = code.get(prefix)?;
    let arg = code.get(prefix + 1)?;
    if call.modifier.is_some()
        || base.mnemonic != "mov"
        || base.modifier.is_some()
        || !matches!(
            base.operands.as_slice(),
            [
                Operand::Register {
                    name: "rbp",
                    bits: 64
                },
                Operand::Register {
                    name: "rdx",
                    bits: 64
                }
            ]
        )
    {
        return None;
    }
    if short {
        return crt_helper(a, fields, to, false);
    }
    if arg.mnemonic != "mov" || arg.modifier.is_some() {
        return None;
    }
    match arg.operands.as_slice() {
        [
            Operand::Register {
                name: "cl",
                bits: 8,
            },
            base_mem!("rbp", at, 8),
        ] => {
            let pos = at.checked_sub(parent.size())?;
            if *at < 32
                || !(parent.owns_local(pos, pos.checked_add(1)?)
                    || ((8..40).contains(&pos)
                        && !parent.homes().any(|(_, x)| x <= pos && pos < x + 8)))
            {
                return None;
            }
            crt_helper(a, fields, to, true)?;
            initialized(
                g,
                start,
                *at,
                8,
                g.range.begin_rva.checked_add(r.start_offset)?,
                g.range.begin_rva.checked_add(r.end_offset)?,
            )
            .then_some(())
        }
        [
            Operand::Register {
                name: "ecx",
                bits: 32,
            },
            Operand::Immediate { .. },
        ] => release_adapter(a, fields, to, true),
        [
            Operand::Register {
                name: "rcx",
                bits: 64,
            },
            base_mem!("rbp", at, 64),
        ] => {
            let pos = at.checked_sub(parent.size())?;
            if !(8..=32).contains(&pos)
                || pos % 8 != 0
                || parent.homes().any(|(_, x)| x < pos + 8 && pos < x + 8)
            {
                return None;
            }
            release_adapter(a, fields, to, false)?;
            initialized(
                g,
                start,
                *at,
                64,
                g.range.begin_rva.checked_add(r.start_offset)?,
                g.range.begin_rva.checked_add(r.end_offset)?,
            )
            .then_some(())
        }
        _ => None,
    }
}

pub(super) fn verify(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    start: u32,
    ssa: &ir::ExceptionSsa,
) -> Option<()> {
    let entry = g.range.begin_rva;
    let h = g.exception.as_ref()?.handler.as_ref()?;
    let table = ssa.table();
    if h.dispatch
        || !h.unwind
        || !table.matches_c_handler(h)
        || table.c_cookie().is_some()
        || table.ranges.is_empty()
        || table.ranges.len() > 16
        || frame.frame_pointer.is_some()
        || ssa.entries().iter().any(|&pc| pc != entry)
        || !g.edges().all(|e| {
            e.kind == EdgeKind::Call
                || e.resolution == Resolution::Block
                    && e.target_rva.is_some_and(|to| to >= i64::from(start))
        })
    {
        return None;
    }
    // Stack addresses copied into other registers or slots require a
    // separate alias proof. The captured prefix is checked independently.
    if g.instructions().any(|l| {
        l.rva >= start
            && matches!(l.instruction.mnemonic, "mov" | "lea")
            && matches!(
                l.instruction.operands.get(1),
                Some(Operand::Register {
                    name: "rsp" | "esp" | "sp" | "spl",
                    ..
                })
            )
    }) {
        return None;
    }
    let fields = a.loader_fields().ok()?;
    for r in &table.ranges {
        if r.start_offset < start - entry || r.landing_offset.is_some() {
            return None;
        }
        action(a, &fields, g, frame, start, r)?;
    }
    Some(())
}

// The only allowed reads of the captured entry RSP are constant zero
// stores to private words before the first direct call kills RAX.
pub(super) fn captured_clear(g: &cfg::Graph, frame: &Frame, start: u32) -> Option<()> {
    if !homes::captures_entry(g)
        || g.instructions().any(|l| {
            l.instruction.mnemonic == "lea"
                && l.instruction.operands.iter().any(|o| {
                    matches!(
                        o,
                        Operand::Memory {
                            base: Some("rsp" | "esp"),
                            ..
                        }
                    )
                })
        })
    {
        return None;
    }
    let b = g.blocks.first()?;
    if !matches!(
        b.instructions.first()?.instruction.operands.as_slice(),
        [
            Operand::Register {
                name: "rax",
                bits: 64
            },
            Operand::Register {
                name: "rsp",
                bits: 64
            }
        ]
    ) {
        return None;
    }
    for l in b.instructions.iter().filter(|l| l.rva >= start) {
        let i = &l.instruction;
        if i.modifier.is_some() {
            return None;
        }
        if i.flow == Flow::Call && i.direct_target().is_some() {
            return Some(());
        }
        match (i.mnemonic, i.operands.as_slice()) {
            (
                "mov",
                [
                    Operand::Register {
                        name: "esi",
                        bits: 32,
                    },
                    Operand::Register {
                        name: "ecx",
                        bits: 32,
                    },
                ],
            )
            | (
                "mov",
                [
                    Operand::Register {
                        name: "ecx",
                        bits: 32,
                    },
                    Operand::Immediate { .. },
                ],
            ) => (),
            ("and", [base_mem!("rax", off, 32), Operand::Immediate { raw: 0, .. }])
                if *off >= 32 - frame.size() && frame.owns_local(*off, off.checked_add(4)?) =>
            {
                ()
            }
            _ => return None,
        }
    }
    None
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/tail_cleanup.rs"]
mod tests;
