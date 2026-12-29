//! Witnesses for paired output buffers in unsaved Win64 home bytes.
use super::*;
use Operand::{Memory, Register};
fn mask(frame: &Frame, start: i32, bytes: u16) -> Option<u32> {
    let end = start.checked_add(i32::from(bytes))?;
    if !equivalence::paired_home(frame, start, end) {
        return None;
    }
    Some((((1u64 << bytes) - 1) << (start - 8)) as u32)
}

fn output(a: &Analyzer<'_>, b: &cfg::Block, frame: &Frame) -> Option<(u32, Option<u32>)> {
    let (call, setup) = b.instructions.split_last()?;
    let i = &call.instruction;
    let [base_mem!("rip", disp, 64)] = i.operands.as_slice() else {
        return None;
    };
    if i.flow != Flow::Call || i.modifier.is_some() {
        return None;
    }
    let slot = call
        .rva
        .checked_add(u32::from(i.len))?
        .checked_add_signed(*disp)?;
    let (dll, name) = a.imports().get(&slot)?.split_once('!')?;
    if !dll.eq_ignore_ascii_case("kernel32.dll")
        || !matches!(
            name,
            "GetSystemTimeAsFileTime" | "QueryPerformanceCounter" | "QueryPerformanceFrequency"
        )
    {
        return None;
    }
    for (n, loc) in setup.iter().enumerate().rev() {
        let i = &loc.instruction;
        if i.flow != Flow::Next || i.modifier.is_some() {
            return None;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            (
                "lea",
                [
                    Register {
                        name: "rcx",
                        bits: 64,
                    },
                    base_mem!(base, disp, _),
                ],
            ) => {
                let start = frame.entry_base(base)?.checked_add(*disp)?;
                let bytes = mask(frame, start, 8)?;
                return Some((bytes, n.checked_sub(1).map(|i| setup[i].rva)));
            }
            ("xor" | "and" | "or", [Memory { .. }, Register { .. }]) => {}
            _ => return None,
        }
    }
    None
}

pub(super) fn covers(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    f: &Function,
    frame: &Frame,
    reads: &[Access],
    constants: &BTreeSet<u32>,
) -> bool {
    let needed: BTreeMap<_, _> = reads
        .iter()
        .filter(|r| r.entry_offset >= 0)
        .map(|r| (r.source_rva, r))
        .collect();
    if needed.is_empty() {
        return false;
    }
    let mut found = BTreeSet::new();
    let mut transfers = BTreeMap::new();
    for b in &g.blocks {
        let (out, prior) = output(a, b, frame).unwrap_or((0, None));
        let mut required = 0;
        for loc in &b.instructions {
            let Some(r) = needed.get(&loc.rva) else {
                continue;
            };
            let Some(bytes) = mask(frame, r.entry_offset, r.bytes) else {
                return false;
            };
            if r.write {
                if Some(loc.rva) != prior || !constants.contains(&loc.rva) || bytes != out {
                    return false;
                }
            } else {
                required |= bytes;
            }
            found.insert(loc.rva);
        }
        if out != 0 && !f.blocks.get(&b.begin_rva).is_some_and(|block| {
            matches!(&block.exit, ir::Exit::UnknownTarget {site} if site.dispatch.is_empty())
        }) {
            return false;
        }
        transfers.insert(b.begin_rva, (required, out));
    }
    if found.len() != needed.len() {
        return false;
    }
    covered_on_every_path(f, &transfers)
}

// Intersect byte masks at joins. Accesses stay paired, with no
// initialization or argument credit, even if a call normally writes.
fn covered_on_every_path(f: &Function, transfers: &BTreeMap<u32, (u32, u32)>) -> bool {
    let mut flow = Worklist::new(f.range.begin_rva, 0u32, |old, new| {
        let before = *old;
        *old &= *new;
        before != *old
    });
    while let Some(at) = flow.pop() {
        let Some(&(required, out)) = transfers.get(&at) else {
            return false;
        };
        let incoming = flow.state(at);
        if required & !incoming != 0 {
            return false;
        }
        let exit = &f.blocks[&at].exit;
        for edge in exit.edges(None) {
            flow.send(edge.rva, &(incoming | out));
        }
    }
    flow.len() == f.blocks.len()
}

// Find the precise starts of home objects passed to a paired call. A
// later definition of the argument, including a partial write, kills it.
// The callee is opaque. Its argument proves use, never a store or a size.
pub(super) fn passed_starts(
    b: &cfg::Block,
    frame: &Frame,
    calls: &BTreeSet<u32>,
    entry: u32,
    imports: Option<&BTreeMap<u32, String>>,
) -> u32 {
    let Some((call, setup)) = b.instructions.split_last() else {
        return 0;
    };
    if call.instruction.flow != Flow::Call || !calls.contains(&call.rva) {
        return 0;
    }
    // A RIP-relative call can supply this witness only through a known
    // import slot and an existing opaque barrier at this exact site.
    // Keep the argument address paired, without assuming a write.
    if call.instruction.direct_target().is_none() {
        let i = &call.instruction;
        let [base_mem!("rip", disp, 64)] = i.operands.as_slice() else {
            return 0;
        };
        if i.modifier.is_some()
            || i.len != 6
            || call
                .rva
                .checked_add(6)
                .and_then(|next| next.checked_add_signed(*disp))
                .is_none_or(|slot| !imports.is_some_and(|m| m.contains_key(&slot)))
        {
            return 0;
        }
    }
    let mut live = (1u16 << 1) | (1 << 2) | (1 << 8) | (1 << 9);
    let mut starts = 0;
    let first = if b.begin_rva == entry {
        frame.body_start(b)
    } else {
        0
    };
    for loc in setup.iter().skip(first).rev() {
        let i = &loc.instruction;
        // A plain XMM load or store changes no integer argument register.
        // In particular, do not skip a MOVD/MOVQ extraction into a GPR.
        if i.flow == Flow::Next
            && i.modifier.is_none()
            && slots::caller_vector_move(i.mnemonic)
            && matches!(i.operands.as_slice(),
                [Register{name,..}, Memory{..}] | [Memory{..}, Register{name,..}] if name.starts_with("xmm"))
        {
            continue;
        }
        if i.flow != Flow::Next
            || i.modifier.is_some()
            || i.repeat_width().is_some()
            || !matches!(
                i.mnemonic,
                "lea"
                    | "mov"
                    | "movzx"
                    | "movsx"
                    | "movsxd"
                    | "xor"
                    | "and"
                    | "or"
                    | "add"
                    | "sub"
                    | "inc"
                    | "dec"
            )
        {
            break;
        }
        let Some(dst) = i.operands.first().copied().and_then(reg_num) else {
            continue;
        };
        let bit = 1u16 << dst;
        if live & bit != 0
            && i.mnemonic == "lea"
            && let [Register { bits: 64, .. }, base_mem!(base, disp, _)] = i.operands.as_slice()
            && let Some(start) = frame.entry_base(base).and_then(|v| v.checked_add(*disp))
            && let Some(one) = mask(frame, start, 1)
        {
            starts |= one;
        }
        live &= !bit;
    }
    starts
}

// A fully checked callee may have no opaque barrier. Match the exact
// direct call and its unique continuation in both the CFG and SSA. This
// supplies evidence of passing an address, never a guarantee of a write.
fn direct_site(b: &cfg::Block, f: &Function, frame: &Frame) -> Option<u32> {
    let loc = b.instructions.last()?;
    let i = &loc.instruction;
    if i.flow != Flow::Call || i.modifier.is_some() || i.len != 5 {
        return None;
    }
    let target = u32::try_from(i.direct_target()?).ok()?;
    let block = f.blocks.get(&b.begin_rva)?;
    if block.exit_rva != loc.rva {
        return None;
    }
    let cont = match &block.exit {
        ir::Exit::Call { site }
            if site.preferred_base.is_none()
                && site.target_rva == target
                && site.instruction_len == i.len =>
        {
            site.continuation.rva
        }
        ir::Exit::UnknownTarget { site }
            if site.frontier.transfer == ir::Transfer::DirectCall
                && site.frontier.site_rva == loc.rva
                && matches!(site.frontier.target, ir::TargetExpr::Rva { rva } if rva == target)
                && site.condition.is_none()
                && site.dispatch.is_empty()
                && site.instruction_len == i.len =>
        {
            site.continuation.as_ref()?.rva
        }
        _ => return None,
    };
    paired_calls::FrameProof::default().record(b, loc, -i64::from(frame.size()))?;
    (cont == b.end_rva && f.blocks.contains_key(&cont)).then_some(loc.rva)
}

/// Every residual home load must follow a constant update covering all its
/// bytes or a direct call given its exact address on every incoming path.
/// Keep the reads, writes and fault behavior in the paired trace.
pub(super) fn paired_homes(
    g: &cfg::Graph,
    f: &Function,
    frame: &Frame,
    reads: &[Access],
    constants: &BTreeSet<u32>,
    paired: &[PairedCallRead],
    imports: &BTreeMap<u32, String>,
) -> bool {
    let mut calls: BTreeSet<_> = paired
        .iter()
        .filter(|p| p.opaque_barrier)
        .map(|p| p.call_rva)
        .collect();
    if !frame.valid_call_frame() {
        return false;
    }
    let needed: BTreeMap<_, _> = reads
        .iter()
        .filter(|op| op.entry_offset >= 0)
        .map(|op| (op.source_rva, op))
        .collect();
    if needed.is_empty() {
        return false;
    }
    // Protect every home word touched by a disputed update, including
    // updates on other paths. Only disjoint words may use an address
    // witness. Partial writes and bypasses still need full byte coverage.
    let mut updated = 0u32;
    for op in needed.values().filter(|op| op.write) {
        let Some(span) = mask(frame, op.entry_offset, op.bytes) else {
            return false;
        };
        for word in [0xffu32, 0xff00, 0xff0000, 0xff000000] {
            if span & word != 0 {
                updated |= word;
            }
        }
    }
    if updated == 0 {
        calls.extend(g.blocks.iter().filter_map(|b| direct_site(b, f, frame)));
    }
    if calls.is_empty() {
        return false;
    }
    let mut found = BTreeSet::new();
    // Keep byte coverage and object starts separate. An address alone
    // cannot cover a load displaced by one byte, even within a home slot.
    let mut flow = Worklist::new(f.range.begin_rva, (0u32, 0u32), |old, new| {
        let before = *old;
        old.0 &= new.0;
        old.1 &= new.1;
        before != *old
    });
    while let Some(at) = flow.pop() {
        let Ok(idx) = g.blocks.binary_search_by_key(&at, |b| b.begin_rva) else {
            return false;
        };
        let b = &g.blocks[idx];
        let (mut bytes, starts) = flow.state(at);
        for loc in &b.instructions {
            let Some(op) = needed.get(&loc.rva) else {
                continue;
            };
            let Some(span) = mask(frame, op.entry_offset, op.bytes) else {
                return false;
            };
            found.insert(loc.rva);
            if op.write {
                if !constants.contains(&loc.rva) {
                    return false;
                }
                bytes |= span;
            } else if span & !bytes != 0
                && (span & updated != 0 || starts & (1 << (op.entry_offset - 8)) == 0)
            {
                return false;
            }
        }
        let out = {
            (
                bytes,
                starts
                    | passed_starts(
                        b,
                        frame,
                        &calls,
                        g.range.begin_rva,
                        (updated == 0).then_some(imports),
                    ),
            )
        };
        for edge in f.blocks[&at].exit.edges(None) {
            flow.send(edge.rva, &out);
        }
    }
    found.len() == needed.len() && flow.len() == f.blocks.len()
}
