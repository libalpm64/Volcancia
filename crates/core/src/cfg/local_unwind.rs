//! A C finally may leave its protected interval by passing a local target
//! to _local_unwind. Only the frame snapshot and this one consumed address
//! can establish the transfer. A local LEA on its own is never evidence.
use super::{Analyzer, EdgeKind, ExceptionTable, Graph, Resolution};
use std::collections::{BTreeMap, BTreeSet};
use volcanica_x64::{Decoded, Flow, Operand, decode_typed, integer_view};

struct Frame {
    size: u32,
    snapshot: u8,
}

impl Frame {
    // Neither the ordinary paths to the call nor an earlier cleanup in a
    // loop can overwrite the saved establisher or pass its address onward.
    fn scalar(&self, ins: &Decoded, base: &str) -> bool {
        ins.flow == Flow::Next
            && ins.modifier.is_none()
            && matches!(
                ins.mnemonic,
                "mov"
                    | "movzx"
                    | "movsx"
                    | "cmp"
                    | "test"
                    | "add"
                    | "sub"
                    | "inc"
                    | "dec"
                    | "and"
                    | "or"
                    | "xor"
                    | "nop"
            )
            && ins.operands.iter().all(|&op| match op {
                Operand::Register { name, bits } => {
                    matches!(integer_view(name, bits), Some((0..=2 | 8..=11, _)))
                }
                Operand::Immediate { .. } => true,
                Operand::Memory {
                    base: Some(reg),
                    index: None,
                    segment: None,
                    address_bits: 64,
                    displacement,
                    bits: bits @ (8 | 16 | 32 | 64),
                    ..
                } if reg == base => {
                    let end = i64::from(displacement) + i64::from(bits / 8);
                    displacement >= 32
                        && end <= i64::from(self.size)
                        && (end <= i64::from(self.snapshot)
                            || displacement >= i32::from(self.snapshot) + 8)
                }
                _ => false,
            })
    }

    // Keep the existing finally funclet at its source address. Verify its
    // complete frame and body. A nested unwind could still refer to the
    // source owner, so no transfers or PC-relative operands are accepted.
    fn cleanup(&self, a: &Analyzer<'_>, pc: u32, stable: &impl Fn(u32, u32) -> bool) -> Option<()> {
        self.funclet(a, pc, stable, false)
    }

    fn funclet(
        &self,
        a: &Analyzer<'_>,
        pc: u32,
        stable: &impl Fn(u32, u32) -> bool,
        filter: bool,
    ) -> Option<()> {
        let row = a.map().lookup(pc)?;
        let end = row.range.end_rva;
        let x = row.range.unwind_rva;
        if row.range.begin_rva != pc
            || row.unwind.is_none()
            || !stable(pc, end)
            || !stable(x, x.checked_add(8)?)
            || a.pe.readonly_data(x, 8)? != [1, 6, 2, 0, 6, 0x32, 2, 0x50]
        {
            return None;
        }
        let code = a.pe.rx_bytes(pc, end)?;
        let code = code.strip_suffix(&[0xcc]).unwrap_or(code);
        let body = code
            .strip_prefix(&[0x40, 0x55, 0x48, 0x83, 0xec, 32])?
            .strip_suffix(&[0x48, 0x83, 0xc4, 32, 0x5d, 0xc3])?;
        let mut body = body
            .strip_prefix(&[0x48, 0x8b, 0xea])
            .or_else(|| body.strip_prefix(&[0x48, 0x89, 0xd5]))?;
        let mut at = pc + 9;
        // A filter can read the exception record and branch forward to
        // select its result. Decode the entire body, including both arms.
        // Every write must still pass the ordinary frame-slot check.
        let mut pending = BTreeSet::new();
        while !body.is_empty() {
            pending.remove(&at);
            let inst = decode_typed(body, at).ok()?;
            let n = usize::from(inst.len);
            let next = at.checked_add(u32::from(inst.len))?;
            if !self.scalar(&inst, "rbp") {
                if !filter {
                    return None;
                }
                if matches!(inst.flow, Flow::Jump | Flow::Conditional) {
                    let target = u32::try_from(inst.direct_target()?).ok()?;
                    if target < next {
                        return None;
                    }
                    pending.insert(target);
                } else if !matches!(body.get(..n)?, [0x48, 0x8b, 0x00] | [0x8b, 0x00]) {
                    return None;
                }
            }
            at = next;
            body = body.get(n..)?;
        }
        pending.remove(&at);
        pending.is_empty().then_some(())
    }
}

fn import(
    a: &Analyzer<'_>,
    pc: u32,
    symbol: &str,
    stable: &impl Fn(u32, u32) -> bool,
) -> Option<u32> {
    named_import(a, pc, "VCRUNTIME140.dll", symbol, stable)
}

fn named_import(
    a: &Analyzer<'_>,
    pc: u32,
    library: &str,
    symbol: &str,
    stable: &impl Fn(u32, u32) -> bool,
) -> Option<u32> {
    let end = pc.checked_add(6)?;
    let raw = a.pe.rx_bytes(pc, end)?.strip_prefix(&[0xff, 0x25])?;
    let slot = end.checked_add_signed(i32::from_le_bytes(raw.try_into().ok()?))?;
    let (dll, name) = a.imports().get(&slot)?.split_once('!')?;
    (dll.eq_ignore_ascii_case(library)
        && name == symbol
        && slot.is_multiple_of(8)
        && !a.delay_slots.contains(&slot)
        && stable(pc, end)
        && stable(slot, slot.checked_add(8)?)
        && (pc..end).all(|rva| a.map().lookup(rva).is_none()))
    .then_some(slot)
}

impl ExceptionTable {
    /// The returned pair identifies the only LEA to translate and its
    /// already decoded continuation. The caller still owns SSA selection,
    /// the parent frame proof and emission of the relocated C scope table.
    pub fn local_unwind_resume(&self, a: &Analyzer<'_>, g: &Graph) -> Option<(u32, u32)> {
        let info = g.exception.as_ref()?;
        let h = info.handler.as_ref()?;
        if h.dispatch
            || !h.unwind
            || !info.parents.is_empty()
            || !self.matches_c_handler(h)
            || self.c_cookie().is_some()
            || self.ranges.is_empty()
            || !g.unvisited.is_empty()
            || !g.issues.is_empty()
        {
            return None;
        }
        let fields = a.cached_loader_fields()?;
        let stable = |start: u32, end: u32| {
            !fields
                .range(start.saturating_sub(7)..end)
                .any(|(&p, &w)| p.checked_add(w).is_none_or(|end| end > start))
        };
        unguarded(a, &stable)?;
        let begin = g.range.begin_rva;
        let end = g.range.end_rva;
        let owner = a.map().lookup(begin)?;
        let u = owner.unwind.as_ref()?;
        let body = a.pe.rx_bytes(begin, end)?;
        let &[0x48, 0x83, 0xec, size, 0x48, 0x89, 0x64, 0x24, snapshot, ..] = body else {
            return None;
        };
        let frame = Frame {
            size: u32::from(size),
            snapshot,
        };
        if size > 127
            || size % 16 != 8
            || snapshot < 32
            || snapshot % 8 != 0
            || u16::from(snapshot) + 8 > u16::from(size)
            || owner.range.begin_rva != begin
            || owner.range.end_rva != end
            || u.version != 1
            || u.prologue_size != 4
            || u.stack_bytes != u64::from(size)
            || u.frame_register.is_some()
            || u.chain.is_some()
            || u.codes.len() != 1
            || !stable(begin, end)
            || h.import_slot? != import(a, h.target_rva, "__C_specific_handler", &stable)?
            || !stable(
                owner.range.unwind_rva,
                self.data_rva
                    .checked_add(4 + 16 * u32::try_from(self.ranges.len()).ok()?)?,
            )
        {
            return None;
        }
        let b = g.blocks.iter().find(|b| {
            let [.., lea, _, call] = b.instructions.as_slice() else {
                return false;
            };
            call.instruction.flow == Flow::Call
                && lea.instruction.mnemonic == "lea"
                && matches!(
                    lea.instruction.operands.as_slice(),
                    [
                        Operand::Register {
                            name: "rdx",
                            bits: 64
                        },
                        Operand::Memory {
                            base: Some("rip"),
                            ..
                        }
                    ]
                )
        })?;
        let [.., lea, load, call] = b.instructions.as_slice() else {
            return None;
        };
        let pc = lea.rva;
        let sequence = a.pe.rx_bytes(pc, b.end_rva)?;
        if sequence.len() != 17
            || !sequence.starts_with(&[0x48, 0x8d, 0x15])
            || sequence[7..13] != [0x48, 0x8b, 0x4c, 0x24, snapshot, 0xe8]
            || load.rva != pc + 7
            || call.rva != pc + 12
        {
            return None;
        }
        let target = load
            .rva
            .checked_add_signed(i32::from_le_bytes(sequence[3..7].try_into().ok()?))?;
        let thunk = u32::try_from(call.instruction.direct_target()?).ok()?;
        import(a, thunk, "_local_unwind", &stable)?;
        if (begin..end).contains(&thunk)
            || target < begin + 9
            || target >= end
            || !g.edges().any(|edge| {
                matches!(edge.kind, EdgeKind::Taken | EdgeKind::Jump)
                    && edge.resolution == Resolution::Block
                    && edge.target_rva == Some(i64::from(target))
            })
        {
            return None;
        }
        // The whole sequence lies in nested finally scopes. Their protected
        // intervals relocate together, their helpers stay mapped, and the
        // destination lies outside every scope the unwind is leaving.
        let starts: BTreeSet<_> = g.instructions().map(|l| l.rva).collect();
        let mut inner = (pc, b.end_rva);
        for s in &self.ranges {
            let left = begin.checked_add(s.start_offset)?;
            let right = begin.checked_add(s.end_offset)?;
            if s.landing_offset.is_some()
                || left < begin + 9
                || left > inner.0
                || right < inner.1
                || right <= b.end_rva
                || (left..right).contains(&target)
                || !starts.contains(&left)
                || !starts.contains(&right)
            {
                return None;
            }
            frame.cleanup(a, s.action, &stable)?;
            inner = (left, right);
        }
        // Collect every ordinary path that reaches this block, including
        // loop backedges. Reject calls, aliases, frame changes or re-entry
        // through a partially initialized prologue along any such path.
        let mut incoming = BTreeMap::<u32, Vec<_>>::new();
        for block in &g.blocks {
            for edge in &block.edges {
                if edge.kind == EdgeKind::Call {
                    if edge.resolution == Resolution::Block {
                        return None;
                    }
                    continue;
                }
                let to = u32::try_from(edge.target_rva?).ok()?;
                if edge.resolution != Resolution::Block || to < begin + 9 {
                    return None;
                }
                incoming.entry(to).or_default().push(block.begin_rva);
            }
        }
        let mut pending = vec![b.begin_rva];
        let mut seen = BTreeSet::new();
        while let Some(at) = pending.pop() {
            if !seen.insert(at) {
                continue;
            }
            pending.extend(incoming.get(&at).into_iter().flatten().copied());
            let block = &g.blocks[g.blocks.binary_search_by_key(&at, |b| b.begin_rva).ok()?];
            for loc in &block.instructions {
                let ins = &loc.instruction;
                if loc.rva < begin + 9
                    || (at == b.begin_rva && loc.rva >= pc)
                    || matches!(ins.flow, Flow::Jump | Flow::Conditional)
                        && ins.direct_target().is_some()
                {
                    continue;
                }
                if !frame.scalar(ins, "rsp") {
                    return None;
                }
            }
        }
        seen.contains(&begin).then_some((pc, target))
    }
}

pub(super) mod group;
mod jump;
mod static_runtime;

fn unguarded(a: &Analyzer<'_>, stable: &impl Fn(u32, u32) -> bool) -> Option<()> {
    // A guarded continuation would require an additional loader table
    // entry. Never claim that relocating the C intervals is sufficient.
    if let Some((config, len)) = a.pe.directory(10).ok()? {
        let fields =
            a.pe.readonly_data(config, usize::try_from(len.min(280)).ok()?)?;
        let declared = u32::from_le_bytes(fields.get(..4)?.try_into().ok()?);
        if declared < 4 || declared > len || !stable(config, config.checked_add(4)?) {
            return None;
        }
        if len >= 148 {
            let flags = u32::from_le_bytes(fields[144..148].try_into().ok()?);
            if flags & 0x0040_0000 != 0 || !stable(config + 144, config + 148) {
                return None;
            }
        }
        if len > 264
            && (fields[264..].iter().any(|&b| b != 0)
                || !stable(config + 264, config + len.min(280)))
        {
            return None;
        }
    }
    Some(())
}
