//! Extra footprint of C filters and finally routines at a stationary tail
//! destination. The caller separately verifies the cookie and walks the
//! ordinary stack accesses, including both arms of the saved return.
use super::*;

fn runtime_slot(a: &Analyzer<'_>, slot: u32, stable: &impl Fn(u32, u32) -> bool) -> Option<bool> {
    let (lib, sym) = a.imports().get(&slot)?.split_once('!')?;
    if !slot.is_multiple_of(8)
        || a.delay_slots.contains(&slot)
        || !stable(slot, slot.checked_add(8)?)
    {
        return None;
    }
    match sym {
        "longjmp" if lib.eq_ignore_ascii_case("VCRUNTIME140.dll") => Some(true),
        "RaiseException" if lib.eq_ignore_ascii_case("KERNEL32.dll") => Some(false),
        _ => None,
    }
}

impl ExceptionTable {
    pub fn verify_jump_actions(
        &self,
        a: &Analyzer<'_>,
        g: &Graph,
        budget: &mut usize,
    ) -> Option<()> {
        let info = g.exception.as_ref()?;
        let h = info.handler.as_ref()?;
        let entry = g.range.begin_rva;
        let end = g.range.end_rva;
        let fields = a.cached_loader_fields()?;
        let stable = |lo: u32, hi: u32| {
            !fields
                .range(lo.saturating_sub(7)..hi)
                .any(|(&pc, &n)| pc.checked_add(n).is_none_or(|q| q > lo))
        };
        let code = a.pe.rx_bytes(entry, end)?;
        let mut remaining = *budget;
        if !info.parents.is_empty()
            || !self.matches_c_handler(h)
            || !h.unwind
            || self.c_cookie()?.slot != 304
            || self.ranges.is_empty()
            || self.ranges.len() > 16
            || !g.issues.is_empty()
            || !g.unvisited.is_empty()
            || !stable(entry, end)
            || !stable(
                g.range.unwind_rva?,
                self.data_rva
                    .checked_add(8 + 16 * u32::try_from(self.ranges.len()).ok()?)?,
            )
            || code.get(25..42)?
                != [
                    0xc7, 0x44, 0x24, 32, 0, 0, 0, 0, 0x48, 0x8d, 0x4c, 0x24, 48, 0x48, 0x8b, 0xd4,
                    0xe8,
                ]
            || code.get(46..49)? != [0x85, 0xc0, 0x75]
            || !(1..=127).contains(code.get(49)?)
            || 50 + usize::from(code[49]) >= code.len()
            || !g.edges().all(|e| {
                (e.kind == EdgeKind::Call && e.resolution != Resolution::Block)
                    || (e.resolution == Resolution::Block
                        && e.target_rva.is_some_and(|to| {
                            to >= i64::from(entry + 50)
                                || (e.kind == EdgeKind::Continuation && to == i64::from(entry + 46))
                                || (e.kind == EdgeKind::Fallthrough && to >= i64::from(entry + 25))
                        }))
            })
        {
            return None;
        }
        let save =
            (entry + 46).checked_add_signed(i32::from_le_bytes(code[42..46].try_into().ok()?))?;
        import(a, save, "__intrinsic_setjmp", &stable)
            .or_else(|| import(a, save, "__intrinsic_setjmpex", &stable))?;
        // No explicit stack store can replace the saved context. The owner
        // can pass the beginning of the buffer to a call, not its interior.
        for l in g.instructions().filter(|l| l.rva >= entry + 46) {
            for op in &l.instruction.operands {
                if let Operand::Memory {
                    base: Some("rsp" | "esp"),
                    index,
                    displacement,
                    bits,
                    ..
                } = op
                {
                    let lo = i64::from(*displacement);
                    if index.is_some()
                        || (lo < 304
                            && lo + i64::from((*bits / 8).max(1)) > 48
                            && !(lo == 48 && l.instruction.mnemonic == "lea"))
                    {
                        return None;
                    }
                }
            }
        }
        // Bind each indirect transfer to its actual import and arguments
        // in one basic block. No alternate entry can bypass the LEA.
        for b in &g.blocks {
            for l in &b.instructions {
                if l.instruction.flow != Flow::Call || l.instruction.direct_target().is_some() {
                    continue;
                }
                let next = l.rva.checked_add(6)?;
                let disp = a.pe.rx_bytes(l.rva, next)?.strip_prefix(&[0xff, 0x15])?;
                let slot = next.checked_add_signed(i32::from_le_bytes(disp.try_into().ok()?))?;
                if runtime_slot(a, slot, &stable)?
                    && (b.instructions.iter().rev().nth(2)?.rva.checked_add(10)? != l.rva
                        || b.instructions.iter().rev().nth(1)?.rva.checked_add(5)? != l.rva
                        || !a
                            .pe
                            .rx_bytes(b.begin_rva, l.rva)?
                            .ends_with(&[0xba, 1, 0, 0, 0, 0x48, 0x8d, 0x4c, 0x24, 48]))
                {
                    return None;
                }
            }
        }
        for scope in &self.ranges {
            if scope.start_offset < 33
                || scope.end_offset < 50
                || scope.landing_offset.is_some_and(|n| n < 50)
            {
                return None;
            }
            let pc = scope.action;
            let row = a.map().lookup(pc)?.range;
            let x = row.unwind_rva;
            if row.begin_rva != pc
                || !stable(pc, row.end_rva)
                || !stable(x, x.checked_add(8)?)
                || a.pe.readonly_data(x, 8)? != group::CUnwindGroup::ACTION_UNWIND
            {
                return None;
            }
            let action = a.pe.rx_bytes(pc, row.end_rva)?;
            remaining = remaining.checked_sub(action.len())?;
            let body = action
                .strip_prefix(&[0x40, 0x55, 0x48, 0x83, 0xec, 32, 0x48, 0x8b, 0xea])?
                .strip_suffix(&[0x48, 0x83, 0xc4, 32, 0x5d, 0xc3, 0xcc])?;
            if scope.landing_offset.is_some() {
                if body != [0xb8, 1, 0, 0, 0] {
                    return None;
                }
                continue;
            }
            let Some(slot) = jump_cleanup(body)? else {
                continue;
            };
            let next = row.end_rva.checked_sub(8)?;
            let iat = next.checked_add_signed(slot)?;
            if !runtime_slot(a, iat, &stable)? {
                return None;
            }
        }
        *budget = remaining;
        Some(())
    }
}

// Optional conditional cleanup skips the entire remaining body, including
// the indirect call. Both paths join at the checked epilogue.
fn jump_cleanup(body: &[u8]) -> Option<Option<i32>> {
    const INC: &[u8] = &[0x8b, 0x45, 32, 0xff, 0xc0, 0x89, 0x45, 32];
    let rest = body.strip_prefix(INC)?;
    if rest.is_empty() {
        return Some(None);
    }
    let call = if let Some(path) = rest.strip_prefix(&[0x83, 0x7d, 32, 2, 0x75, 24]) {
        path.strip_prefix(INC)?
    } else {
        rest
    };
    let rel = call
        .strip_prefix(&[0xba, 1, 0, 0, 0, 0x48, 0x8d, 0x4d, 48, 0xff, 0x15])?
        .strip_suffix(&[0x90])?;
    Some(Some(i32::from_le_bytes(rel.try_into().ok()?)))
}

#[cfg(test)]
#[path = "../../../../../tests/unit/core/cfg_jump.rs"]
mod tests;
