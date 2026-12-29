//! Read-only diagnosis of an AMD64 dispatcher's initial CONTEXT.Rip tests.
use super::HandlerIndex;
use crate::{pe::dword, x64};
use serde::Serialize;
use std::ops::Bound::Excluded;

/// Bounds compared by a dispatch-only handler, in the original image.
/// These comparisons describe neither the handler's subsequent effects nor
/// all of its address dependencies. Never use them as a relocation proof.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct DispatchGuard {
    pub owner_rva: u32,
    pub handler_rva: u32,
    /// None for addresses encoded directly in RIP-relative LEAs.
    pub data_rva: Option<u32>,
    pub begin_rva: u32,
    /// True when the first comparison skips on equality as well (JBE).
    pub begin_exclusive: bool,
    /// Optional second JB between the outer bounds.
    pub split_rva: Option<u32>,
    pub end_rva: u32,
}

impl HandlerIndex<'_, '_> {
    /// Inspect the handler independently of the owner's instruction coverage.
    /// Unrecognized or ambiguous records remain opaque to `table`.
    pub fn dispatch_guard(&self, entry: u32) -> Option<DispatchGuard> {
        let a = self.analyzer;
        let owner = a.map().lookup(entry)?;
        let u = owner.range.unwind_rva;
        let pc = owner.unwind.as_ref()?.handler_rva?;
        if owner.range.begin_rva != entry
            || a.map().lookup(pc).is_some()
            || a.pe.readonly_data(u, 4)? != [9, 0, 0, 0]
        {
            return None;
        }
        a.pe.rx_bytes(entry, owner.range.end_rva)?;
        let code = a.pe.tail(pc).ok()?;
        let at = |rest: &[u8]| pc.checked_add(u32::try_from(code.len() - rest.len()).ok()?);
        // Saved nonvolatiles and flags, scratch space, then CONTEXT.Rax and Rip.
        let mut rest = code.strip_prefix(&[
            0x56, 0x57, 0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x9c,
        ])?;
        rest = rest
            .strip_prefix(&[0x48, 0x83, 0xec, 0x40])
            .or_else(|| rest.strip_prefix(&[0x48, 0x8d, 0x64, 0x24, 0xc0]))?
            .strip_prefix(&[0x49, 0x8b, 0x40, 0x78, 0x49, 0x8b, 0x98, 0xf8, 0, 0, 0])?;
        // DISPATCHER_CONTEXT.ImageBase and HandlerData in RSI and R11.
        if let Some(tail) = rest.strip_prefix(&[0x49, 0x8b, 0x71, 8, 0x4d, 0x8b, 0x59, 0x38]) {
            rest = tail;
        } else if !rest.starts_with(&[0x4c, 0x8d, 0x15]) {
            return None;
        }
        let inline = rest.starts_with(&[0x4c, 0x8d, 0x15]);
        let mut limits = [0u32; 3];
        let mut exits = [0u32; 3];
        let mut n = 0;
        let mut size = 8;
        let mut begin_exclusive = false;
        let mut extra_word = false;
        loop {
            // Optional reload of a saved register, preserving RBX/RSI/R11.
            if n > 0 && matches!(rest, [0x49, 0x8b, 0x80, 0x98 | 0xc0 | 0xd0, 0, 0, 0, ..]) {
                rest = &rest[7..];
            }
            limits[n] = if inline {
                rest = rest.strip_prefix(&[0x4c, 0x8d, 0x15])?;
                let (disp, tail) = rest.split_at_checked(4)?;
                rest = tail;
                at(rest)?.checked_add_signed(dword(disp) as i32)?
            } else {
                // MOV R10D,[R11 + 4*n], then LEA R10,[RSI+R10].
                rest = rest.strip_prefix(match n {
                    0 => &[0x45, 0x8b, 0x13][..],
                    1 => &[0x45, 0x8b, 0x53, 4],
                    _ => &[0x45, 0x8b, 0x53, 8],
                })?;
                size += 4;
                let bound = dword(&a.pe.readonly_data(u, size)?[size - 4..]);
                // Some handlers also load a third word into ECX. It is
                // consumed by the prefix but is not a compared address.
                if n == 1
                    && let Some(tail) = rest.strip_prefix(&[0x41, 0x8b, 0x4b, 8])
                {
                    rest = tail;
                    extra_word = true;
                }
                rest = rest.strip_prefix(&[0x4e, 0x8d, 0x14, 0x16])?;
                bound
            };
            rest = rest.strip_prefix(&[0x4c, 0x39, 0xd3])?; // CMP RBX,R10
            let branch = x64::decode_typed(rest, at(rest)?).ok()?;
            let [x64::Operand::Relative { target_rva, .. }] = branch.operands.as_slice() else {
                return None;
            };
            exits[n] = u32::try_from(*target_rva).ok()?;
            rest = rest.get(usize::from(branch.len)..)?;
            if !matches!(branch.len, 2 | 6) {
                return None;
            }
            if n > 0 && branch.mnemonic == "jae" {
                break;
            }
            if n == 0 && branch.mnemonic == "jbe" {
                begin_exclusive = true;
            } else if n == 2 || extra_word || branch.mnemonic != "jb" {
                return None;
            }
            n += 1;
        }
        // Both outer comparisons must skip to the same executable address.
        let fallthrough = at(rest)?;
        a.pe.rx_bytes(pc, fallthrough.checked_add(1)?)?;
        if exits[0] != exits[n]
            || (n == 2 && exits[1] == exits[0])
            || limits[0] < entry
            || limits[n] > owner.range.end_rva
            || limits[..=n].windows(2).any(|w| w[0] >= w[1])
            || (begin_exclusive && limits[1] - limits[0] == 1)
        {
            return None;
        }
        for &dest in &exits[..=n] {
            if (pc..=fallthrough).contains(&dest) {
                return None;
            }
            a.pe.rx_bytes(dest, dest.checked_add(1)?)?;
        }
        if extra_word {
            size += 4;
        }
        let end = u.checked_add(size as u32)?;
        a.pe.readonly_data(u, size)?;
        if self
            .records
            .range((Excluded(u), Excluded(end)))
            .next()
            .is_some()
        {
            return None;
        }
        Some(DispatchGuard {
            owner_rva: entry,
            handler_rva: pc,
            data_rva: (!inline).then_some(u.checked_add(8)?),
            begin_rva: limits[0],
            begin_exclusive,
            split_rva: (n == 2).then_some(limits[1]),
            end_rva: limits[n],
        })
    }
}

#[cfg(test)]
#[path = "../../../../../tests/unit/core/cfg_dispatch_guard.rs"]
mod tests;
