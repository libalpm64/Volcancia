//! Fixed-width MSVC FH3 maps. A returning catch can only move in a
//! complete placement group with a verified owner-relative continuation.
use super::*;
use crate::unwind::{Operation, UnwindInfo};
use anyhow::ensure;
pub(super) mod audit;
pub(super) mod identity;
mod rethrow;

pub(super) const ADAPTER: [u8; 134] = [
    0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x10, 0x48, 0x89, 0x68, 0x18, 0x48, 0x89, 0x70, 0x20, 0x57,
    0x48, 0x83, 0xec, 0x40, 0x49, 0x8b, 0x59, 0x08, 0x49, 0x8b, 0xf9, 0x49, 0x8b, 0xf0, 0x48, 0x89,
    0x50, 0x08, 0x48, 0x8b, 0xe9, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x58, 0x60, 0x48, 0x8b,
    0x5d, 0x38, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x58, 0x68, 0xe8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8b, 0x4f, 0x38, 0x4c, 0x8b, 0xcf, 0x4c, 0x8b, 0xc6, 0x8b, 0x11, 0x48, 0x8b, 0xcd, 0x48,
    0x03, 0x50, 0x60, 0x33, 0xc0, 0x88, 0x44, 0x24, 0x38, 0x48, 0x89, 0x44, 0x24, 0x30, 0x89, 0x44,
    0x24, 0x28, 0x48, 0x89, 0x54, 0x24, 0x20, 0x48, 0x8d, 0x54, 0x24, 0x50, 0xe8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x8b, 0x5c, 0x24, 0x58, 0x48, 0x8b, 0x6c, 0x24, 0x60, 0x48, 0x8b, 0x74, 0x24, 0x68,
    0x48, 0x83, 0xc4, 0x40, 0x5f, 0xc3,
];

// The shorter adapter saves RSI instead of RBP and reloads the two
// context fields after calling the thread-state accessor.
pub(super) const SHORT_ADAPTER: [u8; 125] = [
    0x48, 0x89, 0x5c, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18, 0x57, 0x48, 0x83, 0xec, 0x40, 0x49,
    0x8b, 0xd9, 0x48, 0x89, 0x54, 0x24, 0x50, 0x49, 0x8b, 0xf8, 0x48, 0x8b, 0xf1, 0xe8, 0x0, 0x0,
    0x0, 0x0, 0x48, 0x8b, 0x53, 0x8, 0x48, 0x89, 0x50, 0x60, 0xe8, 0x0, 0x0, 0x0, 0x0, 0x48, 0x8b,
    0x56, 0x38, 0x48, 0x89, 0x50, 0x68, 0xe8, 0x0, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x4b, 0x38, 0x4c,
    0x8b, 0xcb, 0x4c, 0x8b, 0xc7, 0x8b, 0x11, 0x48, 0x8b, 0xce, 0x48, 0x3, 0x50, 0x60, 0x33, 0xc0,
    0x89, 0x44, 0x24, 0x38, 0x48, 0x89, 0x44, 0x24, 0x30, 0x89, 0x44, 0x24, 0x28, 0x48, 0x89, 0x54,
    0x24, 0x20, 0x48, 0x8d, 0x54, 0x24, 0x50, 0xe8, 0x0, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x5c, 0x24,
    0x58, 0x48, 0x8b, 0x74, 0x24, 0x60, 0x48, 0x83, 0xc4, 0x40, 0x5f, 0xc3,
];

// The handler loads HandlerData through RDX and forms the FuncInfo pointer
// in RCX. It still passes that pointer in slot 5 and restores RCX from RBP
// before dispatch. Match the entire schedule, never individual substitutions.
pub(super) const REORDERED_ARGS: [u8; 44] = [
    0x48, 0x8b, 0x57, 0x38, 0x4c, 0x8b, 0xcf, 0x4c, 0x8b, 0xc6, 0x8b, 0x0a, 0x48, 0x8d, 0x54, 0x24,
    0x50, 0x48, 0x03, 0x48, 0x60, 0x33, 0xc0, 0x88, 0x44, 0x24, 0x38, 0x48, 0x89, 0x44, 0x24, 0x30,
    0x89, 0x44, 0x24, 0x28, 0x48, 0x89, 0x4c, 0x24, 0x20, 0x48, 0x8b, 0xcd,
];

enum LocalAdapter {
    Standard { short: bool },
    Reordered,
}

fn reordered_calls(pc: u32, code: &[u8]) -> Result<[u32; 4]> {
    let mut canonical: [u8; ADAPTER.len()] = code.try_into()?;
    ensure!(
        canonical[64..108] == REORDERED_ARGS,
        "unknown FH3 argument order"
    );
    canonical[64..108].copy_from_slice(&ADAPTER[64..108]);
    adapter_calls(pc, &canonical)
}

fn adapter_calls(pc: u32, code: &[u8]) -> Result<[u32; 4]> {
    let (template, ends): (&[u8], _) = match code.len() {
        134 => (&ADAPTER, [42, 55, 64, 113]),
        125 => (&SHORT_ADAPTER, [34, 47, 60, 109]),
        _ => anyhow::bail!("unknown FH3 handler extent"),
    };
    let mut bytes = [0; ADAPTER.len()];
    let normalized = &mut bytes[..code.len()];
    normalized.copy_from_slice(code);
    let mut calls = [0; 4];
    for (target, end) in calls.iter_mut().zip(ends) {
        *target = cookie::relative(pc, code, end)?;
        normalized[end - 4..end].fill(0);
    }
    // Both encodings zero the final boolean argument in its own ABI slot.
    if code.len() == SHORT_ADAPTER.len() && normalized[81] == 0x88 {
        normalized[81] = 0x89;
    }
    ensure!(normalized == template, "unknown FH3 adapter");
    Ok(calls)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/fh3_adapter.rs"]
mod tests;

impl Graph {
    /// The first 32 bytes of a frame are normally outgoing call space.
    /// A cleanup-only leaf can instead own an unwind-state word there.
    /// Only certify a complete, straight-line body with one allocation.
    /// The emitter separately checks the allocation and exact -2 store.
    pub fn private_fh3_leaf_slot(&self, u: &UnwindInfo, slot: u32) -> bool {
        use x64::Operand::*;
        let [block] = self.blocks.as_slice() else {
            return false;
        };
        let [alloc, init, body @ .., release, ret] = block.instructions.as_slice() else {
            return false;
        };
        let [code] = u.codes.as_slice() else {
            return false;
        };
        let Operation::Allocate { bytes } = code.op else {
            return false;
        };
        let adjusts = |op: &Decoded, name: &str| {
            op.mnemonic == name
                && op.modifier.is_none()
                && matches!(op.operands.as_slice(),[Register{name:"rsp",bits:64},Immediate{raw,..}]if *raw==u64::from(bytes))
        };
        slot < 32
            && slot.is_multiple_of(8)
            && slot + 8 <= bytes
            && u.version == 1
            && u.termination_handler
            && !u.exception_handler
            && u.frame_register.is_none()
            && u.chain.is_none()
            && self.unvisited.is_empty()
            && self.issues.is_empty()
            && block.begin_rva == self.range.begin_rva
            && block.end_rva == self.range.end_rva
            && adjusts(&alloc.instruction, "sub")
            && alloc.instruction.len == code.end_offset
            && u16::from(code.end_offset) + u16::from(init.instruction.len)
                == u16::from(u.prologue_size)
            && init.instruction.mnemonic == "mov"
            && init.instruction.modifier.is_none()
            && matches!(init.instruction.operands.as_slice(),[
                Memory{base:Some("rsp"),index:None,segment:None,address_bits:64,displacement,bits:64,..},
                Immediate{raw:0xffff_fffe,encoded_bits:32,sign_extended:true}
            ]if *displacement==slot as i32)
            && body.iter().all(|l| {
                let i = &l.instruction;
                i.flow == Flow::Next
                    && matches!(i.mnemonic, "mov" | "lea")
                    && i.modifier.is_none()
                    && i.operands.iter().all(|op| {
                        !matches!(
                            op,
                            Register {
                                name: "rsp" | "esp" | "sp" | "spl",
                                ..
                            } | Memory {
                                base: Some("rsp" | "esp"),
                                ..
                            } | Memory {
                                index: Some("rsp" | "esp"),
                                ..
                            }
                        )
                    })
            })
            && adjusts(&release.instruction, "add")
            && ret.instruction.flow == Flow::Return
            && ret.instruction.mnemonic == "ret"
            && ret.instruction.operands.is_empty()
            && ret.instruction.modifier.is_none()
    }
}

pub struct CleanupMap {
    start: u32,
    prefix: Vec<u8>,
    info: [u8; 40],
    ips: Vec<u8>,
    terminal: Option<(u32, bounds::Proof)>,
    rethrow: Option<rethrow::Proof>,
}
fn word(data: &[u8], index: usize) -> u32 {
    u32::from_le_bytes(data[index * 4..index * 4 + 4].try_into().unwrap())
}
impl CleanupMap {
    // Keep the table exception private to the exact FH3 descriptor and
    // owner that produced it. A caller-constructed ScopeMap is insufficient.
    pub(super) fn terminal_table(
        &self,
        a: &Analyzer<'_>,
        g: &Graph,
    ) -> Option<(u32, bounds::Proof)> {
        let certificate = self.terminal?;
        let row = a.map.lookup(self.start)?.range;
        let at = crate::unwind::trailer_offset(self.prefix[2]) + 4;
        let info = word(&self.prefix[at..], 0);
        if row.begin_rva != g.range.begin_rva
            || row.end_rva != g.range.end_rva
            || Some(row.unwind_rva) != g.range.unwind_rva
            || a.pe.readonly_data(row.unwind_rva, self.prefix.len())? != self.prefix
            || a.pe.readonly_data(info, 40)? != self.info
            || a.pe.readonly_data(word(&self.info, 6), self.ips.len())? != self.ips
            || a.cleanup_terminal_table(g, certificate.1.table, &BTreeSet::new())? != certificate
        {
            return None;
        }
        Some(certificate)
    }

    /// Offset of the reserved unwind-state slot in the established frame.
    pub fn unwind_slot(&self) -> u32 {
        word(&self.info, 7)
    }

    /// Only the descriptor and IP map move. Leave the action table and funclets mapped.
    pub fn relocate(&self, destination: u32, base: u32) -> Result<Vec<u8>> {
        let delta = destination
            .checked_sub(self.start)
            .context("invalid FH3 destination")?;
        let mut out = self.prefix.clone();
        let offset = out.len();
        let header = base
            .checked_add(u32::try_from(offset)?)
            .context("FH3 info overflow")?;
        let map = header.checked_add(40).context("FH3 map overflow")?;
        let owner = if let Some(proof) = &self.rethrow {
            proof.owner_table(destination, &self.ips)?
        } else {
            &self.ips[..]
        };
        let pinned = if self.rethrow.is_some() {
            &self.ips[..]
        } else {
            &[]
        };
        let count = (owner.len() + pinned.len()) / 8;
        ensure!(
            count <= 16384
                && map
                    .checked_add(u32::try_from(count * 8)?)
                    .is_some_and(|end| end <= i32::MAX as u32),
            "FH3 RVA overflow"
        );
        // A GS wrapper keeps its descriptor immediately after the FuncInfo RVA.
        let field = crate::unwind::trailer_offset(self.prefix[2]) + 4;
        out[field..field + 4].copy_from_slice(&header.to_le_bytes());
        out.extend(self.info);
        out[offset + 20..offset + 24].copy_from_slice(&(count as u32).to_le_bytes());
        out[offset + 24..offset + 28].copy_from_slice(&map.to_le_bytes());
        // Retain every original threshold, including the external catch's
        // entry and prologue, before appending the relocated owner map.
        out.extend(pinned);
        for pair in owner.as_chunks::<8>().0 {
            let ip = word(pair, 0)
                .checked_add(delta)
                .context("FH3 PC overflow")?;
            out.extend(ip.to_le_bytes());
            out.extend(&pair[4..]);
        }
        Ok(out)
    }
}
impl Analyzer<'_> {
    pub(super) fn fh3_import(&self, pc: u32, wrapped_placement: bool) -> Result<()> {
        let pc = self.forwarding_end(pc)?;
        let code = self
            .pe
            .code(pc, pc.checked_add(6).context("thunk overflow")?)?;
        ensure!(code[..2] == [0xff, 0x25], "unknown FH3 thunk");
        let slot = cookie::relative(pc, code, 6)?;
        ensure!(
            self.imports()
                .get(&slot)
                .and_then(|s| s.split_once('!'))
                .is_some_and(|(dll, name)| name == "__CxxFrameHandler3"
                    && (dll.eq_ignore_ascii_case("VCRUNTIME140.dll")
                        || dll.eq_ignore_ascii_case("VCRUNTIME140_1.dll")
                        || dll.eq_ignore_ascii_case("MSVCR120.dll")
                        || dll.eq_ignore_ascii_case("MSVCR110.dll")
                        || dll.eq_ignore_ascii_case("MSVCR100.dll")
                        || dll.eq_ignore_ascii_case("MSVCR120_CLR0400.dll")
                        || dll.eq_ignore_ascii_case("msvcrt.dll")
                        || (wrapped_placement
                            && dll.eq_ignore_ascii_case("api-ms-win-crt-private-l1-1-0.dll")))),
            "unsupported FH3 import"
        );
        Ok(())
    }
    // These additional bindings certify only direct cleanup placement.
    // Never infer caller, catch or forwarding semantics from these handlers.
    pub(super) fn direct_cleanup_handler(&self, pc: u32) -> bool {
        if !self
            .map
            .headers
            .sections
            .windows(2)
            .all(|s| s[0].rva < s[1].rva)
        {
            return false;
        }
        if let Ok((dll, "__CxxFrameHandler3")) = self.fh3_thunk(pc) {
            return (dll.eq_ignore_ascii_case("api-ms-win-crt-private-l1-1-0.dll")
                || dll.eq_ignore_ascii_case("VCRUNTIME140D.dll"))
                && self.fixed_fh3_span(pc, 6, true).is_ok();
        }
        self.local_fh3(pc, LocalAdapter::Reordered).is_ok()
    }
    pub(super) fn fh3_personality(&self, h: u32, short_adapter: bool) -> Result<()> {
        self.fh3_import(h, false).or_else(|_| {
            self.local_fh3(
                self.forwarding_end(h)?,
                LocalAdapter::Standard {
                    short: short_adapter,
                },
            )
        })
    }
    fn local_fh3(&self, pc: u32, adapter: LocalAdapter) -> Result<()> {
        let entry = |addr: u32| {
            self.map
                .lookup(addr)
                .filter(|f| f.range.begin_rva == addr && f.unwind.is_some())
                .context("unverified FH3 function")
        };
        let end = entry(pc)?.range.end_rva;
        ensure!(
            matches!(adapter, LocalAdapter::Standard { short: true })
                || end - pc == ADAPTER.len() as u32,
            "unknown FH3 handler extent"
        );
        let mut calls = match adapter {
            LocalAdapter::Reordered => {
                reordered_calls(pc, self.fixed_fh3_span(pc, ADAPTER.len(), true)?)?
            }
            LocalAdapter::Standard { .. } => adapter_calls(pc, self.pe.code(pc, end)?)?,
        };
        for target in &mut calls {
            *target = self.forwarding_end(*target)?;
        }
        let [a, b, c, dispatch] = calls;
        ensure!(
            a == b && b == c && a != dispatch && !calls.contains(&pc),
            "unknown FH3 adapter"
        );
        entry(a)?;
        entry(dispatch)?;
        Ok(())
    }
    // A cleanup-only FH3 or FH4 map can close with a comparison threshold at
    // the first word of an inline switch table after alignment. The
    // threshold is data, never a decode root. Reproduce the consumer's
    // guard and every target independently of the metadata, after replay.
    pub(super) fn cleanup_terminal_table(
        &self,
        g: &Graph,
        pc: u32,
        roots: &BTreeSet<u32>,
    ) -> Option<(u32, bounds::Proof)> {
        let gap = g.unvisited.last()?;
        if gap.end_rva != g.range.end_rva
            || !(1..=15).contains(&pc.checked_sub(gap.begin_rva)?)
            || pc >= gap.end_rva
            || !canonical_nops(self.pe.code(gap.begin_rva, pc).ok()?)
            || self
                .cached_loader_fields()?
                .range(g.range.begin_rva.saturating_sub(7)..gap.end_rva)
                .any(|(&r, &width)| r.saturating_add(width) > g.range.begin_rva)
        {
            return None;
        }
        let incoming = std::cell::OnceCell::new();
        let mut budget = 512usize;
        for b in &g.blocks {
            let jump = b.instructions.last()?;
            if jump.instruction.flow != Flow::Jump || jump.instruction.direct_target().is_some() {
                continue;
            }
            budget = budget.checked_sub(1)?;
            let clear = |block: &Block| {
                matches!(
                    self.referenced_span(block.begin_rva, block.end_rva),
                    Ok(false)
                )
            };
            // The runtime expansion already installed every proven case
            // edge. Recompute across the final CFG, including backedges,
            // without trusting provisional case facts from discovery.
            let Some(p) = bounds::guarded_image(g, b, roots, clear).or_else(|| {
                let states = incoming
                    .get_or_init(|| self.runtime_image_states(g, &BTreeMap::new(), roots))
                    .as_ref()?;
                let state = states.get(&b.begin_rva)?;
                bounds::joined_image(g, b, roots, clear, |r| {
                    state[r] == Some(image_facts::Value::Base(0))
                })
            }) else {
                continue;
            };
            if p.table != pc || p.image_load.is_none() || p.branch.is_none() {
                continue;
            }
            let targets: BTreeSet<_> = self.inline_slots(g, p)?.into_iter().collect();
            if targets.is_empty()
                || targets.len() != b.edges.len()
                || !b.edges.iter().zip(targets).all(|(e, t)| {
                    e.kind == EdgeKind::Jump
                        && e.resolution == Resolution::Block
                        && e.from_rva == jump.rva
                        && e.target_rva == Some(i64::from(t))
                        && g.blocks
                            .binary_search_by_key(&t, |block| block.begin_rva)
                            .is_ok()
                })
            {
                return None;
            }
            return Some((b.begin_rva, p));
        }
        None
    }

    pub(super) fn fh3_cleanup(
        &self,
        row: RuntimeFunction,
        u: &UnwindInfo,
        record: &[u8],
        info: u32,
        usage: cookie::EhUse,
        expand: &mut EhExpansion<'_>,
    ) -> Result<(Graph, BTreeSet<u32>, SourceHandler)> {
        let direct_cleanup = usage == cookie::EhUse::DirectCleanup;
        let placement = direct_cleanup || usage == cookie::EhUse::Placement;
        let stationary = usage == cookie::EhUse::Stationary;
        let source = stationary || usage == cookie::EhUse::Source;
        let mut ranges = vec![];
        let mut read = |pc: u32, len: usize| {
            let end = pc
                .checked_add(u32::try_from(len)?)
                .context("FH3 extent overflow")?;
            ensure!(
                pc != 0
                    && pc.is_multiple_of(4)
                    && ranges.iter().all(|&(lo, hi)| end <= lo || hi <= pc),
                "invalid FH3 table placement"
            );
            ranges.push((pc, end));
            if direct_cleanup {
                self.fixed_fh3_span(pc, len, false)
            } else {
                if stationary {
                    self.unpatched_fh3(pc, end)?;
                }
                self.pe.readonly_data(pc, len).context("invalid FH3 data")
            }
        };
        read(row.unwind_rva, record.len())?;
        let data = read(info, 40)?;
        let [
            magic,
            n,
            actions,
            tries,
            handlers,
            count,
            ips,
            slot,
            types,
            flags,
        ] = std::array::from_fn(|i| word(data, i));
        ensure!(
            magic == 0x19930522
                && (!direct_cleanup || tries == 0)
                && (tries == 0) == (handlers == 0)
                && types == 0
                && matches!(flags, 1 | 5),
            "unsupported FH3 descriptor"
        );
        let returning = placement
            && tries > 0
            && flags == 1
            && u.frame_register == Some(5)
            && record.len() == crate::unwind::trailer_offset(record[2]) + 8;
        let rethrow = placement && tries > 0 && flags == 1 && u.frame_register.is_none();
        ensure!(
            tries == 0 || source || rethrow || returning,
            "FH3 catch needs continuation rebinding"
        );
        ensure!(!source || tries > 0, "expected FH3 catch owner");
        // MSVC can retain a noexcept descriptor without any unwind actions.
        // Only placement can reuse that shape. cleanup_states with zero
        // states still requires the sole threshold to name the inactive state.
        let empty = placement && n == 0 && actions == 0 && flags == 5 && count == 1;
        ensure!(
            empty || ((1..=16384).contains(&n) && (1..=16384).contains(&count)),
            "invalid FH3 table count"
        );
        let valid_slot = |offset: u32| {
            (offset>=32 || (placement && tries==0 && flags==1 && !u.exception_handler && u.termination_handler)) && offset.is_multiple_of(8) && u.codes.iter().any(|c|
                matches!(c.op, Operation::Allocate{bytes} if offset.checked_add(8).is_some_and(|v|v<=bytes)))
        };
        ensure!(valid_slot(slot), "invalid FH3 unwind slot");
        if stationary {
            ensure!(
                slot == 40
                    && flags == 1
                    && tries > 0
                    && tries <= 8
                    && u.frame_register == Some(5)
                    && u.frame_offset == 48
                    && u.stack_bytes == 56,
                "unsupported stationary FH3 frame"
            );
        }
        let action_bytes = if empty {
            &[][..]
        } else {
            read(actions, n as usize * 8)?
        };
        for (i, pair) in action_bytes.as_chunks::<8>().0.iter().enumerate() {
            let prev = word(pair, 0);
            let action = word(pair, 1);
            ensure!(
                prev == u32::MAX || prev < i as u32,
                "invalid FH3 predecessor"
            );
            if action != 0 {
                if stationary {
                    self.stationary_cleanup(action)?;
                }
                ensure!(
                    !(row.begin_rva..row.end_rva).contains(&action),
                    "local FH3 cleanup"
                );
                self.pe.code(
                    action,
                    action.checked_add(1).context("FH3 cleanup overflow")?,
                )?;
            }
        }
        let table = read(ips, count as usize * 8)?;
        let mut scopes = ScopeMap::default();
        let mut records = Vec::new();
        let mut aligned = false;
        let mut scoped_calls = false;
        let mut pieces = BTreeMap::new();
        if tries != 0 {
            // Returning catches must be bound to a complete group below.
            ensure!(
                tries <= n && tries <= 256 && u.exception_handler,
                "invalid FH3 try count"
            );
            let mut budget = 256;
            let mut body_budget = 4096usize;
            // Identical unwind records can be folded by the linker. Only
            // intern complete, immutable catch records of this owner. Other
            // tables and even partial overlaps must still fail read().
            let mut catch_records = BTreeMap::new();
            for t in read(handlers, tries as usize * 20)?.as_chunks::<20>().0 {
                let [first, last, catch_last, num, at] = try_header(t, n, &mut budget)?;
                ensure!(
                    !(rethrow || returning) || num == 1 || (returning && tries == 1),
                    "multiple FH3 catch handlers"
                );
                let mut catches = Vec::new();
                for h in read(at, num as usize * 20)?.as_chunks::<20>().0 {
                    let [adjectives, ty, obj, funclet, disp] = std::array::from_fn(|i| word(h, i));
                    let type_rva = match (adjectives, ty) {
                        (0x40, 0) if obj == 0 && catches.len() + 1 == num as usize => None,
                        (8 | 0, ty)
                            if (adjectives == 8 || returning || (stationary && obj == 0))
                                && ty != 0
                                && ty.is_multiple_of(8)
                                && self.pe.read(ty, 17)?[16] != 0 =>
                        {
                            Some(ty)
                        }
                        _ => anyhow::bail!("unsupported FH3 catch type"),
                    };
                    // A by-value int uses a four-byte slot, unlike a reference.
                    // Only the exact built-in type is sufficient evidence of its size.
                    if obj != 0 && adjectives == 0 {
                        ensure!(
                            returning
                                && tries > 1
                                && obj >= 32
                                && obj.is_multiple_of(4)
                                && obj.checked_add(4).is_some_and(|end| {
                                    (end <= slot || obj >= slot + 8) && u.codes.iter().any(|c|
                                    matches!(c.op, Operation::Allocate{bytes} if end <= bytes))
                                })
                                && self.pe.read(ty, 19)?[16..] == *b".H\0",
                            "invalid FH3 integer object"
                        );
                        self.unpatched_fh3(
                            ty.checked_add(16).context("FH3 type overflow")?,
                            ty.checked_add(19).context("FH3 type overflow")?,
                        )?;
                    } else {
                        ensure!(
                            obj == 0 || (obj != slot && valid_slot(obj)),
                            "invalid FH3 catch object"
                        );
                    }
                    let f = self.map.lookup(funclet).context("missing FH3 funclet")?;
                    let cu = f.unwind.as_ref().context("missing FH3 funclet unwind")?;
                    ensure!(
                        funclet >= row.end_rva
                            && funclet == f.range.begin_rva
                            && !pieces.contains_key(&funclet)
                            && cu.version == 1
                            && cu.chain.is_none()
                            && cu.handler_rva == u.handler_rva
                            && cu.termination_handler
                            && cu.exception_handler
                            && cu.frame_register.is_none()
                            && u64::from(disp) == cu.stack_bytes + 16
                            && cu.prologue_size >= 5
                            && self
                                .pe
                                .code(funclet, f.range.end_rva)?
                                .starts_with(&[0x48, 0x89, 0x54, 0x24, 0x10]),
                        "invalid FH3 funclet frame"
                    );
                    let offset =
                        crate::unwind::trailer_offset(self.pe.read(f.range.unwind_rva, 4)?[2]);
                    let key = (f.range.unwind_rva, offset + 8);
                    let tail = if let Some(&bytes) = catch_records.get(&key) {
                        bytes
                    } else {
                        let bytes = read(key.0, key.1)?;
                        if rethrow || (returning && (tries > 1 || num > 1)) {
                            catch_records.insert(key, bytes);
                        }
                        bytes
                    };
                    ensure!(
                        tail[offset + 4..] == info.to_le_bytes(),
                        "different FH3 owner"
                    );
                    if stationary {
                        ensure!(f.range.end_rva - funclet <= 96, "stationary catch extent");
                    }
                    let body = self.at_with_budget(funclet, &BTreeSet::new(), body_budget)?;
                    ensure!(body.unvisited.is_empty(), "incomplete FH3 catch body");
                    let continuations = if rethrow || returning {
                        body_budget = body_budget
                            .checked_sub(body.instructions().count())
                            .context("FH3 rethrow budget")?;

                        records.push(rethrow::Record {
                            row: f.range,
                            unwind: tail.to_vec(),
                            region: *t,
                            handler: *h,
                            resume_load: None,
                            last_call: body
                                .instructions()
                                .filter(|l| l.instruction.flow == Flow::Call)
                                .map(|l| l.rva)
                                .max(),
                        });
                        if returning
                            && type_rva.is_none()
                            && self.pe.code(funclet, f.range.end_rva)?.ends_with(&[0xcc])
                        {
                            self.frame_rethrow(&body, u, cu, slot)?;
                            vec![]
                        } else if returning {
                            if let Some((rva, size)) = self.pe.directory(10)?
                                && size >= 148
                            {
                                // A guard table would also need a new entry for the moved continuation.
                                let config = self
                                    .pe
                                    .readonly_data(rva, 148)
                                    .context("invalid load configuration")?;
                                ensure!(
                                    word(config, 36) & 0x0040_0000 == 0,
                                    "guarded EH continuation"
                                );
                            }
                            self.unpatched_fh3(funclet, f.range.end_rva)?;
                            let targets = Self::catch_returns(funclet, &body)?;
                            let load = rethrow::return_frame(
                                cu,
                                u.frame_offset,
                                self.pe.code(funclet, f.range.end_rva)?,
                            )?;
                            records.last_mut().context("missing catch")?.resume_load =
                                Some(funclet.checked_add(load).context("catch load overflow")?);
                            (aligned, scoped_calls) = rethrow::return_body(&body, u, cu, slot)?;
                            ensure!(
                                num == 1 || !(aligned || scoped_calls),
                                "nonuniform FH3 siblings"
                            );
                            ensure!(
                                !(aligned || scoped_calls) || (obj == 0 && tries == 1),
                                "aligned catch object"
                            );
                            ensure!(targets.len() == 1, "multiple FH3 exits");
                            targets
                        } else {
                            ensure!(type_rva.is_none(), "typed FH3 rethrow");
                            self.fh3_rethrow(row, f.range, u, tail, &body)?;
                            vec![]
                        }
                    } else if stationary
                        && !body
                            .instructions()
                            .any(|l| l.instruction.flow == Flow::Return)
                    {
                        // The stationary verifier must prove the complete terminal body.
                        vec![]
                    } else {
                        Self::catch_returns(funclet, &body)?
                    };
                    for &pc in &continuations {
                        // Only owner destinations are CFG roots. The group proof
                        // must bind every other PC to an enclosing catch epilogue.
                        if returning && tries > 1 && pc >= row.end_rva {
                            continue;
                        }
                        ensure!(
                            pc > row.begin_rva
                                && pc < row.end_rva
                                && pc - row.begin_rva >= u32::from(u.prologue_size),
                            "invalid FH3 continuation"
                        );
                        scopes.continuations.insert(pc);
                    }
                    let bounds = body.instructions().map(|l| l.rva).collect();
                    pieces.insert(funclet, (f.range, bounds));
                    catches.push(Catch {
                        adjectives,
                        type_rva,
                        object_offset: (obj != 0).then_some(obj),
                        funclet,
                        from_funclet_return: !continuations.is_empty(),
                        continuations,
                    });
                }
                scopes.regions.push(TryRegion {
                    first,
                    last,
                    catch_last,
                    handlers: catches,
                });
            }
        }
        let (g, resumes) = self.eh_walk(row, &scopes.continuations, expand)?;
        ensure!(g.issues.is_empty(), "invalid FH3 graph");
        ensure!(
            slot >= 32 || g.private_fh3_leaf_slot(u, slot),
            "invalid FH3 unwind slot"
        );
        // These are comparison thresholds, never control-flow roots. MSVC
        // can mark the open lower bound after an instruction start as PC+1.
        // Fixed-width emission preserves both forms without rounding.
        let bounds: BTreeSet<_> = g.instructions().map(|i| i.rva).collect();
        ensure!(
            scopes
                .continuations
                .iter()
                .all(|pc| g.blocks.iter().any(|b| b.begin_rva == *pc)),
            "missing FH3 continuation"
        );
        let fh3 = if source || rethrow || returning {
            pieces.insert(row.begin_rva, (row, bounds));
            scopes.contributions = catch_states(
                n,
                table,
                pieces,
                rethrow,
                returning && scopes.continuations.is_empty(),
            )?;
            if rethrow || returning {
                let proof = if returning {
                    for &(lo, hi) in &ranges {
                        self.unpatched_fh3(lo, hi)?;
                    }
                    rethrow::return_proof(
                        row,
                        &scopes,
                        action_bytes,
                        records,
                        aligned,
                        scoped_calls,
                        self.map.headers.image_size,
                    )?
                } else {
                    self.fh3_rethrow_states(row, &scopes, action_bytes, &ranges, records)?
                };
                Some(CleanupMap {
                    start: row.begin_rva,
                    prefix: record.to_vec(),
                    info: data.try_into()?,
                    ips: table.to_vec(),
                    terminal: None,
                    rethrow: Some(proof),
                })
            } else {
                None
            }
        } else {
            let mut bounds = bounds;
            let terminal = table
                .as_chunks::<8>()
                .0
                .last()
                .filter(|last| placement && word(*last, 1) == 0)
                .and_then(|last| self.cleanup_terminal_table(&g, word(last, 0), &resumes));
            if let Some((_, p)) = terminal {
                // Strict monotonicity ensures only this last comparison
                // can use the added boundary. Never add it to the CFG.
                bounds.insert(p.table);
            }
            let states = cleanup_states(row, n, table, &bounds, placement)?;
            scopes.contributions.insert(row.begin_rva, states);
            Some(CleanupMap {
                start: row.begin_rva,
                prefix: record.to_vec(),
                info: data.try_into()?,
                ips: table.to_vec(),
                terminal,
                rethrow: None,
            })
        };
        Ok((
            g,
            resumes,
            SourceHandler {
                scopes,
                handler_rva: u.handler_rva.context("missing FH3 handler")?,
                cookie: None,
                cookie_alignment: None,
                fh3,
            },
        ))
    }
}

// Adjacent funclets can share an end/start RVA. A threshold there
// belongs to the next entry. For a frame-based terminal rethrow an
// inactive threshold at the exact owner end can close the owner map,
// provided there is a gap before the next contribution.
fn catch_states(
    states: u32,
    mut table: &[u8],
    pieces: BTreeMap<u32, (RuntimeFunction, BTreeSet<u32>)>,
    rethrow: bool,
    terminal: bool,
) -> Result<BTreeMap<u32, BTreeMap<u32, Option<u32>>>> {
    let mut contributions = BTreeMap::new();
    let mut pieces = pieces.into_iter().peekable();
    while let Some((start, (piece, bounds))) = pieces.next() {
        let sentinel = terminal
            && contributions.is_empty()
            && pieces.peek().is_some_and(|(next, _)| *next > piece.end_rva);
        let bytes = table
            .as_chunks::<8>()
            .0
            .iter()
            .take_while(|pair| {
                word(*pair, 0) < piece.end_rva
                    || (sentinel && word(*pair, 0) == piece.end_rva && word(*pair, 1) == u32::MAX)
            })
            .count()
            * 8;
        let (part, next) = table.split_at(bytes);
        ensure!(!part.is_empty(), "missing FH3 contribution");
        // A pinned catch can inherit state zero from the preceding
        // contribution until its prologue ends. The rethrow proof checks
        // that exact transition against the original, unmodified table.
        let late = rethrow && !contributions.is_empty();
        contributions.insert(start, cleanup_states(piece, states, part, &bounds, late)?);
        table = next;
    }
    ensure!(table.is_empty(), "unowned FH3 state");
    Ok(contributions)
}

fn try_header(entry: &[u8; 20], states: u32, budget: &mut u32) -> Result<[u32; 5]> {
    let fields = std::array::from_fn(|i| word(entry, i));
    let [first, last, catch_last, count, table] = fields;
    ensure!(
        first <= last && last < catch_last && catch_last < states,
        "invalid FH3 try interval"
    );
    ensure!(
        count > 0 && table != 0 && table.is_multiple_of(4),
        "invalid FH3 catch table"
    );
    *budget = budget.checked_sub(count).context("FH3 catch budget")?;
    Ok(fields)
}

// A placement may start before the first state transition. The original
// table and all instruction offsets move by the same delta. Do not invent
// a transition at entry or use a threshold as a new control-flow root.
fn cleanup_states(
    row: RuntimeFunction,
    n: u32,
    table: &[u8],
    bounds: &BTreeSet<u32>,
    placement: bool,
) -> Result<BTreeMap<u32, Option<u32>>> {
    let mut states = BTreeMap::new();
    for pair in table.as_chunks::<8>().0 {
        let pc = word(pair, 0);
        let state = word(pair, 1);
        // A one-past-end sentinel can only close the active cleanup.
        let valid = if pc == row.end_rva {
            state == u32::MAX
        } else {
            pc < row.end_rva
                && (bounds.contains(&pc) || pc.checked_sub(1).is_some_and(|v| bounds.contains(&v)))
        };
        ensure!(
            states.last_key_value().map_or(
                pc == row.begin_rva || (placement && pc > row.begin_rva && pc < row.end_rva),
                |(&last, _)| pc > last
            ) && valid
                && (state == u32::MAX || state < n),
            "invalid FH3 state boundary"
        );
        states.insert(pc, (state != u32::MAX).then_some(state));
    }
    Ok(states)
}
