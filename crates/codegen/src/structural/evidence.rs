//! SSA-only evidence from bounded, independently decoded case blocks.
//! Building this index cannot invoke landing checks or depend on compilation order.
use super::*;

// MSVC C filters call short stack-neutral adapters which permute the
// argument registers before jumping to the original RDX. This checks only
// the direct call boundary. The register jump is deliberately opaque.
fn filter_adapter(mut next: impl FnMut(u32) -> Option<Decoded>, mut pc: u32) -> Option<u32> {
    let mut target = 2;
    for _ in 0..5 {
        let i = next(pc)?;
        if i.modifier.is_some() || i.len == 0 {
            return None;
        }
        pc = pc.checked_add(i.len.into())?;
        match (i.flow, i.mnemonic, i.operands.as_slice()) {
            (Flow::Jump, "jmp", [Operand::Register { name, bits: 64 }])
                if integer_view(name, 64)?.0 == target =>
            {
                return Some(pc);
            }
            (
                Flow::Next,
                "mov",
                [
                    Operand::Register {
                        name: dst,
                        bits: width,
                    },
                    Operand::Register { name: src, bits },
                ],
            ) if width == bits && matches!(*width, 32 | 64) => {
                let dest = integer_view(dst, *width)?.0;
                let source = integer_view(src, *bits)?.0;
                if !matches!(dest, 0..=2 | 8..=11) || !matches!(source, 0..=2 | 8..=11) {
                    return None;
                }
                if source == target && *width == 64 {
                    target = dest;
                } else if dest == target {
                    return None;
                }
            }
            _ => return None,
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq)]
enum GapLayout {
    Packed,
    Single,
    WithTail,
}

#[derive(Clone, Copy)]
enum GapTail {
    SingleLeaf { owner: u32 },
    RuntimeEntry,
}

#[derive(Default)]
pub(super) struct Transfers(BTreeMap<u32, [(u32, u32); 2]>);

impl Transfers {
    fn add(&mut self, target: u32, site: (u32, u32)) {
        let pair = self.0.entry(target).or_insert([site; 2]);
        if pair[0].0 != site.0 {
            pair[1] = site;
        }
    }
    pub(super) fn other(&self, owner: u32, target: u32) -> Option<(u32, u32)> {
        self.0
            .get(&target)?
            .iter()
            .copied()
            .find(|(from, _)| *from != owner)
    }
    pub(super) fn conflicts(&self, start: u32, pc: u32, end: u32) -> bool {
        self.0.range(start..pc).next().is_some() || self.0.range(pc + 1..end).next().is_some()
    }
}
pub(super) fn sole_fallthrough(blocks: &[volcanica_core::cfg::Block], at: u32) -> bool {
    let mut incoming = blocks
        .iter()
        .flat_map(|b| b.edges.iter().map(move |e| (b, e)))
        .filter(|(_, e)| e.target_rva == Some(i64::from(at)));
    let Some((pred, edge)) = incoming.next() else {
        return false;
    };
    incoming.next().is_none()
        && edge.kind == EdgeKind::Fallthrough
        && edge.resolution == Resolution::Block
        && pred.end_rva == at
        && pred
            .instructions
            .last()
            .is_some_and(|i| i.rva == edge.from_rva && i.instruction.flow == Flow::Next)
}

// An unwind row can start with a scheduled save between index
// extension and the table load. Join only the backward slice, keeping
// both physical blocks and the row boundary in every layout proof.
pub(super) fn row_dispatch(
    g: &Graph,
    b: &volcanica_core::cfg::Block,
    roots: &BTreeSet<u32>,
    cases: &BTreeSet<u32>,
) -> Option<volcanica_core::cfg::Block> {
    if !roots.contains(&b.begin_rva)
        || cases.contains(&b.begin_rva)
        || b.instructions.len() > 32
        || !sole_fallthrough(&g.blocks, b.begin_rva)
    {
        return None;
    }
    let idx = g
        .blocks
        .binary_search_by_key(&b.begin_rva, |p| p.begin_rva)
        .ok()?;
    let prior = &g.blocks[idx.checked_sub(1)?];
    if prior.end_rva != b.begin_rva
        || roots.contains(&prior.begin_rva)
        || cases.contains(&prior.begin_rva)
        || prior.edges.len() != 1
        || !matches!(prior.instructions.as_slice(), [ext] if ext.instruction.modifier.is_none()
            && matches!(ext.instruction.mnemonic, "cdqe" | "movsxd"))
    {
        return None;
    }
    Some(volcanica_core::cfg::Block {
        begin_rva: prior.begin_rva,
        end_rva: b.end_rva,
        instructions: prior
            .instructions
            .iter()
            .chain(&b.instructions)
            .cloned()
            .collect(),
        edges: b.edges.clone(),
    })
}

pub(super) fn covers_table<'a>(
    row: RuntimeFunction,
    proofs: impl Iterator<Item = &'a bounds::Proof>,
) -> bool {
    let mut spans = BTreeMap::new();
    for p in proofs.filter(|p| (row.begin_rva..row.end_rva).contains(&p.table)) {
        if p.image_load.is_none() || !(1..=16384).contains(&p.slots) {
            return false;
        }
        let Some(end) = p
            .table
            .checked_add(4 * p.slots as u32)
            .and_then(|end| end.checked_add(p.remap.map_or(0, |(_, n)| n)))
        else {
            return false;
        };
        if spans.insert(p.table, end).is_some_and(|prev| prev != end) {
            return false;
        }
    }
    let mut pc = row.begin_rva;
    for (start, end) in spans {
        if start != pc {
            return false;
        }
        pc = end;
    }
    pc == row.end_rva && pc > row.begin_rva
}

// Only a RIP-relative qword load into RAX followed by JMP RAX.
fn register_import_slot(pc: u32, code: &[u8]) -> Option<u32> {
    let [0x48, 0x8b, 0x05, a, b, c, d, 0xff, 0xe0] = code else {
        return None;
    };
    pc.checked_add(7)?
        .checked_add_signed(i32::from_le_bytes([*a, *b, *c, *d]))
}

fn direct_relay(i: &Decoded, dest: u32, gap: std::ops::Range<u32>) -> bool {
    i.flow == Flow::Jump
        && i.mnemonic == "jmp"
        && i.modifier.is_none()
        && i.len == 5
        && i.direct_target() == Some(i64::from(dest))
        && !gap.contains(&dest)
}

fn isolated_tail(i: &Decoded, limit: u32, end: u32, pending: &BTreeSet<u32>) -> bool {
    i.flow == Flow::Jump
        && i.mnemonic == "jmp"
        && end < limit
        && pending.contains(&end)
        && matches!(i.operands.as_slice(),[Operand::Relative{target_rva,encoded_bits:32,..}] if *target_rva>=i64::from(limit))
}

fn separate_thunk(begin: u32, end: u32, target: u32) -> bool {
    target
        .checked_add(6)
        .is_some_and(|limit| limit <= begin || target >= end)
}

fn zero_pop_return(i: &Decoded) -> bool {
    i.flow == Flow::Return
        && i.mnemonic == "ret"
        && i.modifier.is_none()
        && i.len == 3
        && matches!(
            i.operands.as_slice(),
            [Operand::Immediate {
                raw: 0,
                encoded_bits: 16,
                ..
            }]
        )
}

impl Image<'_, '_> {
    pub(super) fn transfer_index(&self) -> Transfers {
        let mut index = Transfers::default();
        if let Ok(d) = self.analyzer.discovery() {
            for &owner in d.switch_owners() {
                if let Some(graph) = self.independent_cases(owner) {
                    for e in graph.edges() {
                        if e.resolution == Resolution::ExecutableGap
                            && matches!(e.kind, EdgeKind::Jump | EdgeKind::Call)
                            && let Some(pc) = e.target_rva.and_then(|t| u32::try_from(t).ok())
                        {
                            index.add(pc, (owner, e.from_rva));
                        }
                    }
                }
            }
        }
        index
    }
    fn independent_cases(&self, owner: u32) -> Option<Graph> {
        let a = self.analyzer;
        let g = a.survey_graph(owner).ok()?;
        if !g.issues.is_empty()
            || g.origin != Origin::Runtime
            || self
                .fields
                .range(owner.saturating_sub(7)..g.range.end_rva)
                .any(|(&r, &w)| r + w > owner)
        {
            return None;
        }
        let mut roots = BTreeSet::new();
        let mut sites = BTreeMap::new();
        for b in &g.blocks {
            if b.edges
                .iter()
                .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
                && let Some((Some(proof), targets)) =
                    self.dispatch(&g, b, &BTreeSet::new(), true, false)
            {
                sites.insert(b.begin_rva, proof);
                roots.extend(targets);
                if roots.len() > 65536 {
                    return None;
                }
            }
        }
        if roots.is_empty() {
            return None;
        }
        // Require a second decode from all case leaders, with the same bounds
        // still valid. A new path into a guard or consumer vetoes the proof.
        let expanded = a.survey_with_roots(owner, &roots).ok()?;
        if !expanded.issues.is_empty() {
            return None;
        }
        for b in &expanded.blocks {
            if let Some(p) = sites.remove(&b.begin_rva)
                && self.dispatch(&expanded, b, &roots, true, false)?.0 != Some(p)
            {
                return None;
            }
        }
        if !sites.is_empty() {
            return None;
        }
        let starts: BTreeSet<_> = expanded.instructions().map(|i| i.rva).collect();
        (roots.is_subset(&starts) && g.instructions().all(|l| starts.contains(&l.rva)))
            .then_some(expanded)
    }

    // A short frameless adapter with no interior entry points and a
    // direct tail into a separate recorded function. Leave the call
    // targeting the adapter, including all argument-home accesses.
    pub(super) fn adjacent_tail(&self, owner: u32, entry: u32) -> Option<()> {
        let a = self.analyzer;
        let disc = a.discovery().ok()?;
        let transfers = self.transfers.get_or_init(|| self.transfer_index());
        let mut pc = entry;
        for _ in 0..16 {
            let i = self.external_instruction(entry, pc).ok()?;
            let end = pc.checked_add(u32::from(i.len))?;
            if i.len == 0
                || i.modifier.is_some()
                || disc.gap_edge_in(entry + 1, end)
                || disc.candidates.range(entry..end).next().is_some()
                || (pc..end).any(|x| disc.lookup(x).is_some())
                || transfers.conflicts(entry, entry, end)
                || (end > entry + 1 && a.referenced_span(entry + 1, end).ok()?)
            {
                return None;
            }
            match i.flow {
                Flow::Next if i.mnemonic == "mov" => {
                    let home = |op: &Operand| {
                        matches!(op, Operand::Memory {
                        base: Some("rsp"), index: None, address_bits: 64, segment: None,
                        displacement, bits, ..
                    } if matches!(bits, 8 | 16 | 32 | 64) && *displacement >= 8
                        && *displacement <= 40 - i32::from(*bits / 8))
                    };
                    if i.operands
                        .iter()
                        .any(|op| matches!(op, Operand::Memory { .. }) && !home(op))
                        || !(preserves_frame(&i) || i.operands.first().is_some_and(home))
                    {
                        return None;
                    }
                    pc = end;
                }
                Flow::Jump if pc > entry => {
                    let dst = u32::try_from(i.direct_target()?).ok()?;
                    let row = a.map().lookup(dst)?;
                    return (dst != owner
                        && row.range.begin_rva == dst
                        && row.unwind.is_some()
                        && !self.findings.contains(&dst))
                    .then_some(());
                }
                _ => return None,
            }
        }
        None
    }

    // Recover a zero-padding boundary by decoding from a different
    // recorded owner. Never search backwards for a plausible opcode.
    pub(super) fn packed_boundary(&self, owner: u32, target: u32) -> Option<u32> {
        let a = self.analyzer;
        let rows = &a.map().functions;
        let n = rows.partition_point(|f| f.range.begin_rva < target);
        let prev = rows.get(n.checked_sub(1)?)?;
        let mut pc = prev.range.end_rva;
        if pc >= target
            || target - pc > 1024
            || prev.range.begin_rva == owner
            || prev.unwind.is_none()
            || self.findings.contains(&prev.range.begin_rva)
        {
            return None;
        }
        let disc = a.discovery().ok()?;
        let index = self.transfers.get_or_init(|| self.transfer_index());
        for _ in 0..32 {
            let start = pc;
            while pc < target && pc - start < 15 && a.code_bytes(pc, pc + 1).ok()? == [0xcc] {
                pc += 1;
            }
            if !pc.is_multiple_of(4)
                || pc >= target
                || (start < pc
                    && (a.referenced_span(start, pc).ok()?
                        || disc.gap_edge_in(start, pc)
                        || index.conflicts(start, pc, pc + 1)
                        || (start..pc)
                            .any(|v| disc.lookup(v).is_some() || self.symbols.contains(&v))
                        || self
                            .fields
                            .range(start.saturating_sub(7)..pc)
                            .any(|(&r, &w)| r + w > start)))
            {
                return None;
            }
            pc = self.packed_leaf(pc, true)?;
            if pc == target {
                return Some(target);
            }
            if pc > target {
                return None;
            }
        }
        None
    }

    // A leaf is evidence of instruction boundaries only. Decode every
    // forward branch arm, requiring each target to be an instruction
    // start. A backwards tail must reach a separately checked endpoint.
    pub(super) fn packed_leaf(&self, begin: u32, allow_tail: bool) -> Option<u32> {
        self.leaf_end(begin, allow_tail, false, None, None)
    }

    // The caller's personality does not change the bytes between two
    // independent runtime anchors. Preserve the existing proof preference,
    // then try the complementary tiling only on a relocated direct call.
    // Neither proof claims a callee contract or supplies unwind coverage.
    pub(super) fn relocated_call_landing(
        &self,
        owner: u32,
        target: u32,
        handler: bool,
    ) -> Option<LandingEvidence> {
        let prove = |isolated| {
            if isolated {
                self.isolated_call(owner, target)
            } else {
                self.packed_call(owner, target)
            }
        };
        prove(handler)
            .or_else(|| self.padded_call(owner, target))
            .or_else(|| prove(!handler))
    }

    // A sequence of aligned ENDBR64 relay slots can precede a CPU
    // dispatcher. Establish the boundary from a recorded predecessor.
    // This evidence supplies neither a target ABI nor an unwind record.
    pub(super) fn dispatcher_call(&self, owner: u32, target: u32) -> Option<LandingEvidence> {
        let a = self.analyzer;
        if !target.is_multiple_of(16)
            || owner == target
            || !a.matches_code(target, &[0xf3, 0x0f, 0x1e, 0xfa])
        {
            return None;
        }
        let d = a.discovery().ok()?;
        let other = d.other_landing(owner, target)?;
        let index = self.transfers.get_or_init(|| self.transfer_index());
        let free = |lo: u32, hi: u32| {
            lo == hi
                || lo < hi
                    && !d.gap_edge_in(lo, hi)
                    && index.0.range(lo..hi).next().is_none()
                    && matches!(a.referenced_span(lo, hi), Ok(false))
                    && self.symbols.range(lo..hi).next().is_none()
                    && !self
                        .fields
                        .range(lo.saturating_sub(7)..hi)
                        .any(|(&r, &w)| r + w > lo)
                    && (lo..hi).all(|p| {
                        d.lookup(p).is_none()
                            && a.map().lookup(p).is_none()
                            && !a.is_indirect_entry(p)
                    })
        };
        let end = target.checked_add(4)?;
        let first = self.external_instruction(target, target).ok()?;
        if first.mnemonic != "endbr64"
            || first.len != 4
            || d.lookup(target).is_some()
            || !free(target + 1, end)
        {
            return None;
        }
        // Scan at most 512 bytes backward, stopping at the nearest known end.
        let (mut at, anchor) = (1..=32).find_map(|n| {
            let pc = target.checked_sub(16 * n)?;
            if pc < 16 {
                return None;
            }
            Some((pc, self.aligned_end(owner, pc)?))
        })?;
        a.rx_code_bytes(anchor, end)?;
        if a.map()
            .lookup(anchor - 1)
            .is_some_and(|r| r.range.begin_rva == owner)
            || !free(anchor, at)
            || !self.nop_span(anchor, at)
        {
            return None;
        }
        let mut slots = BTreeSet::new();
        while at < target {
            if self
                .fields
                .range(at.saturating_sub(7)..=at)
                .any(|(&r, &w)| r + w > at)
                || !a.matches_code(at, &[0xf3, 0x0f, 0x1e, 0xfa])
                || d.lookup(at).is_some()
                || a.map().lookup(at).is_some()
            {
                return None;
            }
            if a.matches_code(at + 4, &[0xe9]) {
                let jump = self.external_instruction(at, at + 4).ok()?;
                let dest = u32::try_from(jump.direct_target()?).ok()?;
                if !direct_relay(&jump, dest, anchor..end)
                    || !self.nop_span(at + 9, at + 16)
                    || !free(at + 1, at + 16)
                {
                    return None;
                }
                // The relay stays in place. Check that its destination is executable
                // and does not enter the middle of a known function.
                a.rx_code_bytes(dest, dest.checked_add(1)?)?;
                if a.map()
                    .lookup(dest)
                    .is_some_and(|r| r.range.begin_rva != dest)
                    || d.lookup(dest).is_some_and(|r| r.range.begin_rva != dest)
                {
                    return None;
                }
                slots.insert(at);
                at += 16;
            } else {
                if slots.len() < 2 || d.other_landing(owner, at).is_none() {
                    return None;
                }
                let next = self.dispatcher_end(at, target, &slots)?;
                let aligned = next.checked_next_multiple_of(16)?;
                if aligned - next > 15
                    || aligned >= target
                    || !free(at + 1, aligned)
                    || !self.nop_span(next, aligned)
                {
                    return None;
                }
                slots.clear();
                at = aligned;
            }
        }
        if at != target || slots.len() < 2 {
            return None;
        }
        Some(LandingEvidence {
            target,
            length: first.len,
            padding_start: target - 7,
            corroborating_edge: Some(other),
            forwarding_end: None,
        })
    }

    // Each conditional skips one complete stack release and tail jump.
    // The last arm initializes the feature word and retries at a decoded
    // instruction in the first test. Never follow an indirect transfer.
    fn dispatcher_end(&self, entry: u32, limit: u32, slots: &BTreeSet<u32>) -> Option<u32> {
        let a = self.analyzer;
        if !a.matches_code(entry + 4, &[0x48, 0x83, 0xec, 8]) {
            return None;
        }
        let mut first = BTreeSet::new();
        let mut used = BTreeSet::new();
        let mut pc = entry + 8;
        while pc < limit {
            let i = self.external_instruction(entry, pc).ok()?;
            if i.modifier.is_some() || i.len == 0 {
                return None;
            }
            let end = pc.checked_add(i.len.into())?;
            match i.flow {
                Flow::Next
                    if preserves_frame(&i)
                        && matches!(i.mnemonic, "mov" | "and" | "test" | "cmp") =>
                {
                    if used.is_empty() {
                        first.insert(pc);
                    }
                    pc = end;
                }
                Flow::Conditional if a.matches_code(end, &[0x48, 0x83, 0xc4, 8]) => {
                    let jump = self.external_instruction(entry, end + 4).ok()?;
                    let dest = u32::try_from(jump.direct_target()?).ok()?;
                    pc = (end + 4).checked_add(jump.len.into())?;
                    if pc > limit
                        || i.direct_target() != Some(i64::from(pc))
                        || !slots.contains(&dest)
                        || !used.insert(dest)
                        || !direct_relay(&jump, dest, entry..limit)
                    {
                        return None;
                    }
                }
                Flow::Call if &used == slots => {
                    let init = u32::try_from(i.direct_target()?).ok()?;
                    if !self.known_endpoint(init) || (entry..limit).contains(&init) {
                        return None;
                    }
                    let back = self.external_instruction(entry, end).ok()?;
                    if back.mnemonic != "jmp"
                        || back.flow != Flow::Jump
                        || back.modifier.is_some()
                        || !first.contains(&u32::try_from(back.direct_target()?).ok()?)
                    {
                        return None;
                    }
                    return end.checked_add(back.len.into()).filter(|&pc| pc <= limit);
                }
                _ => return None,
            }
        }
        None
    }

    // A complete, frame-neutral leaf can close the proof before the next
    // runtime row. Do not infer an ABI, publish an entry, or use this
    // evidence for a jump. The direct call keeps its original target.
    pub(super) fn closed_leaf_call(&self, owner: u32, target: u32) -> Option<LandingEvidence> {
        self.closed_leaf_landing(owner, target, None)
    }

    pub(super) fn closed_leaf_landing(
        &self,
        owner: u32,
        target: u32,
        c_filter: Option<&Graph>,
    ) -> Option<LandingEvidence> {
        if target == owner {
            return None;
        }
        let a = self.analyzer;
        let d = a.discovery().ok()?;
        if d.lookup(target).is_some() || a.map().lookup(target).is_some() {
            return None;
        }
        let first = self.boundary_instruction(target, target, true).ok()?;
        if matches!(first.mnemonic, "nop" | "int3") {
            return None;
        }
        let transfers = self.transfers.get_or_init(|| self.transfer_index());
        let clear = |lo: u32, hi: u32| {
            lo == hi
                || (lo < hi
                    && !d.gap_edge_in(lo, hi)
                    && transfers.0.range(lo..hi).next().is_none()
                    && matches!(a.referenced_span(lo, hi), Ok(false))
                    && self.symbols.range(lo..hi).next().is_none()
                    && !self
                        .fields
                        .range(lo.saturating_sub(7)..hi)
                        .any(|(&p, &w)| p + w > lo)
                    && (lo..hi).all(|p| {
                        d.lookup(p).is_none()
                            && a.map().lookup(p).is_none()
                            && !a.is_indirect_entry(p)
                    }))
        };
        let rows = &a.map().functions;
        let n = rows.partition_point(|f| f.range.begin_rva < target);
        let left = rows.get(n.checked_sub(1)?)?;
        let anchor = left.range.end_rva;
        if anchor > target || left.unwind.is_none() || self.findings.contains(&left.range.begin_rva)
        {
            return None;
        }
        let limit = rows.get(n).map_or(u32::MAX, |r| r.range.begin_rva);
        let gap = Some((anchor, limit));
        let leaf = |pc: u32| {
            self.leaf_end(pc, false, false, None, gap).or_else(|| {
                if c_filter.is_none()
                    || !pc.is_multiple_of(4)
                    || rows.get(n)?.unwind.is_none()
                    || self.findings.contains(&limit)
                {
                    return None;
                }
                let end = filter_adapter(|at| self.boundary_instruction(pc, at, true).ok(), pc)?;
                let stop = end.checked_add(1)?;
                if stop > limit
                    || !clear(end, stop)
                    || !a.rx_code_bytes(pc, stop)?.ends_with(&[0xcc])
                {
                    return None;
                }
                Some(end)
            })
        };
        // A one-instruction dispatch stub can occupy the entire gap
        // between two runtime rows. Its target is still opaque. Only the
        // incoming direct call's original destination is being certified.
        let isolated_dispatch = first.flow == Flow::Jump
            && first.mnemonic == "jmp"
            && first.modifier.is_none()
            && matches!(
                first.operands.as_slice(),
                [Operand::Memory {
                    base: Some("rcx" | "rdx" | "r8" | "r9"),
                    index: None,
                    address_bits: 64,
                    segment: None,
                    bits: 64,
                    ..
                }]
            );
        let end = if isolated_dispatch {
            let stop = target.checked_add(u32::from(first.len))?;
            if left.range.begin_rva == owner
                || rows.get(n)?.unwind.is_none()
                || self.findings.contains(&limit)
                || target - anchor > 15
                || limit.checked_sub(stop)? > 15
                || !clear(anchor, target)
                || !clear(stop, limit)
            {
                return None;
            }
            let all = a.rx_code_bytes(anchor, limit)?;
            if !all[..(target - anchor) as usize]
                .iter()
                .chain(&all[(stop - anchor) as usize..])
                .all(|&b| b == 0xcc)
            {
                return None;
            }
            stop
        } else {
            leaf(target)?
        };
        if end > limit || !clear(target + 1, end) {
            return None;
        }
        a.rx_code_bytes(target, end)?;
        let edge = d
            .other_landing(owner, target)
            .or_else(|| transfers.other(owner, target));
        // The runtime can pack a status reader immediately after a second
        // leaf without aligning it. Require an independent transfer and
        // decode the preceding leaf from the exact runtime boundary.
        if !target.is_multiple_of(4)
            && (first.mnemonic != "stmxcsr"
                || edge.is_none()
                || anchor >= target
                || !anchor.is_multiple_of(4)
                || left.range.begin_rva == owner
                || self.leaf_end(anchor, false, false, None, gap) != Some(target))
        {
            return None;
        }
        // A sub-aligned entry immediately adjacent to a runtime row
        // still needs independent corroboration. Without a second
        // owner, require a complete interval between two valid rows.
        if target == anchor && !target.is_multiple_of(16) && edge.is_none() {
            let right = rows.get(n)?;
            if left.range.begin_rva == owner
                || right.unwind.is_none()
                || self.findings.contains(&limit)
                || limit.checked_sub(end)? > 31
                || !clear(end, limit)
                || !a.rx_code_bytes(target, limit)?[(end - target) as usize..]
                    .iter()
                    .all(|&b| b == 0xcc)
            {
                return None;
            }
        }
        let prefix = || {
            if target - anchor > 4096 {
                return None;
            }
            a.rx_code_bytes(anchor, end)?;
            // An adjacent caller cannot corroborate itself. Require an
            // independently decoded return at its exact recorded end.
            if left.range.begin_rva == owner {
                // Only the checked C graph includes every landing pad.
                // A plain survey may leave handler-only paths undecoded.
                let normal;
                let g = if let Some(graph) = c_filter {
                    if graph.range.begin_rva != owner || graph.range.end_rva != anchor {
                        return None;
                    }
                    graph
                } else {
                    normal = a.survey_graph(owner).ok()?;
                    &normal
                };
                if !g.issues.is_empty()
                    || !g.unvisited.is_empty()
                    || !g.blocks.iter().any(|b| {
                        b.end_rva == anchor
                            && b.instructions.last().is_some_and(|l| {
                                l.instruction.flow == Flow::Return
                                    && l.instruction.mnemonic == "ret"
                                    && l.instruction.operands.is_empty()
                            })
                    })
                {
                    return None;
                }
            }
            let mut pc = anchor;
            for _ in 0..64 {
                let padding = pc;
                while pc < target && pc - padding < 31 {
                    if a.matches_code(pc, &[0xcc]) {
                        pc += 1;
                        continue;
                    }
                    let i = decode_typed(a.code_bytes(pc, target).ok()?, pc).ok()?;
                    if i.mnemonic != "nop"
                        || i.flow != Flow::Next
                        || i.modifier.is_some()
                        || i.len == 0
                    {
                        break;
                    }
                    pc = pc.checked_add(i.len.into())?;
                }
                if pc - padding > 31 || !clear(padding, pc) {
                    return None;
                }
                if pc == target {
                    return Some(padding);
                }
                if !pc.is_multiple_of(4) || pc >= target {
                    return None;
                }
                // A discovered predecessor is not padding. Verify its
                // independent entry and complete extent, then resume the
                // walk at its recorded end. No other entry may overlap it.
                if let Some(c) = d.lookup(pc) {
                    let next = c.range.end_rva;
                    // At the exact runtime boundary we can independently
                    // decode the predecessor from scratch. Require the
                    // discovery walk and the leaf walk to agree on its end.
                    let prior = a.survey_graph(pc).ok()?;
                    if c.range.begin_rva != pc
                        || next <= pc
                        || next > target
                        || pc == owner
                        || !(self.preceding_end(owner, next)
                            || (pc == anchor
                                && prior.issues.is_empty()
                                && prior.range.end_rva == next
                                && leaf(pc) == Some(next)))
                        || transfers.conflicts(pc, pc, next)
                        || self.symbols.range(pc + 1..next).next().is_some()
                        || (pc + 1..next).any(|v| a.is_indirect_entry(v))
                        || d.gap_edge_in(pc + 1, next)
                        || (next > pc + 1 && a.referenced_span(pc + 1, next).ok()?)
                        || !prior.unvisited.is_empty()
                    {
                        return None;
                    }
                    pc = next;
                    continue;
                }
                let next = leaf(pc)?;
                if next > target || !clear(pc + 1, next) {
                    return None;
                }
                pc = next;
            }
            None
        };
        // XFG places a type identifier immediately before a guarded
        // entry. Keep those bytes opaque. Require a second caller and
        // close both sides of the leaf against verified runtime rows.
        let guarded = || {
            let header = target.checked_sub(8)?;
            if !target.is_multiple_of(16)
                || edge.is_none()
                || header.checked_sub(anchor)? > 15
                || limit.checked_sub(end)? > 15
                || left.range.begin_rva == owner
                || rows.get(n)?.unwind.is_none()
                || self.findings.contains(&limit)
                || !a.has_xfg_prefix(target)
                || !clear(anchor, target)
                || !clear(end, limit)
            {
                return None;
            }
            let bytes = a.rx_code_bytes(anchor, limit)?;
            if !bytes[..(header - anchor) as usize]
                .iter()
                .chain(&bytes[(end - anchor) as usize..])
                .all(|&b| b == 0xcc)
            {
                return None;
            }
            Some(target)
        };
        // An independently discovered predecessor can also supply
        // the left boundary, even when there are several intervening
        // functions after the last runtime row. Do not use the caller to
        // prove either endpoint.
        let adjacent = || {
            edge?;
            let prev = d.lookup(target.checked_sub(1)?)?.range;
            (prev.begin_rva >= anchor
                && prev.end_rva == target
                && prev.begin_rva != owner
                && self.preceding_end(owner, target)
                && a.rx_code_bytes(prev.begin_rva, end).is_some())
            .then_some(target)
        };
        let padding_start = prefix().or_else(guarded).or_else(adjacent).or_else(|| {
            // No x64 instruction is longer than 15 bytes. Check every
            // possible overlapping start, including prefixes, before
            // relying on the last trap as a synchronization point.
            let start = target.checked_sub(15)?;
            if !target.is_multiple_of(16) || start < anchor || !clear(start, target) {
                return None;
            }
            let window = a.rx_code_bytes(start, target)?;
            let run = window.iter().rev().take_while(|&&v| v == 0xcc).count();
            if run == 0 || !window[..window.len() - run].ends_with(&[0xc3]) && run != window.len() {
                return None;
            }
            for i in 0..window.len() - run {
                let ins = volcanica_x64::decode_slot(&window[i..], start + i as u32).ok()?;
                if ins.len == 0 || i + usize::from(ins.len) >= window.len() {
                    return None;
                }
            }
            Some(target - run as u32)
        })?;
        Some(LandingEvidence {
            target,
            length: first.len,
            padding_start,
            corroborating_edge: edge,
            forwarding_end: None,
        })
    }

    // Require a complete tiling between two recorded ranges. A call can
    // name a leaf start, never its padding or an interior instruction.
    pub(super) fn packed_call(&self, owner: u32, target: u32) -> Option<LandingEvidence> {
        self.packed_interval(owner, target, None, GapLayout::Packed)
            .or_else(|| self.section_leaf(owner, target))
            .or_else(|| {
                let dest = self.analyzer.forwarding_end(target).ok()?;
                if dest == target || dest == owner {
                    return None;
                }
                // The relay still needs a packed interval of its own. The
                // independent destination may also fill a second gap alone,
                // with no tail transfers or further forwarding. direct_relay
                // below rejects a destination inside the source interval.
                self.packed_interval(owner, dest, None, GapLayout::Packed)
                    .or_else(|| self.packed_interval(owner, dest, None, GapLayout::Single))?;
                self.packed_interval(owner, target, Some(dest), GapLayout::Packed)
            })
    }

    // A section start is an independent left boundary only when a
    // different owner also targets it. Decode every forward branch arm
    // up to RET and require exact trap padding up to the next alignment.
    fn section_leaf(&self, owner: u32, target: u32) -> Option<LandingEvidence> {
        let a = self.analyzer;
        let section = a.map().headers.section(target)?;
        if !section.executable || section.rva != target || !target.is_multiple_of(16) {
            return None;
        }
        let disc = a.discovery().ok()?;
        let edge = disc.other_landing(owner, target)?;
        let end = self.packed_leaf(target, false)?;
        let limit = end.checked_next_multiple_of(16)?;
        let index = self.transfers.get_or_init(|| self.transfer_index());
        if limit == end
            || disc.gap_edge_in(target + 1, limit)
            || index.conflicts(target, target, limit)
            || a.referenced_span(target + 1, limit).ok()?
            || self.symbols.range(target + 1..limit).next().is_some()
            || self
                .fields
                .range(end.saturating_sub(7)..limit)
                .any(|(&p, &w)| p + w > end)
            || (end..limit).any(|p| {
                a.map().lookup(p).is_some()
                    || disc.lookup(p).is_some()
                    || !a.matches_code(p, &[0xcc])
            })
        {
            return None;
        }
        Some(LandingEvidence {
            target,
            length: self.external_instruction(target, target).ok()?.len,
            padding_start: target,
            corroborating_edge: Some(edge),
            forwarding_end: None,
        })
    }

    // A register tail through an IAT entry may be preceded by a sign
    // extension of the second argument. Leave the call pointing to the
    // adapter. The enclosing interval also rules out alternate entries
    // and relocations, including within the decoded NOP padding.
    fn packed_import(&self, begin: u32) -> Option<u32> {
        let a = self.analyzer;
        let mut pc = begin;
        if a.matches_code(pc, &[0x48, 0x63, 0xd2]) {
            let i = self.external_instruction(begin, pc).ok()?;
            if i.len != 3 || i.flow != Flow::Next {
                return None;
            }
            pc = pc.checked_add(i.len.into())?;
        }
        let load = self.external_instruction(begin, pc).ok()?;
        let next = pc.checked_add(load.len.into())?;
        let jump = self.external_instruction(begin, next).ok()?;
        let end = next.checked_add(jump.len.into())?;
        let slot = register_import_slot(pc, a.code_bytes(pc, end).ok()?)?;
        let aligned = end.checked_next_multiple_of(16)?;
        let disc = a.discovery().ok()?;
        (load.flow == Flow::Next
            && load.len == 7
            && jump.flow == Flow::Jump
            && a.imports().contains_key(&slot)
            && self.nop_span(end, aligned)
            && self.symbols.range(end..aligned).next().is_none()
            && (end..aligned).all(|p| disc.lookup(p).is_none())
            && !self
                .fields
                .range(end.saturating_sub(7)..aligned)
                .any(|(&p, &w)| p + w > end))
        .then_some(aligned)
    }

    // Short argument adapters are frameless. Only certify a boundary,
    // never resolve an indirect callee or infer a summary for its target.
    // The surrounding packed_interval checks the entire gap, including
    // interior entries, padding and both runtime anchors.
    fn argument_adapter(&self, start: u32) -> Option<u32> {
        use Operand::*;
        let mut pc = start;
        let mut defined = BTreeSet::new();
        for _ in 0..8 {
            let i = self.external_instruction(start, pc).ok()?;
            if i.modifier.is_some() || i.len == 0 {
                return None;
            }
            let end = pc.checked_add(i.len.into())?;
            match (i.flow, i.mnemonic, i.operands.as_slice()) {
                (
                    Flow::Next,
                    "mov",
                    [
                        Register { name, bits: 32 },
                        Immediate {
                            encoded_bits: 32, ..
                        },
                    ],
                ) if matches!(*name, "edx" | "r8d" | "r9d") => {
                    defined.insert(*name);
                }
                (
                    Flow::Next,
                    "xor",
                    [
                        Register { name, bits: 32 },
                        Register {
                            name: src,
                            bits: 32,
                        },
                    ],
                ) if name == src && matches!(*name, "edx" | "r8d" | "r9d") => {
                    defined.insert(*name);
                }
                (
                    Flow::Next,
                    "lea",
                    [
                        Register { name, bits: 32 },
                        Memory {
                            base: Some(base),
                            index: None,
                            segment: None,
                            address_bits: 64,
                            bits: 0,
                            ..
                        },
                    ],
                ) if matches!(*name, "edx" | "r8d" | "r9d")
                    && defined.contains(match *base {
                        "rdx" => "edx",
                        "r8" => "r8d",
                        "r9" => "r9d",
                        _ => return None,
                    }) =>
                {
                    defined.insert(*name);
                }
                (
                    Flow::Jump,
                    "jmp",
                    [
                        Memory {
                            base: Some("rcx"),
                            index: None,
                            segment: None,
                            address_bits: 64,
                            bits: 64,
                            displacement,
                            ..
                        },
                    ],
                ) if defined.len() == 3 && *displacement >= 0 && *displacement % 8 == 0 => {
                    return Some(end);
                }
                _ => return None,
            }
            pc = end;
        }
        None
    }

    // A sole direct caller cannot corroborate its own landing. Instead
    // require the leaf and its optional tail to fill separate intervals
    // between runtime rows. The second interval cannot recurse.
    pub(super) fn isolated_call(&self, owner: u32, target: u32) -> Option<LandingEvidence> {
        self.packed_interval(owner, target, None, GapLayout::WithTail)
    }

    fn packed_interval(
        &self,
        owner: u32,
        target: u32,
        forwarding_end: Option<u32>,
        layout: GapLayout,
    ) -> Option<LandingEvidence> {
        let a = self.analyzer;
        let rows = &a.map().functions;
        let n = rows.partition_point(|f| f.range.begin_rva < target);
        let left = rows.get(n.checked_sub(1)?)?;
        let right = rows.get(n)?;
        let mut pc = left.range.end_rva;
        let limit = right.range.begin_rva;
        if pc > target
            || limit == u32::MAX
            || limit.checked_sub(pc)? > 512
            || [left, right]
                .iter()
                .any(|r| r.unwind.is_none() || self.findings.contains(&r.range.begin_rva))
            || left.range.begin_rva == owner
        {
            return None;
        }
        let disc = a.discovery().ok()?;
        let transfers = self.transfers.get_or_init(|| self.transfer_index());
        let mut found = None;
        let mut count = 0;
        while pc < limit {
            let pad = pc;
            while pc < limit && a.matches_code(pc, &[0xcc]) {
                pc += 1;
            }
            if pc - pad > 15
                || (pc > pad
                    && (a.referenced_span(pad, pc).ok()?
                        || disc.gap_edge_in(pad, pc)
                        || transfers.conflicts(pad, pc, pc + 1)
                        || (pad..pc)
                            .any(|p| disc.lookup(p).is_some() || self.symbols.contains(&p))
                        || self
                            .fields
                            .range(pad.saturating_sub(7)..pc)
                            .any(|(&p, &w)| p + w > pad)))
            {
                return None;
            }
            if pc == limit {
                break;
            }
            if !pc.is_multiple_of(4) || count >= 32 || (layout != GapLayout::Packed && pc != target)
            {
                return None;
            }
            let end = if pc == target
                && let Some(dest) = forwarding_end
            {
                let i = self.external_instruction(pc, pc).ok()?;
                if !direct_relay(&i, dest, left.range.end_rva..limit) {
                    return None;
                }
                pc.checked_add(i.len.into())?
            } else {
                self.leaf_end(
                    pc,
                    false,
                    layout == GapLayout::Packed,
                    (layout == GapLayout::WithTail)
                        .then_some((GapTail::SingleLeaf { owner }, limit)),
                    None,
                )
                .or_else(|| {
                    (layout == GapLayout::Packed)
                        .then(|| self.argument_adapter(pc).or_else(|| self.packed_import(pc)))
                        .flatten()
                })?
            };
            if end <= pc
                || end > limit
                || (end > pc + 1
                    && (a.referenced_span(pc + 1, end).ok()?
                        || disc.gap_edge_in(pc + 1, end)
                        || transfers.conflicts(pc, pc, end)))
            {
                return None;
            }
            if pc == target {
                found = Some(LandingEvidence {
                    target,
                    length: self.external_instruction(pc, pc).ok()?.len,
                    padding_start: pad,
                    corroborating_edge: disc.other_landing(owner, pc),
                    forwarding_end,
                });
            }
            count += 1;
            pc = end;
        }
        found.filter(|_| {
            if layout == GapLayout::Packed {
                count >= 2
            } else {
                count == 1
            }
        })
    }

    // Start at the recorded boundary, or at the start of the target's
    // own padding after verifying a complete packed interval. The target
    // must itself be a closed leaf in either case. No tail recursion.
    fn external_leaf_tail(&self, source: u32, target: u32) -> Option<()> {
        let a = self.analyzer;
        let d = a.discovery().ok()?;
        let rows = &a.map().functions;
        let n = rows.partition_point(|r| r.range.begin_rva < target);
        let prev = rows.get(n.checked_sub(1)?)?;
        let pad = if target.checked_sub(prev.range.end_rva)? > 15 {
            self.packed_interval(source, target, None, GapLayout::Packed)?
                .padding_start
        } else {
            prev.range.end_rva
        };
        if !target.is_multiple_of(4)
            || target.checked_sub(pad)? > 15
            || prev.unwind.is_none()
            || self.findings.contains(&prev.range.begin_rva)
        {
            return None;
        }
        // A dispatcher may end individual arms at later runtime entries.
        // Keep the whole dispatcher in this gap. The extra hop cannot
        // recursively certify another unrecorded leaf.
        let end = self.packed_leaf(target, false).or_else(|| {
            let limit = rows.get(n)?.range.begin_rva;
            let end = self.leaf_end(
                target,
                false,
                false,
                Some((GapTail::RuntimeEntry, limit)),
                None,
            )?;
            (end <= limit).then_some(end)
        })?;
        let transfers = self.transfers.get_or_init(|| self.transfer_index());
        if !a.rx_code_bytes(pad, end)?[..(target - pad) as usize]
            .iter()
            .all(|&b| b == 0xcc)
            || (pad < target && a.referenced_span(pad, target).ok()?)
            || (target + 1 < end && a.referenced_span(target + 1, end).ok()?)
            || d.gap_edge_in(pad, target)
            || d.gap_edge_in(target + 1, end)
            || self.symbols.range(pad..end).next().is_some()
            || self
                .fields
                .range(pad.saturating_sub(7)..end)
                .any(|(&r, &w)| r + w > pad)
            || (pad..end)
                .any(|pc| d.lookup(pc).is_some() || (pc != target && a.is_indirect_entry(pc)))
            || transfers.conflicts(pad, target, end)
        {
            return None;
        }
        Some(())
    }

    // A bottom-tested loop may place its body after a jump or RET, with the
    // first edge to it coming from the later test. That test must already
    // have a witnessed predecessor. Recheck every instruction and the
    // backward edge in the ordinary leaf walk before accepting the range.
    fn loop_body_before_test(&self, begin: u32, body: u32, test: u32) -> Option<()> {
        if test <= body {
            return None;
        }
        let mut pc = test;
        for _ in 0..8 {
            let i = self.boundary_instruction(begin, pc, true).ok()?;
            if i.len == 0 || i.modifier.is_some() {
                return None;
            }
            if i.flow == Flow::Conditional {
                return (i.direct_target() == Some(i64::from(body))).then_some(());
            }
            if i.flow != Flow::Next {
                return None;
            }
            pc = pc.checked_add(i.len.into())?;
        }
        None
    }

    fn leaf_end(
        &self,
        begin: u32,
        allow_tail: bool,
        relocated: bool,
        forward: Option<(GapTail, u32)>,
        closed_gap: Option<(u32, u32)>,
    ) -> Option<u32> {
        let a = self.analyzer;
        let disc = a.discovery().ok()?;
        let transfers = self.transfers.get_or_init(|| self.transfer_index());
        let mut pc = begin;
        let mut pending = BTreeSet::new();
        let mut starts = Vec::new();
        for _ in 0..96 {
            if closed_gap.is_some() {
                starts.push(pc);
            }
            pending.remove(&pc);
            let i = self
                .boundary_instruction(begin, pc, closed_gap.is_some())
                .ok()?;
            let end = pc.checked_add(i.len.into())?;
            if i.len == 0
                || pending.first().is_some_and(|&v| v < end)
                || disc.lookup(pc).is_some_and(|c| c.range.begin_rva != begin)
                || (i.len > 1
                    && (disc.gap_edge_in(pc + 1, end)
                        || transfers.conflicts(pc, pc, end)
                        || a.referenced_span(pc + 1, end).ok()?))
                || i.modifier.is_some()
                    && !(i.modifier == Some("lock")
                        && matches!(i.mnemonic, "add" | "sub")
                        && matches!(i.operands.first(), Some(Operand::Memory { .. })))
            {
                return None;
            }
            match i.flow {
                Flow::Next => {
                    let mut home = false;
                    for op in &i.operands {
                        match op {
                            Operand::Memory {
                                base: Some("rsp"),
                                index: None,
                                address_bits: 64,
                                segment: None,
                                displacement,
                                bits,
                                ..
                            } if matches!(bits, 8 | 16 | 32 | 64 | 128)
                                && *displacement >= 8
                                && *displacement <= 40 - i32::from(*bits / 8) =>
                            {
                                home = true
                            }
                            Operand::Memory {
                                base: Some("rsp" | "esp"),
                                ..
                            }
                            | Operand::Memory {
                                index: Some("rsp" | "esp"),
                                ..
                            } => return None,
                            _ => {}
                        }
                    }
                    let store = home
                        && matches!(i.operands.first(), Some(Operand::Memory { .. }))
                        && matches!(i.mnemonic, "mov" | "movss" | "movsd" | "movups" | "movaps");
                    let scalar = matches!(i.mnemonic, "subss" | "subsd" | "addss" | "addsd")
                        && matches!(
                            i.operands.first(),
                            Some(Operand::Register {
                                name: "xmm0" | "xmm1" | "xmm2" | "xmm3" | "xmm4" | "xmm5",
                                ..
                            })
                        );
                    // Establish instruction boundaries only. MXCSR loads,
                    // stores and read-modify-writes stay in the four home
                    // slots. CR8 reads may only overwrite a volatile GPR.
                    let status = closed_gap.is_some()
                        && match (i.mnemonic, i.operands.as_slice()) {
                            (
                                "and" | "or" | "xor",
                                [
                                    Operand::Memory { bits: 32, .. },
                                    Operand::Register { bits: 32, .. },
                                ],
                            ) => home,
                            ("stmxcsr" | "ldmxcsr", [Operand::Memory { bits: 32, .. }]) => home,
                            // PCMPISTRI writes only flags and ECX. No frame
                            // operand or dataflow summary is admitted here.
                            ("pcmpistri", _) => !home,
                            (
                                "read_cr8",
                                [
                                    Operand::Register {
                                        name: "rax" | "rcx" | "rdx" | "r8" | "r9" | "r10" | "r11",
                                        bits: 64,
                                    },
                                ],
                            ) => true,
                            _ => false,
                        };
                    if matches!(i.mnemonic, "ldmxcsr" | "stmxcsr" | "read_cr8") && !status {
                        return None;
                    }
                    if !(store
                        || status
                        || scalar
                        || preserves_frame(&i)
                        || volcanica_core::cfg::region_step(&i))
                    {
                        return None;
                    }
                }
                Flow::Jump
                    if (relocated || closed_gap.is_some())
                        && pending.is_empty()
                        && i.mnemonic == "jmp"
                        && i.direct_target().is_none() =>
                {
                    let raw = a.code_bytes(pc, end).ok()?;
                    let jump = if raw.starts_with(&[0x48]) { pc + 1 } else { pc };
                    if end - jump == 6 {
                        thunk(a, jump)?;
                        return Some(end);
                    }
                    return None;
                }
                Flow::Conditional | Flow::Jump => {
                    let dst = u32::try_from(i.direct_target()?).ok()?;
                    if relocated
                        && pending.is_empty()
                        && i.flow == Flow::Jump
                        && i.mnemonic == "jmp"
                        && separate_thunk(begin, end, dst)
                        && thunk(a, dst).is_some()
                        && self
                            .external_instruction(dst, dst)
                            .is_ok_and(|d| d.len == 6)
                        && !a.referenced_span(dst + 1, dst + 6).ok()?
                        && !disc.gap_edge_in(dst + 1, dst + 6)
                        && !transfers.conflicts(dst, dst, dst + 6)
                    {
                        return Some(end);
                    }
                    if let Some((start, limit)) = closed_gap
                        && i.flow == Flow::Jump
                        && i.mnemonic == "jmp"
                        && !(start..limit).contains(&dst)
                    {
                        // This arm may end in a tail call while other arms
                        // continue. Never let this edge prove its own target.
                        if !self.known_endpoint(dst)
                            && self.external_leaf_tail(begin, dst).is_none()
                        {
                            // A stack-neutral adapter may tail-jump through a
                            // separate linker relay. Require exactly one
                            // checked hop to an independent endpoint outside
                            // this gap, never feed the relay back into leaf_end.
                            let relay = a.forwarding_end(dst).ok()?;
                            let next = dst.checked_add(5)?;
                            if relay == dst
                                || !direct_relay(
                                    &self.external_instruction(dst, dst).ok()?,
                                    relay,
                                    start..limit,
                                )
                                || !self.known_endpoint(relay)
                                || transfers.conflicts(dst, dst, next)
                                || a.rx_code_bytes(dst, next).is_none()
                            {
                                return None;
                            }
                        }
                    } else if let Some((tail, limit)) = forward
                        && dst >= limit
                    {
                        match tail {
                            GapTail::SingleLeaf { owner } => {
                                if !isolated_tail(&i, limit, end, &pending) {
                                    return None;
                                }
                                self.packed_interval(owner, dst, None, GapLayout::Single)?;
                            }
                            GapTail::RuntimeEntry => {
                                let dest = a.map().lookup(dst)?;
                                if dest.range.begin_rva != dst
                                    || dest.unwind.is_none()
                                    || self.findings.contains(&dst)
                                {
                                    return None;
                                }
                            }
                        }
                    } else if dst >= end && dst - begin < 512 {
                        pending.insert(dst);
                    } else if (i.flow == Flow::Conditional
                        || i.flow == Flow::Jump
                            && dst < pc
                            && (pending.is_empty() || pending.contains(&end)))
                        && starts.binary_search(&dst).is_ok()
                    {
                        // A back edge must hit a decoded instruction. If
                        // any arms remain after an unconditional jump, a
                        // forward branch must reach the next byte.
                    } else if i.flow != Flow::Jump
                        || !allow_tail
                        || (begin..end).contains(&dst)
                        || !(self.known_endpoint(dst)
                            || (dst < begin && self.packed_leaf(dst, false)? <= begin))
                    {
                        return None;
                    }
                    if i.flow == Flow::Jump && pending.is_empty() {
                        return Some(end);
                    }
                    if i.flow == Flow::Jump && !pending.contains(&end) {
                        closed_gap?;
                        if pending.first().copied() != Some(dst) {
                            return None;
                        }
                        self.loop_body_before_test(begin, end, dst)?;
                    }
                }
                // A fast-fail interrupt ends this arm. This only
                // establishes the original direct-call boundary.
                Flow::Trap
                    if closed_gap.is_some() && pending.is_empty() && terminal::fast_fail(&i) =>
                {
                    return Some(end);
                }
                Flow::Return
                    if i.mnemonic == "ret"
                        && (i.operands.is_empty()
                            || ((relocated || closed_gap.is_some()) && zero_pop_return(&i))) =>
                {
                    if pending.is_empty() {
                        return Some(end);
                    }
                    if !pending.contains(&end) {
                        closed_gap?;
                        self.loop_body_before_test(begin, end, *pending.first()?)?;
                    }
                }
                _ => return None,
            }
            pc = end;
        }
        None
    }

    // An aligned transfer can follow an exact runtime end, or a sequence of
    // complete NOPs decoded forward from an independently known endpoint.
    pub(super) fn aligned_end(&self, owner: u32, pc: u32) -> Option<u32> {
        let a = self.analyzer;
        let d = a.discovery().ok()?;
        let mut start = pc;
        for _ in 0..=15 {
            if let Some(prev) = a.map().lookup(start - 1) {
                return (prev.range.end_rva == start
                    && prev.range.begin_rva != owner
                    && prev.unwind.is_some()
                    && !self.findings.contains(&prev.range.begin_rva))
                .then_some(start);
            }
            if d.lookup(start - 1).is_some() {
                return self.preceding_end(owner, start).then_some(start);
            }
            if start == pc - 15 {
                break;
            }
            start -= 1;
        }
        None
    }
    pub(super) fn nop_span(&self, start: u32, end: u32) -> bool {
        let mut pc = start;
        while pc < end {
            let Ok(bytes) = self.analyzer.code_bytes(pc, end) else {
                return false;
            };
            let Ok(i) = decode_typed(bytes, pc) else {
                return false;
            };
            if i.mnemonic != "nop" || i.modifier.is_some() || i.flow != Flow::Next || i.len == 0 {
                return false;
            }
            pc += u32::from(i.len);
        }
        pc == end
    }

    // A 15-byte trap run establishes a boundary before a sequence of
    // whole NOPs. Decode forward only from this anchor. The caller checks
    // the entire span for alternate entries, references and relocations.
    fn trap_aligned_nops(&self, pc: u32) -> Option<u32> {
        for size in 1..=15 {
            let anchor = pc.checked_sub(size)?;
            let start = anchor.checked_sub(15)?;
            if self.analyzer.matches_code(start, &[0xcc; 15]) && self.nop_span(anchor, pc) {
                return Some(start);
            }
        }
        None
    }

    // The separately verified GS tail jump proves this exact comparison
    // entry, including its RET 0 and failure path. Never infer a signature.
    pub(super) fn native_cookie_landing(
        &self,
        owner: u32,
        pc: u32,
        table: Option<&ExceptionTable>,
    ) -> Option<LandingEvidence> {
        let a = self.analyzer;
        if !a.matches_code(pc, &[0x48, 0x3b, 0x0d]) {
            return None;
        }
        let end = pc.checked_add(32)?;
        let d = a.discovery().ok()?;
        let c = table.and_then(ExceptionTable::c_cookie);
        a.native_cookie_entry(owner, pc, c).ok()?;
        if d.gap_edge_in(pc + 1, end)
            || (pc..end).any(|p| d.lookup(p).is_some())
            || a.referenced_span(pc + 1, end).ok()?
            || self.symbols.range(pc + 1..end).next().is_some()
            || self
                .transfers
                .get_or_init(|| self.transfer_index())
                .conflicts(pc, pc, end)
        {
            return None;
        }
        Some(LandingEvidence {
            target: pc,
            padding_start: pc,
            length: self.external_instruction(pc, pc).ok()?.len,
            corroborating_edge: d.other_landing(owner, pc),
            forwarding_end: None,
        })
    }

    // Some handwritten Win64 adapters save both nonvolatile argument
    // registers in home space before the recorded range repurposes them.
    // Require another owner and the exact fallthrough boundary. This
    // certifies only the original call target, never a callee summary.
    fn argument_save_prefix(&self, owner: u32, pc: u32, window: &[u8]) -> Option<u32> {
        let a = self.analyzer;
        let d = a.discovery().ok()?;
        d.other_landing(owner, pc)?;
        let padding = window.iter().rev().take_while(|&&b| b == 0x90).count();
        if padding == 0 {
            return None;
        }
        let mut at = pc;
        for expected in [
            &[0x48, 0x89, 0x7c, 0x24, 8][..], // mov [rsp+8], rdi
            &[0x48, 0x89, 0x74, 0x24, 16],    // mov [rsp+16], rsi
            &[0x48, 0x89, 0xe0],              // mov rax, rsp
        ] {
            let i = self.external_instruction(pc, at).ok()?;
            let end = at.checked_add(i.len.into())?;
            if i.flow != Flow::Next || a.code_bytes(at, end).ok()? != expected {
                return None;
            }
            at = end;
        }
        let row = a.map().lookup(at)?;
        let unwind = row.unwind.as_ref()?;
        let remap = [0x48, 0x89, 0xcf, 0x48, 0x89, 0xd6]; // rdi=rcx, rsi=rdx
        let limit = at.checked_add(remap.len() as u32)?;
        if row.range.begin_rva != at
            || at == owner
            || limit > row.range.end_rva
            || self.findings.contains(&at)
            || unwind.chain.is_some()
            || unwind.prologue_size != 0
            || !unwind.codes.is_empty()
            || !a.matches_code(at, &remap)
            || d.gap_edge_in(pc + 1, limit)
            || a.referenced_span(pc + 1, at).ok()?
            || a.referenced_span(at + 1, limit).ok()?
            || (pc..at).any(|p| d.lookup(p).is_some())
            || self.symbols.range(at + 1..limit).next().is_some()
            || self
                .transfers
                .get_or_init(|| self.transfer_index())
                .conflicts(pc, pc, limit)
            || self
                .fields
                .range(at.saturating_sub(7)..limit)
                .any(|(&p, &n)| p + n > at)
        {
            return None;
        }
        pc.checked_sub(padding as u32)
    }

    // Check every overlapping instruction start, or prove a preceding
    // synchronization point followed by a completely tiled NOP sequence.
    // A split save prefix instead requires two owners and a runtime anchor.
    pub(super) fn padded_call(&self, owner: u32, pc: u32) -> Option<LandingEvidence> {
        if !pc.is_multiple_of(16) {
            return None;
        }
        let first = pc.checked_sub(15)?;
        let a = self.analyzer;
        let window = a.code_bytes(first, pc).ok()?;
        let first = if synchronized_padding(window, first) {
            first
        } else {
            self.trap_aligned_nops(pc)
                .or_else(|| self.argument_save_prefix(owner, pc, window))?
        };
        let inst = self.external_instruction(pc, pc).ok()?;
        let end = pc.checked_add(inst.len.into())?;
        let d = a.discovery().ok()?;
        let transfers = self.transfers.get_or_init(|| self.transfer_index());
        if !matches!(inst.flow, Flow::Next)
            || inst.mnemonic == "nop"
            || (first..end).any(|p| a.map().lookup(p).is_some() || d.lookup(p).is_some())
            || self.symbols.range(first..end).next().is_some()
            || self
                .fields
                .range(first.saturating_sub(7)..end)
                .any(|(&p, &n)| p + n > first)
            || transfers.conflicts(first, pc, end)
            || d.gap_edge_in(first, pc)
            || d.gap_edge_in(pc + 1, end)
            || a.referenced_span(first, pc).ok()?
            || (end > pc + 1 && a.referenced_span(pc + 1, end).ok()?)
        {
            return None;
        }
        Some(LandingEvidence {
            target: pc,
            length: inst.len,
            padding_start: first,
            corroborating_edge: d.other_landing(owner, pc),
            forwarding_end: None,
        })
    }

    // A terminal trap sequence may precede a short INT3 run. Every
    // possible instruction overlapping the destination must start in
    // its preceding 14 bytes. Reject even one undecodable suffix.
    pub(super) fn synchronized_traps(&self, start: u32, pc: u32) -> bool {
        let a = self.analyzer;
        let Some(first) = pc.checked_sub(15) else {
            return false;
        };
        let Ok(d) = a.discovery() else {
            return false;
        };
        if start <= first
            || self
                .fields
                .range(first.saturating_sub(7)..start)
                .any(|(&p, &n)| p + n > first)
            || (first..start).any(|p| a.map().lookup(p).is_some() || d.lookup(p).is_some())
            || d.gap_edge_in(first, start)
            || !matches!(a.referenced_span(first, start), Ok(false))
        {
            return false;
        }
        let Ok(bytes) = a.code_bytes(first, pc) else {
            return false;
        };
        let prefix = (start - first) as usize;
        let mut trap = false;
        for (offset, _) in bytes.iter().enumerate().take(prefix) {
            let Ok(i) = decode_typed(&bytes[offset..], first + offset as u32) else {
                return false;
            };
            let end = offset + usize::from(i.len);
            if i.len == 0 || end >= bytes.len() {
                return false;
            }
            trap |= i.flow == Flow::Trap && matches!(i.mnemonic, "ud1" | "ud2") && end == prefix;
        }
        trap
    }

    // Tile forward from a verified function end or a full instruction
    // length of traps. An aligned address alone never starts a decode.
    // No inferred entry or call effect escapes this boundary check.
    pub(super) fn preceding_leaves(
        &self,
        owner: u32,
        end: u32,
        target: u32,
        transfers: &Transfers,
    ) -> Option<()> {
        let a = self.analyzer;
        let discovery = a.discovery().ok()?;
        let rows = &a.map().functions;
        let before = rows.partition_point(|f| f.range.begin_rva < end);
        let previous_end = before.checked_sub(1).map(|i| rows[i].range.end_rva);
        let mut first = target.checked_sub(16)?;
        let start = loop {
            let lower = first.checked_sub(15)?;
            let padding = a.code_bytes(lower, first).ok()?;
            if padding == [0xcc; 15] {
                break lower;
            }
            // Probe inferred anchors locally. For longer chains only
            // consider the exact previous runtime end or a full trap run.
            if (target - first <= 1024
                || previous_end.is_some_and(|p| (lower..=first).contains(&p)))
                && let Some(anchor) = self.aligned_end(owner, first)
            {
                if !padding[(anchor - lower) as usize..]
                    .iter()
                    .all(|&b| b == 0xcc)
                    && !self.nop_span(anchor, first)
                {
                    return None;
                }
                break anchor;
            }
            first = first.checked_sub(16)?;
            if target - first > 8192 || previous_end.is_some_and(|p| p > first) {
                return None;
            }
        };
        if first >= end
            || (start < first
                && (a.referenced_span(start, first).ok()?
                    || discovery.gap_edge_in(start, first)
                    || transfers.conflicts(start, first, first + 1)
                    || (start..first)
                        .any(|p| discovery.lookup(p).is_some() || self.symbols.contains(&p))))
            || (start..end).any(|p| a.map().lookup(p).is_some())
            || self
                .fields
                .range(start.saturating_sub(7)..end)
                .any(|(&p, &n)| p + n > start)
        {
            return None;
        }
        let mut pc = first;
        while pc < end {
            let begin = pc;
            let mut pending = BTreeSet::new();
            loop {
                let i = self.external_instruction(begin, pc).ok()?;
                let next = pc.checked_add(u32::from(i.len))?;
                if next > end
                    || i.len == 0
                    || i.modifier.is_some()
                    || (i.len > 1
                        && (a.referenced_span(pc + 1, next).ok()?
                            || discovery.gap_edge_in(pc + 1, next)
                            || transfers.conflicts(pc, pc, next)))
                    || discovery
                        .lookup(pc)
                        .is_some_and(|c| c.range.begin_rva != begin)
                {
                    return None;
                }
                pending.remove(&pc);
                pc = next;
                match i.flow {
                    Flow::Next
                        if preserves_frame(&i)
                            || volcanica_core::cfg::region_step(&i)
                            || home_store(&i) => {}
                    Flow::Conditional => {
                        let dst = u32::try_from(i.direct_target()?).ok()?;
                        if dst < pc || dst >= end {
                            return None;
                        }
                        pending.insert(dst);
                    }
                    // A conditional cold path can end in INT3 followed by
                    // UD2. Require the second trap to decode independently
                    // in the next iteration, with all interior checks.
                    Flow::Trap
                        if i.mnemonic == "int3"
                            && next.checked_add(2)? <= end
                            && a.code_bytes(next, next + 2).ok()? == [0x0f, 0x0b] => {}
                    Flow::Trap if i.mnemonic == "ud2" && pending.is_empty() => break,
                    Flow::Return | Flow::Jump => {
                        if pending.is_empty() {
                            break;
                        }
                        if !pending.contains(&pc) {
                            // Some compilers leave a second unconditional
                            // jump between the taken arm and its alternate.
                            // Decode it on the next iteration, checking its
                            // entire extent and the common destination.
                            if i.mnemonic != "jmp" || i.direct_target().is_none() {
                                return None;
                            }
                            let duplicate = self.external_instruction(begin, pc).ok()?;
                            let other = pc.checked_add(duplicate.len.into())?;
                            let join = u32::try_from(i.direct_target()?).ok()?;
                            if duplicate.flow != Flow::Jump
                                || duplicate.mnemonic != "jmp"
                                || duplicate.direct_target() != i.direct_target()
                                || !pending.contains(&other)
                                || !(other..end).contains(&join)
                            {
                                return None;
                            }
                            pending.insert(join);
                        }
                    }
                    _ => return None,
                }
            }
            if pc == end {
                return Some(());
            }
            let aligned = pc.checked_next_multiple_of(16)?;
            if aligned == pc {
                // The previous terminator ends exactly at the next
                // aligned instruction. There is no padding to claim.
                continue;
            }
            if aligned >= end
                || !a.code_bytes(pc, aligned).ok()?.iter().all(|&b| b == 0xcc)
                || a.referenced_span(pc, aligned).ok()?
                || discovery.gap_edge_in(pc, aligned)
                || transfers.conflicts(pc, aligned, aligned + 1)
                || (pc..aligned).any(|p| discovery.lookup(p).is_some() || self.symbols.contains(&p))
            {
                return None;
            }
            pc = aligned;
        }
        None
    }

    // A completed, independently discovered predecessor can anchor the
    // padding just like the end of a recorded range. Require a terminator
    // at the exact byte before padding, never a backwards opcode guess.
    pub(super) fn preceding_end(&self, owner: u32, start: u32) -> bool {
        let a = self.analyzer;
        let Ok(d) = a.discovery() else {
            return false;
        };
        let Some(c) = d.lookup(start - 1) else {
            return false;
        };
        let begin = c.range.begin_rva;
        if c.range.end_rva != start
            || d.other_landing(owner, begin).is_none()
            || self
                .fields
                .range(begin.saturating_sub(7)..start)
                .any(|(&r, &w)| r + w > begin)
        {
            return false;
        }
        let Ok(g) = a.survey_graph(begin) else {
            return false;
        };
        g.issues.is_empty()
            && g.range.end_rva == start
            && g.blocks.iter().any(|b| {
                b.end_rva == start
                    && b.instructions.last().is_some_and(|l| {
                        matches!(l.instruction.flow, Flow::Return | Flow::Jump | Flow::Trap)
                    })
            })
    }
}

// A preceding leaf may spill register arguments to any byte of its
// Win64 home area. Neither the return address nor stack arguments belong
// to that area. This check is only for finding a predecessor's end.
fn home_store(i: &Decoded) -> bool {
    matches!((i.mnemonic,i.operands.as_slice()),
        ("mov", [Operand::Memory { base:Some("rsp"),index:None,address_bits:64,segment:None,displacement,bits,.. }, Operand::Register{..}])
          if matches!(bits,8|16|32|64) && *displacement >= 8 && *displacement <= 40-i32::from(*bits/8))
}

// The window spans the maximum x86 instruction length. A NOP
// can start it as well as a trap if every suffix decodes as padding.
fn synchronized_padding(bytes: &[u8], start: u32) -> bool {
    bytes.len() == 15
        && matches!(bytes[0], 0xcc | 0x90)
        && bytes[14] == 0x90
        && (0..15).all(|offset| {
            volcanica_x64::decode_slot(&bytes[offset..], start + offset as u32).is_ok_and(|i| {
                i.mnemonic == "int3" && i.len == 1
                    || i.mnemonic == "nop" && i.flow == Flow::Next && i.modifier.is_none()
            })
        })
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/structural_evidence.rs"]
mod tests;
