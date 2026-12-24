//! SSA-only evidence from bounded, independently decoded case blocks.
//! Building this index cannot invoke landing checks or depend on compilation order.
use super::*;

#[derive(Clone, Copy, PartialEq)]
enum GapLayout {
    Packed,
    Single,
    WithTail,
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
        self.leaf_end(begin, allow_tail, false, None)
    }

    // Require a complete tiling between two recorded ranges. A call can
    // name a leaf start, never its padding or an interior instruction.
    pub(super) fn packed_call(&self, owner: u32, target: u32) -> Option<LandingEvidence> {
        self.packed_interval(owner, target, None, GapLayout::Packed)
            .or_else(|| {
                let dest = self.analyzer.forwarding_end(target).ok()?;
                if dest == target || dest == owner {
                    return None;
                }
                self.packed_interval(owner, dest, None, GapLayout::Packed)?;
                self.packed_interval(owner, target, Some(dest), GapLayout::Packed)
            })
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
                    (layout == GapLayout::WithTail).then_some((owner, limit)),
                )?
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

    fn leaf_end(
        &self,
        begin: u32,
        allow_tail: bool,
        relocated: bool,
        forward: Option<(u32, u32)>,
    ) -> Option<u32> {
        let a = self.analyzer;
        let disc = a.discovery().ok()?;
        let transfers = self.transfers.get_or_init(|| self.transfer_index());
        let mut pc = begin;
        let mut pending = BTreeSet::new();
        for _ in 0..96 {
            pending.remove(&pc);
            let i = self.external_instruction(begin, pc).ok()?;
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
                    if !(store
                        || scalar
                        || preserves_frame(&i)
                        || volcanica_core::cfg::region_step(&i))
                    {
                        return None;
                    }
                }
                Flow::Jump
                    if relocated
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
                    if let Some((owner, limit)) = forward
                        && dst >= limit
                    {
                        if !isolated_tail(&i, limit, end, &pending) {
                            return None;
                        }
                        self.packed_interval(owner, dst, None, GapLayout::Single)?;
                    } else if dst >= end && dst - begin < 512 {
                        pending.insert(dst);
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
                        return None;
                    }
                }
                Flow::Return
                    if i.mnemonic == "ret"
                        && (i.operands.is_empty() || (relocated && zero_pop_return(&i))) =>
                {
                    if pending.is_empty() {
                        return Some(end);
                    }
                    if !pending.contains(&end) {
                        return None;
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

    // A 15-byte window covers every possible instruction overlapping the
    // call target. Check all possible starts, including the middle of a NOP.
    pub(super) fn padded_call(&self, owner: u32, pc: u32) -> Option<LandingEvidence> {
        if !pc.is_multiple_of(16) {
            return None;
        }
        let first = pc.checked_sub(15)?;
        let a = self.analyzer;
        let window = a.code_bytes(first, pc).ok()?;
        if !synchronized_padding(window, first) {
            return None;
        }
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
                    Flow::Next if preserves_frame(&i) || volcanica_core::cfg::region_step(&i) => {}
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
                            return None;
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

fn synchronized_padding(bytes: &[u8], start: u32) -> bool {
    bytes.len() == 15
        && bytes[0] == 0xcc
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
