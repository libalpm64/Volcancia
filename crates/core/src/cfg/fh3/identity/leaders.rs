//! Extra source decode boundaries. The indirect jump remains indirect.
//! We need evidence for each proposed instruction, never a claim that a
//! dispatch is exhaustive or its runtime index necessarily in bounds.
use super::*;
use x64::Operand::{self, Immediate, Memory, Register};

fn reg(o: Operand) -> Option<usize> {
    let Register {
        name,
        bits: bits @ (32 | 64),
    } = o
    else {
        return None;
    };
    let (r, 0) = x64::integer_view(name, bits)? else {
        return None;
    };
    (r != 4).then_some(r)
}

// lea base,[rip+image]; movzx off32,[base+idx+table];
// lea dest,[base+off+cases]; jmp dest. Some compilers update
// the index between the first LEA and load, without touching base.
fn offset_table(b: &Block, width: u8) -> Option<(u32, usize)> {
    let [prefix @ .., load, addr, jump] = b.instructions.as_slice() else {
        return None;
    };
    let [m, a, j] = [load, addr, jump].map(|l| &l.instruction);
    if [m.mnemonic, a.mnemonic, j.mnemonic] != ["movzx", "lea", "jmp"]
        || [m, a, j].iter().any(|i| i.modifier.is_some())
    {
        return None;
    }
    let [
        off @ Register { bits: 32, .. },
        Memory {
            address_bits: 64,
            segment: None,
            base: Some(base),
            index: Some(index),
            scale,
            displacement: table,
            bits,
        },
    ] = m.operands.as_slice()
    else {
        return None;
    };
    let [
        dest @ Register { bits: 64, .. },
        Memory {
            address_bits: 64,
            segment: None,
            base: Some(arg),
            index: Some(delta),
            scale: 1,
            displacement: cases,
            ..
        },
    ] = a.operands.as_slice()
    else {
        return None;
    };
    let base_op = Register {
        name: base,
        bits: 64,
    };
    let base_reg = reg(base_op)?;
    let idx = reg(Register {
        name: index,
        bits: 64,
    })?;
    if *scale != width
        || *bits != u16::from(width) * 8
        || arg != base
        || idx == base_reg
        || reg(*off)? == base_reg
        || reg(*off)?
            != reg(Register {
                name: delta,
                bits: 64,
            })?
        || j.operands != [*dest]
        || reg(*dest).is_none()
        || u32::try_from(*cases).ok()? != b.end_rva
    {
        return None;
    }
    for l in prefix.iter().rev().take(3) {
        let i = &l.instruction;
        if i.modifier.is_some() {
            return None;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            ("inc" | "dec", [r]) if reg(*r)? == idx => (),
            (
                "mov",
                [
                    r,
                    Memory {
                        base: Some("rbp"),
                        index: None,
                        segment: None,
                        address_bits: 64,
                        bits: 64,
                        ..
                    },
                ],
            ) if reg(*r)? == idx => (),
            (
                "lea",
                [
                    d,
                    Memory {
                        base: Some("rip"),
                        index: None,
                        segment: None,
                        address_bits: 64,
                        displacement,
                        ..
                    },
                ],
            ) if *d == base_op
                && l.rva
                    .checked_add(i.len.into())?
                    .checked_add_signed(*displacement)?
                    == 0 =>
            {
                return Some((u32::try_from(*table).ok()?, idx));
            }
            _ => return None,
        }
    }
    None
}

impl Analyzer<'_> {
    // The unsigned guard describes the physical table prefix. Its presence
    // does not prove high index bits, dominance, or a closed target set.
    // Require existing instruction boundaries for both the compare and JA.
    fn word_guard(&self, g: &Graph, at: u32, index: usize) -> Option<(usize, u32)> {
        let owner = self.map.lookup(at.checked_sub(1)?)?.range;
        if owner.begin_rva != g.range.begin_rva {
            let row = self.map.lookup(g.range.begin_rva)?.range;
            if at != row.begin_rva
                || owner.end_rva != at
                || self.fh3_source_identity(owner).ok()?.root()
                    != self.fh3_source_identity(row).ok()?.root()
            {
                return None;
            }
        }
        let discovery = self.discovery().ok()?;
        let prior = |end: u32, lengths: [u32; 2], mnemonic: &str| {
            lengths.into_iter().find_map(|n| {
                let pc = end.checked_sub(n)?;
                if pc < owner.begin_rva
                    || !matches!(
                        discovery.classify(&self.map, pc).0,
                        Resolution::OtherRange | Resolution::OtherInstruction
                    )
                {
                    return None;
                }
                let d = x64::decode_slot(self.pe.code(pc, end).ok()?, pc).ok()?;
                (d.mnemonic == mnemonic && d.modifier.is_none() && u32::from(d.len) == n)
                    .then_some((pc, d))
            })
        };
        let (branch, j) = prior(at, [2, 6], "ja")?;
        let (_, cmp) = prior(branch, [3, 4], "cmp")?;
        let [
            r,
            Immediate {
                raw: bound,
                encoded_bits: 8,
                ..
            },
        ] = cmp.operands.as_slice()
        else {
            return None;
        };
        if reg(*r)? != index || !(1..=127).contains(bound) {
            return None;
        }
        Some((*bound as usize + 1, u32::try_from(j.direct_target()?).ok()?))
    }

    // Word-offset switches can span several disconnected gaps. Each new
    // start must come from the read-only table. A repeated default arm
    // may already be reachable on the guard's out-of-range branch.
    fn word_cases(&self, g: &Graph) -> Option<BTreeSet<u32>> {
        let first = g.unvisited.first()?.begin_rva;
        let i = g.blocks.binary_search_by_key(&first, |b| b.end_rva).ok()?;
        let branch = &g.blocks[i];
        if branch.instructions.len() != 4 {
            return None;
        }
        let (table, index) = offset_table(branch, 2)?;
        let (slots, default) = self.word_guard(g, branch.begin_rva, index)?;
        if !table.is_multiple_of(2) || !g.blocks.iter().any(|b| b.begin_rva == default) {
            return None;
        }
        let words = self.fixed_fh3_span(table, slots * 2, false).ok()?;
        let mut starts = BTreeSet::new();
        let mut previous = None;
        for &pair in words.as_chunks::<2>().0 {
            let pc = first.checked_add(u32::from(u16::from_le_bytes(pair)))?;
            if pc == default {
                continue;
            }
            if previous.is_some_and(|p| pc >= p) {
                return None;
            }
            let i = g.unvisited.partition_point(|s| s.end_rva <= pc);
            if pc < g.unvisited.get(i)?.begin_rva {
                return None;
            }
            previous = Some(pc);
            starts.insert(pc);
        }
        if starts.len() < 2 || previous != Some(first) {
            return None;
        }
        Some(starts)
    }

    fn byte_cases(&self, g: &Graph, gap: &Span, prior: &Block) -> Option<Vec<u32>> {
        let mut bytes = self.pe.code(gap.begin_rva, gap.end_rva).ok()?;
        if bytes.len() > 256 {
            return None;
        }
        let (table, _) = offset_table(prior, 1)?;
        let mut starts = Vec::new();
        let mut store = None;
        while !bytes.is_empty() {
            let pc = gap.end_rva - bytes.len() as u32;
            starts.push(pc);
            let mut d = x64::decode_slot(bytes, pc).ok()?;
            if d.mnemonic == "mov"
                && d.modifier.is_none()
                && let [r, Immediate { .. }] = d.operands.as_slice()
            {
                // A table of frame-relative assignments must write the
                // same slot in every arm and rejoin at the decoded end.
                if matches!(
                    r,
                    Memory {
                        base: Some("rbp"),
                        index: None,
                        segment: None,
                        address_bits: 64,
                        bits: 64,
                        ..
                    }
                ) {
                    if gap.end_rva == g.range.end_rva || (starts.len() != 1 && store != Some(*r)) {
                        return None;
                    }
                    store = Some(*r);
                } else if reg(*r).is_none() || store.is_some() {
                    return None;
                }
                bytes = &bytes[usize::from(d.len)..];
                if store.is_some() && bytes.is_empty() {
                    break;
                }
                d = x64::decode_slot(bytes, pc + u32::from(d.len)).ok()?;
            } else if store.is_some() {
                return None;
            }
            if d.mnemonic != "jmp" || d.modifier.is_some() {
                return None;
            }
            let target = u32::try_from(d.direct_target()?).ok()?;
            if store.is_some() && target != gap.end_rva {
                return None;
            }
            if (g.range.begin_rva..g.range.end_rva).contains(&target) {
                // Do not let a new back edge split the dispatch sequence
                // that supplied the image base or this case boundary.
                let i = g.blocks.partition_point(|b| b.end_rva <= target);
                let destination = g.blocks.get(i)?;
                if destination.begin_rva != target {
                    if destination
                        .edges
                        .iter()
                        .any(|e| e.resolution == Resolution::Indirect)
                    {
                        return None;
                    }
                    destination
                        .instructions
                        .binary_search_by_key(&target, |i| i.rva)
                        .ok()?;
                }
            } else if !matches!(
                self.discovery().ok()?.classify(&self.map, target).0,
                Resolution::OtherRange | Resolution::OtherInstruction
            ) {
                return None;
            }
            bytes = &bytes[usize::from(d.len)..];
        }
        // A compact table can repeat each arm for several selector values.
        // Its verified prefix must name every stub exactly in reverse order.
        if starts.len() < 2 {
            return None;
        }
        for repeat in [1, 2] {
            let data = self
                .fixed_fh3_span(table, starts.len() * repeat, false)
                .ok()?;
            if data
                .chunks_exact(repeat)
                .zip(starts.iter().rev())
                .all(|(entry, &pc)| {
                    entry
                        .iter()
                        .all(|&off| u32::from(off) == pc - gap.begin_rva)
                })
            {
                return Some(starts);
            }
        }
        None
    }

    pub(super) fn source_leaders(&self, g: &Graph, roots: &mut BTreeSet<u32>) -> Result<bool> {
        if !g.issues.is_empty() || g.unvisited.is_empty() {
            return Ok(false);
        }
        if let Some(cases) = self.word_cases(g) {
            roots.extend(cases);
            return Ok(true);
        }
        for gap in &g.unvisited {
            let (lo, hi) = (gap.begin_rva, gap.end_rva);
            let Ok(k) = g.blocks.binary_search_by_key(&lo, |b| b.end_rva) else {
                return Ok(false);
            };
            let b = &g.blocks[k];
            if self.referenced_span(lo, hi)?
                || self
                    .indirect_targets()
                    .entries
                    .range(lo..hi)
                    .next()
                    .is_some()
            {
                return Ok(false);
            }
            if hi - lo <= 15
                && hi.is_multiple_of(16)
                && b.instructions
                    .last()
                    .is_some_and(|i| matches!(i.instruction.flow, Flow::Return | Flow::Jump))
                && canonical_nops(self.pe.code(lo, hi)?)
            {
                roots.insert(lo);
            } else if let Some(cases) = self.byte_cases(g, gap, b) {
                roots.extend(cases);
            } else {
                return Ok(false);
            }
            ensure!(roots.len() <= SURVEY_INSTRUCTIONS, "FH3 leader budget");
        }
        Ok(true)
    }
}
