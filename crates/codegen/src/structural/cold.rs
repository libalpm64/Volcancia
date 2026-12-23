//! Recover direct landing-pad transfers into split, inherited cleanup ranges.
//! Build from original metadata and ordinary CFGs only, never from the user
//! of an owner lookup. A proposed target may not seed its own decoding.
use super::*;
use std::sync::OnceLock;
use volcanica_core::unwind::{Operation, UnwindInfo};

#[derive(Default)]
pub(super) struct ColdIndex(OnceLock<BTreeMap<u32, BTreeSet<u32>>>);

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Shape {
    handler: u32,
    size: u32,
    saves: BTreeMap<u8, u32>,
}

fn shape(u: &UnwindInfo) -> Option<Shape> {
    physical_shape(u, u.handler_rva?)
}

fn physical_shape(u: &UnwindInfo, handler: u32) -> Option<Shape> {
    if u.version != 1
        || u.chain.is_some()
        || u.frame_register.is_some()
        || u.termination_handler != u.handler_rva.is_some()
        || u.exception_handler != u.handler_rva.is_some()
    {
        return None;
    }
    let size = u32::try_from(u.stack_bytes).ok()?;
    let mut cursor = 0u32;
    let mut saves = BTreeMap::new();
    let mut occupied = BTreeSet::new();
    for c in &u.codes {
        let (reg, off, width) = match c.op {
            Operation::Allocate { bytes } => {
                cursor = cursor.checked_add(bytes)?;
                continue;
            }
            Operation::Push { register } if u.prologue_size != 0 => {
                let pos = cursor;
                cursor = cursor.checked_add(8)?;
                (register, pos, 8)
            }
            Operation::Save { register, offset } => (register, cursor.checked_add(offset)?, 8),
            Operation::SaveXmm { register, offset } => {
                (register + 16, cursor.checked_add(offset)?, 16)
            }
            _ => return None,
        };
        let end = off.checked_add(width)?;
        if !matches!(reg,3|5..=7|12..=15|22..=31)
            || off % width != 0
            || end > size
            || saves.insert(reg, off).is_some()
            || !(off..end).all(|i| occupied.insert(i))
        {
            return None;
        }
    }
    (cursor == size).then_some(Shape {
        handler,
        size,
        saves,
    })
}

impl Image<'_, '_> {
    // A bounded table may also name cold code in an inherited range.
    // The entry must exist independently of the table being inspected.
    pub(super) fn cold_case(&self, entry: u32, target: u32) -> Option<()> {
        let owner = self.matching_owner(entry, target)?;
        if owner != target {
            let mut owners = self.siblings.0.lock().ok()?;
            if !owners
                .entry(owner)
                .or_insert_with(|| sibling_roots(self.analyzer, owner))
                .contains(&target)
            {
                return None;
            }
        }
        Some(())
    }

    pub(super) fn matching_owner(&self, entry: u32, target: u32) -> Option<u32> {
        let map = self.analyzer.map();
        let hot = map.lookup(entry)?.unwind.as_ref()?;
        let range = map.lookup(target)?;
        let owner = range.range.begin_rva;
        let cold = range.unwind.as_ref()?;
        if owner == entry
            || self.findings.contains(&owner)
            || hot.prologue_size == 0
            || cold.prologue_size != 0
            || cold.codes.iter().any(|c| c.end_offset != 0)
            || cold.handler_rva != hot.handler_rva
            || cold.stack_bytes == 0
            || physical_shape(hot, hot.handler_rva.unwrap_or_default())?
                != physical_shape(cold, cold.handler_rva.unwrap_or_default())?
        {
            return None;
        }
        Some(owner)
    }

    fn build_cold(&self) -> BTreeMap<u32, BTreeSet<u32>> {
        let a = self.analyzer;
        let mut owners = BTreeMap::new();
        let mut shapes = BTreeSet::new();
        for f in &a.map().functions {
            if let Some(u) = &f.unwind
                && u.prologue_size == 0
                && !u.codes.is_empty()
                && let Some(key) = shape(u)
            {
                owners.insert(
                    f.range.begin_rva,
                    (key.handler, key.size, key.saves.clone()),
                );
                shapes.insert(key);
            }
        }
        let mut out = BTreeMap::<u32, BTreeSet<u32>>::new();
        if shapes.is_empty() {
            return out;
        }
        for f in &a.map().functions {
            let entry = f.range.begin_rva;
            let Some(u) = &f.unwind else { continue };
            if u.prologue_size == 0 || self.findings.contains(&entry) {
                continue;
            }
            let Some(key) = shape(u) else { continue };
            if !shapes.contains(&key) {
                continue;
            }
            let Ok(g) = a.at(entry) else { continue };
            let Ok(Some(table)) = self.handlers.table(&g) else {
                continue;
            };
            let pads = table
                .ranges
                .iter()
                .filter_map(|s| s.landing_offset.map(|v| entry + v))
                .collect::<BTreeSet<_>>();
            if pads.is_empty() || pads.len() > 4096 {
                continue;
            }
            let Ok(g) = a.survey_with_roots(entry, &pads) else {
                continue;
            };
            if !g.issues.is_empty() || Self::verify_intervals(&g, &Some(table)).is_err() {
                continue;
            }
            let mut pending = pads;
            let mut seen = BTreeSet::new();
            while let Some(pc) = pending.pop_first() {
                if !seen.insert(pc) {
                    continue;
                }
                let Ok(i) = g.blocks.binary_search_by_key(&pc, |b| b.begin_rva) else {
                    continue;
                };
                for e in &g.blocks[i].edges {
                    let Some(t) = e.target_rva.and_then(|x| u32::try_from(x).ok()) else {
                        continue;
                    };
                    if e.resolution == Resolution::Block && e.kind != EdgeKind::Call {
                        pending.insert(t);
                        continue;
                    }
                    if e.resolution == Resolution::UnvisitedTarget
                        && matches!(e.kind, EdgeKind::Jump | EdgeKind::Taken)
                        && let Some(owner) = e.target_owner_rva
                        && let Some((h, size, saves)) = owners.get(&owner)
                        && *h == key.handler
                        && *size == key.size
                        && *saves == key.saves
                    {
                        out.entry(owner).or_default().insert(t);
                    }
                }
            }
        }
        out
    }

    pub(super) fn cold_roots(&self, g: &Graph) -> BTreeSet<u32> {
        let entry = g.range.begin_rva;
        let mut result = BTreeSet::new();
        let Some(u) = self
            .analyzer
            .map()
            .lookup(entry)
            .and_then(|f| f.unwind.as_ref())
        else {
            return result;
        };
        if u.prologue_size != 0 || u.codes.is_empty() || u.handler_rva.is_none() {
            return result;
        }
        let Some(requests) = self.cold.0.get_or_init(|| self.build_cold()).get(&entry) else {
            return result;
        };
        for span in &g.unvisited {
            let (lo, hi) = (span.begin_rva, span.end_rva);
            if hi - lo > 65536 || requests.range(lo..hi).next().is_none() {
                continue;
            }
            let Ok(pos) = g.blocks.binary_search_by_key(&lo, |b| b.end_rva) else {
                continue;
            };
            if !g.blocks[pos].instructions.last().is_some_and(|i| {
                matches!(i.instruction.flow, Flow::Jump | Flow::Return | Flow::Trap)
            }) {
                continue;
            }
            // Both ends are already anchored by the original traversal or
            // .pdata. A target in the middle of any instruction is rejected.
            let Ok(data) = self.analyzer.code_bytes(lo, hi) else {
                continue;
            };
            let mut pc = lo;
            let mut starts = BTreeSet::new();
            while pc < hi {
                let Ok(i) = decode_typed(&data[(pc - lo) as usize..], pc) else {
                    break;
                };
                if i.len == 0 {
                    break;
                }
                starts.insert(pc);
                pc += u32::from(i.len);
            }
            if pc == hi && requests.range(lo..hi).all(|t| starts.contains(t)) {
                result.extend(requests.range(lo..hi).copied());
            }
        }
        result
    }
}

// Keep boundary evidence independent of the consumer. Never cache a
// caller's frame compatibility as an intrinsic property of a destination.
#[derive(Default)]
pub(super) struct SiblingIndex(std::sync::Mutex<BTreeMap<u32, BTreeSet<u32>>>);

pub(super) fn sibling_roots(a: &Analyzer<'_>, owner: u32) -> BTreeSet<u32> {
    let mut roots = BTreeSet::new();
    let Some(record) = a.map().lookup(owner) else {
        return roots;
    };
    let Some(u) = &record.unwind else {
        return roots;
    };
    if record.range.begin_rva != owner || u.prologue_size != 0 {
        return roots;
    }
    let Ok(g) = a.at(owner) else { return roots };
    if !g.issues.is_empty() {
        return roots;
    }
    for span in &g.unvisited {
        let mut pc = span.begin_rva;
        if span.end_rva - pc > 65536
            || !g.blocks.iter().any(|b| {
                b.end_rva == pc
                    && b.instructions
                        .last()
                        .is_some_and(|l| l.instruction.mnemonic == "ud2")
            })
        {
            continue;
        }
        let Ok(mut bytes) = a.code_bytes(pc, span.end_rva) else {
            continue;
        };
        let mut starts = vec![pc];
        let mut start = pc;
        while !bytes.is_empty() && pc - start <= 256 {
            let Ok(i) = decode_typed(bytes, pc) else {
                break;
            };
            if i.len == 0 || i.modifier.is_some() {
                break;
            }
            pc += u32::from(i.len);
            bytes = &bytes[usize::from(i.len)..];
            if i.flow == Flow::Trap && i.mnemonic == "ud2" && i.len == 2 {
                roots.extend(starts.drain(..));
                start = pc;
                starts.push(pc);
            } else if i.flow == Flow::Call {
                // A call may return to another cold path. Preserve that
                // continuation and require its entire suffix to validate.
                let Some(dest) = i.direct_target().and_then(|t| u32::try_from(t).ok()) else {
                    break;
                };
                if u.stack_bytes < 40
                    || u.stack_bytes % 16 != 8
                    || !a
                        .map()
                        .lookup(dest)
                        .is_some_and(|r| r.range.begin_rva == dest)
                {
                    break;
                }
                if bytes == [0x90]
                    && span.end_rva == record.range.end_rva
                    && a.map()
                        .headers
                        .section(span.end_rva)
                        .is_some_and(|s| s.executable && span.end_rva - s.rva < s.file_size)
                {
                    roots.extend(starts);
                    break;
                }
                starts.push(pc);
            } else if i.flow != Flow::Next || !volcanica_core::cfg::preserves_frame(&i) {
                break;
            }
        }
    }
    roots
}
