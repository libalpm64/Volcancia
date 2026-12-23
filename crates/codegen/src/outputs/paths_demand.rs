//! Backward byte demands are scheduling hints. Only a fresh forward proof
//! may discharge a read, even if every predecessor has a plausible writer.
use super::*;

#[derive(Debug, Default, Serialize, PartialEq, Eq)]
pub struct Demand {
    pub missing: BTreeMap<u32, BTreeSet<i32>>,
    /// (read, byte, call, one-based argument, relative byte)
    pub questions: BTreeSet<(u32, i32, u32, u8, i32)>,
    /// (read, byte, reaching direct stack store)
    pub stores: BTreeSet<(u32, i32, u32)>,
    pub reaches_entry: BTreeSet<(u32, i32)>,
    pub steps: usize,
    pub truncated: bool,
    pub seed_complete: bool,
    pub retry_stop: Option<String>,
    #[serde(skip)]
    pub blocks: BTreeMap<u32, BTreeMap<i32, BTreeSet<u32>>>,
    #[serde(skip)]
    pub calls: BTreeSet<u32>,
}

impl Demand {
    pub(super) fn trace(
        &mut self,
        g: &cfg::Graph,
        events: &BTreeMap<u32, Vec<Access>>,
        report: &ReadProof,
    ) {
        self.seed_complete = report.complete;
        let mut pred = BTreeMap::<_, Vec<_>>::new();
        let mut locations = BTreeMap::new();
        let mut writes = BTreeMap::<_, Vec<_>>::new();
        for a in events
            .values()
            .flatten()
            .filter(|a| a.write && !a.preserves_bytes)
        {
            writes
                .entry(a.source_rva)
                .or_default()
                .push(a.entry_offset..a.entry_offset + i32::from(a.bytes));
        }
        for (idx, b) in g.blocks.iter().enumerate() {
            for (n, item) in b.instructions.iter().enumerate() {
                locations.insert(item.rva, (idx, n));
            }
            for e in &b.edges {
                if e.kind != EdgeKind::Call
                    && e.resolution == Resolution::Block
                    && let Some(dest) = e.target_rva.and_then(|r| u32::try_from(r).ok())
                {
                    pred.entry(dest).or_default().push(idx);
                }
            }
        }
        for (&read, bytes) in &self.missing {
            let Some(&start) = locations.get(&read) else {
                self.truncated = true;
                continue;
            };
            for &byte in bytes {
                let mut todo = vec![start];
                let mut visited = BTreeSet::new();
                while let Some((idx, end)) = todo.pop() {
                    if !visited.insert((idx, end)) {
                        continue;
                    }
                    let b = &g.blocks[idx];
                    self.blocks
                        .entry(b.begin_rva)
                        .or_default()
                        .entry(byte)
                        .or_default()
                        .insert(read);
                    self.steps += end + 1;
                    if self.steps > 500_000 {
                        self.truncated = true;
                        return;
                    }
                    let mut killed = false;
                    for item in b.instructions[..end].iter().rev() {
                        let pc = item.rva;
                        if writes
                            .get(&pc)
                            .is_some_and(|w| w.iter().any(|r| r.contains(&byte)))
                        {
                            self.stores.insert((read, byte, pc));
                            killed = true;
                            break;
                        }
                        if item.instruction.flow == Flow::Call {
                            for &(_, arg, base) in report
                                .stack_bindings
                                .range((pc, 0, i32::MIN)..=(pc, u8::MAX, i32::MAX))
                            {
                                if let Some(delta) =
                                    byte.checked_sub(base).filter(|d| (0..4096).contains(d))
                                {
                                    if self.questions.len() >= 32768 {
                                        self.truncated = true;
                                        return;
                                    }
                                    self.questions.insert((read, byte, pc, arg, delta));
                                    self.calls.insert(pc);
                                }
                            }
                        }
                    }
                    if !killed {
                        if b.begin_rva == g.range.begin_rva {
                            self.reaches_entry.insert((read, byte));
                        }
                        if let Some(parents) = pred.get(&b.begin_rva) {
                            todo.extend(
                                parents.iter().map(|&p| (p, g.blocks[p].instructions.len())),
                            );
                        }
                    }
                }
            }
        }
    }
}
