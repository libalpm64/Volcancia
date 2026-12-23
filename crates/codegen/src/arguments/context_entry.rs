//! Entry facts over the recorded direct-call graph. These results are
//! conditional on graph coverage and cannot license independent compilation.
use super::*;

pub struct EntryInventory<'a, 'image> {
    image: &'a Analyzer<'image>,
    graphs: BTreeMap<u32, cfg::Graph>,
    edges: BTreeMap<u32, Vec<(u32, u32)>>,
    roots: BTreeMap<u32, BTreeSet<&'static str>>,
    pub slots: BTreeSet<u32>,
}

#[derive(Debug, Serialize)]
pub struct EntryFlow {
    pub slot: u32,
    pub assumed_memcmp: BTreeSet<u32>,
    pub owners: usize,
    pub unsupported_owners: usize,
    pub steps: usize,
    pub entries: BTreeMap<u32, EntryOrigin>,
}

#[derive(Debug, Serialize)]
pub struct EntryOrigin {
    pub state: WordState,
    pub open: BTreeSet<&'static str>,
    pub incoming: Vec<IncomingWord>,
}

#[derive(Debug, Serialize)]
pub struct IncomingWord {
    pub owner: u32,
    pub site: u32,
    pub state: WordState,
    pub transfer: Option<Transition>,
}

fn rip(l: &cfg::Located, op: Operand) -> Option<u32> {
    let base_mem!("rip", displacement, _) = op else {
        return None;
    };
    l.rva
        .checked_add(l.instruction.len.into())?
        .checked_add_signed(displacement)
}

fn join(a: WordState, b: WordState) -> WordState {
    use WordState::*;
    match (a, b) {
        (Unreachable, v) | (v, Unreachable) => v,
        _ if a == b => a,
        _ => Unknown,
    }
}

fn apply(t: Option<&Transition>, s: WordState) -> WordState {
    use WordState::*;
    match (s, t) {
        (Unreachable, _) => Unreachable,
        (_, None) => Unknown,
        (Zero, Some(t)) => t.from_zero,
        (Nonzero, Some(t)) => t.from_nonzero,
        (Unknown, Some(t)) => t.result,
    }
}

impl<'a, 'image> CallerIndex<'a, 'image> {
    pub fn entry_inventory(&self, bytes: &[u8]) -> Result<EntryInventory<'a, 'image>> {
        let map = self.image.map();
        ensure!(
            volcanica_core::sha256(bytes) == map.sha256,
            "entry inventory image mismatch"
        );
        let mut roots = BTreeMap::<u32, BTreeSet<&'static str>>::new();
        let mut edges = BTreeMap::<u32, Vec<_>>::new();
        let mut graphs = BTreeMap::new();
        let mut guards = BTreeSet::new();
        let mut stores = BTreeSet::new();
        let mut owners: BTreeSet<_> = map.functions.iter().map(|f| f.range.begin_rva).collect();
        owners.extend(self.image.discovery()?.candidates.keys().copied());
        for (&target, sites) in &self.sites {
            if !owners.contains(&target) {
                continue;
            }
            for s in sites {
                edges.entry(s.owner).or_default().push((s.pc, target));
            }
        }
        let base = map.headers.preferred_base;
        // Include unaligned pointers, e.g. callback fields in packed tables.
        for s in &map.headers.sections {
            let start = s.file_offset as usize;
            let Some(data) = bytes.get(start..start.saturating_add(s.file_size as usize)) else {
                continue;
            };
            for w in data.windows(8) {
                let va = u64::from_le_bytes(w.try_into().unwrap());
                if let Some(pc) = va.checked_sub(base).and_then(|r| u32::try_from(r).ok())
                    && owners.contains(&pc)
                {
                    roots.entry(pc).or_default().insert("absolute address");
                }
            }
        }
        for &owner in &owners {
            let reasons = roots.entry(owner).or_default();
            if !self.sites.contains_key(&owner) {
                reasons.insert("no direct caller");
            }
            if self.alternate.contains(&owner) {
                reasons.insert("alternate transfer");
            }
            if map.exports.contains_key(&owner) || map.headers.entry_rva == owner {
                reasons.insert("public entry");
            }
            let g = switches::extend(self.image, self.image.at(owner)?);
            for b in &g.blocks {
                for l in &b.instructions {
                    let i = &l.instruction;
                    if let [_, src] = i.operands.as_slice()
                        && i.mnemonic == "lea"
                        && let Some(code) = rip(l, *src)
                        && owners.contains(&code)
                    {
                        roots.entry(code).or_default().insert("address formed");
                    }
                    if let [dst, Operand::Immediate { .. }] = i.operands.as_slice()
                        && i.mnemonic == "mov"
                        && let Some(slot) = rip(l, *dst)
                        && word(l, *dst, slot)
                    {
                        stores.insert(slot);
                    }
                }
                if b.instructions
                    .last()
                    .is_some_and(|l| l.instruction.flow == Flow::Conditional)
                {
                    for l in b.instructions.iter().rev().take(3) {
                        for &op in &l.instruction.operands {
                            if let Some(slot) = rip(l, op)
                                && guard(b, EdgeKind::Taken, slot).is_some()
                            {
                                guards.insert(slot);
                            }
                        }
                    }
                }
            }
            if edges.contains_key(&owner) {
                graphs.insert(owner, g);
            }
        }
        let slots = guards
            .intersection(&stores)
            .copied()
            .filter(|n| {
                n.checked_add(4)
                    .is_some_and(|e| e <= map.headers.image_size)
            })
            .collect();
        Ok(EntryInventory {
            image: self.image,
            graphs,
            edges,
            roots,
            slots,
        })
    }
}

impl EntryInventory<'_, '_> {
    /// A fixed point is required even for a single word: a later call in
    /// a recursive component may feed a different value back to its entry.
    pub fn propagate(&self, slot: u32) -> Result<EntryFlow> {
        self.compute(slot, false)
    }
    /// Separate what-if analysis under the declared CRT memcmp contract.
    pub fn probe_memcmp(&self, slot: u32) -> Result<EntryFlow> {
        self.compute(slot, true)
    }
    fn compute(&self, slot: u32, probe: bool) -> Result<EntryFlow> {
        ensure!(
            slot.checked_add(4)
                .is_some_and(|end| end <= self.image.map().headers.image_size),
            "invalid slot"
        );
        let mut engine = flow::Engine::new(self.image, slot);
        let mut assumed_memcmp = BTreeSet::new();
        if probe {
            for &target in self.roots.keys() {
                if self.image.map().lookup(target).is_none() && engine.assume_crt_memcmp(target) {
                    assumed_memcmp.insert(target);
                }
            }
        }
        let mut prefixes = BTreeMap::new();
        let mut unsupported_owners = 0;
        for g in self.graphs.values() {
            if let Some(rows) = engine.prefixes(g) {
                prefixes.extend(rows.into_iter().map(|(pc, t)| ((g.range.begin_rva, pc), t)))
            } else {
                unsupported_owners += 1;
            }
        }
        let mut entries = BTreeMap::new();
        let mut pending = VecDeque::new();
        for (&pc, reasons) in &self.roots {
            let state = if reasons.is_empty() {
                WordState::Unreachable
            } else {
                pending.push_back(pc);
                WordState::Unknown
            };
            entries.insert(
                pc,
                EntryOrigin {
                    state,
                    open: reasons.clone(),
                    incoming: vec![],
                },
            );
        }
        let mut steps = 0;
        // A component with no external seed never counts as vacuously proved.
        for round in 0..2 {
            if round == 1 {
                for (&pc, row) in &mut entries {
                    if row.state == WordState::Unreachable {
                        row.open.insert("no established route");
                        row.state = WordState::Unknown;
                        pending.push_back(pc);
                    }
                }
            }
            while let Some(owner) = pending.pop_front() {
                steps += 1;
                let input = entries[&owner].state;
                for &(pc, target) in self.edges.get(&owner).into_iter().flatten() {
                    let row = entries.get_mut(&target).context("unknown entry")?;
                    let new = join(row.state, apply(prefixes.get(&(owner, pc)), input));
                    if new != row.state {
                        row.state = new;
                        pending.push_back(target);
                    }
                }
            }
        }
        for (&owner, edges) in &self.edges {
            let input = entries[&owner].state;
            for &(site, target) in edges {
                let transfer = prefixes.get(&(owner, site)).copied();
                let state = apply(transfer.as_ref(), input);
                entries
                    .get_mut(&target)
                    .context("missing callee")?
                    .incoming
                    .push(IncomingWord {
                        owner,
                        site,
                        state,
                        transfer,
                    });
            }
        }
        Ok(EntryFlow {
            slot,
            assumed_memcmp,
            owners: self.graphs.len(),
            unsupported_owners,
            steps,
            entries,
        })
    }
}
