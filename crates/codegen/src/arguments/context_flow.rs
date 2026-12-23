//! Finite relation over (entry word, current word, current EAX).
//! Each dimension distinguishes only zero and nonzero. A join is union.
use super::*;

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum WordState {
    Unreachable,
    Zero,
    Nonzero,
    Unknown,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Transition {
    pub from_zero: WordState,
    pub from_nonzero: WordState,
    pub eax_from_zero: WordState,
    pub eax_from_nonzero: WordState,
    pub eax_zero: WordState,
    pub eax_nonzero: WordState,
    pub result: WordState,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Relation(u8);

impl Relation {
    // bit index = entry * 4 + current * 2 + eax
    const ENTRY: Self = Self(0b1100_0011);
    const TOP: Self = Self(255);
    fn map(self, mut f: impl FnMut(u8) -> u8) -> Self {
        let mut out = 0;
        for n in 0..8 {
            if self.0 & (1 << n) != 0 {
                out |= f(n)
            }
        }
        Self(out)
    }
    fn write(self, nonzero: bool) -> Self {
        self.map(|n| 1 << ((n & 5) | ((nonzero as u8) << 1)))
    }
    fn status(self, value: Option<bool>) -> Self {
        self.map(|n| match value {
            Some(v) => 1 << ((n & 6) | v as u8),
            None => 3 << (n & 6),
        })
    }
    fn then(self, child: Self) -> Self {
        self.map(|n| ((child.0 >> ((n & 2) * 2)) & 15) << (n & 4))
    }
    pub(super) fn describe(self) -> Transition {
        let classify = |bits: u8, zero: u8| match (bits & zero != 0, bits & !zero != 0) {
            (true, true) => WordState::Unknown,
            (true, false) => WordState::Zero,
            (false, true) => WordState::Nonzero,
            _ => WordState::Unreachable,
        };
        let word = |mask| classify(self.0 & mask, 0x33);
        Transition {
            eax_from_zero: classify(self.0 & 15, 0x55),
            eax_from_nonzero: classify(self.0 & 240, 0x55),
            from_zero: word(15),
            from_nonzero: word(240),
            eax_zero: word(0x55),
            eax_nonzero: word(0xaa),
            result: word(255),
        }
    }
    pub(super) fn preserves(self) -> bool {
        self.0 != 0 && self.0 & !Self::ENTRY.0 == 0
    }
}

fn disjoint(l: &cfg::Located, slot: u32) -> bool {
    let i = &l.instruction;
    let Some(base_mem!("rip", displacement, bits)) = i.operands.first() else {
        return false;
    };
    if *bits == 0
        || i.modifier.is_some()
        || !matches!(
            i.mnemonic,
            "mov" | "inc" | "dec" | "add" | "sub" | "and" | "xor" | "or"
        )
    {
        return false;
    }
    let lo = i64::from(l.rva) + i64::from(i.len) + i64::from(*displacement);
    lo + i64::from(bits.div_ceil(8)) <= i64::from(slot) || lo >= i64::from(slot) + 4
}

fn step(state: Relation, l: &cfg::Located, slot: u32, f: &Frame) -> Relation {
    use Operand::*;
    let i = &l.instruction;
    if i.flow != Flow::Next || slots::identity_barrier(i) {
        return state;
    }
    if i.mnemonic == "mov"
        && i.modifier.is_none()
        && let [dst, Immediate { raw, .. }] = i.operands.as_slice()
        && word(l, *dst, slot)
    {
        return state.write(*raw as u32 != 0);
    }
    if i.mnemonic == "mov" && i.modifier.is_none() {
        match i.operands.as_slice() {
            [dst, Register { name: "eax", .. }] if word(l, *dst, slot) => {
                return state.map(|n| 1 << ((n & 5) | ((n & 1) << 1)));
            }
            [Register { name: "eax", .. }, src] if word(l, *src, slot) => {
                return state.map(|n| 1 << ((n & 6) | ((n & 2) >> 1)));
            }
            _ => {}
        }
    }
    if private_store(i, f) || disjoint(l, slot) {
        return state;
    }
    if !transparent(i) {
        return state.then(Relation::TOP);
    }
    match (i.mnemonic, i.operands.as_slice()) {
        (
            "mov",
            [
                Register {
                    name: "eax" | "rax",
                    ..
                },
                Immediate { raw, .. },
            ],
        ) => state.status(Some(*raw as u32 != 0)),
        (
            "xor" | "sub",
            [
                a @ Register {
                    name: "eax" | "rax",
                    ..
                },
                b,
            ],
        ) if a == b => state.status(Some(false)),
        ("cmp" | "test" | "nop" | "endbr64" | "bt" | "cdq" | "cqo", _) => state,
        ("imul", [_]) => state.status(None),
        (_, [dst, ..]) if reg_num(*dst).is_some_and(|r| r != 0) => state,
        _ => state.status(None),
    }
}

fn edge_state(mut s: Relation, b: &cfg::Block, kind: EdgeKind, slot: u32) -> Relation {
    if let Some(nz) = guard(b, kind, slot) {
        s.0 &= if nz { 0xcc } else { 0x33 };
    }
    if let [.., check, branch] = b.instructions.as_slice()
        && matches!(kind, EdgeKind::Taken | EdgeKind::Fallthrough)
        && matches!(branch.instruction.mnemonic, "je" | "jne")
        && check.instruction.modifier.is_none()
        && matches!(
            (
                check.instruction.mnemonic,
                check.instruction.operands.as_slice()
            ),
            (
                "test",
                [
                    Operand::Register { name: "eax", .. },
                    Operand::Register { name: "eax", .. }
                ]
            ) | (
                "cmp",
                [
                    Operand::Register { name: "eax", .. },
                    Operand::Immediate { raw: 0, .. }
                ]
            )
        )
    {
        let nz = (branch.instruction.mnemonic == "jne") == (kind == EdgeKind::Taken);
        s.0 &= if nz { 0xaa } else { 0x55 };
    }
    s
}

pub(super) struct Engine<'a, 'image> {
    image: &'a Analyzer<'image>,
    slot: u32,
    active: BTreeSet<u32>,
    cache: BTreeMap<u32, Relation>,
    pub calls: BTreeMap<u32, (u32, Relation)>,
    pub stops: BTreeSet<(u32, &'static str)>,
    budget: usize,
    inputs: Option<BTreeMap<u32, Relation>>,
    prior: usize,
}
impl<'a, 'image> Engine<'a, 'image> {
    pub fn new(image: &'a Analyzer<'image>, slot: u32) -> Self {
        Self {
            image,
            slot,
            active: BTreeSet::new(),
            cache: BTreeMap::new(),
            calls: BTreeMap::new(),
            stops: BTreeSet::new(),
            budget: 100_000,
            inputs: None,
            prior: 0,
        }
    }

    /// Optional sensitivity analysis only. No runtime address resolution.
    pub(super) fn assume_crt_memcmp(&mut self, target: u32) -> bool {
        let Some((_, symbol)) = library::import_slot(self.image, target) else {
            return false;
        };
        let Some((dll, "memcmp")) = symbol.split_once('!') else {
            return false;
        };
        if !matches!(
            dll.to_ascii_lowercase().as_str(),
            "msvcrt.dll"
                | "ucrtbase.dll"
                | "api-ms-win-crt-string-l1-1-0.dll"
                | "api-ms-win-crt-private-l1-1-0.dll"
                | "vcruntime140.dll"
        ) {
            return false;
        }
        self.cache.insert(target, Relation::ENTRY);
        true
    }

    fn callee(&mut self, pc: u32, target: u32) -> Relation {
        if let Some(&v) = self.cache.get(&target) {
            return v;
        }
        let why = if self.active.contains(&target) {
            Some("recursion")
        } else if self.active.len() >= 8 {
            Some("depth")
        } else if self.cache.len().saturating_sub(self.prior) >= 128 || self.budget < 128 {
            Some("budget")
        } else {
            None
        };
        if let Some(reason) = why {
            self.stops.insert((pc, reason));
            return Relation::TOP;
        }
        self.active.insert(target);
        let value = self
            .image
            .at(target)
            .ok()
            .filter(|g| g.range.begin_rva == target)
            .and_then(|g| self.solve(&g, None))
            .unwrap_or_else(|| {
                self.stops.insert((pc, "unsupported summary"));
                Relation::TOP
            });
        self.active.remove(&target);
        self.cache.insert(target, value);
        value
    }

    // Analyze all direct calls in one root traversal. Summaries are independent
    // of entry values, so they can be reused for other owners of the same word.
    pub fn prefixes(&mut self, g: &cfg::Graph) -> Option<BTreeMap<u32, Transition>> {
        self.active.clear();
        self.calls.clear();
        self.stops.clear();
        self.prior = self.cache.len();
        self.budget = 100_000;
        self.inputs = Some(BTreeMap::new());
        let completed = self.returns(g).is_some();
        let rows = self.inputs.take()?;
        completed.then(|| rows.into_iter().map(|(k, v)| (k, v.describe())).collect())
    }
    pub fn returns(&mut self, g: &cfg::Graph) -> Option<Relation> {
        self.active.insert(g.range.begin_rva);
        self.solve(g, None)
    }
    pub fn at(&mut self, g: &cfg::Graph, site: u32) -> Option<Relation> {
        self.active.insert(g.range.begin_rva);
        self.solve(g, Some(site))
    }
    fn solve(&mut self, g: &cfg::Graph, site: Option<u32>) -> Option<Relation> {
        if g.origin != cfg::Origin::Runtime || !g.issues.is_empty() || g.exception.is_some() {
            return None;
        }
        let root = g.range.begin_rva;
        let u = self.image.map().lookup(root)?.unwind.as_ref()?;
        let first = g.blocks.first()?;
        if first.begin_rva != root {
            return None;
        }
        let f = Frame::checked_prefix(first.instructions.iter(), u, None).ok()?;
        let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
        // A site query only needs its predecessor cone, including any
        // continuation that can loop back and reach the same call again.
        let mut needed = BTreeSet::new();
        if let Some(pc) = site {
            let at = g
                .blocks
                .iter()
                .find(|b| b.instructions.iter().any(|l| l.rva == pc))?
                .begin_rva;
            let mut pred = BTreeMap::<u32, Vec<u32>>::new();
            for b in &g.blocks {
                for edge in &b.edges {
                    if edge.kind != EdgeKind::Call && edge.resolution == Resolution::Block {
                        pred.entry(u32::try_from(edge.target_rva?).ok()?)
                            .or_default()
                            .push(b.begin_rva);
                    }
                }
            }
            let mut pending = vec![at];
            while let Some(n) = pending.pop() {
                if needed.insert(n) {
                    pending.extend(pred.get(&n).into_iter().flatten().copied())
                }
            }
        }
        let mut states = BTreeMap::from([(root, Relation::ENTRY)]);
        let mut todo = VecDeque::from([root]);
        let mut result = Relation::default();
        while let Some(at) = todo.pop_front() {
            let b = *blocks.get(&at)?;
            self.budget = self.budget.checked_sub(b.instructions.len() + 1)?;
            let mut state = states[&at];
            let code: Vec<_> = b.instructions.iter().map(|l| &l.instruction).collect();
            let start = if at == root { f.prologue.len() } else { 0 };
            let ret = code.last()?.flow == Flow::Return;
            let tail = matches!(b.edges.as_slice(),[e] if tail::is_direct(e));
            let end = if tail {
                f.tail_epilogue(&code).ok()?
            } else if ret {
                f.epilogue(&code).ok()?
            } else {
                code.len()
            };
            for l in b.instructions.get(start..end)? {
                let i = &l.instruction;
                if site == Some(l.rva) {
                    result.0 |= state.0;
                    if !b.edges.iter().any(|e| {
                        e.kind == EdgeKind::Continuation
                            && e.target_rva
                                .and_then(|x| u32::try_from(x).ok())
                                .is_some_and(|x| needed.contains(&x))
                    }) {
                        break;
                    }
                }
                if i.flow == Flow::Call {
                    if self.active.len() == 1
                        && let Some(rows) = &mut self.inputs
                    {
                        rows.entry(l.rva).or_default().0 |= state.0;
                    }
                    if f.size() % 16 != 8 || f.usable() < 32 {
                        return None;
                    }
                    let child = if let Some(target) =
                        i.direct_target().and_then(|t| u32::try_from(t).ok())
                    {
                        let effect = self.callee(l.rva, target);
                        self.calls.insert(l.rva, (target, effect));
                        effect
                    } else {
                        self.stops.insert((l.rva, "indirect call"));
                        Relation::TOP
                    };
                    state = state.then(child);
                } else {
                    if i.flow == Flow::Next {
                        transfer(&f, i, 0)?;
                    }
                    state = step(state, l, self.slot, &f);
                }
            }
            if tail {
                if site.is_none() {
                    let last = b.instructions.last()?;
                    let target = u32::try_from(last.instruction.direct_target()?).ok()?;
                    let child = self.callee(last.rva, target);
                    self.calls.insert(last.rva, (target, child));
                    result.0 |= state.then(child).0;
                }
                continue;
            }
            if ret {
                if site.is_none() {
                    result.0 |= state.0
                }
                continue;
            }
            if b.edges.is_empty() {
                return None;
            }
            for e in b.edges.iter().filter(|e| e.kind != EdgeKind::Call) {
                if e.resolution != Resolution::Block {
                    return None;
                }
                let dest = u32::try_from(e.target_rva?).ok()?;
                if site.is_some() && !needed.contains(&dest) {
                    continue;
                }
                if dest == root {
                    return None;
                }
                let next = edge_state(state, b, e.kind, self.slot);
                let old = states.entry(dest).or_default();
                if next.0 & !old.0 != 0 {
                    old.0 |= next.0;
                    if !todo.contains(&dest) {
                        todo.push_back(dest)
                    }
                }
            }
        }
        (result.0 != 0).then_some(result)
    }
}
