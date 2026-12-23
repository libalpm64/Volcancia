//! Stack offsets are relative to the completed primary frame. A block
//! keeps a register fact only while every incoming path agrees.
use super::*;
use Operand::*;
use std::collections::VecDeque;

#[derive(Clone, Copy, PartialEq, Eq)]
struct State([Option<i64>; 16]);

impl State {
    fn merge(&mut self, other: Self) -> bool {
        let before = *self;
        for (a, b) in self.0.iter_mut().zip(other.0) {
            if *a != b {
                *a = None;
            }
        }
        *self != before
    }

    fn address(&self, op: Operand) -> Option<i64> {
        let base_mem!(name, displacement, _) = op else {
            return None;
        };
        self.0[integer_view(name, 64)?.0]?.checked_add(i64::from(displacement))
    }

    // R11 must point just above the allocation. Only the recorded
    // nonvolatile pops, in unwind order, and a plain RET may follow.
    fn release(&self, frame: &UnwindInfo, suffix: &[cfg::Located]) -> Result<i64> {
        let (ret, pops) = suffix.split_last().context("missing joined return")?;
        ensure!(
            ret.instruction.mnemonic == "ret"
                && ret.instruction.operands.is_empty()
                && ret.instruction.modifier.is_none(),
            "invalid joined return"
        );
        let mut restores = frame.codes.iter().filter_map(|c| match c.op {
            Operation::Push { register } => Some(register),
            _ => None,
        });
        for loc in pops {
            let i = &loc.instruction;
            ensure!(
                i.mnemonic == "pop"
                    && i.modifier.is_none()
                    && matches!(i.operands.as_slice(),[op @ Register{bits:64,..}] if reg_num(*op).is_some_and(|r|Some(r)==restores.next())),
                "unmatched joined pop"
            );
        }
        let bytes = i64::try_from(frame.stack_bytes)? - 8 * i64::try_from(pops.len())?;
        ensure!(
            restores.next().is_none()
                && bytes > 0
                && self.0[4] == Some(0)
                && self.0[11] == Some(bytes),
            "unproven joined stack release"
        );
        Ok(bytes)
    }

    fn derived(&self, i: &Decoded) -> Option<i64> {
        let [dst @ Register { bits: 64, .. }, src] = i.operands.as_slice() else {
            return None;
        };
        match (i.mnemonic, src) {
            ("mov", Register { bits: 64, .. }) => self.0[usize::from(reg_num(*src)?)],
            ("lea", _) => self.address(*src),
            (
                "add" | "sub",
                Immediate {
                    raw,
                    encoded_bits,
                    sign_extended: true,
                },
            ) => {
                let n = match encoded_bits {
                    8 => i64::from(*raw as i8),
                    32 => i64::from(*raw as i32),
                    _ => return None,
                };
                self.0[usize::from(reg_num(*dst)?)]?.checked_add(if i.mnemonic == "sub" {
                    -n
                } else {
                    n
                })
            }
            _ => None,
        }
    }

    fn step(
        &mut self,
        loc: &cfg::Located,
        probe: Option<allocate::Probe>,
        release: Option<(u32, i64)>,
    ) -> Result<()> {
        let i = &loc.instruction;
        let delta = allocate::delta(i, loc.rva, probe, release)?;
        let sp = self.0[4].and_then(|v| v.checked_add(delta));
        match i.flow {
            Flow::Call => {
                for r in [0, 1, 2, 8, 9, 10, 11] {
                    self.0[r] = None;
                }
            }
            Flow::Next if no_write(i) || i.mnemonic == "push" => {}
            Flow::Next if single_dest(i) || i.mnemonic == "pop" => {
                if let Some(&dst) = i.operands.first()
                    && let Some(r) = reg_num(dst)
                {
                    ensure!(
                        r != 4 || matches!(dst, Register { bits: 64, .. }),
                        "partial stack pointer write"
                    );
                    self.0[usize::from(r)] = self.derived(i);
                }
            }
            // CMPXCHG has two possible destinations. A failed compare
            // overwrites the accumulator, a successful one writes r/m.
            // Neither outcome changes a memory operand's base register.
            Flow::Next if i.mnemonic == "cmpxchg" => {
                self.0[0] = None;
                if let Some(r) = i.operands.first().copied().and_then(reg_num) {
                    ensure!(r != 4, "compare exchange changes joined RSP");
                    self.0[usize::from(r)] = None;
                }
            }
            Flow::Next if matches!(i.mnemonic, "xchg" | "xadd") => {
                for &op in &i.operands {
                    if let Some(r) = reg_num(op) {
                        ensure!(r != 4, "exchange changes joined RSP");
                        self.0[usize::from(r)] = None;
                    }
                }
            }
            Flow::Next if matches!(i.mnemonic, "mul" | "imul" | "div" | "idiv") => {
                self.0[0] = None;
                self.0[2] = None;
            }
            Flow::Next if matches!(i.mnemonic, "cdq" | "cqo" | "cwd") => self.0[2] = None,
            Flow::Next if matches!(i.mnemonic, "cbw" | "cwde" | "cdqe") => self.0[0] = None,
            Flow::Next => self.0.fill(None),
            Flow::Conditional if i.mnemonic.starts_with("loop") => self.0[1] = None,
            _ => {}
        }
        self.0[4] = sp;
        Ok(())
    }
}

fn no_write(i: &Decoded) -> bool {
    i.is_prefetch()
        || matches!(
            i.mnemonic,
            "nop" | "cmp" | "test" | "bt" | "ucomiss" | "ucomisd" | "comiss" | "comisd" | "ptest"
        )
}

// Explicit single destinations only. Partial writes invalidate the full
// register. Implicit multi-output forms must not enter this class.
fn single_dest(i: &Decoded) -> bool {
    i.repeat_width().is_none()
        && ((ops::integer(i.mnemonic)
            || matches!(
                i.mnemonic,
                "psrldq"
                    | "pslldq"
                    | "psrlq"
                    | "psrld"
                    | "psrlw"
                    | "psllq"
                    | "pslld"
                    | "psllw"
                    | "psraw"
                    | "psrad"
                    | "movss"
                    | "movsd"
                    | "movd"
                    | "movq"
                    | "movaps"
                    | "movups"
                    | "movapd"
                    | "movupd"
                    | "movdqa"
                    | "movdqu"
                    | "xorps"
                    | "xorpd"
                    | "pxor"
                    | "andps"
                    | "andpd"
                    | "orps"
                    | "orpd"
                    | "shufpd"
                    | "shufps"
                    | "addps"
                    | "addpd"
                    | "addss"
                    | "addsd"
                    | "subps"
                    | "subpd"
                    | "subss"
                    | "subsd"
                    | "mulps"
                    | "mulpd"
                    | "mulss"
                    | "mulsd"
                    | "divps"
                    | "divpd"
                    | "divss"
                    | "divsd"
                    | "cvtdq2ps"
                    | "cvtdq2pd"
                    | "cvtps2pd"
                    | "cvtpd2ps"
                    | "cvtsd2si"
                    | "cvtss2si"
                    | "cvttsd2si"
                    | "cvttss2si"
                    | "cvtss2sd"
                    | "cvtsd2ss"
                    | "cvtsi2ss"
                    | "cvtsi2sd"
                    | "unpcklpd"
                    | "unpckhpd"
                    | "unpcklps"
                    | "unpckhps"
                    | "movhlps"
                    | "movlhps"
                    | "movhpd"
                    | "movlpd"
                    | "movmskpd"
                    | "movmskps"
                    | "minpd"
                    | "maxpd"
                    | "minps"
                    | "maxps"
                    | "minss"
                    | "maxss"
                    | "minsd"
                    | "maxsd"
                    | "cmppd"
                    | "cmpps"
                    | "cmpss"
                    | "cmpsd"
                    | "sqrtpd"
                    | "sqrtps"
                    | "sqrtss"
                    | "rsqrtss"
                    | "rcpss"
                    | "sqrtsd"
                    | "pshufd"
                    | "pshufb"
                    | "pshufhw"
                    | "pshuflw"
                    | "pand"
                    | "pandn"
                    | "por"
                    | "andnps"
                    | "andnpd"
                    | "paddb"
                    | "paddw"
                    | "paddd"
                    | "paddq"
                    | "psubb"
                    | "psubw"
                    | "psubd"
                    | "psubq"
                    | "pmullw"
                    | "pmulld"
                    | "pmuludq"
                    | "pcmpeqb"
                    | "pcmpeqw"
                    | "pcmpeqd"
                    | "pcmpeqq"
                    | "pcmpgtb"
                    | "pcmpgtw"
                    | "pcmpgtd"
                    | "pcmpgtq"
                    | "punpcklbw"
                    | "punpcklwd"
                    | "punpckldq"
                    | "punpcklqdq"
                    | "punpckhbw"
                    | "punpckhwd"
                    | "punpckhdq"
                    | "punpckhqdq"
                    | "packsswb"
                    | "packssdw"
                    | "packuswb"
                    | "packusdw"
                    | "pinsrb"
                    | "pinsrw"
                    | "pinsrd"
                    | "pinsrq"
                    | "pextrb"
                    | "pextrw"
                    | "pextrd"
                    | "pextrq"
                    | "pminub"
                    | "pmaxub"
                    | "pminsw"
                    | "pmaxsw"
                    | "pminud"
                    | "pmaxud"
                    | "pminsd"
                    | "pmaxsd"
                    | "roundss"
                    | "roundsd"
                    | "movddup"
                    | "movsldup"
                    | "movshdup"
                    | "movlps"
                    | "movhps"
                    | "shld"
                    | "shrd"
                    | "andn"
                    | "bextr"
                    | "blsi"
                    | "blsr"
                    | "shlx"
                    | "shrx"
                    | "sarx"
                    | "rorx"
                    | "movbe"
                    | "crc32"
            ))
            // A memory bit index can select a different word than the
            // nominal operand. Only register forms have a fixed destination.
            || (matches!(i.mnemonic, "btr" | "bts" | "btc")
                && matches!(i.operands.first(), Some(Register { .. })))
            || i.mnemonic.starts_with("cmov")
            || i.mnemonic.starts_with("set")
            || (i.mnemonic == "imul" && i.operands.len() > 1))
}

// Replay a small, single-entry counted loop solely for checking store
// overlap. A range of addresses never becomes a precise unwind save slot.
fn counted_stores(
    g: &cfg::Graph,
    entries: &[Option<State>],
    probe: Option<allocate::Probe>,
) -> BTreeMap<u32, (u32, u32)> {
    let mut stores = BTreeMap::new();
    if g.blocks.len() > 512
        || g.edges()
            .any(|e| e.resolution == cfg::Resolution::Indirect && e.kind != cfg::EdgeKind::Call)
    {
        return stores;
    }
    let predecessor = |pc: u32, skip_self: bool| {
        if pc == g.range.begin_rva {
            return None;
        }
        let mut found = None;
        for (n, b) in g.blocks.iter().enumerate() {
            for edge in &b.edges {
                if edge.target_rva != Some(i64::from(pc)) {
                    continue;
                }
                if edge.resolution != cfg::Resolution::Block
                    || !matches!(
                        edge.kind,
                        cfg::EdgeKind::Taken | cfg::EdgeKind::Jump | cfg::EdgeKind::Fallthrough
                    )
                {
                    return None;
                }
                if skip_self && b.begin_rva == pc {
                    continue;
                }
                if found.replace(n).is_some() {
                    return None;
                }
            }
        }
        found
    };
    'next: for b in &g.blocks {
        let [body @ .., dec, branch] = b.instructions.as_slice() else {
            continue;
        };
        if body.len() > 64
            || branch.instruction.mnemonic != "jne"
            || !b.edges.iter().any(|e| {
                e.kind == cfg::EdgeKind::Taken && e.target_rva == Some(i64::from(b.begin_rva))
            })
            || b.instructions
                .iter()
                .any(|l| l.instruction.modifier.is_some())
        {
            continue;
        }
        let d = &dec.instruction;
        let Some(&r @ Register { bits: 32 | 64, .. }) = d.operands.first() else {
            continue;
        };
        let Some(counter) = reg_num(r).filter(|&r| r != 4) else {
            continue;
        };
        if !matches!(
            (d.mnemonic, d.operands.as_slice()),
            ("dec", [_])
                | ("sub", [_, Immediate { raw: 1, .. }])
                | (
                    "add",
                    [
                        _,
                        Immediate {
                            raw: 255,
                            encoded_bits: 8,
                            sign_extended: true
                        }
                    ]
                )
        ) {
            continue;
        }
        let Some(pre) = predecessor(b.begin_rva, true) else {
            continue;
        };
        let Some(mut state) = entries[pre] else {
            continue;
        };
        let mut constants = State([None; 16]);
        for n in predecessor(g.blocks[pre].begin_rva, false)
            .into_iter()
            .chain([pre])
        {
            for l in &g.blocks[n].instructions {
                let i = &l.instruction;
                let before = constants;
                if i.modifier.is_some()
                    || constants.step(l, probe, None).is_err()
                    || (n == pre && state.step(l, probe, None).is_err())
                {
                    continue 'next;
                }
                if let [dst @ Register { bits: 32 | 64, .. }, src] = i.operands.as_slice()
                    && let Some(id) = reg_num(*dst).filter(|&id| id != 4)
                {
                    let val = match (i.mnemonic, src) {
                        ("xor", _) if dst == src => Some(0),
                        (
                            "mov",
                            Immediate {
                                raw: n @ 1..=16, ..
                            },
                        ) => Some(*n as i64),
                        ("lea", base_mem!(base, disp, _))
                            if integer_view(base, 64)
                                .is_some_and(|(n, _)| before.0[n] == Some(0)) =>
                        {
                            Some(i64::from(*disp))
                        }
                        _ => continue,
                    };
                    constants.0[usize::from(id)] = val;
                }
            }
        }
        let Some(count @ 1..=16) = constants.0[usize::from(counter)] else {
            continue;
        };
        if body.iter().any(|l| {
            let i = &l.instruction;
            i.flow != Flow::Next
                || !(no_write(i)
                    || (single_dest(i)
                        && i.operands
                            .first()
                            .is_some_and(|op| reg_num(*op) != Some(counter))))
        }) {
            continue;
        }
        let mut ranges = BTreeMap::new();
        for _ in 0..count {
            for l in body {
                if let Some(&op @ Memory { .. }) = l.instruction.operands.first()
                    && !no_write(&l.instruction)
                {
                    let Some(slot) = state.address(op).and_then(|s| u32::try_from(s).ok()) else {
                        continue 'next;
                    };
                    let (lo, hi) = ranges.entry(l.rva).or_insert((slot, slot));
                    *lo = (*lo).min(slot);
                    *hi = (*hi).max(slot);
                }
                if state.step(l, probe, None).is_err() {
                    continue 'next;
                }
            }
            state.0[usize::from(counter)] = None;
        }
        stores.extend(ranges);
    }
    stores
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct NonLocal {
    regs: u16,
    escaped: bool,
}

impl NonLocal {
    fn entry() -> Self {
        Self {
            regs: !(1u16 << 4),
            escaped: false,
        }
    }
    fn unknown() -> Self {
        Self {
            regs: 0,
            escaped: true,
        }
    }
    fn has(&self, r: u8) -> bool {
        (self.regs & (1u16 << r)) != 0
    }
    fn set(&mut self, r: u8, ok: bool) {
        if r == 4 || !ok {
            self.regs &= !(1u16 << r);
        } else {
            self.regs |= 1u16 << r;
        }
    }
    fn merge(&mut self, other: Self) -> bool {
        let before = *self;
        self.regs &= other.regs;
        self.escaped |= other.escaped;
        *self != before
    }
    fn is_non_local_mem(&self, op: Operand) -> bool {
        let Memory {
            base: Some(b),
            index,
            segment: None,
            address_bits: 64,
            ..
        } = op
        else {
            return false;
        };
        let Some((br, _)) = integer_view(b, 64) else {
            return false;
        };
        if !self.has(br as u8) {
            return false;
        }
        index
            .and_then(|ix| integer_view(ix, 64).map(|(r, _)| r))
            .is_none_or(|ir| self.has(ir as u8))
    }
    fn external_word_store(&self, i: &Decoded) -> bool {
        i.mnemonic == "stosw" && i.repeat_width() == Some(2) && self.has(7)
    }
    fn step(&mut self, i: &Decoded) {
        match i.flow {
            Flow::Call => {
                if [1u8, 2, 8, 9].iter().any(|&r| !self.has(r)) {
                    self.escaped = true;
                }
                for r in [1u8, 2, 8, 9, 10, 11] {
                    self.set(r, false);
                }
                self.set(0, !self.escaped);
            }
            Flow::Next if no_write(i) => {}
            Flow::Next if i.mnemonic == "push" => {
                if i.operands
                    .first()
                    .and_then(|&op| reg_num(op))
                    .is_some_and(|r| !self.has(r))
                {
                    self.escaped = true;
                }
            }
            Flow::Next if single_dest(i) || i.mnemonic == "pop" => {
                match i.operands.first().copied() {
                    Some(Memory { .. }) => {
                        if i.operands
                            .iter()
                            .skip(1)
                            .filter_map(|&op| reg_num(op))
                            .any(|r| !self.has(r))
                        {
                            self.escaped = true;
                        }
                    }
                    Some(dst) => {
                        if let Some(d) = reg_num(dst) {
                            let ok = match (i.mnemonic, i.operands.as_slice()) {
                                (
                                    "lea",
                                    [
                                        _,
                                        Memory {
                                            base: Some("rip"),
                                            index: None,
                                            segment: None,
                                            ..
                                        },
                                    ],
                                ) => true,
                                ("lea", [_, src @ Memory { .. }]) => self.is_non_local_mem(*src),
                                ("mov" | "movzx" | "movsx" | "movsxd", [_, Register { .. }]) => {
                                    reg_num(i.operands[1]).is_some_and(|s| self.has(s))
                                }
                                ("mov" | "movzx" | "movsx" | "movsxd", [_, Immediate { .. }]) => {
                                    true
                                }
                                (
                                    "mov" | "movzx" | "movsx" | "movsxd",
                                    [
                                        _,
                                        Memory {
                                            base: Some("rip"), ..
                                        },
                                    ],
                                ) => true,
                                ("mov" | "movzx" | "movsx" | "movsxd", [_, Memory { .. }]) => {
                                    !self.escaped
                                }
                                ("xor" | "sub", [a, b]) if a == b => true,
                                _ if i.mnemonic.starts_with("set") => true,
                                _ => {
                                    self.has(d)
                                        && i.operands.iter().skip(1).all(|&op| match op {
                                            Register { .. } => {
                                                reg_num(op).is_some_and(|s| self.has(s))
                                            }
                                            Immediate { .. } => true,
                                            Memory {
                                                base: Some("rip"), ..
                                            } => true,
                                            Memory { .. } => !self.escaped,
                                            _ => false,
                                        })
                                }
                            };
                            self.set(d, ok);
                        }
                    }
                    None => {}
                }
            }
            Flow::Next => {
                self.regs = 0;
                self.escaped = true;
            }
            Flow::Conditional if i.mnemonic.starts_with("loop") => self.set(1, false),
            _ => {}
        }
    }
}

pub(super) struct Origins {
    ranged: BTreeMap<u32, (u32, u32)>,
    slots: BTreeMap<u32, i64>,
    non_local: BTreeSet<u32>,
    pub(super) releases: Releases,
}

impl Origins {
    pub(super) fn compute(
        g: &cfg::Graph,
        frame: &UnwindInfo,
        probe: Option<allocate::Probe>,
        resumes: &BTreeSet<u32>,
        catches: &BTreeSet<u32>,
    ) -> Result<Self> {
        let mut initial = State([None; 16]);
        initial.0[4] = Some(i64::try_from(frame.stack_bytes)?);
        let mut entries = vec![None; g.blocks.len()];
        let mut nl_entries = vec![None; g.blocks.len()];
        ensure!(
            g.blocks
                .first()
                .is_some_and(|b| b.begin_rva == g.range.begin_rva),
            "missing joined entry"
        );
        entries[0] = Some(initial);
        nl_entries[0] = Some(NonLocal::entry());
        let mut work = VecDeque::from([0usize]);
        // An exceptional transfer restores the establisher frame, but
        // no normal-path temporary can be assumed to survive the catch.
        for pc in catches {
            let index = g
                .blocks
                .binary_search_by_key(pc, |b| b.begin_rva)
                .ok()
                .context("missing catch block")?;
            ensure!(index != 0, "catch reenters prologue");
            let mut inherited = State([None; 16]);
            inherited.0[4] = Some(0);
            entries[index] = Some(inherited);
            nl_entries[index] = Some(NonLocal::unknown());
            work.push_back(index);
        }
        let mut slots = BTreeMap::new();
        let mut non_local = BTreeSet::new();
        let mut non_local_killed = BTreeSet::new();
        let mut releases = Releases::new();
        // Each successor can lose at most one fact per register. Never
        // carry an RSP conflict to a later block as an ordinary unknown.
        let mut budget = g.blocks.len().saturating_mul(34);
        while let Some(index) = work.pop_front() {
            budget = budget
                .checked_sub(1)
                .context("joined frame convergence budget")?;
            let mut state = entries[index].context("missing joined origins")?;
            let mut nl = nl_entries[index].unwrap_or_else(NonLocal::unknown);
            let b = &g.blocks[index];
            for (pos, loc) in b.instructions.iter().enumerate() {
                if let Some(&op @ Memory { .. }) = loc.instruction.operands.first() {
                    match state.address(op) {
                        Some(slot) => {
                            slots.insert(loc.rva, slot);
                        }
                        None => {
                            slots.remove(&loc.rva);
                        }
                    }
                }
                let external = match loc.instruction.operands.first() {
                    Some(&op @ Memory { .. }) => Some(nl.is_non_local_mem(op)),
                    _ if loc.instruction.repeat_width() == Some(2) => {
                        Some(nl.external_word_store(&loc.instruction))
                    }
                    _ => None,
                };
                if let Some(external) = external {
                    if external && !non_local_killed.contains(&loc.rva) {
                        non_local.insert(loc.rva);
                    } else {
                        non_local.remove(&loc.rva);
                        non_local_killed.insert(loc.rva);
                    }
                }
                if loc.instruction.mnemonic == "mov"
                    && matches!(
                        loc.instruction.operands.as_slice(),
                        [
                            Register {
                                name: "rsp",
                                bits: 64
                            },
                            Register {
                                name: "r11",
                                bits: 64
                            }
                        ]
                    )
                {
                    let delta = state.release(frame, &b.instructions[pos + 1..])?;
                    releases.insert(b.begin_rva, (loc.rva, delta));
                }
                state.step(loc, probe, releases.get(&b.begin_rva).copied())?;
                nl.step(&loc.instruction);
            }
            let local = b
                .edges
                .iter()
                .filter(|e| e.resolution == cfg::Resolution::Block && e.kind != cfg::EdgeKind::Call)
                .filter_map(|e| e.target_rva.and_then(|v| u32::try_from(v).ok()));
            for target in local.chain(resumes.get(&b.end_rva).copied()) {
                let next = g
                    .blocks
                    .binary_search_by_key(&target, |block| block.begin_rva)
                    .ok()
                    .context("unknown provenance successor")?;
                let mut changed = false;
                match &mut entries[next] {
                    Some(old) => {
                        ensure!(old.0[4] == state.0[4], "inconsistent joined RSP");
                        changed |= old.merge(state);
                    }
                    entry => {
                        *entry = Some(state);
                        changed = true;
                    }
                }
                match &mut nl_entries[next] {
                    Some(old) => {
                        changed |= old.merge(nl);
                    }
                    entry => {
                        *entry = Some(nl);
                        changed = true;
                    }
                }
                if changed {
                    work.push_back(next);
                }
            }
        }
        let ranged =
            if catches.is_empty() && resumes.is_empty() && releases.is_empty() && probe.is_none() {
                counted_stores(g, &entries, probe)
            } else {
                BTreeMap::new()
            };
        Ok(Self {
            slots,
            non_local,
            releases,
            ranged,
        })
    }

    pub(super) fn external_repeat(&self, loc: &cfg::Located) -> bool {
        loc.instruction.repeat_width() == Some(2) && self.non_local.contains(&loc.rva)
    }

    pub(super) fn slot(&self, pc: u32) -> Option<u32> {
        u32::try_from(*self.slots.get(&pc)?).ok()
    }

    pub(super) fn transparent(
        &self,
        loc: &cfg::Located,
        pending: &Saves,
        occupied: &BTreeSet<u32>,
        size: u64,
    ) -> bool {
        let i = &loc.instruction;
        if no_write(i) || matches!(i.mnemonic, "cdq" | "cqo" | "cwd" | "cwde" | "cdqe" | "cbw") {
            return true;
        }
        // Implicit multiply/divide writes only the volatile accumulator
        // pair and flags. Memory operands here are sources, never saves.
        if matches!(i.mnemonic, "mul" | "div" | "idiv" | "imul") && i.operands.len() == 1 {
            return true;
        }
        if !single_dest(i) {
            return false;
        }
        match i.operands.first() {
            Some(&dst @ Register { name, .. }) => {
                let id = reg_num(dst).or_else(|| {
                    name.strip_prefix("xmm")
                        .or_else(|| name.strip_prefix("ymm"))?
                        .parse::<u8>()
                        .ok()
                        .filter(|&n| n < 16)
                        .map(|n| 16 + n)
                });
                id.is_some_and(|id| {
                    id != 4 && pending.get(&id).is_none_or(|&(_, at)| at <= loc.rva)
                })
            }
            Some(Memory {
                base: Some("rip"),
                index: None,
                segment: None,
                ..
            }) => true,
            Some(Memory { bits, .. }) if *bits > 0 && bits.is_multiple_of(8) => {
                if let Some((lo, hi)) = self
                    .slot(loc.rva)
                    .map(|s| (s, s))
                    .or_else(|| self.ranged.get(&loc.rva).copied())
                {
                    let start = u64::from(lo);
                    let end = u64::from(hi) + u64::from(*bits / 8);
                    return (end <= size || (start >= size + 8 && end <= size + 40))
                        && occupied
                            .iter()
                            .all(|&s| end <= u64::from(s) || start >= u64::from(s) + 8);
                }
                self.non_local.contains(&loc.rva)
                    && occupied.iter().all(|&s| {
                        let s = u64::from(s);
                        s + 8 <= size || (s >= size + 8 && s + 8 <= size + 40)
                    })
            }
            _ => false,
        }
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_joined_provenance.rs"]
mod tests;
