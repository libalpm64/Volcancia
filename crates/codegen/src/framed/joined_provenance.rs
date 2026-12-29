//! Stack offsets are relative to the completed primary frame. A block
//! keeps a register fact only while every incoming path agrees.
use super::*;
use Operand::*;
use std::collections::VecDeque;

#[derive(Clone, Copy, PartialEq, Eq)]
struct State([Option<i64>; 16]);

// A checked entry guard can branch directly to the RET after a normal
// release. V2 must describe the entire POP suffix and shared RET.
// V1 has no epilogue records. Both paths still require the exact
// incoming edges, the tracked R11 value and the unwind-ordered POPs.
fn shared_epilogue_ret<'g>(
    g: &'g cfg::Graph,
    index: usize,
    release: &cfg::Located,
    frame: &UnwindInfo,
) -> Option<&'g cfg::Located> {
    let block = g.blocks.get(index)?;
    let [edge] = block.edges.as_slice() else {
        return None;
    };
    let leaf = block.end_rva;
    let end = leaf.checked_add(1)?;
    let start = release
        .rva
        .checked_add(u32::from(release.instruction.len))?;
    match frame.version {
        1 if frame.frame_register.is_none()
            && frame.chain.is_none()
            && frame.epilogues.is_empty()
            && start < leaf => {}
        2 if frame
            .epilogues
            .iter()
            .any(|e| e.begin_rva == start && start.checked_add(u32::from(e.size)) == Some(end)) => {
        }
        _ => return None,
    }
    if edge.kind != cfg::EdgeKind::Fallthrough
        || edge.resolution != cfg::Resolution::Block
        || edge.target_rva != Some(i64::from(leaf))
        || edge.from_rva != block.instructions.last()?.rva
        || super::super::frame::EntrySplit::prove(g, frame)?.leaf != leaf
        || g.edges()
            .filter(|e| e.target_rva == Some(i64::from(leaf)))
            .count()
            != 2
    {
        return None;
    }
    let ret = g.blocks.get(index + 1)?.instructions.first()?;
    (ret.rva == leaf).then_some(ret)
}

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
    fn release(
        &self,
        frame: &UnwindInfo,
        suffix: &[cfg::Located],
        shared: Option<&cfg::Located>,
    ) -> Result<i64> {
        let (ret, pops) = match shared {
            Some(ret) => (ret, suffix),
            None => suffix.split_last().context("missing joined return")?,
        };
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
            Flow::Next
                if i.mnemonic == "rdtsc"
                    || matches!(i.mnemonic, "mul" | "imul" | "div" | "idiv") =>
            {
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
    i.mnemonic == "write_cr8"
        || i.is_prefetch()
        || matches!(
            i.mnemonic,
            "lfence"
                | "mfence"
                | "sfence"
                | "pause"
                | "nop"
                | "cmp"
                | "test"
                | "bt"
                | "ucomiss"
                | "ucomisd"
                | "comiss"
                | "comisd"
                | "ptest"
        )
}

// Explicit single destinations only. Partial writes invalidate the full
// register. Implicit multi-output forms must not enter this class.
fn single_dest(i: &Decoded) -> bool {
    i.repeat_width().is_none()
        && ((i.mnemonic == "read_cr8" || ops::integer(i.mnemonic)
            || matches!(
                i.mnemonic,
                "blendps" | "blendpd" | "pblendw" | "psrldq"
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
    // A table fill must have a non-frame destination and value on every
    // path. Bind the full repeat count to an immediately preceding ECX
    // definition in the same block, so no edge can bypass the bound.
    fn external_qword_fill(&self, prefix: &[cfg::Located], i: &Decoded) -> bool {
        let [.., dst, count] = prefix else {
            return false;
        };
        let dst = &dst.instruction;
        let count = &count.instruction;
        i.mnemonic == "stosq"
            && i.repeat_width() == Some(8)
            && self.has(0)
            && self.has(7)
            && dst.mnemonic == "lea"
            && dst.modifier.is_none()
            && matches!(
                dst.operands.as_slice(),
                [
                    Register {
                        name: "rdi",
                        bits: 64
                    },
                    base_mem!(_, _, _)
                ]
            )
            && count.mnemonic == "mov"
            && count.modifier.is_none()
            && matches!(count.operands.as_slice(),
                [Register {name:"ecx",bits:32},Immediate {raw,encoded_bits:32,..}]
                if *raw > 0 && *raw <= i32::MAX as u64 / 8)
    }
    // The four byte-checked stack probes preserve the integer arguments
    // and allocation size. They only touch the stack being allocated.
    // Keep existing facts (including unknowns) without manufacturing an
    // escape. Other calls still take the ordinary Win64 path below.
    fn visit(&mut self, loc: &cfg::Located, probe: Option<allocate::Probe>) {
        if loc.instruction.flow == Flow::Call && probe.is_some_and(|p| p.call == loc.rva) {
            self.set(10, false);
            self.set(11, false);
        } else {
            self.step(&loc.instruction);
        }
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
            // Accumulator sign extension depends on the accumulator.
            // CWD writes only DX, retaining the upper bits of RDX.
            Flow::Next if matches!(i.mnemonic, "cbw" | "cwde" | "cdqe") => {}
            Flow::Next if matches!(i.mnemonic, "cwd" | "cdq" | "cqo") => {
                self.set(2, self.has(0) && (i.mnemonic != "cwd" || self.has(2)));
            }
            // The memory word selected by a bit index need not be the
            // nominal one. Keep the escape barrier without discarding
            // facts about GPRs that the instruction cannot write.
            Flow::Next
                if matches!(i.mnemonic, "bts" | "btr" | "btc")
                    && matches!(i.operands.first(), Some(Memory { .. })) =>
            {
                self.escaped = true;
            }
            Flow::Next if matches!(i.mnemonic, "cmpxchg" | "xchg" | "xadd") => {
                // Either outcome of CMPXCHG may occur. The explicit
                // source is read-only, while the accumulator can change.
                let compare = i.mnemonic == "cmpxchg";
                if compare {
                    self.set(0, false);
                }
                for &op in i.operands.iter().take(if compare { 1 } else { 2 }) {
                    if let Some(r) = reg_num(op) {
                        self.set(r, false);
                    } else {
                        self.escaped = true;
                    }
                }
            }
            Flow::Next
                if i.reads_processor_pair()
                    || (matches!(i.mnemonic, "mul" | "imul" | "div" | "idiv")
                        && i.operands.len() == 1) =>
            {
                self.set(0, false);
                self.set(2, false);
            }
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
                                ("read_cr8", [_]) => true,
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
                                // A baseless SIB still reads its index. Propagate its origin
                                // through scaling without creating an exact frame slot.
                                (
                                    "lea",
                                    [
                                        _,
                                        Memory {
                                            base: None,
                                            index: Some(index),
                                            address_bits: 64,
                                            segment: None,
                                            ..
                                        },
                                    ],
                                ) => {
                                    integer_view(index, 64).is_some_and(|(r, _)| self.has(r as u8))
                                }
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
                                // Three-operand IMUL overwrites the destination. The
                                // two-operand form still depends on its previous value.
                                ("imul", [_, src, Immediate { .. }]) => match src {
                                    Register { .. } => reg_num(*src).is_some_and(|s| self.has(s)),
                                    Memory { .. } => !self.escaped,
                                    _ => false,
                                },
                                ("xor" | "sub", [a, b]) if a == b => true,
                                _ if i.mnemonic.starts_with("set") => true,
                                _ => {
                                    self.has(d)
                                        && i.operands.iter().skip(1).all(|&op| match op {
                                            Register { .. } => {
                                                reg_num(op).is_some_and(|s| self.has(s))
                                            }
                                            // The D0/D1 shift and rotate count is implicit.
                                            Immediate { .. } | Constant { value: 1 } => true,
                                            Memory {
                                                base: Some("rip"), ..
                                            } => true,
                                            Memory { .. } => !self.escaped,
                                            _ => false,
                                        })
                                }
                            };
                            // A byte or word write still depends on the
                            // previous high bits, even for MOV and SETcc.
                            let full = matches!(dst, Register { bits: 32 | 64, .. });
                            self.set(d, ok && (full || self.has(d)));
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

// The import supplies only a normal-return contract. No heap bytes are
// read or inferred, and the escape state of the caller stays unchanged.
fn heap_alloc_call(a: &Analyzer<'_>, i: &cfg::Located) -> Option<()> {
    let [base_mem!("rip", d, 64)] = i.instruction.operands.as_slice() else {
        return None;
    };
    if i.instruction.flow != Flow::Call
        || i.instruction.modifier.is_some()
        || i.instruction.len != 6
    {
        return None;
    }
    let slot = i.rva.checked_add(6)?.checked_add_signed(*d)?;
    let (dll, sym) = a.imports().get(&slot)?.split_once('!')?;
    (dll.eq_ignore_ascii_case("kernel32.dll") && sym == "HeapAlloc").then_some(())
}

// Walk backwards from every return of a small, closed wrapper. Stop each
// path at an exact HeapAlloc import or a full EAX clear. A path reaching
// entry, a second unknown call or even a partial write to RAX fails.
fn heap_or_null(a: &Analyzer<'_>, pc: u32) -> Option<()> {
    let t = a.forwarding_end(pc).ok()?;
    let rec = a.map().lookup(t)?;
    let unwind = rec.unwind.as_ref()?;
    if unwind.chain.is_some() || unwind.handler_rva.is_some() {
        return None;
    }
    if rec.range.begin_rva != t || rec.range.end_rva.checked_sub(t)? > 512 {
        return None;
    }
    let g = a.at(t).ok()?;
    if g.range.begin_rva != t
        || g.range.end_rva != rec.range.end_rva
        || !g.issues.is_empty()
        || !g.unvisited.is_empty()
        || g.exception.is_some()
        || g.blocks.len() > 32
    {
        return None;
    }
    let mut work = vec![];
    for (j, b) in g.blocks.iter().enumerate() {
        let last = &b.instructions.last()?.instruction;
        if last.flow == Flow::Return {
            if last.mnemonic != "ret" || !last.operands.is_empty() || !b.edges.is_empty() {
                return None;
            }
            work.push(j);
        } else if !b.edges.iter().any(|e| e.kind != cfg::EdgeKind::Call) {
            return None;
        }
        if b.edges
            .iter()
            .any(|e| e.kind != cfg::EdgeKind::Call && e.resolution != cfg::Resolution::Block)
        {
            return None;
        }
    }
    if work.is_empty() {
        return None;
    }
    let mut allocation = false;
    let mut seen = BTreeSet::new();
    'next: while let Some(j) = work.pop() {
        if !seen.insert(j) {
            continue;
        }
        let b = &g.blocks[j];
        for loc in b.instructions.iter().rev() {
            let i = &loc.instruction;
            if i.modifier.is_some() {
                return None;
            }
            if i.flow == Flow::Call {
                heap_alloc_call(a, loc)?;
                allocation = true;
                continue 'next;
            }
            if matches!(i.flow, Flow::Conditional | Flow::Jump | Flow::Return) {
                continue;
            }
            match (i.mnemonic, i.operands.as_slice()) {
                (
                    "xor",
                    [
                        op @ Register {
                            name: "eax",
                            bits: 32,
                        },
                        other,
                    ],
                ) if op == other => continue 'next,
                ("test" | "cmp", _)
                | (
                    "add",
                    [
                        Register {
                            name: "rsp",
                            bits: 64,
                        },
                        Immediate { .. },
                    ],
                ) => (),
                ("pop", [r @ Register { bits: 64, .. }])
                    if reg_num(*r).is_some_and(nonvolatile) =>
                {
                    ()
                }
                _ => return None,
            }
        }
        if j == 0 {
            return None;
        }
        let mut found = false;
        for (k, from) in g.blocks.iter().enumerate() {
            if from.edges.iter().any(|e| {
                e.kind != cfg::EdgeKind::Call && e.target_rva == Some(i64::from(b.begin_rva))
            }) {
                work.push(k);
                found = true;
            }
        }
        if !found {
            return None;
        }
    }
    allocation.then_some(())
}

impl Origins {
    pub(super) fn compute(
        g: &cfg::Graph,
        frame: &UnwindInfo,
        probe: Option<allocate::Probe>,
        resumes: &BTreeSet<u32>,
        catches: &BTreeSet<u32>,
    ) -> Result<Self> {
        Self::with_image(g, frame, probe, resumes, catches, None)
    }
    pub(super) fn with_image(
        g: &cfg::Graph,
        frame: &UnwindInfo,
        probe: Option<allocate::Probe>,
        resumes: &BTreeSet<u32>,
        catches: &BTreeSet<u32>,
        image: Option<&Analyzer<'_>>,
    ) -> Result<Self> {
        let mut heap = BTreeMap::new();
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
                // Check the input before updating either state. A later
                // predecessor can invalidate an earlier non-frame origin.
                if matches!(loc.instruction.mnemonic, "read_cr8" | "write_cr8") {
                    let [op] = loc.instruction.operands.as_slice() else {
                        bail!("invalid split CR8 transfer")
                    };
                    let r = reg_num(*op).context("invalid split CR8 register")?;
                    ensure!(
                        r != 4 && frame.frame_register != Some(r),
                        "frame base in split CR8 transfer"
                    );
                    if loc.instruction.mnemonic == "write_cr8" {
                        ensure!(
                            nl.has(r) && state.0[usize::from(r)].is_none(),
                            "stack origin in split CR8 write"
                        );
                    }
                }
                let external = match loc.instruction.operands.first() {
                    Some(&op @ Memory { .. }) => Some(nl.is_non_local_mem(op)),
                    _ if loc.instruction.repeat_width() == Some(2) => {
                        Some(nl.external_word_store(&loc.instruction))
                    }
                    _ if loc.instruction.repeat_width() == Some(8) => {
                        Some(nl.external_qword_fill(&b.instructions[..pos], &loc.instruction))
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
                    let shared = if catches.is_empty() && resumes.is_empty() {
                        shared_epilogue_ret(g, index, loc, frame)
                    } else {
                        None
                    };
                    let delta = state.release(frame, &b.instructions[pos + 1..], shared)?;
                    releases.insert(b.begin_rva, (loc.rva, delta));
                }
                state.step(loc, probe, releases.get(&b.begin_rva).copied())?;
                nl.visit(loc, probe);
                // This extra fact applies only to the return register. Retain
                // normal call clobbers and the conservative escape barrier.
                if loc.instruction.flow == Flow::Call
                    && !nl.has(0)
                    && let Some(a) = image
                    && let Some(t) = loc
                        .instruction
                        .direct_target()
                        .and_then(|x| u32::try_from(x).ok())
                    && *heap
                        .entry(t)
                        .or_insert_with(|| heap_or_null(a, t).is_some())
                {
                    nl.set(0, true);
                }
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
        matches!(loc.instruction.repeat_width(), Some(2 | 8)) && self.non_local.contains(&loc.rva)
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
        if no_write(i)
            || i.mnemonic == "rdtsc"
            || matches!(i.mnemonic, "cdq" | "cqo" | "cwd" | "cwde" | "cdqe" | "cbw")
        {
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
