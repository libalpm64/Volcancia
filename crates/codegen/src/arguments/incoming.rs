//! Discharge incoming argument obligations through validated sibling jumps.
use super::*;
use volcanica_core::unwind::RuntimeFunction;

fn replayed_branch(edge: &cfg::Edge, pc: u32, kind: EdgeKind, target: u32) -> bool {
    kind != EdgeKind::Call
        && edge.kind == kind
        && edge.from_rva == pc
        && edge.resolution == Resolution::Block
        && edge.target_rva == Some(i64::from(target))
}

fn direct_sites_match(
    calls: &BTreeSet<(u32, Option<i64>)>,
    owner: u32,
    callee: u32,
    indexed: &[Site],
) -> bool {
    reconcile_direct_sites(calls, owner, callee, indexed).is_some_and(|extra| extra.is_empty())
}

// Replaying a proven switch can expose more direct calls in the
// same child. Preserve every indexed edge and reject register bindings.
// The caller must prove every new site's writes before publishing it.
fn reconcile_direct_sites(
    calls: &BTreeSet<(u32, Option<i64>)>,
    owner: u32,
    callee: u32,
    indexed: &[Site],
) -> Option<BTreeSet<u32>> {
    let mut actual: BTreeSet<_> = calls
        .iter()
        .filter_map(|&(pc, target)| (target == Some(i64::from(callee))).then_some(pc))
        .collect();
    let mut found = false;
    for site in indexed.iter().filter(|s| s.owner == owner) {
        if site.definition.is_some() || !actual.remove(&site.pc) {
            return None;
        }
        found = true;
    }
    found.then_some(actual)
}

// Match the pushes, allocation, RBP setup and saves at the recorded PCs.
// The caller and the dynamic-region proofs share only this entry check.
pub(in crate::framed) fn rbp_setup(
    code: &[cfg::Located],
    owner: u32,
    u: &UnwindInfo,
    c: cfg::CookieHandler,
) -> Option<Frame> {
    let n = u
        .codes
        .iter()
        .take_while(|op| matches!(op.op, Operation::Save { .. }))
        .count();
    let count = u.codes.len().checked_sub(n)?;
    let mut frame = Frame::decode(code.iter().map(|l| &l.instruction), count).ok()?;
    if !matches!(frame.prologue.last()?.op, Operation::SetFrame)
        || frame.allocation == 0
        || frame.frame_offset == 0
        || frame.frame_offset as u32 > frame.allocation
        || u.handler_rva != Some(c.handler_rva)
    {
        return None;
    }
    let mut end = frame.prologue.last()?.end_offset;
    let mut occupied = BTreeSet::new();
    let mut regs = BTreeSet::new();
    let after = owner.checked_add(end.into())?;
    let mut body = code.get(code.partition_point(|l| l.rva < after)..)?;
    for _ in 0..n {
        let (loc, rest) = body.split_first()?;
        let i = &loc.instruction;
        let [
            base_mem!(base, disp, 64),
            src @ Operand::Register { bits: 64, .. },
        ] = i.operands.as_slice()
        else {
            return None;
        };
        let register = reg_num(*src)?;
        let offset = u32::try_from(frame.allocated_base(base)?.checked_add(*disp)?).ok()?;
        let slot = offset.checked_sub(u32::try_from(frame.size()).ok()?)?;
        if loc.rva != owner.checked_add(end.into())?
            || i.mnemonic != "mov"
            || i.modifier.is_some()
            || !nonvolatile(register)
            || frame.saved.contains(&register)
            || !regs.insert(register)
            || !matches!(slot, 8 | 16 | 24 | 32)
            || !occupied.insert(slot)
        {
            return None;
        }
        end = end.checked_add(i.len)?;
        frame.prologue.push(Code {
            end_offset: end,
            op: Operation::Save { register, offset },
        });
        body = rest;
    }
    let mut physical = u.clone();
    physical.prologue_size = end;
    frame.check_record(&physical, u.handler_rva).ok()?;
    if !frame.cookie_slot_available(c.slot)
        || joined::rbp_caller_store(body, owner.checked_add(end.into())?, &frame, c).ok()?
            != owner.checked_add(u.prologue_size.into())?
    {
        return None;
    }
    Some(frame)
}

// A compiler-generated alloca rounds a guarded unsigned size up to
// a multiple of 16. The guard makes the overflow arm unreachable. Every
// live adjustment moves RSP down by the rounded size. The checked probe
// preserves RAX. The old RBP-relative slots cannot prove outgoing writes.
fn bounded_adjustments(a: &Analyzer<'_>, g: &cfg::Graph, start: u32) -> Option<BTreeSet<u32>> {
    verify_adjustments(a, g, start, false)
}

// The dynamic buffer starts above the outgoing call area. A zero adjustment
// would let the marker overlap the fixed frame, so the checked subtraction
// also needs the compiler's preceding no-wrap guard on the very same input.
pub(in crate::framed) fn positive_adjustments(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    start: u32,
) -> Option<BTreeSet<u32>> {
    verify_adjustments(a, g, start, true)
}

// Only the fallthrough of JE may enter the unsigned size comparison.
// Either AND directly produced the compared word, or TEST checked that
// the same add-16 calculation as the following mask did not wrap.
fn positive_predecessor(g: &cfg::Graph, lo: u32, end: u32, raw: &[u8]) -> Option<(u32, u32)> {
    use Operand::*;
    let block = &g.blocks[g
        .blocks
        .partition_point(|b| b.begin_rva <= lo)
        .checked_sub(1)?];
    let first = block.begin_rva;
    let pos = g.blocks.binary_search_by_key(&first, |b| b.end_rva).ok()?;
    let (branch, prior) = g.blocks[pos].instructions.split_last()?;
    if branch.instruction.mnemonic != "je"
        || branch.instruction.modifier.is_some()
        || branch.instruction.direct_target()? < i64::from(end)
    {
        return None;
    }
    let last = &prior.last()?.instruction;
    if last.modifier.is_some() {
        return None;
    }
    if raw.len() <= 40 {
        let reg = match raw.get(..3)? {
            [0x48, 0x3d, _] => "rax",
            [0x48, 0x81, 0xfa] => "rdx",
            [0x48, 0x81, 0xf9] | [0x48 | 0x49, 0x3b, 0xc8 | 0xca] => "rcx",
            _ => return None,
        };
        if first != lo {
            let prep = &block.instructions.first()?.instruction;
            if prep.mnemonic != "mov"
                || prep.modifier.is_some()
                || first.checked_add(prep.len.into())? != lo
                || !matches!(prep.operands.as_slice(),[Register{name,bits:64},Immediate{encoded_bits:64,..}] if *name!=reg)
            {
                return None;
            }
        }
        if last.mnemonic != "and"
            || !matches!(last.operands.as_slice(),[Register{name,bits:64}, Register{bits:64,..}] if *name==reg)
        {
            return None;
        }
    } else {
        if first != lo {
            return None;
        }
        let [.., lea, cmp, sbb, test] = prior else {
            return None;
        };
        let (base, sum, mask) = match raw.get(..4)? {
            [0x48, 0x8d, 0x4a, 16] => ("rdx", "rcx", "rax"),
            [0x48, 0x8d, 0x4f, 16] => ("rdi", "rcx", "rax"),
            [0x49, 0x8d, 0x48, 16] => ("r8", "rdx", "rcx"),
            _ => return None,
        };
        let reg = |name| Register { name, bits: 64 };
        if [lea, cmp, sbb, test]
            .iter()
            .any(|l| l.instruction.modifier.is_some())
            || lea.instruction.mnemonic != "lea"
            || !matches!(lea.instruction.operands.as_slice(),
                [dst,base_mem!(src,16,0)] if *dst==reg(sum) && *src==base)
            || cmp.instruction.mnemonic != "cmp"
            || cmp.instruction.operands != [reg(base), reg(sum)]
            || sbb.instruction.mnemonic != "sbb"
            || sbb.instruction.operands != [reg(mask), reg(mask)]
            || test.instruction.mnemonic != "test"
            || test.instruction.operands != [reg(sum), reg(mask)]
        {
            return None;
        }
    }
    Some((first, branch.rva))
}
fn verify_adjustments(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    start: u32,
    positive: bool,
) -> Option<BTreeSet<u32>> {
    let mut guards = BTreeMap::new();
    let mut spans = BTreeMap::new();
    let mut budget = cfg::MAX_INSTRUCTIONS;
    for l in g.instructions().filter(|l| l.rva >= start) {
        let at = l.rva;
        if l.instruction.mnemonic != "sub"
            || !matches!(
                l.instruction.operands.as_slice(),
                [
                    Operand::Register {
                        name: "rsp",
                        bits: 64
                    },
                    Operand::Register {
                        name: source,
                        bits: 64
                    }
                ] if *source=="rax" || positive && *source=="rcx"
            )
        {
            continue;
        }
        let end = at.checked_add(3)?;
        let (lo, shape) = [30, 32, 33, 37, 55, 59, 62].into_iter().find_map(|len| {
            let lo = at.checked_sub(len)?;
            if lo < start {
                return None;
            }
            let raw = a.code_bytes(lo, end).ok()?;
            let shape = if positive {
                let parsed = parse_adjustment(raw, lo, true)?;
                let (first, branch) = positive_predecessor(g, lo, end, raw)?;
                guards.insert(first, branch);
                parsed
            } else {
                adjustment_shape(raw, lo)?
            };
            Some((lo, shape))
        })?;
        if spans.last_key_value().is_some_and(|(&last, _)| last >= lo) {
            return None;
        }
        if let Some(reg) = shape.limit_reg {
            reaching_limit(g, start, lo, reg, &mut budget)?;
        }
        checked_probe_body(a, shape.probe).ok()?;
        spans.insert(at, (lo, shape));
    }
    if spans.is_empty() {
        return None;
    }
    // Require every subtraction to be certified. Walk the ordered stream
    // once so that a caller with many probes cannot cause quadratic scans.
    let mut code = g.instructions().peekable();
    for (&at, (lo, shape)) in &spans {
        while code.next_if(|l| l.rva < *lo).is_some() {}
        for &offset in shape.offsets {
            if code.next()?.rva != lo.checked_add(offset)? {
                return None;
            }
        }
        if shape.offsets.last().copied()? != at - lo {
            return None;
        }
    }
    for e in g.edges() {
        let Some(dest) = e.target_rva.and_then(|t| u32::try_from(t).ok()) else {
            continue;
        };
        // A back edge across any subtraction could accumulate allocations.
        // Disjoint spans make the next subtraction the only possible owner.
        if let Some((&at, (lo, shape))) = spans.range(dest..).next() {
            if e.resolution == Resolution::Block && e.from_rva >= at {
                return None;
            }
            if let Some(branch) = guards.get(&dest)
                && !(*branch == e.from_rva
                    && e.kind == EdgeKind::Fallthrough
                    && e.resolution == Resolution::Block)
            {
                return None;
            }
            if *lo < dest
                && !(e.resolution == Resolution::Block
                    && shape.permits(e.from_rva.checked_sub(*lo)?, dest - *lo, e.kind))
            {
                return None;
            }
        }
    }
    Some(spans.into_keys().collect())
}

// Follow a single chain of earlier blocks to a zero-extending MOV.
// Reject joins, calls, partial writes and any unclassified operation.
// Charge both the lookback and predecessor search to the caller budget.
fn reaching_limit(
    g: &cfg::Graph,
    start: u32,
    mut before: u32,
    reg: usize,
    budget: &mut usize,
) -> Option<()> {
    loop {
        let n = g
            .blocks
            .partition_point(|b| b.begin_rva <= before)
            .checked_sub(1)?;
        let b = &g.blocks[n];
        if before >= b.end_rva || before <= start {
            return None;
        }
        let end = b.instructions.partition_point(|l| l.rva < before);
        for l in b.instructions[..end].iter().rev() {
            *budget = budget.checked_sub(1)?;
            let i = &l.instruction;
            if l.rva < start || i.modifier.is_some() || i.flow != Flow::Next {
                return None;
            }
            if matches!(i.mnemonic, "test" | "cmp") {
                continue;
            }
            let [Operand::Register { name, bits }, src] = i.operands.as_slice() else {
                return None;
            };
            let dst = integer_view(name, *bits)?.0;
            if dst == reg {
                return (i.mnemonic=="mov" && *bits==32 && matches!(src,Operand::Immediate{raw,encoded_bits:32,..} if *raw<=i32::MAX as u64-15)).then_some(());
            }
            if *bits != 64 || !matches!(i.mnemonic, "mov" | "lea" | "sbb" | "add" | "and") {
                return None;
            }
        }
        if b.begin_rva <= start {
            return None;
        }
        let mut pred = None;
        for edge in g.edges() {
            *budget = budget.checked_sub(1)?;
            if edge.target_rva != Some(i64::from(b.begin_rva)) {
                continue;
            }
            if edge.resolution != Resolution::Block
                || !matches!(edge.kind, EdgeKind::Fallthrough | EdgeKind::Taken)
                || edge.from_rva >= b.begin_rva
                || pred.replace(edge.from_rva).is_some()
            {
                return None;
            }
        }
        // Skip only the terminating flag branch, which cannot write a GPR.
        before = pred?;
        let previous = g
            .blocks
            .partition_point(|b| b.begin_rva <= before)
            .checked_sub(1)?;
        let last = g.blocks[previous].instructions.last()?;
        if last.rva != before || !matches!(last.instruction.mnemonic, "je" | "jne") {
            return None;
        }
    }
}

struct AdjustmentShape {
    limit_reg: Option<usize>,
    probe: u32,
    offsets: &'static [u32],
    guard: u32,
    round: u32,
    mask: u32,
}

impl AdjustmentShape {
    fn permits(&self, from: u32, to: u32, kind: EdgeKind) -> bool {
        let guard = self.guard;
        let round = self.round;
        let Some(&sub) = self.offsets.last() else {
            return false;
        };
        match kind {
            EdgeKind::Fallthrough => {
                (from == guard && to == guard + 2)
                    || (from == round && to == round + 2)
                    || (from == round + 2 && to == self.mask)
            }
            EdgeKind::Taken => from == round && to == self.mask,
            EdgeKind::Continuation => from == sub - 5 && to == sub,
            _ => false,
        }
    }
}

fn adjustment_shape(raw: &[u8], lo: u32) -> Option<AdjustmentShape> {
    parse_adjustment(raw, lo, false)
}
fn parse_adjustment(raw: &[u8], lo: u32, positive: bool) -> Option<AdjustmentShape> {
    // Some frames keep the rounded count in RCX and copy it to RAX
    // solely for the probe. Every checked probe preserves both registers.
    if positive && raw.len() == 35 {
        if raw[..2] != [0x48, 0x3d]
            || u32::from_le_bytes(raw[2..6].try_into().ok()?) > i32::MAX as u32 - 15
            || raw[6] != 0x77
            || !(27..128).contains(&raw[7])
            || raw[8..17] != [0x48, 0x8d, 0x48, 15, 0x48, 0x3b, 0xc8, 0x77, 3]
            || !matches!(&raw[17..20], [0x49, 0x8b, 0xc8] | [0x48, 0x8b, 0xca])
            || raw[20..28] != [0x48, 0x83, 0xe1, 0xf0, 0x48, 0x8b, 0xc1, 0xe8]
            || raw[32..] != [0x48, 0x2b, 0xe1]
        {
            return None;
        }
        let disp = i32::from_le_bytes(raw[28..32].try_into().ok()?);
        return Some(AdjustmentShape {
            offsets: &[0, 6, 8, 12, 15, 17, 20, 24, 27, 32],
            guard: 6,
            round: 15,
            mask: 20,
            limit_reg: None,
            probe: lo.checked_add(32)?.checked_add_signed(disp)?,
        });
    }
    if raw.len() == 40 {
        return Some(AdjustmentShape {
            probe: adjustment_sequence(raw, lo)?,
            offsets: &[0, 7, 9, 13, 16, 18, 28, 32, 37],
            guard: 7,
            round: 16,
            mask: 28,
            limit_reg: None,
        });
    }
    // Guard the same size that reaches LEA RAX,[size+15]. For a
    // register threshold the caller must prove its reaching definition.
    let offsets: &[u32] = match raw.len() {
        33 => &[0, 7, 9, 13, 16, 18, 21, 25, 30],
        36 => &[0, 3, 5, 9, 12, 14, 24, 28, 33],
        58 => &[
            0, 4, 7, 10, 13, 19, 23, 25, 28, 31, 34, 38, 41, 43, 46, 50, 55,
        ],
        62 => &[
            0, 4, 7, 10, 13, 16, 20, 22, 25, 28, 31, 35, 38, 40, 50, 54, 59,
        ],
        65 => &[
            0, 4, 7, 10, 13, 19, 23, 25, 28, 31, 34, 38, 41, 43, 53, 57, 62,
        ],
        _ => return None,
    };
    let immediate = |bytes: [u8; 4]| u32::from_le_bytes(bytes) <= i32::MAX as u32 - 15;
    let (guard, reg, limit_reg): (usize, u8, Option<usize>) = match raw.len() {
        33 if raw[..2] == [0x48, 0x81]
            && matches!(raw[2], 0xf9 | 0xfa)
            && immediate(raw[3..7].try_into().ok()?) =>
        {
            (7, raw[2] & 7, None)
        }
        36 if raw[..3] == [0x49, 0x3b, 0xc8] => (3, 1, Some(8)),
        36 if raw[..3] == [0x48, 0x3b, 0xca] => (3, 1, Some(2)),
        58 | 62 | 65 => {
            // The two CMP/SBB/AND triples must use the same input and
            // addend. Both produce zero on wrap. LEA preserves flags.
            let (lea, cmp, base) = match raw[..4] {
                [0x48, 0x8d, 0x4a, 16] => (0x48, 0x48, 2),
                [0x48, 0x8d, 0x4f, 16] if positive => (0x48, 0x48, 7),
                [0x49, 0x8d, 0x48, 16] => (0x49, 0x4c, 0),
                _ => return None,
            };
            if raw[4..13]
                != [
                    cmp,
                    0x3b,
                    0xc1 + (base << 3),
                    0x48,
                    0x1b,
                    0xc0,
                    0x48,
                    0x23,
                    0xc1,
                ]
            {
                return None;
            }
            let (guard, limit) = if raw.len() == 62 {
                if base != 2 || raw[13..16] != [0x49, 0x3b, 0xc0] {
                    return None;
                }
                (20, Some(8))
            } else {
                if raw[13..15] != [0x48, 0x3d] || !immediate(raw[15..19].try_into().ok()?) {
                    return None;
                }
                (23, None)
            };
            if raw[guard - 4..guard] != [lea, 0x8d, 0x40 + base, 16]
                || raw[guard + 2..guard + 11]
                    != [
                        cmp,
                        0x3b,
                        0xc0 + (base << 3),
                        0x48,
                        0x1b,
                        0xc9,
                        0x48,
                        0x23,
                        0xc8,
                    ]
            {
                return None;
            }
            (guard, 1, limit)
        }
        _ => return None,
    };
    let at = raw.len() - 3;
    let round = guard + if guard < 10 { 9 } else { 18 };
    let fallback = &raw[round + 2..at - 9];
    if raw[guard] != 0x77
        || !(at + 3 - (guard + 2)..128).contains(&usize::from(raw[guard + 1]))
        || raw[round - 7..round] != [0x48, 0x8d, 0x40 + reg, 15, 0x48, 0x3b, 0xc0 + reg]
        || raw[round] != 0x77
        || usize::from(raw[round + 1]) != fallback.len()
        || !matches!(
            fallback,
            [0x49, 0x8b, 0xc0] | [0x48, 0x8b, 0xc1] | [0x48, 0xb8, _, _, _, _, _, _, _, _]
        )
        || raw[at - 9..at - 4] != [0x48, 0x83, 0xe0, 0xf0, 0xe8]
        || raw[at..] != [0x48, 0x2b, 0xe0]
    {
        return None;
    }
    let disp = i32::from_le_bytes(raw[at - 4..at].try_into().ok()?);
    Some(AdjustmentShape {
        probe: lo.checked_add(at as u32)?.checked_add_signed(disp)?,
        offsets,
        guard: guard as u32,
        round: round as u32,
        mask: at as u32 - 9,
        limit_reg,
    })
}

fn adjustment_sequence(raw: &[u8], lo: u32) -> Option<u32> {
    // cmp rcx/rdx, limit; ja skip; lea rax,[size+15]; cmp rax,size;
    // ja round; movabs rax,fallback; and rax,-16; call probe; sub rsp,rax.
    if raw.len() != 40 || raw[..2] != [0x48, 0x81] || !matches!(raw[2], 0xf9 | 0xfa) {
        return None;
    }
    let reg = raw[2] & 7;
    let limit = u32::from_le_bytes(raw[3..7].try_into().ok()?);
    if limit > i32::MAX as u32 - 15
        || raw[7] != 0x77
        || raw[8] < 31
        || raw[8] >= 128
        || raw[9..20]
            != [
                0x48,
                0x8d,
                0x40 + reg,
                15,
                0x48,
                0x3b,
                0xc0 + reg,
                0x77,
                10,
                0x48,
                0xb8,
            ]
        || raw[28..33] != [0x48, 0x83, 0xe0, 0xf0, 0xe8]
        || raw[37..] != [0x48, 0x2b, 0xe0]
    {
        return None;
    }
    lo.checked_add(37)?
        .checked_add_signed(i32::from_le_bytes(raw[33..37].try_into().ok()?))
}

struct ReplayedCaller {
    handler: Option<u32>,
    capacity: u32,
    sites: CallStates,
}

// Only the probe continuation may enter the middle of the setup.
// A landing starts with no outgoing bytes or register aliases, even
// if the ordinary predecessor stored a complete argument.
fn replay_handler(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    row: RuntimeFunction,
    pads: BTreeSet<u32>,
    cookie: Option<cfg::CookieHandler>,
) -> Option<ReplayedCaller> {
    let owner = g.range.begin_rva;
    let start = owner.checked_add(u.prologue_size.into())?;
    let handler = u.handler_rva?;
    let probe = if g.blocks.first()?.end_rva < start {
        Some(joined::region_probe(a, g)?)
    } else {
        None
    };
    let continuation = |e: &cfg::Edge| {
        probe.is_some_and(|p| {
            e.kind == EdgeKind::Continuation
                && e.from_rva == p.call
                && e.resolution == Resolution::Block
                && e.target_rva == Some(i64::from(p.subtract))
        })
    };
    if g.origin != cfg::Origin::Runtime
        || !g.issues.is_empty()
        || (!g.unvisited.is_empty() && a.preserved_gap_bytes(g).ok()? != g.unvisited_bytes())
        || g.blocks.first()?.begin_rva != owner
        || start <= owner
        || start >= g.range.end_rva
        || g.blocks.get(usize::from(probe.is_some()))?.end_rva < start
        || (probe.is_none() && pads.is_empty())
        || (probe.is_some() && !g.edges().any(continuation))
        || pads
            .iter()
            .any(|pc| *pc < start || g.blocks.binary_search_by_key(pc, |b| b.begin_rva).is_err())
        || g.edges().any(|e| {
            (e.kind != EdgeKind::Call && e.resolution == Resolution::Indirect)
                || (!continuation(e)
                    && e.target_rva
                        .is_some_and(|t| (i64::from(owner)..i64::from(start)).contains(&t)))
        })
    {
        return None;
    }
    let entries = landings::Entries { handler, pads };
    let (capacity, sites) = if let Some(c) = cookie {
        let frame = joined::checked_cookie_frame(a, g, u, probe, row, c).ok()?;
        let (n, sites) = outgoing_in_frame(g, Some(&entries), frame, start).ok()?;
        (n.min(c.slot), sites)
    } else {
        outgoing_sites(a, g, Some(&entries), false).ok()?
    };
    Some(ReplayedCaller {
        handler: Some(handler),
        capacity,
        sites,
    })
}

impl ReplayedCaller {
    // Newly found calls must satisfy the complete byte mask. Never
    // satisfy them with conditional reads or publish a partial list.
    fn switch_evidence(
        &self,
        owner: u32,
        added: BTreeSet<u32>,
        required: Mask,
    ) -> Option<Vec<CallerEvidence>> {
        let slots = 4 + (Mask::BITS - required.leading_zeros()).div_ceil(8) as u8;
        added
            .into_iter()
            .map(|pc| {
                self.covers_site(pc, slots, required)
                    .then(|| CallerEvidence {
                        target_definition: None,
                        via_stub: None,
                        caller_rva: owner,
                        handler_rva: self.handler,
                        site_rva: pc,
                        allocation: Some(self.capacity),
                        missing: vec![],
                        blocker: None,
                    })
            })
            .collect()
    }

    fn covers_site(&self, pc: u32, slots: u8, mask: Mask) -> bool {
        self.capacity >= 8 * u32::from(slots)
            && matches!(self.sites.get(&pc),Some(Some(written)) if mask & !written == 0)
    }
}

impl StackContract {
    // The ordinary contract continues to fail until each missing byte
    // has an explicit read-equivalence obligation. Only caller capacity
    // and exact writes come from the replay. No signature is inferred.
    fn replay_missing(&self, extent: Mask) -> Option<Mask> {
        if self.blocker != Some("unverified caller frame")
            || extent == 0
            || self.required != ranges(extent)
            || self.minimum_slots != 4 + (Mask::BITS - extent.leading_zeros()).div_ceil(8) as u8
            || !self.tail_callers.is_empty()
            || !self.callers.iter().any(|s| s.caller_rva != self.entry_rva)
        {
            return None;
        }
        let mut missing = 0;
        for site in &self.callers {
            if site.via_stub.is_some()
                || site.target_definition.is_some()
                || site.allocation? < 8 * u32::from(self.minimum_slots)
                || !matches!(site.blocker, None | Some("missing outgoing bytes"))
                || site.blocker.is_some() == site.missing.is_empty()
            {
                return None;
            }
            for span in &site.missing {
                if span.start < 40 || span.end > 136 || span.is_empty() {
                    return None;
                }
                missing |= bytes(span.start as i32 - 40, span.len() as u16);
            }
        }
        // A shared, definitely written input must survive the reduction.
        // Neither capacity alone nor disjoint writes by different callers
        // can establish the argument footprint.
        (missing != 0 && missing != extent && missing & !extent == 0).then_some(missing)
    }

    pub(in crate::framed) fn pair_replayed_reads<'a>(
        &mut self,
        extent: Mask,
        accesses: impl Iterator<Item = &'a Access>,
    ) -> Option<BTreeSet<u32>> {
        let missing = self.replay_missing(extent)?;
        let mut covered = 0;
        let mut sites = BTreeSet::new();
        for op in accesses {
            let touched = bytes(op.entry_offset.saturating_sub(40), op.bytes) & missing;
            if touched == 0 {
                continue;
            }
            if !op.read
                || op.write
                || op.preserves_bytes
                || op.entry_offset < 40
                || op.entry_offset.checked_add(i32::from(op.bytes))? > 136
                || !sites.insert(op.source_rva)
            {
                return None;
            }
            covered |= touched;
        }
        if covered != missing {
            return None;
        }
        self.required = ranges(extent & !covered);
        for site in &mut self.callers {
            site.missing.clear();
            site.blocker = None;
        }
        self.blocker = None;
        Some(sites)
    }
}

fn covers(have: &[std::ops::Range<u32>], need: &[std::ops::Range<u32>]) -> bool {
    !need.is_empty()
        && need
            .iter()
            .all(|r| !r.is_empty() && r.clone().all(|b| have.iter().any(|s| s.contains(&b))))
}

// An entry wrapper without an unwind row may branch before the tail.
// Require a closed forward CFG with exactly one external jump. Only
// explicit volatile operations are allowed, with no stack adjustment,
// stack operands, implicit register writes or indirect stores.
fn frameless_home(g: &cfg::Graph, owner: u32, site: u32, entry: u32) -> bool {
    if g.origin != cfg::Origin::FramelessRegion
        || g.range.begin_rva != owner
        || !g.issues.is_empty()
        || !g.unvisited.is_empty()
        || g.exception.is_some()
    {
        return false;
    }
    let mut exit = false;
    for e in g.edges() {
        if e.from_rva == site {
            if exit
                || e.kind != EdgeKind::Jump
                || e.resolution != Resolution::OtherRange
                || e.target_rva != Some(i64::from(entry))
            {
                return false;
            }
            exit = true;
        } else if e.resolution != Resolution::Block
            || !e.target_rva.is_some_and(|x| x > i64::from(e.from_rva))
        {
            return false;
        }
    }
    exit && g.instructions().all(|l| {
        let i = &l.instruction;
        if i.modifier.is_some() {
            return false;
        }
        if l.rva == site {
            return i.flow == Flow::Jump
                && i.mnemonic == "jmp"
                && i.direct_target() == Some(i64::from(entry));
        }
        if i.flow == Flow::Conditional {
            return matches!(i.mnemonic, "je" | "jne") && i.direct_target().is_some();
        }
        i.flow == Flow::Next
            && matches!(
                i.mnemonic,
                "mov" | "lea" | "test" | "cmp" | "xor" | "and" | "cmove" | "not"
            )
            && i.operands.iter().enumerate().all(|(n, op)| match op {
                Operand::Register {
                    bits: 64,
                    name: "rax" | "rcx" | "rdx" | "r8" | "r9" | "r10" | "r11",
                }
                | Operand::Immediate { .. } => true,
                Operand::Memory {
                    base: Some(base),
                    index: None,
                    segment: None,
                    address_bits: 64,
                    ..
                } => {
                    *base == "rip"
                        || (n == 1
                            && matches!(*base, "rax" | "rcx" | "rdx" | "r8" | "r9" | "r10" | "r11"))
                }
                _ => false,
            })
    })
}

fn volatile_copy(i: &Decoded) -> bool {
    i.flow == Flow::Next
        && i.mnemonic == "mov"
        && i.modifier.is_none()
        && matches!(i.operands.as_slice(), [dst, src] if [dst, src].iter().all(|op|
            matches!(op, Operand::Register { bits: 64, name: "rax" | "rcx" | "rdx" | "r8" | "r9" | "r10" | "r11" })))
}

impl CallerIndex<'_, '_> {
    // A sibling jump inherits the caller's home area only after a complete
    // restore. This witness gives no initialization or stack-argument credit.
    pub(in crate::framed) fn restored_home(&self, entry: u32) -> bool {
        let Some(&[(owner, site)]) = self.transfers.get(&entry).map(Vec::as_slice) else {
            return false;
        };
        let map = self.image.map();
        if owner == entry
            || !(owner == map.headers.entry_rva || map.exports.contains_key(&owner))
            || self.relays.contains_key(&entry)
            || self.sites.contains_key(&entry)
            || self.alternate.contains(&owner)
        {
            return false;
        }
        self.home_wrapper(owner, site, entry).is_some()
    }

    // A private wrapper need not have its own known caller to prove
    // restoration of its entry RSP. Only use this evidence for a home
    // object independently witnessed inside the destination. It proves
    // neither initialization nor the existence of any extra arguments.
    pub(in crate::framed) fn private_home_wrapper(&self, entry: u32) -> bool {
        let Some(&[(owner, site)]) = self.transfers.get(&entry).map(Vec::as_slice) else {
            return false;
        };
        let map = self.image.map();
        owner != entry
            && map.lookup(owner).is_some()
            && !self.address_taken(entry)
            && !self.address_taken(owner)
            && !self.relays.contains_key(&entry)
            && !self.sites.contains_key(&entry)
            && matches!(
                self.contract_for_extent(owner, 0, 0).blocker,
                None | Some("no independent direct caller")
            )
            && self.home_wrapper(owner, site, entry).is_some()
    }

    fn home_wrapper(&self, owner: u32, site: u32, entry: u32) -> Option<()> {
        let map = self.image.map();
        let g = self.image.at(owner).ok()?;
        let Some(row) = map.lookup(owner) else {
            return frameless_home(&g, owner, site, entry).then_some(());
        };
        let [before, after] = g.blocks.as_slice() else {
            return None;
        };
        if row.range.begin_rva != owner
            || g.origin != cfg::Origin::Runtime
            || g.range.begin_rva != owner
            || g.range.end_rva != row.range.end_rva
            || !g.issues.is_empty()
            || !g.unvisited.is_empty()
            || before.begin_rva != owner
            || before.end_rva != after.begin_rva
            || after.end_rva != row.range.end_rva
            || map
                .lookup(row.range.end_rva)
                .and_then(|r| r.unwind.as_ref())
                .is_some_and(|u| u.chain == Some(row.range))
        {
            return None;
        }
        let u = row.unwind.as_ref()?;
        let frame = Frame::checked_prefix(before.instructions.iter(), u, None)
            .or_else(|_| homes::decode(&g, u, None, false))
            .ok()?;
        let (call, setup) = before.instructions.split_last()?;
        let jump = after.instructions.last()?;
        let tail: Vec<_> = after.instructions.iter().map(|l| &l.instruction).collect();
        let prefix = frame.tail_epilogue(&tail).ok()?;
        // POPs and RSP release are checked by tail_epilogue. The
        // remaining saves must each have an exact home restore before it.
        let mut pending: BTreeSet<_> = frame.homes().map(|(r, _)| r).collect();
        let argument_copy = |i: &Decoded, save: bool| {
            i.flow == Flow::Next
                && i.modifier.is_none()
                && i.mnemonic == "mov"
                && matches!(i.operands.as_slice(),
                [d@Operand::Register{bits:64,..},s@Operand::Register{bits:64,..}] if {
                  let (reg,arg)=if save{(d,s)}else{(s,d)};
                  matches!(reg_num(*arg),Some(1|2|8|9)) && reg_num(*reg).is_some_and(|r|frame.saved.contains(&r)||frame.home_slot(r).is_some())
                })
        };
        for l in after.instructions.get(..prefix)? {
            if let Some(r) = frame.home_restore(&l.instruction) {
                if !pending.remove(&r) {
                    return None;
                }
            } else if !volatile_copy(&l.instruction) && !argument_copy(&l.instruction, false) {
                return None;
            }
        }
        let target = u32::try_from(call.instruction.direct_target()?).ok()?;
        if !frame.valid_call_frame()
            || !pending.is_empty()
            || frame.frame_pointer.is_some()
            || frame.xmm_saves().next().is_some()
            || !setup
                .get(frame.body_start(before)..)?
                .iter()
                .all(|l| volatile_copy(&l.instruction) || argument_copy(&l.instruction, true))
            || call.instruction.flow != Flow::Call
            || call.instruction.len != 5
            || target == entry
            || target == owner
            || !before.edges.iter().any(|e| {
                e.kind == EdgeKind::Call
                    && e.from_rva == call.rva
                    && e.target_rva == Some(i64::from(target))
                    && matches!(
                        e.resolution,
                        Resolution::OtherRange | Resolution::InferredEntry
                    )
            })
            || !before
                .edges
                .iter()
                .any(|e| replayed_branch(e, call.rva, EdgeKind::Continuation, after.begin_rva))
            || jump.rva != site
            || jump.instruction.direct_target() != Some(i64::from(entry))
        {
            return None;
        }
        Some(())
    }

    /// A declaration can ground a leaf with no discovered callers. It cannot
    /// override a single contradictory direct site or an unverified jump.
    pub fn compile_with_tail_declarations(
        &self,
        entry: u32,
        widths: &BTreeMap<u32, &[u8]>,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        self.attempt_incoming(entry, widths, None)
    }
    pub(super) fn attempt_incoming(
        &self,
        entry: u32,
        widths: &BTreeMap<u32, &[u8]>,
        index: Option<&RangeCompiler<'_, '_>>,
    ) -> Result<(Option<Independent>, Option<StackContract>)> {
        let compile = |a: &Analyzer<'_>, at, n| {
            independent::compile_indexed(a, at, n, true, true, Evidence::default(), index)
        };
        let (body, mut contract) = self.attempt(entry, compile)?;
        if let Some(c) = &mut contract
            && c.blocker == Some("alternate incoming transfer")
            && let Some(evidence) = self.prove_incoming(c, widths, &mut BTreeSet::new(), &mut 64)
        {
            let compiled = compile(self.image, entry, c.minimum_slots)?;
            c.tail_callers = evidence;
            c.blocker = None;
            return Ok((Some(compiled), contract));
        }
        Ok((body, contract))
    }

    pub(in crate::framed) fn fixed_contract(&self, entry: u32, required: u128) -> StackContract {
        let mut c = self.stack_contract(entry, required);
        if c.blocker == Some("alternate incoming transfer")
            && let Some(evidence) =
                self.prove_incoming(&c, &BTreeMap::new(), &mut BTreeSet::new(), &mut 64)
        {
            c.tail_callers = evidence;
            c.blocker = None;
        }
        c
    }

    pub(in crate::framed) fn fixed_constant_contract(
        &self,
        entry: u32,
        required: u128,
    ) -> StackContract {
        let mut c = self.fixed_contract(entry, required);
        // Some fixed-slot functions never reach structural relocation. Retry
        // direct callers with the same constant-store proof, preserving the
        // full byte extent and every frame and site already in the contract.
        if c.blocker == Some("missing outgoing bytes")
            && c.callers.iter().all(|s| {
                s.caller_rva != entry && s.via_stub.is_none() && s.target_definition.is_none()
            })
        {
            let _ = constant_arguments(self.image, &mut c);
        }
        c
    }

    pub(in crate::framed) fn address_taken(&self, entry: u32) -> bool {
        self.image.is_indirect_entry(entry) || self.materialized.contains(&entry)
    }

    pub(in crate::framed) fn guard_table_only(&self, entry: u32) -> bool {
        !self.materialized.contains(&entry) && self.image.is_guard_table_only(entry)
    }

    // A discovered rel32 thunk can appear both as a relay in the direct
    // caller index and as a jump into the destination. Discharge only that
    // duplicate edge. No unrelated tail, exported relay or unknown hop.
    fn covered_relays(&self, entry: u32) -> bool {
        let map = self.image.map();
        let Some(relays) = self.relays.get(&entry) else {
            return false;
        };
        relays.iter().all(|r| {
            !map.exports.contains_key(r)
                && map.headers.entry_rva != *r
                && !self.alternate.contains(r)
        }) && self.transfers.get(&entry).is_some_and(|edges| {
            !edges.is_empty()
                && edges.iter().all(|&(owner, pc)| {
                    owner == pc
                        && relays.contains(&owner)
                        && self.image.forwarding_end(owner).ok() == Some(entry)
                })
        })
    }

    pub(in crate::framed) fn relocated_contract(
        &self,
        index: &RangeCompiler<'_, '_>,
        entry: u32,
        mask: Mask,
    ) -> StackContract {
        let c = self.fixed_contract(entry, mask);
        match c.blocker {
            Some("alternate incoming transfer") if self.covered_relays(entry) => {}
            Some("unverified caller frame") => {}
            _ => return c,
        }
        if !c.callers.iter().any(|s| s.caller_rva != entry) {
            return c;
        }
        self.replay_frames(index, entry, mask, c, false)
    }

    pub(in crate::framed) fn combined_contract(
        &self,
        index: &RangeCompiler<'_, '_>,
        entry: u32,
        mask: Mask,
    ) -> Option<StackContract> {
        // Start with the full extent. The ordinary relocation pass only
        // retries frames when the first failure is a frame. A missing
        // write in an earlier caller can hide that second obligation.
        let mut c = self.fixed_contract(entry, mask);
        // A single private sibling may be provable by fixed SSA even if
        // compact lowering failed. Require an independently grounded owner
        // before retrying its frame. Only publish the direct caller replay
        // together with the checked, fully restored tail edge.
        if c.blocker == Some("alternate incoming transfer") && !self.relays.contains_key(&entry) {
            let &[(owner, site)] = self.transfers.get(&entry)?.as_slice() else {
                return None;
            };
            if owner == entry
                || self.address_taken(owner)
                || self.address_taken(entry)
                || !matches!(
                    self.contract_for_extent(owner, 0, 0).blocker,
                    None | Some("unverified caller frame")
                )
            {
                return None;
            }
            c = self.replay_frames(index, entry, mask, c, false);
            if c.blocker.is_some()
                || c.callers
                    .iter()
                    .any(|s| s.blocker.is_some() || !s.missing.is_empty())
            {
                return None;
            }
            let body = index.fixed_tail_caller(owner, site, entry)?;
            let caller = body.input_contract?;
            if caller.entry_rva != owner
                || caller.blocker.is_some()
                || !caller.tail_callers.is_empty()
                || !caller
                    .callers
                    .iter()
                    .any(|s| s.caller_rva != entry && s.caller_rva != owner)
                || caller
                    .callers
                    .iter()
                    .any(|s| s.blocker.is_some() || !s.missing.is_empty())
                || !covers(&caller.required, &c.required)
                || !covers(&body.tails.first()?.required, &c.required)
            {
                return None;
            }
            c.tail_callers.push(TailEvidence {
                site_rva: site,
                caller,
                declared_widths: None,
            });
            return Some(c);
        }
        // Retry only the frame-only case the combined pass otherwise
        // declines. Keep the original direct-site inventory and extent.
        if c.blocker == Some("unverified caller frame")
            && c.tail_callers.is_empty()
            && !self.relays.contains_key(&entry)
            && c.callers.iter().all(|s| {
                s.caller_rva != entry
                    && s.target_definition.is_none()
                    && s.via_stub.is_none()
                    && matches!(s.blocker, None | Some("unverified caller frame"))
            })
        {
            let verified = self.replay_frames(index, entry, mask, c, true);
            return verified.blocker.is_none().then_some(verified);
        }
        if !matches!(
            c.blocker,
            Some("missing outgoing bytes" | "unverified caller frame")
        ) || !c.tail_callers.is_empty()
            || !c
                .callers
                .iter()
                .any(|s| s.blocker == Some("missing outgoing bytes"))
        {
            return None;
        }
        if c.callers
            .iter()
            .any(|s| s.blocker == Some("unverified caller frame"))
        {
            c = self.replay_frames(index, entry, mask, c, false);
        }
        // Recompute the first outstanding obligation only on this private
        // copy. Failed or incomplete frame replays cannot supply a mask.
        c.blocker = c.callers.iter().find_map(|s| s.blocker);
        constant_arguments(self.image, &mut c)?;
        Some(c)
    }

    fn replay_frames(
        &self,
        index: &RangeCompiler<'_, '_>,
        entry: u32,
        mask: Mask,
        mut c: StackContract,
        fixed_setup: bool,
    ) -> StackContract {
        // Re-run outgoing dataflow on validated cleanup-only callers. A
        // handler that can resume at a landing pad needs separate evidence.
        let mut frames = BTreeMap::new();
        let mut extra = Vec::new();
        for s in &mut c.callers {
            if s.blocker != Some("unverified caller frame") {
                continue;
            }
            let Some(frame) = frames
                .entry(s.caller_rva)
                .or_insert_with(|| {
                    self.cleanup_sites(s.caller_rva)
                        .or_else(|| self.rbp_cookie_sites(s.caller_rva, entry))
                        .or_else(|| {
                            self.inherited_sites(index, s.caller_rva, entry, mask, &mut extra)
                        })
                        .or_else(|| self.slot_sites(index, s.caller_rva, entry))
                        .or_else(|| self.dispatch_sites(index, s.caller_rva, entry))
                        .or_else(|| self.static_c_sites(index, s.caller_rva, entry))
                        .or_else(|| self.handler_sites(s.caller_rva, entry))
                        .or_else(|| {
                            fixed_setup
                                .then(|| {
                                    self.fixed_setup_sites(s.caller_rva, entry)
                                        .or_else(|| self.probed_sites(s.caller_rva, entry))
                                })
                                .flatten()
                        })
                        .or_else(|| self.delayed_sites(index, s.caller_rva, entry))
                })
                .as_ref()
            else {
                return c;
            };
            if !frame.covers_site(s.site_rva, c.minimum_slots, 0) {
                return c;
            }
            let Some(&Some(written)) = frame.sites.get(&s.site_rva) else {
                return c;
            };
            s.handler_rva = frame.handler;
            s.allocation = Some(frame.capacity);
            s.missing = ranges(mask & !written);
            s.blocker = (!s.missing.is_empty()).then_some("missing outgoing bytes");
        }
        c.callers.extend(extra);
        if c.callers.iter().all(|s| s.blocker.is_none()) {
            c.blocker = None;
        }
        c
    }

    // A branch between unwind rows is also recorded as an incoming
    // reference. Require the identical edge in the depth-checked graph.
    pub(in crate::framed) fn internal_child_entries(
        &self,
        g: &cfg::Graph,
        first: u32,
        end: u32,
        split_pair: Option<(RuntimeFunction, RuntimeFunction)>,
    ) -> bool {
        let span = first..end;
        let map = self.image.map();
        if first >= end
            || first <= g.range.begin_rva
            || end > g.range.end_rva
            || span.contains(&map.headers.entry_rva)
            || map.exports.range(span.clone()).next().is_some()
            || self.sites.range(span.clone()).next().is_some()
            || self.relays.range(span.clone()).next().is_some()
            || self.materialized.range(span.clone()).next().is_some()
        {
            return false;
        }
        let Ok(discovery) = self.image.discovery() else {
            return false;
        };
        let matches = |pc, kind: Option<EdgeKind>, target| {
            let idx = g.blocks.partition_point(|b| b.end_rva <= pc);
            g.blocks.get(idx).is_some_and(|b| {
                b.begin_rva <= pc
                    && b.edges.iter().any(|edge| {
                        let sequential =
                            matches!(edge.kind, EdgeKind::Fallthrough | EdgeKind::Continuation);
                        (!sequential || target == b.end_rva)
                            && replayed_branch(edge, pc, kind.unwrap_or(edge.kind), target)
                    })
            })
        };
        let mut seen = false;
        for (target, sources) in discovery.chained_references(first..end) {
            if sources.is_empty()
                || self.address_taken(target)
                || !sources
                    .iter()
                    .all(|&(pc, kind)| matches(pc, Some(kind), target))
            {
                return false;
            }
            seen = true;
        }
        // Discovery omits RangeEnd edges, but the caller index records
        // them. Allow only the exact fallthrough of the previous member,
        // replayed as a local edge in the complete split graph.
        if !seen
            && let Some((left, right)) = split_pair
            && right.begin_rva == first
            && right.end_rva == end
        {
            let mut incoming = self.transfers.range(span.clone());
            seen = if incoming.next().is_none() {
                self.image.split_fallthrough(g, left, right)
                    || self.image.split_direct_entry(g, right)
            } else {
                self.transfers.range(span.clone()).all(|(&target, sites)| {
                    target == first
                        && matches!(sites.as_slice(), [(owner, pc)]
                        if *owner == left.begin_rva
                            && (left.begin_rva..left.end_rva).contains(pc)
                            && matches(*pc, Some(EdgeKind::Fallthrough), first))
                }) && self.image.split_fallthrough(g, left, right)
            };
        }
        seen && self.transfers.range(span).all(|(&target, sites)| {
            sites.iter().all(|&(owner, pc)| {
                (g.range.begin_rva..g.range.end_rva).contains(&owner) && matches(pc, None, target)
            })
        })
    }

    // Slot decoding may complete a different arm of the caller. Replay
    // all paths, but never use it to add an incoming edge behind the index.
    fn slot_sites(
        &self,
        index: &RangeCompiler<'_, '_>,
        owner: u32,
        callee: u32,
    ) -> Option<ReplayedCaller> {
        let row = self.image.map().lookup(owner)?;
        let u = row.unwind.as_ref()?;
        if row.range.begin_rva != owner
            || u.chain.is_some()
            || u.handler_rva.is_some()
            || (owner..row.range.end_rva).contains(&callee)
            || self.relays.contains_key(&callee)
        {
            return None;
        }
        let old = self.image.at(owner).ok()?;
        if old.issues.is_empty() {
            return None;
        }
        let layout = index.structural_image().slot_layout(owner).ok()?;
        let g = layout.graph();
        if g.range.begin_rva != owner
            || g.range.end_rva != row.range.end_rva
            || g.exception.is_some()
            || !g.unvisited.is_empty()
            || g.edges()
                .any(|e| e.kind != EdgeKind::Call && e.resolution != Resolution::Block)
        {
            return None;
        }
        let calls = |graph: &cfg::Graph| {
            graph
                .edges()
                .filter(|e| e.kind == EdgeKind::Call)
                .map(|e| (e.from_rva, e.target_rva))
                .collect::<BTreeSet<_>>()
        };
        let current = calls(g);
        if current != calls(&old)
            || !direct_sites_match(&current, owner, callee, self.sites.get(&callee)?)
        {
            return None;
        }
        let (capacity, sites) = analyze_outgoing(self.image, g, None, false).ok()?;
        Some(ReplayedCaller {
            handler: None,
            capacity,
            sites,
        })
    }

    // A regular v1 caller can finish its saves after ordinary branches
    // or calls. Its exits can also be in a chained child. In that case
    // require the complete verified chain and its reduced stack capacity.
    fn delayed_sites(
        &self,
        index: &RangeCompiler<'_, '_>,
        owner: u32,
        callee: u32,
    ) -> Option<ReplayedCaller> {
        let caller = self.image.map().lookup(owner)?;
        let row = caller.range;
        let u = caller.unwind.as_ref()?;
        if row.begin_rva != owner
            || self.relays.contains_key(&callee)
            || u.version != 1
            || u.chain.is_some()
            || u.handler_rva.is_some()
            || u.frame_register.is_some()
        {
            return None;
        }
        let alloc = u
            .codes
            .iter()
            .find(|c| matches!(c.op, Operation::Allocate { .. }))?;
        let start = owner.checked_add(alloc.end_offset.into())?;
        let single;
        let chain;
        let child = self.image.map().lookup(row.end_rva).filter(|r| {
            r.unwind
                .as_ref()
                .is_some_and(|next| next.chain == Some(row))
        });
        let (g, limit) = if let Some(child) = child {
            let (layout, limit) = index.chained_caller(child.range).ok()?;
            if layout.has_switch_roots() {
                return None;
            }
            chain = layout;
            (chain.graph(), limit)
        } else {
            if alloc.end_offset >= u.prologue_size {
                return None;
            }
            single = self.image.at(owner).ok()?;
            if single.range.end_rva != row.end_rva {
                return None;
            }
            (&single, u32::MAX)
        };
        if g.origin != cfg::Origin::Runtime
            || g.range.begin_rva != owner
            || (owner..g.range.end_rva).contains(&callee)
            || g.blocks.first()?.begin_rva != owner
            || g.exception.is_some()
            || !g.issues.is_empty()
            || !g.unvisited.is_empty()
            || g.instructions().any(|l| l.instruction.flow == Flow::Trap)
            || g.edges().any(|e| {
                e.kind != EdgeKind::Call
                    && (e.resolution != Resolution::Block
                        || e.target_rva.is_none_or(|pc| pc < i64::from(start)))
            })
        {
            return None;
        }
        // Looking at all rows also rejects extra calls to this callee
        // in a child that would require its own independent witness.
        let calls = g
            .edges()
            .filter(|e| e.kind == EdgeKind::Call)
            .map(|e| (e.from_rva, e.target_rva))
            .collect();
        if !direct_sites_match(&calls, owner, callee, self.sites.get(&callee)?) {
            return None;
        }
        // Validate every delayed save, then replay from the physical SUB
        // so an intervening call consumes any earlier outgoing writes.
        let (frame, start) = if child.is_some() {
            outgoing::chained_setup(g, u, None)?
        } else {
            let frame = homes::split_region(g, u, None).ok()?;
            frame.check_fixed_record(u, None).ok()?;
            (frame, start)
        };
        let (capacity, sites) = outgoing_in_frame(g, None, frame, start).ok()?;
        Some(ReplayedCaller {
            handler: None,
            capacity: capacity.min(limit),
            sites,
        })
    }

    fn inherited_sites(
        &self,
        index: &RangeCompiler<'_, '_>,
        owner: u32,
        callee: u32,
        required: Mask,
        extra: &mut Vec<CallerEvidence>,
    ) -> Option<ReplayedCaller> {
        let caller = self.image.map().lookup(owner)?;
        if caller.range.begin_rva != owner {
            return None;
        }
        let chain;
        let single;
        let mut verified = None;
        let mut v2_layout = None;
        let (g, limit) = if caller.unwind.as_ref()?.chain.is_some() {
            let (layout, limit) = index.chained_caller(caller.range).ok()?;
            chain = layout;
            verified = Some(&chain);
            (chain.graph(), limit)
        } else if caller.unwind.as_ref()?.version == 2 {
            if self
                .image
                .map()
                .lookup(caller.range.end_rva)
                .and_then(|r| r.unwind.as_ref())
                .is_some_and(|next| next.chain == Some(caller.range))
            {
                return None;
            }
            let image = index.structural_image();
            chain = if caller.unwind.as_ref()?.handler_rva.is_some() {
                self.image.region_cookie_handler(caller.range).ok()?;
                let (layout, resumes) = image.chained_layout(&[caller.range]).ok()?;
                if !resumes.is_empty() {
                    return None;
                }
                layout
            } else {
                let layout = image.fixed_layout(owner).ok()?;
                if layout.graph().range.begin_rva != owner
                    || layout.graph().range.end_rva != caller.range.end_rva
                {
                    return None;
                }
                layout
            };
            v2_layout = Some(&chain);
            (chain.graph(), u32::MAX)
        } else {
            self.image.cookie_handler(caller.range).ok()?;
            let (graph, resumes) = self
                .image
                .runtime_graph_with_resumes(&[caller.range])
                .ok()?;
            if !resumes.is_empty() {
                return None;
            }
            single = graph;
            (&single, u32::MAX)
        };
        let root = g.range.begin_rva;
        if (root..g.range.end_rva).contains(&callee)
            || g.origin != cfg::Origin::Runtime
            || !g.issues.is_empty()
        {
            return None;
        }
        let indirect_exit = g
            .edges()
            .any(|e| e.kind != EdgeKind::Call && e.resolution == Resolution::Indirect);
        let expanded = indirect_exit
            || verified.is_some_and(|layout| layout.has_switch_roots())
            || self.image.preserved_gap_bytes(g).is_err();
        // Ordinary gap checking sees inline dispatch data as code. Reuse
        // only a complete chain with every dispatch byte accounted for.
        if expanded {
            self.image
                .preserved_dispatch_bytes(g, verified?.chained_tables().ok()?)
                .ok()?;
        }
        let mut added = BTreeSet::new();
        let mut indexed_calls = || {
            let calls = g
                .edges()
                .filter(|e| {
                    e.kind == EdgeKind::Call && (owner..caller.range.end_rva).contains(&e.from_rva)
                })
                .map(|e| (e.from_rva, e.target_rva))
                .collect();
            let indexed = self.sites.get(&callee)?;
            if self.relays.contains_key(&callee) {
                return None;
            }
            if !verified.is_some_and(|layout| layout.has_switch_roots()) {
                return direct_sites_match(&calls, owner, callee, indexed).then_some(());
            }
            // Reject a newly exposed tail or a call in another row that
            // would need its own independent caller proof.
            if g.edges().any(|e| {
                e.target_rva == Some(i64::from(callee))
                    && (e.kind != EdgeKind::Call
                        || !(owner..caller.range.end_rva).contains(&e.from_rva)
                            && !indexed
                                .iter()
                                .any(|s| s.pc == e.from_rva && s.definition.is_none()))
            }) {
                return None;
            }
            added = reconcile_direct_sites(&calls, owner, callee, indexed)?;
            Some(())
        };

        let primary = self.image.map().lookup(root)?;
        let u = primary.unwind.as_ref()?;
        let mut prefix = u.clone();
        let mut capacity = limit;
        let probe = caller
            .unwind
            .as_ref()?
            .chain
            .and_then(|_| joined::region_probe(self.image, g));
        let mut cookie_frame = None;
        if u.handler_rva.is_some() {
            let cookie = self.image.region_cookie_handler(primary.range).ok()?;
            cookie_frame = Some(
                joined::checked_cookie_frame(self.image, g, u, probe, primary.range, cookie)
                    .ok()?,
            );
            capacity = capacity.min(cookie.slot);
            prefix.prologue_size = u.codes.first()?.end_offset;
        }
        let start = root.checked_add(prefix.prologue_size.into())?;
        let (frame, start) = if let Some(probe) = probe {
            // The helper is a checked part of the prologue. No argument
            // writes can flow through it. Only replay direct child calls
            // that agree exactly with the incoming site index.
            indexed_calls()?;
            // Saves may be delayed past ordinary branches and calls. Verify
            // the entire unwind suffix and replay every instruction after
            // the physical subtraction, including any intervening calls.
            let delayed = if cookie_frame.is_none() && g.blocks.get(1)?.end_rva < start {
                let frame = homes::split_region(g, u, Some(probe)).ok()?;
                frame.check_fixed_record(u, None).ok()?;
                let alloc = u
                    .codes
                    .iter()
                    .find(|op| matches!(op.op, Operation::Allocate { .. }))?;
                let body = root.checked_add(alloc.end_offset.into())?;
                if body > g.blocks.get(1)?.end_rva || body >= start || frame.frame_pointer.is_some()
                {
                    return None;
                }
                Some((frame, body))
            } else {
                None
            };
            let start = delayed.as_ref().map_or(start, |(_, body)| *body);
            if start > primary.range.end_rva
                || probe.subtract >= start
                || g.edges().any(|e| {
                    e.kind != EdgeKind::Call
                        && e.resolution == Resolution::Block
                        && e.target_rva.is_none_or(|to| {
                            to < i64::from(start)
                                && !replayed_branch(
                                    e,
                                    probe.call,
                                    EdgeKind::Continuation,
                                    probe.subtract,
                                )
                        })
                })
            {
                return None;
            }
            let frame = match cookie_frame.or_else(|| delayed.map(|(frame, _)| frame)) {
                Some(frame) => frame,
                None => {
                    let frame = homes::argument_prefix(g, u, Some(probe.bytes))
                        .or_else(|_| homes::decode(g, u, Some(probe), true))
                        .ok()?;
                    frame.check_fixed_record(u, None).ok()?;
                    frame
                }
            };
            (frame, start)
        } else if let Some(layout) = v2_layout {
            (homes::v2_caller(layout, &prefix).ok()?, start)
        } else if let Ok(frame) = homes::linear(g, &prefix, u.handler_rva) {
            if expanded {
                indexed_calls()?;
            }
            (frame, start)
        } else {
            // Only a validated chain has complete cross-row control flow
            // and a limit accounting for every child's nonvolatile saves.
            caller.unwind.as_ref()?.chain?;
            // New predecessors can invalidate register bindings. Check
            // the direct transfers before replaying this child.
            indexed_calls()?;
            outgoing::chained_setup(g, &prefix, u.handler_rva)?
        };
        // verified_chain already proved RSP is restored at each external
        // exit. Reject indexed jumps and other potential local dispatches.
        if indirect_exit {
            for block in &g.blocks {
                if block
                    .edges
                    .iter()
                    .any(|e| e.kind != EdgeKind::Call && e.resolution == Resolution::Indirect)
                {
                    crate::framed::tail::indirect(self.image, g, block, &frame).ok()?;
                }
            }
        }
        let (bytes, sites) = outgoing_in_frame(g, None, frame, start).ok()?;
        let replayed = ReplayedCaller {
            handler: u.handler_rva,
            capacity: bytes.min(capacity),
            sites,
        };
        if !added.is_empty() {
            extra.extend(replayed.switch_evidence(owner, added, required)?);
        }
        Some(replayed)
    }

    fn rbp_cookie_sites(&self, owner: u32, callee: u32) -> Option<ReplayedCaller> {
        let row = self.image.map().lookup(owner)?.range;
        if owner != row.begin_rva || self.relays.contains_key(&callee) {
            return None;
        }
        let (u, c) = self.image.rbp_cookie_caller(row).ok()?;
        let g = self.image.at(owner).ok()?;
        let start = owner.checked_add(u.prologue_size.into())?;
        if g.origin != cfg::Origin::Runtime
            || g.range.begin_rva != owner
            || g.range.end_rva != row.end_rva
            || g.exception.is_some()
            || !g.issues.is_empty()
            || !g.unvisited.is_empty()
            || g.edges().any(|e| {
                (e.kind != EdgeKind::Call && e.resolution == Resolution::Indirect)
                    || e.target_rva
                        .is_some_and(|t| (i64::from(owner)..i64::from(start)).contains(&t))
            })
        {
            return None;
        }
        let calls = g
            .edges()
            .filter(|e| e.kind == EdgeKind::Call)
            .map(|e| (e.from_rva, e.target_rva))
            .collect();
        if !direct_sites_match(&calls, owner, callee, self.sites.get(&callee)?) {
            return None;
        }
        let first = g.blocks.first()?;
        if first.begin_rva != owner || first.end_rva < start {
            return None;
        }
        let frame = rbp_setup(&first.instructions, owner, &u, c)?;
        let adjustment = bounded_adjustments(self.image, &g, start);
        let limit = if adjustment.is_some() {
            u.frame_offset.min(c.slot)
        } else {
            c.slot
        };
        let (capacity, sites) =
            replay_outgoing(&g, None, frame, start, adjustment.as_ref()).ok()?;
        Some(ReplayedCaller {
            handler: Some(c.handler_rva),
            capacity: capacity.min(limit),
            sites,
        })
    }

    fn dispatch_sites(
        &self,
        index: &RangeCompiler<'_, '_>,
        owner: u32,
        callee: u32,
    ) -> Option<ReplayedCaller> {
        let caller = self.image.map().lookup(owner)?;
        let row = caller.range;
        let u = caller.unwind.as_ref()?;
        if u.chain.is_some() || !u.termination_handler || u.handler_rva.is_none() {
            return None;
        }
        if row.begin_rva != owner
            || (owner..row.end_rva).contains(&callee)
            || self.relays.contains_key(&callee)
        {
            return None;
        }
        let (g, proof) = index.structural_image().cleanup_caller_graph(row).ok()?;
        // A newly exposed transfer to the callee would invalidate the caller
        // inventory, even if all originally indexed calls still match.
        if g.edges()
            .any(|e| e.kind != EdgeKind::Call && e.target_rva == Some(i64::from(callee)))
        {
            return None;
        }
        let calls = g
            .edges()
            .filter(|e| e.kind == EdgeKind::Call)
            .map(|e| (e.from_rva, e.target_rva))
            .collect();
        if !direct_sites_match(&calls, owner, callee, self.sites.get(&callee)?) {
            return None;
        }
        let handler = proof.handler_rva;
        let entries = landings::Entries {
            handler,
            pads: BTreeSet::new(),
        };
        let (capacity, sites) = outgoing_sites(self.image, &g, Some(&entries), true).ok()?;
        Some(ReplayedCaller {
            handler: Some(handler),
            capacity: capacity.min(proof.fh3.as_ref().map_or(u32::MAX, |m| m.unwind_slot())),
            sites,
        })
    }

    // A locally linked C personality lacks an import binding. Reuse the
    // structural verifier's checked table, then independently replay the
    // original caller's outgoing bytes. Never infer a write from a handler.
    fn static_c_sites(
        &self,
        index: &RangeCompiler<'_, '_>,
        owner: u32,
        callee: u32,
    ) -> Option<ReplayedCaller> {
        let caller = self.image.map().lookup(owner)?;
        let u = caller.unwind.as_ref()?;
        if caller.range.begin_rva != owner
            || u.chain.is_some()
            || !u.termination_handler
            || (owner..caller.range.end_rva).contains(&callee)
            || self.relays.contains_key(&callee)
        {
            return None;
        }
        let layout = index.structural_image().static_c_layout(owner).ok()?;
        let g = layout.graph();
        if !layout.relocation_tables().ok()?.is_empty()
            || layout.c_cookie().is_some()
            || g.edges().any(|e| {
                e.kind != EdgeKind::Call
                    && (e.resolution == Resolution::Indirect
                        || e.target_rva == Some(i64::from(callee)))
            })
        {
            return None;
        }
        let ssa = layout.lift_exception_ssa().ok()?;
        let table = ssa.table();
        let handler = u.handler_rva?;
        if table.handler_rva != handler
            || table.ranges.is_empty()
            || table.ranges.iter().any(|r| r.landing_offset.is_some())
        {
            return None;
        }
        let calls = g
            .edges()
            .filter(|e| e.kind == EdgeKind::Call)
            .map(|e| (e.from_rva, e.target_rva))
            .collect();
        if !direct_sites_match(&calls, owner, callee, self.sites.get(&callee)?) {
            return None;
        }
        let entries = landings::Entries {
            handler,
            pads: BTreeSet::new(),
        };
        let (capacity, sites) = analyze_outgoing(self.image, g, Some(&entries), false).ok()?;
        Some(ReplayedCaller {
            handler: Some(handler),
            capacity,
            sites,
        })
    }

    // A verified probe splits the prologue. A verified FH4 catch adds
    // independent roots to the body. In either case replay only the original
    // direct sites, with an empty outgoing mask on every exceptional entry.
    fn handler_sites(&self, owner: u32, callee: u32) -> Option<ReplayedCaller> {
        let caller = self.image.map().lookup(owner)?;
        let row = caller.range;
        let u = caller.unwind.as_ref()?;
        if owner != row.begin_rva
            || u.version != 1
            || u.chain.is_some()
            || u.handler_rva.is_none()
            || self.relays.contains_key(&callee)
            || (owner..row.end_rva).contains(&callee)
        {
            return None;
        }
        let (g, resumes, pads, cookie) = if let Ok(c) = self.image.cookie_handler(row) {
            let (g, resumes) = self.image.runtime_graph_with_resumes(&[row]).ok()?;
            (g, resumes, BTreeSet::new(), Some(c))
        } else {
            let (g, resumes, proof) = self.image.relative_eh_graph(row).ok()?;
            if proof.fh3.is_some()
                || proof.scopes.contributions.len() != 1
                || proof.scopes.continuations.is_empty()
                || proof.scopes.continuations.len() > 4096
                || u.handler_rva != Some(proof.handler_rva)
            {
                return None;
            }
            (g, resumes, proof.scopes.continuations, proof.cookie)
        };
        if !resumes.is_empty() || g.range.begin_rva != owner || g.range.end_rva != row.end_rva {
            return None;
        }
        let calls = g
            .edges()
            .filter(|e| e.kind == EdgeKind::Call)
            .map(|e| (e.from_rva, e.target_rva))
            .collect();
        if !direct_sites_match(&calls, owner, callee, self.sites.get(&callee)?)
            || g.edges()
                .any(|e| e.kind != EdgeKind::Call && e.target_rva == Some(i64::from(callee)))
        {
            return None;
        }
        replay_handler(self.image, &g, u, row, pads, cookie)
    }

    // A caller remains at its original address. Reuse the fixed verifier's
    // physical setup proofs only on a closed single-row graph. No prologue
    // store is outgoing evidence, even if it aliases an argument slot.
    fn fixed_setup_sites(&self, owner: u32, callee: u32) -> Option<ReplayedCaller> {
        let caller = self.image.map().lookup(owner)?;
        let row = caller.range;
        let u = caller.unwind.as_ref()?;
        if row.begin_rva != owner
            || (owner..row.end_rva).contains(&callee)
            || u.version != 1
            || u.chain.is_some()
            || u.frame_register.is_some()
            || self
                .image
                .map()
                .lookup(row.end_rva)
                .and_then(|r| r.unwind.as_ref())
                .is_some_and(|next| next.chain == Some(row))
        {
            return None;
        }
        let start = owner.checked_add(u.prologue_size.into())?;
        let (g, cleanup) = if let Some(handler) = u.handler_rva {
            let (g, resumes, proof) = self.image.relative_eh_graph(row).ok()?;
            if proof.handler_rva != handler
                || !resumes.is_empty()
                || !proof.scopes.regions.is_empty()
                || !proof.scopes.continuations.is_empty()
            {
                return None;
            }
            let slot = proof.fh3.as_ref()?.unwind_slot();
            (g, Some((handler, slot, proof.cookie)))
        } else {
            (self.image.at(owner).ok()?, None)
        };
        let first = g.blocks.first()?;
        if g.origin != cfg::Origin::Runtime
            || g.range.begin_rva != owner
            || g.range.end_rva != row.end_rva
            || first.begin_rva != owner
            || !g.issues.is_empty()
            || !g.unvisited.is_empty()
            || g.exception.is_some()
            || g.edges()
                .any(|e| e.kind != EdgeKind::Call && e.resolution != Resolution::Block)
        {
            return None;
        }
        let calls = g
            .edges()
            .filter(|e| e.kind == EdgeKind::Call)
            .map(|e| (e.from_rva, e.target_rva))
            .collect();
        if !direct_sites_match(&calls, owner, callee, self.sites.get(&callee)?) {
            return None;
        }
        let mut reserved = u32::MAX;
        let frame = if first.end_rva < start {
            // Only a proven bare return may bypass the allocation.
            let split = crate::framed::frame::EntrySplit::relocated(&g, u)?;
            let frame = homes::decode(&g, u, None, true).ok()?;
            frame.check_fixed_record(u, None).ok()?;
            frame.release_paths(&g, Some(split))?;
            frame
        } else {
            if g.edges().any(|e| {
                e.target_rva
                    .is_some_and(|pc| (i64::from(owner)..i64::from(start)).contains(&pc))
            }) {
                return None;
            }
            if let Some((handler, slot, cookie)) = cleanup {
                // The personality and empty continuation set are proven above.
                // Decode the physical prefix separately, binding the exact
                // handler, state and optional cookie slots to the record.
                let mut physical = u.clone();
                physical.handler_rva = None;
                physical.exception_handler = false;
                physical.termination_handler = false;
                reserved = slot;
                if let Some(c) = cookie {
                    reserved = reserved.min(c.slot);
                    joined::gs_cleanup_frame(self.image, &g, &physical, None, c, slot).ok()?
                } else {
                    let mut prefix = physical.clone();
                    prefix.prologue_size = u.codes.first()?.end_offset;
                    let f = Frame::checked_prefix(first.instructions.iter(), &prefix, None)
                        .ok()
                        .or_else(|| homes::scalar_cleanup_prefix(&g, &physical, None))
                        .or_else(|| homes::working_cleanup_prefix(&g, &physical))?;
                    homes::cleanup_trailer(&g, &f, u, slot, handler).ok()?;
                    f
                }
            } else if let Some(physical) = homes::physical_setup(&g, u) {
                Frame::checked_prefix(first.instructions.iter(), &physical, None).ok()?
            } else {
                homes::scalar_setup(&g, u, None)?
            }
        };
        let (capacity, sites) = replay_outgoing_with(
            &g,
            None,
            frame,
            start,
            None,
            outgoing::State::step_constants,
        )
        .ok()?;
        Some(ReplayedCaller {
            handler: u.handler_rva,
            capacity: capacity.min(reserved),
            sites,
        })
    }

    // An ordinary caller can have the same split setup as a chained
    // caller. Replay the physical frame starting just after subtraction.
    // Never carry a write through the probe or across an intervening call.
    fn probed_sites(&self, owner: u32, callee: u32) -> Option<ReplayedCaller> {
        let rec = self.image.map().lookup(owner)?;
        let row = rec.range;
        let u = rec.unwind.as_ref()?;
        if row.begin_rva != owner
            || u.version != 1
            || u.chain.is_some()
            || self.relays.contains_key(&callee)
            || (owner..row.end_rva).contains(&callee)
            || self
                .image
                .map()
                .lookup(row.end_rva)
                .and_then(|r| r.unwind.as_ref())
                .is_some_and(|next| next.chain == Some(row))
        {
            return None;
        }
        let (g, cookie) = if u.handler_rva.is_some() {
            let c = self.image.region_cookie_handler(row).ok()?;
            let (g, resumes) = self.image.runtime_graph_with_resumes(&[row]).ok()?;
            if !resumes.is_empty() {
                return None;
            }
            (g, Some(c))
        } else {
            (self.image.at(owner).ok()?, None)
        };
        if g.origin != cfg::Origin::Runtime
            || g.range.begin_rva != owner
            || g.range.end_rva != row.end_rva
            || g.exception.is_some()
            || !g.issues.is_empty()
            || (!g.unvisited.is_empty()
                && self.image.preserved_gap_bytes(&g).ok()? != g.unvisited_bytes())
        {
            return None;
        }
        let probe = joined::region_probe(self.image, &g).or_else(|| {
            // A captured RSP may precede a probed allocation with later
            // saves. Check the allocation prefix alone here. The full
            // record and all delayed saves are mandatory below.
            if cookie.is_some() {
                return None;
            }
            let split = u
                .codes
                .iter()
                .position(|op| matches!(op.op, Operation::Allocate { .. }))?;
            if split == 0 {
                return None;
            }
            let mut prefix = u.clone();
            prefix.codes.drain(..split);
            prefix.prologue_size = prefix.codes.first()?.end_offset;
            let bytes = homes::aliased_probe(&g, &prefix)?;
            let last = g.blocks.first()?.instructions.last()?;
            let sub = g.blocks.get(1)?.instructions.first()?;
            if last.instruction.flow != Flow::Call
                || !allocate::probe_subtraction(&sub.instruction, bytes)
            {
                return None;
            }
            let target = u32::try_from(last.instruction.direct_target()?).ok()?;
            checked_probe_body(self.image, self.image.forwarding_end(target).ok()?).ok()?;
            Some(allocate::Probe {
                call: last.rva,
                subtract: sub.rva,
                bytes,
            })
        })?;
        let alloc = u
            .codes
            .iter()
            .find(|op| matches!(op.op, Operation::Allocate { .. }))?;
        let body = owner.checked_add(alloc.end_offset.into())?;
        let subtract = g.blocks.get(1)?.instructions.first()?;
        if probe.subtract != subtract.rva
            || probe
                .subtract
                .checked_add(subtract.instruction.len.into())?
                != body
            || g.edges().any(|e| {
                e.kind == EdgeKind::Call
                    && e.target_rva
                        .is_some_and(|t| (i64::from(owner)..i64::from(body)).contains(&t))
            })
            || body >= row.end_rva
            || alloc.op != (Operation::Allocate { bytes: probe.bytes })
            || !g
                .edges()
                .any(|e| replayed_branch(e, probe.call, EdgeKind::Continuation, probe.subtract))
            || g.edges().any(|e| {
                e.kind != EdgeKind::Call
                    && (!replayed_branch(e, probe.call, EdgeKind::Continuation, probe.subtract)
                        && (e.resolution != Resolution::Block
                            || e.target_rva.is_none_or(|to| to < i64::from(body))))
            })
        {
            return None;
        }
        let calls = g
            .edges()
            .filter(|e| e.kind == EdgeKind::Call)
            .map(|e| (e.from_rva, e.target_rva))
            .collect();
        if !direct_sites_match(&calls, owner, callee, self.sites.get(&callee)?) {
            return None;
        }
        let mut limit = u32::MAX;
        let frame = if let Some(c) = cookie {
            limit = c.slot;
            joined::checked_cookie_frame(self.image, &g, u, Some(probe), row, c).ok()?
        } else {
            let f = homes::scalar_setup(&g, u, Some(probe))
                .or_else(|| homes::split_region(&g, u, Some(probe)).ok())
                .or_else(|| homes::decode(&g, u, Some(probe), true).ok())?;
            f.check_fixed_record(u, None).ok()?;
            f
        };
        let (capacity, sites) =
            replay_outgoing_with(&g, None, frame, body, None, outgoing::State::step_constants)
                .ok()?;
        Some(ReplayedCaller {
            handler: u.handler_rva,
            capacity: capacity.min(limit),
            sites,
        })
    }

    fn cleanup_sites(&self, owner: u32) -> Option<ReplayedCaller> {
        let caller = self.image.map().lookup(owner)?;
        let row = caller.range;
        if row.begin_rva != owner {
            return None;
        }
        let (g, handler, reserved, setup) = if let Ok(cookie) = self.image.cookie_handler(row) {
            let (g, resumes) = self.image.runtime_graph_with_resumes(&[row]).ok()?;
            if !resumes.is_empty() {
                return None;
            }
            let setup = caller.unwind.as_ref().and_then(|u| {
                let start = owner.checked_add(u.prologue_size.into())?;
                if u.version != 1
                    || g.origin != cfg::Origin::Runtime
                    || !g.issues.is_empty()
                    || g.blocks.first()?.end_rva < start
                    || g.edges().any(|e| {
                        e.target_rva
                            .is_some_and(|t| (i64::from(owner)..i64::from(start)).contains(&t))
                    })
                {
                    return None;
                }
                let frame =
                    joined::checked_cookie_frame(self.image, &g, u, None, row, cookie).ok()?;
                Some((frame, start))
            });
            (g, cookie.handler_rva, cookie.slot, setup)
        } else {
            let (g, resumes, proof) = self.image.relative_eh_graph(row).ok()?;
            if !resumes.is_empty()
                || !proof.scopes.regions.is_empty()
                || !proof.scopes.continuations.is_empty()
            {
                return None;
            }
            let mut reserved = proof.fh3.as_ref().map_or(u32::MAX, |m| m.unwind_slot());
            // A cleanup-only GS wrapper cannot resume inside the body.
            // Reuse its physical prologue proof, but never let the cookie
            // store itself count as a write to an outgoing argument.
            let setup = if let Some(cookie) = proof.cookie {
                if proof.fh3.is_some() || !g.issues.is_empty() || g.origin != cfg::Origin::Runtime {
                    return None;
                }
                let u = caller.unwind.as_ref()?;
                let start = owner.checked_add(u.prologue_size.into())?;
                let first = g.blocks.first()?;
                if u.version != 1
                    || first.begin_rva != owner
                    || first.end_rva < start
                    || g.edges().any(|e| {
                        e.resolution == Resolution::Block
                            && e.target_rva.is_some_and(|t| t < i64::from(start))
                    })
                {
                    return None;
                }
                reserved = reserved.min(cookie.slot);
                let frame =
                    joined::checked_cookie_frame(self.image, &g, u, None, row, cookie).ok()?;
                Some((frame, start))
            } else {
                None
            };
            (g, proof.handler_rva, reserved, setup)
        };
        // The caller stays in place. Require proof for every unvisited
        // byte, including the absence of transfers into the padding.
        if (!g.unvisited.is_empty()
            && self.image.preserved_gap_bytes(&g).ok()? != g.unvisited_bytes())
            || g.edges()
                .any(|e| e.kind != EdgeKind::Call && e.resolution == Resolution::Indirect)
        {
            return None;
        }
        let entries = landings::Entries {
            handler,
            pads: BTreeSet::new(),
        };
        let (capacity, sites) = if let Some((frame, start)) = setup {
            outgoing_in_frame(&g, Some(&entries), frame, start).ok()?
        } else {
            outgoing_sites(self.image, &g, Some(&entries), false).ok()?
        };
        Some(ReplayedCaller {
            handler: Some(handler),
            capacity: capacity.min(reserved),
            sites,
        })
    }

    fn prove_incoming(
        &self,
        dest: &StackContract,
        widths: &BTreeMap<u32, &[u8]>,
        path: &mut BTreeSet<u32>,
        budget: &mut usize,
    ) -> Option<Vec<TailEvidence>> {
        let at = dest.entry_rva;
        if path.len() >= 12 || !path.insert(at) || dest.callers.iter().any(|s| s.blocker.is_some())
        {
            return None;
        }
        let mut evidence = Vec::new();
        for &(owner, pc) in self.transfers.get(&at)? {
            *budget = budget.checked_sub(1)?;
            if path.contains(&owner) {
                return None;
            }
            let (body, contract) = self.attempt(owner, compile_with_boundaries).ok()?;
            let mut caller = contract?;
            let mut declared_widths = None;
            match caller.blocker {
                None => {}
                Some("alternate incoming transfer") => {
                    caller.tail_callers = self.prove_incoming(&caller, widths, path, budget)?;
                    caller.blocker = None;
                }
                Some("no independent direct caller")
                    if caller.callers.is_empty()
                        && caller.covered_by_parameters(widths.get(&owner)?) =>
                {
                    declared_widths = Some(widths[&owner].to_vec());
                }
                _ => return None,
            }
            let body = match body {
                Some(b) => b,
                None => compile_with_boundaries(self.image, owner, caller.minimum_slots).ok()?,
            };
            // Check the exact site, not just a compatible frame at some
            // other exit. The backend already verified the restored frame.
            body.tails.iter().find(|t| {
                t.site_rva == pc
                    && t.target_rva == at
                    && t.rsp_delta == 0
                    && covers(&t.required, &dest.required)
            })?;
            if !covers(&caller.required, &dest.required) {
                return None;
            }
            evidence.push(TailEvidence {
                site_rva: pc,
                caller,
                declared_widths,
            });
        }
        path.remove(&at);
        (!evidence.is_empty()).then_some(evidence)
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/arguments_incoming.rs"]
mod tests;
