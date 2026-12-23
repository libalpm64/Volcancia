//! Fixed-slot proof for leaf functions with a second, dynamically aligned stack.
//! The unwind frame stays anchored at RBP. If F is the fixed frame bottom,
//! A = align_down(F - size, alignment), then [A,A+size) cannot overlap
//! [F,entry_rsp). Never represent the unknown alignment padding as a constant.
use super::*;
use Operand::*;

pub(super) struct Certificate {
    pub contract: Option<StackContract>,
}

fn alignment(i: &Decoded) -> Option<usize> {
    let [
        Register {
            name: "rsp",
            bits: 64,
        },
        Immediate {
            raw, encoded_bits, ..
        },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    if i.mnemonic != "and" || i.modifier.is_some() {
        return None;
    }
    let mask = match encoded_bits {
        8 => i64::from(*raw as i8),
        32 => i64::from(*raw as i32),
        _ => return None,
    };
    let n = usize::try_from(-mask).ok()?;
    (n.is_power_of_two() && (16..=256).contains(&n)).then_some(n)
}

fn frame_op(i: &Decoded) -> bool {
    matches!(i.mnemonic, "push" | "pop" | "ret")
        || i.operands.iter().any(|o| match o {
            Memory { base, index, .. } => [base, index]
                .iter()
                .any(|r| matches!(r, Some("rsp" | "rbp" | "esp" | "ebp"))),
            _ => matches!(reg_num(*o), Some(4 | 5)),
        })
}
impl Certificate {
    // Compare the actual transforms and their PCs, not just a net delta.
    pub(super) fn sequence(&self, src: &cfg::Block, selected: &[Selected]) -> Result<()> {
        let expected = src
            .instructions
            .iter()
            .filter(|l| frame_op(&l.instruction))
            .map(|l| (l.rva, &l.instruction));
        let actual = selected
            .iter()
            .filter(|s| frame_op(&s.inst))
            .map(|s| (s.sources.first().copied().unwrap_or(u32::MAX), &s.inst));
        ensure!(
            expected
                .map(|(p, i)| (p, i.flow, i.mnemonic, i.modifier, &i.operands))
                .eq(actual.map(|(p, i)| (p, i.flow, i.mnemonic, i.modifier, &i.operands))),
            "changed aligned frame sequence at {:#x}",
            src.begin_rva
        );
        Ok(())
    }
}

fn suffix(frame: &Frame, b: &cfg::Block) -> Result<usize> {
    let mut it = b.instructions.iter().rev();
    let ret = &it.next().context("missing aligned return")?.instruction;
    ensure!(
        ret.mnemonic == "ret" && ret.operands.is_empty(),
        "unexpected aligned return"
    );
    for &r in &frame.saved {
        let i = &it.next().context("missing aligned pop")?.instruction;
        ensure!(
            i.mnemonic == "pop"
                && i.modifier.is_none()
                && matches!(i.operands.as_slice(),[o@Register{bits:64,..}] if reg_num(*o)==Some(r)),
            "wrong aligned pop"
        );
    }
    let i = &it.next().context("missing frame release")?.instruction;
    ensure!(
        i.mnemonic == "lea"
            && i.modifier.is_none()
            && matches!(i.operands.as_slice(),
    [Register{name:"rsp",bits:64},Memory{base:Some("rbp"),index:None,segment:None,address_bits:64,displacement,..}]
    if frame.frame_pointer.and_then(|fp|fp.checked_add(*displacement))==Some(-8*(frame.saved.len() as i32))),
        "invalid RBP frame release"
    );
    let mut saved = frame.xmm_saves().map(|p| p.0).collect::<BTreeSet<_>>();
    while !saved.is_empty() {
        let r = it
            .next()
            .and_then(|l| {
                let i = &l.instruction;
                matches!(
                    i.operands.get(1),
                    Some(Memory {
                        base: Some("rbp"),
                        ..
                    })
                )
                .then(|| frame.restore(i))
                .flatten()
            })
            .context("missing anchored vector restore")?;
        ensure!(saved.remove(&r), "duplicate anchored restore");
    }
    Ok(it.len())
}

pub(super) fn prove(
    index: &RangeCompiler<'_, '_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    f: &Function,
) -> Result<Option<Certificate>> {
    let entry = g.range.begin_rva;
    let Some(first) = g.blocks.first().filter(|b| b.begin_rva == entry) else {
        return Ok(None);
    };
    if u.frame_register.is_none()
        || !first
            .instructions
            .iter()
            .any(|l| alignment(&l.instruction).is_some())
    {
        return Ok(None);
    }
    let frame = Frame::decode_frame(
        first.instructions.iter().map(|l| &l.instruction),
        u.codes.len(),
        None,
    )?;
    frame.check_fixed_record(u, None)?;
    let fp = frame.frame_pointer.context("missing RBP anchor")?;
    let start = frame.body_start(first);
    let alloc = &first
        .instructions
        .get(start)
        .context("missing scratch")?
        .instruction;
    let size = allocate::stack_adjustment(alloc)
        .and_then(|d| usize::try_from(-d).ok())
        .context("invalid aligned allocation")?;
    let align = first
        .instructions
        .get(start + 1)
        .and_then(|l| alignment(&l.instruction))
        .context("missing alignment")?;
    ensure!(
        size > 0 && size <= 4096 && size + align - 1 + frame.size() as usize <= 4096,
        "unprobed aligned allocation"
    );
    let mut mask = 0;
    let mut body = BTreeMap::new();
    let mut selected = BTreeMap::new();
    let mut exits = 0;
    for b in &g.blocks {
        ensure!(
            b.edges
                .iter()
                .all(|e| e.resolution == cfg::Resolution::Block
                    && e.target_rva != Some(entry.into())),
            "nonlocal aligned transfer"
        );
        let lo = if b.begin_rva == entry { start + 2 } else { 0 };
        let hi = if b.edges.is_empty() {
            ensure!(
                matches!(f.blocks[&b.begin_rva].exit, Exit::Return { .. }),
                "open aligned exit"
            );
            exits += 1;
            suffix(&frame, b)?
        } else {
            b.instructions.len()
        };
        let code = b
            .instructions
            .get(lo..hi)
            .context("overlapping aligned frame")?;
        body.insert(b.begin_rva, code);
        selected.insert(
            b.begin_rva,
            b.instructions
                .iter()
                .map(|l| Selected::new(l.rva, l.instruction.clone()))
                .collect(),
        );
        for l in code {
            let i = &l.instruction;
            ensure!(
                matches!(
                    i.mnemonic,
                    "mov"
                        | "lea"
                        | "cmp"
                        | "test"
                        | "add"
                        | "sub"
                        | "shr"
                        | "shl"
                        | "or"
                        | "xor"
                        | "and"
                        | "cmovb"
                        | "nop"
                        | "kmovw"
                        | "kmovq"
                ) || i.mnemonic.starts_with('v')
                    || matches!(i.flow, Flow::Jump | Flow::Conditional),
                "unsupported aligned operation {}",
                i.mnemonic
            );
            for (n, &op) in i.operands.iter().enumerate() {
                if let Some(r) = reg_num(op) {
                    ensure!(
                        !matches!(r, 4 | 5) && (!nonvolatile(r) || frame.saved.contains(&r)),
                        "unpreserved aligned register"
                    );
                }
                if let Register { name, .. } = op
                    && let Some(r) = name.get(3..).and_then(|s| s.parse::<u8>().ok())
                    && matches!(name.get(..3), Some("xmm" | "ymm" | "zmm"))
                    && (6..16).contains(&r)
                {
                    ensure!(
                        frame.xmm_saves().any(|(k, _)| k == r),
                        "unpreserved aligned vector"
                    );
                }
                if let Memory {
                    base,
                    index,
                    displacement,
                    bits,
                    address_bits,
                    segment,
                    ..
                } = op
                {
                    ensure!(
                        !matches!(index, Some("rsp" | "rbp" | "esp" | "ebp"))
                            && !matches!(base, Some("esp" | "ebp")),
                        "unsupported frame index"
                    );
                    if !matches!(base, Some("rsp" | "rbp")) {
                        continue;
                    }
                    ensure!(
                        address_bits == 64 && segment.is_none() && bits > 0 && bits % 8 == 0,
                        "invalid aligned address"
                    );
                    if base == Some("rbp") {
                        let off = fp.checked_add(displacement).context("offset overflow")?;
                        ensure!(
                            index.is_none()
                                && off >= 40
                                && off <= 136 - i32::from(bits / 8)
                                && matches!(i.mnemonic, "mov" | "cmp" | "cmovb"),
                            "unverified RBP access"
                        );
                        mask |= arguments::bytes(off - 40, bits / 8);
                    } else {
                        ensure!(
                            matches!(
                                i.mnemonic,
                                "vmovdqu64" | "vmovdqa64" | "vmovdqu" | "vmovdqa" | "vpxorq"
                            ) && (!i.mnemonic.starts_with("vmovdqa")
                                || align >= usize::from(bits / 8)
                                    && displacement % i32::from(bits / 8) == 0
                                    && index.is_none())
                                && !(n == 0 && i.mnemonic == "vpxorq")
                                && i.operands.len() <= if i.mnemonic == "vpxorq" { 3 } else { 2 },
                            "unsupported aligned memory"
                        );
                    }
                }
            }
        }
    }
    ensure!(exits > 0, "no aligned return");
    frame.verify_restores(f, &selected, &BTreeSet::new(), &BTreeMap::new())?;
    let contract = (mask != 0).then(|| index.callers.fixed_contract(entry, mask));
    if let Some(reason) = contract.as_ref().and_then(|c| c.blocker) {
        bail!("{reason}")
    }
    initialized(g, &body, size)?;
    Ok(Some(Certificate { contract }))
}

// Unsigned intervals used only for scratch indexing. Overflow, partial
// writes and unsupported definitions lose the bound. Widen at back edges.
type Bounds = [(u64, u64); 16];
const TOP: (u64, u64) = (0, u64::MAX);
fn limit(bits: u16) -> u64 {
    if bits == 32 {
        u64::from(u32::MAX)
    } else {
        u64::MAX
    }
}
fn update(i: &Decoded, regs: &mut Bounds) {
    let [dst @ Register { bits, .. }, rest @ ..] = i.operands.as_slice() else {
        return;
    };
    let Some(r) = reg_num(*dst).map(usize::from) else {
        return;
    };
    if matches!(i.mnemonic, "test" | "cmp") {
        return;
    }
    let max = limit(*bits);
    let narrow = |(lo, hi)| if hi <= max { (lo, hi) } else { (0, max) };
    let (lo, hi) = narrow(regs[r]);
    regs[r] = if !matches!(bits, 32 | 64) {
        TOP
    } else {
        match (i.mnemonic, rest) {
            (
                "mov",
                [
                    Immediate {
                        raw, encoded_bits, ..
                    },
                ],
            ) if *raw <= max && (u16::from(*encoded_bits) == *bits || *raw <= i32::MAX as u64) => {
                (*raw, *raw)
            }
            ("mov", [src]) => reg_num(*src).map_or((0, max), |k| narrow(regs[usize::from(k)])),
            ("xor", [src]) if dst == src => (0, 0),
            (
                "and",
                [
                    Immediate {
                        raw, encoded_bits, ..
                    },
                ],
            ) => {
                let mask = match encoded_bits {
                    8 => *raw as i8 as u64,
                    32 => *raw as i32 as u64,
                    _ => u64::MAX,
                } & max;
                let upper = if (mask | mask.wrapping_sub(1)) == max {
                    hi & mask
                } else {
                    hi.min(mask)
                };
                (0, upper)
            }
            ("sub", [src]) => {
                let (a, b) = match src {
                    Immediate {
                        raw,
                        encoded_bits: 32,
                        ..
                    } if *raw <= i32::MAX as u64 => (*raw, *raw),
                    Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    } if *raw <= 127 => (*raw, *raw),
                    _ => reg_num(*src).map_or(TOP, |k| narrow(regs[usize::from(k)])),
                };
                if lo >= b { (lo - b, hi - a) } else { (0, max) }
            }
            (
                "add",
                [
                    Immediate {
                        raw,
                        encoded_bits: 32,
                        ..
                    },
                ],
            ) if *raw <= i32::MAX as u64 && hi <= max - *raw => (lo + raw, hi + raw),
            _ => (0, max),
        }
    };
}
fn refine(code: &[cfg::Located], taken: bool, regs: &mut Bounds) -> bool {
    let [.., cmp, j] = code else { return true };
    if cmp.instruction.mnemonic != "cmp" {
        return true;
    }
    let [
        reg @ Register { bits: 64, .. },
        Immediate {
            raw, encoded_bits, ..
        },
    ] = cmp.instruction.operands.as_slice()
    else {
        return true;
    };
    let Some(r) = reg_num(*reg) else { return true };
    let n = match encoded_bits {
        8 => *raw as i8 as u64,
        32 => *raw as i32 as u64,
        _ => return true,
    };
    let (lo, hi) = &mut regs[usize::from(r)];
    match (j.instruction.mnemonic, taken) {
        ("ja", true) | ("jbe", false) if n < u64::MAX => *lo = (*lo).max(n + 1),
        ("ja", false) | ("jbe", true) => *hi = (*hi).min(n),
        ("jae", true) | ("jb", false) => *lo = (*lo).max(n),
        ("jae", false) | ("jb", true) if n > 0 => *hi = (*hi).min(n - 1),
        _ => (),
    }
    *lo <= *hi
}

// Split the must-write analysis on a loop discriminator when a register
// self-test controls initialization. Unknown values always visit both arms.
fn initialized(g: &cfg::Graph, body: &BTreeMap<u32, &[cfg::Located]>, size: usize) -> Result<()> {
    let tag = g.instructions().find_map(|l| {
        let i = &l.instruction;
        match i.operands.as_slice() {
            [a @ Register { bits: 64, .. }, b] if i.mnemonic == "test" && a == b => reg_num(*a),
            _ => None,
        }
    });
    let mut flow = Worklist::new(
        (g.range.begin_rva, None::<bool>),
        (vec![false; size], [TOP; 16]),
        |old, new| {
            let mut changed = false;
            for (a, b) in old.0.iter_mut().zip(&new.0) {
                changed |= *a && !*b;
                *a &= *b;
            }
            for (x, y) in old.1.iter_mut().zip(new.1) {
                let union = (x.0.min(y.0), x.1.max(y.1));
                changed |= *x != union;
                *x = union;
            }
            changed
        },
    )
    .coalesced();
    let mut budget = g.blocks.len().saturating_mul(48);
    while let Some(key) = flow.pop() {
        let (pc, mut zero) = key;
        budget = budget.checked_sub(1).context("aligned flow budget")?;
        let (mut written, mut regs) = flow.state(key);
        let b = &g.blocks[g
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .map_err(|_| anyhow::anyhow!("unknown aligned block"))?];
        let code = body[&pc];
        for l in code {
            let i = &l.instruction;
            for (pos, o) in i.operands.iter().enumerate() {
                if let Memory {
                    base: Some("rsp"),
                    index,
                    scale,
                    displacement,
                    bits,
                    ..
                } = o
                {
                    let mut end = usize::try_from(*displacement)?;
                    let mut off = end;
                    if let Some(name) = index {
                        ensure!(pos != 0, "indexed scratch store");
                        let k = integer_view(name, 64).context("invalid index")?.0;
                        let (lo, hi) = regs[k];
                        ensure!(
                            hi <= size as u64,
                            "unbounded aligned index at {:#x} {lo}..{hi}",
                            l.rva
                        );
                        off += lo as usize * usize::from(*scale);
                        end += hi as usize * usize::from(*scale);
                    }
                    let bytes = written
                        .get_mut(off..end + usize::from(bits / 8))
                        .context("aligned stack out of bounds")?;
                    if pos == 0 {
                        bytes.fill(true)
                    } else {
                        ensure!(
                            bytes.iter().all(|x| *x),
                            "uninitialized aligned read at {:#x}",
                            l.rva
                        )
                    }
                }
            }
            update(i, &mut regs);
            if let Some(r) = tag
                && i.operands.first().and_then(|o| reg_num(*o)) == Some(r)
                && !matches!(i.mnemonic, "test" | "cmp")
            {
                zero = match i.operands.as_slice() {
                    [a @ Register { bits: 32 | 64, .. }, b] if a == b && i.mnemonic == "xor" => {
                        Some(true)
                    }
                    [Register { bits: 32 | 64, .. }, Immediate { raw, .. }]
                        if i.mnemonic == "mov" =>
                    {
                        Some(*raw == 0)
                    }
                    _ => None,
                };
            }
        }
        let taken = match code {
            [.., test, j]
                if tag.is_some()
                    && test.instruction.mnemonic == "test"
                    && matches!(test.instruction.operands.as_slice(),[a@Register{bits:64,..},b] if a==b&&reg_num(*a)==tag) =>
            {
                match j.instruction.mnemonic {
                    "je" => zero,
                    "jne" => zero.map(|z| !z),
                    _ => None,
                }
            }
            _ => None,
        };
        for e in &b.edges {
            if taken.is_some_and(|t| t != (e.kind == cfg::EdgeKind::Taken)) {
                continue;
            }
            let next = u32::try_from(e.target_rva.context("missing aligned target")?)?;
            let mut bounds = regs;
            if !refine(code, e.kind == cfg::EdgeKind::Taken, &mut bounds) {
                continue;
            }
            if next <= pc && flow.reached((next, zero)) {
                for (x, y) in bounds.iter_mut().zip(flow.get((next, zero)).1) {
                    if x.0 < y.0 {
                        x.0 = 0
                    }
                    if x.1 > y.1 {
                        x.1 = u64::MAX
                    }
                }
            }
            flow.send((next, zero), &(written.clone(), bounds));
        }
    }
    Ok(())
}
