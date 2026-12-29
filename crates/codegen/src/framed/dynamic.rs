//! Single-entry GS regions with a fixed RBP anchor and checked alloca probes.
//! The original unwind data and call targets remain mapped. No current RSP
//! is represented as a constant, even at a join of stack and heap paths.
use super::*;
use Operand::*;
use volcanica_core::unwind::RuntimeFunction;

impl RangeCompiler<'_, '_> {
    pub(super) fn dynamic_region(
        &self,
        row: RuntimeFunction,
        u: &UnwindInfo,
    ) -> Result<CompiledRange> {
        let layout = self.structural_image().biased_layout(row)?;
        let g = layout.graph();
        ensure!(
            !layout.has_region_roots()
                && layout.open_tables.is_empty()
                && layout.terminal_site().is_none(),
            "open dynamic region"
        );
        let ssa = ir::lift_regions(g, BTreeSet::from([row.begin_rva]))?;
        let destination = row
            .begin_rva
            .checked_add(self.placement_delta()?)
            .context("dynamic placement overflow")?;
        self.finish_regions(layout, ssa, u, destination, None)
    }
}

// Every accepted path ends with a cookie comparison and restores RSP
// from RBP. No edge may skip the comparison, a home restore or a pop.
fn epilogue(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    c: cfg::CookieHandler,
) -> Result<(u32, u32)> {
    let mut returns = g.blocks.iter().filter(|b| {
        b.instructions
            .last()
            .is_some_and(|l| l.instruction.flow == Flow::Return)
    });
    let b = returns.next().context("no dynamic return")?;
    ensure!(returns.next().is_none(), "multiple dynamic returns");
    let code: Vec<_> = b.instructions.iter().map(|l| &l.instruction).collect();
    let release = frame.return_prefix(&code, true)?;
    ensure!(
        allocate::rbp_release(code[release]).is_some() && code.iter().all(|i| i.modifier.is_none()),
        "invalid anchor release"
    );
    let mut homes: BTreeSet<_> = frame.homes().map(|(r, _)| r).collect();
    let mut before = release;
    while !homes.is_empty() {
        before = before.checked_sub(1).context("missing anchor restore")?;
        let i = code[before];
        ensure!(
            matches!(i.operands.as_slice(), [_, base_mem!("rbp", _, 64)])
                && frame.home_restore(i).is_some_and(|r| homes.remove(&r)),
            "unverified anchor restore"
        );
    }
    let after = b.instructions[before].rva;
    let [.., load, mix, call] = g
        .instructions()
        .take_while(|l| l.rva < after)
        .collect::<Vec<_>>()[..]
    else {
        bail!("missing GS comparison")
    };
    let target = call
        .instruction
        .direct_target()
        .context("indirect GS comparison")?;
    ensure!(
        load.instruction.mnemonic == "mov"
            && matches!(load.instruction.operands.as_slice(),[Register{name:"rcx",bits:64},base_mem!("rbp",at,64)] if i64::from(*at)+i64::from(frame.frame_offset)==i64::from(c.slot))
            && mix.instruction.mnemonic == "xor"
            && matches!(
                mix.instruction.operands.as_slice(),
                [
                    Register {
                        name: "rcx",
                        bits: 64
                    },
                    Register {
                        name: "rbp",
                        bits: 64
                    }
                ]
            )
            && call.instruction.flow == Flow::Call
            && a.checked_cookie_slot(u32::try_from(target)?)? == c.cookie_rva
            && [load, mix, call]
                .iter()
                .all(|l| l.instruction.modifier.is_none())
            && !g.edges().any(|e| e
                .target_rva
                .is_some_and(|t| t > i64::from(load.rva) && t < i64::from(b.end_rva))
                && !(e.kind == cfg::EdgeKind::Continuation
                    && e.from_rva == call.rva
                    && e.target_rva == Some(i64::from(after)))),
        "invalid dynamic cookie exit"
    );
    Ok((load.rva, b.end_rva))
}

// If F is the fixed stack bottom and D the total of the previous
// adjustments, the call area ends at F-D+bias. The next allocation of
// size N starts at F-D-N+bias, and N is a positive multiple of 16.
// Check the buffer base and first write directly, including the branch
// around a null pointer. A different edge cannot enter at that write.
fn buffer_base(
    g: &cfg::Graph,
    site: u32,
    bias: i32,
    saved: &BTreeSet<u8>,
    targets: &BTreeSet<i64>,
) -> Option<u32> {
    let n = g.blocks.binary_search_by_key(&site, |b| b.begin_rva).ok()?;
    let b = &g.blocks[n];
    let (_, mut rest) = b.instructions.split_first()?;
    if let [zero, tail @ ..] = rest
        && zero.instruction.mnemonic == "xor"
        && matches!(zero.instruction.operands.as_slice(),[r@Register{bits:32,..},s] if r==s && matches!(reg_num(*r),Some(0..=2|8..=11)))
    {
        rest = tail;
    }
    let (base, rest) = rest.split_first()?;
    let [dst @ Register { name, bits: 64 }, base_mem!("rsp", off, 0)] =
        base.instruction.operands.as_slice()
    else {
        return None;
    };
    let reg = reg_num(*dst)?;
    if base.instruction.mnemonic != "lea"
        || base.instruction.modifier.is_some()
        || *off != bias
        || reg == 5
        || !saved.contains(&reg)
    {
        return None;
    }
    let marker = if let [test, jump] = rest
        && test.instruction.mnemonic == "test"
        && test.instruction.operands == [*dst, *dst]
        && jump.instruction.mnemonic == "je"
    {
        let next = g.blocks.get(n + 1)?;
        if next.begin_rva != b.end_rva || targets.contains(&i64::from(next.begin_rva)) {
            return None;
        }
        next.instructions.first()?
    } else {
        rest.first()?
    };
    (marker.instruction.mnemonic == "mov"
        && matches!(marker.instruction.operands.as_slice(),
        [base_mem!(p,0,32),Immediate{..}] if p==name))
    .then_some(base.rva)
}

// A small stack allocation may use inline touches instead of __chkstk.
// The read, aligned decrement, base formation and second read must be
// contiguous in a single block. A path may skip the entire sequence but
// cannot enter partway through, or repeat it on a back edge.
fn inline_buffer(
    g: &cfg::Graph,
    start: u32,
    bias: i32,
    saved: &BTreeSet<u8>,
) -> Option<(u32, u32)> {
    let eax = Register {
        name: "eax",
        bits: 32,
    };
    for block in &g.blocks {
        for w in block.instructions.windows(4) {
            if w[0].rva < start
                || w.iter()
                    .any(|l| l.instruction.flow != Flow::Next || l.instruction.modifier.is_some())
            {
                continue;
            }
            let (before, sub, lea, after) = (
                &w[0].instruction,
                &w[1].instruction,
                &w[2].instruction,
                &w[3].instruction,
            );
            let [
                Register {
                    name: "rsp",
                    bits: 64,
                },
                Immediate {
                    raw, encoded_bits, ..
                },
            ] = sub.operands.as_slice()
            else {
                continue;
            };
            let [dst @ Register { name, bits: 64 }, base_mem!("rsp", off, 0)] =
                lea.operands.as_slice()
            else {
                continue;
            };
            if before.mnemonic == "mov"
                && matches!(before.operands.as_slice(),[r,base_mem!("rsp",0,32)] if *r==eax)
                && sub.mnemonic == "sub"
                && matches!((encoded_bits, raw), (8, 16..=127) | (32, 16..=4096))
                && raw.is_multiple_of(16)
                && lea.mnemonic == "lea"
                && *off == bias
                && reg_num(*dst).is_some_and(|r| r != 5 && saved.contains(&r))
                && after.mnemonic == "mov"
                && matches!(after.operands.as_slice(), [r,base_mem!(p,0,32)] if *r==eax && p==name)
                && !g.edges().any(|e| {
                    e.from_rva >= w[1].rva
                        && e.resolution == cfg::Resolution::Block
                        && e.target_rva.is_some_and(|t| t <= i64::from(w[1].rva))
                })
            {
                return Some((w[1].rva, w[2].rva));
            }
        }
    }
    None
}

pub(super) fn prove(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    c: cfg::CookieHandler,
) -> Result<Frame> {
    let row = &g.range;
    let frame = arguments::rbp_setup(&g.blocks[0].instructions, row.begin_rva, u, c)
        .context("invalid dynamic frame setup")?;
    let bias = i32::from(frame.frame_offset);
    let start = row
        .begin_rva
        .checked_add(u.prologue_size.into())
        .context("invalid setup extent")?;
    ensure!(
        frame.valid_call_frame() && bias >= 32 && i64::from(bias) <= i64::from(c.slot),
        "invalid dynamic call area"
    );
    let (exit, end) = epilogue(a, g, &frame, c)?;
    ensure!(
        start <= exit
            && g.edges().all(|e| if e.kind == cfg::EdgeKind::Call {
                !e.target_rva.is_some_and(|t| {
                    (i64::from(row.begin_rva)..i64::from(row.end_rva)).contains(&t)
                })
            } else {
                e.resolution == cfg::Resolution::Block
            }),
        "open dynamic control flow"
    );
    let mut saved: BTreeSet<_> = frame.saved.iter().copied().collect();
    saved.extend(frame.homes().map(|(r, _)| r));
    let targets = g
        .edges()
        .filter(|e| e.kind != cfg::EdgeKind::Fallthrough)
        .filter_map(|e| e.target_rva)
        .collect();
    let (sites, bases, inline) = if let Some(sites) = arguments::positive_adjustments(a, g, start) {
        let bases = sites
            .iter()
            .map(|site| buffer_base(g, *site, bias, &saved, &targets))
            .collect::<Option<BTreeSet<_>>>()
            .context("invalid dynamic buffer base or store")?;
        (sites, bases, false)
    } else {
        let (sub, lea) =
            inline_buffer(g, start, bias, &saved).context("unverified positive adjustment")?;
        (BTreeSet::from([sub]), BTreeSet::from([lea]), true)
    };
    for l in g.instructions().filter(|l| l.rva >= start) {
        let i = &l.instruction;
        if (exit..end).contains(&l.rva) {
            continue;
        }
        ensure!(i.modifier.is_none(), "modified dynamic instruction");
        if sites.contains(&l.rva) || bases.contains(&l.rva) {
            continue;
        }
        ensure!(
            matches!(i.flow, Flow::Jump | Flow::Conditional | Flow::Call)
                || (inline
                    && i.flow == Flow::Next
                    && (i.mnemonic.starts_with("cmov")
                        || matches!(i.mnemonic, "not" | "setne" | "nop" | "shl")))
                || matches!(
                    i.mnemonic,
                    "mov"
                        | "lea"
                        | "movsxd"
                        | "movzx"
                        | "cmp"
                        | "test"
                        | "add"
                        | "and"
                        | "sub"
                        | "xor"
                        | "inc"
                        | "neg"
                        | "sbb"
                        | "sete"
                        | "or"
                        | "dec"
                        | "cdqe"
                ),
            "unverified dynamic effect {}",
            i.mnemonic
        );
        for &op in &i.operands {
            match op {
                Register { .. } => ensure!(
                    reg_num(op).is_some_and(
                        |r| !matches!(r, 4 | 5) && (!nonvolatile(r) || saved.contains(&r))
                    ),
                    "untracked dynamic register"
                ),
                Memory {
                    base: Some(base @ ("rsp" | "rbp")),
                    index: None,
                    segment: None,
                    address_bits: 64,
                    displacement: off,
                    bits,
                    ..
                } => {
                    let bytes = i64::from(bits.div_ceil(8).max(1));
                    let lo = i64::from(off);
                    let hi = lo + bytes;
                    if base == "rsp" {
                        ensure!(
                            lo >= 0 && hi <= i64::from(bias) && i.mnemonic != "lea",
                            "outside outgoing area"
                        );
                    } else {
                        let fixed = i64::from(bias);
                        ensure!(
                            lo >= 0 && fixed + hi <= i64::from(c.slot)
                                || i.mnemonic != "lea"
                                    && fixed + lo >= i64::from(frame.size()) + 40,
                            "dynamic save overlap"
                        );
                    }
                }
                Memory {
                    base,
                    index,
                    segment: None,
                    address_bits: 64,
                    ..
                } if ![base, index]
                    .into_iter()
                    .any(|r| matches!(r, Some("rsp" | "rbp"))) =>
                {
                    ()
                }
                Memory { .. } => bail!("unknown dynamic address"),
                _ => (),
            }
        }
    }
    Ok(frame)
}
