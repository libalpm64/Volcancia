//! The physical stack stays fixed. The GS helper reads the cookie at
//! align_down(RSP + bias, alignment) + slot, while the cookie itself is
//! XORed with RSP. Prove both bases, including the worst alignment padding.
use super::*;

pub(in crate::framed) fn aligned_cookie(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    u: &UnwindInfo,
    probe: Option<allocate::Probe>,
    c: cfg::CookieHandler,
    (bias, alignment): (u32, u32),
) -> Result<Frame> {
    let mut prefix = u.clone();
    prefix.prologue_size = u.codes.first().context("empty aligned frame")?.end_offset;
    let frame = homes::decode(g, &prefix, probe, true)?;
    frame.check_fixed_record(&prefix, None)?;
    ensure!(
        matches!(alignment, 32 | 64) && bias.is_multiple_of(16),
        "invalid GS alignment"
    );
    let low = bias
        .checked_sub(alignment - 16)
        .context("invalid aligned bias")?;
    ensure!(
        frame.valid_call_frame()
            && frame.saved == [5]
            && frame.frame_pointer.is_none()
            && frame.homes().all(|(_, at)| (8..=32).contains(&at))
            && frame.xmm_saves().next().is_none()
            && low >= 32
            && bias
                .checked_add(c.slot)
                .is_some_and(|top| frame.cookie_slot_available(top))
            && g.issues.is_empty()
            && g.unvisited.is_empty(),
        "invalid GS local extent"
    );
    let end = g.blocks.last().context("missing aligned exit")?;
    ensure!(
        end.end_rva == g.range.end_rva && frame.scoped_home_release(end).is_some(),
        "unverified aligned GS release"
    );
    let start = g
        .range
        .begin_rva
        .checked_add(prefix.prologue_size.into())
        .context("GS prefix overflow")?;
    let body = g
        .range
        .begin_rva
        .checked_add(u.prologue_size.into())
        .context("GS setup overflow")?;
    let mut next = start;
    let mut code = Vec::new();
    for l in g
        .instructions()
        .filter(|l| l.rva >= start && l.rva < end.begin_rva)
    {
        ensure!(
            l.rva == next && l.instruction.modifier.is_none(),
            "nonlinear GS frame"
        );
        next = next
            .checked_add(l.instruction.len.into())
            .context("GS frame overflow")?;
        code.push(l);
    }
    let [base, mask, load, mix, store, ops @ .., read, unmix, check] = code.as_slice() else {
        bail!("short aligned GS body")
    };
    let reg = |name| Register { name, bits: 64 };
    let rsp = reg("rsp");
    let rax = reg("rax");
    let rcx = reg("rcx");
    let rbp = reg("rbp");
    ensure!(
        next == end.begin_rva
            && store.rva + u32::from(store.instruction.len) == body
            && base.instruction.mnemonic == "lea"
            && matches!(base.instruction.operands.as_slice(),[r,base_mem!("rsp",d,_)]if *r==rbp && u32::try_from(*d)==Ok(bias))
            && mask.instruction.mnemonic == "and"
            && matches!(mask.instruction.operands.as_slice(),[r,Immediate{raw,encoded_bits:8,sign_extended:true}]if *r==rbp && *raw==256-u64::from(alignment)),
        "misaligned GS base"
    );
    ensure!(
        load.instruction.mnemonic == "mov"
            && matches!(load.instruction.operands.as_slice(),[r,base_mem!("rip",disp,64)]if *r==rax && mix.rva.checked_add_signed(*disp)==Some(c.cookie_rva))
            && mix.instruction.mnemonic == "xor"
            && mix.instruction.operands == [rax, rsp]
            && store.instruction.mnemonic == "mov"
            && matches!(store.instruction.operands.as_slice(),[base_mem!("rbp",d,64),r]if *r==rax && u32::try_from(*d)==Ok(c.slot)),
        "invalid aligned GS store"
    );
    ensure!(
        read.instruction.mnemonic == "mov"
            && matches!(read.instruction.operands.as_slice(),[r,base_mem!("rbp",d,64)]if *r==rcx && u32::try_from(*d)==Ok(c.slot))
            && unmix.instruction.mnemonic == "xor"
            && unmix.instruction.operands == [rcx, rsp]
            && check.instruction.flow == Flow::Call
            && a.checked_cookie_slot(u32::try_from(
                check
                    .instruction
                    .direct_target()
                    .context("indirect GS check")?
            )?)? == c.cookie_rva,
        "mismatched aligned GS check"
    );
    for loc in ops {
        let i = &loc.instruction;
        if i.flow == Flow::Call {
            ensure!(
                i.direct_target().is_some()
                    || matches!(i.operands.as_slice(), [base_mem!("rip", _, 64)]),
                "indirect aligned call"
            );
            continue;
        }
        ensure!(
            i.flow == Flow::Next && matches!(i.mnemonic, "lea" | "mov" | "nop"),
            "unexpected aligned instruction"
        );
        if let Some(r) = i.operands.first().copied().and_then(reg_num) {
            ensure!(
                matches!(r, 0 | 1 | 2 | 8..=11) || frame.home_slot(r).is_some(),
                "unpreserved GS register"
            );
        }
        for (j, &op) in i.operands.iter().enumerate() {
            let base_mem!(base, d, bits) = op else {
                ensure!(
                    !matches!(op, Memory { .. }) && !matches!(reg_num(op), Some(4 | 5)),
                    "unexpected GS pointer"
                );
                continue;
            };
            let hi = i64::from(d)
                + if i.mnemonic == "lea" {
                    1
                } else {
                    i64::from(bits.div_ceil(8))
                };
            ensure!(
                match base {
                    "rip" => i.mnemonic == "lea",
                    "rsp" => j == 0 && i.mnemonic == "mov" && d >= 32 && hi <= i64::from(low),
                    "rbp" => d >= 0 && hi <= i64::from(c.slot),
                    _ => false,
                },
                "unowned aligned GS operand"
            );
        }
    }
    Ok(frame)
}
