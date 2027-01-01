//! RBP-anchored FH3 frames with one probed allocation and a distinct
//! outgoing area around each ordinary call. No constant depth is assumed
//! at an exceptional continuation. Both paths restore RSP from RBP.
use super::*;

fn call_space(i: &Decoded, op: &str) -> Option<i64> {
    if i.mnemonic != op || i.flow != Flow::Next || i.modifier.is_some() {
        return None;
    }
    let [
        gpr::RSP,
        Immediate {
            raw,
            encoded_bits: 8,
            sign_extended: true,
        },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    ((32..=112).contains(raw) && raw.is_multiple_of(16)).then_some(*raw as i64)
}

// Keep the signed runtime input, rounding and probe intact. Never derive a
// size from the image initializer. A returning stack-limit probe preserves
// RAX. The decrement is a multiple of 16, including a possible zero. The
// only use of the resulting pointer here is as a call argument.
fn allocation(
    a: &Analyzer<'_>,
    seq: &[&cfg::Located],
    probe: Option<allocate::Probe>,
) -> Result<()> {
    let [load, round, mask, call, sub, arg] = seq else {
        bail!("incomplete FH3 allocation")
    };
    let imm = |l: &cfg::Located, op: &str, value: u64| {
        let i = &l.instruction;
        i.mnemonic == op
            && matches!(i.operands.as_slice(),[gpr::RAX,Immediate{raw,encoded_bits:8,sign_extended:true}] if *raw==value)
    };
    ensure!(
        seq.iter().all(|l| l.instruction.modifier.is_none())
            && load.instruction.mnemonic == "movsxd"
            && matches!(
                load.instruction.operands.as_slice(),
                [gpr::RAX, base_mem!("rip", _, 32)]
            )
            && imm(round, "add", 15)
            && imm(mask, "and", 240)
            && call.instruction.flow == Flow::Call
            && call.instruction.len == 5
            && sub.instruction.mnemonic == "sub"
            && sub.instruction.operands == [gpr::RSP, gpr::RAX]
            && arg.instruction.mnemonic == "mov"
            && matches!(
                arg.instruction.operands.as_slice(),
                [
                    Register {
                        name: "rcx" | "rdx" | "r8" | "r9",
                        bits: 64
                    },
                    gpr::RSP
                ]
            ),
        "invalid FH3 dynamic allocation"
    );
    let at = u32::try_from(
        call.instruction
            .direct_target()
            .context("indirect FH3 probe")?,
    )?;
    let len = arguments::limit_probe_len(a, at).context("unknown FH3 stack probe")?;
    let end = at
        .checked_add(u32::try_from(len)?)
        .context("probe overflow")?;
    ensure!(
        a.rx_code_bytes(at, end).is_some()
            && !a
                .loader_fields()?
                .range(at.saturating_sub(7)..end)
                .any(|(&p, &n)| p.saturating_add(n) > at),
        "mutable FH3 stack probe"
    );
    if let Some(p) = probe {
        let t = p.call.checked_add(5).context("prologue probe overflow")?;
        let delta = i32::try_from(i64::from(at) - i64::from(t))?;
        let raw = a.code_bytes(p.call, t)?;
        ensure!(
            raw[0] == 0xe8 && raw[1..] == delta.to_le_bytes(),
            "different FH3 prologue probe"
        );
    }
    Ok(())
}

pub(super) fn scoped_owner(
    a: &Analyzer<'_>,
    body: Vec<&cfg::Located>,
    frame: &Frame,
    aligned: bool,
    slot: u32,
    resume: Option<u32>,
    probe: Option<allocate::Probe>,
) -> Result<()> {
    let mut outgoing = None;
    let mut returned = false;
    let mut allocated = false;
    let mut resumed = resume.is_none();
    let mut calls = 0;
    let mut n = 0;
    while n < body.len() {
        let loc = body[n];
        let i = &loc.instruction;
        ensure!(i.modifier.is_none(), "modified FH3 owner instruction");
        if Some(loc.rva) == resume {
            ensure!(
                allocated && outgoing.is_none() && !returned && calls >= 2,
                "invalid scoped continuation"
            );
            resumed = true;
        }
        if returned {
            ensure!(
                call_space(i, "add") == outgoing && outgoing.is_some(),
                "missing scoped call release"
            );
            outgoing = None;
            returned = false;
        } else if let Some(space) = call_space(i, "sub") {
            ensure!(outgoing.replace(space).is_none(), "nested outgoing frame");
        } else if i.mnemonic == "movsxd" {
            ensure!(
                !allocated && outgoing.is_none() && calls > 0,
                "unexpected FH3 allocation"
            );
            allocation(a, body.get(n..n + 6).context("short FH3 probe")?, probe)?;
            n += 6;
            allocated = true;
            continue;
        } else if i.flow == Flow::Call {
            ensure!(
                outgoing.is_some()
                    && (i.direct_target().is_some()
                        || matches!(i.operands.as_slice(), [base_mem!("rip", _, 64)])),
                "missing FH3 outgoing area"
            );
            returned = true;
            calls += 1;
        } else {
            ensure!(
                i.flow == Flow::Next && matches!(i.mnemonic, "mov" | "lea" | "nop"),
                "unexpected scoped operation"
            );
            if let Some(r) = i.operands.first().copied().and_then(reg_num) {
                ensure!(
                    matches!(r, 0 | 1 | 2 | 8..=11)
                        || (matches!(r, 6 | 7) && frame.saved.contains(&r)),
                    "changed scoped frame register"
                );
            }
            for (j, &op) in i.operands.iter().enumerate() {
                let Memory {
                    base: Some(base),
                    index: None,
                    segment: None,
                    address_bits: 64,
                    displacement,
                    bits,
                    ..
                } = op
                else {
                    ensure!(
                        !matches!(op, Memory { .. }) && !matches!(reg_num(op), Some(4 | 5)),
                        "unverified scoped address"
                    );
                    continue;
                };
                let lo = i64::from(displacement);
                let hi = lo
                    + if i.mnemonic == "lea" {
                        1
                    } else {
                        i64::from(bits.div_ceil(8))
                    };
                ensure!(
                    match base {
                        "rip" => i.mnemonic == "lea",
                        "rsp" =>
                            j == 0
                                && i.mnemonic == "mov"
                                && lo >= 32
                                && outgoing.is_some_and(|v| hi <= v),
                        "rbx" if aligned => lo >= 0 && hi <= i64::from(slot) - 8,
                        "rbp" if !aligned =>
                            lo + i64::from(frame.frame_offset) >= 0
                                && hi + i64::from(frame.frame_offset) <= i64::from(slot),
                        _ => false,
                    },
                    "unowned scoped frame access"
                );
            }
        }
        n += 1;
    }
    ensure!(
        outgoing.is_none() && !returned && resumed && allocated && calls >= 2,
        "incomplete scoped owner"
    );
    Ok(())
}
