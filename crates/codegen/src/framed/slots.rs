//! Track defined bytes in fixed Win64 stack slots. Offsets are relative
//! to entry RSP. The return address and saved-register area are private.
use super::*;
use Operand::*;

#[derive(Debug)]
pub(super) struct StackBounds;
impl std::fmt::Display for StackBounds {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("stack access overlaps protected or undeclared bytes")
    }
}
impl std::error::Error for StackBounds {}

pub(super) fn memory_operand(i: &Decoded) -> Option<Operand> {
    i.operands
        .iter()
        .copied()
        .find(|op| matches!(op,Memory{bits,..} if *bits!=0))
}

/// A locked OR with zero preserves each input byte. Its result flags can
/// depend on the old contents. Follow straight-line successors until a
/// full overwrite or a Win64 call boundary, where arithmetic flags are volatile.
pub(super) fn identity_barrier(i: &Decoded) -> bool {
    i.modifier == Some("lock")
        && i.mnemonic == "or"
        && matches!(
            i.operands.as_slice(),
            [
                base_mem!("rsp", 0, 8 | 16 | 32 | 64),
                Immediate { raw: 0, .. }
            ]
        )
}
// A register operand alone is never evidence that a locked OR is an identity.
fn barrier_source(i: &Decoded) -> Option<u8> {
    if i.modifier != Some("lock") || i.mnemonic != "or" {
        return None;
    }
    match i.operands.as_slice() {
        [base_mem!("rsp", 0, 32 | 64), src @ Register { .. }] => {
            reg_num(*src).filter(|&r| nonvolatile(r))
        }
        _ => None,
    }
}

// Track only Win64 nonvolatile GPRs. Even a partial write kills the whole
// fact. A 32-bit self-XOR or self-SUB zeroes the upper half as well.
pub(super) fn transfer_zero(mut state: u16, i: &Decoded) -> u16 {
    // String MOVSD shares its spelling with the scalar SSE move but
    // implicitly advances RSI and RDI.
    if i.repeat_width().is_some() {
        return 0;
    }
    if i.is_prefetch()
        || matches!(i.flow, Flow::Call | Flow::Conditional | Flow::Jump)
        || matches!(i.mnemonic, "test" | "cmp" | "push" | "nop" | "bt")
    {
        return state;
    }
    if !(ops::integer(i.mnemonic)
        || ops::scalar_sse(i.mnemonic)
        || vector_move(i.mnemonic)
        || vector_compute(i.mnemonic)
        || matches!(
            i.mnemonic,
            "pop" | "imul" | "mul" | "div" | "idiv" | "cdq" | "cqo"
        )
        || i.mnemonic.starts_with("cmov")
        || i.mnemonic.starts_with("set"))
    {
        return 0;
    }
    if let Some(&dst) = i.operands.first()
        && let Some(r) = reg_num(dst).filter(|&r| nonvolatile(r))
    {
        let copied_zero = matches!((i.mnemonic, i.operands.as_slice()),
            ("mov",[_,src @ Register{bits:32|64,..}]) if reg_num(*src).is_some_and(|id| state & (1<<id)!=0));
        state &= !(1 << r);
        if matches!(dst, Register { bits: 32 | 64, .. })
            && (copied_zero
                || (matches!(i.mnemonic, "xor" | "sub") && i.operands.get(1) == Some(&dst)))
        {
            state |= 1 << r;
        }
    }
    state
}

pub(super) fn proven_barriers(g: &cfg::Graph, f: &Function) -> BTreeSet<u32> {
    proven_zero_sources(g, f, barrier_source)
}

// A zero source makes AND a constant-producing update, not an identity
// barrier. The caller must retain both memory events and verify the slot.
pub(super) fn zero_updates(g: &cfg::Graph, f: &Function) -> BTreeSet<u32> {
    proven_zero_sources(g, f, |i| {
        if i.flow != Flow::Next || i.modifier.is_some() || i.mnemonic != "and" {
            return None;
        }
        match i.operands.as_slice() {
            [
                Memory {
                    bits,
                    index: None,
                    address_bits: 64,
                    segment: None,
                    ..
                },
                src @ Register {
                    bits: width @ (8 | 16 | 32 | 64),
                    ..
                },
            ] if bits == width => reg_num(*src).filter(|&r| nonvolatile(r)),
            _ => None,
        }
    })
}

fn proven_zero_sources(
    g: &cfg::Graph,
    f: &Function,
    source: fn(&Decoded) -> Option<u8>,
) -> BTreeSet<u32> {
    let mut proven = BTreeSet::new();
    if !g.instructions().any(|l| source(&l.instruction).is_some()) {
        return proven;
    }
    let mut flow = Worklist::new(g.range.begin_rva, 0u16, |old, new| {
        let before = *old;
        *old &= *new;
        before != *old
    });
    while let Some(at) = flow.pop() {
        let Ok(n) = g.blocks.binary_search_by_key(&at, |b| b.begin_rva) else {
            return BTreeSet::new();
        };
        let Some(block) = f.blocks.get(&at) else {
            return BTreeSet::new();
        };
        let mut state = flow.state(at);
        for l in &g.blocks[n].instructions {
            if let Some(r) = source(&l.instruction) {
                // A later predecessor or backedge can revoke an earlier proof.
                if state & (1 << r) != 0 {
                    proven.insert(l.rva);
                } else {
                    proven.remove(&l.rva);
                }
            }
            state = transfer_zero(state, &l.instruction);
        }
        for edge in block.exit.edges(None) {
            flow.send(edge.rva, &state);
        }
    }
    proven
}

pub(super) fn flags_unused(g: &cfg::Graph, at: u32, pc: u32) -> bool {
    flags_dead(g, at, pc, false)
}

fn flags_dead(g: &cfg::Graph, at: u32, pc: u32, leaf: bool) -> bool {
    let mut block = at;
    let mut after = Some(pc);
    let mut seen = BTreeSet::new();
    while seen.insert(block) {
        let Ok(index) = g.blocks.binary_search_by_key(&block, |b| b.begin_rva) else {
            return false;
        };
        let b = &g.blocks[index];
        for item in &b.instructions {
            if after.is_some_and(|x| item.rva <= x) {
                continue;
            }
            let i = &item.instruction;
            match i.flow {
                Flow::Call => return true,
                Flow::Jump => break,
                Flow::Next => match i.mnemonic {
                    "cmp" | "test" | "xor" | "or" | "and" | "add" | "sub" | "neg"
                    | "cmpxchg" | "xadd" | "popcnt" | "comisd"
                    | "comiss" | "ucomisd" | "ucomiss" | "vucomiss" | "vucomisd" => return true,
                    // A nonzero, in-range logical shift consumes no flag.
                    // Its arithmetic flags are written or undefined. A
                    // count masked to zero would preserve the old flags.
                    "shr" if leaf && matches!(i.operands.as_slice(),
                        [Register {bits: width @ (32 | 64), ..}, Immediate {raw, ..}]
                            if *raw > 0 && *raw < u64::from(*width)) => return true,
                    // These SIMD instructions leave EFLAGS untouched. A
                    // later flag consumer must still reject the proof.
                    name if vector_move(name) || vector_compute(name) || ops::scalar_sse(name) => {}
                    "nop" | "mov" | "movzx" | "movsx" | "movsxd" | "lea" | "pop"
                    // These operations do not consume incoming arithmetic
                    // flags. Keep walking even for a possibly zero shift:
                    // only a later definite overwrite or call ends the proof.
                    | "inc" | "dec" | "not" | "bswap" | "cdq" | "cqo" | "xchg"
                    | "rol" | "ror" | "shlx" | "shrx" | "sarx" | "rorx" | "cdqe" | "cwde" | "cbw" | "shl" | "shr" | "sar" | "imul" | "mul" => {}
                    _ => return false,
                },
                _ => return false,
            }
        }
        let [edge] = b.edges.as_slice() else {
            return false;
        };
        if edge.resolution != cfg::Resolution::Block {
            return false;
        }
        let Some(next) = edge.target_rva.and_then(|v| u32::try_from(v).ok()) else {
            return false;
        };
        block = next;
        after = None;
    }
    false
}

// In an unframed leaf the byte at [RSP] belongs to the return PC.
// The only permitted touch is an exact LOCK OR byte [RSP],0 with
// dead flags. No byte is made available as a value or initialized slot.
// Fixed relocation separately rechecks instruction bytes and CFG edges.
pub(super) fn leaf_barrier(
    g: &cfg::Graph,
    block: &cfg::Block,
    f: &Function,
    loc: &cfg::Located,
) -> Option<Access> {
    let i = &loc.instruction;
    if i.len != 5
        || !identity_barrier(i)
        || !matches!(
            i.operands.as_slice(),
            [
                base_mem!("rsp", 0, 8),
                Immediate {
                    encoded_bits: 8,
                    ..
                }
            ]
        )
        || !flags_dead(g, block.begin_rva, loc.rva, true)
    {
        return None;
    }
    let mut effects = f
        .blocks
        .get(&block.begin_rva)?
        .ordered_effects()
        .filter(|(at, _, _)| *at == loc.rva);
    let atomic = ir::RangeTag::Atomic(ir::Atomic::Or);
    if !matches!(effects.next(),Some((_,Some(ir::Type::I8),ir::MemoryEffect::Read{range,..})) if range==atomic)
        || !matches!(effects.next(),Some((_,_,ir::MemoryEffect::Write{range,..})) if range==atomic)
        || effects.next().is_some()
    {
        return None;
    }
    Some(Access {
        source_rva: loc.rva,
        entry_offset: 0,
        bytes: 1,
        read: true,
        write: true,
        preserves_bytes: true,
    })
}

fn vector_move(name: &str) -> bool {
    matches!(name, "movlpd" | "movhpd") || caller_vector_move(name)
}
pub(super) fn caller_vector_move(name: &str) -> bool {
    matches!(
        name,
        "movss"
            | "movsd"
            | "movd"
            | "movq"
            | "movaps"
            | "movups"
            | "movdqa"
            | "movdqu"
            | "movapd"
            | "movupd"
            | "movhps"
            | "movlps"
            | "movddup"
    )
}

// Outgoing argument inference has its own whitelist. A new lane
// lowering is not, on its own, a proof about a different caller frame.
pub(super) fn vector_compute(name: &str) -> bool {
    matches!(
        name,
        "sqrtss"
            | "rsqrtss"
            | "rcpss"
            | "rsqrtps"
            | "rcpps"
            | "sqrtsd"
            | "hsubpd"
            | "pshufhw"
            | "pmaddwd"
            | "pmullw"
            | "hsubps"
            | "cvtdq2pd"
            | "packsswb"
            | "psubusw"
            | "pmaxub"
            | "lddqu"
            | "haddpd"
            | "haddps"
            | "pminub"
            | "phminposuw"
            | "ptest"
            | "palignr"
            | "blendvps"
            | "insertps"
            | "roundps"
            | "packusdw"
            | "packssdw"
            | "cvttps2dq"
            | "cvtps2pd"
            | "pslldq"
    ) || caller_vector_compute(name)
        || matches!(name, |"addps"| "addpd"
            | "subps"
            | "subpd"
            | "mulps"
            | "mulpd"
            | "divps"
            | "divpd"
            | "minps"
            | "minpd"
            | "maxps"
            | "maxpd"
            | "cvtdq2ps"
            | "cvttpd2dq"
            | "cvtpd2ps"
            | "movshdup"
            | "movsldup"
            | "packuswb"
            | "andps"
            | "orps"
            | "orpd"
            | "andnps"
            | "andnpd"
            | "cmpss"
            | "cmpsd"
            | "cmpps"
            | "cmppd"
            | "unpcklps"
            | "unpckhps"
            | "movlhps")
}

pub(super) fn caller_vector_compute(name: &str) -> bool {
    matches!(
        name,
        "pmovsxbw"
            | "pmovsxbd"
            | "pmovsxbq"
            | "pmovsxwd"
            | "pmovsxwq"
            | "pmovsxdq"
            | "pmovzxbw"
            | "pmovzxbd"
            | "pmovzxbq"
            | "pmovzxwd"
            | "pmovzxwq"
            | "pmovzxdq"
            | "pextrb"
            | "pextrd"
            | "pextrq"
            | "extractps"
            | "pinsrb"
            | "pinsrd"
            | "pinsrq"
            | "pshufb"
            | "cvtps2dq"
            | "cvtpd2dq"
            | "phaddd"
            | "phsubd"
            | "cvtss2si"
            | "cvtsd2si"
            | "paddsb"
            | "paddsw"
            | "paddusb"
            | "paddusw"
            | "psubsb"
            | "psubsw"
            | "psubusb"
            | "pavgb"
            | "pavgw"
            | "pmaxsb"
            | "pminsb"
            | "pminsw"
            | "pmaxsw"
            | "pminuw"
            | "pmaxuw"
            | "pminsd"
            | "pmaxsd"
            | "pminud"
            | "pmaxud"
            | "pmulld"
            | "pmulhw"
            | "pmulhuw"
            | "pmulhrsw"
            | "pmuldq"
            | "psadbw"
            | "pmaddubsw"
            | "pabsb"
            | "pabsw"
            | "pabsd"
            | "addsubps"
            | "addsubpd"
            | "sqrtps"
            | "sqrtpd"
            | "blendps"
            | "blendpd"
            | "pblendw"
            | "pcmpgtw"
            | "pxor"
            | "xorps"
            | "xorpd"
            | "paddd"
            | "paddq"
            | "pcmpeqb"
            | "pcmpgtb"
            | "pcmpgtd"
            | "pandn"
            | "pmuludq"
            | "shufps"
            | "pextrw"
            | "pinsrw"
            | "pcmpeqw"
            | "pcmpeqd"
            | "punpcklbw"
            | "punpcklwd"
            | "punpckldq"
            | "punpcklqdq"
            | "punpckhbw"
            | "punpckhwd"
            | "punpckhdq"
            | "punpckhqdq"
            | "unpckhpd"
            | "pmovmskb"
            | "movmskps"
            | "movmskpd"
            | "pshufd"
            | "movhlps"
            | "shufpd"
            | "pshuflw"
            | "unpcklpd"
            | "psrldq"
            | "psrlq"
            | "psllq"
            | "paddb"
            | "paddw"
            | "psubb"
            | "psubw"
            | "psubd"
            | "psubq"
            | "pand"
            | "por"
            | "andpd"
            | "psllw"
            | "psrlw"
            | "psraw"
            | "pslld"
            | "psrld"
            | "psrad"
    )
}

// Locked updates through a general base register are observable read/write
// events. Never classify one as a private-slot store or identity barrier.
pub(super) fn locked_update(i: &Decoded) -> bool {
    if i.modifier != Some("lock") || i.flow != Flow::Next {
        return false;
    }
    let [base_mem!(base, _, bits), rest @ ..] = i.operands.as_slice() else {
        return false;
    };
    if matches!(*base, "rbp" | "rsp" | "rip") || !matches!(bits, 8 | 16 | 32 | 64) {
        return false;
    }
    match (i.mnemonic, rest) {
        ("inc" | "dec", []) => true,
        ("xadd" | "add" | "sub" | "and" | "xor", [Register { bits: w, .. }]) => w == bits,
        ("add" | "sub" | "and" | "xor", [Immediate { .. }]) => true,
        _ => false,
    }
}

// A SIB index changes the address, not the bit number. The immediate
// must stay inside the selected word. Stack-derived bases and indices
// are still checked by the relocated frame's origin walk.
pub(super) fn indexed_bit_word(i: &Decoded) -> bool {
    matches!(i.mnemonic, "bt" | "bts" | "btr" | "btc")
        && i.modifier.is_none()
        && matches!(i.operands.as_slice(), [
            Memory {
                bits: bits @ (16 | 32 | 64), address_bits: 64, segment: None,
                base: Some(base), index: Some(index), ..
            },
            Immediate { encoded_bits: 8, raw, .. }
        ] if *raw < u64::from(*bits)
            && !matches!(*base, "rsp" | "rbp" | "rip")
            && !matches!(*index, "rsp" | "rbp"))
}

pub(super) fn bit_string(i: &Decoded) -> bool {
    i.flow == Flow::Next
        && i.modifier.is_none()
        && matches!(i.mnemonic, "bt" | "bts" | "btr" | "btc")
        && matches!(
            i.operands.as_slice(),
            [base_mem!("rsp", _, 64), Register { bits: 64, .. }]
        )
}

/// A 32-bit mask zero-extends the index. A 64-bit bias then gives the
/// signed interval [-bias, mask-bias]. Require both producers in the
/// same basic block. A signed bit string uses floor division, even for
/// negative indices. The footprint includes every possibly touched word.
pub(super) fn home_bits(
    frame: &Frame,
    prior: &[cfg::Located],
    loc: &cfg::Located,
) -> Result<Access> {
    let i = &loc.instruction;
    let [base_mem!("rsp", disp, 64), index] = i.operands.as_slice() else {
        bail!("bit string operands")
    };
    let [.., mask, bias] = prior else {
        bail!("missing bit index bound")
    };
    let positive = |inst: &Decoded, name: &str, width| -> Option<i64> {
        let [
            dst @ Register { bits, .. },
            Immediate {
                raw, encoded_bits, ..
            },
        ] = inst.operands.as_slice()
        else {
            return None;
        };
        if inst.mnemonic != name
            || inst.modifier.is_some()
            || inst.flow != Flow::Next
            || *bits != width
            || reg_num(*dst) != reg_num(*index)
        {
            return None;
        }
        match encoded_bits {
            8 if *raw <= 127 => Some(*raw as i64),
            32 if *raw <= i32::MAX as u64 => Some(*raw as i64),
            _ => None,
        }
    };
    let limit = positive(&mask.instruction, "and", 32).context("unknown bit index mask")?;
    let bias = positive(&bias.instruction, "sub", 64).context("unknown bit index bias")?;
    let base = i64::from(*disp) - i64::from(frame.size());
    let lo = base + (-bias).div_euclid(64) * 8;
    let hi = base + (limit - bias).div_euclid(64) * 8 + 8;
    ensure!(lo >= 8 && hi <= 40, StackBounds);
    Ok(Access {
        source_rva: loc.rva,
        entry_offset: lo as i32,
        bytes: (hi - lo) as u16,
        read: true,
        write: i.mnemonic != "bt",
        preserves_bytes: false,
    })
}

pub(super) fn locked_stack(i: &Decoded) -> bool {
    i.modifier == Some("lock")
        && i.flow == Flow::Next
        && matches!(i.mnemonic, "xadd" | "cmpxchg")
        && matches!(i.operands.as_slice(),
            [base_mem!("rsp", offset, bits @ (32 | 64)), Register { bits: width, .. }] if bits==width && offset % (i32::from(*bits)/8) == 0)
}

pub(super) fn access(
    frame: &Frame,
    item: &cfg::Located,
    argc: u8,
    allow_buffers: bool,
    independent: bool,
) -> Result<Option<Access>> {
    // Frameless independent leaves cannot hold a private stack alias or
    // save a nonvolatile vector. Reuse the full-width slot checks for this
    // register-only family and external, typed packed comparisons.
    let i = &item.instruction;
    if independent
        && frame.size() == 0
        && frame.frame_pointer.is_none()
        && frame.prologue.is_empty()
        && i.modifier.is_none()
        && i.flow == Flow::Next
        && (matches!(i.mnemonic, "vzeroupper" | "vpmovmskb")
            || (matches!(i.mnemonic, "vpxor" | "vxorps" | "vpcmpeqb" | "vpcmpeqw")
                && matches!(
                    i.operands.first(),
                    Some(Register {
                        bits: 128 | 256,
                        ..
                    })
                )))
    {
        return relocated_access(frame, item, argc);
    }
    access_mode(
        frame,
        item,
        argc,
        allow_buffers,
        independent,
        Layout::Compact,
    )
}

pub(super) fn home_call_access(
    frame: &Frame,
    item: &cfg::Located,
    argc: u8,
) -> Result<Option<Access>> {
    access_mode(frame, item, argc, true, true, Layout::HomeCalls)
}

pub(super) fn fixed_access(frame: &Frame, item: &cfg::Located, argc: u8) -> Result<Option<Access>> {
    access_mode(frame, item, argc, true, true, Layout::Fixed)
}

#[derive(PartialEq)]
enum Layout {
    Compact,
    HomeCalls,
    Fixed,
    Relocated,
}

pub(super) fn relocated_access(
    frame: &Frame,
    item: &cfg::Located,
    argc: u8,
) -> Result<Option<Access>> {
    let i = &item.instruction;
    // VZEROUPPER touches no memory or nonvolatile XMM bits. Preserve its
    // SSA effect even when scheduled before the first frame release.
    if i.flow == Flow::Next
        && i.modifier.is_none()
        && i.mnemonic == "vzeroupper"
        && i.operands.is_empty()
    {
        return Ok(None);
    }
    if i.flow == Flow::Next && matches!(i.modifier, None | Some("evex" | "evex.store")) {
        // The independent slot lifter has already checked lane widths, upper
        // lane effects and alignment. Do not infer new caller argument rules.
        if matches!(
            i.mnemonic,
            "vmovups"
                | "vmovaps"
                | "vmaxps"
                | "vmovntps"
                | "vmovntdq"
                | "vmaxph"
                | "vxorps"
                | "vbroadcastss"
                | "vfmadd132ps"
                | "vfmadd213ps"
                | "vfmadd231ps"
                | "vfmsub213ps"
                | "vfmsub231ps"
                | "vfnmadd213ps"
                | "vfnmadd231ps"
                | "vandps"
                | "vorps"
                | "vmulps"
                | "vaddps"
                | "vsubps"
                | "vdivps"
                | "vpbroadcastd"
                | "vpaddd"
                | "vtestps"
                | "vpcmpeqb"
                | "vpcmpeqw"
                | "vpbroadcastq"
                | "vextracti128"
                | "vcmpps"
                | "vblendvps"
                | "vpslld"
                | "vpsrad"
                | "vroundps"
                | "vcvttps2dq"
                | "vcvtdq2ps"
        ) || (matches!(i.mnemonic, "vmovdqu" | "vmovdqa")
            && matches!(
                i.operands.as_slice(),
                [Register { bits: 256, .. }, Memory { bits: 256, .. }]
                    | [Memory { bits: 256, .. }, Register { bits: 256, .. }]
            ))
            || (matches!(i.mnemonic, "vpxor" | "vpor" | "vpand" | "vpcmpeqq")
                && matches!(i.operands.first(), Some(Register { bits: 256, .. })))
        {
            let ops = i.operands.as_slice();
            let valid = match (i.mnemonic, ops) {
                ("vmovups" | "vmovaps", [_, _]) => true,
                ("vmovdqu" | "vmovdqa", [Register { bits: 256, .. }, Memory { bits: 256, .. }]) => {
                    i.modifier.is_none()
                }
                ("vmovdqu", [base_mem!("rsp", _, 256), Register { bits: 256, .. }]) => {
                    i.modifier.is_none()
                }
                ("vpbroadcastq", [Register { bits: 256, .. }, base_mem!("rip", _, 64)]) => {
                    i.modifier.is_none()
                }
                (
                    "vpcmpeqb" | "vpcmpeqw" | "vpcmpeqq" | "vpxor" | "vpor" | "vpand",
                    [
                        Register {
                            bits: width @ (128 | 256),
                            ..
                        },
                        Register { bits: lhs, .. },
                        Register { bits: rhs, .. } | Memory { bits: rhs, .. },
                    ],
                ) => i.modifier.is_none() && width == lhs && lhs == rhs,
                (
                    "vextracti128",
                    [
                        Register { bits: 128, .. },
                        Register { bits: 256, .. },
                        Immediate {
                            encoded_bits: 8, ..
                        },
                    ],
                ) => i.modifier.is_none(),
                ("vtestps" | "vcvtdq2ps" | "vcvttps2dq", [Register { .. }, _]) => true,
                ("vblendvps", [Register { .. }, Register { .. }, _, Register { .. }]) => true,
                (
                    "vcmpps",
                    [
                        Register { .. },
                        Register { .. },
                        _,
                        Immediate { raw: 0..=7, .. },
                    ],
                ) => true,
                (
                    "vpslld" | "vpsrad" | "vroundps",
                    [
                        Register { .. },
                        _,
                        Immediate {
                            encoded_bits: 8, ..
                        },
                    ],
                ) => true,
                (
                    "vmaxps" | "vmaxph" | "vxorps" | "vfmadd132ps" | "vfmadd213ps" | "vfmadd231ps"
                    | "vfmsub213ps" | "vfmsub231ps" | "vfnmadd213ps" | "vfnmadd231ps" | "vandps"
                    | "vorps" | "vmulps" | "vaddps" | "vsubps" | "vdivps" | "vpaddd",
                    [Register { .. }, Register { .. }, _],
                ) => true,
                (
                    "vbroadcastss" | "vpbroadcastd",
                    [
                        Register { .. },
                        Register { bits: 128, .. } | Memory { bits: 32, .. },
                    ],
                ) => true,
                ("vmovntps" | "vmovntdq", [Memory { .. }, Register { .. }]) => {
                    i.is_streaming_store()
                }
                _ => false,
            };
            ensure!(valid, "masked or invalid vector operation");
            if frame.restore(i).is_some() {
                return Ok(None);
            }
            if i.mnemonic != "vtestps"
                && let Register { name, bits } = ops[0]
            {
                let prefix = match bits {
                    128 => "xmm",
                    256 => "ymm",
                    512 => "zmm",
                    _ => bail!("invalid packed width"),
                };
                let reg = name
                    .strip_prefix(prefix)
                    .and_then(|s| s.parse::<u8>().ok())
                    .context("invalid vector register")?;
                ensure!(
                    reg < 6
                        || (i.modifier == Some("evex") && (16..32).contains(&reg))
                        || frame.xmm_saves().any(|(r, _)| r == reg),
                    "unpreserved vector destination"
                );
            }
            if let Some(mem) = memory_operand(i) {
                // Accept only contiguous private spills. Preserve the full
                // footprint for initialization and alias analysis, including
                // arithmetic reads folded into a vector instruction.
                if let base_mem!("rsp", disp, 256) = mem
                    && i.modifier.is_none()
                    && matches!(i.mnemonic, "vmovups" | "vmulps" | "vmovdqu")
                {
                    let start = disp
                        .checked_sub(frame.size())
                        .context("stack spill offset")?;
                    let end = start.checked_add(32).context("stack spill overflow")?;
                    ensure!(
                        frame.owns_local(start, end),
                        "vector spill outside private frame"
                    );
                    let write = matches!(ops[0], Memory { .. });
                    return Ok(Some(Access {
                        source_rva: item.rva,
                        entry_offset: start,
                        bytes: 32,
                        preserves_bytes: false,
                        read: !write,
                        write,
                    }));
                }
                // The selected RIP-relative relocation must retain its image
                // target. This authorizes reads only, never image writes.
                if matches!(
                    (i.mnemonic, mem),
                    ("vbroadcastss" | "vpbroadcastd", base_mem!("rip", _, 32))
                        | ("vpbroadcastq", base_mem!("rip", _, 64))
                ) {
                    return Ok(None);
                }
                // RBP is an ordinary preserved base/index when its push is
                // unwind-backed and the function has no frame register.
                // Fixed slot verification still checks derived frame aliases.
                let external = |r: &str| match r {
                    "rsp" | "rip" => false,
                    "rbp" => {
                        frame.frame_pointer.is_none()
                            && frame.saved.contains(&5)
                            && !i.is_streaming_store()
                    }
                    _ => true,
                };
                ensure!(
                    matches!(mem,
                    Memory {address_bits: 64, segment: None, base: Some(base), index, bits, ..}
                    if (matches!(bits,128|256|512)
                        || (bits==32 && matches!(i.mnemonic,"vbroadcastss"|"vpbroadcastd"|"vfmadd132ps"|"vfmadd213ps"|"vfmadd231ps")))
                        && external(base) && index.is_none_or(external)),
                    "unsupported vector address"
                );
            }
            return Ok(None);
        }
    }
    access_mode(frame, item, argc, true, true, Layout::Relocated)
}

fn access_mode(
    frame: &Frame,
    item: &cfg::Located,
    argc: u8,
    allow_buffers: bool,
    independent: bool,
    layout: Layout,
) -> Result<Option<Access>> {
    let fixed = matches!(layout, Layout::Fixed | Layout::Relocated);
    let i = &item.instruction;
    if independent
        && (i.repeat_width().is_some() || (layout == Layout::Relocated && i.scan_width().is_some()))
    {
        let saved = |r| {
            frame.saved.contains(&r)
                || (layout == Layout::Relocated && frame.home_slot(r).is_some())
        };
        ensure!(
            saved(7) && (!i.mnemonic.starts_with("movs") || saved(6)),
            "unpreserved REP register"
        );
        return Ok(None);
    }
    // Direct stack atomics retain a precise read AND write footprint.
    // The compact verifier checks bounds, initialization, and the decoded
    // LOCK stream. Never infer a general pointer or relax fixed layout.
    let stack_atomic = independent && !fixed && locked_stack(i);
    let update = independent && !fixed && locked_update(i);
    let cas = independent
        && i.modifier == Some("lock")
        && i.mnemonic == "cmpxchg"
        && matches!(i.operands.as_slice(), [base_mem!(base, _, 32), Register { bits: 32, .. }] if !matches!(*base,"rsp"|"rbp"));
    // Retain the locked RMW and both stack events, even for OR with zero.
    ensure!(
        i.modifier.is_none()
            || cas
            || stack_atomic
            || update
            || (independent && identity_barrier(i))
            || (fixed && barrier_source(i).is_some())
            || (independent
                && i.modifier == Some("lock")
                && i.mnemonic == "or"
                && matches!(
                    i.operands.as_slice(),
                    [Memory { bits: 64, .. }, Immediate { raw: 0, .. }]
                )),
        "modified operation"
    );
    // A memory-indirect CALL reads its operand before it changes RSP.
    // Both selectors use the same local-slot footprint.
    if !fixed
        && independent
        && i.flow == Flow::Call
        && let Some(Memory { base, index, .. }) = memory_operand(i)
    {
        if base == Some("rbp")
            && index.is_none()
            && frame.frame_pointer.is_none()
            && matches!(i.operands.as_slice(), [base_mem!("rbp", _, 64)])
        {
            // The compact frame walk checks that no stack address can
            // reach this register before accepting the call.
            return Ok(None);
        }
        if base == Some("rsp") && index.is_none() {
            return super::fixed::call_slot(frame, item, argc).map(Some);
        }
        ensure!(
            ![base, index]
                .into_iter()
                .flatten()
                .any(|r| matches!(r, "rsp" | "esp" | "rbp" | "ebp")),
            "stack call needs fixed verification"
        );
    }
    if i.is_prefetch() || (independent && i.flow == Flow::Call) {
        return Ok(None);
    }
    if i.flow != Flow::Next {
        ensure!(
            matches!(i.flow, Flow::Conditional | Flow::Jump | Flow::Call)
                && i.direct_target().is_some(),
            "nonlocal transfer"
        );
        return Ok(None);
    }
    // MXCSR transfers need both ordered processor effects and checked stack accesses.
    let snapshot = layout == Layout::Relocated
        && matches!(i.mnemonic, "stmxcsr" | "ldmxcsr" | "vstmxcsr" | "vldmxcsr")
        && matches!(i.operands.as_slice(), [base_mem!("rsp", _, 32)]);
    if layout == Layout::Relocated
        && i.is_system_effect()
        && !matches!(i.mnemonic, "stmxcsr" | "ldmxcsr" | "vstmxcsr" | "vldmxcsr")
    {
        return Ok(None);
    }
    if layout == Layout::Relocated && i.is_streaming_store() {
        ensure!(
            matches!(i.operands.as_slice(),
            [Memory { address_bits: 64, segment: None, base: Some(base), index, .. }, Register { .. }]
            if !matches!(*base, "rsp" | "rbp" | "rip")
                && !matches!(index, Some("rsp" | "rbp" | "rip"))),
            "unsupported streaming destination"
        );
        return Ok(None);
    }
    // LFENCE has an ordered SSA effect but no frame operand. The
    // relocation verifier checks the original instruction at the same
    // slot. Keep the earlier compact and fixed choices unchanged.
    let compact_home = layout == Layout::HomeCalls;
    if matches!(layout, Layout::HomeCalls | Layout::Relocated)
        && i.mnemonic == "lfence"
        && i.modifier.is_none()
        && i.operands.is_empty()
    {
        return Ok(None);
    }
    let compact_register = independent
        && !fixed
        && matches!(
            (i.mnemonic, i.operands.as_slice()),
            (
                "rcl" | "rcr",
                [
                    Register { .. },
                    Register { name: "cl", .. } | Immediate { .. }
                ]
            ) | ("lahf", [])
        );
    let divisor = independent
        && matches!(i.mnemonic, "div" | "idiv")
        && (matches!(
            i.operands.as_slice(),
            [Register { bits: 32 | 64, .. } | Memory { bits: 32 | 64, .. }]
        ) || (!fixed && matches!(i.operands.as_slice(), [Register { bits: 8 | 16, .. }])));
    let extract = layout == Layout::Relocated && matches!(i.mnemonic, "vpextrq" | "vpextrd");
    // VEX XMM slots use the same byte footprint and preserved-register
    // checks as scalar SSE. The lifter validates lanes and upper clearing.
    let xmm_slot = fixed
        && i.modifier.is_none()
        && matches!(
            i.mnemonic,
            "vmovsd"
                | "vmovapd"
                | "vmovdqa"
                | "vmovd"
                | "vmovq"
                | "vcomisd"
                | "vcomiss"
                | "vcmpsd"
                | "vroundsd"
                | "vmovlhps"
                | "vhaddpd"
                | "vcvttpd2dq"
                | "vfmadd132pd"
                | "vmovss"
                | "vorps"
                | "vpsrad"
                | "vcvtss2si"
                | "vcvtps2pd"
                | "vcvtsd2ss"
                | "vcvtss2sd"
                | "vpmovsxdq"
                | "vmovdqu"
                | "vmovaps"
                | "vpsrldq"
                | "vpsrld"
                | "vpslld"
                | "vandps"
                | "vcvtdq2ps"
                | "vpaddd"
                | "vshufps"
                | "vsubss"
                | "vmulss"
                | "vdivss"
                | "vfmadd213ss"
                | "vfmadd231ss"
                | "vfmsub213ss"
                | "vandnpd"
                | "vpcmpeqq"
                | "vcvtsi2ss"
                | "vaddss"
                | "vpshufd"
                | "vpunpckldq"
                | "vunpcklpd"
                | "vaddpd"
                | "vmulpd"
                | "vcvttsd2si"
                | "vaddsd"
                | "vsubsd"
                | "vmulsd"
                | "vdivsd"
                | "vfmadd132sd"
                | "vfmadd213sd"
                | "vfmadd231sd"
                | "vfmsub132sd"
                | "vfmsub213sd"
                | "vfmsub231sd"
                | "vfnmadd132sd"
                | "vfnmadd213sd"
                | "vfnmadd231sd"
                | "vpand"
                | "vpor"
                | "vpxor"
                | "vandpd"
                | "vorpd"
                | "vxorpd"
                | "vpsrlq"
                | "vpsllq"
                | "vpsubd"
                | "vpsubq"
                | "vpaddq"
                | "vcvtdq2pd"
                | "vcvtpd2dq"
        )
        && (!matches!(i.mnemonic, "vmovdqu" | "vmovaps")
            || matches!(i.operands.first(), Some(Register { bits: 128, .. })))
        && !i.operands.iter().any(|op| {
            matches!(
                op,
                Register {
                    bits: 256 | 512,
                    ..
                } | Memory {
                    bits: 256 | 512,
                    ..
                }
            )
        });
    let scalar = independent
        && (xmm_slot
            || ops::scalar_sse(i.mnemonic)
            || extract
            || (layout == Layout::Relocated
                && matches!(
                    i.mnemonic,
                    "vucomiss" | "vucomisd" | "vmovmskps" | "vmovmskpd" | "vpmovmskb"
                )));
    ensure!(
        (ops::integer(i.mnemonic)
            || matches!(i.mnemonic, "test" | "cmp" | "imul" | "cdqe" | "nop"))
            || i.mnemonic.starts_with("cmov")
            || i.mnemonic.starts_with("set")
            || (independent
                && matches!(i.mnemonic, "bt" | "bts" | "btr" | "btc")
                && (matches!(i.operands.first(), Some(Register { .. }))
                    // A register index selects a signed bit string and can
                    // move the access outside the decoded memory operand.
                    || ((layout == Layout::Relocated || compact_home)
                        && i.modifier.is_none()
                        && matches!(i.operands.as_slice(),
                            [Memory {bits: bits @ (16 | 32 | 64), address_bits: 64, base: Some(_), index: None, segment: None, .. },
                             Immediate {encoded_bits:8,raw,..}] if *raw < u64::from(*bits)))
                    || (layout == Layout::Relocated && indexed_bit_word(i))))
            || (independent
                && matches!(
                    i.mnemonic,
                    "shlx" | "shrx" | "sarx" | "rorx" | "xchg" | "shld" | "shrd"
                ))
            || cas
            || stack_atomic
            || update
            || snapshot
            || (layout == Layout::Relocated && i.mnemonic == "pcmpistri")
            || divisor
            || (layout == Layout::Relocated
                && i.mnemonic == "rcr"
                && i.modifier.is_none()
                && matches!(
                    i.operands.as_slice(),
                    [Register { bits: 32, .. }, Operand::Constant { value: 1 }]
                ))
            || compact_register
            || scalar
            || (independent
                && matches!(i.mnemonic, "cbw" | "cwde" | "cwd" | "cdq" | "cqo" | "mul"))
            || (independent && (vector_move(i.mnemonic) || vector_compute(i.mnemonic))),
        "unsupported body operation {}",
        i.mnemonic
    );
    if i.mnemonic == "nop" {
        return Ok(None);
    }
    if independent && frame.restore(i).is_some() {
        return Ok(None);
    }
    // Only an unwind-backed save can authorize a nonvolatile destination.
    if !matches!(
        i.mnemonic,
        "comiss"
            | "comisd"
            | "ucomiss"
            | "ucomisd"
            | "vucomiss"
            | "vucomisd"
            | "vcomisd"
            | "vcomiss"
            | "ptest"
            | "pcmpistri"
    ) && let Some(Register { name, bits: 128 }) = i.operands.first()
    {
        ensure!(
            matches!(*name, "xmm0" | "xmm1" | "xmm2" | "xmm3" | "xmm4" | "xmm5")
                || (independent
                    && Frame::xmm(i.operands[0])
                        .is_some_and(|reg| frame.xmm_saves().any(|(r, _)| r == reg))),
            "unpreserved XMM register"
        );
    }
    let compare = matches!(
        i.mnemonic,
        "ldmxcsr" | "vldmxcsr" | "cmp" | "test" | "bt" | "mul"
    ) || divisor
        || (i.mnemonic == "imul" && i.operands.len() == 1);
    for (n, &op) in i.operands.iter().enumerate() {
        if let Some(r) = reg_num(op) {
            // Only the independent paths preserve the original frame and
            // check the selected RSP read against that exact stack sequence.
            ensure!(
                r != 4 || (independent && n == 1 && allocate::stack_xor(i)),
                "exposed stack pointer"
            );
            if (n == 0 || matches!(i.mnemonic, "xchg" | "xadd")) && !compare && nonvolatile(r) {
                ensure!(
                    (frame.saved.contains(&r) || (independent && frame.home_slot(r).is_some()))
                        && !(r == 5 && frame.frame_pointer.is_some()),
                    "unpreserved register"
                );
            }
        }
        if let Memory {
            base,
            index,
            bits: 0,
            ..
        } = op
        {
            ensure!(
                i.mnemonic == "lea"
                    && (independent
                        || [base, index].into_iter().flatten().all(|r| !matches!(
                            r,
                            "rip" | "eip" | "rsp" | "esp"
                        ) && !(frame
                            .frame_pointer
                            .is_some()
                            && matches!(r, "rbp" | "ebp")))),
                "escaping frame or image address"
            );
        }
    }
    let Some(mem) = memory_operand(i) else {
        return Ok(None);
    };
    if let Memory {
        base,
        index: Some(index),
        ..
    } = mem
        && (vector_move(i.mnemonic)
            || vector_compute(i.mnemonic)
            || scalar
            || divisor
            || i.mnemonic == "xchg"
            || matches!(i.mnemonic, "shlx" | "sarx" | "shrx" | "rorx"))
    {
        ensure!(
            base != Some("rsp")
                && !(frame.frame_pointer.is_some() && (base == Some("rbp") || index == "rbp")),
            "dynamic vector stack slot"
        );
    }
    if independent
        && matches!(
            mem,
            Memory {
                address_bits: 64,
                segment: None,
                index: Some(_),
                bits: 8 | 16 | 32 | 64 | 128,
                ..
            }
        )
    {
        return Ok(None);
    }
    if independent
        && frame.prologue.first().is_some_and(|c| c.end_offset == 0)
        && matches!(
            mem,
            Memory {
                address_bits: 64,
                segment: None,
                base: None,
                index: None,
                ..
            }
        )
    {
        return Ok(None);
    }
    if fixed
        && let Memory {
            base,
            index,
            segment,
            ..
        } = mem
        && (segment.is_some() || base.is_none())
        && ![base, index].into_iter().flatten().any(|r| {
            matches!(r, "rsp" | "esp")
                || (frame.frame_pointer.is_some() && matches!(r, "rbp" | "ebp"))
        })
    {
        return Ok(None);
    }
    let base_mem!(base, displacement, bits) = mem else {
        bail!("indexed or segmented access")
    };
    ensure!(
        matches!(bits, 8 | 16 | 32 | 64 | 128),
        "unsupported slot size"
    );
    let Some(base) = frame.entry_base(base) else {
        if allow_buffers {
            return Ok(None);
        }
        bail!("non-stack access")
    };
    let offset = base.checked_add(displacement).context("slot overflow")?;
    let bytes = bits / 8;
    let end = offset
        .checked_add(i32::from(bytes))
        .context("slot end overflow")?;
    let private = if fixed {
        frame.owns_local(offset, end)
    } else {
        offset >= -frame.size() && end <= frame.private_end()
    };
    let home = offset >= 8 && end <= 40;
    let argument = offset >= 40 && end <= 8 + 8 * i32::from(argc);
    if fixed && !private && !home && !argument {
        let reason = if offset < 8 && end > 0 {
            "protected return address"
        } else if offset < -frame.size() {
            "below allocated frame"
        } else if offset < 0 {
            "protected register save"
        } else {
            "outside declared stack inputs"
        };
        return Err(anyhow::Error::new(StackBounds).context(reason));
    }
    ensure!(private || home || argument, StackBounds);
    let write = i.operands.first() == Some(&mem)
        && !compare
        && !(i.mnemonic == "imul" && i.operands.len() == 1);
    let read = !write
        || (!snapshot
            && !extract
            && i.mnemonic != "mov"
            && !vector_move(i.mnemonic)
            && !(xmm_slot
                && matches!(
                    i.mnemonic,
                    "vmovsd" | "vmovdqa" | "vmovapd" | "vmovq" | "vmovd"
                ))
            && !i.mnemonic.starts_with("set"));
    Ok(Some(Access {
        source_rva: item.rva,
        preserves_bytes: false,
        entry_offset: offset,
        bytes,
        read,
        write,
    }))
}

pub(super) fn check(
    f: &Function,
    frame: &Frame,
    args: &BTreeMap<u32, u8>,
    events: &BTreeMap<u32, Vec<Access>>,
) -> Result<()> {
    check_guarded(f, frame, args, events, &[])
}

pub(super) fn check_guarded(
    f: &Function,
    frame: &Frame,
    args: &BTreeMap<u32, u8>,
    events: &BTreeMap<u32, Vec<Access>>,
    proof: &[StackWrite],
) -> Result<()> {
    check_reads(f, frame, args, events, proof, None)
}

// Fixed-slot identity selection needs the complete set of obligations.
// Recording a read never defines its bytes or changes the transfer function.
pub(super) fn check_reads(
    f: &Function,
    frame: &Frame,
    args: &BTreeMap<u32, u8>,
    events: &BTreeMap<u32, Vec<Access>>,
    proof: &[StackWrite],
    mut outstanding: Option<&mut BTreeSet<u32>>,
) -> Result<()> {
    let mut edges = BTreeMap::<(u32, u32), BTreeSet<i32>>::new();
    for w in proof {
        if let Some(g) = &w.guard {
            edges
                .entry((g.branch_rva, g.successor_rva))
                .or_default()
                .extend(w.entry_offset..w.entry_offset + i32::from(w.bytes));
        }
    }
    let root = f.range.begin_rva;
    let mut flow = Worklist::new(
        root,
        (40..8 + 8 * i32::from(args[&root])).collect::<BTreeSet<_>>(),
        |old, new| {
            let len = old.len();
            old.retain(|n| new.contains(n));
            old.len() != len
        },
    );
    let mut budget = 65536usize;
    while let Some(at) = flow.pop() {
        budget = budget
            .checked_sub(1 + events[&at].len())
            .context("stack dataflow limit")?;
        let mut defined = flow.state(at);
        for op in &events[&at] {
            if op.preserves_bytes {
                continue;
            }
            let bytes = op.entry_offset..op.entry_offset + i32::from(op.bytes);
            if op.read && !bytes.clone().all(|n| defined.contains(&n)) {
                if let Some(sites) = &mut outstanding {
                    sites.insert(op.source_rva);
                } else {
                    return Err(outputs::paths::Unproved {
                        site: op.source_rva,
                        report: None,
                    }
                    .into());
                }
            }
            if op.write {
                defined.extend(bytes);
            }
        }
        let exit = &f.blocks[&at].exit;
        if let Exit::Call { site } = exit {
            let reserved = 8 * i32::from(args[&site.target_rva].max(4));
            ensure!(
                frame.usable() as i32 >= reserved && frame.size() % 16 == 8,
                "invalid outgoing call area"
            );
            let bottom = -frame.size();
            ensure!(
                (bottom + 32..bottom + reserved).all(|n| defined.contains(&n)),
                "missing outgoing argument"
            );
            defined.retain(|&n| n >= bottom + reserved);
        } else if matches!(exit, Exit::UnknownTarget { site } if site.dispatch.is_empty()) {
            // Any outgoing home bytes must be written again. We do not
            // infer how many stack arguments an opaque callee consumed.
            defined.retain(|&n| n >= -frame.size() + 32);
        }
        for edge in exit.edges(None) {
            let mut after;
            let defined = if let Some(extra) = edges.get(&(f.blocks[&at].exit_rva, edge.rva)) {
                after = defined.clone();
                after.extend(extra);
                &after
            } else {
                &defined
            };
            flow.send(edge.rva, defined);
        }
    }
    ensure!(flow.len() == f.blocks.len(), "unvisited stack state");
    Ok(())
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_slots.rs"]
mod tests;
