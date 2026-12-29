//! Equal residual bytes across an unchanged direct call. No value is
//! substituted and no evidence flows back into definite initialization.
use super::*;
use Operand::{Memory, Register};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct PairedCallRead {
    /// Prior comparison in the unchanged callee. A guard is only path
    /// evidence and never establishes validity of a loaded address.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub opaque_guard: Option<u32>,
    /// Fixed-layout relocated call treated as an opaque memory barrier.
    /// Supplies zero initialization credit and never promotes to ordinary SSA.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub opaque_barrier: bool,
    pub call_rva: u32,
    pub callee_rva: u32,
    /// Nested direct call sites and verified targets, from outermost to leaf.
    #[serde(skip_serializing_if = "empty_path")]
    pub path: [Option<(u32, u32)>; 4],
    pub read_rva: u32,
    pub entry_offset: i32,
    pub bytes: u16,
}
fn empty_path(path: &[Option<(u32, u32)>; 4]) -> bool {
    path.iter().all(Option::is_none)
}
pub(super) struct Trace {
    pub linked: bool,
    pub opaque_relocated: bool,
    // Only the final direct-call retry can demand whole incoming words.
    // Collect a union across paths and publish it only after a successful walk.
    pub incoming: Option<std::cell::Cell<u128>>,
    // Access RVA to extra bytes covered by a non-singleton local base.
    pub choice_spans: std::cell::RefCell<BTreeMap<u32, u16>>,
    pub records: std::cell::RefCell<BTreeSet<PairedCallRead>>,
}

pub(super) fn closed(g: &cfg::Graph) -> bool {
    closure(g, false).is_ok()
}

pub(super) fn closed_relocated(
    g: &cfg::Graph,
    indirect_tails: &BTreeSet<u32>,
    allow_cookie: bool,
    fixed_trace: bool,
) -> bool {
    closure_with_tails(g, fixed_trace, indirect_tails, allow_cookie, true).is_ok()
}

// Keep control-flow evidence distinct from instruction-effect exclusions.
pub(super) fn closure(g: &cfg::Graph, fixed_trace: bool) -> Result<()> {
    closure_with_tails(g, fixed_trace, &BTreeSet::new(), false, false)
}

pub(super) fn closure_relocated(g: &cfg::Graph, allow_cookie: bool) -> Result<()> {
    closure_with_tails(g, true, &BTreeSet::new(), allow_cookie, true)
}

// Only the outer fixed walk checks the implicit atomic barrier and
// unwind-backed nonvolatile saves. The result must not replace either
// address component. Treat subregisters as the same physical register.
pub(super) fn extended_exchange(i: &Decoded) -> bool {
    if i.mnemonic != "xchg" || i.modifier.is_some() {
        return false;
    }
    let [
        Memory {
            base: Some(base),
            index,
            bits: width @ (32 | 64),
            address_bits: 64,
            segment: None,
            ..
        },
        src @ Register { bits, .. },
    ] = i.operands.as_slice()
    else {
        return false;
    };
    let Some(result) = reg_num(*src) else {
        return false;
    };
    // The non-indexed RAX form has its own pre-existing certificate.
    if *width == 64 && result == 0 && index.is_none() {
        return false;
    }
    // An image-relative exchange writes the same image slot after
    // relocation. Require a volatile value register. The independent
    // relocation pass checks the exact RIP target and instruction bytes.
    if *base == "rip" {
        return index.is_none() && width == bits && matches!(result,0..=2|8..=11);
    }
    let separate = |name| {
        integer_view(name, 64).is_some_and(|(r, _)| !matches!(r, 4 | 5) && r != usize::from(result))
    };
    width == bits && !matches!(result, 4 | 5) && separate(*base) && index.is_none_or(separate)
}

fn closure_with_tails(
    g: &cfg::Graph,
    fixed_trace: bool,
    indirect_tails: &BTreeSet<u32>,
    allow_cookie: bool,
    relocated: bool,
) -> Result<()> {
    ensure!(g.exception.is_none() || allow_cookie, "residual handler");
    ensure!(g.issues.is_empty(), "residual graph issues");
    ensure!(
        !g.edges().any(|e| e.resolution == cfg::Resolution::Indirect
            && e.kind != cfg::EdgeKind::Call
            && !(e.kind == cfg::EdgeKind::Jump && indirect_tails.contains(&e.from_rva))),
        "residual indirect transfer"
    );
    let mut trap_free = None;
    for l in g.instructions() {
        let i = &l.instruction;
        // Only fixed::verify can discharge alias barriers for the outer
        // frame. The separate callee walker still rejects these events.
        if fixed_trace
            && i.modifier == Some("lock")
            && (i.locked_bit_update()
                || matches!(
                    i.mnemonic,
                    "inc" | "dec" | "xadd" | "cmpxchg" | "add" | "sub" | "or" | "and" | "xor"
                ))
            && matches!(
                i.operands.first(),
                Some(Memory {
                    bits: 8 | 16 | 32 | 64,
                    address_bits: 64,
                    segment: None,
                    ..
                })
            )
        {
            continue;
        }
        // EVEX here identifies the encoding. Masking adds a separate
        // operand and zeroing has its own modifier. The slot verifier
        // still checks all destinations, addresses and widths.
        if relocated
            && matches!(i.modifier, Some("evex" | "evex.store"))
            && matches!(
                (i.mnemonic, i.operands.as_slice()),
                (
                    "vmovups" | "vmovaps" | "vmovntps" | "vmovntdq" | "vbroadcastss",
                    [_, _]
                ) | (
                    "vmaxps" | "vmaxph" | "vxorps" | "vfmadd132ps" | "vfmadd213ps" | "vfmadd231ps",
                    [_, _, _]
                )
            )
        {
            continue;
        }
        // A memory XCHG is implicitly locked. Only the outer fixed
        // relocation checks both register results and the atomic trace.
        if relocated
            && i.mnemonic == "xchg"
            && i.modifier.is_none()
            && matches!(i.operands.as_slice(),[
                Memory{base:Some(base),index:None,bits:64,segment:None,address_bits:64,..},
                Register{name:"rax",bits:64}
            ] if !matches!(*base,"rsp"|"rbp"|"rax"))
        {
            continue;
        }
        // Keep terminal fault paths on the existing accumulator-only
        // proof. The ordinary path retains the exact XCHG instruction.
        if relocated
            && fixed_trace
            && extended_exchange(i)
            && *trap_free
                .get_or_insert_with(|| !g.instructions().any(|l| l.instruction.flow == Flow::Trap))
        {
            continue;
        }
        if relocated
            && (i.is_bnd_transfer() || i.repeat_width().is_some() || i.scan_width().is_some())
        {
            continue;
        }
        if let Some(prefix) = i.modifier
            && !slots::identity_barrier(i)
        {
            bail!("residual modifier {prefix} {}", i.mnemonic);
        }
        ensure!(i.repeat_width().is_none(), "residual repeat {}", i.mnemonic);
        ensure!(
            !matches!(i.mnemonic, "xchg" | "int" | "ud2")
                || (relocated && fixed::terminal_encoding(i, true).is_some()),
            "residual excluded {}",
            i.mnemonic
        );
    }
    Ok(())
}
/// A site can have a verified continuation even if the target is opaque.
/// Only a direct outer call can acquire a paired-read certificate.
#[derive(Default)]
pub(super) struct FrameProof {
    indirect: BTreeMap<u32, Operand>,
}
impl FrameProof {
    pub(super) fn record(&mut self, b: &cfg::Block, loc: &cfg::Located, delta: i64) -> Option<()> {
        let i = &loc.instruction;
        if !allocate::valid_call_frame(delta) || loc.rva.checked_add(u32::from(i.len))? != b.end_rva
        {
            return None;
        }
        let edge = |kind| {
            b.edges
                .iter()
                .find(|e| e.kind == kind && e.from_rva == loc.rva)
        };
        let call = edge(cfg::EdgeKind::Call)?;
        let next = edge(cfg::EdgeKind::Continuation)?;
        if b.edges.len() != 2
            || next.resolution != cfg::Resolution::Block
            || next.target_rva != Some(i64::from(b.end_rva))
        {
            return None;
        }
        if let Some(t) = i.direct_target() {
            return (call.target_rva == Some(t)).then_some(());
        }
        let [
            op @ (Register { bits: 64, .. }
            | Memory {
                address_bits: 64,
                bits: 64,
                segment: None,
                ..
            }),
        ] = i.operands.as_slice()
        else {
            return None;
        };
        if call.target_rva.is_some() || call.resolution != cfg::Resolution::Indirect {
            return None;
        }
        self.indirect.insert(loc.rva, *op);
        Some(())
    }
    pub fn opaque(&self, loc: &cfg::Located) -> bool {
        self.indirect
            .get(&loc.rva)
            .is_some_and(|op| loc.instruction.operands.as_slice() == [*op])
    }
}

// Follow entry-relative RSP through the entire callee. The existing call
// walk still verifies pointer uses and nonlocal boundaries. Here we exclude
// observation of the relocated return PC, including on a different branch.
pub(super) fn callee(a: &Analyzer<'_>, g: &cfg::Graph) -> Option<FrameProof> {
    if !closed(g) || g.origin != cfg::Origin::Runtime || !g.unvisited.is_empty() {
        return None;
    }
    let mut proof = FrameProof::default();
    let root = g.range.begin_rva;
    // A nested opaque transfer needs both a checked unwind allocation
    // and a path-specific depth. Pushes alone cannot supply shadow space.
    let completed = if g
        .instructions()
        .any(|l| l.instruction.flow == Flow::Call && l.instruction.direct_target().is_none())
    {
        let owner = a.map().lookup(root)?;
        if owner.range.begin_rva != root {
            return None;
        }
        let (frame, body) = homes::call_frame(g, owner.unwind.as_ref()?, None, false).ok()?;
        if !frame.valid_call_frame() {
            return None;
        }
        Some((body, -i64::from(frame.size())))
    } else {
        None
    };
    let mut pending = vec![root];
    let mut depths = BTreeMap::from([(root, 0i64)]);
    while let Some(pc) = pending.pop() {
        let b = &g.blocks[g.blocks.binary_search_by_key(&pc, |b| b.begin_rva).ok()?];
        let mut d = depths[&pc];
        for loc in &b.instructions {
            let i = &loc.instruction;
            if i.flow == Flow::Return {
                if d != 0 || i.mnemonic != "ret" || !i.operands.is_empty() {
                    return None;
                }
                continue;
            }
            if i.flow == Flow::Call {
                if completed.is_some_and(|(body, expected)| loc.rva < body || d != expected) {
                    return None;
                }
                proof.record(b, loc, d)?;
            }
            if matches!(i.mnemonic, "push" | "pop")
                && !matches!(i.operands.as_slice(), [Register { bits: 64, .. }])
            {
                return None;
            }
            let delta = allocate::delta(i, loc.rva, None, None).ok()?;
            for op in &i.operands {
                match op {
                    Register {
                        name: "rsp" | "esp" | "sp" | "spl",
                        ..
                    } if allocate::stack_adjustment(i).is_none() => return None,
                    Memory {
                        base: Some("rsp" | "esp"),
                        ..
                    } => {
                        let base_mem!("rsp", disp, bits) = op else {
                            return None;
                        };
                        if i.mnemonic == "lea"
                            || !matches!(bits, 8 | 16 | 32 | 64 | 128)
                            || matches!(i.mnemonic, "bt" | "bts" | "btr" | "btc")
                        {
                            return None;
                        }
                        let lo = d.checked_add(i64::from(*disp))?;
                        if lo < d || (lo < 8 && lo + i64::from(*bits / 8) > 0) {
                            return None;
                        }
                    }
                    Memory {
                        index: Some("rsp" | "esp"),
                        ..
                    } => return None,
                    _ => {}
                }
            }
            d = d.checked_add(delta)?;
            if d > 0 {
                return None;
            }
        }
        // The pointer walk also visits an already reached resume block
        // after a one-byte breakpoint, with all initialization facts lost.
        let mut send = |next| match depths.insert(next, d) {
            None => {
                pending.push(next);
                Some(())
            }
            Some(prev) if prev == d => Some(()),
            _ => None,
        };
        if b.instructions.last()?.instruction.mnemonic == "int3"
            && g.blocks
                .binary_search_by_key(&b.end_rva, |x| x.begin_rva)
                .is_ok()
        {
            send(b.end_rva)?;
        }
        for edge in &b.edges {
            if edge.kind == cfg::EdgeKind::Call {
                continue;
            }
            if edge.resolution != cfg::Resolution::Block {
                return None;
            }
            let next = u32::try_from(edge.target_rva?).ok()?;
            send(next)?;
        }
    }
    (depths.len() == g.blocks.len()).then_some(proof)
}

// A flag-only comparison cannot propagate a loaded pointer. A register
// load is admissible only if it dies locally after comparison. Do not
// infer death from a partial write or a call-clobber convention.
pub(super) fn scalar(tail: &[cfg::Located], bits: u16) -> bool {
    let i = &tail[0].instruction;
    if matches!(i.mnemonic, "test" | "cmp") {
        return true;
    }
    let [
        Register {
            name,
            bits: width @ (32 | 64),
        },
        Memory { .. },
    ] = i.operands.as_slice()
    else {
        return false;
    };
    if !matches!(i.mnemonic, "mov" | "movsx" | "movzx" | "movsxd") || bits > *width {
        return false;
    }
    let Some((r, _)) = integer_view(name, *width) else {
        return false;
    };
    if r == 4 {
        return false;
    }
    for l in tail.iter().skip(1).take(8) {
        let op = &l.instruction;
        if op.flow != Flow::Next || slots::memory_operand(op).is_some() {
            return false;
        }
        if matches!(op.mnemonic, "cmp" | "test") {
            continue;
        }
        return op.mnemonic == "mov"
            && matches!(op.operands.as_slice(),
            [Register{name:dst,bits:32|64},Operand::Immediate{..}] if *dst==*name);
    }
    false
}

pub(super) fn verify(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    f: &Function,
    fragment: &structural::Fragment,
    reads: &[PairedCallRead],
    frame: &Frame,
    verified_relocation: bool,
) -> Result<()> {
    let mut checked = BTreeSet::new();
    for read in reads {
        if !empty_path(&read.path) {
            let mut target = read.callee_rva;
            let mut seen_gap = false;
            for step in read.path {
                let Some((site, next)) = step else {
                    seen_gap = true;
                    continue;
                };
                let owner = a.at(target)?;
                ensure!(
                    !seen_gap
                        && !(g.range.begin_rva..g.range.end_rva).contains(&next)
                        && owner.range.begin_rva == target
                        && callee(a, &owner).is_some()
                        && owner.instructions().any(|l| l.rva == site
                            && l.instruction.flow == Flow::Call
                            && l.instruction.direct_target() == Some(i64::from(next))),
                    "unverified nested call edge"
                );
                target = next;
            }
            let leaf = a.at(target)?;
            ensure!(
                leaf.range.begin_rva == target
                    && callee(a, &leaf).is_some()
                    && leaf.blocks.iter().any(|b| b
                        .instructions
                        .iter()
                        .enumerate()
                        .any(|(i, l)| l.rva == read.read_rva
                            && scalar(&b.instructions[i..], read.bytes * 8))),
                "unverified nested read"
            );
        }
        if let Some(test) = read.opaque_guard {
            ensure!(
                reads.iter().any(|r| r.call_rva == read.call_rva
                    && r.callee_rva == read.callee_rva
                    && r.entry_offset == read.entry_offset
                    && r.bytes == 8
                    && r.read_rva == test
                    && r.opaque_guard.is_none()),
                "missing opaque comparison"
            );
            if checked.insert((read.call_rva, read.entry_offset)) {
                replay(a, g, f, fragment, frame, read)?;
            }
        }
    }
    let mut seen = BTreeSet::new();
    for read in reads {
        if !seen.insert((read.call_rva, read.callee_rva, read.opaque_barrier)) {
            continue;
        }
        let off = read
            .call_rva
            .checked_sub(g.range.begin_rva)
            .context("paired call offset")?;
        let pc = fragment
            .begin_rva
            .checked_add(off)
            .context("paired call placement")?;
        let data = fragment
            .bytes
            .get(off as usize..)
            .context("paired call outside fragment")?;
        let emitted = volcanica_x64::decode_typed(data, pc)?;
        let original = &g
            .instructions()
            .find(|l| l.rva == read.call_rva)
            .context("paired call missing")?
            .instruction;
        let next = read
            .call_rva
            .checked_add(u32::from(original.len))
            .context("paired continuation")?;
        if read.opaque_barrier {
            ensure!(
                read.opaque_guard.is_none()
                    && empty_path(&read.path)
                    && read.read_rva == read.call_rva
                    && read.entry_offset == 0
                    && read.bytes == 0
                    && original.flow == Flow::Call
                    && emitted.flow == Flow::Call
                    && original.len == emitted.len
                    && emitted.mnemonic == original.mnemonic
                    && emitted.modifier == original.modifier,
                "invalid opaque call barrier"
            );
            let direct = original.direct_target();
            if let Some(target) = direct {
                let target = u32::try_from(target).context("opaque direct target")?;
                // Relocation already verified a fresh call frame, the SSA
                // continuation and each mapped instruction. Only an exact
                // self-call moves with this fragment. The source ledger
                // still names the original entry and grants no writes.
                let mapped = if verified_relocation
                    && equivalence::recursive_call(original, g.range.begin_rva)
                {
                    ensure!(
                        equivalence::recursive_call(&emitted, fragment.begin_rva)
                            && frame.valid_call_frame()
                            && next < g.range.end_rva
                            && f.blocks.contains_key(&next),
                        "invalid recursive call barrier"
                    );
                    fragment.begin_rva
                } else {
                    ensure!(
                        !(g.range.begin_rva..g.range.end_rva).contains(&target),
                        "changed opaque direct call"
                    );
                    target
                };
                ensure!(
                    read.callee_rva == target && emitted.direct_target() == Some(i64::from(mapped)),
                    "changed opaque direct call"
                );
            } else {
                ensure!(read.callee_rva == 0, "unexpected opaque indirect target");
                let delta = i64::from(fragment.begin_rva) - i64::from(g.range.begin_rva);
                let matched = match (original.operands.as_slice(), emitted.operands.as_slice()) {
                    (
                        [
                            Memory {
                                base: Some("rip"),
                                displacement: a,
                                index: None,
                                segment: None,
                                address_bits: 64,
                                bits: 64,
                                ..
                            },
                        ],
                        [
                            Memory {
                                base: Some("rip"),
                                displacement: b,
                                index: None,
                                segment: None,
                                address_bits: 64,
                                bits: 64,
                                ..
                            },
                        ],
                    ) => i64::from(*a) - delta == i64::from(*b),
                    (a, b) => a == b,
                };
                ensure!(matched, "changed opaque indirect call");
            }
            let expected_target = direct.map(u32::try_from).transpose()?;
            let expected_transfer = if expected_target.is_some() {
                ir::Transfer::DirectCall
            } else {
                ir::Transfer::IndirectCall
            };
            ensure!(
                f.blocks
                    .values()
                    .any(|b| b.ordered_effects().any(|(at, _, e)| {
                        at == read.call_rva
                            && matches!(
                                e,
                                ir::MemoryEffect::Call {
                                    target,
                                    continuation: Some(c)
                                } if target == expected_target && c == next
                            )
                            || (at == read.call_rva
                                && e == ir::MemoryEffect::OpaqueCall {
                                    transfer: expected_transfer,
                                    target: expected_target,
                                    continuation: Some(next),
                                })
                    })),
                "missing opaque SSA call boundary"
            );
            continue;
        }
        ensure!(
            original.flow == Flow::Call
                && emitted.flow == Flow::Call
                && original.len == emitted.len
                && emitted.mnemonic == original.mnemonic
                && emitted.modifier == original.modifier
                && original.direct_target() == Some(i64::from(read.callee_rva))
                && original.direct_target() == emitted.direct_target()
                && !(g.range.begin_rva..g.range.end_rva).contains(&read.callee_rva),
            "paired call changed"
        );
        ensure!(f.blocks.values().any(|b|b.ordered_effects().any(|(at,_,e)|at==read.call_rva && matches!(e,ir::MemoryEffect::Call{target:Some(t),continuation:Some(c)} | ir::MemoryEffect::OpaqueCall{transfer:ir::Transfer::DirectCall,target:Some(t),continuation:Some(c)} if t==read.callee_rva && c==next))),"missing SSA call boundary");
    }
    Ok(())
}

// Only a full load into a volatile argument register can consume this
// certificate. No partial or read-modify-write destination can kill an alias.
pub(super) fn reload(i: &Decoded) -> bool {
    i.mnemonic == "mov"
        && matches!(
            i.operands.as_slice(),
            [
                Register {
                    name: "rcx" | "rdx" | "r8" | "r9",
                    bits: 64
                },
                Memory { bits: 64, .. }
            ]
        )
}

// An opaque reload needs a complete preceding store on every path.
// The frame verifier has already checked the base and save layout.
// A vector seed must contain the entire qword, including at the high lane.
fn seed_width(i: &Decoded, frame: &Frame, at: i32) -> Option<u16> {
    if i.modifier.is_some() || i.flow != Flow::Next {
        return None;
    }
    let [base_mem!(base, disp, bits), src] = i.operands.as_slice() else {
        return None;
    };
    let start = frame.entry_base(base)?.checked_add(*disp)?;
    let width = match (i.mnemonic, bits, src) {
        ("mov", 64, Register { bits: 64, .. } | Operand::Immediate { .. }) => 8,
        ("movups" | "movaps" | "movdqa" | "movdqu", 128, Register { name, bits: 128 })
            if name.starts_with("xmm") =>
        {
            16
        }
        _ => return None,
    };
    let end = start.checked_add(width)?;
    (start <= at && at.checked_add(8)? <= end && frame.owns_local(start, end)).then_some(*bits)
}

// Recognize the first definite qword clear through the first argument.
// Stop at any other effect beyond the small Win64 save/allocate prefix.
// AND still reads the old bytes and can fault. Only a returning call
// witnesses a write, and its output value is never propagated.
fn clears_first_argument<'a>(prefix: impl Iterator<Item = &'a Decoded>) -> bool {
    for i in prefix.take(12) {
        if i.flow != Flow::Next || i.modifier.is_some() {
            return false;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            (
                "and",
                [
                    base_mem!("rcx", 0, 64),
                    Operand::Immediate {
                        raw: 0,
                        encoded_bits: 8 | 32,
                        ..
                    },
                ],
            ) => return true,
            ("mov", [base_mem!("rsp", _, 64), Register { bits: 64, .. }])
            | ("push", [Register { bits: 64, .. }]) => (),
            ("sub", _) if allocate::stack_adjustment(i).is_some_and(|d| d < 0) => (),
            _ => return false,
        }
    }
    false
}

fn first_argument_slot(i: &Decoded, frame: &Frame, slot: i32) -> bool {
    i.mnemonic == "lea"
        && i.modifier.is_none()
        && i.flow == Flow::Next
        && matches!(i.operands.as_slice(),[Register{name:"rcx",bits:64},base_mem!(base,disp,0)]
       if frame.entry_base(base).and_then(|start| start.checked_add(*disp))==Some(slot))
        && slot
            .checked_add(8)
            .is_some_and(|end| frame.owns_local(slot, end))
}

// Find the last explicit full-slot seed on every route into the consumer.
// The seed bounds this proof to previously written locals. It is never a
// forwarding source. Every opaque operation may replace the entire value.
fn replay(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    f: &Function,
    fragment: &structural::Fragment,
    frame: &Frame,
    read: &PairedCallRead,
) -> Result<()> {
    let slot = read
        .entry_offset
        .checked_add(frame.size())
        .context("opaque slot overflow")?;
    ensure!(
        read.bytes == 8 && slot >= 32 && slot % 8 == 0 && frame.valid_call_frame(),
        "invalid opaque slot"
    );
    let mut parents: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for b in &g.blocks {
        for edge in &b.edges {
            if edge.kind == cfg::EdgeKind::Call {
                continue;
            }
            ensure!(
                edge.resolution == cfg::Resolution::Block,
                "open opaque edge"
            );
            parents
                .entry(u32::try_from(edge.target_rva.context("opaque successor")?)?)
                .or_default()
                .push(b.begin_rva);
        }
    }
    let start = g
        .blocks
        .iter()
        .find(|b| {
            b.instructions
                .last()
                .is_some_and(|l| l.rva == read.call_rva)
        })
        .context("missing opaque consumer")?;
    let mut work = vec![start.begin_rva];
    let mut visited = BTreeSet::new();
    let mut opaque = false;
    let mut seeded = false;
    'block: while let Some(pc) = work.pop() {
        if !visited.insert(pc) {
            continue;
        }
        let b = &g.blocks[g
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .ok()
            .context("missing opaque block")?];
        let body = f.blocks.get(&pc).context("missing opaque SSA")?;
        let begin = if pc == g.range.begin_rva {
            frame.body_start(b)
        } else {
            0
        };
        for (pos, loc) in b.instructions.iter().enumerate().rev() {
            let i = &loc.instruction;
            if loc.rva == read.call_rva {
                continue;
            }
            let seed = if pos >= begin {
                seed_width(i, frame, read.entry_offset)
            } else {
                None
            };
            if seed.is_none() && i.flow != Flow::Call {
                continue;
            }
            let off = loc
                .rva
                .checked_sub(g.range.begin_rva)
                .context("opaque offset")?;
            let data = fragment
                .bytes
                .get(off as usize..)
                .context("missing opaque instruction")?;
            let new_pc = fragment
                .begin_rva
                .checked_add(off)
                .context("opaque placement")?;
            let out = volcanica_x64::decode_slot(data, new_pc)?;
            // Relative fields change at placement. Compare their decoded
            // destinations, never a displacement or an inferred runtime address.
            let target = i.direct_target().map(u32::try_from).transpose()?;
            let operands = if let Some(t) = target {
                i.flow == Flow::Call
                    && !(g.range.begin_rva..g.range.end_rva).contains(&t)
                    && out.direct_target() == Some(i64::from(t))
            } else {
                i.operands == out.operands
            };
            ensure!(
                i.flow == out.flow
                    && i.len == out.len
                    && i.mnemonic == out.mnemonic
                    && i.modifier == out.modifier
                    && operands,
                "changed opaque instruction"
            );
            if let Some(bits) = seed {
                let mut effects = body.ordered_effects().filter(|(at, _, _)| *at == loc.rva);
                let mut next = |expected| matches!(effects.next(),Some((_,Some(ir::Type::I64),ir::MemoryEffect::Write{range,..})) if range==expected);
                ensure!(
                    (bits == 64 || next(ir::RangeTag::VectorStart))
                        && next(ir::RangeTag::ProgramVisible)
                        && effects.next().is_none(),
                    "missing opaque store"
                );
                seeded = true;
                continue 'block;
            }
            let transfer = if target.is_some() {
                ir::Transfer::DirectCall
            } else {
                ir::Transfer::IndirectCall
            };
            ensure!(
                loc.rva == body.exit_rva
                    && b.edges.len() == 2
                    && b.edges.iter().any(|e| e.kind == cfg::EdgeKind::Continuation
                        && e.target_rva == Some(i64::from(b.end_rva)))
                    && b.edges.iter().any(|e| e.kind == cfg::EdgeKind::Call
                        && e.from_rva == loc.rva
                        && e.target_rva == target.map(i64::from)
                        && (e.resolution == cfg::Resolution::Indirect) == target.is_none())
                    && loc.rva.checked_add(u32::from(i.len)) == Some(b.end_rva)
                    && body.call_effect()
                        == Some(ir::MemoryEffect::OpaqueCall {
                            transfer,
                            target,
                            continuation: Some(b.end_rva)
                        }),
                "unpaired opaque barrier"
            );
            opaque = true;
            if let Some(target) = target
                && pos > begin
                && let arg = &b.instructions[pos - 1]
                && arg.rva.checked_add(u32::from(arg.instruction.len)) == Some(loc.rva)
                && first_argument_slot(&arg.instruction, frame, read.entry_offset)
                && let Ok(helper) = a.at(target)
                && helper.range.begin_rva == target
                && let Some(entry) = helper.blocks.first()
                && entry.begin_rva == target
                && clears_first_argument(entry.instructions.iter().map(|l| &l.instruction))
                && callee(a, &helper).is_some()
            {
                let off = arg
                    .rva
                    .checked_sub(g.range.begin_rva)
                    .context("missing seed argument")?;
                let pc = fragment
                    .begin_rva
                    .checked_add(off)
                    .context("seed argument placement")?;
                let bytes = fragment
                    .bytes
                    .get(off as usize..)
                    .context("missing emitted seed argument")?;
                ensure!(
                    volcanica_x64::decode_slot(bytes, pc)? == arg.instruction,
                    "changed seed argument"
                );
                seeded = true;
                continue 'block;
            }
        }
        ensure!(pc != g.range.begin_rva, "unseeded opaque path");
        work.extend(parents.get(&pc).context("unseeded opaque root")?);
    }
    ensure!(seeded && opaque, "missing opaque history");
    Ok(())
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_paired_seed.rs"]
mod seed_tests;
