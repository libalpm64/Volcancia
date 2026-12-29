//! Constrained register assignment at native instruction boundaries.
//! The matching DAG absorbs internal temporaries. Boundary values are
//! precolored by the corresponding architectural views and edge bindings.
use super::{select::Tile, *};
use Operand::*;
use anyhow::bail;
use std::collections::VecDeque;
use volcanica_ir::{Bindings, Block, Value};

#[derive(Debug)]
pub(super) struct Spill;
impl std::fmt::Display for Spill {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("would spill")
    }
}
impl std::error::Error for Spill {}

struct Bank<'a> {
    live: Bindings,
    stats: &'a mut Allocation,
    gprs: usize,
    vectors: usize,
}
impl Bank<'_> {
    fn require(&mut self, uses: &Bindings) -> Result<()> {
        for (&loc, &id) in uses {
            if let Some(previous) = self.live.insert(loc, id) {
                if previous != id {
                    return Err(Spill)
                        .context(format!("incompatible {loc} homes for {previous}, {id}"));
                }
            } else {
                self.stats.home_assignments += 1;
            }
        }
        let mut gp = 0;
        let mut vec = 0u32;
        for loc in self.live.keys() {
            match loc {
                Location::Rsp | Location::Rbp => (),
                Location::Vector { reg, .. } => vec |= 1 << reg,
                _ if Location::GPRS.contains(loc) => gp += 1,
                _ => (),
            }
        }
        let xmm = vec.count_ones() as usize;
        if gp > self.gprs || xmm > self.vectors {
            return Err(Spill).context(format!("need {gp} GPR and {xmm} vector homes"));
        }
        self.stats.peak_gpr = self.stats.peak_gpr.max(gp);
        self.stats.peak_xmm = self.stats.peak_xmm.max(xmm);
        Ok(())
    }
    fn define(&mut self, loc: Location, id: Value) -> Result<()> {
        if let Some(want) = self.live.remove(&loc) {
            ensure!(want == id, "result mismatch in {loc}: {want} vs {id}");
        }
        Ok(())
    }
}

fn exit_uses(b: &Block, bank: &mut Bank<'_>) -> Result<()> {
    for edge in b.exit.edges(None) {
        bank.require(&edge.arguments)?;
    }
    match &b.exit {
        Exit::Return { outputs } => bank.require(outputs)?,
        Exit::Call { site } => {
            for (&loc, &id) in &site.outputs {
                bank.define(loc, id)?;
            }
            // A non-returning callee has no physical continuation operands.
            if site.callee.return_state().is_none() {
                bank.live.clear();
            }
            if site.callee.is_partial() {
                // A structural continuation past a stop contributes no
                // returning path. Require this same stop policy at binding.
                bank.stats.requires_callee_stops.insert(b.exit_rva);
            }
            for &loc in bank.live.keys() {
                if matches!(
                    loc,
                    Location::Rax
                        | Location::Rcx
                        | Location::Rdx
                        | Location::R8
                        | Location::R9
                        | Location::R10
                        | Location::R11
                ) || matches!(loc,Location::Vector{reg,lane} if !(6..16).contains(&reg) || lane>=2)
                    || Location::FLAGS.contains(&loc)
                {
                    // A linked immutable callee reports every changed location
                    // on every ordinary return, including nested call effects.
                    // Pin this edge to the exact callee, never a generic ABI call.
                    let Some(returned) = site.callee.return_state() else {
                        return Err(Spill.into());
                    };
                    if returned.contains_key(&loc) {
                        return Err(Spill).context(format!(
                            "unproven volatile {loc} through call at {:#x}",
                            b.exit_rva
                        ));
                    }
                    bank.stats
                        .call_preserves
                        .entry(b.exit_rva)
                        .or_default()
                        .push(loc);
                }
            }
            bank.require(&site.inputs)?;
            bank.stats.checked_calls += 1;
        }
        Exit::UnknownTarget { site } => bank.require(&site.inputs)?,
        Exit::Finding { site } => bank.require(&site.inputs)?,
        Exit::Jump { .. } | Exit::Branch { .. } | Exit::DirectJump { .. } => (),
    }
    Ok(())
}

fn home(op: Operand) -> Option<Location> {
    let Register { name, bits } = op else {
        return None;
    };
    volcanica_x64::integer_view(name, bits).map(|(n, _)| Location::GPRS[n])
}

fn redundant(i: &Decoded, b: &Block, inputs: &Bindings) -> bool {
    let [dst, src] = i.operands.as_slice() else {
        return false;
    };
    let Some(loc) = home(*dst) else { return false };
    if home(*src) != Some(loc) {
        return false;
    }
    if i.mnemonic == "mov" && dst == src && !matches!(dst, Register { bits: 32, .. }) {
        return true;
    }
    if !matches!(i.mnemonic, "mov" | "movzx") {
        return false;
    }
    let Register { bits, .. } = src else {
        return false;
    };
    if *bits == 8 && dst != src {
        return false;
    }
    let mut id = inputs[&loc];
    while let Some(d) = b.definitions.iter().find(|d| d.value == id) {
        if u16::from(d.ty.bits()) <= *bits {
            return true;
        }
        match d.op {
            Op::Extend {
                signed: false,
                source,
            } => id = source,
            Op::Constant { bits: n } => return n >> bits == 0,
            _ => break,
        }
    }
    false
}

fn transfer_copy(code: &mut Selected, next: &Selected, live_after: &BTreeSet<Location>) -> bool {
    let a = &code.inst;
    let b = &next.inst;
    if a.mnemonic != "mov" || b.mnemonic != "mov" || a.modifier.is_some() {
        return false;
    }
    let ([tmp, src], [dst, read]) = (a.operands.as_slice(), b.operands.as_slice()) else {
        return false;
    };
    let (Register { bits: w, .. }, Register { bits: v, .. }) = (tmp, dst) else {
        return false;
    };
    let (Some(t), Some(d)) = (home(*tmp), home(*dst)) else {
        return false;
    };
    if tmp != read
        || w != v
        || !matches!(w, 32 | 64)
        || live_after.contains(&t)
        || [Location::Rsp, Location::Rbp].contains(&t)
        || [Location::Rsp, Location::Rbp].contains(&d)
        || src == dst
    {
        return false;
    }
    code.inst.operands[0] = *dst;
    code.sources.extend(&next.sources);
    true
}

pub(super) fn assign(
    b: &Block,
    tiles: Vec<Tile>,
    stats: &mut Allocation,
    gprs: usize,
    vectors: usize,
) -> Result<Vec<Selected>> {
    assign_tiles(b, tiles, stats, gprs, vectors, false)
}

// Keep the same liveness and no-spill checks. A lockstep proof needs
// every architectural write, even one dead under the ordinary ABI.
pub(super) fn assign_tiles(
    b: &Block,
    tiles: Vec<Tile>,
    stats: &mut Allocation,
    gprs: usize,
    vectors: usize,
    lockstep: bool,
) -> Result<Vec<Selected>> {
    let mut bank = Bank {
        live: Bindings::new(),
        stats,
        gprs,
        vectors,
    };
    exit_uses(b, &mut bank)?;
    let mut kept: Vec<(Selected, BTreeSet<Location>)> = Vec::new();
    for t in tiles.into_iter().rev() {
        let inst = &t.code.inst;
        let pure_copy = inst.mnemonic == "mov"
            && matches!(
                inst.operands.as_slice(),
                [
                    Register { bits: 32 | 64, .. },
                    Register { .. } | Immediate { .. }
                ]
            );
        let after = bank.live.keys().copied().collect::<BTreeSet<_>>();
        let dead = pure_copy
            && t.outputs.keys().all(|loc| !after.contains(loc))
            && !matches!(home(inst.operands[0]), Some(Location::Rsp | Location::Rbp));
        for (&loc, &id) in &t.outputs {
            bank.define(loc, id)?;
        }
        if (!lockstep && dead) || inst.mnemonic == "nop" {
            continue;
        }
        bank.require(&t.inputs)?;
        if !lockstep && redundant(inst, b, &t.inputs) {
            bank.stats.coalesced_copies += 1;
            continue;
        }
        let mut code = t.code;
        if !lockstep
            && let Some((next, live)) = kept.last()
            && transfer_copy(&mut code, next, live)
        {
            let (_, new_after) = kept.pop().unwrap();
            bank.stats.coalesced_copies += 1;
            kept.push((code, new_after));
        } else {
            kept.push((code, after));
        }
    }
    for (loc, id) in bank.live {
        ensure!(b.params.get(&loc) == Some(&id), "wrong incoming home {loc}");
    }
    kept.reverse();
    let selected = kept.into_iter().map(|(s, _)| s).collect();
    if lockstep {
        Ok(selected)
    } else {
        tighten(selected)
    }
}

fn reg(name: &'static str, bits: u16) -> Operand {
    Register { name, bits }
}

fn tighten(input: Vec<Selected>) -> Result<Vec<Selected>> {
    let mut out: Vec<Selected> = Vec::new();
    for s in input {
        let i = &s.inst;
        if let Some(prev) = out.last_mut() {
            let p = &mut prev.inst;
            if p.mnemonic == "mov"
                && i.mnemonic == "cdqe"
                && p.operands[0] == reg("eax", 32)
                && matches!(p.operands[1], Memory { .. } | Register { .. })
            {
                p.mnemonic = "movsxd";
                p.operands[0] = reg("rax", 64);
                prev.sources.extend(s.sources);
                continue;
            }
            // Logical AND already projects exactly the flags of TEST dst,dst.
            if p.mnemonic == "and"
                && i.mnemonic == "test"
                && matches!(p.operands[0], Register { .. })
                && i.operands == [p.operands[0], p.operands[0]]
            {
                prev.sources.extend(s.sources);
                continue;
            }
        }
        if i.mnemonic == "add" && out.len() >= 2 {
            let n = out.len();
            let copy = &out[n - 2].inst;
            let load = &out[n - 1].inst;
            // A copied accumulator can stay tied to the result. Move the
            // single ordered read into the commutative add, including flags.
            if copy.mnemonic == "mov"
                && load.mnemonic == "mov"
                && let [a, t] = i.operands.as_slice()
                && matches!(a, Register { bits: 32 | 64, .. })
                && matches!(t, Register { .. })
                && copy.operands == [*t, *a]
                && load.operands[0] == *a
                && matches!(load.operands[1], Memory { .. })
            {
                let prev = out.last_mut().unwrap();
                prev.inst.mnemonic = "add";
                prev.sources.extend(s.sources);
                continue;
            }
        }
        out.push(s);
    }
    Ok(out)
}

/// Delta relative to the active Win64 entry, after setup and before CALL.
/// Frame validity is independent of whether a target is known.
pub(super) fn valid_call_frame(delta: i64) -> bool {
    delta <= -32 && delta.rem_euclid(16) == 8
}

/// Interpret the machine immediate at its encoded width. Keep the original
/// ADD/SUB instruction in the IR and selection because the flags differ.
pub(super) fn stack_adjustment(i: &Decoded) -> Option<i64> {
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
    let n = match encoded_bits {
        8 => i64::from(*raw as i8),
        32 => i64::from(*raw as i32),
        _ => return None,
    };
    match i.mnemonic {
        "add" => Some(n),
        "sub" => Some(-n),
        _ => None,
    }
}

/// Only for a byte-verified helper and a uniquely reached stack subtraction.
#[derive(Clone, Copy)]
pub(super) struct Probe {
    pub call: u32,
    pub subtract: u32,
    pub bytes: u32,
}

// Some compilers repeat the probe size as a signed immediate. The
// register and immediate forms must subtract exactly the verified size.
pub(super) fn probe_subtraction(i: &Decoded, bytes: u32) -> bool {
    i.mnemonic == "sub"
        && i.modifier.is_none()
        && (i.operands == [reg("rsp", 64), reg("rax", 64)]
            || stack_adjustment(i) == Some(-i64::from(bytes)))
}

pub(super) fn delta(
    i: &Decoded,
    pc: u32,
    probe: Option<Probe>,
    release: Option<(u32, i64)>,
) -> Result<i64> {
    if let Some((_, amount)) = release.filter(|(site, _)| *site == pc) {
        ensure!(
            i.mnemonic == "mov"
                && i.modifier.is_none()
                && i.operands == [reg("rsp", 64), reg("r11", 64)],
            "changed fixed release"
        );
        return Ok(amount);
    }
    if let Some(p) = probe.filter(|p| p.subtract == pc) {
        ensure!(probe_subtraction(i, p.bytes), "changed probe subtraction");
        return Ok(-i64::from(p.bytes));
    }
    match (i.mnemonic, i.operands.as_slice()) {
        ("push", _) => Ok(-8),
        ("pop", [Register { name: "rsp", .. }]) => bail!("dynamic POP RSP"),
        ("pop", _) => Ok(8),
        ("add" | "sub", [Register { name: "rsp", .. }, ..]) => {
            stack_adjustment(i).context("unknown RSP adjustment")
        }
        ("leave", _) => bail!("dynamic stack restoration"),
        (_, [Register { name: "rsp", .. }, ..]) if !matches!(i.mnemonic, "cmp" | "test" | "bt") => {
            bail!("unknown RSP write")
        }
        _ => Ok(0),
    }
}

/// Full-width data read, as in a stack-cookie mix. Never treat an
/// exchange, a subregister write or a memory destination as this form.
pub(super) fn stack_xor(i: &Decoded) -> bool {
    i.mnemonic == "xor"
        && i.modifier.is_none()
        && matches!(
            i.operands.as_slice(),
            [Register { name, bits: 64 }, Register { name: "rsp", bits: 64 }] if *name != "rsp"
        )
}

pub(super) fn verify_stack_sequence(
    src: &volcanica_core::cfg::Block,
    code: &[Selected],
    probe: Option<Probe>,
) -> Result<()> {
    verify_fixed_sequence(src, code, probe, None)
}

pub(super) fn verify_fixed_sequence(
    src: &volcanica_core::cfg::Block,
    code: &[Selected],
    probe: Option<Probe>,
    release: Option<(u32, i64)>,
) -> Result<()> {
    compare_sequence(src, code, probe, release, false)
}

/// Compare a frame-based restore symbolically in a source-pinned row.
/// RBP is inherited from this row's physical unwind owner. No numeric
/// stack delta or frame fact may be exported from this equality check.
pub(super) fn verify_source_sequence(
    src: &volcanica_core::cfg::Block,
    code: &[Selected],
    rbp: bool,
) -> Result<()> {
    compare_sequence(src, code, None, None, rbp)
}

fn compare_sequence(
    src: &volcanica_core::cfg::Block,
    code: &[Selected],
    probe: Option<Probe>,
    release: Option<(u32, i64)>,
    rbp: bool,
) -> Result<()> {
    let stack_effect = |i: &Decoded, pc| -> Result<Option<(u32, Option<i64>, Option<Operand>)>> {
        if rbp
            && i.mnemonic == "lea"
            && i.flow == Flow::Next
            && i.modifier.is_none()
            && let [
                Register {
                    name: "rsp",
                    bits: 64,
                },
                mem @ Memory {
                    base: Some("rbp"),
                    index: None,
                    segment: None,
                    address_bits: 64,
                    ..
                },
            ] = i.operands.as_slice()
        {
            return Ok(Some((pc, None, Some(*mem))));
        }
        let d = delta(i, pc, probe, release)?;
        let mix = stack_xor(i);
        Ok((d != 0 || mix).then(|| (pc, Some(d), mix.then(|| i.operands[0]))))
    };
    let mut expected = Vec::new();
    for loc in &src.instructions {
        expected.extend(stack_effect(&loc.instruction, loc.rva)?);
    }
    let mut actual = Vec::new();
    for s in code {
        actual.extend(stack_effect(&s.inst, s.sources[0])?);
    }
    ensure!(expected == actual, "changed RSP sequence");
    Ok(())
}

/// Split code ranges may enter with an established frame. Only consume
/// existing metadata. Zero-offset operations precede this range.
pub(super) fn inherited_stack(a: &Analyzer<'_>, entry: u32) -> Result<i64> {
    let Some(mut frame) = a.map().lookup(entry) else {
        return Ok(0);
    };
    let mut seen = BTreeSet::new();
    let mut bytes = 0i64;
    while let Some(u) = frame.unwind.as_ref() {
        ensure!(seen.insert(frame.range.begin_rva), "cyclic unwind chain");
        if frame.range.begin_rva != entry || u.codes.iter().all(|c| c.end_offset == 0) {
            bytes = bytes
                .checked_add(i64::try_from(u.stack_bytes)?)
                .context("inherited stack overflow")?;
        }
        let Some(parent) = u.chain else { break };
        frame = a
            .map()
            .lookup(parent.begin_rva)
            .filter(|f| f.range == parent)
            .context("unverified unwind parent")?;
    }
    Ok(bytes)
}

pub(super) fn stack(
    f: &Function,
    blocks: &BTreeMap<u32, Vec<Selected>>,
    inherited: i64,
    probe: Option<Probe>,
) -> Result<BTreeMap<u32, i64>> {
    fixed_stack(f, blocks, inherited, probe, &BTreeMap::new())
}

pub(super) fn fixed_stack(
    f: &Function,
    blocks: &BTreeMap<u32, Vec<Selected>>,
    inherited: i64,
    probe: Option<Probe>,
    releases: &BTreeMap<u32, i64>,
) -> Result<BTreeMap<u32, i64>> {
    walk_stack(f, blocks, inherited, |s, _| {
        delta(
            &s.inst,
            s.sources[0],
            probe,
            releases
                .get_key_value(&s.sources[0])
                .map(|(&pc, &amount)| (pc, amount)),
        )
    })
}

pub(super) fn rbp_release(i: &Decoded) -> Option<i32> {
    match (i.mnemonic, i.operands.as_slice()) {
        (
            "lea",
            [
                Register {
                    name: "rsp",
                    bits: 64,
                },
                Memory {
                    base: Some("rbp"),
                    index: None,
                    segment: None,
                    address_bits: 64,
                    bits: 0,
                    displacement,
                    ..
                },
            ],
        ) if i.modifier.is_none() && i.flow == Flow::Next => Some(*displacement),
        _ => None,
    }
}

/// Only called after validating the return suffix and comparing both
/// streams. LEA is an absolute restore relative to the established RBP.
pub(super) fn frame_stack(
    f: &Function,
    blocks: &BTreeMap<u32, Vec<Selected>>,
    frame: &framed::Frame,
) -> Result<BTreeMap<u32, i64>> {
    let fp = i64::from(frame.frame_pointer.context("missing frame pointer")?);
    let alloc = i64::from(frame.allocation);
    let saved = 8 * frame.saved.len() as i64;
    walk_stack(f, blocks, 0, |s, sp| {
        if let Some(disp) = rbp_release(&s.inst) {
            ensure!(
                sp == -alloc - saved && fp + i64::from(disp) == -saved,
                "inconsistent RBP release"
            );
            return Ok(alloc);
        }
        delta(&s.inst, s.sources[0], None, None)
    })
}

fn walk_stack(
    f: &Function,
    blocks: &BTreeMap<u32, Vec<Selected>>,
    inherited: i64,
    effect: impl Fn(&Selected, i64) -> Result<i64>,
) -> Result<BTreeMap<u32, i64>> {
    let mut exits = BTreeMap::new();
    let mut pending = VecDeque::from([(f.range.begin_rva, 0i64)]);
    while let Some((at, mut sp)) = pending.pop_front() {
        for s in &blocks[&at] {
            sp = sp.checked_add(effect(s, sp)?).context("RSP overflow")?;
        }
        if let Some(other) = exits.insert(at, sp) {
            ensure!(other == sp, "incompatible RSP deltas at {at:#x}");
            continue;
        }
        let b = &f.blocks[&at];
        if matches!(b.exit, Exit::Return { .. }) {
            ensure!(
                sp == inherited,
                "unbalanced return at {at:#x}: {sp}, inherited {inherited}"
            );
        }
        if matches!(b.exit, Exit::Call { .. }) {
            let sp = sp.checked_sub(inherited).context("call depth overflow")?;
            ensure!(
                valid_call_frame(sp),
                "invalid call frame at {at:#x}, delta {sp}"
            );
        }
        for e in b.exit.edges(None) {
            pending.push_back((e.rva, sp));
        }
    }
    Ok(exits)
}

#[cfg(test)]
#[path = "../../../tests/unit/codegen/allocate.rs"]
mod tests;

pub(super) fn vector_homes(graph: &volcanica_core::cfg::Graph) -> usize {
    // EVEX already present in the input permits pinned ZMM16..31 homes.
    // Selection preserves each register index. No widening of legacy operands,
    // scratch allocation or spill slots is allowed.
    if graph.instructions().any(|l| {
        l.instruction
            .modifier
            .is_some_and(|m| m.starts_with("evex"))
    }) {
        32
    } else {
        16
    }
}
