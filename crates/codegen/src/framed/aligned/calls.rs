//! A dynamically aligned outgoing area below a fixed, RBP-anchored save area.
//! Only exact relocated replay is supported. Calls are conditional barriers.
use super::*;

/// Every displacement below is relative to the aligned RSP. The equality
/// premise is the same entry RSP and paired external environment, including
/// the effects of every recorded opaque call. No output is a definite write.
#[derive(Debug, Serialize)]
pub struct AlignedContract {
    pub alignment: usize,
    pub private_end: usize,
    /// Extent reserved for Win64 shadow space and outgoing pointer slots.
    pub outgoing_bytes: usize,
    /// Explicit scratch load sites, including reads with a must-write proof.
    pub checked_reads: BTreeSet<u32>,
    /// Read RVA -> (displacement, byte count) after an opaque call.
    pub paired_reads: BTreeMap<u32, (usize, usize)>,
    /// Call RVA -> argument number (one-based) -> private pointer displacement.
    pub pointers: BTreeMap<u32, BTreeMap<usize, usize>>,
}

struct Event {
    pc: u32,
    span: std::ops::Range<usize>,
    read: bool,
    write: bool,
}

// Keep implicit stack operations, string instructions, segment overrides
// and unknown register effects out of the aligned proof.
fn supported(i: &Decoded) -> bool {
    let name = i.mnemonic;
    i.modifier.is_none()
        && (matches!(i.flow, Flow::Jump | Flow::Conditional) && i.direct_target().is_some()
            || i.flow == Flow::Next
                && (ops::integer(name)
                    || ops::scalar_sse(name)
                    || slots::caller_vector_move(name)
                    || slots::vector_compute(name)
                    || matches!(name, "nop" | "test" | "cmp" | "imul")
                    || name.starts_with("cmov")
                    || name.starts_with("set")
                    || name == "xchg" && i.operands.first() == i.operands.get(1)))
}

// A contiguous Win64 argument list after the 32-byte shadow. Only object
// pointers may be spilled here. No later code may reload a spilled address.
#[derive(Default)]
struct Setup {
    regs: BTreeMap<u8, usize>,
    args: BTreeMap<usize, usize>,
}
impl Setup {
    fn pointer(&mut self, reg: u8, at: usize) -> Result<()> {
        ensure!(
            matches!(reg, 0 | 1 | 8 | 9) && at.is_multiple_of(16),
            "invalid aligned pointer"
        );
        self.regs.insert(reg, at);
        Ok(())
    }
    fn check(&mut self, i: &Decoded) -> Result<bool> {
        if self.regs.is_empty() {
            return Ok(false);
        }
        match (i.mnemonic, i.operands.as_slice()) {
            ("mov", [base_mem!("rsp", d, 64), src @ Register { bits: 64, .. }]) => {
                let at = usize::try_from(*d)?;
                ensure!(
                    at >= 32 && at.is_multiple_of(8),
                    "invalid aligned argument slot"
                );
                let r = reg_num(*src).context("pointer spill")?;
                let origin = *self.regs.get(&r).context("unknown aligned pointer")?;
                ensure!(
                    self.args.insert(at / 8 + 1, origin).is_none(),
                    "duplicate outgoing argument"
                );
                Ok(true)
            }
            (
                "mov",
                [
                    Register {
                        name: "rdx",
                        bits: 64,
                    },
                    base_mem!("rsp", _, 64)
                    | Register {
                        name: "rsi",
                        bits: 64,
                    },
                ],
            ) => Ok(false),
            ("movaps" | "movdqa" | "pcmpeqd", _)
                if i.operands.iter().all(|op| {
                    matches!(op, Register { bits: 128, .. } | base_mem!("rsp", _, 128))
                }) =>
            {
                Ok(false)
            }
            _ => bail!("escaped aligned pointer"),
        }
    }
    fn finish(mut self, indirect: bool) -> Result<BTreeMap<usize, usize>> {
        ensure!(
            !indirect || !self.regs.contains_key(&0),
            "aligned stack call target"
        );
        for (arg, reg) in [(1, 1), (3, 8), (4, 9)] {
            self.args.insert(
                arg,
                *self
                    .regs
                    .get(&reg)
                    .context("missing aligned register pointer")?,
            );
        }
        let n = self.args.len() + 1;
        ensure!(
            n >= 5 && (5..=n).all(|a| self.args.contains_key(&a)),
            "noncontiguous aligned argument slots"
        );
        let distinct: BTreeSet<_> = self.args.values().copied().collect();
        ensure!(
            distinct.len() == self.args.len(),
            "overlapping aligned arguments"
        );
        Ok(self.args)
    }
}

pub(super) fn prove(
    index: &RangeCompiler<'_, '_>,
    g: &cfg::Graph,
    f: &Function,
    frame: &Frame,
    start: usize,
    align: usize,
) -> Result<Certificate> {
    let root = g.range.begin_rva;
    let size = frame.usable() as usize;
    // Win64 entry RSP is 8 mod 16. The fixed bottom is 0 mod 16.
    // Rounding it down adds 0,16,...,align-16 bytes below it. Using
    // only the original private prefix works for every residue.
    ensure!(
        frame.valid_call_frame()
            && frame.size() as usize + align - 16 + 8 <= 4096
            && frame.frame_pointer.is_some()
            && g.issues.is_empty()
            && g.exception.is_none()
            && g.blocks.first().is_some_and(|b| b.begin_rva == root)
            && g.blocks.len() == f.blocks.len(),
        "invalid anchored call frame"
    );
    let mut selected = BTreeMap::new();
    let mut events = BTreeMap::new();
    let mut calls = Vec::new();
    let mut pointers = BTreeMap::new();
    let mut outgoing = 32;
    let mut exits = 0;
    for b in &g.blocks {
        let pc = b.begin_rva;
        let block = f.blocks.get(&pc).context("missing aligned block")?;
        let last = b.instructions.last().context("empty aligned block")?;
        let call = last.instruction.flow == Flow::Call;
        let mut edges = vec![];
        let mut call_edges = 0;
        for e in &b.edges {
            if e.kind == cfg::EdgeKind::Call {
                ensure!(e.from_rva == last.rva, "misplaced aligned call");
                call_edges += 1;
            } else {
                let target = u32::try_from(e.target_rva.context("open aligned edge")?)?;
                ensure!(
                    e.resolution == cfg::Resolution::Block && target != root,
                    "external aligned edge"
                );
                edges.push(target);
            }
        }
        let mut actual: Vec<_> = block.exit.edges(None).map(|t| t.rva).collect();
        actual.sort_unstable();
        edges.sort_unstable();
        ensure!(
            edges == actual && call_edges == usize::from(call),
            "unmatched aligned edges"
        );
        let lo = if pc == root { start + 1 } else { 0 };
        let hi = if edges.is_empty() {
            ensure!(
                matches!(block.exit, Exit::Return { .. }) && !call,
                "unverified aligned exit"
            );
            exits += 1;
            suffix(frame, b)?
        } else {
            b.instructions.len() - usize::from(call)
        };
        let code = b
            .instructions
            .get(lo..hi)
            .context("overlapping aligned suffix")?;
        let mut setup = Setup::default();
        let mut accesses = vec![];
        for loc in code {
            let i = &loc.instruction;
            ensure!(supported(i), "invalid aligned operation {}", i.mnemonic);
            if let ("lea", [r @ Register { bits: 64, .. }, base_mem!("rsp", disp, 0)]) =
                (i.mnemonic, i.operands.as_slice())
            {
                ensure!(
                    call && usize::try_from(*disp)? + 16 <= size,
                    "aligned address outside argument setup"
                );
                setup.pointer(
                    reg_num(*r).context("aligned pointer result")?,
                    usize::try_from(*disp)?,
                )?;
                continue;
            }
            if setup.check(i)? {
                continue;
            }
            for (n, &op) in i.operands.iter().enumerate() {
                if let Some(r) = reg_num(op) {
                    ensure!(
                        !matches!(r, 4 | 5) && (!nonvolatile(r) || frame.saved.contains(&r)),
                        "aligned nonvolatile register"
                    );
                }
                if let Some(r) = Frame::xmm(op) {
                    ensure!(
                        frame.xmm_saves().any(|(k, _)| k == r),
                        "aligned unsaved vector"
                    );
                }
                if let Memory {
                    base,
                    index,
                    segment,
                    address_bits,
                    ..
                } = op
                {
                    ensure!(
                        segment.is_none()
                            && address_bits == 64
                            && !matches!(index, Some("rsp" | "esp" | "rbp" | "ebp"))
                            && !matches!(base, Some("rbp" | "ebp" | "esp")),
                        "unverified aligned frame base"
                    );
                    if base != Some("rsp") {
                        continue;
                    }
                    let base_mem!("rsp", disp, bits) = op else {
                        bail!("indexed aligned slot")
                    };
                    ensure!(
                        matches!(bits, 8 | 16 | 32 | 64 | 128),
                        "invalid aligned width"
                    );
                    let at = usize::try_from(disp)?;
                    let end = at + usize::from(bits / 8);
                    ensure!(
                        end <= size
                            && (!matches!(i.mnemonic, "movaps" | "movdqa")
                                || at.is_multiple_of(16)),
                        "outside aligned private area"
                    );
                    let store = n == 0
                        && matches!(
                            i.mnemonic,
                            "mov" | "movaps" | "movdqa" | "movlps" | "movss" | "pextrq"
                        );
                    ensure!(
                        n != 0 || store || matches!(i.mnemonic, "cmp" | "test" | "add"),
                        "unknown aligned effect"
                    );
                    accesses.push(Event {
                        pc: loc.rva,
                        span: at..end,
                        read: !store,
                        write: store || n == 0 && i.mnemonic == "add",
                    });
                }
            }
        }
        if call {
            let i = &last.instruction;
            let target = i.direct_target().map(u32::try_from).transpose()?;
            ensure!(edges==[b.end_rva] && (matches!(i.operands.as_slice(),[Register{name:"rax",bits:64}])
                || target.is_some_and(|t| !(root..g.range.end_rva).contains(&t))) &&
                block.ordered_effects().any(|(site,_,effect)|site==last.rva && matches!(effect,
                    ir::MemoryEffect::Call{target:t,continuation:Some(next)}
                    |ir::MemoryEffect::OpaqueCall{target:t,continuation:Some(next),..} if t==target && next==b.end_rva)), "invalid aligned call");
            independent::target(index.image_analyzer(), root, last.rva, i)?;
            let args = setup.finish(target.is_none())?;
            outgoing = outgoing.max((args.len() + 1) * 8);
            pointers.insert(last.rva, args);
            calls.push(PairedCallRead {
                opaque_guard: None,
                opaque_barrier: true,
                call_rva: last.rva,
                callee_rva: target.unwrap_or(0),
                path: [None; 4],
                read_rva: last.rva,
                entry_offset: 0,
                bytes: 0,
            });
        }
        events.insert(pc, accesses);
        selected.insert(
            pc,
            b.instructions
                .iter()
                .map(|l| Selected::new(l.rva, l.instruction.clone()))
                .collect(),
        );
    }
    ensure!(
        exits > 0 && !calls.is_empty() && outgoing <= size,
        "missing aligned exit or call"
    );
    frame.verify_restores(f, &selected, &BTreeSet::new(), &BTreeMap::new())?;
    let mut paired_reads = BTreeMap::new();
    let mut checked_reads = BTreeSet::new();
    // Before the first call even a single reaching uninitialized path is
    // fatal. At every opaque call, discard all initialization facts. Keep
    // post-call loads as explicit paired effects until overwritten.
    let mut flow = Worklist::new((root, false), vec![false; size], |old, new| {
        let mut changed = false;
        for (a, b) in old.iter_mut().zip(new) {
            changed |= *a && !*b;
            *a &= *b;
        }
        changed
    });
    let mut budget = g.blocks.len().saturating_mul(64);
    while let Some(key @ (pc, after)) = flow.pop() {
        budget = budget.checked_sub(1).context("aligned call flow budget")?;
        let mut defined = flow.state(key);
        for event in &events[&pc] {
            ensure!(
                event.span.start >= outgoing,
                "reload of outgoing aligned address"
            );
            let slice = &mut defined[event.span.clone()];
            if event.read {
                checked_reads.insert(event.pc);
            }
            if event.read && !slice.iter().all(|b| *b) {
                ensure!(after, "uninitialized aligned scratch at {:#x}", event.pc);
                paired_reads.insert(event.pc, (event.span.start, event.span.len()));
            }
            if event.write {
                slice.fill(true)
            }
        }
        let block = &f.blocks[&pc];
        let call = pointers.get(&block.exit_rva);
        if let Some(args) = call {
            for (&arg, &addr) in args {
                ensure!(
                    addr >= outgoing && addr + 16 <= size,
                    "aligned pointer exceeds private area"
                );
                if arg != 1 {
                    ensure!(
                        defined[addr..addr + 16].iter().all(|b| *b),
                        "undefined aligned argument"
                    );
                }
            }
            defined.fill(false);
        }
        for e in block.exit.edges(None) {
            flow.send((e.rva, after || call.is_some()), &defined);
        }
    }
    Ok(Certificate {
        contract: None,
        calls,
        conditional: Some(AlignedContract {
            alignment: align,
            private_end: size,
            outgoing_bytes: outgoing,
            checked_reads,
            paired_reads,
            pointers,
        }),
    })
}
