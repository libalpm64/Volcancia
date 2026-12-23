//! A caller's entry is unconstrained. Incoming sites explain individual
//! contexts, never justify assuming a global value at independent entry.
use super::*;
#[path = "context_entry.rs"]
mod entry;
#[path = "context_flow.rs"]
mod flow;
pub use entry::{EntryFlow, EntryInventory, EntryOrigin, IncomingWord};
pub use flow::{Transition, WordState};

#[derive(Default, Debug, Serialize)]
pub struct GlobalContext {
    pub transition: Option<Transition>,
    pub call_effects: BTreeMap<u32, (u32, Transition)>,
    pub summary_stops: BTreeSet<(u32, &'static str)>,
    pub nonzero_edges: BTreeSet<u32>,
    pub zero_edges: BTreeSet<u32>,
    pub stores: BTreeSet<(u32, bool)>,
    pub establishing_calls: BTreeSet<(u32, bool)>,
    pub preserving_calls: BTreeSet<(u32, u32)>,
    pub barriers: BTreeSet<(u32, &'static str)>,
    pub entry_unknown: bool,
    pub incomplete: bool,
    pub nonzero_on_all_paths: bool,
    pub incoming: BTreeMap<u32, u32>,
}

#[derive(Debug, Serialize)]
pub struct OutputProbe {
    pub hypothesis: CallbackContract,
    pub target: u32,
    pub widths: BTreeSet<u16>,
    pub would_compile: bool,
    pub unresolved: BTreeSet<u32>,
    pub stop: Option<String>,
}

fn word(item: &cfg::Located, op: Operand, slot: u32) -> bool {
    matches!(op,base_mem!("rip", displacement, 32)
    if i64::from(item.rva)+i64::from(item.instruction.len)+i64::from(displacement)==i64::from(slot))
}

fn guard(block: &cfg::Block, kind: EdgeKind, slot: u32) -> Option<bool> {
    use Operand::*;
    let (branch, body) = block.instructions.split_last()?;
    let taken = match kind {
        EdgeKind::Taken => true,
        EdgeKind::Fallthrough => false,
        _ => return None,
    };
    let nonzero = match branch.instruction.mnemonic {
        "jne" => taken,
        "je" => !taken,
        _ => return None,
    };
    let (check, body) = body.split_last()?;
    let i = &check.instruction;
    if i.modifier.is_some() {
        return None;
    }
    match (i.mnemonic, i.operands.as_slice()) {
        ("cmp", [src, Immediate { raw: 0, .. }]) if word(check, *src, slot) => Some(nonzero),
        ("test", [a @ Register { bits: 32, .. }, b]) if a == b => {
            let load = body.last()?;
            let l = &load.instruction;
            (l.mnemonic == "mov"
                && l.modifier.is_none()
                && matches!(l.operands.as_slice(),[dst,src] if dst==a && word(load,*src,slot)))
            .then_some(nonzero)
        }
        _ => None,
    }
}

// Explicitly whitelist operations that cannot write the flag word.
// Even a call with no output pointer can change global state.
fn transparent(i: &Decoded) -> bool {
    if slots::identity_barrier(i) {
        return true;
    }
    if i.modifier.is_some() {
        return false;
    }
    if matches!(i.flow, Flow::Conditional | Flow::Jump) {
        return true;
    }
    if i.flow != Flow::Next {
        return false;
    }
    match i.mnemonic {
        "test" | "cmp" | "nop" | "lea" | "endbr64" | "bt" | "cdqe" | "cdq" | "cqo" | "comisd"
        | "ucomisd" => true,
        op if op.starts_with("set") => matches!(i.operands.as_slice(), [Operand::Register { .. }]),
        "mov" | "movzx" | "movsx" | "movsxd" | "add" | "sub" | "and" | "or" | "xor" | "inc"
        | "dec" | "neg" | "not" | "shl" | "shr" | "sar" | "imul" | "pxor" | "movsd" | "movapd"
        | "divsd" => {
            matches!(i.operands.first(), Some(Operand::Register { .. }))
        }
        _ => false,
    }
}

// A validated local or ABI home slot is disjoint from the image word.
// A guessed RBP base, an index or a segmented address is insufficient.
fn private_store(i: &Decoded, frame: &Frame) -> bool {
    let Some(base_mem!(base, displacement, bits)) = i.operands.first() else {
        return false;
    };
    if i.modifier.is_some()
        || !matches!(
            i.mnemonic,
            "mov" | "add" | "sub" | "inc" | "dec" | "and" | "or" | "xor"
        )
    {
        return false;
    }
    let start = match *base {
        "rsp" => Some(-frame.size()),
        "rbp" => frame.frame_pointer,
        _ => None,
    }
    .and_then(|b| b.checked_add(*displacement));
    start.is_some_and(|n| {
        n.checked_add(i32::from(*bits / 8))
            .is_some_and(|end| (n >= -frame.size() && end <= 0) || (n >= 8 && end <= 40))
    })
}

impl GlobalContext {
    /// Restrict this site to one incoming context without changing its independent proof.
    pub fn under_entry(&self, entry: WordState) -> WordState {
        if entry == WordState::Unreachable {
            return entry;
        }
        match self.transition {
            Some(t) if !self.incomplete => match entry {
                WordState::Zero => t.from_zero,
                WordState::Nonzero => t.from_nonzero,
                _ => t.result,
            },
            _ => WordState::Unknown,
        }
    }
}

impl CallerIndex<'_, '_> {
    /// Global word on normal return, partitioned by incoming value and EAX.
    /// None indicates no complete summary was available.
    pub fn global_effect(&self, owner: u32, slot: u32) -> Result<Option<Transition>> {
        ensure!(
            slot.checked_add(4)
                .is_some_and(|end| end <= self.image.map().headers.image_size),
            "invalid global"
        );
        let graph = switches::extend(self.image, self.image.at(owner)?);
        ensure!(graph.range.begin_rva == owner, "wrong function");
        Ok(flow::Engine::new(self.image, slot)
            .returns(&graph)
            .map(|r| r.describe()))
    }

    /// Evaluate a specific outer-to-inner chain of (owner, call site) pairs.
    /// Other paths to the same functions do not inherit its result.
    pub fn global_chain(&self, chain: &[(u32, u32)], slot: u32) -> Result<Vec<WordState>> {
        ensure!((1..=8).contains(&chain.len()), "global chain length");
        let mut state = WordState::Unknown;
        let mut states = Vec::new();
        for (n, &(owner, site)) in chain.iter().enumerate() {
            if let Some(&(target, _)) = chain.get(n + 1) {
                ensure!(
                    self.sites.get(&target).is_some_and(|sites| sites
                        .iter()
                        .any(|s| s.owner == owner && s.pc == site)),
                    "disconnected call chain"
                );
            }
            state = self.global_context(owner, site, slot)?.under_entry(state);
            states.push(state);
        }
        Ok(states)
    }

    /// Does a 32-bit image word have to be nonzero immediately before this call?
    /// Assumes sequential execution. Unknown side effects stop propagation.
    pub fn global_context(&self, owner: u32, site: u32, slot: u32) -> Result<GlobalContext> {
        ensure!(
            slot.checked_add(4)
                .is_some_and(|end| end <= self.image.map().headers.image_size),
            "invalid global"
        );
        let g = switches::extend(self.image, self.image.at(owner)?);
        ensure!(g.range.begin_rva == owner, "wrong caller");
        let frame = (|| {
            outgoing(self.image, &g)
                .ok()?
                .1
                .get(&site)
                .copied()
                .flatten()?;
            let u = self.image.map().lookup(owner)?.unwind.as_ref()?;
            Frame::checked_prefix(g.blocks.first()?.instructions.iter(), u, None).ok()
        })();
        let mut engine = flow::Engine::new(self.image, slot);
        let transition = engine.at(&g, site).map(|r| r.describe());
        let mut out = GlobalContext {
            transition,
            call_effects: engine
                .calls
                .iter()
                .map(|(&pc, &(target, r))| (pc, (target, r.describe())))
                .collect(),
            summary_stops: engine.stops,
            incomplete: !g.issues.is_empty() || g.exception.is_some(),
            ..Default::default()
        };
        for s in self.sites.get(&owner).into_iter().flatten() {
            out.incoming.insert(s.pc, s.owner);
        }
        let mut parents = BTreeMap::<u32, Vec<_>>::new();
        let mut start = None;
        for (idx, b) in g.blocks.iter().enumerate() {
            if let Some(pos) = b
                .instructions
                .iter()
                .position(|l| l.rva == site && l.instruction.flow == Flow::Call)
            {
                start = Some((idx, pos));
            }
            for edge in &b.edges {
                if edge.kind == EdgeKind::Call {
                    continue;
                }
                if edge.resolution == Resolution::Block {
                    if let Some(dest) = edge.target_rva.and_then(|d| u32::try_from(d).ok()) {
                        parents.entry(dest).or_default().push((idx, edge.kind));
                    } else {
                        out.incomplete = true
                    }
                } else if edge.resolution == Resolution::Indirect {
                    out.incomplete = true
                }
            }
        }
        let mut work = vec![start.context("missing call site")?];
        let mut seen = BTreeSet::new();
        'walk: while let Some((idx, end)) = work.pop() {
            if !seen.insert((idx, end)) {
                continue;
            }
            let b = &g.blocks[idx];
            for l in b.instructions[..end].iter().rev() {
                let i = &l.instruction;
                if i.mnemonic == "mov"
                    && i.modifier.is_none()
                    && let [dst, Operand::Immediate { raw, .. }] = i.operands.as_slice()
                    && word(l, *dst, slot)
                {
                    out.stores.insert((l.rva, *raw as u32 != 0));
                    continue 'walk;
                }
                if let Some(f) = &frame
                    && (private_store(i, f)
                        || (b.begin_rva == owner
                            && i.mnemonic == "push"
                            && b.instructions
                                .iter()
                                .take(f.prologue.len())
                                .any(|x| x.rva == l.rva)))
                {
                    continue;
                }
                if i.flow == Flow::Call
                    && frame.is_some()
                    && let Some(pc) = i.direct_target().and_then(|r| u32::try_from(r).ok())
                    && engine.calls.get(&l.rva).is_some_and(|(_, v)| v.preserves())
                {
                    out.preserving_calls.insert((l.rva, pc));
                    continue;
                }
                if i.flow == Flow::Call
                    && let Some((_, effect)) = out.call_effects.get(&l.rva)
                    && matches!(effect.result, WordState::Zero | WordState::Nonzero)
                {
                    out.establishing_calls
                        .insert((l.rva, effect.result == WordState::Nonzero));
                    continue 'walk;
                }
                if !transparent(i) {
                    out.barriers.insert((
                        l.rva,
                        if i.flow == Flow::Call {
                            "call"
                        } else {
                            "possible write"
                        },
                    ));
                    continue 'walk;
                }
            }
            if b.begin_rva == owner {
                out.entry_unknown = true
            }
            if let Some(edges) = parents.get(&b.begin_rva) {
                for &(prev, kind) in edges {
                    let pred = &g.blocks[prev];
                    if let Some(nz) = guard(pred, kind, slot) {
                        let set = if nz {
                            &mut out.nonzero_edges
                        } else {
                            &mut out.zero_edges
                        };
                        set.insert(pred.instructions.last().unwrap().rva);
                    } else {
                        work.push((prev, pred.instructions.len()));
                    }
                }
            } else if b.begin_rva != owner {
                out.incomplete = true
            }
        }
        out.nonzero_on_all_paths = !out.incomplete
            && !out.entry_unknown
            && out.barriers.is_empty()
            && out.zero_edges.is_empty()
            && out.establishing_calls.iter().all(|s| s.1)
            && out.stores.iter().all(|s| s.1)
            && !(out.stores.is_empty() && out.nonzero_edges.is_empty());
        if let Some(t) = transition {
            out.nonzero_on_all_paths = !out.incomplete && t.result == WordState::Nonzero;
        }
        Ok(out)
    }

    /// Counterfactual only. No generated fragment escapes and the caller index
    /// retains no facts from the hypothesis.
    pub fn probe_direct_output(
        &self,
        target: u32,
        hypothesis: CallbackContract,
    ) -> Result<OutputProbe> {
        hypothesis.validate()?;
        ensure!(
            self.sites.get(&target).is_some_and(|sites| sites
                .iter()
                .any(|s| s.pc == hypothesis.site && s.owner == hypothesis.owner)),
            "wrong direct call binding"
        );
        let outcome =
            self.compile_evidence(hypothesis.owner, &[], true, Some((target, &hypothesis)));
        let (compiled, report, stop) = match outcome {
            Ok((Some(body), _)) => (true, body.read_proof, None),
            Ok((None, c)) => (
                false,
                None,
                Some(
                    c.and_then(|s| s.blocker)
                        .unwrap_or("stack contract")
                        .to_string(),
                ),
            ),
            Err(e) => {
                let stop = format!("{e:#}");
                let proof = e
                    .downcast::<Unproved>()
                    .ok()
                    .and_then(|u| u.report.map(|r| *r));
                (false, proof, Some(stop))
            }
        };
        let p = report.unwrap_or_default();
        let widths: BTreeSet<_> = p
            .callback_outputs
            .iter()
            .filter(|(c, _)| c == &hypothesis)
            .map(|(_, n)| *n)
            .collect();
        let would_compile = compiled
            && !widths.is_empty()
            && p.complete
            && p.unresolved.is_empty()
            && p.missing.is_empty();
        Ok(OutputProbe {
            hypothesis,
            target,
            widths,
            would_compile,
            unresolved: p.unresolved,
            stop,
        })
    }
}
