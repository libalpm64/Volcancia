//! Must-write analysis for local aliases and output pointers. These facts
//! supplement the ordinary slot check only after an uninitialized read.
use super::*;
use cfg::{EdgeKind, Resolution};
use std::collections::VecDeque;

const ARG: [usize; 4] = [1, 2, 8, 9];
mod conditions;
mod effects;
mod origins;
pub(super) use effects::Cache as EffectCache;
pub(super) mod paths;
pub use conditions::Guard;
use conditions::{Cases, Status};
const STACK: u8 = 16;
type Pointer = (u8, i32); // argument index or STACK, signed byte offset
type Bytes = BTreeSet<Pointer>;

#[derive(Clone, Default, PartialEq, Eq)]
struct State {
    regs: [Option<Pointer>; 16],
    saved: provenance::Fields<Pointer>,
    outputs: Bytes,
    // A local read proof needs all alias kills but never publishes
    // a summary of the root function's writes through input pointers.
    local_only: bool,
    // May-escape at a join. Never use absence of an observed escape as
    // evidence that an unknown machine pointer is disjoint from the frame.
    escaped: bool,
    status: Status,
}

impl State {
    fn entry(frame: &Frame) -> Self {
        let mut s = Self::default();
        s.regs[4] = Some((STACK, -frame.size()));
        s.regs[5] = frame.frame_pointer.map(|d| (STACK, d));
        for (arg, reg) in ARG.into_iter().enumerate() {
            s.regs[reg] = Some((arg as u8, 0));
        }
        s
    }

    fn bindings(&self, frame: &Frame) -> [Option<Pointer>; 16] {
        std::array::from_fn(|n| {
            if n < 4 {
                self.regs[ARG[n]]
            } else if 8 * (n + 1) <= frame.usable() as usize {
                self.saved.get(&(8 * n as i32 - frame.size())).copied()
            } else {
                None
            }
        })
    }

    fn meet(&mut self, other: &Self) {
        self.escaped |= other.escaped;
        self.status.meet(&other.status);
        for (reg, incoming) in self.regs.iter_mut().zip(other.regs) {
            if *reg != incoming {
                *reg = None;
            }
        }
        provenance::intersect(&mut self.saved, &other.saved);
        self.outputs.retain(|p| other.outputs.contains(p));
    }

    fn address(&self, op: Operand) -> Option<Pointer> {
        let base_mem!(name, displacement, _) = op else {
            return None;
        };
        let (reg, _) = integer_view(name, 64)?;
        let (base, offset) = self.regs[reg]?;
        Some((base, offset.checked_add(displacement)?))
    }

    fn pointer(&self, op: Operand) -> Option<Pointer> {
        match op {
            Operand::Register { bits: 64, .. } => self.regs[reg_num(op)? as usize],
            Operand::Memory { bits: 64, .. } => {
                let (STACK, offset) = self.address(op)? else {
                    return None;
                };
                self.saved.get(&offset).copied()
            }
            _ => None,
        }
    }

    fn store(
        &mut self,
        frame: &Frame,
        ptr: Option<Pointer>,
        len: u16,
        value: Option<Pointer>,
        local: &mut BTreeSet<i32>,
    ) -> Result<()> {
        if matches!(value, Some((STACK, _)))
            && !matches!(ptr,Some((STACK,n)) if n >= -frame.size() && n.saturating_add(i32::from(len))<=frame.private_end())
        {
            self.escaped = true;
        }
        let Some((base, offset)) = ptr else {
            self.saved.clear();
            return Ok(());
        };
        let end = offset
            .checked_add(i32::from(len))
            .context("output offset overflow")?;
        if base == STACK {
            provenance::kill(&mut self.saved, offset, end);
            let private = offset >= -frame.size() && end <= frame.private_end();
            if private || (offset >= 8 && end <= 40) {
                local.extend(offset..end);
                if let Some(p) = value.filter(|_| len == 8) {
                    self.saved.insert(offset, p);
                }
            }
        } else {
            // An incoming pointer cannot designate our private unescaped frame.
            // It may alias a home slot, so discard pointer reloads conservatively.
            self.saved.clear();
            if !self.local_only {
                self.outputs.extend((offset..end).map(|n| (base, n)));
                ensure!(self.outputs.len() <= 1024, "output summary too large");
            }
        }
        Ok(())
    }

    fn step(&mut self, frame: &Frame, i: &Decoded, local: &mut BTreeSet<i32>) -> Result<()> {
        use Operand::*;
        arguments::transfer(frame, i, 0).context("unknown frame effect")?;
        let op = i.mnemonic;
        if slots::identity_barrier(i) {
            return Ok(());
        }
        if let Some(width) = i.repeat_width() {
            // Win64 enters with DF clear. A direction change is outside
            // arguments::transfer and invalidates this entire proof.
            let bytes = self
                .status
                .constant(1)
                .filter(|n| *n <= 512)
                .map(|n| n as u16 * width);
            if let Some(len) = bytes {
                if len != 0 {
                    self.store(frame, self.regs[7], len, None, local)?;
                }
            } else {
                self.saved.clear();
            }
            self.status = Status::default();
            self.regs[1] = None;
            self.regs[7] = None;
            if op.starts_with("movs") {
                self.regs[6] = None;
            }
            return Ok(());
        }
        if i.is_prefetch() || matches!(op, "nop" | "endbr64" | "cmp" | "test" | "bt" | "vzeroupper")
        {
            return Ok(());
        }
        if matches!(op, "cbw" | "cwde" | "cdqe") {
            self.regs[0] = None;
            return Ok(());
        }
        if matches!(op, "cwd" | "cdq" | "cqo") {
            self.regs[2] = None;
            return Ok(());
        }
        if matches!(op, "mul" | "div" | "idiv") || (op == "imul" && i.operands.len() == 1) {
            self.regs[0] = None;
            self.regs[2] = None;
            return Ok(());
        }
        let Some((&dst, rest)) = i.operands.split_first() else {
            bail!("unsupported implicit destination")
        };
        let value = match (op, rest) {
            ("lea", [src]) => self.address(*src),
            (
                "add" | "sub",
                [
                    Immediate {
                        raw,
                        encoded_bits,
                        sign_extended,
                    },
                ],
            ) if matches!(dst, Register { bits: 64, .. }) => {
                let shift = 64 - encoded_bits;
                let delta = if *sign_extended {
                    ((*raw << shift) as i64) >> shift
                } else {
                    *raw as i64
                };
                let delta = if op == "sub" {
                    delta.wrapping_neg()
                } else {
                    delta
                };
                self.pointer(dst)
                    .and_then(|(base, n)| Some((base, n.checked_add(i32::try_from(delta).ok()?)?)))
            }
            ("mov", [src]) => self.pointer(*src),
            _ => None,
        };
        match dst {
            Register { bits, .. } => {
                if let Some(r) = reg_num(dst) {
                    self.regs[r as usize] = value.filter(|_| bits == 64);
                } else {
                    ensure!(bits == 128, "unknown register write");
                }
            }
            Memory { bits, .. } => {
                let addr = self.address(dst);
                if op == "mov" || slots::caller_vector_move(op) || op.starts_with("set") {
                    self.store(frame, addr, bits / 8, value, local)?;
                } else {
                    self.saved.clear();
                }
            }
            _ => bail!("unsupported destination"),
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct StackWrite {
    pub site_rva: u32,
    pub callee_rva: Option<u32>,
    pub entry_offset: i32,
    pub bytes: u16,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub guard: Option<Guard>,
}

fn ranges(
    mut offsets: BTreeSet<i32>,
    site_rva: u32,
    callee_rva: Option<u32>,
    guard: Option<Guard>,
) -> impl Iterator<Item = StackWrite> {
    std::iter::from_fn(move || {
        let start = offsets.pop_first()?;
        let mut bytes = 1;
        while offsets.remove(&(start + i32::from(bytes))) {
            bytes += 1;
        }
        Some(StackWrite {
            site_rva,
            callee_rva,
            entry_offset: start,
            bytes,
            guard: guard.clone(),
        })
    })
}

#[derive(Clone, Default)]
struct Summary {
    returned_pointer: Option<Pointer>,
    // Intersected across returning paths.
    definite: Bytes,
    cases: Cases,
    // Nonconstant returns proved nonzero in the low 32 bits.
    nonzero: Option<Bytes>,
    // A zero low dword does not imply zero upper RAX.
    zero_eax: Option<Bytes>,
    // Union across all reachable instructions of a leaf. None means unbounded.
    possible: Option<Bytes>,
}

impl Summary {
    fn observe(&mut self, state: &State, frame: &Frame, i: &Decoded) {
        let Some(possible) = &mut self.possible else {
            return;
        };
        if i.flow == Flow::Call || i.modifier == Some("rep") {
            self.possible = None;
            return;
        }
        if i.flow != Flow::Next
            || i.is_prefetch()
            || matches!(i.mnemonic, "test" | "cmp" | "bt" | "nop")
        {
            return;
        }
        let Some(&op @ Operand::Memory { bits, .. }) = i.operands.first() else {
            return;
        };
        let Some((base, start)) = state.address(op) else {
            self.possible = None;
            return;
        };
        let Some(end) = start.checked_add(i32::from(bits / 8)) else {
            self.possible = None;
            return;
        };
        if base == STACK {
            // Local frame stores and the callee's four home slots cannot
            // overlap a caller spill outside the reserved outgoing area.
            if start < -frame.size() || end > 40 {
                self.possible = None;
            }
        } else {
            possible.extend((start..end).map(|n| (base, n)));
            if possible.len() > 1024 {
                self.possible = None;
            }
        }
    }

    fn invalidate(&self, state: &mut State, frame: &Frame) {
        let bindings = state.bindings(frame);
        let Some(owners) = self
            .possible
            .as_ref()
            .and_then(|writes| provenance::Contract::project(writes, &bindings))
        else {
            state.saved.clear();
            return;
        };
        // A write through an external owner may alias an escaped stack.
        if owners.keys().any(|&owner| owner != STACK) {
            state.saved.clear();
            return;
        }
        state.saved.retain(|&offset, _| offset >= 32 - frame.size());
        if let Some(local) = owners.get(&STACK) {
            for &byte in local.0.keys() {
                provenance::kill(&mut state.saved, byte, byte + 1);
            }
        }
    }
}

struct Analysis<'a, 'image> {
    image: &'a Analyzer<'image>,
    summaries: BTreeMap<u32, Summary>,
    active: BTreeSet<u32>,
    budget: usize,
    effects: Option<&'a EffectCache>,
    origins: bool,
    atomic_slots: BTreeMap<u32, i32>,
    conditional: bool,
    fixed: bool,
}

impl Analysis<'_, '_> {
    fn summary(&mut self, entry: u32) -> Summary {
        if let Some(summary) = self.summaries.get(&entry) {
            return summary.clone();
        }
        if self.active.len() >= 4 || self.budget == 0 || !self.active.insert(entry) {
            return Summary::default();
        }
        let result = (|| -> Result<Summary> {
            let g = self.image.at(entry)?;
            ensure!(
                g.origin == cfg::Origin::Runtime
                    && g.range.begin_rva == entry
                    && g.issues.is_empty(),
                "unverified callee"
            );
            let u = self
                .image
                .map()
                .lookup(entry)
                .and_then(|r| r.unwind.as_ref())
                .context("missing unwind")?;
            // A verified cookie-only handler has no returning landing pad.
            // Require the exact runtime row and keep all ordinary frame checks.
            if g.exception.is_some() || u.handler_rva.is_some() {
                ensure!(
                    self.origins && u.handler_rva.is_some(),
                    "unverified callee handler"
                );
                let row = self
                    .image
                    .map()
                    .lookup(entry)
                    .context("missing cookie owner")?
                    .range;
                ensure!(
                    row.begin_rva == entry && row.end_rva == g.range.end_rva,
                    "split cookie owner"
                );
                self.image.cookie_handler(row)?;
            }
            let frame = Frame::checked_prefix(g.instructions(), u, u.handler_rva)?;
            self.analyze(&g, &frame, None, &BTreeSet::new())
        })()
        .unwrap_or_default();
        self.active.remove(&entry);
        self.summaries.insert(entry, result.clone());
        result
    }

    fn call(
        &mut self,
        frame: &Frame,
        state: &mut State,
        target: Option<u32>,
        outer: &mut Summary,
        site: u32,
        local: &mut BTreeSet<i32>,
    ) -> Result<()> {
        ensure!(
            frame.size() % 16 == 8 && frame.usable() >= 32,
            "bad call frame"
        );
        if self.effects.is_some() && state.escaped {
            // A previously published frame address may have an alias
            // beyond the argument bindings visible at this call.
            state.saved.clear();
        }
        if let Some(cache) = self.effects
            && let Some(pc) = target
            && let Some(leaf) = cache.get(self.image, pc)
        {
            return leaf.apply(state, frame, local, outer);
        }
        // The ordinary Windows CRT contract applies only on normal return.
        // A declaration alone never supplies a length or a destination.
        if self.conditional
            && let Some(n) = state.status.constant(8).filter(|n| *n <= 4096)
            && let Some(target) = target
            && memory_import(self.image, target).is_some()
        {
            let destination = state.regs[1];
            if self.effects.is_some() && n != 0 {
                outer.include(frame, destination, n as u16);
            }
            state.status = Status::default();
            state.saved.retain(|&k, _| k >= 32 - frame.size());
            if n != 0 {
                state.store(frame, destination, n as u16, None, local)?;
            }
            for r in [1, 2, 8, 9, 10, 11] {
                state.regs[r] = None;
            }
            state.regs[0] = destination;
            return Ok(());
        }
        let summary = target.map(|entry| self.summary(entry)).unwrap_or_default();
        let args = state.bindings(frame);
        if self.effects.is_some() {
            outer.include_call(&summary, frame, &args);
            if summary.possible.is_none() {
                state.escaped |= args.iter().flatten().any(|&(base, _)| base == STACK);
            }
        }
        if self.conditional
            && let Some(target) = target
        {
            let mut mapped = Cases::new();
            for (&value, writes) in &summary.cases {
                let mut extra = Bytes::new();
                for &(arg, delta) in writes.difference(&summary.definite) {
                    if let Some((base, start)) = args[arg as usize] {
                        let at = start
                            .checked_add(delta)
                            .context("conditional offset overflow")?;
                        // A call invalidates its own shadow space. Exclude the
                        // return address, saved registers and undeclared slots.
                        if base != STACK
                            || (at >= 32 - frame.size() && at < frame.private_end())
                            || (8..40).contains(&at)
                        {
                            extra.insert((base, at));
                        }
                    }
                }
                mapped.insert(value, extra);
            }
            state.status = Status::after_call(site, target, mapped);
        } else {
            state.status = Status::default();
        }
        summary.invalidate(state, frame);
        for (arg, delta) in summary.definite {
            if let Some((base, start)) = args[arg as usize] {
                let addr = start
                    .checked_add(delta)
                    .context("output address overflow")?;
                state.store(frame, Some((base, addr)), 1, None, local)?;
            }
        }
        for r in [0, 1, 2, 8, 9, 10, 11] {
            state.regs[r] = None
        }
        if self.origins {
            state.regs[0] = summary
                .returned_pointer
                .and_then(|p| effects::bind(p, &args));
        }
        Ok(())
    }

    fn analyze(
        &mut self,
        g: &cfg::Graph,
        frame: &Frame,
        mut record: Option<&mut BTreeMap<u32, Vec<StackWrite>>>,
        stops: &BTreeSet<u32>,
    ) -> Result<Summary> {
        let mut summary = Summary {
            returned_pointer: None,
            definite: Bytes::new(),
            cases: Cases::new(),
            nonzero: None,
            zero_eax: None,
            possible: Some(Bytes::new()),
        };
        let root = g.range.begin_rva;
        let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
        let partition = self.conditional && record.is_none();
        let mut entry = State::entry(frame);
        // Root facts are consumed only as local slot events. Avoid
        // constructing an unused outgoing summary for a large caller.
        entry.local_only = self.origins && record.is_some();
        if partition {
            // These are symbolic inputs. They contribute to a caller only if
            // that caller actually passed a known pointer in the matching slot.
            for arg in 4..16u8 {
                entry.saved.insert(8 + i32::from(arg) * 8, (arg, 0));
            }
        }
        let key = (root, Bytes::new(), None);
        let mut incoming = BTreeMap::from([(key.clone(), entry)]);
        let mut queue = VecDeque::from([key]);
        let mut partitions = BTreeMap::<u32, usize>::new();
        let mut returned: Option<Bytes> = None;
        while let Some(key) = queue.pop_front() {
            let at = key.0;
            let b = blocks.get(&at).context("unknown block")?;
            // Only the fixed root may terminate at a validated breakpoint.
            // Do not turn a non-returning path into callee output evidence.
            if stops.contains(&at) {
                ensure!(
                    record.is_some()
                        && b.edges.is_empty()
                        && b.instructions
                            .last()
                            .is_some_and(|l| l.instruction.mnemonic == "int3"
                                && l.instruction.len == 1
                                && l.instruction.flow == Flow::Trap),
                    "invalid analysis stop"
                );
                continue;
            }
            self.budget = self
                .budget
                .checked_sub(1 + b.instructions.len())
                .context("summary budget")?;
            let mut state = incoming[&key].clone();
            let begin = if at == root { frame.body_start(b) } else { 0 };
            let code = b
                .instructions
                .iter()
                .map(|i| &i.instruction)
                .collect::<Vec<_>>();
            let ret = code.last().is_some_and(|i| i.flow == Flow::Return);
            let tail =
                self.conditional && matches!(b.edges.as_slice(), [edge] if tail::is_direct(edge));
            let stop = self.fixed
                && (record.is_some() || self.origins)
                && b.edges.is_empty()
                && code
                    .last()
                    .is_some_and(|i| i.flow == Flow::Trap && (matches!(i.mnemonic, "ud1" | "ud2")
                    // Only normal returns supply a callee result. A closed
                    // trap has no returning successor under this contract.
                    || (self.origins && partition && i.mnemonic=="int3" && i.len==1 && i.modifier.is_none())));
            let end = if stop {
                code.len() - 1
            } else if tail {
                frame.tail_epilogue(&code)?
            } else if ret {
                frame.epilogue(&code)?
            } else {
                code.len()
            };
            let mut writes = vec![];
            for item in b.instructions.get(begin..end).context("split frame")? {
                let i = &item.instruction;
                // The root uses a single merged state per block. On every
                // revisit replace the previous witness, including loss of
                // precision at a join. Publish only after convergence.
                if self.origins
                    && record.is_some()
                    && (i.modifier == Some("lock") || i.mnemonic == "xchg")
                {
                    self.atomic_slots.remove(&item.rva);
                    if let Some((STACK, offset)) =
                        i.operands.first().and_then(|&op| state.address(op))
                    {
                        self.atomic_slots.insert(item.rva, offset);
                    }
                }
                if self.origins && state.origin_step(frame, i, &mut summary)? {
                    continue;
                }
                // Only the root has passed the fixed frame and atomic
                // operand verifier. Lose all cached pointers and predicates
                // on a possible alias. Never publish this as a callee fact.
                if self.fixed
                    && record.is_some()
                    && (i.modifier == Some("lock")
                        || i.mnemonic == "xchg" && slots::memory_operand(i).is_some())
                {
                    if self.effects.is_some() {
                        state.atomic(i)?;
                        continue;
                    }
                    state.saved.clear();
                    state.status = Status::default();
                    state.regs = [None; 16];
                    state.regs[4] = Some((STACK, -frame.size()));
                    state.regs[5] = frame.frame_pointer.map(|d| (STACK, d));
                    continue;
                }
                if self.effects.is_none() || i.flow != Flow::Call {
                    summary.observe(&state, frame, i);
                }
                let mut local = BTreeSet::new();
                let target = match i.flow {
                    Flow::Next => {
                        // Compute address inputs before the instruction replaces
                        // its destination or changes known scalar values.
                        let derived = self.origins.then(|| state.derived_pointer(i)).flatten();
                        if self.conditional {
                            let addr = |n| i.operands.get(n).and_then(|&op| state.address(op));
                            state.status.step(i, addr(0), addr(1));
                        }
                        state.step(frame, i, &mut local)?;
                        if let Some((r, p)) = derived {
                            state.regs[r] = Some(p);
                        }
                        None
                    }
                    Flow::Call => {
                        let target = i.direct_target().and_then(|r| u32::try_from(r).ok());
                        self.call(
                            frame,
                            &mut state,
                            target,
                            &mut summary,
                            item.rva,
                            &mut local,
                        )?;
                        target
                    }
                    Flow::Jump | Flow::Conditional => continue,
                    _ => bail!("unsupported exit"),
                };
                if record.is_none() {
                    continue;
                }
                if i.flow == Flow::Next
                    && matches!(i.operands.first(), Some(Operand::Memory { base: Some(r), .. })
                        if *r == "rsp" || (*r == "rbp" && frame.frame_pointer.is_some()))
                {
                    continue;
                }
                writes.extend(ranges(local, item.rva, target, None));
            }
            if let Some(sites) = record.as_deref_mut() {
                sites.insert(at, writes);
            }
            if stop {
                continue;
            }
            if tail {
                // A restored direct tail transfers control without a new
                // outgoing area. Preserve the caller's existing must-writes,
                // never infer a return value from its pre-jump RAX.
                summary.possible = None;
                if partition {
                    let target = u32::try_from(b.edges[0].target_rva.context("tail target")?)?;
                    let child = self.summary(target);
                    let map = |writes: &Bytes| -> Bytes {
                        writes
                            .iter()
                            .filter_map(|&(arg, delta)| {
                                let (base, offset) = if let Some(&r) = ARG.get(arg as usize) {
                                    state.regs[r]?
                                } else {
                                    *state.saved.get(&(8 + 8 * i32::from(arg)))?
                                };
                                // Restoring RSP ends the lifetime of this frame.
                                (base != STACK).then_some((base, offset.checked_add(delta)?))
                            })
                            .collect()
                    };
                    let cases = child
                        .cases
                        .iter()
                        .map(|(&v, bytes)| (v, map(bytes)))
                        .collect();
                    state.outputs.extend(map(&child.definite));
                    ensure!(state.outputs.len() <= 1024, "output summary too large");
                    state.status = Status::after_call(b.edges[0].from_rva, target, cases);
                }
            }
            if ret || tail {
                if self.origins {
                    // No pre-tail RAX or local frame address escapes as a result.
                    let result = state.regs[0].filter(|&(arg, _)| ret && arg < STACK);
                    if returned.is_none() {
                        summary.returned_pointer = result;
                    } else if summary.returned_pointer != result {
                        summary.returned_pointer = None;
                    }
                }
                if partition {
                    state.status.returns(&state.outputs, &mut summary.cases);
                    ensure!(summary.cases.len() <= 64, "return case budget");
                }
                if let Some(out) = &mut returned {
                    out.retain(|p| state.outputs.contains(p));
                } else {
                    returned = Some(state.outputs);
                }
                continue;
            }
            let mut has_edge = false;
            for e in &b.edges {
                if e.kind == EdgeKind::Call {
                    continue;
                }
                ensure!(e.resolution == Resolution::Block, "open edge");
                let dest = u32::try_from(e.target_rva.context("unknown edge")?)?;
                ensure!(dest != root || frame.prologue.is_empty(), "frame reentry");
                has_edge = true;
                let mut outgoing = state.clone();
                if self.conditional
                    && let Some(last) = b.instructions.last()
                    && last.instruction.flow == Flow::Conditional
                    && matches!(e.kind, EdgeKind::Taken | EdgeKind::Fallthrough)
                    && b.edges
                        .iter()
                        .filter(|other| other.target_rva == e.target_rva)
                        .count()
                        == 1
                    && let Some((site, callee, guard, bytes)) =
                        state.status.on_edge(last, dest, e.kind == EdgeKind::Taken)
                {
                    let mut offsets = BTreeSet::new();
                    for (base, n) in bytes {
                        if base == STACK {
                            offsets.insert(n);
                        } else {
                            outgoing.outputs.insert((base, n));
                        }
                    }
                    ensure!(outgoing.outputs.len() <= 1024, "output summary too large");
                    if let Some(sites) = record.as_deref_mut() {
                        let list = sites.get_mut(&at).context("missing branch record")?;
                        list.extend(ranges(offsets, site, Some(callee), Some(guard)));
                    }
                }
                // Retain distinct written-byte sets through shared epilogues.
                // Bound state growth and fail closed on budget exhaustion.
                let next = if partition {
                    (dest, outgoing.outputs.clone(), outgoing.status.key())
                } else {
                    (dest, Bytes::new(), None)
                };
                if let Some(prev) = incoming.get_mut(&next) {
                    let old = prev.clone();
                    prev.meet(&outgoing);
                    if *prev == old {
                        continue;
                    }
                } else {
                    let count = partitions.entry(dest).or_default();
                    *count += 1;
                    ensure!(*count <= 32, "return partition budget");
                    incoming.insert(next.clone(), outgoing);
                }
                queue.push_back(next);
            }
            ensure!(has_edge, "unknown successor");
        }
        if record.is_some() && !stops.is_empty() {
            // Local events are consumed by the slot checker. Never publish
            // a return summary for a root that terminates only at a trap.
            return Ok(summary);
        }
        summary.definite = returned.context("no return")?;
        Ok(summary)
    }
}

pub(super) fn recover(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    events: &mut BTreeMap<u32, Vec<Access>>,
    conditional: bool,
) -> Result<Vec<StackWrite>> {
    recover_until(
        a,
        g,
        frame,
        events,
        conditional,
        &BTreeSet::new(),
        Mode::Ordinary,
    )
}

pub(super) enum Mode<'a> {
    Ordinary,
    Fixed,
    WithEffects(&'a EffectCache),
    Origins(&'a EffectCache, &'a mut BTreeMap<u32, i32>),
}

pub(super) fn recover_until(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    events: &mut BTreeMap<u32, Vec<Access>>,
    conditional: bool,
    stops: &BTreeSet<u32>,
    mode: Mode<'_>,
) -> Result<Vec<StackWrite>> {
    let mut analysis = Analysis {
        image: a,
        summaries: BTreeMap::new(),
        active: BTreeSet::from([g.range.begin_rva]),
        budget: 100_000,
        conditional,
        fixed: !matches!(mode, Mode::Ordinary),
        origins: matches!(mode, Mode::Origins(..)),
        atomic_slots: BTreeMap::new(),
        effects: if let Mode::WithEffects(cache) | Mode::Origins(cache, _) = mode {
            Some(cache)
        } else {
            None
        },
    };
    let mut facts = BTreeMap::new();
    analysis.analyze(g, frame, Some(&mut facts), stops)?;
    if let Mode::Origins(_, slots) = mode {
        *slots = analysis.atomic_slots;
    }
    for (at, writes) in &facts {
        let block = events.get_mut(at).context("missing block")?;
        block.extend(writes.iter().filter(|w| w.guard.is_none()).map(|w| Access {
            source_rva: w.site_rva,
            preserves_bytes: false,
            entry_offset: w.entry_offset,
            bytes: w.bytes,
            read: false,
            write: true,
        }));
        block.sort_by_key(|op| op.source_rva);
    }
    Ok(facts.into_values().flatten().collect())
}
