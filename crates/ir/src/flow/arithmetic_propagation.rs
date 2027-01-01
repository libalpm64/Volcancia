//! A byte is a copy of a recovered word only if *all* its writers agree.
//! Reachability from a grounded definition supplies candidates. Removing
//! conflicts and their descendants then closes cycles without assuming
//! that successive executions of one store produce the same value.
use super::*;
use std::collections::VecDeque;

const MAX_LINKS: usize = 600_000;
const MAX_WORK: usize = 2_400_000;

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq, PartialOrd, Ord)]
enum Lane {
    Ssa(Value, u8),
    Memory(usize),
}

impl Lane {
    fn memory(byte: ByteDef) -> Option<Self> {
        match byte {
            ByteDef::Store { store, offset } => Some(Self::Ssa(store, offset)),
            ByteDef::Phi { version } => Some(Self::Memory(version)),
            _ => None,
        }
    }
}

#[derive(Default)]
pub(super) struct CopiesGraph {
    parents: HashMap<Lane, Vec<(Lane, Option<usize>)>>,
    readers: HashMap<Lane, Vec<Lane>>,
    seeds: Option<usize>,
    links: usize,
}

#[derive(Default, Serialize)]
pub(in crate::ir) struct Report {
    pub limited: bool,
    work: usize,
    pub entry_inputs: BTreeMap<Value, Location>,
    pub values: BTreeMap<Value, Vec<Transfer>>,
    pub loads: usize,
    pub complete_loads: usize,
    pub loop_carried: usize,
    pub loop_slots: Vec<Slot>,
    pub loop_inputs: Vec<Slot>,
}

#[derive(Serialize)]
pub(in crate::ir) struct Transfer {
    byte_offset: u8,
    bytes: u8,
    source_byte: u8,
    sources: BTreeSet<Value>,
    #[serde(flatten)]
    evidence: Evidence,
}

#[derive(Serialize)]
pub(in crate::ir) struct Slot {
    block: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    edge: Option<usize>,
    entry_rsp_offset: i64,
    form: String,
    versions: Vec<usize>,
    #[serde(flatten)]
    transfer: Transfer,
}

// The caller must prove a complete, transparent edge. Neither an unknown
// call nor the absence of a summary can count as a missing alternative.
fn transparent(ix: &Copies<'_>, edge: usize) -> bool {
    let e = ix.control.edges[edge];
    match e.boundary {
        None => true,
        Some(Boundary::Call) => ix
            .control
            .calls
            .get(&e.from)
            .is_some_and(|s| s.summarized() && s.memory_barrier.is_none()),
        _ => false,
    }
}

impl CopiesGraph {
    fn link(&mut self, dst: Lane, src: Lane, edge: Option<usize>) -> Option<()> {
        if self.links == MAX_LINKS {
            return None;
        }
        self.links += 1;
        self.parents.entry(dst).or_default().push((src, edge));
        self.readers.entry(src).or_default().push(dst);
        Some(())
    }

    fn build(&mut self, ix: &Copies<'_>) -> Option<()> {
        use Lane::Ssa;
        let width = |v| ix.ty(v).unwrap().bits() / 8;
        for (version, phi) in ix.memory.phis.iter().enumerate() {
            if phi.external
                || phi.inputs.len() != ix.control.incoming[&phi.block].len()
                || phi
                    .inputs
                    .iter()
                    .any(|a| !transparent(ix, a.edge) || Lane::memory(a.source).is_none())
            {
                continue;
            }
            for arm in &phi.inputs {
                self.link(
                    Lane::Memory(version),
                    Lane::memory(arm.source)?,
                    Some(arm.edge),
                )?;
            }
        }
        for (&block, b) in &ix.f.blocks {
            let incoming = &ix.control.incoming[&block];
            if block != ix.control.entry && incoming.iter().all(|&e| transparent(ix, e)) {
                for &edge in incoming {
                    let args = ix.control.edges[edge].arguments(ix.f);
                    for (&loc, &dst) in &b.params {
                        for i in 0..width(dst) {
                            self.link(Ssa(dst, i), Ssa(args[&loc], i), Some(edge))?;
                        }
                    }
                }
            }
            if let Some(s) = ix.control.calls.get(&block)
                && s.summarized()
                && s.memory_barrier.is_none()
            {
                for r in s.results.values() {
                    if let Some(src) = r.from_input {
                        for i in 0..width(r.value) {
                            self.link(Ssa(r.value, i), Ssa(src, i), None)?;
                        }
                    }
                }
            }
            for d in &b.definitions {
                let n = d.ty.bits() / 8;
                for i in 0..n {
                    let dst = Ssa(d.value, i);
                    let src = match d.op {
                        atomic_access!() => break,
                        Op::Store { source, .. } => Ssa(source, i),
                        Op::Load { .. } => {
                            let Some(src) = Lane::memory(ix.memory.loads[&d.value][i as usize])
                            else {
                                continue;
                            };
                            src
                        }
                        Op::Extract { source, offset } if offset % 8 == 0 => {
                            Ssa(source, i + offset / 8)
                        }
                        Op::Extend { source, .. } if i < width(source) => Ssa(source, i),
                        Op::Insert { base, part, offset }
                            if offset % 8 == 0 && ix.ty(part)?.bits() % 8 == 0 =>
                        {
                            let (v, at) = crate::ir::inserted_slice(
                                base,
                                part,
                                offset,
                                ix.ty(part)?,
                                i * 8..i * 8 + 8,
                            )?;
                            Ssa(v, at / 8)
                        }
                        Op::ByteSwap { source } => Ssa(source, n - 1 - i),
                        Op::Select { yes, no, .. } => {
                            self.link(dst, Ssa(yes, i), None)?;
                            Ssa(no, i)
                        }
                        binary_op!(kind @ (Binary::Shl | Binary::LShr | Binary::AShr), lhs, rhs) => {
                            let Some(Op::Constant { bits }) = ix.definition(rhs).map(|d| d.op)
                            else {
                                break;
                            };
                            if bits % 8 != 0 || bits >= u64::from(d.ty.bits()) {
                                break;
                            }
                            let bytes = bits as u8 / 8;
                            let j = if kind == Binary::Shl {
                                i.wrapping_sub(bytes)
                            } else {
                                i + bytes
                            };
                            if j >= n {
                                continue;
                            }
                            Ssa(lhs, j)
                        }
                        _ => break,
                    };
                    self.link(dst, src, None)?;
                }
            }
        }
        Some(())
    }
}

// A label describes a byte of an immutable input expression, including
// its full width. Equal formulas can have different SSA definition IDs.
#[derive(Clone, Copy)]
struct Label {
    id: Value,
    byte: u8,
}

type Seeds = BTreeMap<Value, (u8, Word)>;

impl Label {
    fn agrees(self, other: Self, seeds: &Seeds) -> bool {
        self.byte == other.byte && (self.id == other.id || seeds[&self.id] == seeds[&other.id])
    }
}

fn spend(work: &mut usize, n: usize) -> Option<()> {
    *work += n;
    (*work <= MAX_WORK).then_some(())
}

impl CopiesGraph {
    fn solve(&self, seeds: &Seeds, work: &mut usize) -> Option<BTreeMap<Lane, Label>> {
        let mut labels = BTreeMap::new();
        let mut pending = VecDeque::new();
        for (&id, (bits, _)) in seeds {
            for byte in 0..bits / 8 {
                let lane = Lane::Ssa(id, byte);
                labels.insert(lane, Label { id, byte });
                pending.push_back(lane);
            }
        }
        // Seed only reachable copies. A closed, uninitialized cycle
        // never enters this map and cannot certify a different join.
        while let Some(src) = pending.pop_front() {
            let label = labels[&src];
            let Some(readers) = self.readers.get(&src) else {
                continue;
            };
            spend(work, readers.len())?;
            for &dst in readers {
                if let std::collections::btree_map::Entry::Vacant(e) = labels.entry(dst) {
                    e.insert(label);
                    pending.push_back(dst);
                }
            }
        }
        // The first proposal is not proof. Validate every incoming arm,
        // then invalidate transitively, including through back edges.
        for (&dst, &label) in &labels {
            if let Some(inputs) = self.parents.get(&dst) {
                spend(work, inputs.len())?;
                if inputs
                    .iter()
                    .any(|(src, _)| !labels.get(src).is_some_and(|&p| label.agrees(p, seeds)))
                {
                    pending.push_back(dst);
                }
            }
        }
        while let Some(dst) = pending.pop_front() {
            if labels.remove(&dst).is_some()
                && let Some(readers) = self.readers.get(&dst)
            {
                spend(work, readers.len())?;
                pending.extend(readers);
            }
        }
        Some(labels)
    }

    fn evidence(
        &self,
        ix: &Copies<'_>,
        first: Label,
        roots: &[Lane],
        work: &mut usize,
    ) -> Option<Transfer> {
        let mut sources = BTreeSet::new();
        let mut evidence = Evidence::default();
        crate::ir::dataflow::closure(roots.to_vec(), |lane, pending| {
            spend(work, 1)?;
            if let Lane::Ssa(v, _) = lane {
                match ix.bindings[v.0 as usize]? {
                    Binding::Local(d) => match d.op {
                        Op::Load { .. } => {
                            evidence.loads.insert(d.rva);
                        }
                        Op::Store { .. } => {
                            evidence.stores.insert(d.rva);
                        }
                        _ => {}
                    },
                    Binding::Call(at, _) => {
                        evidence.summarized_calls.insert(ix.control.calls[&at].site);
                    }
                    Binding::Param(..) => {}
                }
            }
            let Some(inputs) = self.parents.get(&lane) else {
                let Lane::Ssa(v, _) = lane else { return None };
                sources.insert(v);
                return Some(());
            };
            spend(work, inputs.len())?;
            for &(src, edge) in inputs {
                if let Some(id) = edge {
                    let e = ix.control.edges[id];
                    evidence.edges.insert(id);
                    if e.back_edge {
                        evidence.back_edges.insert(id);
                    }
                    if e.boundary == Some(Boundary::Call) {
                        evidence.summarized_calls.insert(e.site);
                    }
                }
                pending.push(src);
            }
            Some(())
        })?;
        Some(Transfer {
            byte_offset: match roots[0] {
                Lane::Ssa(_, i) => i,
                _ => 0,
            },
            bytes: roots.len() as u8,
            source_byte: first.byte,
            sources,
            evidence,
        })
    }

    fn publish(
        &self,
        ix: &Copies<'_>,
        exprs: &BTreeMap<Value, Expression>,
        report: &mut Report,
    ) -> Option<Vec<Value>> {
        let mut seeds: Seeds = exprs
            .iter()
            .map(|(&v, e)| (v, (e.bits, e.word.clone())))
            .collect();
        if ix.control.incoming[&ix.control.entry].is_empty() {
            for (&loc, &v) in &ix.f.blocks[&ix.control.entry].params {
                if Location::GPRS.contains(&loc) {
                    seeds.insert(v, (loc.ty().bits(), Word::atom(Source::Slice(v, 0))));
                    report.entry_inputs.insert(v, loc);
                }
            }
        }
        let labels = self.solve(&seeds, &mut report.work)?;
        let mut slots = BTreeMap::new();
        let headers: BTreeSet<_> = ix.control.loops.iter().filter_map(|l| l.header).collect();
        let rsp = ix.f.blocks[&ix.control.entry]
            .params
            .get(&Location::Rsp)
            .copied();
        let mut values = BTreeMap::<Value, Vec<Transfer>>::new();
        for (&lane, &label) in &labels {
            match lane {
                Lane::Ssa(v, i) if !seeds.contains_key(&v) => {
                    let transfers = values.entry(v).or_default();
                    if transfers
                        .last()
                        .is_some_and(|t| i < t.byte_offset + t.bytes)
                    {
                        continue;
                    }
                    let mut roots = vec![lane];
                    for j in i + 1..ix.ty(v)?.bits() / 8 {
                        let next = Lane::Ssa(v, j);
                        let expected = Label {
                            byte: label.byte + j - i,
                            ..label
                        };
                        if !labels
                            .get(&next)
                            .is_some_and(|&p| p.agrees(expected, &seeds))
                        {
                            break;
                        }
                        roots.push(next);
                    }
                    transfers.push(self.evidence(ix, label, &roots, &mut report.work)?);
                }
                _ => {}
            }
        }
        // The initial writer can still be known when a loop changes the
        // byte later. Such an observation belongs to one incoming edge
        // only. Never put it into the global substitution table.
        for (id, phi) in ix.memory.phis.iter().enumerate() {
            if rsp.is_none() || phi.base != rsp || !headers.contains(&phi.block) {
                continue;
            }
            let dst = Lane::Memory(id);
            if let Some(&label) = labels.get(&dst) {
                slots.insert((phi.block, None, phi.offset), (id, dst, label));
            } else {
                for arm in &phi.inputs {
                    if transparent(ix, arm.edge)
                        && let Some(src) = Lane::memory(arm.source)
                        && let Some(&label) = labels.get(&src)
                    {
                        slots.insert((phi.block, Some(arm.edge), phi.offset), (id, src, label));
                    }
                }
            }
        }
        let mut loop_slots = Vec::new();
        let mut loop_inputs = Vec::new();
        while let Some(((block, edge, offset), (id, lane, label))) = slots.pop_first() {
            let mut versions = vec![id];
            let mut roots = vec![lane];
            while let Some(next) = offset.checked_add(versions.len() as i64) {
                let Some(&(version, root, next_label)) = slots.get(&(block, edge, next)) else {
                    break;
                };
                let expected = Label {
                    byte: label.byte + versions.len() as u8,
                    ..label
                };
                if !next_label.agrees(expected, &seeds) {
                    break;
                }
                slots.remove(&(block, edge, next));
                versions.push(version);
                roots.push(root);
            }
            let mut transfer = self.evidence(ix, label, &roots, &mut report.work)?;
            transfer.byte_offset = 0;
            let source = if let Some(expr) = exprs.get(&label.id) {
                expr.form.clone()
            } else {
                format!("entry.{}", report.entry_inputs[&label.id])
            };
            let form = if transfer.bytes * 8 == seeds[&label.id].0 {
                source
            } else {
                format!(
                    "extract({source},{},{})",
                    label.byte * 8,
                    transfer.bytes * 8
                )
            };
            let target = if let Some(id) = edge {
                transfer.evidence.edges.insert(id);
                if ix.control.edges[id].back_edge {
                    transfer.evidence.back_edges.insert(id);
                }
                &mut loop_inputs
            } else {
                &mut loop_slots
            };
            target.push(Slot {
                block,
                edge,
                entry_rsp_offset: offset,
                form,
                versions,
                transfer,
            });
        }
        // Plain register renames are already covered by the pair tracer.
        values.retain(|_, runs| {
            runs.retain(|t| {
                !t.evidence.loads.is_empty()
                    || !t.evidence.stores.is_empty()
                    || !t.evidence.back_edges.is_empty()
                    || t.sources.iter().any(|v| exprs.contains_key(v))
            });
            !runs.is_empty()
        });
        // Adding independent seeds can fill gaps but never changes a
        // previously grounded byte. Notify only readers of new runs.
        let changed = values
            .iter()
            .filter_map(|(&v, runs)| {
                let old = report.values.get(&v);
                let same = old.is_some_and(|rows| {
                    rows.len() == runs.len()
                        && rows.iter().zip(runs).all(|(a, b)| {
                            (a.byte_offset, a.bytes, a.source_byte)
                                == (b.byte_offset, b.bytes, b.source_byte)
                        })
                });
                (!same).then_some(v)
            })
            .collect();
        report.values = values;
        report.loads = 0;
        report.complete_loads = 0;
        report.loop_carried = 0;
        for (v, runs) in &report.values {
            if let Some(lanes) = ix.memory.loads.get(v) {
                report.loads += 1;
                if runs.iter().map(|t| t.bytes as usize).sum::<usize>() == lanes.len() {
                    report.complete_loads += 1;
                }
            }
            report.loop_carried +=
                usize::from(runs.iter().any(|t| !t.evidence.back_edges.is_empty()));
        }
        report.loop_slots = loop_slots;
        report.loop_inputs = loop_inputs;
        Some(changed)
    }
}

pub(in crate::ir::flow::copies::relations) fn propagate(
    ix: &Copies<'_>,
    scan: &mut Scan,
    worklist: &mut Worklist,
) -> bool {
    let graph = &mut worklist.copies;
    let out = &mut scan.propagation;
    if out.limited
        || scan.budget.limited
        || graph.seeds == Some(scan.expressions.len())
        || (scan.expressions.is_empty()
            && ix.control.loops.is_empty()
            && ix.memory.loads.is_empty())
    {
        return false;
    }
    if graph.seeds.is_none() && graph.build(ix).is_none() {
        out.limited = true;
        return false;
    }
    let Some(changed) = graph.publish(ix, &scan.expressions, out) else {
        out.limited = true;
        return false;
    };
    graph.seeds = Some(scan.expressions.len());
    for v in changed {
        if let Some(readers) = worklist.readers.remove(&v) {
            worklist.ready.extend(readers);
        }
    }
    !worklist.ready.is_empty()
}

impl Trace<'_, '_> {
    pub(super) fn transferred(&mut self, v: Value, start: u8, gate: bool) -> Option<Word> {
        let t = self
            .propagation
            .values
            .get(&v)?
            .iter()
            .find(|t| (t.byte_offset * 8..(t.byte_offset + t.bytes) * 8).contains(&start))?;
        let available = (t.byte_offset + t.bytes) * 8 - start;
        if available < self.query.width {
            if available >= 8 && available.is_multiple_of(8) {
                self.copied_prefix = Some(
                    self.copied_prefix
                        .unwrap_or(self.query.width)
                        .min(available),
                );
            }
            return None;
        }
        let offset = t.source_byte * 8 + (start - t.byte_offset * 8);
        let root = *t.sources.first()?;
        let word = if self.propagation.entry_inputs.contains_key(&root) {
            Word::atom(Source::Slice(root, offset))
        } else {
            self.substitute(root, offset, gate)?
        };
        self.derivation.substitutions.extend(
            t.sources
                .iter()
                .filter(|v| self.expressions.contains_key(v)),
        );
        self.derivation.transfers.insert(v);
        self.query.evidence.include(t.evidence.clone());
        Some(word)
    }
}
