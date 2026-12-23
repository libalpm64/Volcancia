//! Forward must-analysis over the ordinary CFG. A store is available at a
//! join only when every incoming edge names the very same writer for each
//! byte. This proves dominance as well as absence of intervening aliases.
use crate::ir::flow::{
    Control,
    calls::{self, Calls},
};
use crate::ir::{Location, RangeTag, Snapshot};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};

use super::{Binary, Exit, Function, Op, Target, Type, Value};

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
pub(in crate::ir) struct Address {
    // The entry RSP parameter is the base of the original stack frame.
    // None denotes an absolute constant, never a guessed pointer.
    pub(in crate::ir) base: Option<Value>,
    pub(in crate::ir) offset: u64,
}

impl Address {
    pub(in crate::ir) fn plus(self, delta: u64) -> Self {
        Self {
            offset: self.offset.wrapping_add(delta),
            ..self
        }
    }
}

// Each set bit marks an available byte of the original store, low address first.
fn byte_mask(ty: Type) -> u8 {
    u8::MAX >> (8 - ty.bits() / 8)
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Writer {
    block: u32,
    store: Value,
    source: Value,
    address: Address,
    ty: Type,
    live: u8,
}

#[derive(Default, Clone)]
struct Memory {
    writers: Vec<Writer>,
}

impl Memory {
    fn meet(&mut self, other: &Self) {
        self.writers.retain_mut(|w| {
            let Some(incoming) = other.writers.iter().find(|x| x.store == w.store) else {
                return false;
            };
            w.live &= incoming.live;
            w.live != 0
        });
    }

    fn write(&mut self, writer: Writer, capacity: usize) {
        self.writers.retain_mut(|w| {
            // Distinct symbolic bases may alias anywhere. For equal bases
            // compare byte offsets modulo 2^64, including negative offsets.
            if w.address.base != writer.address.base {
                return false;
            }
            let after = writer.address.offset.wrapping_sub(w.address.offset);
            let before = w.address.offset.wrapping_sub(writer.address.offset);
            if after < 8 {
                w.live &= !(writer.live << after);
            } else if before < 8 {
                w.live &= !(writer.live >> before);
            }
            w.live != 0
        });
        if self.writers.len() >= capacity {
            self.writers.clear();
        }
        self.writers.push(writer);
    }

    fn read(&self, addr: Address, ty: Type) -> Option<Writer> {
        self.writers
            .iter()
            .copied()
            .find(|w| w.address == addr && w.ty == ty && w.live == byte_mask(ty))
    }
}

/// For each loaded byte in address order, the unique reaching store's
/// SSA value and byte offset within that store. None means unproven.
pub type ByteSources = Vec<Option<(Value, u8)>>;

pub(crate) fn contiguous(bytes: &[Option<(Value, u8)>]) -> Option<(Value, u8)> {
    let (store, start) = bytes.first().copied().flatten()?;
    bytes
        .iter()
        .enumerate()
        .all(|(i, &lane)| lane == Some((store, start + i as u8)))
        .then_some((store, start * 8))
}

/// Static knowledge for a single retained SSA load. None in a lane means
/// its source is open, not that the machine byte has an undefined value.
/// Even a completely sourced load retains its access and fault obligations.
#[derive(Clone, Debug, Serialize)]
pub struct ReadEvidence {
    pub rva: u32,
    pub address: Value,
    pub alignment: u8,
    pub range: RangeTag,
    pub sources: ByteSources,
}

impl Function {
    /// Report every root-frame load, including untracked and atomic reads.
    /// A vector may have several SSA reads at the same instruction.
    pub fn read_evidence(&self) -> anyhow::Result<BTreeMap<Value, ReadEvidence>> {
        let mut lanes = self.load_byte_sources()?;
        let mut report = BTreeMap::new();
        for d in self.blocks.values().flat_map(|b| &b.definitions) {
            if let Op::Load {
                address,
                alignment,
                range,
                ..
            } = d.op
            {
                let width = usize::from(d.ty.bits() / 8);
                let sources = lanes
                    .remove(&d.value)
                    .filter(|v| v.len() == width && !matches!(range, RangeTag::Atomic(_)))
                    .unwrap_or_else(|| vec![None; width]);
                report.insert(
                    d.value,
                    ReadEvidence {
                        rva: d.rva,
                        address,
                        alignment,
                        range,
                        sources,
                    },
                );
            }
        }
        Ok(report)
    }

    /// Root-frame must-analysis. Calls, atomic accesses, possible aliases,
    /// conflicting inputs and resource limits can leave individual bytes open.
    pub fn load_byte_sources(&self) -> anyhow::Result<BTreeMap<Value, ByteSources>> {
        self.verify()?;
        Ok(evidence(self).bytes)
    }
}

/// A half-open byte range in a frame, an explicitly mapped span, or a
/// symbolic program-visible address space. Offsets are relative to the base.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "class", rename_all = "snake_case")]
pub enum AliasClass {
    StackFrame { offset: i64 },
    Snapshot { region_start: u64, offset: u64 },
    ProgramVisible { base: Option<Value>, offset: i64 },
}

#[derive(Debug, Serialize)]
pub struct AliasRange {
    pub site_rva: u32,
    pub value: Value,
    pub bytes: u8,
    pub write: bool,
    pub effect: RangeTag,
    pub location: AliasClass,
    pub address: Option<u64>,
    pub region: Option<SnapshotRegion>,
}

#[derive(Debug, Serialize)]
pub struct SnapshotRegion {
    pub start: u64,
    pub last: u64,
    pub writable: bool,
}

#[derive(Debug, Default, Serialize)]
pub struct AliasReport {
    pub ranges: Vec<AliasRange>,
    pub callees: BTreeMap<u32, AliasReport>,
}

impl Function {
    /// Snapshot and entry values annotate the report only. They never
    /// specialize the optimizer or select a control-flow destination.
    pub fn alias_report(
        &self,
        inputs: &BTreeMap<Location, u64>,
        snapshot: &Snapshot,
    ) -> anyhow::Result<AliasReport> {
        self.verify()?;
        Ok(self.frame_aliases(inputs, snapshot))
    }

    fn frame_aliases(&self, inputs: &BTreeMap<Location, u64>, snapshot: &Snapshot) -> AliasReport {
        let mut report = AliasReport::default();
        let entry = self.range.begin_rva;
        let backedge = self
            .blocks
            .values()
            .any(|b| b.exit.edges(None).any(|t| t.rva == entry));
        let mut bases = HashMap::new();
        if !backedge {
            for (&loc, &id) in &self.blocks[&entry].params {
                bases.insert(id, loc);
            }
        }
        analyze(
            self,
            true,
            &mut calls::summarize(self),
            None,
            Some(&mut |d, addr: Address, write, effect| {
                let loc = addr.base.and_then(|id| bases.get(&id).copied());
                let bytes = d.ty.bits() / 8;
                let address = if addr.base.is_none() {
                    Some(addr.offset)
                } else {
                    loc.and_then(|key| inputs.get(&key).map(|base| base.wrapping_add(addr.offset)))
                };
                let region = address.and_then(|n| snapshot.region(n, bytes)).map(
                    |(start, last, writable)| SnapshotRegion {
                        start,
                        last,
                        writable,
                    },
                );
                let location = if loc == Some(Location::Rsp) {
                    AliasClass::StackFrame {
                        offset: addr.offset as i64,
                    }
                } else if let (Some(at), Some(span)) = (address, &region) {
                    AliasClass::Snapshot {
                        region_start: span.start,
                        offset: at - span.start,
                    }
                } else {
                    AliasClass::ProgramVisible {
                        base: addr.base,
                        offset: addr.offset as i64,
                    }
                };
                report.ranges.push(AliasRange {
                    site_rva: d.rva,
                    value: d.value,
                    bytes,
                    write,
                    effect,
                    location,
                    address,
                    region,
                });
            }),
            None,
        );
        for block in self.blocks.values() {
            if let Exit::Call { site } = &block.exit {
                report.callees.insert(
                    block.exit_rva,
                    site.callee.frame_aliases(&BTreeMap::new(), snapshot),
                );
            }
        }
        report
    }
}

pub(crate) struct Forward {
    pub cross_block: Option<Value>,
    pub local: Option<Value>,
}

pub(crate) type Plan = HashMap<Value, Forward>;

pub(in crate::ir) fn order(f: &Function) -> Vec<u32> {
    let mut pending = vec![(f.range.begin_rva, false)];
    let mut seen = HashSet::new();
    let mut result = Vec::new();
    while let Some((at, done)) = pending.pop() {
        if done {
            result.push(at);
        } else if seen.insert(at) {
            pending.push((at, true));
            pending.extend(f.blocks[&at].exit.edges(None).map(|t| (t.rva, false)));
        }
    }
    result.reverse();
    result
}

// All values and edges are already type-checked. Build the plan from
// definitions alone, ignoring any forwarding annotations under verification.
pub(crate) fn plan(f: &Function, cross_blocks: bool) -> Plan {
    let mut calls = if cross_blocks {
        calls::summarize(f)
    } else {
        Calls::new()
    };
    analyze(f, cross_blocks, &mut calls, None, None, None)
}

/// Constant propagation may use agreeing bits from distinct reaching stores.
/// Use the optimizer's own address proof, without the reporting-only ABI
/// assumption about stack restoration at opaque calls.
pub(super) fn fold_plan(
    f: &Function,
    cross_blocks: bool,
) -> (Plan, BTreeMap<Value, super::Bits>, Calls) {
    let mut addresses = HashMap::new();
    let mut calls = calls::summarize(f);
    let plan = analyze(
        f,
        cross_blocks,
        &mut calls,
        None,
        None,
        cross_blocks.then_some(&mut addresses),
    );
    if addresses.is_empty() {
        return (plan, BTreeMap::new(), calls);
    }
    let mut literal_store = false;
    let mut fragments = false;
    for b in f.blocks.values() {
        for d in &b.definitions {
            match d.op {
                Op::Store { source, .. } if !literal_store => {
                    literal_store = addresses[&source].base.is_none();
                }
                Op::Load { .. } if !plan.contains_key(&d.value) => fragments = true,
                _ => {}
            }
            if literal_store && fragments {
                break;
            }
        }
        if literal_store && fragments {
            break;
        }
    }
    if !literal_store || !fragments {
        return (plan, BTreeMap::new(), calls);
    }
    let g = Control::with_calls(f, calls);
    let mut bits = crate::ir::flow::MemorySsa::build(f, &g, &addresses, false).known_bits;
    bits.retain(|id, _| !plan.contains_key(id));
    (plan, bits, g.calls)
}

type Visit<'a> = dyn FnMut(&crate::ir::Definition, Address, bool, RangeTag) + 'a;

/// Extra evidence for reporting. The ordinary optimizer keeps its existing
/// writer budget. A report can retain a larger bounded spill frame.
#[derive(Default)]
pub(crate) struct Evidence {
    pub sources: HashMap<Value, Value>,
    pub bytes: BTreeMap<Value, ByteSources>,
    pub slots: HashMap<Value, i64>,
    /// Caller-frame offsets for summary effects, keyed by block and
    /// summary-local access index. Reporting only, never forwarding.
    pub call_slots: HashMap<(u32, usize), i64>,
    pub transfer_rsp: HashMap<u32, i64>,
    pub arguments: HashMap<Value, i64>,
    pub slices: HashMap<Value, (Value, u8)>,
    pub conditional: HashSet<Value>,
}
pub(crate) fn evidence(f: &Function) -> Evidence {
    with_memory(f, &mut Control::edges_only(f)).0
}

pub(in crate::ir) fn with_memory(
    f: &Function,
    graph: &mut Control,
) -> (Evidence, crate::ir::flow::MemorySsa) {
    let mut ev = Evidence::default();
    let mut addresses = HashMap::new();
    analyze(
        f,
        true,
        &mut graph.calls,
        Some(&mut ev),
        None,
        Some(&mut addresses),
    );
    let memory = crate::ir::flow::MemorySsa::build(f, graph, &addresses, true);
    if let Some(&rsp) = f.blocks[&graph.entry].params.get(&Location::Rsp)
        && graph.incoming[&graph.entry].is_empty()
    {
        for (&at, b) in &f.blocks {
            if let crate::ir::Exit::UnknownTarget { site } = &b.exit
                && let Some(a) = site
                    .inputs
                    .get(&Location::Rsp)
                    .and_then(|p| addresses.get(p))
                && a.base == Some(rsp)
            {
                ev.transfer_rsp.insert(at, a.offset as i64);
            }
        }
        for (&at, summary) in &graph.calls {
            if !summary.summarized() {
                continue;
            }
            for (i, access) in summary.accesses.iter().enumerate() {
                if let Some(a) = access.address.translate(&addresses)
                    && a.base == Some(rsp)
                {
                    ev.call_slots.insert((at, i), a.offset as i64);
                }
            }
        }
    }
    for (&load, lanes) in &memory.loads {
        let bytes: ByteSources = lanes.iter().map(|&lane| memory.unique(lane)).collect();
        if !ev.sources.contains_key(&load)
            && let Some((store, shift)) = contiguous(&bytes)
        {
            ev.slices.insert(load, (store, shift));
        }
        ev.bytes.insert(load, bytes);
    }
    (ev, memory)
}

// Worklist for reporting frame offsets through loops. The entry delta at a
// join is known only if every predecessor eventually supplies the same
// value. Conflicts monotonically invalidate all dependent offsets. This
// reporting-only delta assumes stack restoration. It cannot authorize a
// forward. Call summaries independently check overlapping writes.
fn stack_deltas(f: &Function) -> HashMap<u32, (Option<u64>, bool)> {
    let root = f.range.begin_rva;
    let mut delta = HashMap::from([(root, (Some(0u64), false))]);
    let mut pending = vec![root];
    while let Some(at) = pending.pop() {
        let block = &f.blocks[&at];
        let (incoming, conditional) = delta[&at];
        let mut offsets = HashMap::<Value, u64>::new();
        let mut constants = HashMap::<Value, u64>::new();
        if let Some(&rsp) = block.params.get(&Location::Rsp)
            && let Some(start) = incoming
        {
            offsets.insert(rsp, start);
            for d in &block.definitions {
                if d.ty != Type::I64 {
                    continue;
                }
                let update = match d.op {
                    Op::Constant { bits } => {
                        constants.insert(d.value, bits);
                        None
                    }
                    Op::KnownPrefix { source } => offsets.get(&source).copied(),
                    binary_op!(Binary::Add, lhs, rhs) => offsets
                        .get(&lhs)
                        .zip(constants.get(&rhs))
                        .or_else(|| offsets.get(&rhs).zip(constants.get(&lhs)))
                        .map(|(&x, &y)| x.wrapping_add(y)),
                    binary_op!(Binary::Sub, lhs, rhs) => offsets
                        .get(&lhs)
                        .zip(constants.get(&rhs))
                        .map(|(&x, &y)| x.wrapping_sub(y)),
                    _ => None,
                };
                if let Some(x) = update {
                    offsets.insert(d.value, x);
                }
            }
        }
        let call = match &block.exit {
            Exit::Call { site } => Some(&site.inputs),
            Exit::UnknownTarget { site }
                if matches!(
                    site.frontier.transfer,
                    crate::ir::Transfer::DirectCall | crate::ir::Transfer::IndirectCall
                ) =>
            {
                Some(&site.inputs)
            }
            _ => None,
        };
        for t in block.exit.edges(None) {
            let next = call
                .unwrap_or(&t.arguments)
                .get(&Location::Rsp)
                .and_then(|v| offsets.get(v))
                .copied();
            let mut state = (next, conditional || call.is_some());
            if let Some(&(prior, flag)) = delta.get(&t.rva) {
                if prior != next {
                    state.0 = None;
                }
                state.1 |= flag;
                if (prior, flag) == state {
                    continue;
                }
            }
            delta.insert(t.rva, state);
            pending.push(t.rva);
        }
    }
    delta
}

fn analyze(
    f: &Function,
    cross_blocks: bool,
    calls: &mut Calls,
    mut evidence: Option<&mut Evidence>,
    mut visit: Option<&mut Visit<'_>>,
    retain_addresses: Option<&mut HashMap<Value, Address>>,
) -> Plan {
    let mut plan = Plan::new();
    if evidence.is_none()
        && visit.is_none()
        && calls.is_empty()
        && !f.blocks.values().any(|b| {
            b.definitions
                .iter()
                .any(|d| matches!(d.op, Op::Store { .. }))
        })
    {
        return plan;
    }
    let mut incoming: HashMap<u32, Vec<(u32, &Target)>> = HashMap::new();
    for (&at, b) in &f.blocks {
        for edge in b.exit.edges(None) {
            incoming.entry(edge.rva).or_default().push((at, edge));
        }
    }
    let root = f.range.begin_rva;
    let entry_rsp = f.blocks[&root]
        .params
        .get(&Location::Rsp)
        .copied()
        .filter(|_| !incoming.contains_key(&root));
    let capacity = if evidence.is_some() { 1024 } else { 64 };
    let deltas = if evidence.is_some() && entry_rsp.is_some() {
        stack_deltas(f)
    } else {
        HashMap::new()
    };
    let mut outgoing = HashMap::<u32, Memory>::new();
    let mut addresses = HashMap::<Value, Address>::new();
    let mut origins = HashMap::<Value, Value>::new();
    for at in order(f) {
        let b = &f.blocks[&at];
        let mut mem = Memory::default();
        let mut local = HashMap::new();
        // Only infer untouched ABI stack arguments on the initial straight-line path.
        let mut can_read_args = at == root && entry_rsp.is_some();
        let mut writes = Vec::<(i64, i64)>::new();
        // A backedge that has not been traversed kills the incoming facts.
        // This also protects the external first visit to a loop header.
        if cross_blocks
            && at != f.range.begin_rva
            && let Some(edges) = incoming.get(&at)
            && edges.iter().all(|(p, _)| outgoing.contains_key(p))
        {
            let (first, edge) = edges[0];
            mem = outgoing[&first].clone();
            for (p, _) in &edges[1..] {
                mem.meet(&outgoing[p]);
            }
            for (&loc, &param) in &b.params {
                let arg = edge.arguments[&loc];
                let origin = origins[&arg];
                if edges
                    .iter()
                    .all(|(_, t)| origins[&t.arguments[&loc]] == origin)
                {
                    origins.insert(param, origin);
                    if let Some(ev) = &mut evidence {
                        ev.sources.insert(param, origin);
                    }
                    local.insert(origin, param);
                }
                let addr = addresses[&arg];
                if edges
                    .iter()
                    .all(|(_, t)| addresses[&t.arguments[&loc]] == addr)
                {
                    addresses.insert(param, addr);
                }
            }
        }
        if let Some(&(Some(offset), _)) = deltas.get(&at)
            && let Some(&rsp) = b.params.get(&Location::Rsp)
        {
            addresses.insert(
                rsp,
                Address {
                    base: entry_rsp,
                    offset,
                },
            );
        }
        for &id in b.params.values() {
            origins.entry(id).or_insert(id);
            addresses.entry(id).or_insert(Address {
                base: Some(id),
                offset: 0,
            });
        }
        for d in &b.definitions {
            let id = d.value;
            origins.insert(id, id);
            let mut addr = Address {
                base: Some(id),
                offset: 0,
            };
            if let Some(ev) = &mut evidence {
                match d.op {
                    Op::Load { address, range, .. } | Op::Store { address, range, .. } => {
                        let dst = addresses[&address];
                        let write = matches!(d.op, Op::Store { .. });
                        if matches!(range, RangeTag::Atomic(_)) {
                            can_read_args = false;
                        }
                        if entry_rsp.is_some() && dst.base == entry_rsp {
                            let start = dst.offset as i64;
                            let end = start.saturating_add(i64::from(d.ty.bits() / 8));
                            ev.slots.insert(id, start);
                            if deltas.get(&at).is_some_and(|(_, flag)| *flag) {
                                ev.conditional.insert(id);
                            }
                            if write && can_read_args {
                                if writes.len() >= capacity {
                                    can_read_args = false;
                                } else {
                                    writes.push((start, end));
                                }
                            } else if !write
                                && can_read_args
                                && start >= 40
                                && start % 8 == 0
                                && writes.iter().all(|&(l, h)| h <= start || end <= l)
                            {
                                ev.arguments.insert(id, start / 8);
                            }
                        } else if write {
                            can_read_args = false;
                        }
                    }
                    Op::LFence => can_read_args = false,
                    _ => {}
                }
            }
            if let Some(report) = &mut visit {
                match d.op {
                    Op::Load { address, range, .. } => report(d, addresses[&address], false, range),
                    Op::Store { address, range, .. } => report(d, addresses[&address], true, range),
                    _ => {}
                }
            }
            match d.op {
                Op::LFence
                | Op::Load {
                    range: crate::ir::RangeTag::Atomic(_),
                    ..
                }
                | Op::Store {
                    range: crate::ir::RangeTag::Atomic(_),
                    ..
                } => {
                    // Neither half consumes or contributes a forwarding fact.
                    mem = Memory::default();
                }
                Op::Constant { bits } => {
                    addr = Address {
                        base: None,
                        offset: bits,
                    };
                }
                // No normalization through a narrow wrap or a truncation.
                Op::Binary { kind, lhs, rhs } if d.ty == Type::I64 => {
                    let (a, b) = (addresses[&lhs], addresses[&rhs]);
                    addr = match kind {
                        Binary::Add if b.base.is_none() => a.plus(b.offset),
                        Binary::Add if a.base.is_none() => b.plus(a.offset),
                        Binary::Sub if b.base.is_none() => a.plus(b.offset.wrapping_neg()),
                        _ => addr,
                    };
                }
                Op::KnownPrefix { source } if evidence.is_some() && d.ty == Type::I64 => {
                    addr = addresses[&source]
                }
                Op::Store {
                    address, source, ..
                } => {
                    let dst = addresses[&address];
                    mem.write(
                        Writer {
                            block: at,
                            store: id,
                            source,
                            address: dst,
                            ty: d.ty,
                            live: byte_mask(d.ty),
                        },
                        capacity,
                    );
                }
                Op::Load { address, .. } => {
                    if let Some(w) = mem.read(addresses[&address], d.ty) {
                        if let Some(ev) = &mut evidence {
                            ev.sources.insert(id, w.source);
                        }
                        let origin = origins[&w.source];
                        plan.insert(
                            id,
                            Forward {
                                cross_block: (w.block != at).then_some(w.store),
                                local: if w.block == at {
                                    Some(w.source)
                                } else {
                                    local.get(&origin).copied()
                                },
                            },
                        );
                    }
                }
                _ => {}
            }
            addresses.insert(id, addr);
        }
        // An opaque transfer has no outgoing store facts. Absence also
        // prevents other predecessors from forwarding at a mixed join.
        if matches!(
            b.call_effect(),
            Some(crate::ir::MemoryEffect::OpaqueCall { .. })
        ) {
            continue;
        }
        match &b.exit {
            Exit::Call { .. } if cross_blocks => {
                let summary = calls.get_mut(&at).unwrap();
                if !summary.summarized() {
                    continue;
                }
                summary.bind_memory(&addresses, |addr, ty| mem.read(addr, ty).map(|w| w.store));
                // Keep only bytes disjoint from every possible write,
                // including all nested CALL pushes and all return paths.
                mem.writers.retain_mut(|w| {
                    for offset in 0..w.ty.bits() / 8 {
                        if summary.cuts(w.address.plus(offset as u64)).is_some() {
                            w.live &= !(1 << offset);
                        }
                    }
                    w.live != 0
                });
                for result in summary.results.values() {
                    let id = result.value;
                    let origin = result.from_input.map(|i| origins[&i]).unwrap_or(id);
                    origins.insert(id, origin);
                    if let Some(ev) = &mut evidence
                        && let Some(input) = result.from_input
                    {
                        ev.sources.insert(id, input);
                    }
                    let addr = summary
                        .result_address(result)
                        .translate(&addresses)
                        .unwrap_or(Address {
                            base: Some(id),
                            offset: 0,
                        });
                    addresses.insert(id, addr);
                }
                outgoing.insert(at, mem);
            }
            Exit::Finding { .. }
            | Exit::Call { .. }
            | Exit::UnknownTarget { .. }
            | Exit::Return { .. } => {}
            _ => {
                outgoing.insert(at, mem);
            }
        }
    }
    if let Some(output) = retain_addresses {
        *output = addresses;
    }
    plan
}
