//! Sparse memory SSA. Give each demanded (block entry, byte address) a
//! version before visiting predecessors. A loop can refer back to that same
//! version. No recursive expansion or enumeration of branch combinations.
use super::{Boundary, Control, Function, Location, Value};
use crate::ir::{Bits, ByteSources, Op, optimize::memory_flow::Address};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, VecDeque};

const MAX_PHI: usize = 65_536;
const MAX_ARMS: usize = 262_144;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Stop {
    PossibleAlias,
    Atomic,
    Fence,
    Call,
    CallWrite,
    UnknownCall,
    LocalAddress,
    WorkLimit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ByteDef {
    /// No write since the external entry. The original byte is unspecified.
    Entry,
    Store {
        store: Value,
        offset: u8,
    },
    Phi {
        version: usize,
    },
    /// The same block and base occur again on this path, but the lookup
    /// now needs a different byte. This is a relation between addresses,
    /// never an assertion that the two bytes have equal values.
    OffsetCycle {
        anchor: usize,
        displacement: i64,
    },
    Unknown {
        reason: Stop,
        site: u32,
    },
}

#[derive(Debug, Serialize)]
pub struct ByteArm {
    pub edge: usize,
    pub source: ByteDef,
}

#[derive(Debug, Serialize)]
pub struct BytePhi {
    pub block: u32,
    /// A missing base denotes an absolute address. Displacements wrap at 64 bits.
    pub base: Option<Value>,
    pub offset: i64,
    pub external: bool,
    pub inputs: Vec<ByteArm>,
    /// Common static store site and lane on all paths, if one exists.
    pub unique: Option<(Value, u8)>,
}

#[derive(Debug, Default, Serialize)]
pub struct MemorySsa {
    /// Least significant byte first. Loads retain their original SSA IDs.
    pub loads: BTreeMap<Value, Vec<ByteDef>>,
    /// Reaching definitions at memory-indirect exits, keyed by instruction
    /// RVA. These queries add no IR loads and never dereference a target.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub target_slots: BTreeMap<u32, Vec<ByteDef>>,
    pub phis: Vec<BytePhi>,
    /// Values proved by constant stores, with a mask of the bits on which
    /// all alternatives agree. This never bypasses an actual memory access.
    pub known_bits: BTreeMap<Value, Bits>,
    pub limited: bool,
}

// Only the last run of stores sharing a base is visible. A different
// symbolic base might overwrite *any* earlier byte. Keep the precise
// barrier RVA even when subsequent stores recover some of the bytes.
#[derive(Default)]
struct Tail {
    bytes: HashMap<u64, ByteDef>,
    last: Option<(Option<Value>, u32)>,
    barrier: Option<ByteDef>,
}

impl BytePhi {
    pub(super) fn source_on(&self, edge: usize) -> Option<ByteDef> {
        let i = self.inputs.binary_search_by_key(&edge, |a| a.edge).ok()?;
        Some(self.inputs[i].source)
    }
}

impl ByteDef {
    /// A contiguous slice of one local write. A phi can refer to an
    /// earlier loop visit even when it has a unique static writer.
    pub(super) fn stored_slice(bytes: &[Self]) -> Option<(Value, u8)> {
        let Self::Store { store, offset } = *bytes.first()? else {
            return None;
        };
        for (i, &byte) in bytes.iter().enumerate().skip(1) {
            if byte
                != (Self::Store {
                    store,
                    offset: offset.checked_add(u8::try_from(i).ok()?)?,
                })
            {
                return None;
            }
        }
        Some((store, offset))
    }

    pub(in crate::ir) fn writer(bytes: &[Self]) -> Option<Value> {
        let (store, 0) = Self::stored_slice(bytes)? else {
            return None;
        };
        Some(store)
    }
}

#[cfg(test)]
include!("../../../../tests/unit/ir/flow_memory.rs");

fn unknown(reason: Stop, site: u32) -> ByteDef {
    ByteDef::Unknown { reason, site }
}

impl Tail {
    fn clear(&mut self, reason: Stop, site: u32) {
        self.bytes.clear();
        self.last = None;
        self.barrier = Some(unknown(reason, site));
    }

    fn store(&mut self, addr: Address, value: Value, site: u32, width: u8) {
        if let Some((previous, rva)) = self.last
            && addr.base != previous
        {
            self.clear(Stop::PossibleAlias, rva);
        }
        for offset in 0..width {
            self.bytes.insert(
                addr.offset.wrapping_add(u64::from(offset)),
                ByteDef::Store {
                    store: value,
                    offset,
                },
            );
        }
        self.last = Some((addr.base, site));
    }

    fn get(&self, addr: Address) -> Option<ByteDef> {
        if let Some((base, rva)) = self.last
            && base != addr.base
        {
            return Some(unknown(Stop::PossibleAlias, rva));
        }
        self.bytes.get(&addr.offset).copied().or(self.barrier)
    }
}

#[derive(Default)]
struct Builder {
    memory: MemorySsa,
    index: HashMap<(u32, Address), usize>,
    tails: HashMap<u32, Tail>,
    // An opaque local expression has no meaning before its own block.
    owner: HashMap<Value, (u32, Option<Location>)>,
    arms: usize,
    // Counts generated translations, never direct demands. Limit address
    // drift independently so one moving pointer cannot starve other loads.
    translated: HashMap<(u32, Option<Value>), usize>,
    // Discovery forest of byte requests. Parent IDs are strictly smaller.
    parents: Vec<Option<usize>>,
    constants: HashMap<Value, u64>,
}

impl Builder {
    fn request(&mut self, g: &Control, at: u32, addr: Address, parent: Option<usize>) -> ByteDef {
        if g.incoming[&at].is_empty() {
            return ByteDef::Entry;
        }
        if let Some(&version) = self.index.get(&(at, addr)) {
            return ByteDef::Phi { version };
        }
        if parent.is_some() {
            // A changed displacement on a cycle would generate an endless
            // series of lookups. Walk only ancestors, never another arm's
            // requests. Keep exact, already interned versions above.
            if g.incoming[&at].len() > 1 || at == g.entry {
                let mut ancestor = parent;
                for _ in 0..256 {
                    let Some(anchor) = ancestor else { break };
                    let earlier = &self.memory.phis[anchor];
                    if earlier.block == at && earlier.base == addr.base {
                        return ByteDef::OffsetCycle {
                            anchor,
                            displacement: (addr.offset as i64).wrapping_sub(earlier.offset),
                        };
                    }
                    ancestor = self.parents[anchor];
                }
            }
            let count = self.translated.entry((at, addr.base)).or_default();
            if *count >= 512 {
                self.memory.limited = true;
                return unknown(Stop::WorkLimit, at);
            }
            *count += 1;
        }
        let version = self.memory.phis.len();
        let needed = g.incoming[&at].len();
        if version >= MAX_PHI || self.arms + needed > MAX_ARMS {
            self.memory.limited = true;
            return unknown(Stop::WorkLimit, at);
        }
        self.arms += needed;
        self.index.insert((at, addr), version);
        self.parents.push(parent);
        self.memory.phis.push(BytePhi {
            block: at,
            base: addr.base,
            offset: addr.offset as i64,
            external: at == g.entry,
            inputs: Vec::with_capacity(needed),
            unique: None,
        });
        ByteDef::Phi { version }
    }

    fn scan(&mut self, f: &Function, g: &Control, addresses: &HashMap<Value, Address>) {
        for (&at, b) in &f.blocks {
            let mut tail = Tail::default();
            let mut literals = HashMap::new();
            for (&loc, &id) in &b.params {
                self.owner.insert(id, (at, Some(loc)));
            }
            for d in &b.definitions {
                if d.ty == crate::ir::Type::I64 {
                    self.owner.insert(d.value, (at, None));
                }
                let bytes = d.ty.bits() / 8;
                match d.op {
                    Op::Constant { bits } => {
                        literals.insert(d.value, bits);
                    }
                    Op::Store { source, .. } => {
                        if let Some(&bits) = literals.get(&source) {
                            self.constants.insert(d.value, bits);
                        }
                    }
                    _ => {}
                }
                match d.op {
                    Op::LFence
                    | Op::SystemBarrier { .. }
                    | Op::ProcessorRead { .. }
                    | Op::WriteCr8 { .. }
                    | Op::WriteMxcsr { .. }
                    | Op::ProcessorWrite { .. }
                    | Op::PortIo { .. } => tail.clear(Stop::Fence, d.rva),
                    atomic_access!() => {
                        tail.clear(Stop::Atomic, d.rva);
                        if matches!(d.op, Op::Load { .. }) {
                            self.memory.loads.insert(
                                d.value,
                                vec![unknown(Stop::Atomic, d.rva); usize::from(bytes)],
                            );
                        }
                    }
                    Op::Store { address, .. } => {
                        tail.store(addresses[&address], d.value, d.rva, bytes)
                    }
                    Op::Load { address, .. } => {
                        let addr = addresses[&address];
                        let lanes = (0..bytes)
                            .map(|offset| {
                                let lane = addr.plus(u64::from(offset));
                                tail.get(lane)
                                    .unwrap_or_else(|| self.request(g, at, lane, None))
                            })
                            .collect();
                        self.memory.loads.insert(d.value, lanes);
                    }
                    _ => {}
                }
            }
            self.tails.insert(at, tail);
        }
    }

    fn incoming(
        &mut self,
        f: &Function,
        g: &Control,
        addresses: &HashMap<Value, Address>,
        id: usize,
        parent: usize,
        mut addr: Address,
    ) -> ByteDef {
        let edge = g.edges[id];
        if edge.boundary == Some(Boundary::UnknownCall) {
            return unknown(Stop::UnknownCall, edge.site);
        }
        // An opaque direct call has no symbolic output addresses. Cut the
        // edge before trying to translate its continuation's parameters.
        if let Some((reason, site)) = g.calls.get(&edge.from).and_then(|s| s.memory_barrier) {
            return unknown(reason, site);
        }
        // Phi translation is per edge, even for different pointers on two
        // arms of a join. Never treat a changing loop parameter as its own
        // value from the preceding iteration.
        if let Some(base) = addr.base
            && let Some(&(owner, loc)) = self.owner.get(&base)
            && owner == edge.to
        {
            let Some(loc) = loc else {
                return unknown(Stop::LocalAddress, edge.to);
            };
            let arg = edge.arguments(f)[&loc];
            addr = addresses[&arg].plus(addr.offset);
        }
        if let Some(summary) = g.calls.get(&edge.from)
            && let Some((reason, site)) = summary.cuts(addr)
        {
            return unknown(reason, site);
        }
        self.tails[&edge.from]
            .get(addr)
            .unwrap_or_else(|| self.request(g, edge.from, addr, Some(parent)))
    }

    fn link(
        &mut self,
        f: &Function,
        g: &Control,
        addresses: &HashMap<Value, Address>,
        mut next: usize,
    ) {
        while next < self.memory.phis.len() {
            let phi = &self.memory.phis[next];
            let at = phi.block;
            let addr = Address {
                base: phi.base,
                offset: phi.offset as u64,
            };
            for &edge in &g.incoming[&at] {
                let source = self.incoming(f, g, addresses, edge, next, addr);
                self.memory.phis[next].inputs.push(ByteArm { edge, source });
            }
            next += 1;
        }
    }

    fn exits(&mut self, f: &Function, g: &Control, addresses: &HashMap<Value, Address>) {
        use crate::ir::{Exit, TargetExpr};
        let next = self.memory.phis.len();
        for (&at, b) in &f.blocks {
            let Exit::UnknownTarget { site } = &b.exit else {
                continue;
            };
            let (TargetExpr::Memory { address } | TargetExpr::ImportTarget { address, .. }) =
                site.frontier.target
            else {
                continue;
            };
            let mut bytes = Vec::with_capacity(8);
            for offset in 0..8 {
                let lane = addresses[&address].plus(offset);
                bytes.push(
                    self.tails[&at]
                        .get(lane)
                        .unwrap_or_else(|| self.request(g, at, lane, None)),
                );
            }
            self.memory.target_slots.insert(b.exit_rva, bytes);
        }
        self.link(f, g, addresses, next);
    }
}

type Fact = crate::ir::dataflow::Provenance<(Value, u8)>;

impl Fact {
    fn terminal(lane: ByteDef, constants: &HashMap<Value, u64>) -> Self {
        let ByteDef::Store { store, offset } = lane else {
            return Self::default();
        };
        let bits = constants
            .get(&store)
            .map_or(Bits::default(), |&value| Bits {
                value: (value >> (8 * offset)) & 255,
                known: 255,
            });
        Self {
            source: Some((store, offset)),
            bits,
        }
    }
}

impl MemorySsa {
    pub(in crate::ir) fn build(
        f: &Function,
        g: &Control,
        addresses: &HashMap<Value, Address>,
        include_exits: bool,
    ) -> Self {
        let mut builder = Builder::default();
        builder.scan(f, g, addresses);
        builder.link(f, g, addresses, 0);
        // Spend the normal load budget first. Only analysis clients request
        // exit versions. The forwarding pass sees the same demands as before.
        if include_exits {
            builder.exits(f, g, addresses);
        }
        builder.memory.meet(&builder.constants);
        builder.memory
    }

    // Unique writer and common bits are separate proofs. Different stores
    // can agree on part of a value. Each merge can lose the writer identity
    // once and each bit once, so loop convergence needs no visit estimate.
    fn meet(&mut self, constants: &HashMap<Value, u64>) {
        let mut users = vec![Vec::new(); self.phis.len()];
        let mut facts = vec![None::<Fact>; self.phis.len()];
        let mut queue = VecDeque::new();
        for (id, phi) in self.phis.iter().enumerate() {
            if phi.external {
                queue.push_back((id, Fact::default()));
            }
            for arm in &phi.inputs {
                if let ByteDef::Phi { version } = arm.source {
                    users[version].push(id);
                } else {
                    queue.push_back((id, Fact::terminal(arm.source, constants)));
                }
            }
        }
        crate::ir::dataflow::propagate(
            queue,
            |id, incoming| {
                let new = facts[id].map_or(incoming, |prior| prior.merge(incoming));
                if facts[id] == Some(new) {
                    return None;
                }
                facts[id] = Some(new);
                Some(new)
            },
            |id| &users[id],
        );
        for (phi, fact) in self.phis.iter_mut().zip(&facts) {
            phi.unique = fact.and_then(|v| v.source);
        }
        if constants.is_empty() {
            return;
        }
        for (&load, lanes) in &self.loads {
            let mut bits = Bits::default();
            for (i, &lane) in lanes.iter().enumerate() {
                let byte = match lane {
                    ByteDef::Phi { version } => facts[version].unwrap_or_default(),
                    _ => Fact::terminal(lane, constants),
                }
                .bits;
                bits.merge_lane(i, byte);
            }
            if bits.known != 0 {
                self.known_bits.insert(load, bits);
            }
        }
    }

    /// Follow one concrete edge through every version of the same load.
    /// Retain direct bytes. A phi from a different block invalidates the path.
    pub(in crate::ir) fn cross(
        &self,
        control: &Control,
        bytes: &mut [ByteDef],
        edge: usize,
    ) -> Option<()> {
        for byte in bytes {
            if let ByteDef::Phi { version } = *byte {
                let phi = self.phis.get(version)?;
                if phi.block != control.edges.get(edge)?.to {
                    return None;
                }
                *byte = phi.source_on(edge)?;
            }
        }
        Some(())
    }

    pub fn unique(&self, lane: ByteDef) -> Option<(Value, u8)> {
        match lane {
            ByteDef::Store { store, offset } => Some((store, offset)),
            ByteDef::Phi { version } => self.phis.get(version)?.unique,
            _ => None,
        }
    }

    /// Resolve a load for a particular path ending at its block. Edges
    /// must be ordered from entry towards the load. Never project a version
    /// across a cut or a loop occurrence missing from the requested path.
    pub fn on_path(&self, load: Value, path: &[usize]) -> Option<ByteSources> {
        Some(
            self.loads
                .get(&load)?
                .iter()
                .map(|&start| {
                    let mut lane = start;
                    for &id in path.iter().rev() {
                        let ByteDef::Phi { version } = lane else {
                            break;
                        };
                        lane = self.phis[version].source_on(id)?;
                    }
                    match lane {
                        ByteDef::Store { store, offset } => Some((store, offset)),
                        _ => None,
                    }
                })
                .collect(),
        )
    }
}
