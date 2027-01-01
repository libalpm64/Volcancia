//! All-predecessor copy proofs. A path cut at a back edge loses its
//! incoming state. The same value can still have an invariant source.
//! Follow individual bits through copies only, including each memory
//! phi arm. Never identify two dynamic results by their static store ID.
use super::{Boundary, ByteDef, Control, Function, Location, MemorySsa, Value};
use crate::ir::{Binary, Definition, Op, Type};
use serde::Serialize;
use std::collections::{BTreeSet, HashSet};

#[path = "relations.rs"]
pub(in crate::ir) mod relations;
#[path = "copies_slice.rs"]
mod slice;

#[derive(Clone, Copy)]
enum Binding<'a> {
    Param(u32, Location),
    Local(&'a Definition),
    Call(u32, Location),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Origin {
    Entry {
        location: Location,
    },
    /// A symbolic output at a particular continuation. No relation to
    /// pre-call state is assumed, even for a nonvolatile register.
    AfterCall {
        site: u32,
        location: Location,
    },
}

#[derive(Debug, Serialize)]
pub struct CopyProof {
    pub origin: Origin,
    pub offset: u8,
    pub bits: u8,
    pub stores: BTreeSet<u32>,
    pub loads: BTreeSet<u32>,
    pub calls: BTreeSet<u32>,
    pub back_edges: BTreeSet<usize>,
}

#[derive(Default)]
pub struct Writers {
    pub stores: BTreeSet<(Value, u8)>,
    pub back_edges: BTreeSet<usize>,
    pub joins: BTreeSet<usize>,
    pub excluded: BTreeSet<(usize, usize)>,
    pub stops: Vec<ByteDef>,
}

impl Writers {
    pub fn complete(&self) -> bool {
        !self.stores.is_empty() && self.stops.is_empty()
    }
}

/// One work budget per investigation, including unsuccessful proofs.
pub struct Copies<'a> {
    f: &'a Function,
    control: &'a Control,
    memory: &'a MemorySsa,
    bindings: std::sync::Arc<Vec<Option<Binding<'a>>>>,
    remaining: usize,
}

impl<'a> Copies<'a> {
    pub(in crate::ir) fn new(f: &'a Function, control: &'a Control, memory: &'a MemorySsa) -> Self {
        let mut bindings = vec![None; f.value_count()];
        for (&at, b) in &f.blocks {
            for (&loc, &v) in &b.params {
                bindings[v.0 as usize] = Some(Binding::Param(at, loc));
            }
            for d in &b.definitions {
                bindings[d.value.0 as usize] = Some(Binding::Local(d));
            }
            if let Some(s) = control.calls.get(&at) {
                for (&loc, res) in &s.results {
                    bindings[res.value.0 as usize] = Some(Binding::Call(at, loc));
                }
            }
        }
        Self {
            f,
            control,
            memory,
            bindings: std::sync::Arc::new(bindings),
            remaining: Self::BUDGET,
        }
    }

    const BUDGET: usize = 1_000_000;

    /// Reuse the immutable SSA index, never another proof's work allowance.
    pub(in crate::ir) fn fork(&self) -> Self {
        Self {
            bindings: self.bindings.clone(),
            remaining: Self::BUDGET,
            ..*self
        }
    }

    pub(super) fn inputs(&self) -> (&'a Function, &'a Control, &'a MemorySsa) {
        (self.f, self.control, self.memory)
    }

    pub fn limited(&self) -> bool {
        self.remaining == 0
    }

    pub fn definition(&self, v: Value) -> Option<&'a Definition> {
        match self.bindings.get(v.0 as usize)? {
            Some(Binding::Local(d)) => Some(d),
            _ => None,
        }
    }

    pub(in crate::ir) fn parameter(&self, v: Value) -> Option<(u32, Location)> {
        match self.bindings.get(v.0 as usize)? {
            Some(Binding::Param(at, location)) => Some((*at, *location)),
            _ => None,
        }
    }

    fn ty(&self, v: Value) -> Option<Type> {
        Some(match self.bindings.get(v.0 as usize).copied().flatten()? {
            Binding::Param(_, loc) | Binding::Call(_, loc) => loc.ty(),
            Binding::Local(d) => d.ty,
        })
    }

    /// Every possible last writer of a byte. A visited phi is a recursive
    /// equation. Its external seed and every incoming arm are still required.
    pub fn writers(&mut self, first: ByteDef) -> Option<Writers> {
        self.reaching(first, None)
    }

    pub fn reaching(
        &mut self,
        first: ByteDef,
        facts: Option<&super::incoming::Facts>,
    ) -> Option<Writers> {
        let mut result = Writers::default();
        let mut pending = vec![(first, None::<usize>)];
        let mut seen = HashSet::new();
        while let Some((src, exit)) = pending.pop() {
            self.remaining = self.remaining.checked_sub(1)?;
            match src {
                ByteDef::Store { store, offset } => {
                    result.stores.insert((store, offset));
                }
                ByteDef::Phi { version } => {
                    if !seen.insert((version, exit)) {
                        continue;
                    }
                    let p = &self.memory.phis[version];
                    if p.inputs.len() > 1 {
                        result.joins.insert(version);
                    }
                    if p.external || p.inputs.is_empty() {
                        result.stops.push(ByteDef::Entry);
                    }
                    for arm in &p.inputs {
                        if facts.is_some_and(|f| f.unreachable.contains(&arm.edge)) {
                            continue;
                        }
                        // Crossing a header backwards: the selected outgoing
                        // edge constrains this visit only, never a prior one.
                        if let Some(facts) = facts
                            && let Some(out) = exit
                            && let Some(guard) = self.control.edges[out].guard
                            && let Some(&known) = facts.decisions.get(&arm.edge)
                            && guard.when != known
                        {
                            result.excluded.insert((arm.edge, out));
                            continue;
                        }
                        if self.control.edges[arm.edge].back_edge {
                            result.back_edges.insert(arm.edge);
                        }
                        pending.push((arm.source, facts.map(|_| arm.edge)));
                    }
                }
                _ => result.stops.push(src),
            }
        }
        Some(result)
    }

    /// A successful proof has one grounded source for every selected bit
    /// in order. Arithmetic, clobbers, ungrounded cycles and mixed origins
    /// all return None. Independent of bounded path enumeration.
    pub fn prove(&mut self, root: Value, offset: u8, bits: u8) -> Option<CopyProof> {
        self.prove_bits(root, offset, bits, None)
    }

    /// Allow globally known bits to prove that a mask or shift transports
    /// the requested bit unchanged. Never use a path-specific value here.
    pub(in crate::ir) fn prove_with_facts(
        &mut self,
        root: Value,
        offset: u8,
        bits: u8,
        facts: &super::incoming::Facts,
    ) -> Option<CopyProof> {
        self.prove_bits(root, offset, bits, Some(facts))
    }

    fn prove_bits(
        &mut self,
        root: Value,
        offset: u8,
        bits: u8,
        facts: Option<&super::incoming::Facts>,
    ) -> Option<CopyProof> {
        if bits == 0 || offset.checked_add(bits)? > self.ty(root)?.bits() {
            return None;
        }
        let mut stores = BTreeSet::new();
        let mut loads = BTreeSet::new();
        let mut calls = BTreeSet::new();
        let mut back_edges = BTreeSet::new();
        let mut source = None;
        let mut seen = HashSet::new();
        let mut pending = Vec::new();
        for out in 0..bits {
            let mut grounded = false;
            seen.clear();
            pending.push((root, offset + out));
            while let Some((v, bit)) = pending.pop() {
                self.remaining = self.remaining.checked_sub(1)?;
                if !seen.insert((v, bit)) {
                    continue;
                }
                let mut seed = |origin| {
                    let key = (origin, bit.checked_sub(out)?);
                    if source.is_some_and(|prior| prior != key) {
                        return None;
                    }
                    source = Some(key);
                    grounded = true;
                    Some(())
                };
                match self.bindings[v.0 as usize]? {
                    Binding::Param(at, location) => {
                        if at == self.control.entry {
                            seed(Origin::Entry { location })?
                        }
                        for &id in &self.control.incoming[&at] {
                            let e = self.control.edges[id];
                            if e.back_edge {
                                back_edges.insert(id);
                            }
                            if e.boundary == Some(Boundary::UnknownCall) {
                                seed(Origin::AfterCall {
                                    site: e.site,
                                    location,
                                })?;
                            } else {
                                pending.push((e.arguments(self.f)[&location], bit));
                            }
                        }
                    }
                    Binding::Call(at, loc) => {
                        let s = &self.control.calls[&at];
                        if !s.summarized() {
                            return None;
                        }
                        calls.insert(s.site);
                        pending.push((s.results[&loc].from_input?, bit));
                    }
                    Binding::Local(d) => match d.op {
                        binary_op!(kind @ (Binary::And | Binary::Or | Binary::Xor), lhs, rhs)
                            if facts.is_some() =>
                        {
                            let mask = 1u64 << bit;
                            let neutral = if kind == Binary::And { mask } else { 0 };
                            let global = facts?;
                            let identity = |v| {
                                let b = global.get(v).1;
                                b.known & mask != 0 && b.value & mask == neutral
                            };
                            let src = if identity(lhs) {
                                rhs
                            } else if identity(rhs) {
                                lhs
                            } else {
                                return None;
                            };
                            pending.push((src, bit));
                        }
                        binary_op!(kind @ (Binary::Shl | Binary::LShr | Binary::AShr), lhs, rhs)
                            if facts.is_some() =>
                        {
                            let (ty, count) = facts?.get(rhs);
                            let shift = u8::try_from(count.concrete(ty)?).ok()?;
                            let source = if kind == Binary::Shl {
                                bit.checked_sub(shift)?
                            } else {
                                bit.checked_add(shift)?
                            };
                            if source >= self.ty(lhs)?.bits() {
                                return None;
                            }
                            pending.push((lhs, source));
                        }
                        binary_op!(Binary::Add | Binary::Or | Binary::Xor, lhs, rhs) => {
                            let zero = |id| {
                                self.definition(id)
                                    .is_some_and(|d| matches!(d.op, Op::Constant { bits: 0 }))
                            };
                            let v = if zero(lhs) {
                                rhs
                            } else if zero(rhs) {
                                lhs
                            } else {
                                return None;
                            };
                            pending.push((v, bit));
                        }
                        Op::Store { source, .. } => {
                            stores.insert(d.rva);
                            pending.push((source, bit));
                        }
                        Op::Load { .. } => {
                            loads.insert(d.rva);
                            let lane = self.memory.loads[&v][usize::from(bit / 8)];
                            let writers = self.writers(lane)?;
                            if !writers.complete() {
                                return None;
                            }
                            back_edges.extend(writers.back_edges);
                            for (store, byte) in writers.stores {
                                pending.push((store, byte * 8 + bit % 8));
                            }
                        }
                        Op::Extract { source, offset } => pending.push((source, bit + offset)),
                        Op::Insert { base, part, offset } => {
                            pending.push(crate::ir::inserted_slice(
                                base,
                                part,
                                offset,
                                self.ty(part)?,
                                bit..bit + 1,
                            )?)
                        }
                        Op::Extend { source, .. } if bit < self.ty(source)?.bits() => {
                            pending.push((source, bit))
                        }
                        Op::Select { yes, no, .. } => pending.extend([(yes, bit), (no, bit)]),
                        _ => return None,
                    },
                }
            }
            if !grounded {
                return None;
            }
        }
        let (origin, offset) = source?;
        // A call in a cycle can have a different result on each visit.
        // Entry registers, unlike those results, are immutable symbols.
        if let Origin::AfterCall { site, .. } = origin
            && self
                .control
                .loops
                .iter()
                .any(|l| l.blocks.iter().any(|at| self.f.blocks[at].exit_rva == site))
        {
            return None;
        }
        Some(CopyProof {
            origin,
            offset,
            bits,
            stores,
            loads,
            calls,
            back_edges,
        })
    }
}
