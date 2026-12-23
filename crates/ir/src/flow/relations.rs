//! Prove a difference between two words without having to solve either
//! word. Move both operands across the same predecessor, including every
//! memory byte. A loop may close an identical obligation, never a changed
//! displacement or a pair from two separate visits.
use super::{Binary, Binding, Boundary, ByteDef, Copies, Location, Op, Value};
use crate::ir::Bits;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[path = "relations_arithmetic.rs"]
mod arithmetic;
pub(in crate::ir) use arithmetic::Worklist;

const WORK: usize = 600_000;
const QUERY: usize = 2048;
const MAX_TRANSFORMS: usize = 8;
const MAX_PAIRS: usize = 256;

#[derive(Default, Serialize)]
pub(in crate::ir) struct Report {
    pub proofs: BTreeMap<Value, Proof>,
    pub arithmetic: arithmetic::Scan,
    #[serde(flatten)]
    pub budget: Budget,
}

#[derive(Default, Serialize)]
pub(in crate::ir) struct Budget {
    work: usize,
    limited: bool,
    query_limits: usize,
}

impl Budget {
    pub fn incomplete(&self) -> bool {
        self.limited || self.query_limits != 0
    }

    fn attempt(
        &mut self,
        ix: &Copies<'_>,
        at: u32,
        kind: Binary,
        width: u8,
        terms: (Term, Term),
    ) -> Option<(u64, Evidence)> {
        let fuel = QUERY.min(WORK - self.work);
        if fuel == 0 {
            self.limited = true;
            return None;
        }
        let mut query = Query {
            ix,
            width,
            mask: u64::MAX >> (64 - width),
            kind,
            fuel,
            evidence: Evidence::default(),
        };
        let value = query.prove(at, terms.0, terms.1);
        self.work += fuel - query.fuel;
        self.query_limits += usize::from(query.fuel == 0);
        Some((value?, query.evidence))
    }
}

#[derive(Serialize)]
pub(in crate::ir) struct Proof {
    rva: u32,
    operation: Binary,
    lhs: Value,
    rhs: Value,
    operand_bits: u8,
    pub result: Bits,
    #[serde(skip_serializing_if = "Option::is_none")]
    arithmetic: Option<arithmetic::Derivation>,
    #[serde(flatten)]
    evidence: Evidence,
}

#[derive(Clone, Default, Serialize)]
struct Evidence {
    edges: BTreeSet<usize>,
    back_edges: BTreeSet<usize>,
    summarized_calls: BTreeSet<u32>,
    stores: BTreeSet<u32>,
    loads: BTreeSet<u32>,
    shared_values: BTreeSet<Value>,
    shared_parameters: BTreeMap<Value, Parameter>,
}

#[derive(Clone, Serialize)]
struct Parameter {
    block: u32,
    register: Location,
}

impl Evidence {
    fn shared(&mut self, ix: &Copies<'_>, v: Value) {
        self.shared_values.insert(v);
        if let Some(Binding::Param(block, register)) = ix.bindings[v.0 as usize] {
            self.shared_parameters
                .insert(v, Parameter { block, register });
        }
    }

    fn include(&mut self, other: Self) {
        self.edges.extend(other.edges);
        self.back_edges.extend(other.back_edges);
        self.summarized_calls.extend(other.summarized_calls);
        self.stores.extend(other.stores);
        self.loads.extend(other.loads);
        self.shared_values.extend(other.shared_values);
        self.shared_parameters.extend(other.shared_parameters);
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Source {
    // Fixed external input. Bind its identity only at the function entry.
    Entry,
    Slice(Value, u8),
    Bytes(Vec<usize>),
    Literal(u64),
}

impl Source {
    // Recover a slice of a local store only when all bytes are contiguous.
    // A mixture can still be checked one lane at a time by a narrower query.
    fn memory(bytes: &[ByteDef]) -> Option<Self> {
        match *bytes.first()? {
            ByteDef::Store { .. } => {
                ByteDef::stored_slice(bytes).map(|(store, offset)| Self::Slice(store, offset * 8))
            }
            ByteDef::Phi { .. } => bytes
                .iter()
                .map(|b| match b {
                    ByteDef::Phi { version } => Some(*version),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
                .map(Self::Bytes),
            _ => None,
        }
    }

    fn cross(&self, ix: &Copies<'_>, at: u32, edge: usize) -> Option<Self> {
        match *self {
            Self::Entry => Some(Self::Entry),
            Self::Literal(n) => Some(Self::Literal(n)),
            Self::Slice(v, offset) => {
                let Binding::Param(owner, loc) = ix.bindings[v.0 as usize]? else {
                    return None;
                };
                if owner != at {
                    return None;
                }
                Some(Self::Slice(
                    ix.control.edges[edge].arguments(ix.f)[&loc],
                    offset,
                ))
            }
            Self::Bytes(ref versions) => {
                let mut bytes = Vec::with_capacity(versions.len());
                for &version in versions {
                    let phi = &ix.memory.phis[version];
                    if phi.block != at || phi.external {
                        return None;
                    }
                    bytes.push(phi.source_on(edge)?);
                }
                Self::memory(&bytes)
            }
        }
    }
}

// Outermost operation first. Only addition at bit zero can be truncated
// without knowing the carry from the omitted lower bits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Transform {
    Add(u64),
    Xor(u64),
    Swap,
}

#[derive(Clone)]
struct Term {
    source: Source,
    ops: Vec<Transform>,
}

impl Term {
    fn new(value: Value, offset: u8) -> Self {
        Self {
            source: Source::Slice(value, offset),
            ops: Vec::new(),
        }
    }

    fn append(&mut self, op: Transform, mask: u64) -> Option<()> {
        use Transform::*;
        let merged = match (self.ops.last(), op) {
            (Some(Add(a)), Add(b)) => Add(a.wrapping_add(b) & mask),
            (Some(Xor(a)), Xor(b)) => Xor(a ^ b),
            (Some(Swap), Swap) => Xor(0),
            _ => {
                if self.ops.len() == MAX_TRANSFORMS {
                    return None;
                }
                if !matches!(op, Add(0) | Xor(0)) {
                    self.ops.push(op)
                }
                return Some(());
            }
        };
        self.ops.pop();
        if !matches!(merged, Add(0) | Xor(0)) {
            self.ops.push(merged)
        }
        Some(())
    }

    fn literal(&self, mask: u64) -> Option<u64> {
        let Source::Literal(mut n) = self.source else {
            return None;
        };
        for op in self.ops.iter().rev() {
            n = match op {
                Transform::Add(k) => n.wrapping_add(*k) & mask,
                Transform::Xor(k) => n ^ k,
                Transform::Swap => n.swap_bytes() >> mask.leading_zeros(),
            }
        }
        Some(n)
    }
}

struct Query<'a, 'f> {
    ix: &'a Copies<'f>,
    width: u8,
    mask: u64,
    kind: Binary,
    fuel: usize,
    evidence: Evidence,
}

impl Query<'_, '_> {
    fn charge(&mut self, n: usize) -> Option<()> {
        self.fuel = self.fuel.saturating_sub(n);
        (self.fuel > 0).then_some(())
    }

    fn track_edge(&mut self, id: usize) -> Option<u32> {
        let e = self.ix.control.edges[id];
        if let Some(boundary) = e.boundary {
            let summary = self.ix.control.calls.get(&e.from)?;
            if boundary != Boundary::Call
                || !summary.summarized()
                || summary.memory_barrier.is_some()
            {
                return None;
            }
            // The memory phi already excludes each byte a call can
            // overwrite. Register results still need a copy proof.
            self.evidence.summarized_calls.insert(summary.site);
        }
        self.evidence.edges.insert(id);
        if e.back_edge {
            self.evidence.back_edges.insert(id);
        }
        Some(e.from)
    }

    fn peel(&mut self, term: &mut Term, transforms: bool) -> Option<()> {
        use Transform::*;
        let ix = self.ix;
        while let Source::Slice(v, start) = term.source {
            self.charge(1)?;
            let end = start.checked_add(self.width)?;
            if end > ix.ty(v)?.bits() {
                return None;
            }
            if let Some(Binding::Call(at, loc)) = ix.bindings[v.0 as usize] {
                let summary = &ix.control.calls[&at];
                if !summary.summarized() {
                    return None;
                }
                self.evidence.summarized_calls.insert(summary.site);
                term.source = Source::Slice(summary.results[&loc].from_input?, start);
                continue;
            }
            let Some(d) = ix.definition(v) else { break };
            let literal = |id| match ix.definition(id)?.op {
                Op::Constant { bits } => Some(bits),
                _ => None,
            };
            term.source = match d.op {
                Op::Constant { bits } => Source::Literal((bits >> start) & self.mask),
                atomic_access!()
                | Op::Undefined
                | Op::Divide { .. }
                | Op::KnownPrefix { .. }
                | Op::LFence => return None,
                Op::Store { source, .. } => {
                    self.evidence.stores.insert(d.rva);
                    Source::Slice(source, start)
                }
                Op::Load { .. } => {
                    if start % 8 != 0 || end % 8 != 0 {
                        return None;
                    }
                    self.evidence.loads.insert(d.rva);
                    let bytes = ix
                        .memory
                        .loads
                        .get(&v)?
                        .get((start / 8) as usize..(end / 8) as usize)?;
                    Source::memory(bytes)?
                }
                Op::Extract { source, offset } => Source::Slice(source, start.checked_add(offset)?),
                Op::Extend { source, .. } if end <= ix.ty(source)?.bits() => {
                    Source::Slice(source, start)
                }
                Op::Insert { base, part, offset } => {
                    let top = offset + ix.ty(part)?.bits();
                    if start >= offset && end <= top {
                        Source::Slice(part, start - offset)
                    } else if end <= offset || start >= top {
                        Source::Slice(base, start)
                    } else {
                        break;
                    }
                }
                Op::Not { source } if transforms => {
                    term.append(Xor(self.mask), self.mask)?;
                    Source::Slice(source, start)
                }
                Op::ByteSwap { source } if transforms && self.width == d.ty.bits() => {
                    term.append(Swap, self.mask)?;
                    Source::Slice(source, start)
                }
                Op::Binary { kind, lhs, rhs } if transforms => {
                    let Some((base, k)) = literal(rhs).map(|k| (lhs, k)).or_else(|| {
                        if matches!(kind, Binary::Add | Binary::Xor) {
                            Some((rhs, literal(lhs)?))
                        } else {
                            None
                        }
                    }) else {
                        break;
                    };
                    let op = match kind {
                        Binary::Add if start == 0 => Add(k & self.mask),
                        Binary::Sub if start == 0 => Add(k.wrapping_neg() & self.mask),
                        Binary::Xor => Xor((k >> start) & self.mask),
                        _ => break,
                    };
                    term.append(op, self.mask)?;
                    Source::Slice(base, start)
                }
                _ => break,
            }
        }
        Some(())
    }

    // Normalize the outer difference before testing for a repeated
    // obligation. For example, (a+3)-(b+3) has exactly the same goal as a-b.
    fn normalize(&self, a: &mut Term, b: &mut Term) {
        use Transform::*;
        while let (Some(&left), Some(&right)) = (a.ops.first(), b.ops.first()) {
            let diff = match (self.kind, left, right) {
                (Binary::Sub, Add(x), Add(y)) => Add(x.wrapping_sub(y) & self.mask),
                (Binary::Xor, Xor(x), Xor(y)) => Xor(x ^ y),
                (Binary::Eq, _, _) if left == right => Xor(0),
                _ => break,
            };
            b.ops.remove(0);
            if matches!(diff, Add(0) | Xor(0)) {
                a.ops.remove(0);
            } else {
                a.ops[0] = diff;
                break;
            }
        }
    }

    fn resolve(&self, a: &Term, b: &Term) -> Option<u64> {
        use Transform::*;
        if let (Some(x), Some(y)) = (a.literal(self.mask), b.literal(self.mask)) {
            return match self.kind {
                Binary::Sub => Some(x.wrapping_sub(y) & self.mask),
                Binary::Xor => Some(x ^ y),
                Binary::Eq => Some(u64::from(x == y)),
                Binary::Ult => Some(u64::from(x < y)),
                _ => None,
            };
        }
        let common = a
            .ops
            .iter()
            .rev()
            .zip(b.ops.iter().rev())
            .take_while(|(x, y)| x == y)
            .count();
        let left = &a.ops[..a.ops.len() - common];
        let right = &b.ops[..b.ops.len() - common];
        match (self.kind, left, right) {
            (kind, [], []) => Some(u64::from(kind == Binary::Eq)),
            (Binary::Sub, [Add(x)], []) => Some(*x),
            (Binary::Sub, [], [Add(y)]) => Some(y.wrapping_neg() & self.mask),
            (Binary::Xor, [Xor(x)], []) | (Binary::Xor, [], [Xor(x)]) => Some(*x),
            (Binary::Eq, [Add(_) | Xor(_)], [])
            | (Binary::Eq, [], [Add(_) | Xor(_)])
            | (Binary::Eq, [Add(_)], [Add(_)])
            | (Binary::Eq, [Xor(_)], [Xor(_)]) => Some(0),
            _ => None,
        }
    }

    fn prove(&mut self, at: u32, lhs: Term, rhs: Term) -> Option<u64> {
        let mut pending = vec![(at, lhs, rhs)];
        let mut seen = HashMap::new();
        let mut answer = None;
        while let Some((block, mut left, mut right)) = pending.pop() {
            self.peel(&mut left, true)?;
            self.peel(&mut right, true)?;
            self.normalize(&mut left, &mut right);
            if left.source == Source::Entry && block == self.ix.control.entry {
                let Source::Slice(v, 0) = right.source else {
                    return None;
                };
                let Some(Binding::Param(owner, loc)) = self.ix.bindings[v.0 as usize] else {
                    return None;
                };
                // All incoming paths need the very same entry parameter.
                if owner != block
                    || !Location::GPRS.contains(&loc)
                    || self
                        .evidence
                        .shared_values
                        .first()
                        .is_some_and(|&seed| seed != v)
                {
                    return None;
                }
                left.source = right.source.clone();
            }
            let common = match (&left.source, &right.source) {
                (Source::Literal(_), Source::Literal(_)) => true,
                (Source::Slice(v, _), _) if left.source == right.source => {
                    self.evidence.shared(self.ix, *v);
                    true
                }
                _ => false,
            };
            if common {
                let value = self.resolve(&left, &right)?;
                if answer.is_some_and(|old| old != value) {
                    return None;
                }
                answer = Some(value);
                continue;
            }
            let incoming = &self.ix.control.incoming[&block];
            if block == self.ix.control.entry || incoming.is_empty() {
                return None;
            }
            let key = (block, left.source.clone(), right.source.clone());
            let goal = (left.ops.clone(), right.ops.clone());
            if let Some(prior) = seen.insert(key, goal.clone()) {
                if prior != goal {
                    return None;
                }
                continue;
            }
            self.charge(1 + incoming.len() * ((self.width as usize / 8) * 2 + 1))?;
            for &id in incoming {
                let from = self.track_edge(id)?;
                let cross = |term: &Term| {
                    Some(Term {
                        source: term.source.cross(self.ix, block, id)?,
                        ops: term.ops.clone(),
                    })
                };
                pending.push((from, cross(&left)?, cross(&right)?));
            }
        }
        if self.evidence.edges.is_empty() {
            return None;
        }
        answer
    }
}

impl Report {
    pub(in crate::ir) fn build(ix: &Copies<'_>) -> Self {
        let mut report = Self::default();
        if ix.control.edges.is_empty() {
            return report;
        }
        for (&at, block) in &ix.f.blocks {
            for d in &block.definitions {
                let binary_op!(operation @ (Binary::Sub | Binary::Xor | Binary::Eq | Binary::Ult), lhs, rhs) =
                    d.op
                else {
                    continue;
                };
                if lhs == rhs
                    || [lhs, rhs].iter().any(|&v| {
                        matches!(ix.definition(v).map(|d| d.op), Some(Op::Constant { .. }))
                    })
                {
                    continue;
                }
                let width = ix.ty(lhs).unwrap().bits();
                if width < 8 {
                    continue;
                }
                let mut result = Bits::default();
                let mut evidence = Evidence::default();
                let mut attempt = |offset: u8, bits: u8| {
                    let (value, proof) = report.budget.attempt(
                        ix,
                        at,
                        operation,
                        bits,
                        (Term::new(lhs, offset), Term::new(rhs, offset)),
                    )?;
                    evidence.include(proof);
                    Some(value)
                };
                if let Some(value) = attempt(0, width) {
                    result = Bits {
                        value,
                        known: d.ty.mask(),
                    };
                } else if operation == Binary::Xor && width > 8 {
                    // XOR is lane-local. A partial clobber cannot hide
                    // proofs for the other bytes. No such shortcut for SUB.
                    for offset in (0..width).step_by(8) {
                        if let Some(byte) = attempt(offset, 8) {
                            result.value |= byte << offset;
                            result.known |= 255u64 << offset;
                        }
                    }
                }
                if result.known != 0 {
                    report.proofs.insert(
                        d.value,
                        Proof {
                            rva: d.rva,
                            operation,
                            lhs,
                            rhs,
                            operand_bits: width,
                            result,
                            arithmetic: None,
                            evidence,
                        },
                    );
                }
                if report.budget.limited {
                    return report;
                }
            }
        }
        report
    }

    pub(in crate::ir) fn refine(
        &mut self,
        ix: &Copies<'_>,
        slots: &[(crate::ir::Type, Bits)],
        worklist: &mut Worklist,
    ) -> bool {
        let previous = self.proofs.len() + self.arithmetic.strengthened;
        loop {
            let inputs = self.arithmetic.expressions.len();
            arithmetic::analyze(ix, slots, self, worklist);
            // New constants must propagate through the global solution.
            // Symbolic results alone do not require another dataflow pass.
            if self.proofs.len() + self.arithmetic.strengthened > previous {
                break;
            }
            if self.arithmetic.expressions.len() == inputs
                && !arithmetic::propagate(ix, &mut self.arithmetic, worklist)
            {
                break;
            }
        }
        self.proofs.len() + self.arithmetic.strengthened > previous
    }
}

#[derive(Default, Serialize)]
pub(in crate::ir) struct Stack {
    pub pairs: Vec<Pair>,
    #[serde(flatten)]
    pub budget: Budget,
}

#[derive(Serialize)]
pub(in crate::ir) struct Pair {
    block: u32,
    register_block: u32,
    register: Location,
    parameter: Value,
    entry_rsp_offset: i64,
    versions: Vec<usize>,
    operation: Binary,
    constant: u64,
    slot_form: String,
    #[serde(flatten)]
    evidence: Evidence,
}

// The proof is register OP slot = constant. Present the inverse so callers
// can use the saved value directly, with wrapping arithmetic at 64 bits.
fn slot_form(entry: u32, source: Parameter, operation: Binary, constant: u64) -> String {
    let origin = if source.block == entry {
        format!("entry.{}", source.register)
    } else {
        format!("block({:#x}).{}", source.block, source.register)
    };
    if constant == 0 {
        return origin;
    }
    if operation == Binary::Xor {
        return format!("({origin} ^ {constant:#x})");
    }
    let delta = constant.wrapping_neg() as i64;
    let sign = if delta < 0 { "-" } else { "+" };
    format!("u64({origin} {sign} {:#x})", delta.unsigned_abs())
}

// The optional join inventory must not spend any of the fuel reserved for
// actual comparisons. Inspect only aligned words already demanded by the IR.
pub(in crate::ir) fn stack(ix: &Copies<'_>) -> Stack {
    let mut out = Stack::default();
    let entry = ix.control.entry;
    let Some(&rsp) = ix.f.blocks[&entry].params.get(&Location::Rsp) else {
        return out;
    };
    if !ix.control.incoming[&entry].is_empty() || ix.control.joins.is_empty() {
        return out;
    }
    let lanes: BTreeMap<_, _> = ix
        .memory
        .phis
        .iter()
        .enumerate()
        .filter(|(_, p)| {
            !p.external && p.base == Some(rsp) && ix.control.joins.contains_key(&p.block)
        })
        .map(|(i, p)| ((p.block, p.offset), i))
        .collect();
    for &(block, offset) in lanes.keys() {
        if offset % 8 != 0 {
            continue;
        }
        let Some(versions) = (0..8)
            .map(|i| lanes.get(&(block, offset + i)).copied())
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let current = Location::GPRS.into_iter().filter_map(|loc| {
            let &v = ix.f.blocks[&block].params.get(&loc)?;
            Some((Source::Slice(v, 0), Some((v, loc))))
        });
        // An input can still survive on the stack after its register has
        // been overwritten or is no longer live at this block.
        for (source, live) in current.chain([(Source::Entry, None)]) {
            for operation in [Binary::Sub, Binary::Xor] {
                if out.pairs.len() == MAX_PAIRS || out.budget.limited {
                    out.budget.limited = true;
                    return out;
                }
                let rhs = Term {
                    source: Source::Bytes(versions.clone()),
                    ops: Vec::new(),
                };
                let lhs = Term {
                    source: source.clone(),
                    ops: Vec::new(),
                };
                if let Some((constant, evidence)) =
                    out.budget.attempt(ix, block, operation, 64, (lhs, rhs))
                {
                    let (register_block, parameter, register) = if let Some((v, loc)) = live {
                        (block, v, loc)
                    } else {
                        let Some((&v, seed)) = evidence.shared_parameters.first_key_value() else {
                            continue;
                        };
                        (entry, v, seed.register)
                    };
                    out.pairs.push(Pair {
                        block,
                        register_block,
                        register,
                        parameter,
                        entry_rsp_offset: offset,
                        versions: versions.clone(),
                        operation,
                        constant,
                        slot_form: slot_form(
                            entry,
                            Parameter {
                                block: register_block,
                                register,
                            },
                            operation,
                            constant,
                        ),
                        evidence,
                    });
                    break;
                }
            }
        }
    }
    out
}
