//! Static effects of the already expanded direct calls. A summary is a
//! typed, acyclic expression graph for one site. The only caller IDs are
//! input leaves, proven pre-call stores, address bases and output bindings.
//! No snapshot, native execution, or assumed volatile-register convention.
use super::{Bindings, Exit, Function, Location, Stop, Value};
use crate::ir::{
    Binary, Bits, Definition, DirectCall, Op, RangeTag, Type, eval, optimize::memory_flow::Address,
};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

#[path = "calls_outcomes.rs"]
mod outcomes;
pub(super) use outcomes::extend;
pub use outcomes::{CallStop, Cycle, StopReason};
use outcomes::{Group, Schedule};

pub type Calls = BTreeMap<u32, CallSummary>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CallStatus {
    Summarized,
    /// No unresolved exits, but loop-carried values may be opaque.
    LoopSummary,
    /// Only the paths reaching an IR RET contribute to these values.
    Conditional,
    Frontier,
    Finding,
    NoReturn,
    Cyclic,
    WorkLimit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CallAddress {
    Absolute { address: u64 },
    Relative { input: Value, offset: i64 },
    Unknown,
}

impl CallAddress {
    pub(in crate::ir) fn translate(self, addresses: &HashMap<Value, Address>) -> Option<Address> {
        match self {
            Self::Relative { input, offset } => Some(addresses[&input].plus(offset as u64)),
            Self::Absolute { address } => Some(Address {
                base: None,
                offset: address,
            }),
            Self::Unknown => None,
        }
    }
    fn split(self) -> Option<(Option<Value>, u64)> {
        match self {
            Self::Relative { input, offset } => Some((Some(input), offset as u64)),
            Self::Absolute { address } => Some((None, address)),
            Self::Unknown => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AccessKind {
    Read,
    Write,
    PushReturn,
    CheckReturn,
    AtomicRead,
    AtomicWrite,
    Fence,
}

#[derive(Debug, Serialize)]
pub struct Access {
    pub site: u32,
    pub call_path: Vec<u32>,
    /// Necessary branch predicate in the site's local term namespace.
    pub guard: Option<Value>,
    pub kind: AccessKind,
    pub address: CallAddress,
    pub bytes: u8,
    /// A summary-local term. May effects from alternate arms are a union,
    /// never a single ordered execution trace.
    pub term: Option<Value>,
}

#[derive(Debug, Clone, Copy, Serialize)]
pub struct Term {
    pub ty: Type,
    pub site: u32,
    #[serde(flatten)]
    pub source: Expression,
}

#[derive(Debug, Clone, Copy, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Expression {
    Input {
        value: Value,
    },
    Apply {
        operation: Op,
    },
    Copy {
        term: Value,
    },
    Merge {
        left: Value,
        right: Value,
    },
    /// An untouched read at callee entry. Only a proved dominating caller
    /// store can supply its value without consulting external memory.
    Read {
        access: usize,
        caller_store: Option<Value>,
    },
    /// An arbitrary visit to a cyclic component. None denotes the
    /// predicate selecting the block's occurrence, never an iteration count.
    LoopValue {
        cycle: usize,
        location: Option<Location>,
    },
    Opaque {
        access: usize,
    },
}

impl Expression {
    pub(in crate::ir) fn operands(self, mut visit: impl FnMut(Value)) {
        match self {
            Self::Apply { mut operation } => operation.operands(|v| visit(*v)),
            Self::Copy { term } => visit(term),
            Self::Merge { left, right } => {
                visit(left);
                visit(right);
            }
            _ => {}
        }
    }
}

#[derive(Debug, Serialize)]
pub struct CallResult {
    /// SSA value defined at this call in the caller.
    pub value: Value,
    /// Index in the site's terms. A missing term is an opaque result.
    pub term: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from_input: Option<Value>,
    /// Bits common to modeled returns with arbitrary caller inputs and
    /// unknown pre-call memory. No promise applies to a stopped path.
    pub known_bits: Bits,
}

#[derive(Debug, Default)]
struct Writes {
    stack: Option<Address>,
    bytes: HashMap<u64, u32>,
}

#[derive(Debug, Serialize)]
pub struct ReturnPoint {
    pub site: u32,
    pub call_path: Vec<u32>,
    pub guard: Option<Value>,
}

#[derive(Debug, Serialize)]
pub struct CallSummary {
    pub site: u32,
    pub target: u32,
    pub status: CallStatus,
    pub inputs: Bindings,
    /// Explicit output bindings proved equal to the same caller location.
    /// Absence alone does not prove a clobber.
    pub preserved: Vec<Location>,
    pub results: BTreeMap<Location, CallResult>,
    pub accesses: Vec<Access>,
    pub returns: Vec<ReturnPoint>,
    /// Predicate for reaching a modeled RET of the outermost callee.
    /// None means unguarded only if has_return_model() is true.
    pub return_guard: Option<Value>,
    pub stops: Vec<CallStop>,
    pub cycles: Vec<Cycle>,
    pub terms: Vec<Term>,
    /// A fence, atomic operation or write whose base could alias any
    /// live byte. The implicit CALL push is itself always a stack write.
    pub memory_barrier: Option<(Stop, u32)>,
    #[serde(skip)]
    writes: Writes,
}

impl CallSummary {
    /// Prove single-bit transfers on small closed summaries. With one
    /// input fixed, all other inputs and external memory remain arbitrary.
    /// Both polarities must force the corresponding output independently.
    fn flag_copies(&self, outputs: &Bindings) -> Bindings {
        let mut copies = Bindings::new();
        if self.terms.len() > 512 || self.status != CallStatus::Summarized {
            return copies;
        }
        let candidates: Vec<_> = self
            .results
            .keys()
            .copied()
            .filter(|loc| loc.ty() == Type::I1)
            .filter(|loc| {
                !matches!(
                    self.terms[outputs[loc].0 as usize].source,
                    Expression::Input { .. }
                )
            })
            .collect();
        if candidates.is_empty() {
            return copies;
        }
        for (&loc, &input) in &self.inputs {
            if loc.ty() != Type::I1 {
                continue;
            }
            let [zero, one] = [0, 1].map(|value| {
                self.evaluate(|id| {
                    if id == input {
                        Bits { value, known: 1 }
                    } else {
                        Bits::default()
                    }
                })
            });
            for &flag in &candidates {
                let n = outputs[&flag].0 as usize;
                if zero[n].1.concrete(Type::I1) == Some(0) && one[n].1.concrete(Type::I1) == Some(1)
                {
                    copies.insert(flag, input);
                }
            }
        }
        copies
    }

    fn discard(&mut self, status: CallStatus) {
        self.status = status;
        self.terms = vec![];
        self.accesses = vec![];
        self.returns = vec![];
        self.stops = vec![];
        self.cycles = vec![];
        self.return_guard = None;
        self.memory_barrier = Some((Stop::Call, self.site));
    }

    /// Return only the local terms needed by one result, in definition
    /// order. Input leaves and pre-call writers are in the caller frame.
    pub(in crate::ir) fn slice(&self, root: Value) -> Vec<Value> {
        let mut seen = std::collections::BTreeSet::new();
        let mut work = vec![root];
        while let Some(id) = work.pop() {
            if seen.insert(id) {
                self.terms[id.0 as usize]
                    .source
                    .operands(|operand| work.push(operand));
            }
        }
        seen.into_iter().collect()
    }
    pub(in crate::ir) fn dependencies(&self, root: Value) -> Vec<Value> {
        let mut inputs = std::collections::BTreeSet::new();
        for term in self.slice(root) {
            match self.terms[term.0 as usize].source {
                Expression::Input { value }
                | Expression::Read {
                    caller_store: Some(value),
                    ..
                } => {
                    inputs.insert(value);
                }
                _ => {}
            }
        }
        inputs.into_iter().collect()
    }

    /// Results suitable for an investigation under an explicit normal
    /// return condition. This predicate grants no forwarding permission.
    pub fn has_return_model(&self) -> bool {
        matches!(
            self.status,
            CallStatus::Summarized | CallStatus::Conditional | CallStatus::LoopSummary
        )
    }

    /// Closed control flow. A loop summary only carries proven invariants
    /// and the union of possible memory effects across all iterations.
    pub fn summarized(&self) -> bool {
        matches!(
            self.status,
            CallStatus::Summarized | CallStatus::LoopSummary
        )
    }

    /// Evaluate only abstract bit masks. In particular this never follows
    /// a target and never reads memory from an image or snapshot.
    fn evaluate(&self, mut input: impl FnMut(Value) -> Bits) -> Vec<(Type, Bits)> {
        let mut slots: Vec<(Type, Bits)> = Vec::with_capacity(self.terms.len());
        for (i, t) in self.terms.iter().enumerate() {
            let get = |id: Value| slots[id.0 as usize].1;
            let bits = match t.source {
                Expression::Input { value } => input(value),
                Expression::Apply { operation } => eval::eval(
                    &Definition {
                        ty: t.ty,
                        rva: t.site,
                        value: Value(i as u32),
                        op: operation,
                    },
                    &slots,
                ),
                Expression::Copy { term } => get(term),
                Expression::Merge { left, right } => get(left).merge(get(right)),
                Expression::Read { caller_store, .. } => {
                    caller_store.map(&mut input).unwrap_or_default()
                }
                Expression::Opaque { .. } | Expression::LoopValue { .. } => Bits::default(),
            };
            slots.push((t.ty, bits));
        }
        slots
    }

    /// The optional bit is the necessary return predicate. A true bit
    /// alone never proves that a call completes or that memory is valid.
    pub(in crate::ir) fn transfer(&self, slots: &mut [(Type, Bits)]) -> Option<bool> {
        let local = self.transfer_terms(slots);
        self.return_guard
            .and_then(|v| local[v.0 as usize].1.concrete(Type::I1))
            .map(|v| v != 0)
    }

    pub(super) fn transfer_terms(&self, slots: &mut [(Type, Bits)]) -> Vec<(Type, Bits)> {
        let local = self.evaluate(|v| slots[v.0 as usize].1);
        for (&loc, out) in &self.results {
            let bits = out.term.map(|v| local[v.0 as usize].1).unwrap_or_default();
            slots[out.value.0 as usize] = (loc.ty(), bits);
        }
        local
    }

    pub(in crate::ir) fn bind_memory(
        &mut self,
        addresses: &HashMap<Value, Address>,
        mut read: impl FnMut(Address, Type) -> Option<Value>,
    ) {
        if !self.summarized() {
            return;
        }
        for t in &mut self.terms {
            if let Expression::Read {
                access,
                caller_store,
            } = &mut t.source
            {
                *caller_store = self.accesses[*access]
                    .address
                    .translate(addresses)
                    .and_then(|addr| read(addr, t.ty));
            }
        }
        let mut writes = Writes::default();
        self.memory_barrier = None;
        for effect in &self.accesses {
            use AccessKind::*;
            let reason = match effect.kind {
                Read | CheckReturn => continue,
                AtomicRead | AtomicWrite => Some(Stop::Atomic),
                Fence => Some(Stop::Fence),
                PushReturn | Write => {
                    if let Some(a) = effect.address.translate(addresses)
                        && writes.stack.get_or_insert(a).base == a.base
                    {
                        for i in 0..effect.bytes {
                            writes
                                .bytes
                                .insert(a.offset.wrapping_add(i as u64), effect.site);
                        }
                        continue;
                    }
                    Some(Stop::PossibleAlias)
                }
            };
            self.memory_barrier = reason.map(|r| (r, effect.site));
            break;
        }
        self.writes = writes;
    }

    pub(in crate::ir) fn cuts(&self, byte: Address) -> Option<(Stop, u32)> {
        if let Some(stop) = self.memory_barrier {
            return Some(stop);
        }
        let Some(stack) = self.writes.stack else {
            return Some((Stop::Call, self.site));
        };
        if stack.base != byte.base {
            return Some((Stop::PossibleAlias, self.site));
        }
        self.writes
            .bytes
            .get(&byte.offset)
            .map(|&site| (Stop::CallWrite, site))
    }

    pub(in crate::ir) fn result_address(&self, out: &CallResult) -> CallAddress {
        let Some(term) = out.term else {
            return CallAddress::Unknown;
        };
        self.address_of(term)
    }

    fn address_of(&self, mut v: Value) -> CallAddress {
        // Traverse only a short chain of additions to one unmodified
        // input. A mask, truncation or non-literal offset ends the proof.
        let mut delta = 0u64;
        for _ in 0..64 {
            let literal = |i: Value| match self.terms[i.0 as usize].source {
                Expression::Apply {
                    operation: Op::Constant { bits },
                } => Some(bits),
                _ => None,
            };
            let t = self.terms[v.0 as usize];
            if t.ty != Type::I64 {
                break;
            }
            match t.source {
                Expression::Input { value } => {
                    return CallAddress::Relative {
                        input: value,
                        offset: delta as i64,
                    };
                }
                Expression::Copy { term } => v = term,
                Expression::Apply {
                    operation: Op::Constant { bits },
                } => {
                    return CallAddress::Absolute {
                        address: bits.wrapping_add(delta),
                    };
                }
                Expression::Apply {
                    operation: binary_op!(Binary::Add, lhs, rhs),
                } => {
                    if let Some(n) = literal(rhs) {
                        delta = delta.wrapping_add(n);
                        v = lhs;
                    } else if let Some(n) = literal(lhs) {
                        delta = delta.wrapping_add(n);
                        v = rhs;
                    } else {
                        break;
                    }
                }
                Expression::Apply {
                    operation: binary_op!(Binary::Sub, lhs, rhs),
                } => {
                    let Some(n) = literal(rhs) else {
                        break;
                    };
                    delta = delta.wrapping_sub(n);
                    v = lhs;
                }
                _ => break,
            }
        }
        CallAddress::Unknown
    }
}

// One last, unambiguous run of byte writes. None is a byte modified on
// some path for which the stored expression cannot be proved. A missing
// key denotes the pre-call byte only when 'dirty' is false.
#[derive(Clone, Default)]
struct Memory {
    base: Option<Option<Value>>,
    bytes: BTreeMap<u64, Option<(Value, u8)>>,
    dirty: bool,
}

impl Memory {
    fn forget(&mut self) {
        self.bytes.clear();
        self.base = None;
        self.dirty = true;
    }
    fn write(&mut self, addr: CallAddress, ty: Type, term: Value) {
        let Some((base, start)) = addr.split() else {
            self.forget();
            return;
        };
        if self.base.is_some_and(|b| b != base) {
            self.forget();
        }
        self.base = Some(base);
        for i in 0..ty.bits() / 8 {
            self.bytes
                .insert(start.wrapping_add(i as u64), Some((term, i)));
        }
    }
    fn merge(&mut self, other: &Self) {
        if self.base.is_some() && other.base.is_some() && self.base != other.base {
            self.forget();
            return;
        }
        self.base = self.base.or(other.base);
        self.dirty |= other.dirty;
        for (offset, lane) in &mut self.bytes {
            if other.bytes.get(offset) != Some(lane) {
                *lane = None;
            }
        }
        for &offset in other.bytes.keys() {
            self.bytes.entry(offset).or_insert(None);
        }
    }
}

struct State {
    guard: Option<Value>,
    regs: Bindings,
    memory: Memory,
}

type Checked<T> = Result<T, CallStatus>;

struct Builder<'a> {
    summary: &'a mut CallSummary,
    path: Vec<u32>,
    guard: Option<Value>,
    work: &'a mut usize,
}

impl Builder<'_> {
    fn charge(&mut self, cost: usize) -> Checked<()> {
        *self.work = self.work.checked_sub(cost).ok_or(CallStatus::WorkLimit)?;
        Ok(())
    }

    fn term(&mut self, site: u32, ty: Type, source: Expression) -> Checked<Value> {
        self.charge(1)?;
        let terms = &mut self.summary.terms;
        if terms.len() >= 32_768 {
            return Err(CallStatus::WorkLimit);
        }
        let value = Value(terms.len() as u32);
        terms.push(Term { site, ty, source });
        Ok(value)
    }

    fn apply(&mut self, site: u32, ty: Type, operation: Op) -> Checked<Value> {
        self.term(site, ty, Expression::Apply { operation })
    }

    fn offset(&mut self, site: u32, lhs: Value, delta: i64) -> Checked<Value> {
        let rhs = self.apply(site, Type::I64, Op::Constant { bits: delta as u64 })?;
        self.apply(site, Type::I64, Op::binary(Binary::Add, lhs, rhs))
    }

    fn access(
        &mut self,
        site: u32,
        kind: AccessKind,
        address: CallAddress,
        bytes: u8,
        term: Option<Value>,
    ) -> Checked<usize> {
        self.charge(1 + self.path.len())?;
        let id = self.summary.accesses.len();
        self.summary.accesses.push(Access {
            site,
            call_path: self.path.clone(),
            guard: self.guard,
            kind,
            address,
            bytes,
            term,
        });
        Ok(id)
    }

    fn read(
        &mut self,
        memory: &Memory,
        address: CallAddress,
        ty: Type,
        site: u32,
        access: usize,
    ) -> Checked<Value> {
        if let Some((base, start)) = address.split()
            && memory.base.is_none_or(|b| b == base)
        {
            let lanes =
                || (0..ty.bits() / 8).map(|i| memory.bytes.get(&start.wrapping_add(i as u64)));
            if !memory.dirty && lanes().all(|x| x.is_none()) {
                return self.term(
                    site,
                    ty,
                    Expression::Read {
                        access,
                        caller_store: None,
                    },
                );
            }
            if let Some(Some(&Some((id, shift)))) = lanes().next()
                && lanes()
                    .enumerate()
                    .all(|(i, lane)| lane == Some(&Some((id, shift + i as u8))))
            {
                if self.summary.terms[id.0 as usize].ty == ty {
                    return Ok(id);
                }
                return self.apply(site, ty, Op::extract(id, 8 * shift));
            }
            // Assemble split stores in little-endian order. The byte mask
            // remains partial when a competing write obscured a lane.
            if lanes().any(|lane| matches!(lane, Some(Some(_)))) {
                let mut word = if lanes().all(|lane| matches!(lane, Some(Some(_)))) {
                    // Every byte below is overwritten. A synthetic opaque
                    // input would be a spurious investigation blocker.
                    self.apply(site, ty, Op::Constant { bits: 0 })?
                } else {
                    self.term(site, ty, Expression::Opaque { access })?
                };
                for (i, lane) in lanes().enumerate() {
                    if let Some(&Some((source, offset))) = lane {
                        let part = self.apply(site, Type::I8, Op::extract(source, 8 * offset))?;
                        word = self.apply(site, ty, Op::insert(word, part, 8 * i as u8))?;
                    }
                }
                return Ok(word);
            }
        }
        self.term(site, ty, Expression::Opaque { access })
    }

    fn definition(
        &mut self,
        d: &Definition,
        values: &[Value],
        memory: &mut Memory,
    ) -> Checked<Value> {
        let site = d.rva;
        let ty = d.ty;
        let get = |v: Value| values[v.0 as usize];
        match d.op {
            Op::LFence => {
                memory.forget();
                let access = self.access(site, AccessKind::Fence, CallAddress::Unknown, 0, None)?;
                self.term(site, ty, Expression::Opaque { access })
            }
            Op::Store {
                address,
                source,
                range,
                ..
            } => {
                let addr = self.summary.address_of(get(address));
                let term = get(source);
                let kind = if matches!(range, RangeTag::Atomic(_)) {
                    memory.forget();
                    AccessKind::AtomicWrite
                } else {
                    memory.write(addr, ty, term);
                    AccessKind::Write
                };
                self.access(site, kind, addr, ty.bits() / 8, Some(term))?;
                Ok(term)
            }
            Op::Load { address, range, .. } => {
                let addr = self.summary.address_of(get(address));
                let atomic = matches!(range, RangeTag::Atomic(_));
                let kind = if atomic {
                    AccessKind::AtomicRead
                } else {
                    AccessKind::Read
                };
                let access = self.access(site, kind, addr, ty.bits() / 8, None)?;
                let term = if atomic {
                    memory.forget();
                    self.term(site, ty, Expression::Opaque { access })?
                } else {
                    self.read(memory, addr, ty, site, access)?
                };
                self.summary.accesses[access].term = Some(term);
                Ok(term)
            }
            mut op => {
                op.operands(|v| *v = get(*v));
                // eval recognizes x-x etc by *original* SSA identity. Two
                // distinct partially known operands can map to one term.
                if let binary_op!(Binary::Eq | Binary::Sub | Binary::Xor | Binary::Ult, a, b) = d.op
                    && let Op::Binary { lhs, rhs, .. } = &mut op
                    && a != b
                    && lhs == rhs
                {
                    let width = self.summary.terms[rhs.0 as usize].ty;
                    *rhs = self.term(site, width, Expression::Copy { term: *rhs })?;
                }
                self.apply(site, ty, op)
            }
        }
    }

    fn merge(&mut self, site: u32, prior: &mut State, other: State) -> Checked<()> {
        self.charge(prior.regs.len() + prior.memory.bytes.len() + other.memory.bytes.len())?;
        for (&loc, term) in &mut prior.regs {
            let right = other.regs[&loc];
            if *term != right {
                *term = if let Some(condition) = other.guard {
                    self.apply(site, loc.ty(), Op::select(condition, right, *term))?
                } else {
                    self.term(site, loc.ty(), Expression::Merge { left: *term, right })?
                };
            }
        }
        prior.guard = match (prior.guard, other.guard) {
            (Some(lhs), Some(rhs)) => {
                Some(self.apply(site, Type::I1, Op::binary(Binary::Or, lhs, rhs))?)
            }
            _ => None,
        };
        prior.memory.merge(&other.memory);
        Ok(())
    }

    // Every block is interpreted once in the order of the component DAG.
    // Unknown calls have structural continuations in the original CFG.
    // They are terminal here, including when nested in another callee.
    fn frame(
        &mut self,
        f: &Function,
        initial: State,
        projected: Option<&Schedule>,
    ) -> Checked<Option<State>> {
        let closed;
        let order = if let Some(plan) = projected {
            plan
        } else {
            self.charge(f.blocks.len() + f.value_count())?;
            closed = Schedule::closed(f)?;
            &closed
        };
        let mut incoming = BTreeMap::from([(f.range.begin_rva, initial)]);
        let mut returned = None;
        let needed = |v: Value| order.demand.as_ref().is_none_or(|bits| bits[v.0 as usize]);
        let mut values = vec![Value(u32::MAX); f.value_count()];
        for group in &order.groups {
            let blocks = match group {
                Group::Block(at) => std::slice::from_ref(at),
                Group::Cycle(members) => {
                    self.cycle_inputs(f, members, &mut incoming, needed)?;
                    &members.iter().copied().collect::<Vec<_>>()[..]
                }
            };
            for &at in blocks {
                let b = &f.blocks[&at];
                let State {
                    regs,
                    mut memory,
                    mut guard,
                } = incoming.remove(&at).expect("scheduled block is reachable");
                self.guard = guard;
                for (&loc, &id) in &b.params {
                    if needed(id) {
                        values[id.0 as usize] = regs[&loc];
                    }
                }
                for d in &b.definitions {
                    if needed(d.value) {
                        values[d.value.0 as usize] = self.definition(d, &values, &mut memory)?;
                    }
                }
                let bind = |params: &Bindings, slots: &[Value]| {
                    params
                        .iter()
                        .map(|(&k, v)| (k, slots[v.0 as usize]))
                        .collect()
                };
                match &b.exit {
                    Exit::Return { outputs } => {
                        self.summary.returns.push(ReturnPoint {
                            site: b.exit_rva,
                            call_path: self.path.clone(),
                            guard,
                        });
                        let ret = State {
                            guard,
                            regs: bind(outputs, &values),
                            memory,
                        };
                        if let Some(prior) = &mut returned {
                            self.merge(b.exit_rva, prior, ret)?;
                        } else {
                            returned = Some(ret);
                        }
                        continue;
                    }
                    Exit::Finding { site } => {
                        self.stop(
                            b.exit_rva,
                            guard,
                            StopReason::Finding {
                                kind: site.finding.kind,
                            },
                        )?;
                        continue;
                    }
                    Exit::UnknownTarget { site } => {
                        let reason = |f: &crate::ir::Frontier<Value>| StopReason::Frontier {
                            kind: f.kind,
                            transfer: f.transfer,
                        };
                        let Some(condition) = site.condition else {
                            self.stop(b.exit_rva, guard, reason(&site.frontier))?;
                            continue;
                        };
                        let bit = values[condition.0 as usize];
                        let taken = self.condition(b.exit_rva, guard, bit, true)?;
                        self.stop(b.exit_rva, Some(taken), reason(&site.frontier))?;
                        guard = Some(self.condition(b.exit_rva, guard, bit, false)?);
                        if let Some(other) = &site.otherwise {
                            self.stop(b.exit_rva, guard, reason(other))?;
                            continue;
                        }
                    }
                    Exit::Call { site } => {
                        let inputs = State {
                            guard,
                            regs: bind(&site.inputs, &values),
                            memory,
                        };
                        let child = order.children.get(&at);
                        let Some(after) = self.call(b.exit_rva, site, inputs, child)? else {
                            continue;
                        };
                        if child.is_some() {
                            guard = after.guard;
                        }
                        memory = after.memory;
                        for (&loc, &id) in &site.outputs {
                            values[id.0 as usize] = after.regs[&loc];
                        }
                    }
                    _ => {}
                }
                for (arm, t) in b.exit.edges(None).enumerate() {
                    if matches!(group, Group::Cycle(members) if members.contains(&t.rva)) {
                        continue;
                    }
                    self.charge(memory.bytes.len() + t.arguments.len())?;
                    let next_guard = if let Exit::Branch { condition, .. } = b.exit {
                        Some(self.condition(
                            b.exit_rva,
                            guard,
                            values[condition.0 as usize],
                            arm == 0,
                        )?)
                    } else {
                        guard
                    };
                    let next = State {
                        guard: next_guard,
                        regs: t
                            .arguments
                            .iter()
                            .filter(|(loc, _)| needed(f.blocks[&t.rva].params[loc]))
                            .map(|(&loc, id)| (loc, values[id.0 as usize]))
                            .collect(),
                        memory: memory.clone(),
                    };
                    if let Some(prior) = incoming.get_mut(&t.rva) {
                        self.merge(t.rva, prior, next)?;
                    } else {
                        incoming.insert(t.rva, next);
                    }
                }
            }
        }
        Ok(returned)
    }

    fn call(
        &mut self,
        rva: u32,
        site: &DirectCall,
        mut state: State,
        plan: Option<&Schedule>,
    ) -> Checked<Option<State>> {
        self.path.push(rva);
        self.guard = state.guard;
        let rsp = state.regs[&Location::Rsp];
        let sp = self.offset(rva, rsp, -8)?;
        let addr = self.summary.address_of(sp);
        let ret = self.offset(
            rva,
            state.regs[&Location::ImageBase],
            site.continuation.rva as i64,
        )?;
        self.access(rva, AccessKind::PushReturn, addr, 8, Some(ret))?;
        state.memory.write(addr, Type::I64, ret);
        state.regs.insert(Location::Rsp, sp);
        let Some(mut result) = self.frame(&site.callee, state, plan)? else {
            self.path.pop();
            return Ok(None);
        };
        // Summaries concern successful continuations only. The actual
        // alignment, shadow space, RSP and saved PC checks stay in eval.
        self.guard = result.guard;
        self.access(rva, AccessKind::CheckReturn, addr, 8, None)?;
        if let Some(sp) = result.regs.get_mut(&Location::Rsp) {
            *sp = rsp;
        }
        self.path.pop();
        Ok(Some(result))
    }

    fn build(&mut self, rva: u32, site: &DirectCall, plan: Option<&Schedule>) -> Checked<()> {
        let mut regs = Bindings::new();
        for (&loc, &value) in &site.inputs {
            regs.insert(loc, self.term(rva, loc.ty(), Expression::Input { value })?);
        }
        let Some(out) = self.call(
            rva,
            site,
            State {
                regs,
                guard: None,
                memory: Memory::default(),
            },
            plan,
        )?
        else {
            if plan.is_none() {
                return Err(CallStatus::NoReturn);
            }
            self.summary.status = CallStatus::NoReturn;
            return Ok(());
        };
        self.summary.status = if !self.summary.stops.is_empty()
            || (plan.is_some() && !outcomes::closed(&site.callee))
        {
            CallStatus::Conditional
        } else if !self.summary.cycles.is_empty() {
            CallStatus::LoopSummary
        } else {
            CallStatus::Summarized
        };
        self.summary.return_guard = out.guard;
        let bits = self.summary.evaluate(|_| Bits::default());
        let copies = self.summary.flag_copies(&out.regs);
        for (&loc, result) in &mut self.summary.results {
            let term = out.regs[&loc];
            result.term = Some(term);
            result.known_bits = bits[term.0 as usize].1;
            result.from_input = match self.summary.terms[term.0 as usize].source {
                Expression::Input { value } => Some(value),
                _ => copies.get(&loc).copied(),
            };
            if result.from_input.is_some() && site.inputs.get(&loc) == result.from_input.as_ref() {
                self.summary.preserved.push(loc);
            }
        }
        Ok(())
    }
}

pub(in crate::ir) fn summarize(f: &Function) -> Calls {
    let mut calls = Calls::new();
    let mut work = 2_000_000usize;
    for (&at, b) in &f.blocks {
        let Exit::Call { site } = &b.exit else {
            continue;
        };
        let mut summary = CallSummary {
            site: b.exit_rva,
            target: site.target_rva,
            status: CallStatus::Summarized,
            inputs: site.inputs.clone(),
            preserved: Vec::new(),
            terms: vec![],
            accesses: vec![],
            returns: vec![],
            return_guard: None,
            cycles: vec![],
            stops: vec![],
            memory_barrier: None,
            writes: Writes::default(),
            results: site
                .outputs
                .iter()
                .map(|(&loc, &value)| {
                    (
                        loc,
                        CallResult {
                            value,
                            term: None,
                            from_input: None,
                            known_bits: Bits::default(),
                        },
                    )
                })
                .collect(),
        };
        let mut builder = Builder {
            summary: &mut summary,
            path: vec![],
            guard: None,
            work: &mut work,
        };
        if let Err(status) = builder.build(b.exit_rva, site, None) {
            summary.discard(status);
            // A cyclic frame can still have fully known control flow.
            // Screen the entire expansion, even unreachable continuations,
            // before granting the optimizer access to its invariants.
            if status == CallStatus::Cyclic && outcomes::closed(&site.callee) {
                outcomes::analyze(&mut summary, site, &mut work);
            }
        }
        calls.insert(at, summary);
    }
    calls
}
