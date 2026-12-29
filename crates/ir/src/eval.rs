use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use sha2::{Digest, Sha256};

use super::memory::Memory;
use super::{Binary, Definition, DirectCall, Exit, Function, Location, Op, Snapshot, Type, Value};
use super::{Finding, Frontier, TargetExpr};

/// A known bit is one in the mask. Unspecified bits never stand for zero.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize)]
pub struct Bits {
    pub value: u64,
    pub known: u64,
}

impl Bits {
    pub(super) fn byte(self, offset: u8) -> Self {
        let lane = |v: u64| (v >> (8 * offset)) & 255;
        Self {
            known: lane(self.known),
            value: lane(self.value),
        }
    }

    pub(super) fn merge_lane(&mut self, i: usize, byte: Self) {
        self.known |= byte.known << (8 * i);
        self.value |= byte.value << (8 * i);
    }

    fn new(value: u64, known: u64) -> Self {
        Self {
            value: value & known,
            known,
        }
    }

    fn exact(value: u64, ty: Type) -> Self {
        Self::new(value, ty.mask())
    }

    pub fn concrete(self, ty: Type) -> Option<u64> {
        (self.known == ty.mask()).then_some(self.value)
    }

    /// Combine two independent proofs about the same value on the same path.
    /// Conflicting facts cannot certify any conclusion about that path.
    pub(super) fn refine(self, other: Self) -> Option<Self> {
        ((self.value ^ other.value) & self.known & other.known == 0)
            .then(|| Self::new(self.value | other.value, self.known | other.known))
    }

    pub(super) fn merge(self, other: Self) -> Self {
        Self::new(
            self.value,
            self.known & other.known & !(self.value ^ other.value),
        )
    }
}

fn no_stores(n: &u64) -> bool {
    *n == 0
}

#[derive(Debug, Serialize)]
pub struct Execution {
    pub outputs: BTreeMap<Location, Bits>,
    pub return_rva: Option<u32>,
    pub frontier: Option<Frontier<Bits>>,
    pub finding: Option<Finding<Bits>>,
    /// Entry RVAs, root first, including the frame where execution stopped.
    pub callee_stack: Vec<u32>,
    pub blocks_executed: u64,
    pub visits: BTreeMap<u32, u64>,
    /// Number of interpreted calls per call instruction RVA.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub calls: BTreeMap<u32, u64>,
    pub loads: u64,
    #[serde(skip_serializing_if = "no_stores")]
    pub stores: u64,
    /// Final byte values and known masks at all addresses touched by stores.
    /// Reports expose these separately only when explicitly requested.
    #[serde(skip)]
    pub written: BTreeMap<u64, Bits>,
    pub steps: u64,
}

/// Evidence for a single pair of successful interpreter runs.
#[derive(Debug, Serialize)]
pub struct Differential {
    pub original_steps: u64,
    pub optimized_steps: u64,
    pub trace_sha256: String,
}

/// Memory operations stay opaque during constant propagation. Only the
/// interpreter has access to the caller's snapshot and the write overlay.
pub(super) fn eval(d: &Definition, slots: &[(Type, Bits)]) -> Bits {
    let ty = d.ty;
    let mask = ty.mask();
    let read = |id: Value| slots[id.0 as usize].1;
    let exact = |bits| Bits::exact(bits, ty);
    let partial = |bits, known| Bits::new(bits, known & mask);
    let width = |id: Value| slots[id.0 as usize].0;
    match d.op {
        Op::MaskedBytes { .. }
        | Op::ScanString { .. }
        | Op::ScanLast { .. }
        | Op::RepeatString { .. } => Bits::default(),
        Op::SimdLane { kind, inputs, high } => match inputs.map(|v| read(v).concrete(Type::I64)) {
            [Some(a), Some(b), Some(c), Some(d)] => exact(kind.eval(high, [a, b, c, d])),
            _ => Bits::default(),
        },
        Op::ScalarFloat { kind, lhs, rhs } => {
            match (
                read(lhs).concrete(width(lhs)),
                read(rhs).concrete(width(rhs)),
            ) {
                (Some(a), Some(b)) => exact(kind.eval(width(rhs), ty, a, b)),
                _ => Bits::default(),
            }
        }
        Op::Divide {
            signed,
            remainder,
            high,
            low,
            divisor,
        } => {
            let [Some(hi), Some(lo), Some(den)] =
                [high, low, divisor].map(|v| read(v).concrete(ty))
            else {
                return Bits::default();
            };
            if den == 0 {
                return Bits::default();
            }
            let n = ty.bits();
            let result = if signed {
                let dividend = (i128::from(ty.extend(hi) as i64) << n) | i128::from(lo);
                let divisor = i128::from(ty.extend(den) as i64);
                // Includes i128::MIN / -1. Check the quotient before computing
                // the remainder, whose projection is undefined on overflow too.
                let Some(q) = dividend.checked_div(divisor) else {
                    return Bits::default();
                };
                let bound = 1i128 << (n - 1);
                if !(-bound..bound).contains(&q) {
                    return Bits::default();
                }
                if remainder {
                    (dividend % divisor) as u64
                } else {
                    q as u64
                }
            } else {
                if hi >= den {
                    return Bits::default();
                }
                let dividend = (u128::from(hi) << n) | u128::from(lo);
                let den = u128::from(den);
                if remainder {
                    (dividend % den) as u64
                } else {
                    (dividend / den) as u64
                }
            };
            exact(result & mask)
        }
        Op::KnownPrefix { source } => {
            let a = read(source);
            partial(a.value, a.known & !a.known.wrapping_add(1))
        }
        Op::ByteSwap { source } => {
            let b = read(source);
            let swap = |x: u64| x.swap_bytes() >> (64 - ty.bits());
            partial(swap(b.value), swap(b.known))
        }
        Op::FlagPreserve {
            input,
            prior,
            saved,
            overflow,
            mask: keep,
            rotate,
            ..
        } => {
            let initial = read(input);
            let a = prior.map(read).unwrap_or_else(|| {
                Bits::new(
                    initial.value & u64::from(keep),
                    initial.known | !u64::from(keep),
                )
            });
            let b = read(saved);
            let of = read(overflow);
            let rot = |x: u64| u64::from((x as u8).rotate_right(u32::from(rotate))) & 0xd5;
            let set = a.value | b.value;
            partial(
                rot(set) | (of.value << 11) | 2,
                rot((a.known & b.known) | set) | (of.known << 11) | 0xf72a,
            )
        }
        Op::Count { kind, source } => {
            use super::Count::*;
            let Some(n) = read(source).concrete(ty) else {
                return Bits::default();
            };
            let width = u32::from(ty.bits());
            let count = match kind {
                TrailingZeros => n.trailing_zeros().min(width),
                LeadingZeros => n.leading_zeros() - (64 - width),
                Ones => n.count_ones(),
            };
            exact(count.into())
        }
        Op::Load { .. }
        | Op::Store { .. }
        | Op::Prefetch { .. }
        | Op::LFence
        | Op::SystemBarrier { .. }
        | Op::ProcessorRead { .. }
        | Op::WriteCr8 { .. }
        | Op::WriteMxcsr { .. }
        | Op::ProcessorWrite { .. }
        | Op::PortIo { .. }
        | Op::ProcessorQuery { .. } => Bits::default(),
        Op::Constant { bits } => exact(bits),
        Op::Undefined => Bits::default(),
        Op::Extract { source, offset } => {
            let n = read(source);
            partial(n.value >> offset, n.known >> offset)
        }
        Op::Insert { base, part, offset } => {
            let clear = !(width(part).mask() << offset);
            let (a, b) = (read(base), read(part));
            partial(
                (a.value & clear) | (b.value << offset),
                (a.known & clear) | (b.known << offset),
            )
        }
        Op::Extend { source, signed } => {
            let n = read(source);
            let from = width(source);
            if signed {
                partial(from.extend(n.value), from.extend(n.known))
            } else {
                partial(n.value, n.known | !from.mask())
            }
        }
        Op::Not { source } => partial(!read(source).value, read(source).known),
        Op::FlagBundle {
            kind,
            lhs,
            rhs,
            first,
            result,
            ..
        } => super::bundle::evaluate(kind, width(result), [lhs, rhs, first, result], read),
        Op::Parity { source } => {
            let n = read(source);
            if n.known & 0xff == 0xff {
                exact(u64::from((n.value as u8).count_ones().is_multiple_of(2)))
            } else {
                Bits::default()
            }
        }
        Op::Select { condition, yes, no } => match read(condition).concrete(Type::I1) {
            Some(0) => read(no),
            Some(_) => read(yes),
            None => read(yes).merge(read(no)),
        },
        Op::Binary { kind, lhs, rhs } => {
            let (a, b) = (read(lhs), read(rhs));
            let both = a.known & b.known;
            let full = width(lhs).mask();
            match kind {
                Binary::Xor | Binary::Sub | Binary::Ult if lhs == rhs => exact(0),
                Binary::Eq if lhs == rhs => exact(1),
                Binary::And => partial(
                    a.value & b.value,
                    both | (a.known & !a.value) | (b.known & !b.value),
                ),
                Binary::Or => partial(a.value | b.value, both | a.value | b.value),
                Binary::Xor => partial(a.value ^ b.value, both),
                Binary::Eq if (a.value ^ b.value) & both != 0 => exact(0),
                Binary::Eq if both == full => exact(1),
                Binary::Ult if a.value | (full & !a.known) < b.value => exact(1),
                Binary::Ult if a.value >= (b.value | (full & !b.known)) => exact(0),
                Binary::Eq | Binary::Ult => Bits::default(),
                Binary::Pext | Binary::Pdep => {
                    if a.concrete(ty) == Some(0) {
                        return exact(0);
                    }
                    let possible = b.value | (full & !b.known);
                    let mut known = if kind == Binary::Pext {
                        u64::MAX.checked_shl(possible.count_ones()).unwrap_or(0)
                    } else {
                        !possible
                    };
                    // Below the first unknown mask bit the rank is exact.
                    // Above it, keep only zeros forced by the mask/size.
                    let mut selected = b.value & !b.known.wrapping_add(1);
                    let mut packed = 1u64;
                    let mut value = 0;
                    while selected != 0 {
                        let bit = selected.isolate_lowest_one();
                        let (src, dst) = if kind == Binary::Pext {
                            (bit, packed)
                        } else {
                            (packed, bit)
                        };
                        if a.known & src != 0 {
                            known |= dst;
                            if a.value & src != 0 {
                                value |= dst;
                            }
                        }
                        selected &= selected - 1;
                        packed <<= 1;
                    }
                    partial(value, known)
                }
                Binary::UMulHigh | Binary::SMulHigh if both != full => Bits::default(),
                Binary::UMulHigh => {
                    let product = u128::from(a.value) * u128::from(b.value);
                    exact((product >> ty.bits()) as u64)
                }
                Binary::SMulHigh => {
                    let signed = |n: u64| i128::from(ty.extend(n) as i64);
                    exact(((signed(a.value) * signed(b.value)) >> ty.bits()) as u64)
                }
                Binary::Shl | Binary::LShr | Binary::AShr => {
                    let Some(count) = b.concrete(ty) else {
                        return Bits::default();
                    };
                    let bits = u64::from(ty.bits());
                    if kind == Binary::AShr {
                        // Replicate the sign's knownness as well as its value.
                        let shift = |n| ((ty.extend(n) as i64) >> count.min(bits - 1)) as u64;
                        partial(shift(a.value), shift(a.known))
                    } else if count >= bits {
                        exact(0)
                    } else if kind == Binary::Shl {
                        partial(a.value << count, (a.known << count) | !(mask << count))
                    } else {
                        partial(a.value >> count, (a.known >> count) | !(mask >> count))
                    }
                }
                Binary::Add | Binary::Sub => {
                    // Carry into bit i is monotone in both low i-bit prefixes.
                    // Borrow reverses the order of the minuend. Where both
                    // operand bits are fixed, agreement at the extremes proves
                    // that bit even if some lower bits are still unknown.
                    let a_max = a.value | (full & !a.known);
                    let b_max = b.value | (full & !b.known);
                    let (lo, hi) = if kind == Binary::Add {
                        (a.value.wrapping_add(b.value), a_max.wrapping_add(b_max))
                    } else {
                        (a.value.wrapping_sub(b_max), a_max.wrapping_sub(b.value))
                    };
                    partial(lo, both & !(lo ^ hi))
                }
                Binary::Mul => {
                    // A lower run of known bits cannot depend on any higher bits.
                    let low = both & !both.wrapping_add(1);
                    partial(a.value.wrapping_mul(b.value), low)
                }
            }
        }
    }
}

/// Optional bounded observation of the original IR in the root frame only.
/// Consumers reject repeated blocks before using this per-definition index.
#[derive(Default)]
pub(super) struct RootTrace {
    pub blocks: Vec<u32>,
    pub values: std::collections::HashMap<Value, Bits>,
    pub stores: Vec<(u32, Value, u64, Type, Bits)>,
    // Opt in for bounded branch replay. A static Value is reused on a back edge.
    pub history: Option<Vec<std::collections::HashMap<Value, Bits>>>,
    /// Set only by the original replay. A differential failure must still fail.
    pub incomplete: Option<(u32, &'static str)>,
}

impl Function {
    /// Execute only verified IR. No PE code runs. Missing input bits remain unknown.
    pub fn run(&self, inputs: &BTreeMap<Location, u64>, limit: u64) -> Result<Execution> {
        self.run_with_memory(inputs, &Snapshot::default(), limit)
    }

    pub fn run_with_memory(
        &self,
        inputs: &BTreeMap<Location, u64>,
        memory: &Snapshot,
        limit: u64,
    ) -> Result<Execution> {
        self.execute(inputs, memory, limit, None, None)
    }

    /// Compare return state (including unknown bits), control flow and ordered
    /// memory effects. Step counts are costs, not part of the program's result.
    pub fn run_checked(
        &self,
        optimized: &Self,
        inputs: &BTreeMap<Location, u64>,
        memory: &Snapshot,
        limit: u64,
    ) -> Result<(Execution, Differential)> {
        self.checked_with_trace(optimized, inputs, memory, limit, None)
    }

    pub(super) fn checked_with_trace(
        &self,
        optimized: &Self,
        inputs: &BTreeMap<Location, u64>,
        memory: &Snapshot,
        limit: u64,
        root: Option<&mut RootTrace>,
    ) -> Result<(Execution, Differential)> {
        let mut original_trace = Sha256::new();
        let mut optimized_trace = Sha256::new();
        let original = self
            .execute(inputs, memory, limit, Some(&mut original_trace), root)
            .context("original IR execution")?;
        let result = optimized
            .execute(inputs, memory, limit, Some(&mut optimized_trace), None)
            .context("optimized IR execution")?;
        ensure!(
            original.return_rva == result.return_rva
                && original.frontier == result.frontier
                && original.finding == result.finding
                && original.callee_stack == result.callee_stack,
            "return, finding or frontier changed, including the active callee stack"
        );
        ensure!(
            original.outputs.keys().eq(result.outputs.keys()),
            "observed locations changed"
        );
        for (loc, bits) in &original.outputs {
            let other = result.outputs[loc];
            ensure!(*bits == other, "{loc} changed from {bits:?} to {other:?}");
        }
        ensure!(
            original.written == result.written,
            "final written bytes or known masks changed"
        );
        let digest = original_trace.finalize();
        ensure!(
            original.visits == result.visits
                && original.calls == result.calls
                && original.loads == result.loads
                && original.stores == result.stores
                && digest == optimized_trace.finalize(),
            "block or memory access trace changed"
        );
        let check = Differential {
            original_steps: original.steps,
            optimized_steps: result.steps,
            trace_sha256: format!("{digest:x}"),
        };
        Ok((result, check))
    }

    fn execute(
        &self,
        inputs: &BTreeMap<Location, u64>,
        memory: &Snapshot,
        limit: u64,
        trace: Option<&mut Sha256>,
        root: Option<&mut RootTrace>,
    ) -> Result<Execution> {
        self.verify()?;
        let mut initial = State::new();
        for (&loc, &n) in inputs {
            ensure!(n <= loc.ty().mask(), "input {loc} exceeds {}", loc.ty());
            initial.insert(loc, Bits::exact(n, loc.ty()));
        }
        let mut runner = Runner {
            memory: Memory::new(memory),
            trace,
            root,
            limit,
            steps: 0,
            loads: 0,
            stores: 0,
            visits: BTreeMap::new(),
            calls: BTreeMap::new(),
            frontier: None,
            finding: None,
            callee_stack: vec![self.range.begin_rva],
        };
        let (outputs, return_rva) = runner.frame(self, &initial)?;
        Ok(Execution {
            outputs,
            return_rva: (runner.frontier.is_none() && runner.finding.is_none())
                .then_some(return_rva),
            finding: runner.finding,
            frontier: runner.frontier,
            callee_stack: runner.callee_stack,
            blocks_executed: runner.visits.values().sum(),
            visits: runner.visits,
            calls: runner.calls,
            loads: runner.loads,
            stores: runner.stores,
            written: runner.memory.written,
            steps: runner.steps,
        })
    }
}

type State = BTreeMap<Location, Bits>;

/// Every frame gets local SSA slots. Guest memory, the work budget and the
/// ordered trace belong to the entire run, including calls inside loops.
struct Runner<'mem, 'trace> {
    root: Option<&'trace mut RootTrace>,
    frontier: Option<Frontier<Bits>>,
    finding: Option<Finding<Bits>>,
    callee_stack: Vec<u32>,
    memory: Memory<'mem>,
    trace: Option<&'trace mut Sha256>,
    limit: u64,
    steps: u64,
    visits: BTreeMap<u32, u64>,
    calls: BTreeMap<u32, u64>,
    loads: u64,
    stores: u64,
}

impl Runner<'_, '_> {
    fn access(&mut self, rva: u32, address: u64, ty: Type, write: Option<Bits>) -> Result<Bits> {
        let (tag, value) = if let Some(bits) = write {
            self.memory.store(address, ty, bits)?;
            self.stores += 1;
            (2, bits)
        } else {
            let bits = self.memory.load(address, ty)?;
            self.loads += 1;
            (1, bits)
        };
        if let Some(h) = self.trace.as_deref_mut() {
            let partial = value.known != ty.mask();
            h.update([if partial { tag + 2 } else { tag }, ty.bits()]);
            h.update(rva.to_le_bytes());
            h.update(address.to_le_bytes());
            h.update(value.value.to_le_bytes());
            if partial {
                h.update(value.known.to_le_bytes());
            }
        }
        Ok(value)
    }

    fn call(
        &mut self,
        rva: u32,
        site: &DirectCall,
        slots: &mut [(Type, Bits)],
    ) -> Result<Option<(State, u32)>> {
        let mut inputs: State = site
            .inputs
            .iter()
            .map(|(&loc, id)| (loc, slots[id.0 as usize].1))
            .collect();
        let rsp = inputs[&Location::Rsp]
            .concrete(Type::I64)
            .context("unknown caller RSP")?;
        let base = inputs[&Location::ImageBase]
            .concrete(Type::I64)
            .context("unknown imagebase for return address")?;
        ensure!(
            site.preferred_base.is_none_or(|b| b == base),
            "absolute call requires the preferred image layout"
        );
        ensure!(rsp.is_multiple_of(16), "unaligned caller RSP {rsp:#x}");
        let entry_rsp = rsp.checked_sub(8).context("CALL stack underflow")?;
        let expected = base
            .checked_add(u64::from(site.continuation.rva))
            .context("return address wraps")?;
        self.memory
            .require_writable(rsp, 32)
            .context("missing Windows x64 shadow space")?;
        self.access(
            rva,
            entry_rsp,
            Type::I64,
            Some(Bits::exact(expected, Type::I64)),
        )?;
        inputs.insert(Location::Rsp, Bits::exact(entry_rsp, Type::I64));
        *self.calls.entry(rva).or_insert(0) += 1;
        self.callee_stack.push(site.target_rva);
        let (mut results, ret) = self.frame(&site.callee, &inputs)?;
        if self.frontier.is_some() || self.finding.is_some() {
            return Ok(Some((results, ret)));
        }
        self.callee_stack.pop();
        // Only an ordinary return to the decoded continuation is modeled.
        if let Some(sp) = results.get_mut(&Location::Rsp) {
            ensure!(
                sp.concrete(Type::I64) == Some(entry_rsp),
                "callee did not restore RSP at {ret:#x}"
            );
            *sp = Bits::exact(rsp, Type::I64);
        }
        let saved = self.access(ret, entry_rsp, Type::I64, None)?;
        ensure!(
            saved.concrete(Type::I64) == Some(expected),
            "unexpected return address at {ret:#x}"
        );
        for (&loc, id) in &site.outputs {
            slots[id.0 as usize] = (loc.ty(), results[&loc]);
        }
        Ok(None)
    }

    fn frame(&mut self, function: &Function, inputs: &State) -> Result<(State, u32)> {
        let mut at = function.range.begin_rva;
        let mut slots = vec![(Type::I1, Bits::default()); function.value_count()];
        for (&loc, &id) in &function.blocks[&at].params {
            slots[id.0 as usize] = (loc.ty(), inputs.get(&loc).copied().unwrap_or_default());
        }
        let mut incoming = Vec::new();
        loop {
            let block = &function.blocks[&at];
            let call_cost = match &block.exit {
                Exit::Call { site } => 2 + site.inputs.len() + site.outputs.len(),
                _ => 0,
            };
            let flag_work = block
                .definitions
                .iter()
                .map(|d| match d.op {
                    Op::FlagBundle { extra_steps, .. } => u64::from(extra_steps),
                    _ => 0,
                })
                .sum::<u64>();
            let cost =
                (1 + block.params.len() + block.definitions.len() + call_cost) as u64 + flag_work;
            if cost > self.limit - self.steps {
                if let Some(trace) = self.root.as_deref_mut() {
                    trace.incomplete = Some((at, "step_limit"));
                }
                return Err(super::BudgetExceeded {
                    resource: "IR step limit",
                    limit: self.limit,
                    location: format!("block {at:#x}"),
                }
                .into());
            }
            self.steps += cost;
            *self.visits.entry(at).or_insert(0) += 1;
            // Fixed-size, tagged records keep the ordered trace bounded in memory.
            if let Some(h) = self.trace.as_deref_mut() {
                h.update([0]);
                h.update(at.to_le_bytes());
            }
            let mut scan_result = None;
            for d in &block.definitions {
                let bits = match d.op {
                    Op::ScanLast { scan } => {
                        let (id, bits) = scan_result.take().context("missing scan result")?;
                        ensure!(id == scan, "mismatched scan projection");
                        bits
                    }
                    Op::ScanString {
                        dst,
                        source,
                        count,
                        backwards,
                        element,
                    } => {
                        let get = |v: Value| slots[v.0 as usize].1;
                        let count = get(count)
                            .concrete(Type::I64)
                            .context("unknown scan count")?;
                        let mut used = 0;
                        let mut last = Bits::exact(0, element);
                        if count != 0 {
                            let mut addr = get(dst)
                                .concrete(Type::I64)
                                .context("unknown scan address")?;
                            let stride = u64::from(element.bits() / 8);
                            let delta = if get(backwards)
                                .concrete(Type::I1)
                                .context("unknown scan direction")?
                                == 0
                            {
                                stride
                            } else {
                                stride.wrapping_neg()
                            };
                            let needle = get(source);
                            // A sentinel count may be all ones. Charge each actual
                            // access individually and stop before the next read.
                            while used < count {
                                if self.steps >= self.limit {
                                    return Err(super::BudgetExceeded {
                                        resource: "IR step limit",
                                        limit: self.limit,
                                        location: format!("REPNE SCAS at {:#x}", d.rva),
                                    }
                                    .into());
                                }
                                self.steps += 1;
                                last = self.access(d.rva, addr, element, None)?;
                                used += 1;
                                if used == count {
                                    break;
                                }
                                if (last.value ^ needle.value) & last.known & needle.known == 0 {
                                    ensure!(
                                        last.known & needle.known == element.mask(),
                                        "unknown scan comparison"
                                    );
                                    break;
                                }
                                addr = addr.wrapping_add(delta);
                            }
                        }
                        scan_result = Some((d.value, last));
                        Bits::exact(used, Type::I64)
                    }
                    Op::MaskedBytes {
                        address,
                        data,
                        fallback,
                        mask,
                        lane,
                        store,
                    } => {
                        let get = |v: Value| slots[v.0 as usize].1;
                        let active = get(mask)
                            .byte(lane)
                            .concrete(Type::I8)
                            .context("unknown vector writemask")?;
                        let mut result = Bits::default();
                        for k in 0..8u8 {
                            let byte = if active & (1 << k) == 0 {
                                get(fallback).byte(k)
                            } else if let Some(base) = address {
                                let at = get(base)
                                    .concrete(Type::I64)
                                    .context("unknown active vector address")?
                                    .checked_add(u64::from(lane * 8 + k))
                                    .context("vector access wraps")?;
                                if self.steps >= self.limit {
                                    return Err(super::BudgetExceeded {
                                        resource: "IR step limit",
                                        limit: self.limit,
                                        location: format!("masked vector at address {at:#x}"),
                                    }
                                    .into());
                                }
                                self.steps += 1;
                                self.access(d.rva, at, Type::I8, store.then(|| get(data).byte(k)))?
                            } else {
                                get(data).byte(k)
                            };
                            result.merge_lane(usize::from(k), byte);
                        }
                        result
                    }
                    Op::RepeatString {
                        dst,
                        source,
                        count,
                        backwards,
                        element,
                        copy,
                    } => {
                        let get = |v: Value| slots[v.0 as usize].1;
                        let n = get(count)
                            .concrete(Type::I64)
                            .context("unknown REP count")?;
                        let cost = n
                            .checked_mul(if copy { 2 } else { 1 })
                            .context("REP step overflow")?;
                        if cost > self.limit - self.steps {
                            return Err(super::BudgetExceeded {
                                resource: "IR step limit",
                                limit: self.limit,
                                location: format!("REP at block {at:#x}"),
                            }
                            .into());
                        }
                        self.steps += cost;
                        if n != 0 {
                            let stride = u64::from(element.bits() / 8);
                            let step = if get(backwards)
                                .concrete(Type::I1)
                                .context("unknown REP direction")?
                                == 0
                            {
                                stride
                            } else {
                                0u64.wrapping_sub(stride)
                            };
                            let mut to = get(dst)
                                .concrete(Type::I64)
                                .context("unknown REP destination")?;
                            let mut from = if copy {
                                get(source)
                                    .concrete(Type::I64)
                                    .context("unknown REP source")?
                            } else {
                                0
                            };
                            for _ in 0..n {
                                let value = if copy {
                                    self.access(d.rva, from, element, None)?
                                } else {
                                    get(source)
                                };
                                self.access(
                                    d.rva,
                                    to,
                                    element,
                                    Some(Bits::new(value.value, value.known & element.mask())),
                                )?;
                                from = from.wrapping_add(step);
                                to = to.wrapping_add(step);
                            }
                        }
                        Bits::default()
                    }
                    Op::Prefetch { address, hint } => {
                        // Compare the requested address even if only some bits are known.
                        // Cache residency is outside the architectural memory snapshot.
                        if let Some(h) = self.trace.as_deref_mut() {
                            let addr = slots[address.0 as usize].1;
                            h.update([7, hint as u8]);
                            h.update(d.rva.to_le_bytes());
                            h.update((addr.value & addr.known).to_le_bytes());
                            h.update(addr.known.to_le_bytes());
                        }
                        Bits::default()
                    }
                    Op::ProcessorRead { source, selector } => {
                        if let Some(h) = self.trace.as_deref_mut() {
                            h.update([11, source as u8]);
                            h.update(d.rva.to_le_bytes());
                            if let Some(id) = selector {
                                let bits = slots[id.0 as usize].1;
                                h.update((bits.value & bits.known).to_le_bytes());
                                h.update(bits.known.to_le_bytes());
                            }
                        }
                        Bits::default()
                    }
                    Op::WriteCr8 { .. } | Op::WriteMxcsr { .. } | Op::ProcessorWrite { .. } => {
                        bail!("external processor state required at {:#x}", d.rva)
                    }
                    Op::PortIo { port, output } => {
                        if let Some(h) = self.trace.as_deref_mut() {
                            h.update([9, d.ty.bits(), u8::from(output.is_some())]);
                            h.update(d.rva.to_le_bytes());
                            for id in [port].into_iter().chain(output) {
                                let bits = slots[id.0 as usize].1;
                                h.update((bits.value & bits.known).to_le_bytes());
                                h.update(bits.known.to_le_bytes());
                            }
                        }
                        Bits::default()
                    }
                    Op::ProcessorQuery {
                        leaf,
                        selector,
                        output,
                    } => {
                        if let Some(h) = self.trace.as_deref_mut() {
                            h.update([8, output, u8::from(leaf.is_some())]);
                            h.update(d.rva.to_le_bytes());
                            for id in leaf.into_iter().chain([selector]) {
                                let bits = slots[id.0 as usize].1;
                                h.update((bits.value & bits.known).to_le_bytes());
                                h.update(bits.known.to_le_bytes());
                            }
                        }
                        Bits::default()
                    }
                    Op::SystemBarrier { kind } => {
                        ensure!(
                            matches!(
                                kind,
                                super::SystemBarrier::StoreFence | super::SystemBarrier::FullFence
                            ),
                            "external processor state required at {:#x}",
                            d.rva
                        );
                        if let Some(h) = self.trace.as_deref_mut() {
                            h.update([10, kind as u8]);
                            h.update(d.rva.to_le_bytes());
                        }
                        Bits::default()
                    }
                    Op::LFence => {
                        if let Some(h) = self.trace.as_deref_mut() {
                            h.update([6]);
                            h.update(d.rva.to_le_bytes());
                        }
                        Bits::default()
                    }
                    Op::Load {
                        address,
                        alignment,
                        range,
                        ..
                    }
                    | Op::Store {
                        address,
                        alignment,
                        range,
                        ..
                    } => {
                        let context = || format!("at {:#x} ({})", d.rva, d.op);
                        let access = if matches!(d.op, Op::Store { .. }) {
                            "unknown store address"
                        } else {
                            "unknown load address"
                        };
                        let address = slots[address.0 as usize]
                            .1
                            .concrete(Type::I64)
                            .context(access)
                            .with_context(context)?;
                        let write = match d.op {
                            Op::Store { source, .. } => Some(slots[source.0 as usize].1),
                            _ => None,
                        };
                        let span = match range {
                            super::RangeTag::VectorStart
                            | super::RangeTag::StreamingVectorStart => 16u8,
                            super::RangeTag::Vector256Start
                            | super::RangeTag::StreamingVector256Start => 32,
                            super::RangeTag::Vector512Start
                            | super::RangeTag::StreamingVector512Start => 64,
                            _ => 0,
                        };
                        if span != 0 {
                            ensure!(
                                address.is_multiple_of(u64::from(alignment)),
                                "unaligned vector access at {:#x}: {address:#x}",
                                d.rva
                            );
                            address
                                .checked_add(u64::from(span - 1))
                                .context("vector access wraps")
                                .with_context(context)?;
                            if write.is_some() {
                                self.memory
                                    .require_writable(address, span)
                                    .with_context(context)?;
                            }
                        }
                        let stream = match range {
                            super::RangeTag::Streaming => Some(0),
                            super::RangeTag::StreamingVectorStart => Some(1),
                            super::RangeTag::StreamingVector256Start => Some(2),
                            super::RangeTag::StreamingVector512Start => Some(4),
                            _ => None,
                        };
                        if let (Some(width), Some(h)) = (stream, self.trace.as_deref_mut()) {
                            h.update([12, width]);
                        }
                        if let super::RangeTag::Atomic(kind) = range
                            && let Some(h) = self.trace.as_deref_mut()
                        {
                            h.update([5, kind as u8]);
                        }
                        let observed = self
                            .access(d.rva, address, d.ty, write)
                            .with_context(context)?;
                        if let Op::Load {
                            forwarded_from: Some(store),
                            ..
                        } = d.op
                        {
                            let saved = slots[store.0 as usize].1;
                            ensure!(
                                observed == saved,
                                "forwarded load disagrees at {:#x}",
                                d.rva
                            );
                            saved
                        } else {
                            observed
                        }
                    }
                    _ => eval(d, &slots),
                };
                slots[d.value.0 as usize] = (d.ty, bits);
            }
            if self.callee_stack.len() == 1
                && let Some(root) = self.root.as_deref_mut()
            {
                root.blocks.push(at);
                if let Some(history) = &mut root.history {
                    history.push(
                        block
                            .params
                            .values()
                            .copied()
                            .chain(block.definitions.iter().map(|d| d.value))
                            .map(|id| (id, slots[id.0 as usize].1))
                            .collect(),
                    );
                }
                for &id in block.params.values() {
                    root.values.insert(id, slots[id.0 as usize].1);
                }
                for d in &block.definitions {
                    let bits = slots[d.value.0 as usize].1;
                    root.values.insert(d.value, bits);
                    if let Op::Store { address, .. } = d.op {
                        root.stores.push((
                            d.rva,
                            d.value,
                            slots[address.0 as usize].1.value,
                            d.ty,
                            bits,
                        ));
                    }
                }
            }
            let target = match &block.exit {
                Exit::Finding { site } => {
                    let read = |v: Value| slots[v.0 as usize].1;
                    let f = &site.finding;
                    self.finding = Some(Finding {
                        site_rva: f.site_rva,
                        kind: f.kind,
                        mnemonic: f.mnemonic,
                        instruction_len: f.instruction_len,
                        vector: f.vector,
                        count: f.count.map(read),
                    });
                    let values = site
                        .inputs
                        .iter()
                        .map(|(&loc, &id)| (loc, read(id)))
                        .collect();
                    return Ok((values, block.exit_rva));
                }
                Exit::UnknownTarget { site } => {
                    let read = |v: Value| slots[v.0 as usize].1;
                    let stop = match site.condition {
                        Some(v) => {
                            read(v).concrete(Type::I1).with_context(|| {
                                format!("unknown condition {v} at branch {:#x}", block.exit_rva)
                            })? != 0
                        }
                        None => true,
                    };
                    if let Some(f) = if stop {
                        Some(&site.frontier)
                    } else {
                        site.otherwise.as_ref()
                    } {
                        let target = match &f.target {
                            TargetExpr::Register { value } => TargetExpr::Register {
                                value: read(*value),
                            },
                            TargetExpr::Memory { address } => TargetExpr::Memory {
                                address: read(*address),
                            },
                            TargetExpr::ImportTarget {
                                address,
                                slot_rva,
                                symbol,
                            } => TargetExpr::ImportTarget {
                                address: read(*address),
                                slot_rva: *slot_rva,
                                symbol: symbol.clone(),
                            },
                            TargetExpr::Rva { rva } => TargetExpr::Rva { rva: *rva },
                            TargetExpr::Absolute { address } => {
                                TargetExpr::Absolute { address: *address }
                            }
                        };
                        self.frontier = Some(Frontier {
                            site_rva: f.site_rva,
                            kind: f.kind,
                            transfer: f.transfer,
                            target,
                            verified: false,
                            continuation_rva: f.continuation_rva,
                        });
                        let values = site
                            .inputs
                            .iter()
                            .map(|(&loc, &id)| (loc, read(id)))
                            .collect();
                        return Ok((values, block.exit_rva));
                    }
                    site.continuation
                        .as_ref()
                        .context("missing branch fallthrough")?
                }
                Exit::Return { outputs } => {
                    let values = outputs
                        .iter()
                        .map(|(&loc, v)| (loc, slots[v.0 as usize].1))
                        .collect();
                    return Ok((values, block.exit_rva));
                }
                Exit::Call { site } => {
                    if let Some(stop) =
                        self.call(block.exit_rva, site, &mut slots)
                            .with_context(|| {
                                format!("call at {:#x} to {:#x}", block.exit_rva, site.target_rva)
                            })?
                    {
                        return Ok(stop);
                    }
                    // A call output belongs to the preceding caller block
                    // and exists only after the checked normal return.
                    if self.callee_stack.len() == 1
                        && let Some(root) = self.root.as_deref_mut()
                    {
                        for &id in site.outputs.values() {
                            let bits = slots[id.0 as usize].1;
                            root.values.insert(id, bits);
                            if let Some(row) = root.history.as_mut().and_then(|h| h.last_mut()) {
                                row.insert(id, bits);
                            }
                        }
                    }
                    &site.continuation
                }
                Exit::DirectJump {
                    target,
                    preferred_base,
                    image_base,
                } => {
                    ensure!(
                        slots[image_base.0 as usize].1.concrete(Type::I64) == Some(*preferred_base),
                        "absolute jump requires the preferred image layout"
                    );
                    target
                }
                Exit::Jump { target } => target,
                Exit::Branch {
                    condition,
                    taken,
                    otherwise,
                } => match slots[condition.0 as usize].1.concrete(Type::I1) {
                    Some(0) => otherwise,
                    Some(_) => taken,
                    None => {
                        if let Some(trace) = self.root.as_deref_mut() {
                            trace.incomplete = Some((block.exit_rva, "unknown_condition"));
                        }
                        bail!(
                            "unknown condition {condition} at branch {:#x}",
                            block.exit_rva
                        )
                    }
                },
            };
            // Read all arguments before overwriting any parameter on a self-edge.
            incoming.clear();
            incoming.extend(target.arguments.values().map(|v| slots[v.0 as usize]));
            at = target.rva;
            for (dst, value) in function.blocks[&at].params.values().zip(incoming.drain(..)) {
                slots[dst.0 as usize] = value;
            }
        }
    }
}
