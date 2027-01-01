//! Typed integer SSA. Block parameters are phi nodes. Every incoming edge
//! supplies their values simultaneously, including edges back to the entry.
/// Internal pattern for a binary operation in (kind, left, right) order.
/// Keep the public named fields and serialized representation unchanged.
macro_rules! binary_op {
    ($kind:pat, $lhs:pat, $rhs:pat) => {
        $crate::ir::Op::Binary {
            kind: $kind,
            lhs: $lhs,
            rhs: $rhs,
        }
    };
}

/// Atomic reads and writes share ordering constraints. Keep fences distinct
/// where a report needs to distinguish why memory tracking stopped.
macro_rules! atomic_access {
    () => {
        $crate::ir::Op::Load {
            range: $crate::ir::RangeTag::Atomic(_),
            ..
        } | $crate::ir::Op::Store {
            range: $crate::ir::RangeTag::Atomic(_),
            ..
        }
    };
}

mod bundle;
pub use bundle::FlagKind;
mod carry;
pub mod characterize;
mod dataflow;
mod eval;
pub mod flow;
mod gadget;
pub mod investigation;
mod lift;
mod memory;
mod optimize;
mod pressure;
mod symbolic;
mod traverse;
mod verify;

use std::collections::BTreeMap;
use std::fmt::{self, Display};

use serde::Serialize;

use crate::cfg::{CodeRange, Origin};
/// Source graphs and single-instruction SSA patterns used by instruction selectors.
pub mod lowering {
    pub use super::bundle::{FlagDemand, flag_plan};
    pub use super::lift::{Pattern, graph_for_lift, pattern, pattern_with_flags};
}

pub use eval::{Bits, Differential, Execution};
pub use gadget::{FlagGadget, flag_gadgets};
pub use lift::{
    ExceptionSsa, LockedOperation, RegionSsa, lift_exception_regions, lift_independent,
    lift_processor_leaf, lift_processor_region, lift_regions, lift_slot_effects, lift_slot_regions,
};
pub use lift::{
    FlagEffect, FlagFlow, FlagOrigin, FlagWrite, LiftOptions, MemoryRoutine, Phase, PointValue,
    StatePoint, lift, lift_at, lift_at_point, lift_at_with_flags, lift_at_with_flags_and_options,
    lift_at_with_options, lift_module, lift_module_with_contracts,
};
pub use memory::{BudgetExceeded, BytePattern, Snapshot};

const MAX_CALL_DEPTH: usize = 4;
const MAX_RECURSION: usize = 8;
pub use optimize::Optimization;
pub use optimize::memory_flow::{
    AliasClass, AliasRange, AliasReport, ByteSources, ReadEvidence, SnapshotRegion,
};
pub use optimize::rewrites::{RewriteSummary, Rule, RuleCounts};
pub use pressure::{BlockPressure, Budget, CallPressure, FramePressure, Peak, PressureSummary};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Type {
    I1,
    I8,
    I16,
    I32,
    I64,
}

impl Type {
    pub fn bits(self) -> u8 {
        match self {
            Self::I1 => 1,
            Self::I8 => 8,
            Self::I16 => 16,
            Self::I32 => 32,
            Self::I64 => 64,
        }
    }

    pub fn mask(self) -> u64 {
        u64::MAX >> (64 - self.bits())
    }

    fn extend(self, n: u64) -> u64 {
        let shift = 64 - self.bits();
        (((n << shift) as i64) >> shift) as u64
    }
}

impl Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "i{}", self.bits())
    }
}

/// The boundary state is x64-specific. Expressions use only bit-vector types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Location {
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsp,
    Rbp,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
    Cf,
    Pf,
    Af,
    Zf,
    Sf,
    Of,
    Df,
    ImageBase,
    FsBase,
    GsBase,
    Mask(u8),
    /// 64-bit lanes, low to high. Lanes 0 and 1 make up XMM.
    Vector {
        reg: u8,
        lane: u8,
    },
}

impl Location {
    pub const GPRS: [Self; 16] = [
        Self::Rax,
        Self::Rcx,
        Self::Rdx,
        Self::Rbx,
        Self::Rsp,
        Self::Rbp,
        Self::Rsi,
        Self::Rdi,
        Self::R8,
        Self::R9,
        Self::R10,
        Self::R11,
        Self::R12,
        Self::R13,
        Self::R14,
        Self::R15,
    ];
    pub const FLAGS: [Self; 7] = [
        Self::Cf,
        Self::Pf,
        Self::Af,
        Self::Zf,
        Self::Sf,
        Self::Of,
        Self::Df,
    ];

    fn all() -> impl Iterator<Item = Self> {
        Self::boundary(false)
    }

    fn boundary(upper: bool) -> impl Iterator<Item = Self> {
        let lanes = if upper { 8 } else { 4 };
        Self::GPRS
            .into_iter()
            .chain(Self::FLAGS)
            .chain([Self::ImageBase, Self::FsBase, Self::GsBase])
            .chain(
                (0..16).flat_map(move |reg| (0..lanes).map(move |lane| Self::Vector { reg, lane })),
            )
    }

    pub fn ty(self) -> Type {
        if Self::FLAGS.contains(&self) {
            Type::I1
        } else {
            Type::I64
        }
    }
}

impl Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Self::Mask(n) = self {
            return write!(f, "k{n}");
        }
        if let Self::Vector { reg, lane } = self {
            return if *lane >= 4 || *reg >= 16 {
                write!(f, "zmm{reg}q{lane}")
            } else {
                write!(f, "ymm{reg}q{lane}")
            };
        }
        f.write_str(&format!("{self:?}").to_ascii_lowercase())
    }
}

impl Serialize for Location {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl std::str::FromStr for Location {
    type Err = String;

    fn from_str(name: &str) -> Result<Self, Self::Err> {
        let lower = name.to_ascii_lowercase();
        if let Some(n) = lower
            .strip_prefix('k')
            .and_then(|s| s.parse::<u8>().ok())
            .filter(|&n| n < 8)
        {
            return Ok(Self::Mask(n));
        }
        if let Some((r, l)) = lower.strip_prefix("zmm").and_then(|s| s.split_once('q'))
            && let (Ok(reg), Ok(lane)) = (r.parse::<u8>(), l.parse::<u8>())
            && reg < 32
            && lane < 8
        {
            return Ok(Self::Vector { reg, lane });
        }
        Self::all()
            .find(|reg| name.eq_ignore_ascii_case(&reg.to_string()))
            .ok_or_else(|| {
                format!("expected a 64-bit GPR, vector lane, base or flag, got {name:?}")
            })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct Value(pub u32);

#[cfg(test)]
include!("../../../tests/unit/ir/ir_support.rs");

impl Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "%{}", self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Binary {
    Add,
    Sub,
    Mul,
    /// Upper half of a double-width unsigned or signed product.
    UMulHigh,
    SMulHigh,
    /// Gather/scatter source bits in increasing mask-bit order.
    Pext,
    Pdep,
    /// Bit-vector shifts saturate at the operand width. The frontend
    /// explicitly masks the count according to the instruction encoding.
    Shl,
    LShr,
    AShr,
    And,
    Or,
    Xor,
    Eq,
    Ult,
}

impl Binary {
    /// Constant result when the operand IDs coincide, even if the
    /// underlying bits are unknown. Rewrites must preserve this evidence.
    fn same_input_result(self) -> Option<u64> {
        match self {
            Self::Xor | Self::Sub | Self::Ult => Some(0),
            Self::Eq => Some(1),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RangeTag {
    ProgramVisible,
    /// Scalar non-temporal store, or a continuation of a streaming vector store.
    Streaming,
    /// Check the complete aligned destination before writing the first lane.
    StreamingVectorStart,
    StreamingVector256Start,
    StreamingVector512Start,
    /// Low 64 bits of a 16-byte access. Check the full span before use.
    VectorStart,
    Vector256Start,
    Vector512Start,
    /// Paired load/store at the same RVA, replayed single-threaded.
    Atomic(Atomic),
}

impl RangeTag {
    /// Complete vector span in bytes and whether this is a streaming access.
    /// Scalars and continuation lanes do not begin a new vector span.
    fn access_shape(self) -> (u8, bool) {
        match self {
            Self::ProgramVisible | Self::Atomic(_) => (0, false),
            Self::Streaming => (0, true),
            Self::VectorStart => (16, false),
            Self::Vector256Start => (32, false),
            Self::Vector512Start => (64, false),
            Self::StreamingVectorStart => (16, true),
            Self::StreamingVector256Start => (32, true),
            Self::StreamingVector512Start => (64, true),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Atomic {
    Xchg,
    Xadd,
    Cmpxchg,
    Add,
    Sub,
    And,
    Or,
    Xor,
    Inc,
    Dec,
    Bts,
    Btr,
    Btc,
}

impl Atomic {
    fn from_mnemonic(name: &str) -> Option<Self> {
        Some(match name {
            "xchg" => Self::Xchg,
            "xadd" => Self::Xadd,
            "cmpxchg" => Self::Cmpxchg,
            "add" => Self::Add,
            "sub" => Self::Sub,
            "and" => Self::And,
            "or" => Self::Or,
            "xor" => Self::Xor,
            "inc" => Self::Inc,
            "dec" => Self::Dec,
            "bts" => Self::Bts,
            "btr" => Self::Btr,
            "btc" => Self::Btc,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Count {
    LeadingZeros,
    TrailingZeros,
    Ones,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
#[repr(u8)]
pub enum PrefetchHint {
    Nta = 0,
    T0 = 1,
    T1 = 2,
    T2 = 3,
    Write = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
#[repr(u8)]
pub enum ProcessorSource {
    Timestamp,
    Counter,
    ModelRegister,
    Mxcsr,
    Cr8,
}

impl ProcessorSource {
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::Timestamp => "rdtsc",
            Self::Counter => "rdpmc",
            Self::ModelRegister => "rdmsr",
            Self::Mxcsr => "stmxcsr",
            Self::Cr8 => "read_cr8",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
#[repr(u8)]
pub enum SystemBarrier {
    StoreFence,
    FullFence,
    Halt,
    DisableInterrupts,
    EnableInterrupts,
}

impl SystemBarrier {
    pub fn mnemonic(self) -> &'static str {
        match self {
            Self::StoreFence => "sfence",
            Self::FullFence => "mfence",
            Self::Halt => "hlt",
            Self::DisableInterrupts => "cli",
            Self::EnableInterrupts => "sti",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Op {
    /// One group of eight byte predicates. Inactive bytes perform no
    /// memory access. The base address is shared by the entire instruction.
    MaskedBytes {
        address: Option<Value>,
        data: Value,
        fallback: Value,
        mask: Value,
        lane: u8,
        store: bool,
    },
    SimdLane {
        kind: SimdLane,
        high: bool,
        inputs: [Value; 4],
    },
    /// Packed ALU status bits in their architectural positions. Other bits
    /// are unknown. The first stage precedes any ADC/SBB carry input.
    FlagBundle {
        kind: FlagKind,
        /// Extra scalar operations charged to the bounded interpreter.
        extra_steps: u8,
        lhs: Value,
        rhs: Value,
        first: Value,
        result: Value,
    },
    /// Legacy scalar SSE lanes, with bit-pattern inputs and output.
    ScalarFloat {
        kind: ScalarFloat,
        lhs: Value,
        rhs: Value,
    },
    /// Ordered REPNE SCAS read. Produces the number of elements
    /// consumed through the first match, or the full count on exhaustion.
    ScanString {
        dst: Value,
        source: Value,
        count: Value,
        backwards: Value,
        element: Type,
    },
    /// Final element of the immediately preceding scan, zero for an
    /// empty scan. This projection never reads memory a second time.
    ScanLast {
        scan: Value,
    },
    /// Ordered REP MOVS/STOS. Source is RSI for a copy or RAX for a fill.
    RepeatString {
        dst: Value,
        source: Value,
        count: Value,
        backwards: Value,
        copy: bool,
        element: Type,
    },
    /// Advisory cache hint. Its effect token keeps the address live without
    /// reading a byte, changing architectural state or imposing a fence.
    Prefetch {
        address: Value,
        hint: PrefetchHint,
    },
    /// Preserve the low continuous run of known bits after modular arithmetic.
    KnownPrefix {
        source: Value,
    },
    ByteSwap {
        source: Value,
    },
    /// Private packed arithmetic-flag slot. The saved byte is an ordinary
    /// ordered load. Physical AH/CX saves and restores remain separate effects.
    FlagPreserve {
        input: Value,
        prior: Option<Value>,
        saved: Value,
        overflow: Value,
        slot: i32,
        save_slot: Option<i32>,
        mask: u8,
        rotate: u8,
    },
    /// One dword projection of a single processor query at this instruction.
    /// CPUID consumes EAX and ECX. XGETBV consumes only ECX. Results are
    /// opaque and ordered even when every output register is dead.
    ProcessorQuery {
        leaf: Option<Value>,
        selector: Value,
        /// Index into Location::GPRS.
        output: u8,
    },
    /// One ordered external sample. MXCSR produces a dword for a store,
    /// CR8 supplies one GPR, and other sources supply both halves of EDX:EAX.
    ProcessorRead {
        source: ProcessorSource,
        selector: Option<Value>,
    },
    /// Ordered external write. Keep all 64 bits, including faulting values.
    WriteCr8 {
        source: Value,
    },
    /// Ordered MXCSR update. Retain reserved bits so hardware can fault.
    WriteMxcsr {
        source: Value,
    },
    ProcessorWrite {
        selector: Value,
        low: Value,
        high: Value,
    },
    /// Ordered interaction with an external device. A read has no known result.
    PortIo {
        port: Value,
        output: Option<Value>,
    },
    /// Execution can continue past HLT only after an external wakeup.
    SystemBarrier {
        kind: SystemBarrier,
    },
    /// Ordered load fence. Its result is an unused effect token.
    LFence,
    /// Double-width dividend. Both projections are unknown on a divide error.
    Divide {
        signed: bool,
        remainder: bool,
        high: Value,
        low: Value,
        divisor: Value,
    },
    Count {
        kind: Count,
        source: Value,
    },
    /// Read the current bytes in program order, including earlier writes.
    Load {
        address: Value,
        alignment: u8,
        range: RangeTag,
        /// A verified dominating store in a different block of this frame.
        /// The actual load still participates in access checks and the trace.
        #[serde(skip_serializing_if = "Option::is_none")]
        forwarded_from: Option<Value>,
    },
    /// Write the source bits in program order and yield the value stored.
    /// Memory effects are ordered by block traversal and definition order.
    Store {
        address: Value,
        source: Value,
        alignment: u8,
        range: RangeTag,
    },
    Constant {
        bits: u64,
    },
    Undefined,
    Extract {
        source: Value,
        offset: u8,
    },
    Insert {
        base: Value,
        part: Value,
        offset: u8,
    },
    Extend {
        source: Value,
        signed: bool,
    },
    Not {
        source: Value,
    },
    /// Even parity of the low byte.
    Parity {
        source: Value,
    },
    Binary {
        kind: Binary,
        lhs: Value,
        rhs: Value,
    },
    Select {
        condition: Value,
        yes: Value,
        no: Value,
    },
}

mod scalar_float;
pub use scalar_float::ScalarFloat;
#[path = "simd.rs"]
mod simd;
pub use simd::SimdLane;

pub(crate) fn string_name(copy: bool, element: Type) -> &'static str {
    match (copy, element) {
        (true, Type::I8) => "movsb",
        (true, Type::I16) => "movsw",
        (true, Type::I32) => "movsd",
        (true, Type::I64) => "movsq",
        (false, Type::I8) => "stosb",
        (false, Type::I16) => "stosw",
        (false, Type::I32) => "stosd",
        (false, Type::I64) => "stosq",
        (_, Type::I1) => "invalid",
    }
}
/// Trace an entire slice through an insert. A slice straddling a
/// boundary depends on both operands and cannot be forwarded as a copy.
fn inserted_slice(
    base: Value,
    part: Value,
    offset: u8,
    ty: Type,
    bits: std::ops::Range<u8>,
) -> Option<(Value, u8)> {
    let end = offset + ty.bits();
    if bits.start >= offset && bits.end <= end {
        Some((part, bits.start - offset))
    } else if bits.end <= offset || bits.start >= end {
        Some((base, bits.start))
    } else {
        None
    }
}

impl Op {
    fn extract(source: Value, offset: u8) -> Self {
        Self::Extract { source, offset }
    }
    fn insert(base: Value, part: Value, offset: u8) -> Self {
        Self::Insert { base, part, offset }
    }
    fn select(condition: Value, yes: Value, no: Value) -> Self {
        Self::Select { condition, yes, no }
    }

    fn binary(kind: Binary, lhs: Value, rhs: Value) -> Self {
        Self::Binary { kind, lhs, rhs }
    }

    /// Give equivalent operand pairs a single key in every value-numbering pass.
    fn order_operands(&mut self) {
        if let binary_op!(
            Binary::Add | Binary::Mul | Binary::And | Binary::Or | Binary::Xor | Binary::Eq,
            lhs,
            rhs
        ) = self
            && *lhs > *rhs
        {
            std::mem::swap(lhs, rhs);
        }
    }

    pub fn is_memory_effect(self) -> bool {
        self.memory_effect().is_some()
    }

    /// Execution obligations do not depend on whether the value is known.
    /// In particular forwarding changes data dependencies, never the read.
    pub fn memory_effect(self) -> Option<MemoryEffect> {
        Some(match self {
            Self::Load {
                alignment, range, ..
            } => MemoryEffect::Read { alignment, range },
            Self::Store {
                alignment, range, ..
            } => MemoryEffect::Write { alignment, range },
            Self::MaskedBytes {
                address: Some(_),
                store,
                lane,
                ..
            } => MemoryEffect::MaskedBytes { store, lane },
            Self::ScanString { element, .. } => MemoryEffect::Scan { element },
            Self::RepeatString { copy, element, .. } => MemoryEffect::Repeat { copy, element },
            Self::Prefetch { hint, .. } => MemoryEffect::Prefetch(hint),
            Self::ProcessorWrite { .. } | Self::WriteCr8 { .. } | Self::WriteMxcsr { .. } => {
                MemoryEffect::ProcessorWrite
            }
            Self::PortIo { output, .. } => MemoryEffect::PortIo {
                write: output.is_some(),
            },
            Self::ProcessorQuery { .. } | Self::ProcessorRead { .. } => {
                MemoryEffect::ProcessorQuery
            }
            Self::SystemBarrier { kind } => MemoryEffect::SystemBarrier(kind),
            Self::LFence => MemoryEffect::Fence,
            _ => return None,
        })
    }
}

/// Static shape of an ordered effect. The original operands remain in SSA.
/// This describes neither its value nor proof of address equivalence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MemoryEffect {
    MaskedBytes {
        store: bool,
        lane: u8,
    },
    Read {
        alignment: u8,
        range: RangeTag,
    },
    Write {
        alignment: u8,
        range: RangeTag,
    },
    Scan {
        element: Type,
    },
    Repeat {
        copy: bool,
        element: Type,
    },
    Prefetch(PrefetchHint),
    ProcessorQuery,
    ProcessorWrite,
    PortIo {
        write: bool,
    },
    SystemBarrier(SystemBarrier),
    Fence,
    /// Full may-read / may-write barrier. The continuation starts a new
    /// memory version even when the external destination has a known RVA.
    OpaqueCall {
        transfer: Transfer,
        target: Option<u32>,
        continuation: Option<u32>,
    },
    Call {
        target: Option<u32>,
        continuation: Option<u32>,
    },
}

impl lowering::Pattern {
    /// For a pure integer operation, propagate uncertainty to just the GPR
    /// outputs whose SSA expressions consume the marked input registers.
    /// Returns (written, dependent). No output is assigned a concrete value.
    pub fn register_dependencies(&self, marked: u16) -> Option<(u16, u16)> {
        if self.address.is_some() || self.predicate.is_some() {
            return None;
        }
        let mut affected = std::collections::BTreeSet::new();
        for (&location, &id) in &self.params {
            if Location::FLAGS.contains(&location) {
                continue;
            }
            let r = Location::GPRS.iter().position(|&x| x == location)?;
            if r == 4 {
                return None;
            }
            if marked & (1 << r) != 0 {
                affected.insert(id);
            }
        }
        for d in &self.definitions {
            if d.op.is_memory_effect() {
                return None;
            }
            let mut op = d.op;
            // An undefined result (e.g. BSR on zero) cannot prove a
            // complete overwrite of the machine register.
            let mut depends = matches!(op, Op::Undefined);
            op.operands(|v| depends |= affected.contains(v));
            if depends {
                affected.insert(d.value);
            }
        }
        let (mut written, mut dependent) = (0, 0);
        for (&loc, &id) in &self.results {
            if Location::FLAGS.contains(&loc) {
                continue;
            }
            let r = Location::GPRS.iter().position(|&x| x == loc)?;
            if r == 4 {
                return None;
            }
            written |= 1 << r;
            if affected.contains(&id) {
                dependent |= 1 << r;
            }
        }
        Some((written, dependent))
    }
}

impl Block {
    /// The exit owns a single effect shared by the memory graph, optimizer
    /// and backend. A known destination alone never implies a known body.
    pub fn call_effect(&self) -> Option<MemoryEffect> {
        match &self.exit {
            Exit::Call { site } => Some(MemoryEffect::Call {
                target: Some(site.target_rva),
                continuation: Some(site.continuation.rva),
            }),
            Exit::UnknownTarget { site } if site.frontier.transfer.is_call() => {
                Some(MemoryEffect::OpaqueCall {
                    transfer: site.frontier.transfer,
                    target: match site.frontier.target {
                        TargetExpr::Rva { rva } => Some(rva),
                        _ => None,
                    },
                    continuation: site.frontier.continuation_rva,
                })
            }
            _ => None,
        }
    }
    pub fn ordered_effects(&self) -> impl Iterator<Item = (u32, Option<Type>, MemoryEffect)> + '_ {
        let call = self.call_effect();
        self.definitions
            .iter()
            .filter_map(|d| Some((d.rva, Some(d.ty), d.op.memory_effect()?)))
            .chain(call.map(|effect| (self.exit_rva, None, effect)))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Definition {
    pub value: Value,
    pub ty: Type,
    pub rva: u32,
    pub op: Op,
}

pub type Bindings = BTreeMap<Location, Value>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Target {
    pub rva: u32,
    pub arguments: Bindings,
}

/// One direct Windows x64 call. The callee owns a separate SSA namespace.
/// Inputs are caller values before CALL. Outputs are fresh caller values
/// after the callee's plain RET, available to the continuation.
#[derive(Clone, Debug, Serialize)]
pub struct DirectCall {
    pub target_rva: u32,
    /// An absolute MOV immediate is interpreted only in the preferred layout.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub preferred_base: Option<u64>,
    pub instruction_len: u8,
    pub inputs: Bindings,
    pub outputs: Bindings,
    pub continuation: Target,
    pub callee: Function,
}

impl DirectCall {
    pub const ABI_INPUTS: [Location; 6] = [
        Location::Rcx,
        Location::Rdx,
        Location::R8,
        Location::R9,
        Location::Rsp,
        Location::ImageBase,
    ];
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FrontierKind {
    IndirectCall,
    IndirectJump,
    InferredEntry,
    CrossRange,
    DepthLimit,
    Gap,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Transfer {
    DirectCall,
    DirectJump,
    IndirectCall,
    IndirectJump,
}

impl Transfer {
    fn is_call(self) -> bool {
        matches!(self, Self::DirectCall | Self::IndirectCall)
    }
}

impl UnknownTarget {
    /// A conditional escape cannot supply an unconditional post-call state.
    fn call_continuation(&self, at: u32) -> Option<&Target> {
        let next = self.continuation.as_ref()?;
        (self.frontier.transfer.is_call()
            && self.condition.is_none()
            && self.otherwise.is_none()
            && at.checked_add(self.instruction_len.into())? == next.rva)
            .then_some(next)
    }
}

/// Memory expressions describe the pointer slot. The slot is never read.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TargetExpr<V> {
    Rva {
        rva: u32,
    },
    Absolute {
        address: u64,
    },
    Register {
        value: V,
    },
    Memory {
        address: V,
    },
    ImportTarget {
        address: V,
        slot_rva: u32,
        symbol: String,
    },
}

impl<V> TargetExpr<V> {
    fn operand(&self) -> Option<&V> {
        match self {
            Self::Register { value } => Some(value),
            Self::Memory { address } | Self::ImportTarget { address, .. } => Some(address),
            _ => None,
        }
    }

    fn operand_mut(&mut self) -> Option<&mut V> {
        match self {
            Self::Register { value } => Some(value),
            Self::Memory { address } | Self::ImportTarget { address, .. } => Some(address),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FindingKind {
    Trap,
    UnsupportedMemoryLoop,
    UnsupportedFloat,
    UnsupportedProcessorState,
}

impl FindingKind {
    fn classify(modifier: Option<&str>, mnemonic: &str) -> Option<Self> {
        match (modifier, mnemonic) {
            (None, "int" | "int3" | "ud1" | "ud2") => Some(Self::Trap),
            (None, "cpuid" | "xgetbv") => Some(Self::UnsupportedProcessorState),
            (
                Some("rep"),
                "stosb" | "stosw" | "stosd" | "stosq" | "movsb" | "movsw" | "movsd" | "movsq",
            ) => Some(Self::UnsupportedMemoryLoop),
            (None, "fld" | "fninit" | "cvtdq2pd" | "subsd" | "divsd" | "mulsd" | "addsd") => {
                Some(Self::UnsupportedFloat)
            }
            _ => None,
        }
    }

    pub fn description(self) -> &'static str {
        match self {
            Self::Trap => "path ends in trap",
            Self::UnsupportedMemoryLoop => "repeated memory operation, unsupported by integer IR",
            Self::UnsupportedFloat => "float, unsupported by integer IR",
            Self::UnsupportedProcessorState => "processor state unavailable to static IR",
        }
    }
}

/// A terminal observation at the instruction boundary, before any effects.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Finding<V> {
    pub site_rva: u32,
    pub kind: FindingKind,
    pub mnemonic: &'static str,
    pub instruction_len: u8,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub vector: Option<u8>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub count: Option<V>,
}

#[derive(Clone, Debug, Serialize)]
pub struct FindingSite {
    #[serde(flatten)]
    pub finding: Finding<Value>,
    pub inputs: Bindings,
}

/// Static SSA operands become known-bit values in the reached state.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Frontier<V> {
    pub site_rva: u32,
    pub kind: FrontierKind,
    pub transfer: Transfer,
    pub target: TargetExpr<V>,
    pub verified: bool,
    pub continuation_rva: Option<u32>,
}

#[derive(Clone, Debug, Serialize)]
pub struct UnknownTarget {
    #[serde(flatten)]
    pub frontier: Frontier<Value>,
    pub instruction_len: u8,
    pub inputs: Bindings,
    /// A conditional transfer stops only when this bit is set.
    pub condition: Option<Value>,
    /// At a range-ending conditional both arms can leave the graph.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub otherwise: Option<Frontier<Value>>,
    /// Sorted unique local successors of a statically checked indirect
    /// dispatch. Evaluation still stops before taking the indirect jump.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub dispatch: Vec<Target>,
    /// Structural successor for a call, or the local arm of a branch.
    pub continuation: Option<Target>,
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Exit {
    Finding {
        site: Box<FindingSite>,
    },
    UnknownTarget {
        site: Box<UnknownTarget>,
    },
    Call {
        site: Box<DirectCall>,
    },
    Jump {
        target: Target,
    },
    /// Local target proven by an unmodified MOV immediate.
    DirectJump {
        target: Target,
        preferred_base: u64,
        image_base: Value,
    },
    Branch {
        condition: Value,
        taken: Target,
        otherwise: Target,
    },
    /// Observable state immediately before the plain return instruction.
    Return {
        outputs: Bindings,
    },
}

#[derive(Clone, Debug, Serialize)]
pub struct Block {
    pub params: Bindings,
    pub definitions: Vec<Definition>,
    pub exit_rva: u32,
    pub exit: Exit,
}

#[derive(Clone, Debug, Serialize)]
pub struct Function {
    pub range: CodeRange,
    pub origin: Origin,
    pub blocks: BTreeMap<u32, Block>,
}

impl Function {
    pub fn visit_findings(&self, visit: &mut impl FnMut(&Finding<Value>)) {
        for block in self.blocks.values() {
            match &block.exit {
                Exit::Finding { site } => visit(&site.finding),
                Exit::Call { site } => site.callee.visit_findings(visit),
                _ => {}
            }
        }
    }

    pub fn finding_counts(&self) -> BTreeMap<FindingKind, usize> {
        let mut counts = BTreeMap::new();
        self.visit_findings(&mut |f| *counts.entry(f.kind).or_default() += 1);
        counts
    }

    pub fn is_partial(&self) -> bool {
        self.blocks.values().any(|block| match &block.exit {
            Exit::Finding { site } => site.finding.kind != FindingKind::Trap,
            Exit::UnknownTarget { .. } => true,
            Exit::Call { site } => site.callee.is_partial(),
            _ => false,
        })
    }

    /// Visit both arms of conditional frontiers and all expanded callees.
    pub fn visit_frontiers(&self, visit: &mut impl FnMut(&Frontier<Value>)) {
        for block in self.blocks.values() {
            match &block.exit {
                Exit::UnknownTarget { site } => {
                    visit(&site.frontier);
                    if let Some(other) = &site.otherwise {
                        visit(other);
                    }
                }
                Exit::Call { site } => site.callee.visit_frontiers(visit),
                _ => {}
            }
        }
    }

    /// Count expanded sites, including each separately lifted callee.
    pub fn frontier_counts(&self) -> BTreeMap<FrontierKind, usize> {
        let mut counts = BTreeMap::new();
        self.visit_frontiers(&mut |f| *counts.entry(f.kind).or_default() += 1);
        counts
    }

    /// Bindings at the first return in block order, if any. Use the individual
    /// block exits when comparing values across multiple returns.
    pub fn return_state(&self) -> Option<&Bindings> {
        self.blocks.values().find_map(|block| match &block.exit {
            Exit::Return { outputs } => Some(outputs),
            _ => None,
        })
    }
}

impl Display for Op {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::MaskedBytes {
                address,
                data,
                fallback,
                mask,
                lane,
                store,
            } => write!(
                f,
                "masked_bytes {address:?} {data} {fallback} {mask} {lane} {store}"
            ),
            Self::SimdLane { kind, high, inputs } => {
                write!(f, "{kind:?}.{} {inputs:?}", if high { "hi" } else { "lo" })
            }
            Self::ScalarFloat { kind, lhs, rhs } => write!(f, "{kind:?} {lhs}, {rhs}"),
            Self::ScanString {
                dst,
                source,
                count,
                backwards,
                element,
            } => write!(
                f,
                "repne scas.{} {dst}, {source}, count={count}, df={backwards}",
                element.bits()
            ),
            Self::ScanLast { scan } => write!(f, "scan_last {scan}"),
            Self::RepeatString {
                dst,
                source,
                count,
                backwards,
                element,
                copy,
            } => write!(
                f,
                "rep {} {dst}, {source}, count={count}, df={backwards}",
                crate::ir::string_name(copy, element)
            ),
            Self::Prefetch { address, hint } => write!(
                f,
                "prefetch{} [{address}]",
                match hint {
                    PrefetchHint::Nta => "nta",
                    PrefetchHint::T0 => "t0",
                    PrefetchHint::T1 => "t1",
                    PrefetchHint::T2 => "t2",
                    PrefetchHint::Write => "w",
                }
            ),
            Self::ProcessorRead { source, selector } => {
                f.write_str(source.mnemonic())?;
                if let Some(v) = selector {
                    write!(f, " {v}")?;
                }
                Ok(())
            }
            Self::WriteCr8 { source } => write!(f, "write_cr8 {source}"),
            Self::WriteMxcsr { source } => write!(f, "write_mxcsr {source}"),
            Self::ProcessorWrite {
                selector,
                low,
                high,
            } => write!(f, "wrmsr {selector}, {high}:{low}"),
            Self::PortIo { port, output } => match output {
                Some(value) => write!(f, "out {port}, {value}"),
                None => write!(f, "in {port}"),
            },
            Self::ProcessorQuery {
                leaf,
                selector,
                output,
            } => match leaf {
                Some(value) => write!(f, "cpuid.{output:?} {value}, {selector}"),
                None => write!(f, "xgetbv.{output:?} {selector}"),
            },
            Self::SystemBarrier { kind } => f.write_str(kind.mnemonic()),
            Self::LFence => f.write_str("lfence"),
            Self::Divide {
                signed,
                remainder,
                high,
                low,
                divisor,
            } => write!(
                f,
                "{}div.{} {high}:{low}, {divisor}",
                if signed { "i" } else { "" },
                if remainder { "rem" } else { "quot" }
            ),
            Self::KnownPrefix { source } => write!(f, "known_prefix {source}"),
            Self::ByteSwap { source } => write!(f, "bswap {source}"),
            Self::FlagPreserve {
                input,
                prior,
                saved,
                overflow,
                slot,
                save_slot,
                mask,
                rotate,
            } => write!(
                f,
                "flag_preserve {input} prior={prior:?} saved={saved} of={overflow} slot={slot:+#x} save={save_slot:?} mask={mask:#x} ror={rotate}"
            ),
            Self::Count { kind, source } => write!(f, "count {kind:?} {source}"),
            Self::Load {
                address,
                alignment,
                range,
                forwarded_from,
            } => {
                write!(f, "load {range:?} [{address}], align {alignment}")?;
                if let Some(store) = forwarded_from {
                    write!(f, " from store {store}")?;
                }
                Ok(())
            }
            Self::Store {
                address,
                source,
                alignment,
                range,
            } => write!(
                f,
                "store {range:?} [{address}], {source}, align {alignment}"
            ),
            Self::Constant { bits } => write!(f, "const {bits:#x}"),
            Self::Undefined => f.write_str("undef"),
            Self::Extract { source, offset } => write!(f, "extract {source}, {offset}"),
            Self::Insert { base, part, offset } => write!(f, "insert {base}, {part}, {offset}"),
            Self::Extend { source, signed } => {
                write!(f, "{} {source}", if signed { "sext" } else { "zext" })
            }
            Self::Not { source } => write!(f, "not {source}"),
            Self::FlagBundle {
                kind,
                lhs,
                rhs,
                first,
                result,
                ..
            } => write!(f, "flags.{kind:?} {lhs}, {rhs}, {first}, {result}"),
            Self::Parity { source } => write!(f, "parity {source}"),
            Self::Binary { kind, lhs, rhs } => write!(
                f,
                "{} {lhs}, {rhs}",
                format!("{kind:?}").to_ascii_lowercase()
            ),
            Self::Select { condition, yes, no } => write!(f, "select {condition}, {yes}, {no}"),
        }
    }
}

fn bindings(b: &Bindings) -> String {
    b.iter()
        .map(|(loc, v)| format!("{loc}={v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

impl Display for Target {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:#x}({})", self.rva, bindings(&self.arguments))
    }
}

impl Display for Function {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (rva, b) in &self.blocks {
            let params = b
                .params
                .iter()
                .map(|(loc, id)| format!("{loc}={id}:{}", loc.ty()))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(f, "\nblock {rva:#x}({params})")?;
            for d in &b.definitions {
                writeln!(f, "  {:#010x}  {}:{} = {}", d.rva, d.value, d.ty, d.op)?;
            }
            write!(f, "  {:#010x}  ", b.exit_rva)?;
            match &b.exit {
                Exit::Finding { site } => {
                    let stop = &site.finding;
                    write!(
                        f,
                        "finding {:?} at {:#x} ({})  {}",
                        stop.kind,
                        stop.site_rva,
                        stop.mnemonic,
                        stop.kind.description()
                    )?;
                    if let Some(count) = stop.count {
                        write!(f, "  RCX={count}")?;
                    }
                    writeln!(f)?;
                }
                Exit::UnknownTarget { site } => {
                    let ftr = &site.frontier;
                    if let Some(v) = site.condition {
                        write!(f, "if {v} ")?;
                    }
                    write!(
                        f,
                        "frontier {:?} {:?} {:?} (unverified)",
                        ftr.kind, ftr.transfer, ftr.target
                    )?;
                    if let Some(other) = &site.otherwise {
                        write!(f, " else {:?} {:?}", other.kind, other.target)?;
                    }
                    if let Some(t) = &site.continuation {
                        write!(f, " continuation {t}")?;
                    }
                    writeln!(f, " inputs {}", bindings(&site.inputs))?;
                }
                Exit::Call { site } => {
                    writeln!(
                        f,
                        "call win64 {:#x}({}) -> ({}) then {}",
                        site.target_rva,
                        bindings(&site.inputs),
                        bindings(&site.outputs),
                        site.continuation
                    )?;
                }
                Exit::Jump { target } => writeln!(f, "jump {target}")?,
                Exit::DirectJump {
                    target,
                    preferred_base,
                    ..
                } => writeln!(f, "direct jump {target} at imagebase {preferred_base:#x}")?,
                Exit::Branch {
                    condition,
                    taken,
                    otherwise,
                } => writeln!(f, "branch {condition}, {taken}, {otherwise}")?,
                Exit::Return { outputs } => writeln!(f, "return {}", bindings(outputs))?,
            }
        }
        for block in self.blocks.values() {
            if let Exit::Call { site } = &block.exit {
                writeln!(
                    f,
                    "\ncallee {:#x} from {:#x} {{",
                    site.target_rva, block.exit_rva
                )?;
                for line in site.callee.to_string().lines() {
                    writeln!(f, "  {line}")?;
                }
                writeln!(f, "}}")?;
            }
        }
        Ok(())
    }
}
