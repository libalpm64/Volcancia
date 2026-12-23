//! Bounded disjunctive must-write analysis, tried only after both cheaper
//! slot checks fail. A state is an overapproximation of one or more paths.
//! When the per-block limit is reached we intersect, never drop a path.
use super::*;
#[path = "paths_demand.rs"]
mod demand;
#[path = "paths_reviewed.rs"]
mod reviewed;
pub use demand::Demand;
pub use reviewed::WriteReview;
pub(in crate::framed) use reviewed::{Evidence, review};
#[path = "paths_callbacks.rs"]
mod callbacks;
pub use callbacks::{CallbackContract, CallbackWhen};
#[path = "paths_origins.rs"]
mod origins;
#[path = "paths_recursive.rs"]
mod recursive;
#[path = "paths_relations.rs"]
mod relations;
use relations::Copies;
#[path = "paths_sources.rs"]
mod sources;
use origins::Origins;
use sources::ImportOutput;

#[derive(Clone, Copy)]
enum Mode<'a> {
    Basic,
    Outputs,
    Origins,
    /// Reserve analysis capacity for helpers that receive a local address.
    Focused,
    /// Demand a concrete frame offset even through nested calls. Merge
    /// equivalent initialized-byte sets before exhausting the path budget.
    Projected,
    Sources,
    Conditional(&'a [CallbackContract]),
    Effects(&'a [CallbackContract]),
    Partitioned(Evidence<'a>),
    Directed(Evidence<'a>, &'a Demand),
    Relational(Evidence<'a>),
    Local(&'a Bodies<'a>),
}
type Bodies<'a> = BTreeMap<u32, &'a [cfg::Located]>;
use Operand::*;
use std::collections::BTreeMap;

#[derive(Default, Debug, Serialize)]
pub struct ReadProof {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub demand: Option<Demand>,
    /// (read RVA, demanded byte, writer RVA) seen on at least one retry path.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub demand_writes: BTreeSet<(u32, i32, u32)>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub reviewed_calls: BTreeSet<(u32, u32)>,
    pub original_site: u32,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub opaque_tail_returns: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub recursive_outputs: BTreeSet<(u32, u8)>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub nonnull_stack_arguments: BTreeSet<(u32, u8)>,
    /// Declarations encountered and their concrete byte counts.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub callback_outputs: BTreeSet<(CallbackContract, u16)>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub opaque_helpers: BTreeSet<(u32, String)>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub import_outputs: BTreeSet<ImportOutput>,
    /// Helper RVA, unconditional store RVA, one-based output argument,
    /// displacement and byte count. No claim about the value at return.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub entry_writes: BTreeSet<(u32, u32, u8, i32, u16)>,
    /// (call site, one-based argument, entry-RSP offset). A binding
    /// records an address, never evidence of initialization by itself.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub stack_bindings: BTreeSet<(u32, u8, i32)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub strategy: Option<&'static str>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub frame_probes: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub helper_dispatches: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub opaque_cpu_results: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub preserved_slots: BTreeSet<(u32, i32)>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub disjoint_stores: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub private_arguments: BTreeSet<u32>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub generic_helpers: BTreeSet<u32>,
    /// Direct call output ranges on individual return cases, before joins.
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub outputs: BTreeSet<OutputRange>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub terminating_calls: BTreeMap<u32, u32>,
    /// Entry-RSP offsets at the original site. Missing is the union over
    /// states, so complementary partial writes cannot become a proof.
    pub required: BTreeSet<i32>,
    pub seen_defined: BTreeSet<i32>,
    pub missing: BTreeSet<i32>,
    pub complete: bool,
    pub checked: BTreeSet<u32>,
    pub unresolved: BTreeSet<u32>,
    pub skipped: BTreeSet<u32>,
    pub branches: BTreeSet<u32>,
    pub back_edges: BTreeSet<u32>,
    pub writes: BTreeSet<u32>,
    pub callees: BTreeSet<u32>,
    pub max_depth: usize,
    pub merged: usize,
    pub visits: usize,
    pub stop: Option<String>,
}

#[derive(Debug, Serialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct OutputRange {
    site: u32,
    target: u32,
    result: Option<u64>,
    nonzero_eax: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    zero_eax: Option<bool>,
    argument: u8,
    start: i32,
    end: i32,
}

#[derive(Debug)]
pub struct Unproved {
    pub site: u32,
    pub report: Option<Box<ReadProof>>,
}
impl std::fmt::Display for Unproved {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "stack read before definition at {:#x}", self.site)
    }
}
impl std::error::Error for Unproved {}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Place {
    Register(u8),
    Slot(i32),
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Predicate {
    place: Place,
    width: u16,
    rhs: u64,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Condition {
    Compare(u16, u64, u64),
    Equal(bool),
    Unknown(Predicate),
}

#[derive(Clone, PartialEq, Eq)]
struct Path {
    copies: Option<Copies>,
    pending_flags: Option<Condition>,
    precise: bool,
    effects: bool,
    nonnull: [bool; 16],
    refine: bool,
    origins: Option<Origins>,
    // True until a frame address can have escaped on this path.
    hidden: bool,
    data: State,
    defined: BTreeSet<i32>,
    facts: BTreeMap<Predicate, bool>,
}
impl Path {
    fn meet(&mut self, other: &Self) {
        if let (Some(left), Some(right)) = (&mut self.origins, other.origins) {
            left.meet(right)
        }
        if self.pending_flags != other.pending_flags {
            self.pending_flags = None;
        }
        self.hidden &= other.hidden;
        if let (Some(a), Some(b)) = (&mut self.copies, &other.copies) {
            a.meet(b);
        } else {
            self.copies = None;
        }
        if other.origins.is_none() {
            self.origins = None;
        }
        self.data.meet(&other.data);
        self.defined.retain(|k| other.defined.contains(k));
        self.facts
            .retain(|key, val| other.facts.get(key) == Some(val));
    }

    fn return_class(&self) -> Option<bool> {
        self.data
            .status
            .constant(0)
            .map(|v| v as u32 != 0)
            .or_else(|| self.nonzero(Place::Register(0), 32).then_some(true))
    }

    fn operand(&self, op: Operand) -> Option<u64> {
        self.data
            .status
            .number(op, self.data.address(op))
            .or_else(|| {
                let place = self.place(op)?;
                let width = conditions::operand_bits(op)?;
                self.facts.iter().find_map(|(p, &equal)| {
                    (equal && p.place == place && p.width >= width)
                        .then_some(p.rhs & (u64::MAX >> (64 - width)))
                })
            })
    }

    fn nonzero(&self, place: Place, width: u16) -> bool {
        self.refine
            && self
                .facts
                .iter()
                .any(|(p, &equal)| !equal && p.place == place && p.width <= width && p.rhs == 0)
    }

    fn copy_nonzero(&self, i: &Decoded) -> Option<Predicate> {
        if !self.refine || !matches!(i.mnemonic, "mov" | "movzx" | "movsx" | "movsxd") {
            return None;
        }
        let &[dst, src] = i.operands.as_slice() else {
            return None;
        };
        let width = conditions::operand_bits(src)?.min(conditions::operand_bits(dst)?);
        self.nonzero(self.place(src)?, width).then_some(Predicate {
            place: self.place(dst)?,
            width,
            rhs: 0,
        })
    }

    fn compare(&self, i: &Decoded) -> Option<Condition> {
        let [lhs, rhs] = i.operands.as_slice() else {
            return None;
        };
        let width = match *lhs {
            Register { bits, .. } | Memory { bits, .. } if matches!(bits, 8 | 16 | 32 | 64) => bits,
            _ => return None,
        };
        let right = match i.mnemonic {
            "cmp" => self.operand(*rhs)?,
            "test" if lhs == rhs => 0,
            "test" => {
                return Some(Condition::Compare(
                    width,
                    self.operand(*lhs)? & self.operand(*rhs)?,
                    0,
                ));
            }
            _ => return None,
        };
        if let Some(x) = self.operand(*lhs) {
            return Some(Condition::Compare(width, x, right));
        }
        if width == 64
            && right == 0
            && let Some((arg, 0)) = self.data.pointer(*lhs)
            && self.nonnull.get(arg as usize) == Some(&true)
        {
            return Some(Condition::Equal(false));
        }
        let place = self.place(*lhs)?;
        if right == 0 && self.nonzero(place, width) {
            return Some(Condition::Equal(false));
        }
        let key = Predicate {
            place,
            width,
            rhs: right & (u64::MAX >> (64 - width)),
        };
        Some(
            self.facts
                .get(&key)
                .map_or(Condition::Unknown(key), |x| Condition::Equal(*x)),
        )
    }

    fn place(&self, op: Operand) -> Option<Place> {
        Some(match op {
            Register { name, bits } => {
                let (r, offset) = integer_view(name, bits)?;
                if offset != 0 {
                    return None;
                }
                Place::Register(r as u8)
            }
            Memory { .. } => {
                let (STACK, at) = self.data.address(op)? else {
                    return None;
                };
                Place::Slot(at)
            }
            _ => return None,
        })
    }

    fn feasible(&mut self, c: Option<Condition>, op: &str, taken: bool) -> bool {
        match c {
            Some(Condition::Compare(bits, a, b)) => {
                Status::compare(op, bits, a, b).is_none_or(|v| v == taken)
            }
            Some(cond) if matches!(op, "je" | "jne") => {
                let equal = taken == (op == "je");
                match cond {
                    Condition::Equal(value) => equal == value,
                    Condition::Unknown(key) => {
                        self.assume(key, equal);
                        true
                    }
                    _ => true,
                }
            }
            _ => true,
        }
    }

    fn evaluate(&self, i: &Decoded) -> Option<u64> {
        let (dst, src) = i.operands.split_first()?;
        if let [source] = src {
            match i.mnemonic {
                "mov" | "movzx" => return self.operand(*source),
                "movsx" | "movsxd" => {
                    let shift = 64 - conditions::operand_bits(*source)?;
                    return Some((((self.operand(*source)? << shift) as i64) >> shift) as u64);
                }
                _ => {}
            }
        }
        if self.precise {
            let bits = conditions::operand_bits(*dst)?;
            if !matches!(bits, 8 | 16 | 32 | 64) {
                return None;
            }
            let mask = u64::MAX >> (64 - bits);
            if let [arg] = src {
                let rhs = self.operand(*arg)?;
                if i.mnemonic == "and" && rhs & mask == 0 {
                    return Some(0);
                }
                if i.mnemonic == "or" && rhs & mask == mask {
                    return Some(mask);
                }
                if matches!(i.mnemonic, "shl" | "shr" | "sar" | "imul") {
                    let a = self.operand(*dst)? & mask;
                    let n = rhs & if bits == 64 { 63 } else { 31 };
                    return Some(
                        match i.mnemonic {
                            "shl" => a << n,
                            "shr" => a >> n,
                            "sar" => ((((a << (64 - bits)) as i64) >> (64 - bits)) >> n) as u64,
                            _ => a.wrapping_mul(rhs),
                        } & mask,
                    );
                }
            }
            if let [a, b] = src
                && i.mnemonic == "imul"
            {
                return Some(self.operand(*a)?.wrapping_mul(self.operand(*b)?) & mask);
            }
        }
        let a = self.operand(*dst)?;
        let b = match src {
            [op] => self.operand(*op)?,
            [] => 1,
            _ => return None,
        };
        Some(match i.mnemonic {
            "inc" | "add" => a.wrapping_add(b),
            "dec" | "sub" => a.wrapping_sub(b),
            "and" => a & b,
            "or" => a | b,
            "xor" => a ^ b,
            _ => return None,
        })
    }

    // Fold a proven index before resolving a frame-relative array element.
    fn indexed(&self, i: &Decoded) -> Option<Decoded> {
        for (n, &operand) in i.operands.iter().enumerate() {
            if let Memory {
                index: Some(index),
                address_bits: 64,
                scale,
                displacement,
                ..
            } = operand
            {
                let (r, _) = integer_view(index, 64)?;
                let offset = self
                    .data
                    .status
                    .constant(r)?
                    .wrapping_mul(u64::from(scale))
                    .wrapping_add_signed(i64::from(displacement));
                let mut concrete = i.clone();
                if let Memory {
                    index,
                    scale,
                    displacement,
                    ..
                } = &mut concrete.operands[n]
                {
                    *index = None;
                    *scale = 1;
                    *displacement = i32::try_from(offset as i64).ok()?;
                }
                return Some(concrete);
            }
        }
        None
    }

    fn step(
        &mut self,
        frame: &Frame,
        i: &Decoded,
        local: &mut BTreeSet<i32>,
        private_homes: bool,
        inputs: &Inputs,
        evidence: (&mut BTreeSet<u32>, u32),
    ) -> Result<Option<Condition>> {
        let indexed = self.indexed(i);
        let i = indexed.as_ref().unwrap_or(i);
        let external = self
            .origins
            .as_mut()
            .is_some_and(|p| p.step(frame, i, &self.data));
        let op = i.mnemonic;
        let c = self.compare(i);
        let copied = self.copy_nonzero(i);
        let computed = self.evaluate(i);
        let addr = |n| i.operands.get(n).and_then(|&op| self.data.address(op));
        let (dst, src) = (addr(0), addr(1));
        if !matches!(op, "cmp" | "test" | "bt" | "nop" | "endbr64") && !i.is_prefetch() {
            if i.modifier == Some("rep")
                || matches!(
                    op,
                    "mul"
                        | "div"
                        | "idiv"
                        | "cwd"
                        | "cdq"
                        | "cqo"
                        | "cbw"
                        | "cwde"
                        | "cdqe"
                )
                // Two- and three-operand IMUL have an explicit register
                // destination. Only the unary form destroys RDX:RAX.
                || (op=="imul" && (!self.effects || i.operands.len()==1))
            {
                self.facts.clear();
            } else if let Some(first) = i.operands.first() {
                match *first {
                    Register { .. } => {
                        if let Some(r) = reg_num(*first) {
                            self.facts.retain(|k, _| k.place != Place::Register(r));
                        }
                    }
                    Memory { bits, .. } => {
                        self.facts.retain(|k, _| match (k.place, dst) {
                            (Place::Register(_), _) => true,
                            (Place::Slot(at), Some((STACK, base))) => {
                                at.saturating_add(i32::from(k.width / 8)) <= base
                                    || at >= base.saturating_add(i32::from(bits / 8))
                            }
                            _ => false,
                        });
                    }
                    _ => {}
                }
            }
        }
        // A store through an incoming pointer cannot name an unexposed
        // frame owned by this activation. Never apply this to unknown
        // indexed frame accesses or to pointers derived from this frame.
        let mut protected = BTreeMap::new();
        if let Some(Memory { bits, .. }) = i.operands.first()
            && !matches!(op, "cmp" | "test" | "bt" | "nop")
            && !i.is_prefetch()
        {
            let translated = dst.and_then(|(base, delta)| {
                if base == STACK {
                    Some(delta)
                } else {
                    inputs.stack[base as usize]?.checked_add(delta)
                }
            });
            if let Some(at) = translated {
                let end = at
                    .checked_add(i32::from(*bits / 8))
                    .context("write wraps")?;
                for (&k, &v) in &self.data.saved {
                    if k >= end || k.saturating_add(8) <= at {
                        protected.insert(k, v);
                    }
                }
            } else if (external && !matches!(dst, Some((STACK, _))))
                || (private_homes && dst.is_some_and(|(arg, _)| arg != STACK))
            {
                protected.extend(self.data.saved.iter().filter(|(k, _)| {
                    **k >= -frame.size() && (**k <= -8 || (private_homes && **k <= 32))
                }));
            }
        }
        if external && dst.is_none() && !protected.is_empty() {
            evidence.0.insert(evidence.1);
        }
        let prior = if let (Some((base, delta)), Some(Memory { bits, .. })) =
            (dst, i.operands.first())
            && base != STACK
            && i.modifier.is_none()
            && let Some(at) = inputs.stack[base as usize].and_then(|k| k.checked_add(delta))
        {
            Some((self.data.status.clone(), at, i32::from(*bits / 8)))
        } else {
            None
        };
        self.data.status.transfer(i, dst, src, computed);
        if let Some((old, at, size)) = prior {
            self.data.status.restore_disjoint(&old, at, size);
        }
        self.data.step(frame, i, local)?;
        self.data.saved.extend(protected);
        if let Some(key) = copied
            && self.facts.len() < 16
        {
            self.facts.insert(key, false);
        }
        if let Some(value) = computed
            && let Some(Register { bits, .. } | Memory { bits, .. }) = i.operands.first()
            && matches!(op, "dec" | "inc" | "sub" | "add" | "and" | "or" | "xor")
        {
            return Ok(Some(Condition::Equal(
                value & (u64::MAX >> (64 - bits)) == 0,
            )));
        }
        Ok(c)
    }
}

#[derive(Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Inputs {
    values: [Option<u64>; 4],
    nonnull: [bool; 16],
    // Exact offsets relative to the callee's entry RSP for caller-owned
    // output pointers. Also part of the summary cache key.
    stack: [Option<i32>; 16],
    // Contiguous bytes remaining before the owning frame's saved registers.
    available: [Option<i32>; 16],
    private_argument: Option<i32>,
}
impl Path {
    fn inputs(&self, frame: &Frame, parent: Option<&Inputs>) -> Inputs {
        Inputs {
            available: [None; 16],
            private_argument: self.origins.and_then(|p| p.outgoing(frame)),
            stack: if let Some(parent) = parent {
                self.data.bindings(frame).map(|ptr| {
                    let (arg, off) = ptr?;
                    let at = if arg == STACK {
                        off
                    } else {
                        parent.stack[arg as usize]?.checked_add(off)?
                    };
                    at.checked_add(frame.size())?.checked_add(8)
                })
            } else {
                [None; 16]
            },
            values: ARG.map(|r| self.data.status.constant(r)),
            nonnull: std::array::from_fn(|i| match ARG.get(i).and_then(|&r| self.data.regs[r]) {
                Some((STACK, n)) => (-frame.size()..0).contains(&n) || (8..40).contains(&n),
                Some((arg, 0)) => self.nonnull.get(arg as usize) == Some(&true),
                _ => false,
            }),
        }
    }
}
const LIMIT: usize = 16;
struct Solver<'a, 'image> {
    bodies: Option<&'a Bodies<'a>>,
    image: &'a Analyzer<'image>,
    report: &'a mut ReadProof,
    refine: bool,
    origins: bool,
    focused: bool,
    projected: bool,
    sources: bool,
    conditional: bool,
    effects: bool,
    reviewing: bool,
    relational: bool,
    focus: Option<&'a Demand>,
    targeted: bool,
    probe: Option<(u32, &'a CallbackContract)>,
    verified: Option<&'a BTreeMap<u32, WriteReview>>,
    partitioned: bool,
    recursive: BTreeMap<u32, Option<Bytes>>,
    callbacks: &'a [CallbackContract],
    cache: BTreeMap<(u32, Inputs), Summary>,
    terminating: BTreeMap<u32, Option<u32>>,
    active: BTreeSet<u32>,
    budget: usize,
}

impl Solver<'_, '_> {
    fn record_writers(&mut self, block: u32, pc: u32, local: &BTreeSet<i32>) {
        if self.active.len() != 1 || local.is_empty() {
            return;
        }
        let Some(needs) = self.focus.and_then(|d| d.blocks.get(&block)) else {
            return;
        };
        for n in local {
            if let Some(reads) = needs.get(n) {
                for read in reads {
                    if self.report.demand_writes.len() >= 32768 {
                        return;
                    }
                    self.report.demand_writes.insert((*read, *n, pc));
                }
            }
        }
    }

    // A fixed image location cannot alias the current stack. Reject
    // register-indexed, segmented, wrapping and out-of-image accesses.
    fn image_store(&self, item: &cfg::Located) -> bool {
        let i = &item.instruction;
        let Some(base_mem!("rip", displacement, bits)) = i.operands.first() else {
            return false;
        };
        *bits != 0
            && !matches!(i.mnemonic, "cmp" | "test" | "bt" | "nop")
            && !i.is_prefetch()
            && item
                .rva
                .checked_add(u32::from(i.len))
                .and_then(|pc| pc.checked_add_signed(*displacement))
                .and_then(|start| start.checked_add(u32::from(*bits / 8)))
                .is_some_and(|end| end <= self.image.map().headers.image_size)
    }

    fn summary(&mut self, target: u32, inputs: Inputs) -> Summary {
        if let Some(c) = self.cache.get(&(target, inputs)) {
            return c.clone();
        }
        // Counted loops may supply a different argument context on
        // every trip. Re-analyse a hot target with unconstrained inputs
        // rather than recycling a specialized write set for another call.
        if self.origins
            && inputs != Inputs::default()
            && self
                .cache
                .keys()
                .filter(|(pc, _)| *pc == target)
                .take(8)
                .count()
                == 8
        {
            self.report.generic_helpers.insert(target);
            return self.summary(target, Inputs::default());
        }
        if self.active.len() >= if self.partitioned { 8 } else { 5 }
            || self.cache.len() >= 64
            || self.budget < 128
            || !self.active.insert(target)
        {
            return Summary::default();
        }
        let result = (|| -> Result<Summary> {
            let g = self.image.at(target)?;
            let g = if self.focused && !g.unvisited.is_empty() {
                let expanded = arguments::switches::extend(self.image, g);
                if expanded.blocks.iter().any(|b| {
                    b.edges.first().is_some_and(|e| {
                        e.resolution == Resolution::Block && e.kind == EdgeKind::Jump
                    }) && b
                        .instructions
                        .last()
                        .is_some_and(|l| l.instruction.direct_target().is_none())
                }) {
                    self.report.helper_dispatches.insert(target);
                }
                expanded
            } else {
                g
            };
            ensure!(
                g.origin == cfg::Origin::Runtime
                    && g.range.begin_rva == target
                    && g.issues.is_empty()
                    && g.exception.is_none(),
                "unverified target"
            );
            let u = self
                .image
                .map()
                .lookup(target)
                .and_then(|f| f.unwind.as_ref())
                .context("missing unwind")?;
            let probe = self
                .focused
                .then(|| arguments::probe_size(self.image, &g).ok())
                .flatten();
            let frame = Frame::decode_frame(
                g.instructions().map(|i| &i.instruction),
                u.codes.len(),
                probe,
            )?;
            frame.check_unwind(u)?;
            // Reserve capacity for siblings and the calling function.
            let reserve = self
                .budget
                .saturating_sub(if self.targeted {
                    180000
                } else if self.partitioned {
                    82000
                } else if self.focused {
                    32000
                } else {
                    12000
                })
                .max(self.budget / 3);
            self.budget -= reserve;
            let result = self.run(&g, &frame, inputs, None);
            self.budget += reserve;
            if self.sources
                && probe.is_none()
                && let Err(e) = &result
                && let Some(prefix) = self.report.entry_stores(&g, &frame, inputs)
            {
                self.report.opaque_helpers.insert((target, e.to_string()));
                return Ok(prefix);
            }
            result
        })()
        .unwrap_or_else(|e| {
            if self.sources && self.report.opaque_helpers.len() < 128 {
                self.report.opaque_helpers.insert((target, e.to_string()));
            }
            Summary::default()
        });
        self.active.remove(&target);
        self.cache.insert((target, inputs), result.clone());
        result
    }

    // A helper is terminal only if all paths lead to the same declared
    // CRT exit thunk. Ignore padding after that call. Refuse unknown
    // successors, cycles, exception regions, and paths returning normally.
    fn terminating_helper(&self, target: u32) -> Option<u32> {
        let g = self.image.at(target).ok()?;
        if g.origin != cfg::Origin::Runtime
            || g.range.begin_rva != target
            || g.exception.is_some()
            || !g.issues.is_empty()
            || g.blocks.len() > 32
        {
            return None;
        }
        let mut todo = vec![target];
        let mut visited = BTreeSet::new();
        let mut terminal = None;
        while let Some(at) = todo.pop() {
            if !visited.insert(at) {
                continue;
            }
            let b = g.blocks.iter().find(|b| b.begin_rva == at)?;
            let last = &b.instructions.last()?.instruction;
            if last.flow == Flow::Call
                && last.modifier.is_none()
                && let Some(pc) = last.direct_target().and_then(|x| u32::try_from(x).ok())
                && let Some((_, s)) = library::import_slot(self.image, pc)
                && let Some((dll, "exit")) = s.split_once('!')
                && matches!(
                    dll.to_ascii_lowercase().as_str(),
                    "ucrtbase.dll" | "msvcrt.dll" | "api-ms-win-crt-runtime-l1-1-0.dll"
                )
            {
                if terminal.is_some_and(|old| old != pc) {
                    return None;
                }
                terminal = Some(pc);
                continue;
            }
            let mut edges = 0;
            for e in b.edges.iter().filter(|e| e.kind != EdgeKind::Call) {
                let dest = u32::try_from(e.target_rva?).ok()?;
                if e.resolution != Resolution::Block || dest <= at {
                    return None;
                }
                todo.push(dest);
                edges += 1;
            }
            if edges == 0 || (last.flow == Flow::Conditional && edges != 2) {
                return None;
            }
        }
        terminal
    }

    fn call(
        &mut self,
        frame: &Frame,
        path: Path,
        block: &cfg::Block,
        private_homes: bool,
        parent: &Inputs,
        footprint: &mut Summary,
    ) -> Result<Vec<Path>> {
        ensure!(
            frame.size() % 16 == 8 && frame.usable() >= 32,
            "invalid call frame"
        );
        let item = block.instructions.last().context("missing call")?;
        let target = item
            .instruction
            .direct_target()
            .and_then(|x| u32::try_from(x).ok());
        if self.refine
            && (self.active.len() == 1 || self.partitioned)
            && let Some(pc) = target
        {
            if !self.terminating.contains_key(&pc) && self.terminating.len() < 64 {
                self.terminating.insert(pc, self.terminating_helper(pc));
            }
            if let Some(&Some(thunk)) = self.terminating.get(&pc) {
                self.report.terminating_calls.insert(item.rva, thunk);
                return Ok(vec![]);
            }
        }
        let args = path.data.bindings(frame);
        let mut inputs = path.inputs(frame, self.refine.then_some(parent));
        if self.sources {
            inputs.available = args.map(|ptr| {
                let (base, offset) = ptr?;
                if base == STACK {
                    if offset < 32 - frame.size() {
                        return None;
                    }
                    frame.private_end().checked_sub(offset).filter(|n| *n > 0)
                } else {
                    // Do not infer additional space by walking back before
                    // the start of a forwarded buffer.
                    if offset < 0 {
                        return None;
                    }
                    parent.available[base as usize]?
                        .checked_sub(offset)
                        .filter(|n| *n > 0)
                }
            });
        }
        if self.effects {
            for n in 4..16 {
                if inputs.stack[n].is_some() && inputs.available[n].is_some() {
                    inputs.nonnull[n] = true;
                    self.report
                        .nonnull_stack_arguments
                        .insert((item.rva, n as u8 + 1));
                }
            }
        }
        if self.sources && self.active.len() == 1 {
            for (index, ptr) in args.iter().enumerate() {
                if let Some((STACK, at)) = *ptr
                    && self.report.stack_bindings.len() < 4096
                {
                    self.report
                        .stack_bindings
                        .insert((item.rva, index as u8 + 1, at));
                }
            }
        }
        let contract = self
            .sources
            .then(|| ImportOutput::detect(self.image, block))
            .flatten()
            .filter(|c| {
                inputs.stack[c.argument()].is_some()
                    && inputs.available[c.argument()].is_some_and(|n| n >= c.extent())
            });
        let library = target.and_then(|pc| memory_import(self.image, pc));
        let mut summary = Summary::default();
        if let Some((expected, declared)) = self.probe
            && self.active.len() == 1
            && self.active.contains(&declared.owner)
            && item.rva == declared.site
            && target == Some(expected)
            && contract.is_none()
            && library.is_none()
            && let Some((len, effect)) = declared.effect(&path, &inputs)
        {
            self.report.callback_outputs.insert((declared.clone(), len));
            summary = effect;
        } else if target.is_none()
            && contract.is_none()
            && item.instruction.modifier.is_none()
            && let Ok(n) = self.callbacks.binary_search_by_key(&item.rva, |c| c.site)
            && let declared = &self.callbacks[n]
            && self
                .image
                .map()
                .lookup(item.rva)
                .is_some_and(|f| f.range.begin_rva == declared.owner)
            && let Some((len, effect)) = declared.effect(&path, &inputs)
        {
            self.report.callback_outputs.insert((declared.clone(), len));
            summary = effect;
        } else if library.is_some() {
            if let Some(len) = inputs.values[2].filter(|x| *x <= 4096) {
                let writes: Bytes = (0..len as i32).map(|i| (0, i)).collect();
                summary.possible = self.refine.then(|| writes.clone());
                summary.cases.insert(None, writes);
            }
        } else if let Some(pc) = target.filter(|_| contract.is_none()) {
            // Prioritize calls that can directly define a demanded range.
            // A skipped call still kills spills and has an unknown return.
            if self.projected {
                // Specialize only relays with a concrete route back to
                // this caller's frame. Opaque effects remain opaque.
                if inputs.stack.iter().any(Option::is_some) {
                    let saved = self.targeted;
                    self.targeted |= self.active.len() == 1
                        && self.focus.is_some_and(|d| d.calls.contains(&item.rva));
                    summary = self.summary(pc, inputs);
                    self.targeted = saved;
                    if self.effects
                        && self.active.len() == 1
                        && self.recursive.len() < 64
                        && let Some(bytes) = self
                            .recursive
                            .entry(pc)
                            .or_insert_with(|| recursive::infer(self.image, pc))
                            .as_ref()
                    {
                        for &(arg, _) in bytes {
                            self.report.recursive_outputs.insert((pc, arg + 1));
                        }
                        // Keep an entirely opaque clobber set. Only a normal
                        // return can establish these bytes.
                        summary = Summary::default();
                        summary.cases.insert(None, bytes.clone());
                    }
                } else if self.partitioned
                    && self.active.len() < 5
                    && self.cache.len() < 48
                    && self
                        .image
                        .at(pc)
                        .is_ok_and(|g| g.blocks.len() <= 8 && g.instructions().count() <= 64)
                {
                    // A status wrapper need not receive the output address.
                    // Its returned error code can exclude a no-write edge.
                    summary = self.summary(pc, inputs);
                } else if self.effects
                    && self.active.len() > 1
                    && path.hidden
                    && path.data.saved.iter().any(|(&k, &(base, _))| {
                        k >= 40 && base != STACK && parent.available[base as usize].is_some()
                    })
                    && self.image.at(pc).is_ok_and(|g| {
                        g.blocks.len() <= 8
                            && g.instructions().count() <= 64
                            && g.instructions().all(|x| x.instruction.flow != Flow::Call)
                    })
                {
                    // A leaf without a projected output can still establish
                    // that a pending stack argument survives the call.
                    summary = self.summary(pc, inputs);
                }
            } else if !self.focused
                || args
                    .iter()
                    .flatten()
                    .any(|&(base, _)| base == STACK || self.active.len() > 1)
            {
                summary = self.summary(pc, inputs);
            }
        }
        if self.origins {
            footprint.include_call(&summary, frame, &args);
        }
        let mut cases = std::mem::take(&mut summary.cases);
        if cases.is_empty() && summary.nonzero.is_none() && summary.zero_eax.is_none() {
            cases.insert(None, Bytes::new());
        }
        let errors = summary.nonzero.take();
        let zeros = summary.zero_eax.take();
        ensure!(
            cases.len() + usize::from(errors.is_some()) + usize::from(zeros.is_some()) <= 32,
            "call case budget"
        );
        let mut results = Vec::new();
        let imported = contract.is_some();
        let alternatives = if let Some(effect) = contract {
            let variants = effect.cases();
            self.report.import_outputs.insert(effect);
            variants
                .into_iter()
                .map(|(key, eq, bytes)| (None, false, bytes, key.map(|k| (k, eq))))
                .collect::<Vec<_>>()
        } else {
            cases
                .into_iter()
                .map(|(key, bytes)| (key, false, bytes, None))
                .chain(errors.map(|bytes| (None, true, bytes, None)))
                .chain(zeros.map(|bytes| (None, false, bytes, Some((Predicate::eax_zero(), true)))))
                .collect()
        };
        let mut alternatives = alternatives;
        if let Some(pc) = target
            && !imported
            && let Some(proof) = self.verified.and_then(|m| m.get(&pc))
            && proof.apply(&mut alternatives, &inputs.stack)
        {
            self.report.reviewed_calls.insert((item.rva, pc));
            // A must-write fact does not bound other writes of the callee.
            if summary
                .possible
                .as_ref()
                .is_none_or(|may| alternatives.iter().any(|a| !a.2.is_subset(may)))
            {
                summary.possible = None;
                footprint.possible = None;
            }
            ensure!(alternatives.len() <= 32, "reviewed call case budget");
        }
        for (result, nonzero_eax, bytes, fact) in alternatives {
            let mut next = path.clone();
            if let Some(c) = &mut next.copies {
                *c = Copies::default();
            }
            next.data.status = Status::default();
            if self.focused {
                next.facts
                    .retain(|k, _| matches!(k.place, Place::Register(3 | 5 | 6 | 7 | 12..=15)));
            } else {
                next.facts.clear();
            }
            // A must-write summary cannot justify retaining a spill.
            // For a fully analysed leaf use the union of all possible
            // stores, independently of which return its caller tests.
            summary.invalidate(&mut next.data, frame);
            let private_arg = next.origins.as_mut().and_then(Origins::call);
            // A callee owns its incoming home slots. If their address is
            // never formed they cannot be the outgoing area of its own calls.
            if private_homes {
                next.data.saved.extend(
                    path.data
                        .saved
                        .iter()
                        .filter(|(k, _)| (8..=32).contains(*k)),
                );
                next.data.status.preserve_homes(&path.data.status);
            }
            for r in [3, 5, 6, 7, 12, 13, 14, 15] {
                next.data.status.bind(r, path.data.status.constant(r));
            }
            for r in [0, 1, 2, 8, 9, 10, 11] {
                next.data.regs[r] = None;
            }
            next.data.status.bind(0, result);
            if let Some((key, eq)) = fact {
                next.facts.insert(key, eq);
            }
            if nonzero_eax {
                next.facts.insert(
                    Predicate {
                        place: Place::Register(0),
                        width: 32,
                        rhs: 0,
                    },
                    false,
                );
            }
            if library.is_some() {
                next.data.regs[0] = args[0];
            }
            let mut local = BTreeSet::new();
            let mut ranges_by_arg = BTreeMap::<u8, BTreeSet<i32>>::new();
            for (arg, delta) in bytes {
                if let Some((base, start)) = args[arg as usize] {
                    let pos = start.checked_add(delta).context("call overflow")?;
                    next.data
                        .store(frame, Some((base, pos)), 1, None, &mut local)?;
                    if self.refine
                        && self.active.len() == 1
                        && base == STACK
                        && pos >= 32 - frame.size()
                        && local.contains(&pos)
                    {
                        ranges_by_arg.entry(arg).or_default().insert(pos);
                    }
                }
            }
            if self.refine && private_homes {
                // Writes through forwarded arguments invalidate aliases,
                // but cannot reference this activation's unexposed homes.
                next.data.saved.extend(
                    path.data
                        .saved
                        .iter()
                        .filter(|(k, _)| (8..=32).contains(*k)),
                );
            }
            if private_homes
                && let Some(offset) = private_arg
                && let Some(&saved) = path.data.saved.get(&offset)
            {
                next.data.saved.insert(offset, saved);
                self.report.private_arguments.insert(item.rva);
            }
            if let Some(target) = target.filter(|_| !imported) {
                for (arg, offsets) in ranges_by_arg {
                    for r in ranges(offsets, item.rva, Some(target), None) {
                        self.report.outputs.insert(OutputRange {
                            site: item.rva,
                            target,
                            result,
                            nonzero_eax,
                            zero_eax: (fact == Some((Predicate::eax_zero(), true))).then_some(true),
                            argument: arg + 1,
                            start: r.entry_offset,
                            end: r.entry_offset + i32::from(r.bytes),
                        });
                    }
                }
            }
            if self.focused {
                // A bounded may-write set can exclude overlapping stores even
                // through a fifth argument or a pointer forwarded by a relay.
                if let Some(writes) = &summary.possible {
                    if self.effects && path.hidden && self.active.len() > 1 {
                        for (&at, &ptr) in &path.data.saved {
                            if !(40..=128).contains(&at)
                                || ptr.0 == STACK
                                || parent.available[ptr.0 as usize].is_none()
                            {
                                continue;
                            }
                            // Check each possible byte. If an incoming base
                            // would have to point inside this activation's
                            // unexposed private frame to alias the slot, it
                            // cannot be the base of an overlapping store.
                            let disjoint = writes.iter().all(|&(arg, delta)| {
                                let Some((base, start)) = args[arg as usize] else {
                                    return false;
                                };
                                let off = i64::from(start) + i64::from(delta);
                                let actual = if base == STACK {
                                    Some(0)
                                } else {
                                    parent.stack[base as usize]
                                };
                                if let Some(origin) = actual {
                                    !(i64::from(at)..i64::from(at) + 8)
                                        .contains(&(i64::from(origin) + off))
                                } else {
                                    let lo = i64::from(at) - off;
                                    lo >= -i64::from(frame.size())
                                        && lo + 8 <= i64::from(frame.private_end())
                                }
                            });
                            if disjoint && next.data.saved.insert(at, ptr).is_none() {
                                self.report.preserved_slots.insert((item.rva, at));
                            }
                        }
                    }
                    let changes = writes
                        .iter()
                        .map(|&(arg, delta)| {
                            let (base, offset) = args[arg as usize]?;
                            let start = if base == STACK {
                                offset
                            } else {
                                parent.stack[base as usize]?.checked_add(offset)?
                            };
                            start.checked_add(delta)
                        })
                        .collect::<Option<BTreeSet<_>>>();
                    if let Some(changes) = changes {
                        next.data.status.preserve_spills(
                            &path.data.status,
                            32 - frame.size(),
                            &changes,
                        );
                        for (&at, &ptr) in &path.data.saved {
                            if at >= 32 - frame.size()
                                && at <= 32
                                && changes.range(at..at + 8).next().is_none()
                                && next.data.saved.insert(at, ptr).is_none()
                            {
                                self.report.preserved_slots.insert((item.rva, at));
                            }
                        }
                    }
                }
            }
            next.defined.retain(|&n| n >= 32 - frame.size());
            local.retain(|&n| n >= 32 - frame.size());
            if !local.is_empty() || next.data.outputs != path.data.outputs {
                if let Some(pc) = target {
                    self.report.callees.insert(pc);
                }
                self.report.writes.insert(item.rva);
            }
            self.record_writers(block.begin_rva, item.rva, &local);
            next.defined.extend(local);
            results.push(next);
        }
        Ok(results)
    }

    fn run(
        &mut self,
        g: &cfg::Graph,
        frame: &Frame,
        inputs: Inputs,
        root_info: Option<(&BTreeMap<u32, Vec<Access>>, u8)>,
    ) -> Result<Summary> {
        let root = g.range.begin_rva;
        let local_body = self.bodies.filter(|_| root_info.is_some());
        self.report.max_depth = self.report.max_depth.max(self.active.len());
        let probe = if self.focused && arguments::probe_size(self.image, g).is_ok() {
            let end = root
                .checked_add(u32::from(
                    frame.prologue.last().context("probe unwind")?.end_offset,
                ))
                .context("probe extent")?;
            ensure!(g.blocks[1].end_rva >= end, "split probe frame");
            self.report.frame_probes.insert(root);
            Some(end)
        } else {
            None
        };
        let mut entry = State::entry(frame);
        entry.local_only = local_body.is_some();
        for (r, value) in ARG.into_iter().zip(inputs.values) {
            if value.is_some() {
                entry.regs[r] = None;
            }
            entry.status.bind(r, value);
        }
        if root_info.is_none() {
            for arg in 4..16u8 {
                entry.saved.insert(8 + 8 * i32::from(arg), (arg, 0));
            }
        }
        let private_homes = g.instructions().skip(frame.prologue.len()).all(|x| {
            let i = &x.instruction;
            !i.operands.iter().any(|&o| match o {
                Memory { base, index, .. } if i.mnemonic == "lea" => {
                    [base, index].into_iter().flatten().any(|r| {
                        matches!(r, "rsp" | "esp")
                            || (frame.frame_pointer.is_some() && matches!(r, "rbp" | "ebp"))
                    })
                }
                Register { .. } => {
                    matches!(reg_num(o), Some(4))
                        || (frame.frame_pointer.is_some() && reg_num(o) == Some(5))
                }
                _ => false,
            }) || i.mnemonic == "pop"
                || (i.mnemonic == "add"
                    && matches!(
                        i.operands.as_slice(),
                        [Register { name: "rsp", .. }, Immediate { .. }]
                    ))
        });
        let args = root_info.map_or(4, |(_, n)| n);
        let initial = Path {
            copies: self.relational.then(Copies::default),
            pending_flags: None,
            precise: self.partitioned,
            effects: self.effects,
            nonnull: inputs.nonnull,
            hidden: self.focused,
            refine: self.refine,
            origins: self
                .origins
                .then(|| Origins::entry(inputs.private_argument)),
            data: entry,
            defined: (40..8 + 8 * i32::from(args)).collect(),
            facts: BTreeMap::new(),
        };
        let mut incoming = BTreeMap::from([(root, vec![initial])]);
        let mut todo = VecDeque::from([(root, 0usize)]);
        let mut footprint = Summary::default();
        if self.refine && root_info.is_none() {
            footprint.possible = Some(Bytes::new());
        }
        let mut returns = Cases::new();
        let mut count = 1;
        let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
        while let Some((at, index)) = todo.pop_front() {
            let b = blocks.get(&at).context("unknown block")?;
            let cost = 1 + b.instructions.len();
            self.budget = self.budget.checked_sub(cost).context("visit budget")?;
            self.report.visits += cost;
            let mut path = incoming[&at][index].clone();
            let begin = if let Some(end) = probe {
                b.instructions.partition_point(|l| l.rva < end)
            } else if at == root {
                frame.body_start(b)
            } else {
                0
            };
            let code = b
                .instructions
                .iter()
                .map(|l| &l.instruction)
                .collect::<Vec<_>>();
            let last = code.last().context("empty block")?;
            let ret = last.flow == Flow::Return;
            let tail = matches!(b.edges.as_slice(),[edge] if tail::is_direct(edge));
            // A verified ABI tail can return any status. Retain only bytes
            // already written on this path and discard the may-write bound.
            let opaque_tail = self.partitioned
                && root_info.is_none()
                && matches!(b.edges.as_slice(),[e] if e.kind==EdgeKind::Jump && e.resolution==Resolution::Indirect)
                && tail::indirect(self.image, g, b, frame).is_ok();
            // The root's fault path still owes every preceding stack read.
            // It contributes no return facts or writes to a caller summary.
            let fault = root_info.is_some()
                && last.flow == Flow::Trap
                && last.mnemonic == "ud2"
                && last.len == 2
                && b.edges.is_empty();
            let body = if let Some(bodies) = local_body {
                *bodies.get(&at).context("missing checked frame body")?
            } else {
                let end = if fault {
                    code.len() - 1
                } else if ret {
                    frame.epilogue(&code)?
                } else if tail
                    || opaque_tail
                    || (self.focused
                        && root_info.is_some()
                        && matches!(b.edges.as_slice(),[e] if e.kind==EdgeKind::Jump && tail::external_edge(e)))
                {
                    frame.tail_epilogue(&code)?
                } else {
                    code.len()
                };
                b.instructions.get(begin..end).context("split frame")?
            };
            let mut cond = path.pending_flags.take();
            let mut calls = None;
            let mut events = root_info.map(|(events, _)| events[&at].iter().peekable());
            let mut pending_fill = None;
            for (pos, item) in body.iter().enumerate() {
                if (self.reviewing
                    || self.targeted
                    || (root_info.is_some()
                        && self.focus.is_some_and(|d| d.blocks.contains_key(&at))))
                    && item.instruction.mnemonic == "mov"
                    && let Some((arg, len)) = reviewed::aligned_fill(&path, &body[pos..])
                    && (!self.reviewing || (arg.0 < 4 && arg.1 == 0))
                {
                    pending_fill = Some((pos + 14, arg, len));
                }
                if let Some((last, arg, len)) = pending_fill
                    && pos == last
                {
                    if arg.0 == STACK {
                        let mut filled = BTreeSet::new();
                        path.data
                            .store(frame, Some(arg), len as u16, None, &mut filled)?;
                        self.record_writers(at, item.rva, &filled);
                        path.defined.extend(filled);
                    } else {
                        let end = arg.1.checked_add(len).context("aligned fill overflow")?;
                        path.data.outputs.extend((arg.1..end).map(|n| (arg.0, n)));
                        ensure!(path.data.outputs.len() <= 1024, "aligned fill budget");
                    }
                    pending_fill = None;
                }
                let i = &item.instruction;
                if let Some(iter) = events.as_mut() {
                    while let Some(access) = iter.next_if(|a| a.source_rva == item.rva) {
                        if access.preserves_bytes {
                            continue;
                        }
                        let range =
                            access.entry_offset..access.entry_offset + i32::from(access.bytes);
                        if access.read {
                            self.report.checked.insert(item.rva);
                            if item.rva == self.report.original_site {
                                for byte in range.clone() {
                                    if path.defined.contains(&byte) {
                                        self.report.seen_defined.insert(byte);
                                    } else {
                                        self.report.missing.insert(byte);
                                    }
                                }
                            }
                            if !range.clone().all(|n| path.defined.contains(&n)) {
                                self.report.unresolved.insert(item.rva);
                                if let Some(d) = &mut self.report.demand {
                                    d.missing.entry(item.rva).or_default().extend(
                                        range.clone().filter(|n| !path.defined.contains(n)),
                                    );
                                }
                            }
                        }
                        if access.write {
                            path.defined.extend(range);
                        }
                    }
                }
                // Path-local escape analysis. A later LEA must not destroy
                // a home spill at a preceding call. At joins, either escape
                // disables the optimization. RSP and frame-register values
                // used as data count as escapes, including partial views.
                if path.hidden {
                    path.hidden = !i.operands.iter().any(|&o| match o {
                        Memory { base, index, .. } if i.mnemonic == "lea" => {
                            [base, index].into_iter().flatten().any(|s| {
                                matches!(s, "rsp" | "esp")
                                    || (frame.frame_pointer.is_some() && matches!(s, "rbp" | "ebp"))
                            })
                        }
                        _ => reg_num(o)
                            .is_some_and(|r| r == 4 || (r == 5 && frame.frame_pointer.is_some())),
                    });
                }
                let private_homes = private_homes || path.hidden;
                if self.focused
                    && root_info.is_none()
                    && i.mnemonic == "cpuid"
                    && i.modifier.is_none()
                {
                    // The CPU result is unknown. None of its four outputs
                    // can retain an incoming pointer or a scalar fact.
                    self.report.opaque_cpu_results.insert(item.rva);
                    if let Some(c) = &mut path.copies {
                        *c = Copies::default();
                    }
                    path.origins = None;
                    for r in 0..4 {
                        path.data.regs[r] = None;
                        path.data.status.bind(r, None);
                    }
                    path.facts
                        .retain(|p, _| !matches!(p.place, Place::Register(0..=3)));
                    cond = None;
                    continue;
                }
                if self.partitioned && i.mnemonic == "xchg" && i.modifier.is_none() {
                    // Two outputs. A partial exchange destroys the entire
                    // pointer/constant fact, including for AH:AL aliases.
                    let [left, right @ Register { .. }] = i.operands.as_slice() else {
                        bail!("unsupported exchange")
                    };
                    ensure!(
                        matches!(left, Register { .. } | Memory { .. }),
                        "unsupported exchange"
                    );
                    let mut regs = Vec::new();
                    for op in [left, right] {
                        if let Some(r) = reg_num(*op) {
                            ensure!(
                                r != 4 && !(r == 5 && frame.frame_pointer.is_some()),
                                "exchange writes frame base"
                            );
                            regs.push(r);
                        }
                    }
                    if matches!(left, Memory { .. }) {
                        footprint.possible = None;
                        path.data.saved.clear();
                        path.data.status = Status::default();
                        path.facts.clear();
                    }
                    for r in regs {
                        path.data.regs[r as usize] = None;
                        path.data.status.bind(r as usize, None);
                        path.facts.retain(|p, _| p.place != Place::Register(r));
                    }
                    if let Some(c) = &mut path.copies {
                        *c = Copies::default();
                    }
                    path.origins = None;
                    cond = None;
                    continue;
                }
                if (!self.origins || i.flow != Flow::Call)
                    && !(self.partitioned && self.image_store(item))
                {
                    footprint.observe(&path.data, frame, i);
                }
                match i.flow {
                    Flow::Next => {
                        let mut local = BTreeSet::new();
                        let image_store = self.focused && self.image_store(item);
                        let saved = image_store
                            .then(|| (path.data.saved.clone(), path.data.status.clone()));
                        let before = cond;
                        let selected = path.selected_nonzero(i, cond);
                        let selection = path.known_move(i, cond);
                        let i = selection.as_ref().unwrap_or(i);
                        let keep_test = path.preserves_test(i, before);
                        path.update_copies(i);
                        let fact = if self.sources {
                            path.copy_fact(i).or_else(|| path.setcc(i, cond))
                        } else {
                            None
                        };
                        cond = path.step(
                            frame,
                            i,
                            &mut local,
                            private_homes,
                            &inputs,
                            (&mut self.report.disjoint_stores, item.rva),
                        )?;
                        if let Some(key) = selected {
                            path.assume(key, false);
                        }
                        if keep_test {
                            cond = before;
                        }
                        if let Some((key, value)) = fact
                            && path.facts.len() < 16
                        {
                            path.facts.insert(key, value);
                        }
                        if let Some((ptrs, values)) = saved {
                            path.data.saved = ptrs;
                            path.data
                                .status
                                .preserve_spills(&values, i32::MIN, &BTreeSet::new());
                            self.report.disjoint_stores.insert(item.rva);
                        }
                        if self.focused
                            && matches!(
                                i.mnemonic,
                                "mov" | "lea" | "movzx" | "movsx" | "movsxd" | "nop"
                            )
                            && matches!(before, Some(Condition::Compare(..) | Condition::Equal(_)))
                        {
                            cond = before;
                        }
                        if !local.is_empty() && !local.is_subset(&path.defined) {
                            self.report.writes.insert(item.rva);
                        }
                        self.record_writers(at, item.rva, &local);
                        path.defined.extend(local);
                    }
                    Flow::Call => {
                        ensure!(
                            b.instructions.last().is_some_and(|l| l.rva == item.rva),
                            "nonterminal call"
                        );
                        cond = None;
                        calls = Some(self.call(
                            frame,
                            path.clone(),
                            b,
                            private_homes,
                            &inputs,
                            &mut footprint,
                        )?);
                    }
                    Flow::Jump | Flow::Conditional => {}
                    _ => bail!("unsupported exit"),
                }
            }
            ensure!(
                events.is_none_or(|mut e| e.next().is_none()),
                "unmatched stack access"
            );
            if fault || (local_body.is_some() && (ret || tail)) {
                continue;
            }
            if path.copies.is_some() && root_info.is_none() {
                inputs.name_aliases(&mut path.data.outputs);
                if let Some(states) = &mut calls {
                    for state in states {
                        inputs.name_aliases(&mut state.data.outputs);
                    }
                }
            }
            if opaque_tail {
                footprint.possible = None;
                self.report
                    .opaque_tail_returns
                    .insert(b.instructions.last().unwrap().rva);
                returns
                    .entry(None)
                    .and_modify(|old| old.retain(|p| path.data.outputs.contains(p)))
                    .or_insert(path.data.outputs);
                continue;
            }
            if ret || tail {
                if ret {
                    if self.conditional
                        && root_info.is_none()
                        && path.data.status.key().is_none()
                        && path.facts.get(&Predicate::eax_zero()) == Some(&true)
                    {
                        footprint
                            .zero_eax
                            .get_or_insert_with(|| path.data.outputs.clone())
                            .retain(|b| path.data.outputs.contains(b));
                    } else if root_info.is_none()
                        && path.data.status.key().is_none()
                        && path.nonzero(Place::Register(0), 32)
                    {
                        footprint
                            .nonzero
                            .get_or_insert_with(|| path.data.outputs.clone())
                            .retain(|b| path.data.outputs.contains(b));
                    } else {
                        path.data.status.returns(&path.data.outputs, &mut returns);
                    }
                } else {
                    let target =
                        u32::try_from(b.edges[0].target_rva.context("missing tail target")?)?;
                    let caller = &inputs;
                    let mut inputs = path.inputs(frame, None);
                    // Tail transfer releases this frame. Its addresses can
                    // never supply a pointer to a live local object.
                    for (n, r) in ARG.into_iter().enumerate() {
                        if matches!(path.data.regs[r], Some((STACK, _))) {
                            inputs.nonnull[n] = false;
                        } else if self.sources
                            && let Some((arg, delta)) = path.data.regs[r]
                            && delta >= 0
                            && let Some(at) =
                                caller.stack[arg as usize].and_then(|a| a.checked_add(delta))
                            && let Some(space) =
                                caller.available[arg as usize].and_then(|a| a.checked_sub(delta))
                            && space > 0
                        {
                            // The target inherits entry RSP, without the
                            // extra return address of a normal call.
                            inputs.stack[n] = Some(at);
                            inputs.available[n] = Some(space);
                        }
                    }
                    let mut partial = [None, None];
                    let mut child = if root_info.is_none() {
                        footprint.possible = None;
                        let mut delegate = self.summary(target, inputs);
                        if path.copies.is_some() {
                            // A restored direct tail forwards EAX unchanged.
                            partial = [delegate.zero_eax.take(), delegate.nonzero.take()];
                        }
                        // A tail does not locally test the status. Keep
                        // partial EAX outcomes in the unknown class.
                        for extra in [delegate.nonzero, delegate.zero_eax].into_iter().flatten() {
                            delegate
                                .cases
                                .entry(None)
                                .and_modify(|out| out.retain(|p| extra.contains(p)))
                                .or_insert(extra);
                        }
                        delegate.cases
                    } else {
                        Cases::new()
                    };
                    if child.is_empty() && partial.iter().all(Option::is_none) {
                        child.insert(None, Bytes::new());
                    }
                    let exact = child.into_iter().map(|(v, w)| (v, None, w));
                    let statuses = partial
                        .into_iter()
                        .enumerate()
                        .filter_map(|(i, w)| Some((None, Some(i != 0), w?)));
                    for (value, status, writes) in exact.chain(statuses) {
                        let mut out = path.data.outputs.clone();
                        for (arg, delta) in writes {
                            let ptr = if let Some(&r) = ARG.get(arg as usize) {
                                path.data.regs[r]
                            } else {
                                path.data.saved.get(&(8 + 8 * i32::from(arg))).copied()
                            };
                            if let Some((base, offset)) = ptr
                                && base != STACK
                            {
                                out.insert((
                                    base,
                                    offset.checked_add(delta).context("tail offset overflow")?,
                                ));
                            }
                        }
                        ensure!(out.len() <= 1024, "tail output budget");
                        if path.copies.is_some() {
                            caller.name_aliases(&mut out);
                        }
                        if let Some(nonzero) = status {
                            let group = if nonzero {
                                &mut footprint.nonzero
                            } else {
                                &mut footprint.zero_eax
                            };
                            group
                                .get_or_insert_with(|| out.clone())
                                .retain(|b| out.contains(b));
                            continue;
                        }
                        returns
                            .entry(value)
                            .and_modify(|prev| prev.retain(|b| out.contains(b)))
                            .or_insert(out);
                    }
                }
                ensure!(returns.len() <= 32, "return budget");
                continue;
            }
            let paths = calls.unwrap_or_else(|| vec![path]);
            for edge in b.edges.iter().filter(|e| e.kind != EdgeKind::Call) {
                if edge.resolution != Resolution::Block {
                    if self.partitioned
                        && root_info.is_none()
                        && tail::conditional(edge)
                        && frame.size() == 0
                    {
                        // Preserve a possible normal return from an external
                        // branch. Its result and additional writes are unknown.
                        footprint.possible = None;
                        for state in &paths {
                            returns
                                .entry(None)
                                .and_modify(|old| old.retain(|p| state.data.outputs.contains(p)))
                                .or_insert_with(|| state.data.outputs.clone());
                        }
                        self.report.opaque_tail_returns.insert(edge.from_rva);
                        continue;
                    }
                    ensure!(root_info.is_some(), "unknown callee exit");
                    continue;
                }
                let dest = u32::try_from(edge.target_rva.context("missing edge")?)?;
                ensure!(dest != root || frame.prologue.is_empty(), "reentered frame");
                for state in &paths {
                    let mut next = state.clone();
                    if last.flow == Flow::Conditional
                        && matches!(edge.kind, EdgeKind::Taken | EdgeKind::Fallthrough)
                        && !next.feasible(cond, last.mnemonic, edge.kind == EdgeKind::Taken)
                    {
                        self.report.branches.insert(edge.from_rva);
                        continue;
                    }
                    if self.partitioned
                        && matches!(cond, Some(Condition::Equal(_) | Condition::Compare(..)))
                    {
                        // A concrete flag result has no dependency on the
                        // current contents of its original operands.
                        next.pending_flags = cond;
                    }
                    if dest <= at {
                        self.report.back_edges.insert(edge.from_rva);
                    }
                    let list = incoming.entry(dest).or_default();
                    if list.contains(&next) {
                        continue;
                    }
                    // A small counted loop can visit the same block many
                    // times with a different exact array index on each trip.
                    // Keep its bound fixed per destination, even on entry.
                    let limit = if local_body.is_some() {
                        // Retain a small number of distinct branch states
                        // on short graphs. Large graphs meet at every join.
                        if g.blocks.len() <= 256 { 3 } else { 1 }
                    } else if self.relational {
                        if root_info.is_some() { 16 } else { 8 }
                    } else if self.targeted
                        || (root_info.is_some()
                            && self.focus.is_some_and(|d| d.blocks.contains_key(&dest)))
                    {
                        32
                    } else if self.partitioned {
                        if root_info.is_some() {
                            10
                        } else if g.blocks.len() <= 20 {
                            8
                        } else {
                            3
                        }
                    } else if self.projected {
                        if root_info.is_none() { 1 } else { 3 }
                    } else if self.focused {
                        if root_info.is_none() { 3 } else { 6 }
                    } else if blocks.get(&dest).is_some_and(|b| {
                        b.edges.iter().any(|e| {
                            e.resolution == Resolution::Block && e.target_rva == Some(dest.into())
                        })
                    }) {
                        128
                    } else {
                        LIMIT
                    };
                    // Keep different output prefixes separate at loop joins.
                    // Cases with the same writes can lose their return word
                    // on a meet, but can never acquire an extra written byte.
                    let group = if self.projected && list.len() >= limit {
                        // Keep success and failure evidence distinct when
                        // a helper has a common epilogue or a loop header.
                        list.iter().rposition(|p| {
                            (!self.partitioned
                                || (p.data.saved == next.data.saved && p.facts == next.facts))
                                && p.defined == next.defined
                                && p.data.outputs == next.data.outputs
                                && p.return_class() == next.return_class()
                        })
                    } else if self.refine && root_info.is_none() && list.len() >= limit {
                        list.iter().rposition(|p| {
                            p.data.outputs == next.data.outputs
                                && p.nonzero(Place::Register(0), 32)
                                    == next.nonzero(Place::Register(0), 32)
                        })
                    } else {
                        None
                    };
                    let extra = local_body.is_none()
                        && self.refine
                        && (root_info.is_none() || self.projected)
                        && group.is_none()
                        && list.len() < limit + if self.focused { 5 } else { 32 };
                    let slot = if list.len() < limit || extra {
                        count += 1;
                        ensure!(
                            count
                                <= if self.focus.is_some() || local_body.is_some() {
                                    12288
                                } else {
                                    4096
                                },
                            "state budget"
                        );
                        list.push(next);
                        list.len() - 1
                    } else {
                        // At saturation merge like byte obligations first. This
                        // never drops a path or changes the intersection rule.
                        let slot = group
                            .or_else(|| {
                                root_info?;
                                let needs = self.focus?.blocks.get(&dest)?;
                                list.iter().rposition(|p| {
                                    needs
                                        .keys()
                                        .all(|n| p.defined.contains(n) == next.defined.contains(n))
                                })
                            })
                            .unwrap_or(list.len() - 1);
                        let previous = &mut list[slot];
                        let old = previous.clone();
                        previous.meet(&next);
                        if *previous == old {
                            continue;
                        }
                        self.report.merged += 1;
                        slot
                    };
                    // A queued slot is read at its latest meet. Requeueing
                    // it again before consumption cannot add information.
                    if !self.partitioned || !todo.contains(&(dest, slot)) {
                        todo.push_back((dest, slot));
                    }
                }
            }
        }
        footprint.cases = returns;
        Ok(footprint)
    }
}

pub(in crate::framed) fn prove_local(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    events: &BTreeMap<u32, Vec<Access>>,
    argc: u8,
    site: u32,
    bodies: &Bodies<'_>,
) -> ReadProof {
    attempt(a, g, frame, events, argc, site, Mode::Local(bodies))
}

pub(in crate::framed) fn prove(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    events: &BTreeMap<u32, Vec<Access>>,
    argc: u8,
    site: u32,
    evidence: Evidence<'_>,
) -> ReadProof {
    let prior = prove_standard(a, g, frame, events, argc, site, evidence);
    if evidence.demand
        || evidence.verified.is_some()
        || evidence.probe.is_some()
        || prior.complete && prior.unresolved.is_empty()
    {
        return prior;
    }
    let next = attempt(a, g, frame, events, argc, site, Mode::Relational(evidence));
    if next.complete
        && (!prior.complete
            || next.unresolved.is_subset(&prior.unresolved)
                && next.unresolved.len() < prior.unresolved.len())
    {
        next
    } else {
        prior
    }
}

fn prove_standard(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    events: &BTreeMap<u32, Vec<Access>>,
    argc: u8,
    site: u32,
    evidence: Evidence<'_>,
) -> ReadProof {
    let callbacks = evidence.callbacks;
    if evidence.demand {
        let mut seed = attempt(a, g, frame, events, argc, site, Mode::Partitioned(evidence));
        let mut plan = seed.demand.take().unwrap_or_default();
        plan.trace(g, events, &seed);
        if !plan.missing.is_empty() {
            let mut retry = attempt(
                a,
                g,
                frame,
                events,
                argc,
                site,
                Mode::Directed(evidence, &plan),
            );
            if retry.complete && (!seed.complete || retry.unresolved.is_subset(&seed.unresolved)) {
                retry.demand = Some(plan);
                return retry;
            }
            plan.retry_stop = Some(
                retry
                    .stop
                    .unwrap_or_else(|| "retry lost prior read evidence".into()),
            );
        }
        seed.demand = Some(plan);
        return seed;
    }
    if evidence.verified.is_some() {
        return attempt(a, g, frame, events, argc, site, Mode::Partitioned(evidence));
    }
    if !callbacks.is_empty() {
        let old = attempt(
            a,
            g,
            frame,
            events,
            argc,
            site,
            Mode::Conditional(callbacks),
        );
        if old.complete && old.unresolved.is_empty() {
            return old;
        }
        let new = attempt(a, g, frame, events, argc, site, Mode::Effects(callbacks));
        let best = if new.complete && (!old.complete || new.unresolved.is_subset(&old.unresolved)) {
            new
        } else {
            old
        };
        if best.complete && best.unresolved.is_empty() {
            return best;
        }
        let next = attempt(a, g, frame, events, argc, site, Mode::Partitioned(evidence));
        return if next.complete && (!best.complete || next.unresolved.is_subset(&best.unresolved)) {
            next
        } else {
            best
        };
    }
    let baseline = attempt(a, g, frame, events, argc, site, Mode::Basic);
    if baseline.complete && baseline.unresolved.is_empty() {
        return baseline;
    }
    let mut best = baseline;
    for mode in [
        Mode::Outputs,
        Mode::Origins,
        Mode::Focused,
        Mode::Projected,
        Mode::Sources,
        Mode::Conditional(&[]),
        Mode::Effects(&[]),
        Mode::Partitioned(evidence),
    ] {
        let next = attempt(a, g, frame, events, argc, site, mode);
        if next.complete && (!best.complete || next.unresolved.is_subset(&best.unresolved)) {
            best = next;
            if best.unresolved.is_empty() {
                break;
            }
        }
    }
    best
}

fn attempt(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    events: &BTreeMap<u32, Vec<Access>>,
    argc: u8,
    site: u32,
    mode: Mode<'_>,
) -> ReadProof {
    let mut report = ReadProof {
        demand: matches!(mode,Mode::Partitioned(c) if c.demand).then(Demand::default),
        reviewed_calls: BTreeSet::new(),
        demand_writes: BTreeSet::new(),
        original_site: site,
        opaque_tail_returns: BTreeSet::new(),
        recursive_outputs: BTreeSet::new(),
        nonnull_stack_arguments: BTreeSet::new(),
        callback_outputs: BTreeSet::new(),
        opaque_helpers: BTreeSet::new(),
        import_outputs: BTreeSet::new(),
        entry_writes: BTreeSet::new(),
        stack_bindings: BTreeSet::new(),
        strategy: match mode {
            Mode::Sources => Some("sources"),
            Mode::Conditional(_) => Some("conditional"),
            Mode::Effects(_) => Some("effects"),
            Mode::Partitioned(_) => Some("partitioned"),
            Mode::Directed(..) => Some("demand"),
            Mode::Relational(_) => Some("relational"),
            Mode::Local(_) => Some("frame-local"),
            Mode::Projected => Some("projected"),
            Mode::Focused => Some("focused"),
            _ => None,
        },
        frame_probes: BTreeSet::new(),
        helper_dispatches: BTreeSet::new(),
        opaque_cpu_results: BTreeSet::new(),
        preserved_slots: BTreeSet::new(),
        disjoint_stores: BTreeSet::new(),
        private_arguments: BTreeSet::new(),
        generic_helpers: BTreeSet::new(),
        outputs: BTreeSet::new(),
        terminating_calls: BTreeMap::new(),
        required: events
            .values()
            .flatten()
            .filter(|a| a.read && !a.preserves_bytes && a.source_rva == site)
            .flat_map(|a| a.entry_offset..a.entry_offset + i32::from(a.bytes))
            .collect(),
        seen_defined: BTreeSet::new(),
        missing: BTreeSet::new(),
        complete: false,
        checked: BTreeSet::new(),
        unresolved: BTreeSet::new(),
        skipped: BTreeSet::new(),
        branches: BTreeSet::new(),
        back_edges: BTreeSet::new(),
        writes: BTreeSet::new(),
        callees: BTreeSet::new(),
        max_depth: 1,
        merged: 0,
        visits: 0,
        stop: None,
    };
    let focus = if let Mode::Directed(_, d) = mode {
        Some(d)
    } else {
        None
    };
    let bodies = if let Mode::Local(b) = mode {
        Some(b)
    } else {
        None
    };
    let relational = matches!(mode, Mode::Relational(_));
    let partitioned = matches!(
        mode,
        Mode::Partitioned(_) | Mode::Directed(..) | Mode::Relational(_) | Mode::Local(_)
    );
    let probe = match mode {
        Mode::Partitioned(c) | Mode::Directed(c, _) => c.probe,
        _ => None,
    };
    let verified = if let Mode::Partitioned(c) = mode {
        c.verified
    } else {
        None
    };
    let mode = if bodies.is_some() {
        Mode::Effects(&[])
    } else if let Mode::Directed(c, _) | Mode::Partitioned(c) | Mode::Relational(c) = mode {
        Mode::Effects(c.callbacks)
    } else {
        mode
    };
    let mut solver = Solver {
        bodies,
        image: a,
        reviewing: false,
        relational,
        focus,
        targeted: relational,
        refine: !matches!(mode, Mode::Basic),
        origins: !matches!(mode, Mode::Basic | Mode::Outputs),
        focused: matches!(
            mode,
            Mode::Focused
                | Mode::Projected
                | Mode::Sources
                | Mode::Conditional(_)
                | Mode::Effects(_)
        ),
        projected: matches!(
            mode,
            Mode::Projected | Mode::Sources | Mode::Conditional(_) | Mode::Effects(_)
        ),
        sources: matches!(
            mode,
            Mode::Sources | Mode::Conditional(_) | Mode::Effects(_)
        ),
        conditional: matches!(mode, Mode::Conditional(_) | Mode::Effects(_)),
        effects: matches!(mode, Mode::Effects(_)),
        partitioned,
        verified,
        probe,
        recursive: BTreeMap::new(),
        callbacks: if let Mode::Conditional(c) | Mode::Effects(c) = mode {
            c
        } else {
            &[]
        },
        report: &mut report,
        cache: BTreeMap::new(),
        terminating: BTreeMap::new(),
        active: BTreeSet::from([g.range.begin_rva]),
        budget: if focus.is_some() || relational {
            450000
        } else if partitioned {
            180000
        } else if matches!(mode, Mode::Focused) {
            125000
        } else {
            75000
        },
    };
    match solver.run(g, frame, Inputs::default(), Some((events, argc))) {
        Err(e) => report.stop = Some(e.to_string()),
        Ok(_) => {
            report.complete = true;
            report.skipped = events
                .values()
                .flatten()
                .filter(|a| a.read && !a.preserves_bytes && !report.checked.contains(&a.source_rva))
                .map(|a| a.source_rva)
                .collect();
        }
    }
    report
}
