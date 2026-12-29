use super::origins::{Origin, State, reg};
use super::*;

/// Definite local and argument-home bytes, one mask per 64 bytes.
/// A callee can return only the writes common to every normal exit.
/// Intersect at joins. Live spills require a disjoint private frame proof.
#[derive(Clone, Default)]
pub(super) struct Inputs(
    BTreeMap<i32, u64>,
    BTreeMap<i32, u8>,
    memory::Memory,
    // Last full-width caller register spill. Never a value or a callee postcondition.
    Option<i32>,
);
#[path = "call_memory.rs"]
mod memory;
#[path = "objects.rs"]
mod objects;
#[path = "short_copy.rs"]
mod short_copy;
pub(in crate::framed) use objects::ObjectCache;

#[path = "homes_guards.rs"]
mod guards;

struct Retained {
    homes: bool,
    locals: bool,
}

impl Retained {
    fn for_call(regs: &State, checked: bool) -> Self {
        let mut keep = Self {
            homes: true,
            locals: true,
        };
        for r in [0, 1, 2, 8, 9, 10, 11] {
            match regs[r] {
                Origin::Other => continue,
                Origin::Stack(at) if checked && matches!(r, 1 | 2 | 8 | 9) => match at {
                    ..=-1 => keep.locals = false,
                    8..=39 => keep.homes = false,
                    _ => {
                        return Self {
                            homes: false,
                            locals: false,
                        };
                    }
                },
                _ => {
                    return Self {
                        homes: false,
                        locals: false,
                    };
                }
            }
        }
        keep
    }
}

impl Inputs {
    pub(super) fn seed_incoming(&mut self, mut mask: u128) {
        while mask != 0 {
            let n = 40 + mask.trailing_zeros() as i32;
            *self.0.entry(n >> 6).or_default() |= 1u64 << (n & 63);
            mask &= mask - 1;
        }
    }
    // Seed only the contiguous argument stores that precede the first
    // stack adjustment. Unused home bytes have no entry value.
    pub(super) fn from_prefix(frame: &Frame, prefix: &[cfg::Located]) -> Self {
        let mut inputs = Self::default();
        let alias = prefix.first().and_then(|l| capture(&l.instruction));
        for loc in prefix.iter().skip(usize::from(alias.is_some())) {
            if let Some(arg) = argument(loc, alias) {
                inputs.write(
                    frame,
                    arg.entry_offset,
                    arg.entry_offset + i32::from(arg.bytes),
                );
            } else if let Some(at) = scalar_home(loc) {
                if let Some(Memory { bits, .. }) = slots::memory_operand(&loc.instruction) {
                    inputs.write(frame, at, at + i32::from(bits / 8));
                }
            } else if !separate_save(&loc.instruction, 0) {
                break;
            }
        }
        inputs
    }

    fn include(&mut self, writes: &Self) {
        for (&word, &bits) in &writes.0 {
            if self.0.len() < 64 || self.0.contains_key(&word) {
                *self.0.entry(word).or_default() |= bits;
            }
        }
    }

    // Earlier writes are still definite only if each returning path
    // preserved initialization. Never export unrelated inherited bytes.
    fn compose_writes(&mut self, result: &Summary) {
        self.intersect(&result.initialized);
        self.include(&result.writes);
        self.1.clear();
    }

    fn resume(&mut self, inherited: &Self, writes: &Self, checked: bool) {
        if !checked {
            self.intersect(inherited);
        }
        self.include(writes);
    }

    pub(super) fn intersect(&mut self, other: &Self) -> bool {
        let lost_spill = self.3.is_some() && self.3 != other.3;
        if lost_spill {
            self.3 = None;
        }
        let count = self.1.len();
        self.1.retain(|n, v| other.1.get(n) == Some(v));
        let mut changed = self.2.meet(&other.2) || count != self.1.len() || lost_spill;
        self.0.retain(|word, bits| {
            let prev = *bits;
            *bits &= other.0.get(word).copied().unwrap_or(0);
            changed |= *bits != prev;
            *bits != 0
        });
        changed
    }

    // The incoming home area is above the return address, disjoint from
    // both shadow space and outgoing arguments. Retain initialization,
    // never values. The caller has already excluded reachable pointer spills.
    fn after_call(&mut self, frame: &Frame, before: &State, reserved: Option<i32>) {
        self.retain_regions(frame, Retained::for_call(before, false), reserved);
    }

    // Only the closed stack walk can justify isolated scalar bytes.
    // Never infer a byte from its neighbours or retain a value equality.
    fn apply_boundary(
        &mut self,
        frame: &Frame,
        keep: Retained,
        reserved: Option<i32>,
        read_only: bool,
    ) {
        let Some(start) = reserved.filter(|&n| {
            keep.locals && n >= 32 && n <= frame.usable() as i32 && frame.size() % 16 == 8
        }) else {
            self.retain_regions(frame, keep, None);
            return;
        };
        // A closed footprint usually needs an aggregate at the first
        // available slot. A separate no-write proof also protects individual
        // bytes there. Retain only initialization, never a literal or alias.
        let boundary = start - frame.size();
        let anchored = self.objects().any(|at| at == boundary);
        let floor = if read_only || anchored {
            boundary
        } else {
            boundary + 8
        };
        self.1.clear();
        self.0.retain(|&word, bits| {
            if word == 0 && keep.homes {
                *bits &= ((1u64 << 40) - 1) & !255;
            } else if word < 0 && word >= floor >> 6 {
                if word == floor >> 6 {
                    *bits &= u64::MAX << (floor & 63);
                }
            } else {
                return false;
            }
            *bits != 0
        });
    }

    fn retain_regions(&mut self, frame: &Frame, keep: Retained, reserved: Option<i32>) {
        let private = frame.usable() >= 32 && frame.size() % 16 == 8;
        // Only initialization survives. Never infer a value, or keep any
        // portion of the outgoing area, including partially used slots.
        let local = reserved
            .filter(|&n| n >= 32 && n <= frame.usable() as i32)
            .map(|n| n - frame.size());
        // Carry only complete, aligned 16-byte objects. An isolated
        // scalar-sized store may be outgoing argument setup. Entry RSP
        // is 8 mod 16, so an object can span two bitmap words.
        let mut kept = Self::default();
        if private {
            if keep.homes
                && let Some(home) = self
                    .0
                    .get(&0)
                    .map(|bits| bits & (((1u64 << 40) - 1) & !255))
                    .filter(|&v| v != 0)
            {
                kept.0.insert(0, home);
            }
            if keep.locals
                && let Some(start) = local
            {
                for at in self.objects().filter(|&at| at >= start) {
                    kept.write(frame, at, at + 16);
                    // Aggregates may end with a partial vector (e.g. a
                    // 24-byte object). Extend through consecutive defined
                    // bytes only. Never skip a hole or cross the frame end.
                    for byte in at + 16..(at + 31).min(0) {
                        if self
                            .0
                            .get(&(byte >> 6))
                            .is_none_or(|m| m & (1u64 << (byte & 63)) == 0)
                        {
                            break;
                        }
                        kept.write(frame, byte, byte + 1);
                    }
                }
            }
        }
        kept.2 = self.2.returned(&kept.0);
        *self = kept;
    }

    fn objects(&self) -> impl Iterator<Item = i32> + '_ {
        self.0
            .range(..0)
            .flat_map(|(&word, _)| [8, 24, 40, 56].map(|off| word * 64 + off))
            .filter(|&at| {
                at <= -16
                    && [at, at + 8].into_iter().all(|n| {
                        self.0
                            .get(&(n >> 6))
                            .is_some_and(|bits| (bits >> (n & 63)) & 255 == 255)
                    })
            })
    }

    pub(super) fn observe(&mut self, frame: &Frame, i: &Decoded) {
        if i.flow == Flow::Call {
            self.3 = None;
            self.2 = memory::Memory::default();
            self.0.clear();
            self.1.clear();
            return;
        }
        let [base_mem!(base, displacement, bits), src] = i.operands.as_slice() else {
            self.invalidate(i);
            return;
        };
        if i.modifier.is_some()
            || !(i.mnemonic == "mov" || slots::caller_vector_move(i.mnemonic))
            || !matches!(bits, 8 | 16 | 32 | 64 | 128)
        {
            self.invalidate(i);
            return;
        }
        let Some(lo) = frame
            .entry_base(base)
            .and_then(|x| x.checked_add(*displacement))
        else {
            self.invalidate(i);
            return;
        };
        let Some(hi) = lo.checked_add(i32::from(bits / 8)) else {
            self.invalidate(i);
            return;
        };
        self.write(frame, lo, hi);
        self.literal(lo, hi, *src);
        if i.mnemonic == "mov"
            && matches!(src, Register { bits: 64, .. })
            && *bits == 64
            && lo >= 32 - frame.size()
            && frame.owns_local(lo, hi)
            && lo.rem_euclid(8) == 0
        {
            self.3 = Some(lo);
        }
    }

    fn write(&mut self, frame: &Frame, lo: i32, hi: i32) {
        // A caller may reuse its incoming Win64 home space for local
        // objects. Require an actual store, and exclude all unwind saves,
        // including inherited saves whose code offset is zero.
        if self
            .3
            .is_some_and(|slot| provenance::overlaps(slot, lo, hi))
        {
            self.3 = None
        }
        let home = lo >= 8
            && lo < hi
            && hi <= 40
            && frame.prologue.iter().all(|c| {
                let (offset, width) = match c.op {
                    Operation::Save { offset, .. } => (offset, 8),
                    Operation::SaveXmm { offset, .. } => (offset, 16),
                    _ => return true,
                };
                let at = i64::from(offset) - i64::from(frame.size());
                i64::from(hi) <= at || i64::from(lo) >= at + width
            });
        if home || (lo >= 32 - frame.size() && frame.owns_local(lo, hi)) {
            self.2.store(lo, hi);
            for n in lo..hi {
                if self.0.len() >= 64 && !self.0.contains_key(&(n >> 6)) {
                    break;
                }
                *self.0.entry(n >> 6).or_default() |= 1u64 << (n & 63);
            }
        }
    }

    // Only the explicit memory source may use a tracked address. The
    // destination must not consume a pointer (including a partial one).
    // No fact about the loaded value or the flags is exported.
    fn arithmetic_read(&self, state: &State, i: &Decoded) -> bool {
        let [dst @ Register { bits, .. }, src @ Memory { .. }, rest @ ..] = i.operands.as_slice()
        else {
            return false;
        };
        if i.modifier.is_some() || !matches!(rest, [] | [Operand::Immediate { .. }]) {
            return false;
        }
        let eligible = if *bits == 128 {
            slots::vector_compute(i.mnemonic)
                || matches!(
                    i.mnemonic,
                    "addss"
                        | "subss"
                        | "mulss"
                        | "divss"
                        | "addsd"
                        | "subsd"
                        | "mulsd"
                        | "divsd"
                        | "minss"
                        | "maxss"
                        | "minsd"
                        | "maxsd"
                        | "comiss"
                        | "comisd"
                        | "ucomiss"
                        | "ucomisd"
                        | "cvtss2sd"
                        | "cvtsd2ss"
                        | "cvtsi2ss"
                        | "cvtsi2sd"
                        | "shufps"
                        | "shufpd"
                )
        } else {
            reg(*dst).is_some_and(|r| r != 4 && state[r] == Origin::Other)
                && matches!(
                    i.mnemonic,
                    "add"
                        | "sub"
                        | "and"
                        | "or"
                        | "xor"
                        | "adc"
                        | "sbb"
                        | "imul"
                        | "popcnt"
                        | "lzcnt"
                        | "tzcnt"
                        | "bsf"
                        | "bsr"
                )
        };
        eligible && self.covers(state, *src)
    }

    // A read-modify-write of already initialized private bytes keeps
    // them initialized. It neither creates a new output guarantee nor
    // preserves their value. invalidate() has already killed literals.
    fn initialized_update(&self, state: &State, i: &Decoded) -> bool {
        if i.modifier.is_some() {
            return false;
        }
        let dst = match (i.mnemonic, i.operands.as_slice()) {
            ("inc" | "dec" | "neg" | "not", [dst]) => dst,
            // A register bit index can select a different word. Restrict
            // this proof to an immediate inside the decoded operand.
            (
                "bts" | "btr" | "btc",
                [
                    dst @ Memory {
                        bits: width @ (16 | 32 | 64),
                        ..
                    },
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    },
                ],
            ) if *raw < u64::from(*width) => dst,
            ("add" | "sub" | "adc" | "sbb" | "and" | "or" | "xor", [dst, src])
                if matches!(src, Operand::Immediate { .. })
                    || reg(*src).is_some_and(|id| state[id] == Origin::Other) =>
            {
                dst
            }
            _ => return false,
        };
        self.covers(state, *dst)
    }

    pub(super) fn record_output(&mut self, frame: &Frame, offset: i32, bytes: u16) {
        if let Some(end) = offset.checked_add(i32::from(bytes)) {
            self.write(frame, offset, end);
        }
    }

    // A nested call's outgoing area belongs to the intermediate frame.
    // Track exact, already-read ancestor bytes separately from fresh writes.
    // No equality, value, or output guarantee can survive unknown effects.
    fn access_version(&mut self, frame: &Frame, regs: &State, src: Operand, write: bool) {
        let base_mem!(base, disp, bits) = src else {
            return;
        };
        let Some((r, _)) = integer_view(base, 64) else {
            return;
        };
        if r == 4 {
            return;
        }
        let Origin::Stack(at) = regs[r] else { return };
        if let Some(lo) = at.checked_add(disp)
            && let Some(hi) = lo.checked_add(i32::from(bits / 8))
            && hi <= 0
            && matches!(bits, 8 | 16 | 32 | 64 | 128)
            && frame.owns_local(lo, hi)
            && self.covers(regs, src)
        {
            if write {
                self.2.store(lo, hi)
            } else {
                self.2.load(lo, hi)
            }
        }
    }

    fn covers(&self, state: &State, op: Operand) -> bool {
        let base_mem!(base, displacement, bits) = op else {
            return false;
        };
        let Some((r, _)) = integer_view(base, 64) else {
            return false;
        };
        let Origin::Stack(x) = state[r] else {
            return false;
        };
        let Some(lo) = x.checked_add(displacement) else {
            return false;
        };
        matches!(bits, 8 | 16 | 32 | 64 | 128)
            && lo
                .checked_add(i32::from(bits / 8))
                .is_some_and(|hi| self.initialized(lo, hi))
    }

    fn initialized(&self, lo: i32, hi: i32) -> bool {
        (lo..hi).all(|n| {
            self.0
                .get(&(n >> 6))
                .is_some_and(|bits| bits & (1u64 << (n & 63)) != 0)
        })
    }

    fn scratch_source(&self, prefix: &[cfg::Located], state: &State) -> bool {
        let Origin::Stack(start @ 40..=135) = state[2] else {
            return false;
        };
        [0, 1, 8, 9, 10, 11]
            .iter()
            .all(|&r| state[r] == Origin::Other)
            && copy_width(prefix)
                .is_some_and(|n| start + n <= 136 && self.initialized(start, start + n))
    }

    pub(super) fn scratch_copy(
        &self,
        a: &Analyzer<'_>,
        i: &Decoded,
        prefix: &[cfg::Located],
        state: &State,
    ) -> bool {
        i.flow == Flow::Call
            && i.modifier.is_none()
            && self.scratch_source(prefix, state)
            && i.direct_target()
                .and_then(|t| u32::try_from(t).ok())
                .and_then(|t| a.forwarding_end(t).ok())
                .and_then(|t| library::import_slot(a, t))
                .is_some_and(|(_, symbol)| copy_import(symbol))
    }
}

fn copy_import(symbol: &str) -> bool {
    symbol.split_once('!').is_some_and(|(dll, name)| {
        name == "memcpy"
            && (dll.eq_ignore_ascii_case("vcruntime140.dll")
                || dll.eq_ignore_ascii_case("vcruntime140d.dll"))
    })
}

// Win64 size_t is the whole R8. Require a zero-extending literal in this
// block with only destination/source setup between it and the call.
fn copy_width(prefix: &[cfg::Located]) -> Option<i32> {
    for loc in prefix.iter().rev().take(3) {
        let i = &loc.instruction;
        if i.modifier.is_some() || i.flow != Flow::Next {
            return None;
        }
        match (i.mnemonic, i.operands.as_slice()) {
            (
                "mov",
                [
                    Register {
                        name: "r8d",
                        bits: 32,
                    },
                    Operand::Immediate {
                        raw: n @ (1 | 2 | 4 | 8),
                        encoded_bits: 32,
                        ..
                    },
                ],
            ) => return Some(*n as i32),
            (
                "mov" | "lea",
                [
                    Register {
                        name: "rcx" | "rdx",
                        bits: 64,
                    },
                    _,
                ],
            ) => continue,
            _ => return None,
        }
    }
    None
}

#[derive(Debug)]
pub(super) struct UnmodeledPointerUse {
    pub(super) mnemonic: &'static str,
    site: u32,
}
impl std::fmt::Display for UnmodeledPointerUse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "unverified callee pointer use: {}: unmodeled register use at {:#x}",
            self.mnemonic, self.site
        )
    }
}
impl std::error::Error for UnmodeledPointerUse {}

#[derive(Debug)]
pub(super) struct ReadObligation {
    mnemonic: &'static str,
    pub(super) site: u32,
    pub(super) len: u8,
    pub(super) start: i32,
    pub(super) bytes: u16,
}
impl std::fmt::Display for ReadObligation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "unverified callee pointer use: {}: uncovered access at {:#x}, entry offset {}, width {}",
            self.mnemonic, self.site, self.start, self.bytes
        )
    }
}
impl std::error::Error for ReadObligation {}

// Keep inherited facts separate from the bytes this invocation writes.
// These facts are only used by the pointer verifier, never to elide loads.
#[derive(Default)]
struct Summary {
    origin: Origin,
    writes: Inputs,
    // Definite initialization at all normal exits, including inherited bytes.
    // It can preserve a caller fact, but cannot create a new one.
    initialized: Inputs,
}

impl Summary {
    fn merge(returned: &mut Option<Self>, origin: Origin, writes: &Inputs, initialized: &Inputs) {
        if let Some(old) = returned {
            old.origin = old.origin.join(origin);
            old.writes.intersect(writes);
            old.initialized.intersect(initialized);
        } else {
            *returned = Some(Self {
                origin,
                writes: writes.clone(),
                initialized: Inputs(
                    initialized.0.clone(),
                    BTreeMap::new(),
                    initialized.2.clone(),
                    None,
                ),
            });
        }
    }
}

// Keep scalar queries from consuming the existing aggregate proof budget.
pub(super) struct Footprints<'a, 'b, 'data> {
    index: &'a RangeCompiler<'b, 'data>,
    trace: Option<&'a paired_calls::Trace>,
    pub(super) composed: bool,
    pub(super) scratch: bool,
    aggregates: usize,
    scalars: usize,
    inspections: usize,
    immutable: BTreeMap<u32, bool>,
    spills: usize,
}
impl<'a, 'b, 'data> Footprints<'a, 'b, 'data> {
    pub(super) fn opaque_relocated(&self) -> Option<&'a paired_calls::Trace> {
        self.trace.filter(|t| t.opaque_relocated)
    }
    pub(super) fn new(
        index: &'a RangeCompiler<'b, 'data>,
        trace: Option<&'a paired_calls::Trace>,
    ) -> Self {
        Self {
            index,
            trace,
            composed: false,
            scratch: false,
            aggregates: 4096,
            scalars: 4096,
            inspections: 4096,
            immutable: BTreeMap::new(),
            spills: 4096,
        }
    }
    // Demand-driven, scoped to the current image and walk. The caller
    // still needs a closed stack footprint and an unexposed local.
    pub(super) fn preserves(&self, target: u32, state: &State) -> bool {
        let mask = state
            .iter()
            .enumerate()
            .filter(|(r, v)| !matches!(*r, 0 | 1 | 2 | 8 | 9 | 10 | 11) && **v != Origin::Other)
            .fold(0u64, |m, (r, _)| m | (1u64 << r));
        self.index
            .read_only
            .summary(self.index.image_analyzer(), target)
            .is_some_and(|reads| reads & mask == 0)
    }
    fn no_writes(&mut self, target: u32) -> bool {
        if let Some(&answer) = self.immutable.get(&target) {
            return answer;
        }
        let answer = self.inspect_leaf(target).is_some();
        if self.immutable.len() < 128 {
            self.immutable.insert(target, answer);
        }
        answer
    }
    fn inspect_leaf(&mut self, target: u32) -> Option<()> {
        self.inspections = self.inspections.checked_sub(1)?;
        let g = self.index.image_analyzer().at(target).ok()?;
        if g.range.begin_rva != target
            || g.exception.is_some()
            || !g.issues.is_empty()
            || !g.unvisited.is_empty()
            || g.blocks.len() > 128
            || g.edges()
                .any(|e| e.kind == cfg::EdgeKind::Call || e.resolution != cfg::Resolution::Block)
        {
            return None;
        }
        for loc in g.instructions() {
            self.inspections = self.inspections.checked_sub(1)?;
            let i = &loc.instruction;
            if i.modifier.is_some() || i.repeat_width().is_some() {
                return None;
            }
            match i.flow {
                Flow::Return if i.mnemonic == "ret" && i.operands.is_empty() => {}
                Flow::Jump | Flow::Conditional if i.direct_target().is_some() => {}
                Flow::Next if !matches!(i.mnemonic, "push" | "pop" | "enter" | "leave") => {}
                _ => return None,
            }
        }
        let body = ir::lift_independent(&g).ok()?;
        if body.blocks.len() != g.blocks.len()
            || !body.blocks.values().all(|b| {
                b.ordered_effects()
                    .all(|(_, _, e)| matches!(e, ir::MemoryEffect::Read { .. }))
            })
        {
            return None;
        }
        Some(())
    }
    pub(super) fn spill_boundary(&mut self, target: u32) -> Option<i32> {
        self.spills = self.spills.checked_sub(1)?;
        self.index
            .private_cache
            .boundary(self.index, target, &mut self.spills)
    }
    fn boundary(&mut self, target: u32, inputs: &Inputs, frame: &Frame) -> Option<i32> {
        let budget = if frame.usable() >= 48 && inputs.objects().next().is_some() {
            &mut self.aggregates
        } else {
            &mut self.scalars
        };
        *budget = budget.checked_sub(1)?;
        self.index
            .private_cache
            .boundary(self.index, target, budget)
    }
}

pub(super) fn bounded_call(
    a: &Analyzer<'_>,
    frame: &Frame,
    loc: &cfg::Located,
    regs: &State,
    budget: &mut usize,
    (inputs, spills, incoming, binding, count, counted_tail): (
        &mut Inputs,
        &super::origins::Spills,
        &Restores,
        Option<u32>,
        Option<u8>,
        bool,
    ),
    footprints: Option<&mut Footprints<'_, '_, '_>>,
) -> Result<Origin> {
    let call = &loc.instruction;
    let spill = inputs.3.take();
    let depth = Depth {
        scratch: footprints.as_ref().is_some_and(|fp| fp.scratch),
        count,
        pair: footprints
            .as_ref()
            .and_then(|p| p.trace)
            .filter(|_| spills.is_empty() && incoming.is_empty())
            .map(|trace| (loc.rva, trace)),
        compiler: footprints.as_ref().map(|p| p.index),
        objects: footprints.as_ref().map(|p| &p.index.objects),
        incoming: (!incoming.is_empty()).then_some(incoming),
        fields: (!spills.is_empty()).then_some(spills),
        ..Depth::default()
    };
    let mut result = invoke(a, frame, (loc, binding), regs, budget, inputs, depth)?;
    // An equal but unknown reload may alias other memory. Do not let
    // object summaries or a footprint restore facts across that consumer.
    if let Some((pc, trace)) = depth.pair
        && trace
            .records
            .borrow()
            .iter()
            .any(|r| r.call_rva == pc && r.opaque_guard.is_some())
    {
        *inputs = Inputs::default();
        return Ok(result.origin);
    }
    // Only supplement a successful walk. An effect summary never waives
    // the original instruction, initialization or escape checks.
    if spills.is_empty()
        && incoming.is_empty()
        && let Some(cache) = depth.objects
        && let Some(target) = call.direct_target().and_then(|x| u32::try_from(x).ok())
    {
        cache.apply(a, target, frame, regs, inputs, &mut result);
    }
    // Only a direct call has walked every explicit argument. Never carry
    // facts in the same storage region as a passed pointer across it.
    let keep = Retained::for_call(regs, call.direct_target().is_some());
    // Passing a local address normally invalidates the entire region.
    // Recover only bytes that survived the checked argument walk on
    // every return AND fall above the closed stack-argument footprint.
    let checked_local = !keep.locals
        && [0, 10, 11].iter().all(|&r| regs[r] == Origin::Other)
        && [1, 2, 8, 9]
            .iter()
            .all(|&r| matches!(regs[r], Origin::Other | Origin::Stack(_)))
        && !result.initialized.0.is_empty();
    let mut read_only = false;
    let reserved = footprints.and_then(|proofs| {
        if !(keep.locals || checked_local)
            || frame.usable() < 32
            || inputs.0.range(..0).next().is_none()
        {
            return None;
        }
        let target = u32::try_from(call.direct_target()?).ok()?;
        let n = proofs.boundary(target, inputs, frame).or_else(|| {
            // A discovered, verified frameless leaf with no stack operands
            // and no writes cannot consume or mutate an outgoing scalar.
            if !keep.locals
                || !spills.is_empty()
                || !incoming.is_empty()
                || spill != Some(32 - frame.size())
            {
                return None;
            }
            let g = a.at(target).ok()?;
            (independent::frameless(a, &g, true) && proofs.no_writes(target)).then_some(32)
        })?;
        let offset = n.checked_sub(frame.size())?;
        if spill == Some(offset)
            && keep.locals
            && spills.is_empty()
            && incoming.is_empty()
            && n >= 32
            && n.checked_add(8)? <= frame.usable() as i32
            && (offset..offset + 8).any(|at| {
                inputs
                    .0
                    .get(&(at >> 6))
                    .is_some_and(|bits| bits & (1 << (at & 63)) != 0)
            })
            && !inputs.objects().any(|at| at == offset)
        {
            // The summary can establish transitive noninterference only
            // for this exact spill, never a prior call's output.
            read_only =
                proofs.no_writes(target) || (proofs.composed && proofs.preserves(target, regs));
        }
        Some(n)
    });
    // A counted tail is a closed walk. Inspect just the direct callee's
    // guarded frame using this walk's budget. Re-entering the footprint
    // cache here could restart a proof on the same call cycle.
    let reserved = reserved.or_else(|| {
        if !counted_tail
            || !keep.locals
            || !spills.is_empty()
            || !incoming.is_empty()
            || frame.usable() < 32
            || inputs.0.range(..0).next().is_none()
        {
            return None;
        }
        let target = u32::try_from(call.direct_target()?).ok()?;
        tail::guarded_private(a, target, budget)
    });
    if checked_local {
        // Limit the local proof to bytes present on every checked exit.
        // Homes keep their independent Win64 ownership rule.
        inputs.0.retain(|word, bits| {
            if *word < 0 {
                *bits &= result.initialized.0.get(word).copied().unwrap_or(0);
            }
            *bits != 0
        });
    }
    // An actual access on every path distinguishes an object at the
    // outgoing boundary from incidental setup. Require the entire stack
    // footprint to be closed and retain only previously initialized bytes.
    let mut borrowed = Inputs::default();
    if checked_local
        && let Some(n) = reserved
        && n >= 32
        && n <= frame.usable() as i32
        && frame.size() % 16 == 8
    {
        let start = n - frame.size();
        for (word, bits) in result.initialized.2.uses() {
            let mut shared = bits & inputs.0.get(&word).copied().unwrap_or_default();
            while shared != 0 {
                let at = word * 64 + shared.trailing_zeros() as i32;
                if at >= start && at < 0 && frame.owns_local(at, at + 1) {
                    borrowed.write(frame, at, at + 1);
                }
                shared &= shared - 1;
            }
        }
    }
    // Contract-backed bytes live above this function's return address.
    // Only carry existing initialization through a closed, disjoint
    // direct call or a successful walk retaining those bytes at all exits.
    if call.direct_target().is_some()
        && spills.is_empty()
        && incoming.is_empty()
        && [0, 10, 11].iter().all(|&r| regs[r] == Origin::Other)
    {
        let isolated = [1, 2, 8, 9].iter().all(|&r| regs[r] == Origin::Other)
            && inputs
                .0
                .range(0..=2)
                .any(|(&word, &bits)| word > 0 || bits >> 40 != 0)
            && depth.compiler.is_some_and(|index| {
                call.direct_target()
                    .and_then(|t| u32::try_from(t).ok())
                    .and_then(|target| index.private_cache.boundary(index, target, &mut 1024))
                    .is_some_and(|end| end <= frame.usable() as i32)
            });
        for (&word, &bits) in inputs.0.range(0..=2) {
            let mask = match word {
                0 => u64::MAX << 40,
                1 => u64::MAX,
                _ => 255,
            };
            let preserved = if isolated {
                bits
            } else {
                bits & result.initialized.0.get(&word).copied().unwrap_or_default()
            };
            if preserved & mask != 0 {
                *borrowed.0.entry(word).or_default() |= preserved & mask
            }
        }
    }
    inputs.apply_boundary(
        frame,
        Retained {
            locals: keep.locals || checked_local,
            homes: keep.homes,
        },
        reserved,
        read_only,
    );
    inputs.include(&borrowed);
    inputs.include(&result.writes);
    inputs.2 = result.initialized.2.returned(&inputs.0);
    Ok(result.origin)
}

type Restores = BTreeMap<u32, (usize, Origin)>;
#[derive(Clone, Copy, Default)]
struct Depth<'a> {
    scratch: bool,
    // Only the direct invocation may use its caller's stabilized count.
    count: Option<u8>,
    pair: Option<(u32, &'a paired_calls::Trace)>,
    root_call: Option<u32>,
    path: [Option<(u32, u32)>; 4],
    compiler: Option<&'a RangeCompiler<'a, 'a>>,
    objects: Option<&'a ObjectCache>,
    incoming: Option<&'a Restores>,
    fields: Option<&'a super::origins::Spills>,
    calls: usize,
    transfers: usize,
    interior: bool,
    // Displacement at the outgoing call and origin in the ancestor.
    argument: Option<&'a memory::Memory>,
}

// Check both sides of one Win64 stack argument. The caller owns the
// slot through the call, the receiver sees it eight bytes higher at
// entry. No other access, dynamic stack base, tail or frame escape.
fn transfer_slot(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    offset: i32,
    store: Option<u32>,
    budget: &mut usize,
) -> Result<(u32, usize)> {
    ensure!(offset >= 32, "argument overlaps home");
    let mut accesses = scan_slot(a, g, offset, store, budget, false)?;
    ensure!(accesses.len() == 1, "ambiguous pointer argument");
    accesses.pop().context("missing argument transfer")
}

// A compiler-generated stack probe belongs to the prologue. The complete
// helper preserves the argument registers and touches only memory below
// this invocation. Require its original, unique continuation and the
// matching unwind allocation before carrying a pointer across it.
fn callee_probe(a: &Analyzer<'_>, g: &cfg::Graph) -> Option<(Frame, allocate::Probe)> {
    let entry = g.range.begin_rva;
    let first = g.blocks.first()?;
    if first.begin_rva != entry
        || first.instructions.last()?.instruction.flow != Flow::Call
        || g.origin != cfg::Origin::Runtime
        || g.exception.is_some()
        || !g.issues.is_empty()
    {
        return None;
    }
    let row = a.map().lookup(entry)?;
    let u = row.unwind.as_ref()?;
    let end = entry.checked_add(u32::from(u.prologue_size))?;
    if row.range.begin_rva != entry
        || row.range.end_rva != g.range.end_rva
        || first.end_rva >= end
        || u.chain.is_some()
        || u.handler_rva.is_some()
    {
        return None;
    }
    let probe = joined::region_probe(a, g)?;
    // This fallback is for a helper whose complete encoding is known
    // but whose instructions cannot be lifted (e.g. BND branches).
    // Keep the ordinary callee analysis for decodable implementations.
    let helper = u32::try_from(first.instructions.last()?.instruction.direct_target()?).ok()?;
    let helper = a.forwarding_end(helper).ok()?;
    // A helper with no runtime row can also be rejected outright by
    // discovery. In both cases region_probe already verified every byte.
    if a.at(helper).is_ok_and(|body| body.issues.is_empty()) {
        return None;
    }
    if !first.edges.iter().any(|e| {
        e.kind == cfg::EdgeKind::Continuation
            && e.from_rva == probe.call
            && e.resolution == cfg::Resolution::Block
            && e.target_rva == Some(i64::from(probe.subtract))
    }) || g.edges().any(|e| {
        e.target_rva
            .is_some_and(|pc| (i64::from(entry)..i64::from(end)).contains(&pc))
            && !(e.kind == cfg::EdgeKind::Continuation
                && e.from_rva == probe.call
                && e.target_rva == Some(i64::from(probe.subtract)))
    }) {
        return None;
    }
    let frame = super::decode(g, u, Some(probe), false).ok()?;
    (frame.allocation == probe.bytes).then_some((frame, probe))
}

// Offsets 0..32 denote register homes in the incoming shadow space.
// A home may be dead. Each exact reload restores its entry origin.
pub(super) fn scan_slot(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    offset: i32,
    store: Option<u32>,
    budget: &mut usize,
    verified_chain: bool,
) -> Result<Vec<(u32, usize)>> {
    scan_object(a, g, offset, store, budget, verified_chain, (None, None))
}

// A nonvolatile home save does not adjust RSP. It may precede an
// argument spill, but may never overlap the field being certified.
fn separate_save(i: &Decoded, slot: i32) -> bool {
    i.mnemonic == "mov"
        && i.modifier.is_none()
        && matches!(i.operands.as_slice(),[base_mem!("rsp",d,64),Register{name:"rbx"|"rbp"|"rsi"|"rdi"|"r12"|"r13"|"r14"|"r15",bits:64}] if matches!(*d,8|16|24|32) && *d!=slot)
}
fn scan_object(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    offset: i32,
    store: Option<u32>,
    budget: &mut usize,
    verified_chain: bool,
    (cache, local): (Option<&ObjectCache>, Option<&RangeCompiler<'_, '_>>),
) -> Result<Vec<(u32, usize)>> {
    let root = g.range.begin_rva;
    let home = offset < 32;
    ensure!(
        (if local.is_some() {
            (32..=65528).contains(&offset)
        } else {
            (0..=120).contains(&offset)
        }) && offset % 8 == 0
            && g.exception.is_none()
            && g.origin == cfg::Origin::Runtime,
        "unverified argument frame"
    );
    let record = a
        .map()
        .lookup(root)
        .filter(|owner| {
            owner.range.begin_rva == root
                && (owner.range.end_rva == g.range.end_rva
                    || (home && verified_chain && owner.range.end_rva < g.range.end_rva))
        })
        .context("split argument frame")?;
    let unwind = record.unwind.as_ref().context("missing argument frame")?;
    ensure!(
        unwind.chain.is_none() && unwind.handler_rva.is_none() && !super::captures_entry(g),
        "inherited argument frame"
    );
    let probed = home.then(|| callee_probe(a, g)).flatten();
    let (frame, body, probe) = if let Some((frame, p)) = probed {
        (
            frame,
            root.checked_add(u32::from(unwind.prologue_size))
                .context("probe end")?,
            Some(p),
        )
    } else {
        let (frame, body) = super::call_frame(g, unwind, None, false)?;
        (frame, body, None)
    };
    ensure!(
        (home || frame.frame_pointer.is_none())
            && frame.size() % 16 == 8
            && body - root == u32::from(unwind.prologue_size),
        "dynamic argument frame"
    );
    let slot = if store.is_some() {
        ensure!(
            local.is_some() || offset + 8 <= frame.usable() as i32,
            "argument overlaps saves"
        );
        offset
    } else {
        frame
            .size()
            .checked_add(offset + 8)
            .context("argument overflow")?
    };
    if local.is_some() {
        let at = slot.checked_sub(frame.size()).context("spill offset")?;
        let private = frame.owns_local(at, at + 8);
        let home = (8..=32).contains(&at)
            && frame.prologue.iter().all(|c| {
                let (start, width) = match c.op {
                    Operation::Save { offset, .. } => (offset, 8),
                    Operation::SaveXmm { offset, .. } => (offset, 16),
                    _ => return true,
                };
                let s = i64::from(start) - i64::from(frame.size());
                s + width <= i64::from(at) || i64::from(at) + 8 <= s
            });
        ensure!(
            (private || home)
                && store.is_some_and(|pc| pc >= body)
                && g.issues.is_empty()
                && g.edges().all(|e| e.target_rva != Some(i64::from(root))),
            "unverified private spill"
        );
    }
    let mut access = Vec::new();
    let mut saved = false;
    let mut adjusted = false;
    for b in &g.blocks {
        *budget = budget
            .checked_sub(b.instructions.len() + 1)
            .context("argument frame budget")?;
        ensure!(
            b.edges.iter().all(|e| e.kind == cfg::EdgeKind::Call
                || e.resolution == cfg::Resolution::Block
                    && (e.target_rva.is_some_and(|pc| pc >= i64::from(body))
                        || probe.is_some_and(|p| e.from_rva == p.call
                            && e.kind == cfg::EdgeKind::Continuation
                            && e.target_rva == Some(i64::from(p.subtract))))),
            "open argument frame"
        );
        let code: Vec<_> = b.instructions.iter().map(|l| &l.instruction).collect();
        let end = match code.last().context("empty argument block")?.flow {
            Flow::Return => frame.epilogue(&code)?,
            Flow::Trap => bail!("argument trap"),
            Flow::Call
                if probe
                    .is_some_and(|p| b.instructions.last().is_some_and(|l| l.rva == p.call)) =>
            {
                code.len()
            }
            Flow::Call => {
                if let Some(index) = local {
                    let target = code
                        .last()
                        .and_then(|i| i.direct_target())
                        .and_then(|x| u32::try_from(x).ok())
                        .context("unknown spill boundary")?;
                    let end = index
                        .private_cache
                        .boundary(index, target, budget)
                        .context("open spill boundary")?;
                    ensure!(
                        end <= slot && end <= frame.usable() as i32,
                        "outgoing spill overlap"
                    );
                }
                ensure!(
                    frame.usable() >= 32
                        && b.edges
                            .iter()
                            .any(|e| e.kind == cfg::EdgeKind::Continuation),
                    "open argument call"
                );
                code.len()
            }
            _ => code.len(),
        };
        for (pos, loc) in b.instructions[..end].iter().enumerate() {
            if loc.rva < body {
                if probe.is_some_and(|p| {
                    loc.rva == p.call
                        || loc.rva == p.subtract
                        || (loc.rva.checked_add(u32::from(loc.instruction.len)) == Some(p.call)
                            && loc.instruction.mnemonic == "mov")
                }) {
                    adjusted = true;
                    continue;
                }
                ensure!(b.begin_rva == root, "split argument setup");
                if !home && store.is_none() {
                    ensure!(
                        !matches!(loc.instruction.operands.get(1), Some(Memory { .. })),
                        "argument accessed in setup"
                    );
                }
                if home {
                    if !adjusted && separate_save(&loc.instruction, offset + 8) {
                        continue;
                    }
                    if let Some(w) = super::argument(loc, None) {
                        ensure!(!adjusted, "late argument save");
                        if w.entry_offset == offset + 8 {
                            ensure!(!saved && w.bytes == 8, "ambiguous argument home");
                            saved = true;
                        }
                    } else {
                        let i = &loc.instruction;
                        ensure!(
                            (matches!(i.mnemonic, "push" | "sub")
                                && i.operands.iter().all(|op| !matches!(op, Memory { .. })))
                                || (frame.frame_pointer.is_some()
                                    && i.mnemonic == "lea"
                                    && matches!(
                                        i.operands.as_slice(),
                                        [Register { name: "rbp", .. }, base_mem!("rsp", _, _)]
                                    )),
                            "unverified home setup"
                        );
                        adjusted = true;
                    }
                }
                continue;
            }
            let i = &loc.instruction;
            ensure!(
                i.flow != Flow::Next
                    || cfg::preserves_frame(i)
                    || matches!(
                        i.mnemonic,
                        "mov"
                            | "lea"
                            | "movzx"
                            | "movsx"
                            | "movsxd"
                            | "movaps"
                            | "movups"
                            | "movdqa"
                            | "movdqu"
                    ) && i.operands.len() == 2
                        && i.modifier.is_none()
                    || (i.modifier.is_none()
                        && i.repeat_width().is_none()
                        && !matches!(i.mnemonic, "push" | "pop" | "leave" | "enter")
                        && ir::lowering::pattern(loc.rva, i, false).is_ok_and(|p| !p
                            .results
                            .contains_key(&ir::Location::Rsp)
                            && p.definitions.iter().all(|d| d.op.memory_effect().is_none()
                                || slots::memory_operand(i).is_some()))),
                "dynamic argument stack"
            );
            for op in &i.operands {
                match *op {
                    Register {
                        name: "rsp" | "esp" | "sp" | "spl",
                        ..
                    }
                    | Memory {
                        index: Some("rsp" | "esp"),
                        ..
                    } => bail!("escaped argument stack"),
                    Register {
                        name: "rbp" | "ebp" | "bp" | "bpl",
                        ..
                    }
                    | Memory {
                        index: Some("rbp" | "ebp"),
                        ..
                    } if frame.frame_pointer.is_some() => bail!("escaped frame pointer"),
                    Memory {
                        base: Some(name), ..
                    } if matches!(name, "rsp" | "esp")
                        || (frame.frame_pointer.is_some() && matches!(name, "rbp" | "ebp")) =>
                    {
                        let base_mem!(base, rel, bits) = *op else {
                            bail!("indexed argument access")
                        };
                        let disp = frame
                            .entry_base(base)
                            .and_then(|bias| bias.checked_add(frame.size()))
                            .and_then(|bias| bias.checked_add(rel))
                            .context("frame displacement overflow")?;
                        if i.mnemonic == "lea"
                            && (home || local.is_some())
                            && let Some(cache) = cache
                            && cache.disjoint_borrow(a, &b.instructions[pos..end], disp, slot)
                        {
                            continue;
                        }
                        ensure!(bits > 0 && i.mnemonic != "lea", "address of argument stack");
                        if i64::from(disp) >= i64::from(slot) + 8
                            || i64::from(disp) + i64::from(bits / 8) <= i64::from(slot)
                        {
                            continue;
                        }
                        if local.is_some() {
                            ensure!(
                                base == "rsp"
                                    && bits == 64
                                    && disp == slot
                                    && i.mnemonic == "mov"
                                    && i.modifier.is_none(),
                                "overlapping private spill"
                            );
                            let operand = match i.operands.as_slice() {
                                [dst @ Register { bits: 64, .. }, Memory { .. }] => *dst,
                                [Memory { .. }, src @ Register { bits: 64, .. }] => {
                                    saved |= store == Some(loc.rva);
                                    *src
                                }
                                _ => bail!("ambiguous private spill"),
                            };
                            ensure!(
                                reg(operand).is_some_and(|r| r != 4),
                                "invalid spill register"
                            );
                            continue;
                        }
                        let regop = match (store, i.operands.as_slice()) {
                            (Some(pc), [Memory { .. }, src @ Register { bits: 64, .. }])
                                if pc == loc.rva =>
                            {
                                *src
                            }
                            (None, [dst @ Register { bits: 64, .. }, Memory { .. }]) => *dst,
                            _ => bail!("overlapping pointer argument"),
                        };
                        let id = reg(regop).context("argument register")?;
                        ensure!(
                            (access.is_empty() || (store.is_none() && access.len() < 64))
                                && id != 4
                                && i.mnemonic == "mov"
                                && i.modifier.is_none()
                                && disp == slot
                                && bits == 64,
                            "ambiguous pointer argument"
                        );
                        access.push((loc.rva, id));
                    }
                    _ => {}
                }
            }
        }
    }
    ensure!((!home && local.is_none()) || saved, "missing argument home");
    Ok(access)
}

// A pointer field belongs to the original caller. Keep it immutable for
// the complete call tree. A partial read cannot be treated as a scalar,
// and a store would invalidate the caller's spill map on return.
fn field_load(
    fields: &super::origins::Spills,
    state: &State,
    i: &Decoded,
) -> Result<Option<(usize, Origin)>> {
    if i.mnemonic == "lea" || i.mnemonic == "nop" || i.is_prefetch() {
        return Ok(None);
    }
    for &op in &i.operands {
        let Memory { .. } = op else { continue };
        if independent_address(op, state) {
            continue;
        }
        let base_mem!(base, disp, bits) = op else {
            bail!("indexed pointer field access")
        };
        let (r, _) = integer_view(base, 64).context("unknown pointer field base")?;
        let Origin::Stack(x) = state[r] else {
            bail!("ambiguous pointer field base")
        };
        ensure!(
            matches!(bits, 8 | 16 | 32 | 64 | 128),
            "unknown pointer field width"
        );
        let lo = x.checked_add(disp).context("pointer field overflow")?;
        let hi = lo
            .checked_add(i32::from(bits / 8))
            .context("pointer field end")?;
        if let Some((&slot, &origin)) = fields.range(..hi).next_back()
            && provenance::overlaps(slot, lo, hi)
        {
            let [dst @ Register { bits: 64, .. }, Memory { .. }] = i.operands.as_slice() else {
                bail!("pointer field write or partial use")
            };
            let id = reg(*dst).context("noninteger pointer reload")?;
            ensure!(
                slot == lo
                    && bits == 64
                    && id != 4
                    && i.flow == Flow::Next
                    && i.mnemonic == "mov"
                    && i.modifier.is_none()
                    && matches!(origin, Origin::Stack(_)),
                "unverified pointer field reload"
            );
            return Ok(Some((id, origin)));
        }
        ensure!(
            !matches!(i.mnemonic, "bt" | "bts" | "btr" | "btc"),
            "variable bit address near pointer field"
        );
    }
    Ok(None)
}

fn invoke(
    a: &Analyzer<'_>,
    frame: &Frame,
    (loc, binding): (&cfg::Located, Option<u32>),
    regs: &State,
    budget: &mut usize,
    inputs: &Inputs,
    depth: Depth<'_>,
) -> Result<Summary> {
    let call = &loc.instruction;
    let mut initial = [Origin::Other; 16];
    for r in [1, 2, 8, 9] {
        initial[r] = regs[r]
    }
    if depth.fields.is_some() {
        for r in [0, 10, 11] {
            initial[r] = regs[r];
        }
    }
    if depth.argument.is_none()
        && depth.incoming.is_none()
        && (initial.iter().all(|v| *v == Origin::Other)
            || (depth.fields.is_none() && independent_slot(a, loc, regs)))
    {
        return Ok(Summary::default());
    }
    let target = call
        .direct_target()
        .and_then(|x| u32::try_from(x).ok())
        .or(binding)
        .context("indirect call with stack argument")?;
    // A static register binding permits a checked callee walk. It does
    // not authorize a paired reload or a direct-call encoding.
    let depth = if binding.is_some() {
        Depth {
            pair: None,
            ..depth
        }
    } else {
        depth
    };
    follow(a, frame, target, initial, budget, inputs, depth)
}

// A declaration supplies the ABI only. Never read a live IAT pointer,
// forward a result, or infer a write to an output buffer.
fn independent_slot(a: &Analyzer<'_>, loc: &cfg::Located, state: &State) -> bool {
    let i = &loc.instruction;
    let [base_mem!("rip", displacement, 64)] = i.operands.as_slice() else {
        return false;
    };
    if i.flow != Flow::Call || i.modifier.is_some() || i.len != 6 {
        return false;
    }
    loc.rva
        .checked_add(6)
        .and_then(|pc| pc.checked_add_signed(*displacement))
        .and_then(|slot| a.imports().get(&slot))
        .is_some_and(|symbol| independent_import(symbol, state))
}

fn independent_import(symbol: &str, state: &State) -> bool {
    let Some((dll, name)) = symbol.split_once('!') else {
        return false;
    };
    match (dll.to_ascii_lowercase().as_str(), name) {
        ("api-ms-win-crt-utility-l1-1-0.dll" | "ucrtbase.dll" | "msvcrt.dll", "rand")
        | (
            "kernel32.dll",
            "GetLastError"
            | "GetCurrentProcessId"
            | "GetCurrentThreadId"
            | "GetTickCount"
            | "GetTickCount64"
            | "GetCurrentProcess"
            | "GetCurrentThread",
        )
        | ("baselib.dll", "?Baselib_Thread_GetCurrentThreadId@il2cpp_baselib@@YA_JXZ") => true,
        _ => independent_allocation(symbol, state),
    }
}

// Only declared Win64 CRT allocators with a fresh-or-null return.
// A stale argument register outside the signature does not pass a
// pointer to the allocator. Do not infer any initialized output bytes.
fn independent_allocation(symbol: &str, state: &State) -> bool {
    let Some((dll, name)) = symbol.split_once('!') else {
        return false;
    };
    if !matches!(
        dll.to_ascii_lowercase().as_str(),
        "api-ms-win-crt-heap-l1-1-0.dll" | "ucrtbase.dll" | "msvcrt.dll"
    ) {
        return false;
    }
    let count = match name {
        "malloc" => 1,
        "calloc" | "_aligned_malloc" => 2,
        "_aligned_offset_malloc" => 3,
        _ => return false,
    };
    [1, 2, 8][..count]
        .iter()
        .all(|&r| state[r] == Origin::Other)
}

// An inferred adapter can preserve the lifetime of a disjoint ancestor
// object only when it does not touch the stack or any nonvolatile register.
// Its final jump must have an independently recorded destination.
fn register_adapter(a: &Analyzer<'_>, target: u32) -> bool {
    let Ok(g) = a.at(target) else {
        return false;
    };
    let [b] = g.blocks.as_slice() else {
        return false;
    };
    let Some((last, setup)) = b.instructions.split_last() else {
        return false;
    };
    if g.range.begin_rva != target
        || !g.issues.is_empty()
        || g.exception.is_some()
        || b.begin_rva != target
        || b.end_rva != g.range.end_rva
        || setup.len() > 8
        || last.instruction.flow != Flow::Jump
        || last.instruction.mnemonic != "jmp"
        || last.instruction.modifier.is_some()
    {
        return false;
    }
    let scratch = |op: Operand| reg(op).is_some_and(|r| matches!(r, 0 | 1 | 2 | 8..=11));
    setup.iter().all(|l| {
        let i = &l.instruction;
        i.flow == Flow::Next
            && i.modifier.is_none()
            && match (i.mnemonic, i.operands.as_slice()) {
                ("mov", [dst @ Register { bits: 32 | 64, .. }, src]) => {
                    scratch(*dst) && (scratch(*src) || matches!(src, Operand::Immediate { .. }))
                }
                ("lea", [dst @ Register { bits: 64, .. }, base_mem!("rip", _, _)]) => scratch(*dst),
                _ => false,
            }
    }) && last
        .instruction
        .direct_target()
        .and_then(|v| u32::try_from(v).ok())
        .is_some_and(|v| {
            a.map().lookup(v).is_some_and(|row| {
                row.range.begin_rva == v && row.unwind.as_ref().is_some_and(|u| u.chain.is_none())
            })
        })
}

// A byte/word argument setup leaves the old pointer's upper bits live.
// Follow those bits on every branch until a full definition, a return
// (Win64 integer arguments are volatile), or a checked direct callee.
// This is a use proof only. Never export a value or simplify a load.
fn narrow_argument(
    i: &Decoded,
    state: &State,
    next: u32,
    budget: &mut usize,
    mut fetch: impl FnMut(u32) -> Option<Decoded>,
) -> Option<usize> {
    let [
        Register {
            name,
            bits: width @ (8 | 16),
        },
        Operand::Immediate { .. } | Memory { .. },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    let (r, 0) = integer_view(name, *width)? else {
        return None;
    };
    if i.mnemonic != "mov"
        || i.modifier.is_some()
        || !matches!(r, 1 | 2 | 8 | 9)
        || state[r] == Origin::Other
    {
        return None;
    }
    let mask = 1u64 << r;
    let mut pending = vec![next];
    let mut seen = BTreeSet::new();
    while let Some(pc) = pending.pop() {
        if !seen.insert(pc) {
            continue;
        }
        if seen.len() > 64 {
            return None;
        }
        *budget = budget.checked_sub(1)?;
        let op = fetch(pc)?;
        if op.modifier.is_some() {
            return None;
        }
        let end = pc.checked_add(u32::from(op.len))?;
        match op.flow {
            Flow::Return if op.mnemonic == "ret" && op.operands.is_empty() => continue,
            // For a partial load, demand a complete overwrite before calls.
            Flow::Call if matches!(i.operands.last(), Some(Memory { .. })) => return None,
            Flow::Jump | Flow::Conditional | Flow::Call => {
                if op.flow == Flow::Conditional {
                    if structural::effects(&op).0 & mask != 0 {
                        return None;
                    }
                    pending.push(end);
                }
                pending.push(u32::try_from(op.direct_target()?).ok()?);
                continue;
            }
            Flow::Next => {}
            _ => return None,
        }
        // A backedge to this same byte load only rewrites the low lane.
        // Its address must not depend on the stale high bits. The ordinary
        // walk still checks initialization at every iteration.
        if end == next
            && op == *i
            && let [_, base_mem!(base, _, _)] = i.operands.as_slice()
            && integer_view(base, 64)?.0 != r
        {
            continue;
        }
        let (uses, defs) = structural::effects(&op);
        let low_only = match (op.mnemonic, op.operands.as_slice()) {
            (
                "shr",
                [
                    dst @ Register { bits: 32 | 64, .. },
                    Operand::Immediate { .. },
                ],
            ) => matches!(i.operands.last(), Some(Memory { .. })) && reg(*dst)? != r,
            ("movzx" | "movsx", [Register { bits: 32 | 64, .. }, Register { name, bits }]) => {
                *bits <= *width && integer_view(name, *bits) == Some((r, 0))
            }
            ("push" | "pop", [arg @ Register { bits: 64, .. }]) => {
                reg(*arg).is_some_and(|id| id != r)
            }
            _ => false,
        };
        if uses & mask != 0 && !low_only {
            return None;
        }
        if defs & mask == 0 {
            pending.push(end)
        }
    }
    Some(r)
}

// The count belongs only to the original R8D at this call. In particular,
// reject partial writes and implicit clobbers. A successful endpoint setup
// consumes the count, so it cannot be reused after a later call or backedge.
fn preserves_count(i: &Decoded) -> bool {
    if i.modifier.is_some() {
        return false;
    }
    if matches!(i.flow, Flow::Conditional | Flow::Jump) {
        return i.mnemonic.starts_with('j');
    }
    if i.flow != Flow::Next {
        return false;
    }
    match (i.mnemonic, i.operands.first()) {
        ("push" | "cmp" | "test" | "nop", _) => true,
        (
            "mov" | "movsxd" | "lea" | "shr" | "add" | "sub" | "and" | "movzx" | "movsx",
            Some(dst),
        ) => matches!(dst, Memory { .. }) || reg(*dst).is_some_and(|r| r != 8),
        _ => false,
    }
}

// RDX points to a private buffer and R8D is its stabilized element
// count. Follow MOVSXD through a short straight-line schedule to
// LEA end,[rdx + temp*2]. Keep every intervening memory check.
fn word_endpoint(
    prefix: &[cfg::Located],
    state: &State,
    base: Origin,
    n: u8,
) -> Option<(usize, Origin)> {
    let Origin::Stack(at) = base else { return None };
    if at >= 0 || n > 16 || state[2] != base || state[8] != Origin::Other {
        return None;
    }
    let (lea, prior) = prefix.split_last()?;
    let i = &lea.instruction;
    if i.mnemonic != "lea" || i.modifier.is_some() || i.flow != Flow::Next {
        return None;
    }
    let [
        dst @ Register { bits: 64, .. },
        Memory {
            base: Some("rdx"),
            index: Some(index),
            scale: 2,
            displacement: 0,
            address_bits: 64,
            segment: None,
            ..
        },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    let temp = integer_view(index, 64)?.0;
    let out = reg(*dst)?;
    if matches!(out, 2 | 4 | 8) || matches!(temp, 2 | 4 | 8) {
        return None;
    }
    let mut next = lea.rva;
    for loc in prior.iter().rev().take(5) {
        let d = &loc.instruction;
        if loc.rva.checked_add(u32::from(d.len))? != next {
            return None;
        }
        next = loc.rva;
        if d.modifier.is_some() || d.flow != Flow::Next {
            return None;
        }
        match (d.mnemonic, d.operands.as_slice()) {
            (
                "movsxd",
                [
                    v @ Register { bits: 64, .. },
                    Register {
                        name: "r8d",
                        bits: 32,
                    },
                ],
            ) if reg(*v) == Some(temp) => {
                let end = at.checked_add(2 * i32::from(n))?;
                return (end <= 0).then_some((out, Origin::Stack(end)));
            }
            ("mov", [v @ Register { bits: 32 | 64, .. }, Memory { .. }])
                if reg(*v).is_some_and(|r| r != temp && !matches!(r, 2 | 4 | 8)) => {}
            ("and", [Memory { .. }, Operand::Immediate { .. }]) => {}
            _ => return None,
        }
    }
    None
}
fn byte_endpoint(
    pair: &[cfg::Located],
    state: &State,
    base: Origin,
    n: u8,
) -> Option<(usize, Origin)> {
    let [load, add] = pair else {
        return None;
    };
    let a = &load.instruction;
    let b = &add.instruction;
    if a.mnemonic != "movsxd"
        || b.mnemonic != "add"
        || a.modifier.is_some()
        || b.modifier.is_some()
        || load.rva.checked_add(u32::from(a.len))? != add.rva
        || state[8] != Origin::Other
        || state[2] != base
    {
        return None;
    }
    let [
        dst @ Register { bits: 64, .. },
        Register {
            name: "r8d",
            bits: 32,
        },
    ] = a.operands.as_slice()
    else {
        return None;
    };
    let [
        out @ Register { bits: 64, .. },
        Register {
            name: "rdx",
            bits: 64,
        },
    ] = b.operands.as_slice()
    else {
        return None;
    };
    let r = reg(*dst)?;
    let Origin::Stack(at @ 8..=39) = base else {
        return None;
    };
    let end = at.checked_add(i32::from(n))?;
    (dst == out && !matches!(r, 2 | 4 | 8) && end <= 40).then_some((r, Origin::Stack(end)))
}

// Only a full-width equality test of two exact stack offsets with its
// adjacent branch can rule out a successor. No code is removed.
fn home_comparison(rest: &[cfg::Located], state: &State) -> Option<bool> {
    let [cmp, jump] = rest else {
        return None;
    };
    let a = &cmp.instruction;
    let b = &jump.instruction;
    if a.mnemonic != "cmp"
        || b.flow != Flow::Conditional
        || !matches!(b.mnemonic, "je" | "jne")
        || a.modifier.is_some()
        || b.modifier.is_some()
        || cmp.rva.checked_add(u32::from(a.len))? != jump.rva
    {
        return None;
    }
    let [x @ Register { bits: 64, .. }, y @ Register { bits: 64, .. }] = a.operands.as_slice()
    else {
        return None;
    };
    let (Origin::Stack(p), Origin::Stack(q)) = (state[reg(*x)?], state[reg(*y)?]) else {
        return None;
    };
    if !((p <= 0 && q <= 0) || ((8..=40).contains(&p) && (8..=40).contains(&q))) {
        return None;
    }
    Some((p == q) == (b.mnemonic == "je"))
}

// Track a single proven image word along one path. Only the explicit
// load, register update and conditional retry may carry it past the
// projection. In particular CMPXCHG may overwrite the accumulator.
fn next_word(word: Option<usize>, i: &Decoded) -> Option<usize> {
    let r = word?;
    match (i.mnemonic, i.operands.as_slice()) {
        ("prefetchw", _) => Some(r),
        ("mov" | "bts", [dst @ Register { bits: 32 | 64, .. }, _]) if reg(*dst)? != r => Some(r),
        ("cmpxchg", [Memory { .. }, _]) if r != 0 => Some(r),
        ("jne" | "je" | "jnz" | "jz", _) if i.flow == Flow::Conditional => Some(r),
        _ => None,
    }
}

fn image_exchange(word: Option<usize>, i: &Decoded) -> bool {
    matches!((word, i.mnemonic, i.operands.as_slice()),
        (Some(r), "cmpxchg", [base_mem!(name, 0, 8 | 16 | 32 | 64), Register { .. }])
            if integer_view(name, 64).is_some_and(|(base,_)| base == r))
}

// A tail edge inherits the entire register file. A nested call receives
// only the ABI arguments and returns its RAX provenance to the caller.
fn follow(
    a: &Analyzer<'_>,
    frame: &Frame,
    target: u32,
    initial: State,
    budget: &mut usize,
    inputs: &Inputs,
    depth: Depth<'_>,
) -> Result<Summary> {
    ensure!(
        depth.calls < 5 && depth.calls + depth.transfers < 10,
        "callee provenance depth"
    );
    ensure!(*budget >= 128, "callee provenance budget");
    *budget -= 128;
    let mut g = a.at(target)?;
    // Analyze every verified case when an argument reaches a local switch.
    // A partial reconstruction cannot discharge an unresolved edge.
    if !depth.interior
        && target == g.range.begin_rva
        && g.exception.is_none()
        && g.edges()
            .any(|e| e.kind == cfg::EdgeKind::Jump && e.resolution == cfg::Resolution::Indirect)
    {
        g = arguments::switches::extend(a, g);
    }
    if depth.argument.is_none()
        && g.origin == cfg::Origin::ImportThunk
        && !depth.interior
        && let Some((_, symbol)) = library::import_slot(a, target)
        && independent_import(symbol, &initial)
    {
        return Ok(Summary::default());
    }
    if depth.interior && g.range.begin_rva != target {
        // Split only at an already reached instruction, never at a byte
        // suggested solely by the incoming transfer.
        ensure!(
            a.map().lookup(target).is_some()
                && g.issues.is_empty()
                && g.instructions().any(|i| i.rva == target),
            "unverified callee interior"
        );
        g = a.at_with_local_targets(target, &BTreeSet::from([target]))?;
    }
    // A verified GS-only handler always continues the search. It has
    // no exceptional continuation back into the pointer flow.
    let cookie = g.exception.is_some()
        && a.map().lookup(target).is_some_and(|owner| {
            owner.range.begin_rva == target
                && owner.range.end_rva == g.range.end_rva
                && a.cookie_handler(owner.range).is_ok()
        });
    ensure!(
        (g.range.begin_rva == target || depth.interior)
            && g.issues.is_empty()
            && (g.exception.is_none()
                || cookie
                || a.map().lookup(target).is_some_and(|owner| {
                    // Cleanup-only FH4 has no exceptional continuation returning
                    // to this caller. Do not use this for catch or resume paths.
                    a.relative_eh_graph(owner.range)
                        .is_ok_and(|(expanded, resumes, proof)| {
                            proof.scopes.regions.is_empty()
                                && resumes.is_empty()
                                && expanded
                                    .instructions()
                                    .map(|i| i.rva)
                                    .eq(g.instructions().map(|i| i.rva))
                        })
                })),
        "unverified stack argument callee"
    );
    let mut verified_chain = false;
    if (g.exception.is_none() || cookie)
        && g.range.begin_rva == target
        && let Some(owner) = a.map().lookup(target)
        && owner.range.begin_rva == target
        && owner.range.end_rva == g.range.end_rva
        && owner
            .unwind
            .as_ref()
            .is_some_and(|u| u.chain.is_none() && (u.handler_rva.is_none() || cookie))
    {
        // A compiler can split a single body at each delayed register
        // save. Require every child to link to an exact preceding row.
        let mut rows = vec![owner.range];
        let mut end = g.range.end_rva;
        while rows.len() < 17 {
            let Some(child) = a.map().lookup(end) else {
                break;
            };
            if child.range.begin_rva != end
                || child.range.end_rva <= end
                || !child.unwind.as_ref().is_some_and(|u| {
                    u.handler_rva.is_none() && u.chain.is_some_and(|parent| rows.contains(&parent))
                })
            {
                break;
            }
            rows.push(child.range);
            end = child.range.end_rva;
        }
        if rows.len() > 1
            && let Ok((expanded, resumes)) = a.chained_graph_with_resumes(&rows)
            && expanded.issues.is_empty()
            && resumes.is_empty()
            && (expanded.exception.is_none() || cookie)
        {
            g = expanded;
            verified_chain = true;
        }
    }
    // A breakpoint may be followed by an independently decodable
    // island that jumps back into an already reached instruction. Use
    // the same checked roots as structural analysis. The INT3 transfer
    // below still drops all initialization and output facts.
    if !depth.interior
        && g.origin == cfg::Origin::Runtime
        && g.range.begin_rva == target
        && g.exception.is_none()
        && g.issues.is_empty()
        && !g.unvisited.is_empty()
        && a.map()
            .lookup(target)
            .is_some_and(|owner| owner.range.end_rva == g.range.end_rva)
        && let Ok(roots) = a.fault_roots(&g)
        && !roots.is_empty()
        && let Ok(expanded) = a.at_with_local_targets(target, &roots)
        && expanded.issues.is_empty()
        && expanded.exception.is_none()
    {
        g = expanded;
    }
    // Only a contiguous prefix of ABI argument stores can use the
    // entry register file. Check the entire frame before admitting one.
    let probe = (!depth.interior && target == g.range.begin_rva)
        .then(|| callee_probe(a, &g))
        .flatten()
        .map(|(_, p)| p);
    let mut saves = BTreeSet::new();
    let mut restores = depth.incoming.cloned().unwrap_or_default();
    if let Some(args) = depth.argument {
        for (offset, origin) in args.arguments() {
            let loads = scan_slot(a, &g, offset, None, budget, false)?;
            ensure!(!loads.is_empty(), "missing argument transfer");
            for (pc, id) in loads {
                ensure!(
                    restores.insert(pc, (id, Origin::Stack(origin))).is_none(),
                    "overlapping argument definitions"
                );
            }
        }
    }
    let count = depth.count.filter(|_| {
        g.instructions().any(|l| {
            l.instruction.mnemonic == "movsxd"
                && matches!(
                    l.instruction.operands.get(1),
                    Some(Register {
                        name: "r8d",
                        bits: 32
                    })
                )
        })
    });
    let copy = count.and_then(|cap| short_copy::prove(a, &g, cap, initial[2], budget));
    let depth = Depth {
        count: None,
        argument: None,
        incoming: None,
        ..depth
    };
    if !depth.interior
        && target == g.range.begin_rva
        && let Some(entry) = g.blocks.first().filter(|b| b.begin_rva == target)
    {
        for l in entry.instructions.iter().take(4) {
            let Some(w) = super::argument(l, None) else {
                if separate_save(&l.instruction, 0) {
                    continue;
                }
                break;
            };
            let Some(id) = reg(l.instruction.operands[1]) else {
                break;
            };
            if w.bytes != 8 || initial[id] == Origin::Other {
                continue;
            }
            let mut remaining = *budget;
            if let Ok(site) = scan_object(
                a,
                &g,
                w.entry_offset - 8,
                None,
                &mut remaining,
                verified_chain,
                (depth.objects, None),
            ) {
                *budget = remaining;
                saves.insert(l.rva);
                for (pc, dst) in site {
                    restores.insert(pc, (dst, initial[id]));
                }
            }
        }
    }
    // Partition by live bindings. Both byte availability and evidence of
    // writes must converge, even when only the latter changes.
    let frame_proof = depth
        .pair
        .filter(|(_, trace)| {
            (depth.calls == 0 || (trace.linked && depth.root_call.is_some()))
                && depth.transfers == 0
                && !depth.interior
                && g.range.begin_rva == target
        })
        .and_then(|_| paired_calls::callee(a, &g));
    let pair = depth.pair.filter(|_| frame_proof.is_some());
    // Frame-relative slots are scoped to this invocation. Only the
    // ownership verdict is shared between paths, never a stored origin.
    let mut private_slots = BTreeMap::new();
    let mut scan_budget = 4096usize;
    let mut flow = Worklist::new(
        (
            target,
            initial,
            None,
            None::<(i32, u32)>,
            [None::<(i32, i32)>; 4],
            count.map(|_| 0u8),
        ),
        (inputs.clone(), Inputs::default()),
        |(old, previous), (incoming, generated)| {
            old.intersect(incoming) | previous.intersect(generated)
        },
    )
    .coalesced();
    if let Some(max) = count {
        // Include every count in the hull, even zero. States can merge once
        // the incoming size is dead and all remaining bindings agree.
        for n in 1..=max {
            flow.send(
                (target, initial, None, None, [None; 4], Some(n)),
                &(inputs.clone(), Inputs::default()),
            );
        }
    }
    let mut returned = None;
    'blocks: while let Some(key) = flow.pop() {
        let (pc, mut state, mut word, mut guard, mut private, mut size) = key;
        let mut tested = None;
        let (mut known, mut writes) = flow.state(key);
        let b = &g.blocks[g
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .ok()
            .context("unknown callee block")?];
        *budget = budget
            .checked_sub(1 + b.instructions.len())
            .context("callee provenance budget")?;
        let mut outgoing = None;
        let mut decision = None;

        let mut projection_site = None;
        for (pos, loc) in b.instructions.iter().enumerate() {
            let i = &loc.instruction;
            let before_word = word;
            word = if projection_site == Some(loc.rva) {
                i.operands.first().copied().and_then(reg)
            } else {
                next_word(word, i)
            };
            if decision.is_none() {
                decision = known.guard(&b.instructions[pos..], &state);
            }
            if i.flow != Flow::Call {
                known.invalidate(i);
            }
            if count.is_some() {
                if let Some(n) = size
                    && pos > 0
                    && let Some((r, end)) =
                        byte_endpoint(&b.instructions[pos - 1..=pos], &state, initial[2], n)
                            .or_else(|| {
                                word_endpoint(&b.instructions[..=pos], &state, initial[2], n)
                            })
                {
                    state[r] = end;
                    size = None;
                    continue;
                }
                if size.is_some() && !preserves_count(i) {
                    size = None;
                }
                if i.mnemonic == "inc"
                    && i.modifier.is_none()
                    && let [dest @ Register { bits: 64, .. }] = i.operands.as_slice()
                    && let Some(r) = reg(*dest)
                    && !matches!(r, 4 | 8)
                    && let Origin::Stack(at @ 8..=39) = state[r]
                {
                    state[r] = Origin::Stack(at + 1);
                    continue;
                }
                if decision.is_none() {
                    decision = home_comparison(&b.instructions[pos..], &state);
                }
            }
            if let Some(fields) = depth.fields {
                ensure!(i.repeat_width().is_none(), "implicit pointer field access");
                if let Some((dst, origin)) = field_load(fields, &state, i)? {
                    state[dst] = origin;
                    continue;
                }
            }
            if saves.contains(&loc.rva) {
                continue;
            }
            if let Some(&(id, origin)) = restores.get(&loc.rva) {
                state[id] = origin;
                continue;
            }
            if !depth.interior
                && target == g.range.begin_rva
                && i.mnemonic == "mov"
                && i.modifier.is_none()
                && let Some(index) = depth.compiler
            {
                match i.operands.as_slice() {
                    [
                        dst @ Register { bits: 64, .. },
                        base_mem!("rsp", offset, 64),
                    ] => {
                        if let Some(&(_, origin)) =
                            private.iter().flatten().find(|(slot, _)| slot == offset)
                        {
                            state[reg(*dst).context("private reload")?] = Origin::Stack(origin);
                            continue;
                        }
                    }
                    [
                        base_mem!("rsp", offset, 64),
                        src @ Register { bits: 64, .. },
                    ] if *offset >= 32 => {
                        let active = private
                            .iter()
                            .position(|v| v.is_some_and(|(at, _)| at == *offset));
                        if let Some(Origin::Stack(origin)) = reg(*src).map(|r| state[r]) {
                            let verified = *private_slots.entry(*offset).or_insert_with(|| {
                                let before = scan_budget.min(*budget);
                                let mut remaining = before;
                                let ok = before > 0
                                    && scan_object(
                                        a,
                                        &g,
                                        *offset,
                                        Some(loc.rva),
                                        &mut remaining,
                                        false,
                                        (depth.objects, Some(index)),
                                    )
                                    .is_ok();
                                scan_budget -= before - remaining;
                                if ok {
                                    *budget -= before - remaining
                                }
                                ok
                            });
                            if verified {
                                let n = active
                                    .or_else(|| private.iter().position(Option::is_none))
                                    .context("private spill capacity")?;
                                private[n] = Some((*offset, origin));
                                continue;
                            }
                        } else if let Some(n) = active {
                            ensure!(
                                reg(*src).is_some_and(|r| state[r] == Origin::Other),
                                "mixed private overwrite"
                            );
                            private[n] = None;
                            continue;
                        }
                    }
                    _ => {}
                }
            }
            if restores.is_empty()
                && private.iter().all(Option::is_none)
                && outgoing.is_none()
                && state.iter().all(|v| *v == Origin::Other)
            {
                // After a nested call the last pointer may be dead. Only
                // carry its writes through a plain register-only epilogue.
                if (!writes.0.is_empty() || !known.0.is_empty()) && i.modifier.is_none() {
                    if i.flow == Flow::Return && i.mnemonic == "ret" && i.operands.is_empty() {
                        Summary::merge(&mut returned, Origin::Other, &writes, &known);
                        continue 'blocks;
                    }
                    if i.flow == Flow::Next
                        && (matches!(i.mnemonic, "nop" | "pop" | "mov" | "xor" | "add")
                            && i.operands.iter().all(|op| !matches!(op, Memory { .. })))
                    {
                        continue;
                    }
                }
                Summary::merge(
                    &mut returned,
                    Origin::Other,
                    &Inputs::default(),
                    &Inputs::default(),
                );
                continue 'blocks;
            }
            // A locked zero OR touches the callee's own RSP and flags.
            // It does not consume a pointer or initialize caller memory.
            if i.modifier == Some("lock")
                && matches!(i.operands.first(), Some(Memory { .. }))
                && matches!(
                    i.mnemonic,
                    "add"
                        | "sub"
                        | "and"
                        | "or"
                        | "xor"
                        | "inc"
                        | "dec"
                        | "xadd"
                        | "xchg"
                        | "cmpxchg"
                )
                && independent_operands(i, &state)
            {
                if !slots::identity_barrier(i) && !image_exchange(before_word, i) {
                    known.2 = memory::Memory::default();
                    known.0.clear();
                    writes.0.clear();
                }
                continue;
            }
            ensure!(
                i.modifier.is_none() || (slots::identity_barrier(i) && state[4] == Origin::Other),
                "unverified callee modifier"
            );
            // INT3 stops this path. If a separate path already reaches
            // its exact resume PC, check that path with these pointer
            // obligations too. Never infer a return or use the breakpoint
            // to discharge a live argument. Discard initialization facts.
            if i.flow == Flow::Trap
                && i.mnemonic == "int3"
                && i.len == 1
                && b.edges.is_empty()
                && loc.rva.checked_add(1) == Some(b.end_rva)
                && g.blocks
                    .binary_search_by_key(&b.end_rva, |block| block.begin_rva)
                    .is_ok()
            {
                flow.send(
                    (b.end_rva, state, None, None, private, None),
                    &(Inputs::default(), Inputs::default()),
                );
                continue 'blocks;
            }
            if i.flow == Flow::Return {
                Summary::merge(&mut returned, state[0], &writes, &known);
                break;
            }
            if i.flow == Flow::Call {
                if probe.is_some_and(|p| p.call == loc.rva) {
                    ensure!(
                        outgoing.is_none()
                            && state[0] == Origin::Other
                            && state[4] == Origin::Other
                            && private.iter().all(Option::is_none),
                        "ambiguous probe inputs"
                    );
                    guard = None;
                    continue;
                }
                let volatile_clear = [0, 1, 2, 8, 9, 10, 11]
                    .iter()
                    .all(|&r| state[r] == Origin::Other);
                let isolated = outgoing.is_none() && volatile_clear;
                // A private pointer held only in nonvolatile registers
                // survives a Win64 call. Never infer a target or effects:
                // require even the volatile scratch registers to be clear
                // and exclude a pointer used by the call operand itself.
                // Only proven private argument homes can retain a pointer.
                let binding = if i.direct_target().is_none()
                    && frame_proof.is_none()
                    && i.operands
                        .first()
                        .copied()
                        .and_then(reg)
                        .is_some_and(|r| state[r] == Origin::Other)
                {
                    arguments::binding::reaching_call(a, &g, b)
                        .filter(|&(_, pc, _)| pc == loc.rva)
                        .map(|v| v.0)
                } else {
                    None
                };
                if i.direct_target().is_none() && binding.is_none() {
                    // Pair only an ABI-valid opaque site when no borrowed
                    // address can reach its target or outgoing arguments.
                    if let Some(proof) = &frame_proof {
                        ensure!(
                            proof.opaque(loc) && isolated,
                            "unverified opaque call boundary"
                        );
                    }
                    let independent = match i.operands.as_slice() {
                        [op @ Register { bits: 64, .. }] => {
                            reg(*op).is_some_and(|r| state[r] == Origin::Other)
                        }
                        [
                            op @ Memory {
                                address_bits: 64,
                                bits: 64,
                                segment: None,
                                ..
                            },
                        ] => independent_address(*op, &state),
                        _ => false,
                    };
                    ensure!(
                        independent && (volatile_clear || independent_slot(a, loc, &state)),
                        "indirect nested stack call"
                    );
                    // No stack argument may be in transit. The address must
                    // have been consumed by a verified load on every path,
                    // with initialization also proven on entry to this call tree.
                    let mut witnessed = Inputs(
                        known.2.uses().collect(),
                        BTreeMap::new(),
                        memory::Memory::default(),
                        None,
                    );
                    witnessed.intersect(inputs);
                    witnessed.intersect(&known);
                    let prior = known.2.clone();
                    known.after_call(frame, &state, None);
                    if isolated {
                        known.include(&witnessed);
                        known.2 = prior.returned(&witnessed.0);
                    }
                }

                // Each hop must be an observed direct call in a closed
                // frame. No indirect binding, tail, or argument in transit.
                let mut child = Depth {
                    pair: None,
                    ..depth
                };
                if let Some((outer, trace)) = pair
                    && trace.linked
                    && outgoing.is_none()
                    && let Some(next) = i.direct_target().and_then(|t| u32::try_from(t).ok())
                    && let Some(step) = child.path.get_mut(depth.calls)
                {
                    *step = Some((loc.rva, next));
                    child.root_call = Some(depth.root_call.unwrap_or(target));
                    child.pair = Some((outer, trace));
                }
                // Keep the ordinary post-call invalidations. The short path
                // returns RCX (independent) and earns no write credit.
                let result = if outgoing.is_none()
                    && binding.is_none()
                    && short_copy::applies(copy, loc.rva, initial[2], &state, &known)
                {
                    Summary::default()
                } else {
                    invoke(
                        a,
                        frame,
                        (loc, binding),
                        &state,
                        budget,
                        &known,
                        Depth {
                            calls: depth.calls + 1,
                            argument: outgoing.as_ref(),
                            interior: false,
                            ..child
                        },
                    )?
                };
                outgoing = None;
                // These bytes belong to the ancestor frame, outside this
                // callee's outgoing area. A checked direct nested call may
                // change their values, but does not end their lifetime.
                // Keep only initialization, never forward a value or export
                // an earlier write as a nested call postcondition.
                // invoke follows every explicit stack argument. Without
                // one it may short-circuit, so require a recorded entry
                // or a verified adapter, with no tracked scratch argument.
                let checked = [1, 2, 8, 9].iter().any(|&r| state[r] != Origin::Other)
                    || ([0, 10, 11].iter().all(|&r| state[r] == Origin::Other)
                        && i.direct_target()
                            .and_then(|t| u32::try_from(t).ok())
                            .is_some_and(|t| {
                                a.map()
                                    .lookup(t)
                                    .is_some_and(|owner| owner.range.begin_rva == t)
                                    || register_adapter(a, t)
                            }));
                known.1.clear();
                known.resume(inputs, &result.writes, checked);
                known.2 = if isolated && (checked || i.direct_target().is_none()) {
                    // Repeated independent calls may retain the same
                    // initialization proof. Never carry literals or writes.
                    known.2.returned(&known.0)
                } else if !checked {
                    memory::Memory::default()
                } else {
                    result.initialized.2.returned(&known.0)
                };
                writes.compose_writes(&result);
                for r in [0, 1, 2, 8, 9, 10, 11] {
                    state[r] = Origin::Other
                }
                state[0] = result.origin;
                // Prove the nested call's pointer accesses first. A trailing
                // breakpoint by itself never rules out a normal return.
                if state.iter().any(|v| *v != Origin::Other)
                    && g.blocks
                        .binary_search_by_key(&b.end_rva, |next| next.begin_rva)
                        .ok()
                        .and_then(|n| g.blocks[n].instructions.first())
                        .is_some_and(|l| l.instruction.mnemonic == "int3")
                    && let Some(target) = i.direct_target().and_then(|t| u32::try_from(t).ok())
                    && structural::no_normal_return(a, target, budget)
                {
                    continue 'blocks;
                }
                continue;
            }
            if matches!(i.mnemonic, "test" | "cmp")
                && i.operands.iter().all(|&op| {
                    !matches!(op, Memory { .. })
                        || independent_address(op, &state)
                        || known.covers(&state, op)
                })
            {
                if let Some(op) = slots::memory_operand(i) {
                    known.access_version(frame, &state, op, false);
                }
                continue;
            }
            if let [dst @ Register { bits, .. }, src @ Memory { .. }] = i.operands.as_slice()
                && matches!(
                    i.mnemonic,
                    "mov"
                        | "movzx"
                        | "movsx"
                        | "movsxd"
                        | "movss"
                        | "movsd"
                        | "movd"
                        | "movq"
                        | "movups"
                        | "movaps"
                        | "movdqu"
                        | "movdqa"
                )
                && known.covers(&state, *src)
            {
                known.access_version(frame, &state, *src, false);
                if let Some(r) = reg(*dst) {
                    ensure!(
                        r != 4
                            && (matches!(bits, 32 | 64)
                                || state[r] == Origin::Other
                                || count.is_some()
                                    && narrow_argument(
                                        i,
                                        &state,
                                        loc.rva + u32::from(i.len),
                                        budget,
                                        |pc| {
                                            let bytes =
                                                a.code_bytes(pc, pc.checked_add(15)?).ok()?;
                                            volcanica_x64::decode_typed(bytes, pc).ok()
                                        }
                                    ) == Some(r)),
                        "partial overwrite of stack argument"
                    );
                    state[r] = Origin::Other;
                } else {
                    ensure!(*bits == 128, "unknown load destination");
                }
                continue;
            }
            // CDQ and CQO overwrite all of RDX without reading it.
            // CWD preserves the upper bits and cannot kill a pointer.
            if matches!(i.mnemonic, "cdq" | "cqo") && state[0] == Origin::Other {
                state[2] = Origin::Other;
                continue;
            }
            // These instructions use only their implicit accumulator.
            if matches!(i.mnemonic, "cbw" | "cwde" | "cdqe" | "cwd" | "cdq" | "cqo")
                && state[0] == Origin::Other
                && state[2] == Origin::Other
            {
                continue;
            }
            if let (
                "lea",
                [
                    dst @ Register { bits: 64, .. },
                    base_mem!(base, displacement, _),
                ],
            ) = (i.mnemonic, i.operands.as_slice())
                && let Some((r, _)) = integer_view(base, 64)
                && let Origin::Stack(x) = state[r]
            {
                let out = reg(*dst).context("callee LEA destination")?;
                ensure!(out != 4, "callee changes stack through argument");
                state[out] = Origin::Stack(
                    x.checked_add(*displacement)
                        .context("callee origin overflow")?,
                );
                continue;
            }
            if matches!(i.mnemonic, "push" | "pop")
                && let [op @ Register { .. }] = i.operands.as_slice()
            {
                let r = reg(*op).context("invalid callee push")?;
                if i.mnemonic == "pop" {
                    state[r] = Origin::Other
                } else {
                    ensure!(state[r] == Origin::Other, "callee spills stack argument")
                }
                continue;
            }
            if let (
                "mov",
                [
                    dst @ Register { bits: 64, .. },
                    src @ Register { bits: 64, .. },
                ],
            ) = (i.mnemonic, i.operands.as_slice())
            {
                let r = reg(*dst).context("callee copy")?;
                let origin = state[reg(*src).context("callee source")?];
                ensure!(
                    r != 4 || origin == Origin::Other,
                    "stack argument becomes RSP"
                );
                state[r] = origin;
                continue;
            }
            if let (
                "mov" | "movdqa" | "movdqu" | "movaps" | "movups" | "movss" | "movsd" | "movq"
                | "movd",
                [base_mem!(base, displacement, bits), src],
            ) = (i.mnemonic, i.operands.as_slice())
                && let Some((r, _)) = integer_view(base, 64)
                && let Origin::Stack(x) = state[r]
            {
                ensure!(
                    !reg(*src).is_some_and(|id| state[id] != Origin::Other),
                    "callee stores stack pointer"
                );
                let start = x
                    .checked_add(*displacement)
                    .context("callee displacement")?;
                let end = start
                    .checked_add(i32::from(*bits / 8))
                    .context("callee width")?;
                ensure!(
                    matches!(bits, 8 | 16 | 32 | 64 | 128)
                        && ((start >= 32 - frame.size() && end <= frame.private_end())
                            || (start >= 8 && end <= 40)
                            // A direct leaf may update the same initialized
                            // bytes. This never establishes new output facts.
                            || (depth.scratch && depth.calls == 0 && depth.transfers == 0
                                && g.blocks.len() == 1
                                && b.instructions.last().is_some_and(|l| l.instruction.flow == Flow::Return)
                                && start >= 40 && end <= 136 && i.mnemonic == "mov"
                                && i.modifier.is_none() && known.covers(&state, i.operands[0])))
                        && frame.homes().all(|(_, at)| end <= at || start >= at + 8),
                    "callee write outside buffer"
                );
                known.write(frame, start, end);
                writes.write(frame, start, end);
                continue;
            }
            if let (
                "mov",
                [
                    base_mem!("rsp", offset, 64),
                    src @ Register { bits: 64, .. },
                ],
            ) = (i.mnemonic, i.operands.as_slice())
                && let Some(id) = reg(*src)
                && let Origin::Stack(origin) = state[id]
                && b.instructions.last().is_some_and(|l| {
                    l.instruction.flow == Flow::Call && l.instruction.direct_target().is_some()
                })
                && b.edges
                    .iter()
                    .filter(|e| e.kind != cfg::EdgeKind::Call)
                    .all(|e| {
                        e.kind == cfg::EdgeKind::Continuation
                            && e.target_rva == Some(i64::from(b.end_rva))
                    })
                && g.blocks
                    .iter()
                    .find(|next| next.begin_rva == b.end_rva)
                    .is_some_and(|next| {
                        next.instructions
                            .last()
                            .is_some_and(|l| l.instruction.flow == Flow::Return)
                    })
            {
                transfer_slot(a, &g, *offset, Some(loc.rva), budget)?;
                outgoing
                    .get_or_insert_with(memory::Memory::default)
                    .argument(*offset, origin);
                continue;
            }
            if i.mnemonic == "shr"
                && !depth.interior
                && target == g.range.begin_rva
                && let Some((r, site)) =
                    super::origins::projected_word(a, &g, b, &b.instructions[pos..], &state)
            {
                projection_site = Some(site);
                state[r] = Origin::Other;
                continue;
            }
            if matches!(i.operands.last(), Some(Operand::Immediate { .. }))
                && let Some(r) =
                    narrow_argument(i, &state, loc.rva + u32::from(i.len), budget, |pc| {
                        let bytes = a.code_bytes(pc, pc.checked_add(15)?).ok()?;
                        volcanica_x64::decode_typed(bytes, pc).ok()
                    })
            {
                state[r] = Origin::Other;
                continue;
            }
            if let (
                "add" | "sub",
                [
                    dst @ Register { bits: 64, .. },
                    Operand::Immediate {
                        raw,
                        encoded_bits,
                        sign_extended: true,
                    },
                ],
            ) = (i.mnemonic, i.operands.as_slice())
                && let Some(r) = reg(*dst)
                && let Origin::Stack(at) = state[r]
            {
                let delta = match encoded_bits {
                    8 => i32::from(*raw as i8),
                    32 => *raw as i32,
                    _ => bail!("unknown pointer adjustment"),
                };
                let shifted = if i.mnemonic == "add" {
                    at.checked_add(delta)
                } else {
                    at.checked_sub(delta)
                };
                state[r] = Origin::Stack(shifted.context("callee origin overflow")?);
                continue;
            }
            // A hint is retained by the IR. It neither dereferences the
            // pointed-to bytes nor supplies initialization evidence.
            if i.is_prefetch()
                && i.modifier.is_none()
                && ir::lowering::pattern(loc.rva, i, false).is_ok_and(|p| {
                    let mut effects = p.definitions.iter().filter_map(|d| d.op.memory_effect());
                    matches!(effects.next(), Some(ir::MemoryEffect::Prefetch(_)))
                        && effects.next().is_none()
                })
            {
                continue;
            }
            if independent_operands(i, &state) {
                continue;
            }
            if known.arithmetic_read(&state, i) || known.initialized_update(&state, i) {
                if let Some(op) = slots::memory_operand(i) {
                    known.access_version(
                        frame,
                        &state,
                        op,
                        matches!(i.operands.first(), Some(Memory { .. })),
                    );
                }
                continue;
            }
            // A frameless selector may lack unwind data. Its input reads
            // still pass the ordinary callee walk before this return suffix.
            if depth.pair.is_some_and(|(_, trace)| trace.opaque_relocated)
                && depth.calls == 0
                && depth.transfers == 0
                && let Some((dst, choice)) =
                    super::origins::selected_return(frame, &state, &b.instructions[pos..])
            {
                state[dst] = choice;
                continue;
            }
            let (reads, defs) = structural::effects(i);
            if state
                .iter()
                .enumerate()
                .any(|(r, v)| *v != Origin::Other && reads & (1 << r) != 0)
                && (super::origins::opaque_registers(loc, &mut state)
                    || independent_pattern(loc, &mut state))
            {
                continue;
            }
            // An unknown read is a request for evidence, not an unknown
            // opcode. Keep unsupported pointer escapes on the original path.
            if i.modifier.is_none()
                && let Some(src @ base_mem!(base, disp, bits)) = slots::memory_operand(i)
                && let Some((r, _)) = integer_view(base, 64)
                && let Origin::Stack(offset) = state[r]
                && let Some(start) = offset.checked_add(disp)
                && !known.covers(&state, src)
                && reads & (1 << r) != 0
            {
                if let Some((call_rva, trace)) = pair
                    && let Some(end) = start.checked_add(i32::from(bits / 8))
                    && ((start >= 32 - frame.size() && frame.owns_local(start, end))
                        || (trace.linked && equivalence::paired_home(frame, start, end)))
                    && matches!(bits, 8 | 16 | 32 | 64)
                    && (paired_calls::scalar(&b.instructions[pos..], bits)
                        || (depth.calls == 0
                            && start < 0
                            && guard.is_some_and(|(slot, _)| slot == start)
                            && paired_calls::reload(i)))
                    && (paired_calls::reload(i)
                        || !i
                            .operands
                            .iter()
                            .any(|&op| reg(op).is_some_and(|s| state[s] != Origin::Other)))
                {
                    // A full-width MOV replaces its destination after reading
                    // the address. The new value is never the old frame alias.
                    if paired_calls::reload(i) {
                        let dst = reg(i.operands[0]).context("opaque destination")?;
                        state[dst] = Origin::Other;
                    }
                    let opaque_guard = if paired_calls::scalar(&b.instructions[pos..], bits) {
                        if bits == 64
                            && pos + 2 == b.instructions.len()
                            && i.mnemonic == "cmp"
                            && matches!(
                                i.operands.as_slice(),
                                [Memory { .. }, Operand::Immediate { raw: 0, .. }]
                            )
                        {
                            tested = Some((start, loc.rva));
                        }
                        None
                    } else {
                        // Replay only. Even on a nonzero edge the reload can
                        // differ or fault. It supplies no value or alias fact.
                        known = Inputs::default();
                        writes = Inputs::default();
                        Some(guard.context("missing guarded reload")?.1)
                    };
                    let mut records = trace.records.borrow_mut();
                    records.insert(PairedCallRead {
                        opaque_guard,
                        opaque_barrier: false,
                        call_rva,
                        callee_rva: depth.root_call.unwrap_or(target),
                        path: depth.path,
                        read_rva: loc.rva,
                        entry_offset: start,
                        bytes: bits / 8,
                    });
                    ensure!(records.len() <= 256, "paired call budget");
                    // No initialized byte, observed-use credit or output is created.
                    continue;
                }
                return Err(ReadObligation {
                    mnemonic: i.mnemonic,
                    site: loc.rva,
                    len: i.len,
                    start,
                    bytes: bits / 8,
                }
                .into());
            }
            for (r, value) in state.iter_mut().enumerate() {
                if *value != Origin::Other {
                    ensure!(
                        reads & (1 << r) == 0,
                        UnmodeledPointerUse {
                            mnemonic: i.mnemonic,
                            site: loc.rva
                        }
                    );
                    if defs & (1 << r) != 0 {
                        *value = Origin::Other
                    }
                }
            }
        }
        ensure!(outgoing.is_none(), "unconsumed pointer argument");
        if restores.is_empty()
            && private.iter().all(Option::is_none)
            && state.iter().all(|v| *v == Origin::Other)
        {
            // Only an exact, unique normal continuation can carry the
            // postcondition of a call that killed the last pointer.
            let mut successors = b.edges.iter().filter(|e| e.kind != cfg::EdgeKind::Call);
            if !writes.0.is_empty()
                && let (Some(edge), None) = (successors.next(), successors.next())
                && edge.kind == cfg::EdgeKind::Continuation
                && edge.resolution == cfg::Resolution::Block
                && edge.target_rva == Some(i64::from(b.end_rva))
            {
                flow.send(
                    (b.end_rva, state, None, None, private, None),
                    &(known, writes),
                );
            } else {
                Summary::merge(
                    &mut returned,
                    Origin::Other,
                    &Inputs::default(),
                    &Inputs::default(),
                );
            }
            continue;
        }
        ensure!(
            !b.edges.is_empty()
                || b.instructions
                    .last()
                    .is_some_and(|l| l.instruction.flow == Flow::Return),
            "open stack argument exit"
        );
        for edge in &b.edges {
            if matches!(
                (decision, edge.kind),
                (Some(true), cfg::EdgeKind::Fallthrough) | (Some(false), cfg::EdgeKind::Taken)
            ) {
                continue;
            }
            if edge.kind == cfg::EdgeKind::Call {
                continue;
            }
            if edge.resolution == cfg::Resolution::Block {
                let next = u32::try_from(edge.target_rva.context("missing callee target")?)?;
                if let Some(test) = tested {
                    let branch = b.instructions.last().context("missing guard branch")?;
                    guard = matches!(
                        (branch.instruction.mnemonic, edge.kind),
                        ("je", cfg::EdgeKind::Fallthrough) | ("jne", cfg::EdgeKind::Taken)
                    )
                    .then_some(test);
                }
                flow.send(
                    (next, state, word, guard, private, size),
                    &(known.clone(), writes.clone()),
                );
            } else {
                let last = b.instructions.last().context("empty callee block")?;
                let next =
                    boundary(last, edge, g.range.end_rva).context("unverified callee boundary")?;
                let tail = follow(
                    a,
                    frame,
                    next,
                    state,
                    budget,
                    &known,
                    Depth {
                        transfers: depth.transfers + 1,
                        interior: edge.resolution == cfg::Resolution::OtherInstruction,
                        ..depth
                    },
                )?;
                // A tail transfer returns directly to the original caller.
                // Intersect earlier writes with the surviving byte mask first.
                let mut combined = writes.clone();
                combined.compose_writes(&tail);
                Summary::merge(&mut returned, tail.origin, &combined, &tail.initialized);
            }
        }
    }
    Ok(returned.unwrap_or_default())
}

fn independent_address(op: Operand, state: &State) -> bool {
    let Memory {
        base,
        index,
        address_bits,
        ..
    } = op
    else {
        return false;
    };
    [base, index].into_iter().flatten().all(|name| {
        integer_view(name, u16::from(address_bits)).is_none_or(|(r, _)| state[r] == Origin::Other)
    })
}

// This is a pointer-use check only. It does not remove effects, loads
// or flags. Include implicit accumulator pairs and both address components.
// In particular, operandless MOVSD is a string instruction, not SSE.
// Fall back to actual SSA inputs when the structural effect mask is
// conservative. Never infer that an unknown pointer points to valid bytes.
fn independent_pattern(loc: &cfg::Located, state: &mut State) -> bool {
    let i = &loc.instruction;
    if i.flow != Flow::Next || i.modifier.is_some() || i.repeat_width().is_some() {
        return false;
    }
    // The addressing fields of a multi-byte NOP are never dereferenced.
    if i.mnemonic == "nop" {
        return true;
    }
    if i.operands
        .iter()
        .any(|&op| matches!(op, Memory { .. }) && !independent_address(op, state))
    {
        return false;
    }
    let Ok(p) = ir::lowering::pattern(loc.rva, i, false) else {
        return false;
    };
    if p.address.is_some()
        || p.predicate.is_some()
        || p.results.contains_key(&ir::Location::Rsp)
        || ir::Location::GPRS
            .iter()
            .enumerate()
            .any(|(r, l)| (r == 4 || state[r] != Origin::Other) && p.params.contains_key(l))
        || p.definitions.iter().any(|d| {
            (d.ty != ir::Type::I1 && matches!(d.op, ir::Op::Undefined))
                || !matches!(
                    d.op.memory_effect(),
                    None | Some(ir::MemoryEffect::Read {
                        range: ir::RangeTag::ProgramVisible | ir::RangeTag::VectorStart,
                        ..
                    })
                )
        })
    {
        return false;
    }
    for (r, l) in ir::Location::GPRS.iter().enumerate() {
        if p.results.contains_key(l) {
            state[r] = Origin::Other;
        }
    }
    true
}

fn independent_operands(i: &Decoded, state: &State) -> bool {
    let explicit = (slots::vector_compute(i.mnemonic)
        && matches!(i.operands.first(), Some(Register { bits: 128, .. })))
        || (i.modifier == Some("lock")
            && matches!(
                i.mnemonic,
                "add" | "sub" | "and" | "or" | "xor" | "inc" | "dec"
            ))
        || matches!(
            i.mnemonic,
            "btr"
                | "btc"
                | "bts"
                | "unpckhpd"
                | "unpcklpd"
                | "psrldq"
                | "shufps"
                | "xorps"
                | "xorpd"
                | "pxor"
                | "movaps"
                | "movups"
                | "movdqa"
                | "movdqu"
                | "movd"
                | "movq"
                | "shl"
                | "shr"
                | "sar"
                | "rol"
                | "ror"
                | "shrd"
                | "shld"
                | "bsf"
                | "bsr"
                | "popcnt"
                | "lzcnt"
                | "tzcnt"
                | "adc"
                | "sbb"
                | "xchg"
                | "prefetchw"
                | "prefetcht0"
                | "prefetcht1"
        )
        || i.mnemonic.starts_with("cmov")
        || i.mnemonic.starts_with("set")
        || (i.mnemonic == "imul" && i.operands.len() > 1)
        || (matches!(i.mnemonic, "mul" | "imul" | "div" | "idiv")
            && i.operands.len() == 1
            && state[0] == Origin::Other
            && state[2] == Origin::Other)
        || (i.mnemonic == "cmpxchg" && state[0] == Origin::Other)
        || (i.operands.len() >= 2
            && matches!(
                i.mnemonic,
                "movss"
                    | "movsd"
                    | "movapd"
                    | "movupd"
                    | "movlps"
                    | "movhps"
                    | "movlhps"
                    | "movhlps"
                    | "movlpd"
                    | "movhpd"
                    | "addss"
                    | "addsd"
                    | "subss"
                    | "subsd"
                    | "mulss"
                    | "mulsd"
                    | "divss"
                    | "divsd"
                    | "comiss"
                    | "comisd"
                    | "ucomiss"
                    | "ucomisd"
                    | "cvtss2sd"
                    | "cvtsd2ss"
                    | "cvtsi2ss"
                    | "cvtsi2sd"
                    | "cvttss2si"
                    | "cvttsd2si"
                    | "andps"
                    | "andpd"
                    | "orps"
                    | "orpd"
                    | "addps"
                    | "addpd"
                    | "subps"
                    | "subpd"
                    | "mulps"
                    | "mulpd"
                    | "divps"
                    | "divpd"
                    | "shufpd"
                    | "xadd"
            ));
    explicit
        && i.operands.iter().all(|&op| match op {
            Memory { .. } => independent_address(op, state),
            _ => reg(op).is_none_or(|r| state[r] == Origin::Other),
        })
}

fn boundary(last: &cfg::Located, edge: &cfg::Edge, end: u32) -> Option<u32> {
    use cfg::{EdgeKind::*, Resolution::*};
    let i = &last.instruction;
    let target = u32::try_from(edge.target_rva?).ok()?;
    if last.rva != edge.from_rva {
        return None;
    }
    let valid = match (edge.kind, i.flow, edge.resolution) {
        (Jump, Flow::Jump, OtherRange | OtherInstruction | InferredEntry)
        | (Taken, Flow::Conditional, OtherRange | OtherInstruction | InferredEntry) => {
            i.direct_target() == edge.target_rva
        }
        (Fallthrough, Flow::Next | Flow::Conditional, RangeEnd)
        | (Continuation, Flow::Call, RangeEnd) => {
            target == end && last.rva.checked_add(u32::from(i.len)) == Some(end)
        }
        _ => false,
    };
    valid.then_some(target)
}

// A complete call-tree summary is independent of the caller's pointer
// bindings. A miss never supplies a may-write or initialization fact.
#[derive(Default)]
pub(in crate::framed) struct ReadOnlyCache(std::sync::Mutex<BTreeMap<u32, Option<u64>>>);
impl ReadOnlyCache {
    fn summary(&self, a: &Analyzer<'_>, entry: u32) -> Option<u64> {
        if let Some(hit) = self.0.lock().ok()?.get(&entry) {
            return *hit;
        }
        let result = Self::inspect(a, entry);
        let mut cache = self.0.lock().ok()?;
        if cache.len() < 32768 {
            cache.insert(entry, result);
        }
        result
    }

    fn inspect(a: &Analyzer<'_>, entry: u32) -> Option<u64> {
        let mut seen = BTreeSet::new();
        let mut work = vec![entry];
        let mut budget = 2048usize;
        let mut reads = 0;
        while let Some(pc) = work.pop() {
            if !seen.insert(pc) {
                continue;
            }
            if seen.len() > 32 {
                return None;
            }
            let g = a.at(pc).ok()?;
            if g.range.begin_rva != pc
                || !g.unvisited.is_empty()
                || g.blocks.len() > 128
                || paired_calls::callee(a, &g).is_none()
            {
                return None;
            }
            let body = ir::lift_independent(&g).ok()?;
            body.verify().ok()?;
            if body.blocks.len() != g.blocks.len() {
                return None;
            }
            for b in &g.blocks {
                let block = body.blocks.get(&b.begin_rva)?;
                for l in &b.instructions {
                    budget = budget.checked_sub(1)?;
                    let i = &l.instruction;
                    // Direct transfers use RSP implicitly. Traverse their
                    // bodies instead of counting every ABI-live register as
                    // an actual operand. Count both reads and overwrites.
                    if matches!(i.flow, Flow::Call | Flow::Return) {
                        reads |= 1 << 4;
                    } else {
                        let (uses, defs) = structural::effects(i);
                        reads |= uses | defs;
                    }
                    match i.flow {
                        Flow::Call => {
                            let target = u32::try_from(i.direct_target()?).ok()?;
                            if !block.ordered_effects().any(|(site,_,op)|site==l.rva &&
                                matches!(op,ir::MemoryEffect::OpaqueCall{transfer:ir::Transfer::DirectCall,target:Some(t),continuation:Some(next)}
                                |ir::MemoryEffect::Call{target:Some(t),continuation:Some(next)} if t==target && next==b.end_rva)){return None}
                            work.push(target);
                        }
                        Flow::Next if !matches!(i.mnemonic, "push" | "pop" | "enter" | "leave") => {
                        }
                        Flow::Jump | Flow::Conditional | Flow::Return => {}
                        _ => return None,
                    }
                }
                if block.ordered_effects().any(|(_, _, op)| {
                    !matches!(
                        op,
                        ir::MemoryEffect::Read { .. }
                            | ir::MemoryEffect::Call { .. }
                            | ir::MemoryEffect::OpaqueCall { .. }
                    )
                }) {
                    return None;
                }
            }
        }
        Some(reads)
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_calls.rs"]
mod tests;
