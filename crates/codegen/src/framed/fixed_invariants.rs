//! Unsigned strided intervals at direct CFG joins. Unknown is top, an
//! absent block is unreachable. No result leaves the worklist before it
//! stabilizes. The resulting bound is used only for the memory footprint.
use super::*;
use Operand::{Immediate, Memory, Register};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Span {
    lo: u64,
    hi: u64,
    step: u64,
}
type State = [Option<Span>; 16];
const SOLVE_BUDGET: usize = 2_000_000;
fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
impl Span {
    fn one(x: u64) -> Self {
        Self {
            lo: x,
            hi: x,
            step: 0,
        }
    }
    fn cap(x: u64) -> Self {
        Self {
            lo: 0,
            hi: x,
            step: u64::from(x != 0),
        }
    }
    fn join(self, b: Self) -> Self {
        Self {
            lo: self.lo.min(b.lo),
            hi: self.hi.max(b.hi),
            step: gcd(gcd(self.step, b.step), self.lo.abs_diff(b.lo)),
        }
    }
    fn shift(self, n: i64, max: u64) -> Option<Self> {
        let hi = self.hi.checked_add_signed(n)?;
        (hi <= max).then_some(Self {
            lo: self.lo.checked_add_signed(n)?,
            hi,
            ..self
        })
    }
    fn add(self, other: Self, max: u64) -> Option<Self> {
        let hi = self.hi.checked_add(other.hi)?;
        (hi <= max).then_some(Self {
            lo: self.lo.checked_add(other.lo)?,
            hi,
            step: gcd(self.step, other.step),
        })
    }
    fn scale(self, n: u64, max: u64) -> Option<Self> {
        let hi = self.hi.checked_mul(n)?;
        (hi <= max).then_some(Self {
            lo: self.lo.checked_mul(n)?,
            hi,
            step: self.step.checked_mul(n)?,
        })
    }
    // The zero-extended and sign-extended results coincide only on
    // values below the source sign bit.
    fn nonnegative_dword(self) -> Option<Self> {
        (self.hi <= i32::MAX as u64).then_some(self)
    }

    fn right(self, count: Operand, bits: u16, arithmetic: bool) -> Option<Self> {
        let count = match count {
            Operand::Constant { value: 1 } => 1,
            v => imm(v)?,
        };
        if count == 0 || count >= u64::from(bits) || (arithmetic && self.hi >= 1u64 << (bits - 1)) {
            return None;
        }
        // Truncation can destroy stride congruence. Retain only the
        // monotone endpoints until a later transfer proves a new stride.
        let lo = self.lo >> count;
        let hi = self.hi >> count;
        Some(Self {
            lo,
            hi,
            step: u64::from(lo != hi),
        })
    }
}
fn imm(x: Operand) -> Option<u64> {
    let Immediate {
        raw,
        encoded_bits,
        sign_extended,
    } = x
    else {
        return None;
    };
    if sign_extended && raw >= 1u64.checked_shl(u32::from(encoded_bits.checked_sub(1)?))? {
        return None;
    }
    Some(raw)
}
// Integer ADD/SUB can encode a negative step as a sign-extended
// immediate. The decoder retains the raw field, including its sign bit.
fn delta(op: &str, v: Operand) -> Option<i64> {
    let n = match v {
        Immediate {
            raw,
            encoded_bits: 8,
            sign_extended: true,
        } => i64::from(raw as i8),
        Immediate {
            raw,
            encoded_bits: 32,
            ..
        } => i64::from(raw as i32),
        _ => i64::try_from(imm(v)?).ok()?,
    };
    match op {
        "add" => Some(n),
        "sub" => n.checked_neg(),
        _ => None,
    }
}

fn read(x: Operand, s: &State) -> Option<Span> {
    match x {
        Immediate { .. } => Some(Span::one(imm(x)?)),
        Register { bits: 64, .. } => s[usize::from(reg_num(x)?)],
        Register { bits: 32, .. } => Some(
            s[usize::from(reg_num(x)?)]
                .filter(|v| v.hi <= u32::MAX.into())
                .unwrap_or(Span::cap(u32::MAX.into())),
        ),
        _ => None,
    }
}
fn result(i: &Decoded, s: &State, dst: Operand, src: &[Operand]) -> Option<Span> {
    let Register {
        bits: bits @ (32 | 64),
        ..
    } = dst
    else {
        return None;
    };
    let max = if bits == 32 {
        u64::from(u32::MAX)
    } else {
        u64::MAX
    };
    match (i.mnemonic, src) {
        ("xor" | "sub", [r]) if *r == dst => Some(Span::one(0)),
        ("mov", [v]) => read(*v, s).filter(|v| v.hi <= max),
        ("movsxd", [v @ Register { bits: 32, .. }]) if bits == 64 => {
            read(*v, s)?.nonnegative_dword()
        }
        ("movzx", [Memory { bits, .. } | Register { bits, .. }]) if matches!(bits, 8 | 16) => {
            Some(Span::cap((1u64 << bits) - 1))
        }
        ("and", [v]) => Some(Span::cap(imm(*v)?.min(max))),
        // IMUL r, r, imm writes only the explicit destination. Accept
        // nonnegative factors and only products that fit the destination
        // without modular truncation. The one-operand form is killed in step.
        ("imul", [r @ Register { bits: width, .. }, factor]) if *width == bits => {
            let k = imm(*factor)?;
            read(*r, s)?.scale(k, max)
        }
        ("inc", []) => read(dst, s)?.shift(1, max),
        ("dec", []) => read(dst, s)?.shift(-1, max),
        (op @ ("add" | "sub"), [v]) => read(dst, s)?.shift(delta(op, *v)?, max),
        ("shl", [v]) if imm(*v)? < u64::from(bits) && imm(*v)? > 0 => {
            read(dst, s)?.scale(1 << imm(*v)?, max)
        }
        (op @ ("shr" | "sar"), [v]) => read(dst, s)?.right(*v, bits, op == "sar"),
        (
            "lea",
            [
                Memory {
                    base,
                    index,
                    scale,
                    address_bits: 64,
                    segment: None,
                    displacement,
                    ..
                },
            ],
        ) => {
            let get = |r: &str| s[integer_view(r, 64)?.0];
            let base = match base {
                Some(r) => get(r)?,
                None => Span::one(0),
            };
            let extra = match index {
                Some(r) => get(r)?.scale(u64::from(*scale), max)?,
                None => Span::one(0),
            };
            let hi = base.hi.checked_add(extra.hi)?;
            Span {
                lo: base.lo.checked_add(extra.lo)?,
                hi,
                step: gcd(base.step, extra.step),
            }
            .shift(i64::from(*displacement), max)
        }
        _ => None,
    }
}

fn narrow_result(i: &Decoded, s: &State, dst: Operand, src: &[Operand]) -> Option<Span> {
    let Register { name, bits } = dst else {
        return None;
    };
    let (r, 0) = integer_view(name, bits)? else {
        return None;
    };
    let old = s[r];
    // SETcc writes a single low byte. Keep all possible upper bytes.
    if bits == 8 && i.mnemonic.starts_with("set") && src.is_empty() {
        let x = old?;
        return Some(Span {
            lo: x.lo & !255,
            hi: (x.hi & !255) + 1,
            step: 1,
        });
    }
    if !matches!(bits, 32 | 64) {
        return None;
    }
    match (i.mnemonic, src) {
        (
            "movzx",
            [
                Register {
                    name,
                    bits: width @ (8 | 16),
                },
            ],
        ) => {
            let (k, 0) = integer_view(name, *width)? else {
                return None;
            };
            s[k].filter(|v| v.hi < (1 << width))
        }
        ("tzcnt" | "lzcnt" | "popcnt", [_]) => Some(Span::cap(u64::from(bits))),
        ("or" | "xor", [op @ Immediate { .. }]) => {
            let v = imm(*op)?;
            let x = read(dst, s)?;
            let high = x.hi.max(v);
            Some(Span::cap(
                u64::MAX.checked_shr(high.leading_zeros()).unwrap_or(0),
            ))
        }
        (op, [o @ Register { bits: b, .. }]) if op.starts_with("cmov") && *b == bits => {
            Some(old?.join(read(*o, s)?))
        }
        _ => None,
    }
}
fn step(i: &Decoded, s: &mut State, relocated: bool) {
    if i.flow == Flow::Call {
        for (n, v) in s.iter_mut().enumerate() {
            if !nonvolatile(n as u8) {
                *v = None;
            }
        }
        return;
    }
    if matches!(i.flow, Flow::Conditional | Flow::Jump) && i.mnemonic.starts_with('j') {
        return;
    }
    if i.modifier.is_some() {
        s.fill(None);
        return;
    }
    match i.mnemonic {
        "cmp" | "test" | "bt" | "nop" | "endbr64" | "vzeroupper" => return,
        // Sign extension into the high half of RDX:RAX only defines RDX.
        // Drop the full destination fact even for the dword form.
        "cdq" | "cqo" if relocated && i.flow == Flow::Next && i.operands.is_empty() => {
            s[2] = None;
            return;
        }
        "cdqe" if i.flow == Flow::Next && i.operands.is_empty() => {
            s[0] = s[0].and_then(Span::nonnegative_dword);
            return;
        }
        "mul" | "div" | "idiv" | "imul" if i.operands.len() == 1 => {
            // Unsigned MUL writes the upper half to (E)DX. Both operands
            // must be read before overwriting either implicit destination.
            s[2] = match i.operands[0] {
                src @ Register { bits: bits @ (32 | 64), .. }
                    if relocated && i.mnemonic == "mul" && i.flow == Flow::Next =>
                {
                    let max = u64::MAX >> (64 - bits);
                    let lhs = s[0].map_or(max, |v| v.hi.min(max));
                    let rhs = read(src, s).map_or(max, |v| v.hi);
                    let product = u128::from(lhs) * u128::from(rhs);
                    Some(Span::cap((product >> bits) as u64))
                }
                _ => None,
            };
            s[0] = None;
            return;
        }
        _ if relocated
            && i.flow == Flow::Next
            && (i.operands.first().is_some_and(|op| {
                matches!(op, Register { name, .. } if name.starts_with("xmm") || name.starts_with("ymm"))
            }) || (matches!(i.operands.first(), Some(Memory { .. }))
                && i.operands.get(1).is_some_and(|op| {
                    matches!(op, Register { name, .. } if name.starts_with("xmm") || name.starts_with("ymm"))
                }))) =>
        {
            return;
        }
        "bts" | "btr" | "btc" if relocated => {
            if let Some(r) = i.operands.first().copied().and_then(reg_num) {
                s[usize::from(r)] = None;
            }
            return;
        }
        op if ops::integer(op)
            || op == "imul"
            || op.starts_with("cmov")
            || op.starts_with("set")
            || slots::caller_vector_move(op)
            || slots::caller_vector_compute(op) => {}
        _ => {
            s.fill(None);
            return;
        }
    }
    if let Some((&dst, src)) = i.operands.split_first()
        && let Some(n) = reg_num(dst)
    {
        s[n as usize] = if relocated && let Some(span) = narrow_result(i, s, dst, src) {
            Some(span)
        } else if relocated
            && i.mnemonic == "add"
            && let Register {
                bits: width @ (32 | 64),
                ..
            } = dst
            && let [r @ Register { bits, .. }] = src
            && *bits == width
        {
            let max = if width == 32 {
                u64::from(u32::MAX)
            } else {
                u64::MAX
            };
            read(dst, s)
                .zip(read(*r, s))
                .and_then(|(x, y)| x.add(y, max))
        } else {
            result(i, s, dst, src)
        }
        .or_else(|| {
            // A full dword definition clears the upper half, even for an
            // unknown input. A conditional write cannot establish this.
            (relocated
                && matches!(dst, Register { bits: 32, .. })
                && i.flow == Flow::Next
                && matches!(i.mnemonic, "mov" | "movsx"))
            .then(|| Span::cap(u64::from(u32::MAX)))
        });
    }
}
// On a nonzero edge remove the exact zero element, retaining the
// congruence class instead of admitting an arbitrary byte offset.
fn nonzero(mut x: Span) -> Option<Span> {
    if x.lo == 0 {
        if x.hi == 0 {
            return None;
        }
        x.lo = x.step.max(1);
    }
    (x.lo <= x.hi).then_some(x)
}

fn constrain(
    b: &cfg::Block,
    kind: EdgeKind,
    s: &mut State,
    prior: &State,
    relocated: bool,
) -> bool {
    let [.., cmp, j] = b.instructions.as_slice() else {
        return true;
    };
    let i = &cmp.instruction;
    if i.modifier.is_some()
        || j.instruction.flow != Flow::Conditional
        || !matches!(kind, EdgeKind::Taken | EdgeKind::Fallthrough)
    {
        return true;
    }
    let [
        r @ Register {
            bits: bits @ (8 | 16 | 32 | 64),
            ..
        },
        rest @ ..,
    ] = i.operands.as_slice()
    else {
        return true;
    };
    let Some(reg) = reg_num(*r).map(usize::from) else {
        return true;
    };
    // A narrow comparison constrains the full index only if its upper bits are already zero.
    if *bits < 32 {
        let Register { name, .. } = *r else {
            return true;
        };
        if !relocated
            || i.mnemonic != "cmp"
            || integer_view(name, *bits) != Some((reg, 0))
            || s[reg].is_none_or(|v| v.hi >= 1 << bits)
        {
            return true;
        }
    }
    let equal = match j.instruction.mnemonic {
        "je" => Some(kind == EdgeKind::Taken),
        "jne" => Some(kind == EdgeKind::Fallthrough),
        _ => None,
    };
    if i.mnemonic != "cmp" {
        if let Some(eq) = equal
            && (matches!(i.mnemonic, "inc" | "dec" | "add" | "sub")
                || (i.mnemonic == "test" && rest == [*r]))
            && let Some(x) = s[reg]
            && (*bits == 64 || x.hi <= u64::from(u32::MAX))
        {
            s[reg] = if eq {
                (x.lo == 0).then_some(Span::one(0))
            } else {
                nonzero(x)
            };
            return s[reg].is_some();
        }
        return true;
    }
    let [v] = rest else { return true };
    // A reverse loop may end one stride below zero. For adjacent
    // ADD r,-k / CMP r,-k the equality is equivalent to pre-ADD r == 0,
    // even across wraparound. Narrow before subtracting, and only keep a
    // non-wrapping interval on the continuation.
    if *bits >= 32
        && equal == Some(false)
        && let [.., update, _, _] = b.instructions.as_slice()
        && update.instruction.mnemonic == "add"
        && update.instruction.modifier.is_none()
        && update.instruction.operands == i.operands
        && let Some(n) = delta("add", *v).filter(|n| *n < 0)
        && let Some(x) = prior[reg]
        && (*bits == 64 || x.hi <= u64::from(u32::MAX))
    {
        let Some(x) = nonzero(x) else { return false };
        s[reg] = x.shift(n, u64::MAX);
        return true;
    }
    let bound_span = if let Some(n) = imm(*v) {
        Span::one(n)
    } else if relocated
        && let Register {
            bits: rbits @ (32 | 64),
            ..
        } = *v
        && let Some(other) = reg_num(*v).and_then(|r| s[usize::from(r)])
        && (rbits == 64 || other.hi <= u64::from(u32::MAX))
    {
        other
    } else {
        return true;
    };
    let slot = &mut s[reg];
    let mut x = slot.unwrap_or(Span::cap(u64::MAX));
    if *bits == 32 && x.hi > u64::from(u32::MAX) {
        return true;
    }
    match (j.instruction.mnemonic, kind == EdgeKind::Taken) {
        ("jg", false) | ("jle", true)
            if relocated && x.hi < 1u64 << (bits - 1) && bound_span.hi < 1u64 << (bits - 1) =>
        {
            x.hi = x.hi.min(bound_span.hi)
        }
        ("jge", false) | ("jl", true)
            if relocated && x.hi < 1u64 << (bits - 1) && bound_span.hi < 1u64 << (bits - 1) =>
        {
            if bound_span.hi == 0 {
                return false;
            }
            x.hi = x.hi.min(bound_span.hi - 1);
        }
        ("ja", false) | ("jbe", true) => x.hi = x.hi.min(bound_span.hi),
        ("jae", false) | ("jb", true) => {
            if bound_span.hi == 0 {
                return false;
            }
            x.hi = x.hi.min(bound_span.hi - 1);
        }
        ("je", true) | ("jne", false) => {
            if bound_span.hi < x.lo || bound_span.lo > x.hi {
                return false;
            }
            // Intersecting a strided span must not change its residue.
            if bound_span.lo > x.lo && x.step > 1 {
                x.step = 1;
            }
            x.lo = x.lo.max(bound_span.lo);
            x.hi = x.hi.min(bound_span.hi);
            if x.lo == x.hi {
                x.step = 0;
            }
        }
        ("je", false) | ("jne", true) if bound_span.lo == 0 && bound_span.hi == 0 => {
            *slot = nonzero(x);
            return slot.is_some();
        }
        ("je", false) | ("jne", true)
            if bound_span.lo == bound_span.hi && x.hi == bound_span.hi =>
        {
            if x.lo == bound_span.hi {
                return false;
            }
            x.hi -= 1;
        }
        _ => return true,
    }
    if x.hi < x.lo {
        return false;
    }
    if x.step > 0 {
        x.hi -= (x.hi - x.lo) % x.step;
    }
    *slot = Some(x);
    true
}

// A countdown and the index it limits often live in different registers.
// Joining the backedge before the countdown reaches zero loses that
// relationship. Replay a short single-block loop only when each branch
// has a unique outcome. Keep a hull for the body and the exact exit state.
fn counted_loop(b: &cfg::Block, mut head: State, budget: &mut usize) -> Option<(State, State)> {
    let [.., update, branch] = b.instructions.as_slice() else {
        return None;
    };
    if branch.instruction.mnemonic != "jne"
        || branch.instruction.flow != Flow::Conditional
        || !matches!(update.instruction.mnemonic, "dec" | "sub")
        || b.edges.len() != 2
        || !b.edges.iter().any(|e| {
            e.kind == EdgeKind::Taken
                && e.resolution == Resolution::Block
                && e.target_rva == Some(i64::from(b.begin_rva))
        })
        || !b.edges.iter().any(|e| {
            e.kind == EdgeKind::Fallthrough
                && e.resolution == Resolution::Block
                && e.target_rva == Some(i64::from(b.end_rva))
        })
    {
        return None;
    }
    let mut body = head;
    let cost = 1 + b.instructions.len() + 16;
    for _ in 0..64 {
        *budget = budget.checked_sub(cost)?;
        let mut after = head;
        for loc in &b.instructions {
            step(&loc.instruction, &mut after, true);
        }
        let mut back = after;
        let taken = constrain(b, EdgeKind::Taken, &mut back, &[None; 16], true);
        let exits = constrain(b, EdgeKind::Fallthrough, &mut after, &[None; 16], true);
        match (taken, exits) {
            (false, true) => return Some((body, after)),
            (true, false) => {
                for (old, next) in body.iter_mut().zip(back) {
                    *old = old.zip(next).map(|(a, b)| a.join(b));
                }
                head = back;
            }
            _ => return None,
        }
    }
    None
}

#[path = "fixed_leaf_limits.rs"]
mod leaf_limits;
#[path = "fixed_spills.rs"]
mod spills;

type Cache = std::cell::OnceCell<Option<BTreeMap<u32, (u64, u64)>>>;
#[derive(Default)]
struct Facts {
    indexed: BTreeMap<u32, (u64, u64)>,
    // Stabilized R8 bounds at direct calls, separate from address indices.
    counts: BTreeMap<u32, u8>,
}

#[derive(Default)]
pub(in crate::framed) struct Bounds {
    direct: std::cell::OnceCell<Option<Facts>>,
    reloaded: Option<Cache>,
    iterations: Cache,
    local: Cache,
    guarded: Cache,
    outer: Cache,
}
impl Bounds {
    pub(super) fn new(reloads: bool) -> Self {
        Self {
            direct: std::cell::OnceCell::new(),
            reloaded: reloads.then(Cache::new),
            iterations: Cache::new(),
            local: Cache::new(),
            guarded: Cache::new(),
            outer: Cache::new(),
        }
    }

    // Keep the most recent proof even when it exceeds the private frame.
    // The caller may still establish a checked incoming home interval.
    pub(super) fn access_range(
        &self,
        compiler: &RangeCompiler<'_, '_>,
        g: &cfg::Graph,
        pc: u32,
        relocated: bool,
        usable: u32,
    ) -> Option<(u64, u64)> {
        let mut best = self.range(g, pc, relocated);
        if !relocated || self.reloaded.is_none() {
            return best;
        }
        let fits = |(_, hi)| hi <= u64::from(usable);
        for retry in [
            Self::reloaded,
            Self::early_iterations,
            Self::local_iterations,
        ] {
            if best.is_some_and(fits) {
                return best;
            }
            best = retry(self, g, pc).or(best);
        }
        if best.is_some_and(fits) {
            return best;
        }
        self.guarded
            .get_or_init(|| spills::guarded(g, &leaf_limits::limits(compiler.image_analyzer(), g)))
            .as_ref()
            .and_then(|m| m.get(&pc))
            .copied()
            .or(best)
    }

    fn partition(
        cache: &Cache,
        g: &cfg::Graph,
        pc: u32,
        mode: spills::Partition,
    ) -> Option<(u64, u64)> {
        cache
            .get_or_init(|| spills::solve(g, mode))
            .as_ref()?
            .get(&pc)
            .copied()
    }

    pub(super) fn reloaded(&self, g: &cfg::Graph, pc: u32) -> Option<(u64, u64)> {
        Self::partition(self.reloaded.as_ref()?, g, pc, spills::Partition::Merged)
    }

    pub(super) fn early_iterations(&self, g: &cfg::Graph, pc: u32) -> Option<(u64, u64)> {
        self.reloaded.as_ref()?;
        Self::partition(&self.iterations, g, pc, spills::Partition::Global)
    }

    pub(super) fn local_iterations(&self, g: &cfg::Graph, pc: u32) -> Option<(u64, u64)> {
        self.reloaded.as_ref()?;
        Self::partition(&self.local, g, pc, spills::Partition::Local)
            .or_else(|| self.outer_iterations(g, pc))
    }

    pub(in crate::framed) fn outer_iterations(
        &self,
        g: &cfg::Graph,
        pc: u32,
    ) -> Option<(u64, u64)> {
        Self::partition(&self.outer, g, pc, spills::Partition::Outer)
    }

    #[cfg(test)]
    pub(super) fn at(&self, g: &cfg::Graph, pc: u32) -> Option<u64> {
        self.range(g, pc, false).map(|(_, hi)| hi)
    }
    pub(in crate::framed) fn range(
        &self,
        g: &cfg::Graph,
        pc: u32,
        relocated: bool,
    ) -> Option<(u64, u64)> {
        self.direct
            .get_or_init(|| solve(g, relocated))
            .as_ref()?
            .indexed
            .get(&pc)
            .copied()
    }

    pub(in crate::framed) fn byte_count(&self, g: &cfg::Graph, pc: u32) -> Option<u8> {
        self.direct
            .get_or_init(|| solve(g, true))
            .as_ref()?
            .counts
            .get(&pc)
            .copied()
    }
}
fn solve(g: &cfg::Graph, relocated: bool) -> Option<Facts> {
    solve_with_loops(g, relocated, |_, _| {})
}

// A proven self-loop can move two cursors through a local buffer.
// The scalar solver supplies the entry count and invariant stride. Require
// exactly one advance of each cursor per iteration, including the last.
#[derive(Clone, Copy)]
pub(in crate::framed) struct CopyLoop {
    pub trips: usize,
    pub stride: i32,
    pub cursors: [usize; 2],
    pub step: usize,
    pub counter: usize,
}

impl CopyLoop {
    pub(in crate::framed) fn span(&self, frame: &Frame, last: i32) -> Option<(i32, u16)> {
        let extra = self
            .stride
            .checked_mul(i32::try_from(self.trips.checked_sub(1)?).ok()?)?;
        let lo = last.checked_sub(extra)?;
        let start = lo.checked_sub(frame.size())?;
        let end = last.checked_sub(frame.size())?.checked_add(16)?;
        frame
            .owns_local(start, end)
            .then_some((lo, u16::try_from(extra).ok()?))
    }
    fn parse(b: &cfg::Block, entry: State) -> Option<Self> {
        let [body @ .., update, branch] = b.instructions.as_slice() else {
            return None;
        };
        if b.instructions
            .iter()
            .any(|l| l.instruction.modifier.is_some())
            || update.instruction.mnemonic != "sub"
            || branch.instruction.mnemonic != "jne"
        {
            return None;
        }
        let [n @ Register { bits: 32 | 64, .. }, one] = update.instruction.operands.as_slice()
        else {
            return None;
        };
        if imm(*one)? != 1 {
            return None;
        }
        let gpr = |op: Operand| {
            reg_num(op)
                .map(usize::from)
                .filter(|r| !matches!(*r, 4 | 5))
        };
        let exact = |r: usize| entry[r].filter(|s| s.lo == s.hi).map(|s| s.lo);
        let counter = gpr(*n)?;
        let trips = usize::try_from(exact(counter)?).ok()?;
        if !(2..=64).contains(&trips) {
            return None;
        }
        let mut advances = vec![];
        let mut bases = BTreeSet::new();
        for l in body {
            let i = &l.instruction;
            if i.flow != Flow::Next {
                return None;
            }
            match (i.mnemonic, i.operands.as_slice()) {
                (
                    "add",
                    [
                        dst @ Register { bits: 64, .. },
                        src @ Register { bits: 64, .. },
                    ],
                ) => advances.push((gpr(*dst)?, gpr(*src)?)),
                (
                    "movups" | "movdqu" | "movaps" | "movdqa",
                    [
                        Memory {
                            base: Some(base),
                            index: None,
                            segment: None,
                            address_bits: 64,
                            bits: 128,
                            ..
                        },
                        Register { name, bits: 128 },
                    ]
                    | [
                        Register { name, bits: 128 },
                        Memory {
                            base: Some(base),
                            index: None,
                            segment: None,
                            address_bits: 64,
                            bits: 128,
                            ..
                        },
                    ],
                ) if name.starts_with("xmm") => {
                    let (r, 0) = integer_view(base, 64)? else {
                        return None;
                    };
                    bases.insert(r);
                }
                _ => return None,
            }
        }
        let &[(x, step), (y, other)] = advances.as_slice() else {
            return None;
        };
        if step != other
            || BTreeSet::from([x, y, step, counter]).len() != 4
            || bases != BTreeSet::from([x, y])
        {
            return None;
        }
        let stride = i32::try_from(exact(step)?).ok()?;
        (stride > 0).then_some(Self {
            trips,
            stride,
            cursors: [x, y],
            step,
            counter,
        })
    }
}

pub(in crate::framed) fn copy_loops(g: &cfg::Graph) -> Option<BTreeMap<u32, CopyLoop>> {
    let mut copies = BTreeMap::new();
    solve_with_loops(g, true, |block, entry| {
        if let Some(proof) = CopyLoop::parse(block, entry) {
            copies.insert(block.begin_rva, proof);
        }
    })?;
    (!copies.is_empty()).then_some(copies)
}

// Revision counts belong to the destination block. Do not carry the
// predecessor's count over an edge or charge a stable join.
#[derive(Clone)]
struct Entry {
    regs: State,
    revisions: usize,
}

impl Entry {
    fn new(regs: State) -> Self {
        Self { regs, revisions: 0 }
    }

    fn merge(&mut self, incoming: &Self) -> bool {
        let before = self.regs;
        for (old, new) in self.regs.iter_mut().zip(incoming.regs) {
            *old = match (new, *old) {
                (Some(x), Some(y)) if self.revisions < 256 || x.join(y) == y => Some(x.join(y)),
                _ => None,
            };
        }
        if before == self.regs {
            return false;
        }
        self.revisions += 1;
        true
    }
}

fn solve_with_loops(
    g: &cfg::Graph,
    relocated: bool,
    mut record: impl FnMut(&cfg::Block, State),
) -> Option<Facts> {
    if g.exception.is_some()
        || !g.issues.is_empty()
        || g.edges()
            .any(|e| e.resolution == Resolution::Indirect && e.kind != EdgeKind::Call)
    {
        return None;
    }
    let mut budget = SOLVE_BUDGET;
    let mut flow = Worklist::new(g.range.begin_rva, Entry::new([None; 16]), Entry::merge);
    let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
    let mut loop_bodies = BTreeMap::new();
    let mut loop_budget = 1_000_000usize;
    while let Some(at) = flow.pop() {
        let b = blocks.get(&at)?;
        budget = budget.checked_sub(1 + b.instructions.len() + b.edges.len() * 16)?;
        let mut after = flow.get(at).regs;
        let mut prior = [None; 16];
        let unrolled = if relocated {
            counted_loop(b, after, &mut loop_budget)
        } else {
            None
        };
        // Recompute after a join. A wider input may invalidate an earlier
        // trip count, in which case normal backedge propagation takes over.
        if let Some((body, exit)) = unrolled {
            loop_bodies.insert(at, body);
            after = exit;
        } else {
            loop_bodies.remove(&at);
            for (pos, l) in b.instructions.iter().enumerate() {
                if pos + 3 == b.instructions.len() {
                    prior = after;
                }
                step(&l.instruction, &mut after, relocated);
            }
        }
        for e in b.local_edges() {
            if unrolled.is_some() && e.kind == EdgeKind::Taken {
                continue;
            }

            let pc = e.target_u32()?;
            let mut next = after;
            if unrolled.is_none() && !constrain(b, e.kind, &mut next, &prior, relocated) {
                continue;
            }
            flow.send(pc, &Entry::new(next));
        }
    }
    let mut bounds = Facts::default();
    for (at, entry) in flow.into_states() {
        let mut s = entry.regs;
        if let Some(body) = loop_bodies.get(&at) {
            record(blocks[&at], s);
            s = *body;
        }
        for l in &blocks[&at].instructions {
            // Observe the value before CALL invalidates volatile registers.
            if l.instruction.flow == Flow::Call
                && l.instruction.direct_target().is_some()
                && let Some(span) = s[8]
                && let Ok(limit) = u8::try_from(span.hi)
            {
                bounds.counts.insert(l.rva, limit);
            }
            if let Some(Memory {
                base: Some(base),
                index: Some(name),
                ..
            }) = slots::memory_operand(&l.instruction)
                && (base == "rsp" || relocated)
                && let Some((r, 0)) = integer_view(name, 64)
                && let Some(v) = s[r]
            {
                bounds.indexed.insert(l.rva, (v.lo, v.hi));
            }
            step(&l.instruction, &mut s, relocated);
        }
    }
    Some(bounds)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_invariants.rs"]
mod tests;
