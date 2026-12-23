//! Unsigned strided intervals at direct CFG joins. Unknown is top, an
//! absent block is unreachable. No result leaves the worklist before it
//! stabilizes. The resulting bound is used only for the memory footprint.
use super::*;
use Operand::{Immediate, Memory, Register};
use std::collections::VecDeque;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Span {
    lo: u64,
    hi: u64,
    step: u64,
}
type State = [Option<Span>; 16];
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
        ("movzx", [Memory { bits, .. } | Register { bits, .. }]) if matches!(bits, 8 | 16) => {
            Some(Span::cap((1u64 << bits) - 1))
        }
        ("and", [v]) => Some(Span::cap(imm(*v)?.min(max))),
        ("inc", []) => read(dst, s)?.shift(1, max),
        ("dec", []) => read(dst, s)?.shift(-1, max),
        (op @ ("add" | "sub"), [v]) => read(dst, s)?.shift(delta(op, *v)?, max),
        ("shl", [v]) if imm(*v)? < u64::from(bits) && imm(*v)? > 0 => {
            read(dst, s)?.scale(1 << imm(*v)?, max)
        }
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
        "mul" | "div" | "idiv" | "imul" if i.operands.len() == 1 => {
            s[0] = None;
            s[2] = None;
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
        s[n as usize] = if relocated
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
        };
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
            bits: bits @ (32 | 64),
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
    if equal == Some(false)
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

#[derive(Default)]
pub(super) struct Bounds(std::cell::OnceCell<Option<BTreeMap<u32, (u64, u64)>>>);
impl Bounds {
    #[cfg(test)]
    pub(super) fn at(&self, g: &cfg::Graph, pc: u32) -> Option<u64> {
        self.range(g, pc, false).map(|(_, hi)| hi)
    }
    pub(super) fn range(&self, g: &cfg::Graph, pc: u32, relocated: bool) -> Option<(u64, u64)> {
        self.0
            .get_or_init(|| solve(g, relocated))
            .as_ref()?
            .get(&pc)
            .copied()
    }
}
fn solve(g: &cfg::Graph, relocated: bool) -> Option<BTreeMap<u32, (u64, u64)>> {
    if g.exception.is_some()
        || !g.issues.is_empty()
        || g.edges()
            .any(|e| e.resolution == Resolution::Indirect && e.kind != EdgeKind::Call)
    {
        return None;
    }
    let mut budget = 2_000_000usize;
    let mut state = BTreeMap::from([(g.range.begin_rva, [None; 16])]);
    let mut queue = VecDeque::from([g.range.begin_rva]);
    let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
    let mut visits = BTreeMap::new();
    while let Some(at) = queue.pop_front() {
        let b = blocks.get(&at)?;
        budget = budget.checked_sub(1 + b.instructions.len() + b.edges.len() * 16)?;
        let mut after = state[&at];
        let mut prior = [None; 16];
        for (pos, l) in b.instructions.iter().enumerate() {
            if pos + 3 == b.instructions.len() {
                prior = after;
            }
            step(&l.instruction, &mut after, relocated);
        }
        for e in &b.edges {
            if e.resolution != Resolution::Block || e.kind == EdgeKind::Call {
                continue;
            }
            let pc = u32::try_from(e.target_rva?).ok()?;
            let mut next = after;
            if !constrain(b, e.kind, &mut next, &prior, relocated) {
                continue;
            }
            if let Some(old) = state.get(&pc) {
                let count = visits.entry(pc).or_insert(0usize);
                for (d, &v) in next.iter_mut().zip(old) {
                    *d = match (*d, v) {
                        (Some(x), Some(y)) if *count < 256 || x.join(y) == y => Some(x.join(y)),
                        _ => None,
                    };
                }
                if next == *old {
                    continue;
                }
                *count += 1;
            }
            state.insert(pc, next);
            queue.push_back(pc);
        }
    }
    let mut bounds = BTreeMap::new();
    for (at, mut s) in state {
        for l in &blocks[&at].instructions {
            if let Some(Memory {
                base: Some(base),
                index: Some(name),
                ..
            }) = slots::memory_operand(&l.instruction)
                && (base == "rsp" || (relocated && base == "rbp"))
                && let Some((r, 0)) = integer_view(name, 64)
                && let Some(v) = s[r]
            {
                bounds.insert(l.rva, (v.lo, v.hi));
            }
            step(&l.instruction, &mut s, relocated);
        }
    }
    Some(bounds)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_invariants.rs"]
mod tests;
