//! Demand-driven translation of the selected expression slice. All
//! operations here are fixed-width, low bit first. Unsupported operations
//! get fresh unknown bits under the masks already proved by the IR.
use super::bdd::{Bit, Checked, FALSE, Limit, Manager, TRUE};
use crate::ir::{Binary, Bits, ByteSources, Count, Op, Type, Value};
use std::{collections::HashMap, rc::Rc};

pub(super) type Word = Rc<[Bit]>;

/// A word whose nonzero bits are selected from a second input by a
/// shifted base expression. These constants are local to the proof.
#[derive(serde::Serialize)]
pub(super) struct MaskedDelta {
    pub mask: u64,
    pub displacement: u64,
    pub shift: u8,
    pub inverted: bool,
}
pub(super) const MAX_EXPRESSIONS: usize = 32_768;

pub(super) enum Expr {
    Alias(Value),
    Operation(Op),
    EqualConstant(Value, u64),
    SignedLess(Value, Value),
    Bytes(ByteSources),
}

#[derive(Default)]
pub(super) struct Circuit {
    pub mgr: Manager,
    pub order: HashMap<Value, u32>,
    defs: HashMap<Value, Expr>,
    cache: HashMap<Value, Word>,
    pub limit: Option<Limit>,
    pub opaque: usize,
    prefix: Option<usize>,
}
impl Circuit {
    /// A separate cache for a modular projection of a word. Only record
    /// operations whose low bits are independent of the discarded bits.
    /// In particular, comparisons, right shifts and counts need full words.
    pub fn low_bits(n: usize, ops: &HashMap<Value, Op>, slots: &[(Type, Bits)]) -> Self {
        use Binary::*;
        debug_assert!((1..=4).contains(&n));
        let mut circuit = Self {
            prefix: Some(n),
            ..Self::default()
        };
        for (&id, &op) in ops {
            let op = match op {
                Op::Not { .. }
                | Op::Extend { .. }
                | Op::Extract { offset: 0, .. }
                | Op::Select { .. }
                | Op::Binary {
                    kind: Add | Sub | Or | Xor | And,
                    ..
                } => op,
                binary_op!(Mul, lhs, rhs) if n == 1 => Op::binary(And, lhs, rhs),
                Op::Binary { kind: Mul, .. } => op,
                Op::Insert {
                    part, offset: 0, ..
                } if slots[part.0 as usize].0.bits() as usize >= n => Op::extract(part, 0),
                Op::Insert { base, offset, .. } if offset as usize >= n => Op::extract(base, 0),
                Op::Binary { kind: Shl, rhs, .. } => {
                    let (ty, bits) = slots[rhs.0 as usize];
                    // Truncating a shift count could turn a large shift
                    // into a smaller one. Require a lossless projection.
                    if !bits.concrete(ty).is_some_and(|k| k < 1 << n) {
                        continue;
                    }
                    op
                }
                _ => continue,
            };
            circuit.record(id, Expr::Operation(op));
        }
        circuit
    }

    pub fn record(&mut self, id: Value, mut expr: Expr) {
        if self.limit.is_some() {
            return;
        }
        if self.defs.len() >= MAX_EXPRESSIONS {
            self.limit = Some(Limit::Expressions);
            return;
        }
        // Definitions are recorded in SSA order, so one lookup bypasses
        // any number of copies across edges and call namespaces.
        let resolve = |v: &mut Value| {
            if let Some(Expr::Alias(source)) = self.defs.get(v) {
                *v = *source;
            }
        };
        match &mut expr {
            Expr::Alias(v) => resolve(v),
            Expr::Operation(op) => op.operands(resolve),
            Expr::Bytes(lanes) => {
                for (v, _) in lanes.iter_mut().flatten() {
                    resolve(v);
                }
            }
            _ => {}
        }
        self.defs.insert(id, expr);
    }

    pub fn word(&mut self, root: Value, slots: &[(Type, Bits)]) -> Checked<Word> {
        if let Some(limit) = self.limit {
            return Err(limit);
        }
        // SSA chains can be much deeper than the machine call stack.
        let mut pending = vec![(root, false)];
        while let Some((id, ready)) = pending.pop() {
            self.mgr.charge(1)?;
            if self.cache.contains_key(&id) {
                continue;
            }
            if self.cache.len() >= MAX_EXPRESSIONS {
                return Err(Limit::Expressions);
            }
            let (ty, known) = slots[id.0 as usize];
            let width = (ty.bits() as usize).min(self.prefix.unwrap_or(64));
            let mask = u64::MAX >> (64 - width);
            let constant = (known.known & mask == mask).then_some(known.value & mask);
            if !ready
                && self.prefix.is_none()
                && constant.is_none()
                && let Some(&Expr::Operation(op)) = self.defs.get(&id)
                && let Some(reduced) = (super::predicate::Predicates {
                    defs: &self.defs,
                    slots,
                })
                .simplify(op)
            {
                self.defs.insert(id, reduced);
            }
            let expr = self.defs.get(&id);
            if constant.is_none()
                && !ready
                && let Some(expr) = expr
            {
                pending.push((id, true));
                let mut dep = |v| pending.push((v, false));
                match expr {
                    Expr::Alias(v) | Expr::EqualConstant(v, _) => dep(*v),
                    Expr::SignedLess(x, y) => {
                        dep(*x);
                        dep(*y);
                    }
                    Expr::Operation(op) => {
                        let mut op = *op;
                        op.operands(|v| dep(*v));
                    }
                    Expr::Bytes(lanes) => {
                        for &(store, _) in lanes.iter().flatten() {
                            dep(store);
                        }
                    }
                }
                continue;
            }
            self.mgr.charge(width)?;
            let word = if let Some(n) = constant {
                literal(n, width).into()
            } else if let Some(Expr::Alias(v)) = expr {
                self.cache[v].clone()
            } else {
                let get = |v: Value| &self.cache[&v][..];
                let translated = match expr {
                    Some(Expr::Operation(op)) => operation(&mut self.mgr, width, *op, get)?,
                    Some(Expr::EqualConstant(x, k)) => {
                        let word = get(*x);
                        let rhs = literal(*k, word.len());
                        Some(vec![equal(&mut self.mgr, word, &rhs)?])
                    }
                    Some(Expr::SignedLess(x, y)) => {
                        Some(vec![less(&mut self.mgr, get(*x), get(*y), true)?])
                    }
                    Some(Expr::Bytes(lanes)) => {
                        let mut word = Vec::with_capacity(width);
                        for (i, lane) in lanes.iter().enumerate() {
                            if let Some((store, offset)) = lane {
                                let first = 8 * usize::from(*offset);
                                word.extend_from_slice(&get(*store)[first..first + 8]);
                            } else {
                                for j in 0..8 {
                                    word.push(self.mgr.input(id.0, 8 * i + j, 0)?);
                                }
                            }
                        }
                        Some(word)
                    }
                    _ => None,
                };
                let mut out = if let Some(bits) = translated {
                    bits
                } else {
                    if expr.is_some() {
                        self.opaque += 1;
                    }
                    let group = self.order.get(&id).copied().unwrap_or_default();
                    (0..width)
                        .map(|i| self.mgr.input(id.0, i, group))
                        .collect::<Checked<Vec<_>>>()?
                };
                debug_assert_eq!(width, out.len());
                for (i, v) in out.iter_mut().enumerate() {
                    if known.known >> i & 1 != 0 {
                        *v = (known.value >> i & 1) as Bit;
                    }
                }
                out.into()
            };
            self.cache.insert(id, word);
        }
        Ok(self.cache[&root].clone())
    }

    /// Prove output = base + k under progressively stronger alignment
    /// guards. Leave all other inputs free, including every load. The
    /// guard is local to this query and never enters the expression cache.
    pub fn aligned_offset(
        &mut self,
        output: Value,
        base: Value,
        slots: &[(Type, Bits)],
        max_zero_bits: u8,
    ) -> Checked<Option<(u8, u64)>> {
        let value = self.word(output, slots)?;
        let input = self.word(base, slots)?;
        if value.len() != input.len() {
            return Ok(None);
        }
        let delta = arithmetic(&mut self.mgr, &value, &input, true)?;
        let mut guard = TRUE;
        'alignment: for bits in 0..=max_zero_bits.min(input.len() as u8 - 1) {
            if bits != 0 {
                guard = self.mgr.and(guard, input[bits as usize - 1] ^ TRUE)?;
                if guard == FALSE {
                    break;
                }
            }
            let mut offset = 0;
            for (i, &bit) in delta.iter().enumerate() {
                let set = self.mgr.and(guard, bit)?;
                if set == guard {
                    offset |= 1u64 << i;
                } else if set != FALSE {
                    continue 'alignment;
                }
            }
            return Ok(Some((bits, offset)));
        }
        Ok(None)
    }

    /// Check an offset derived under a guard again with the guard removed.
    /// Every bit of the residual must match the proposed masked input in
    /// the same canonical decision diagram, including all carry bits.
    pub fn masked_delta(
        &mut self,
        output: Value,
        base: Value,
        input: Value,
        offset: u64,
        displacements: &[u64],
        slots: &[(Type, Bits)],
    ) -> Checked<Option<MaskedDelta>> {
        let value = self.word(output, slots)?;
        let b = self.word(base, slots)?;
        let data = self.word(input, slots)?;
        let width = b.len();
        if value.len() != width || data.len() != width {
            return Ok(None);
        }
        let m = &mut self.mgr;
        let diff = arithmetic(m, &value, &b, true)?;
        let rest = arithmetic(m, &diff, &literal(offset, width), true)?;
        let mask = rest
            .iter()
            .enumerate()
            .fold(0u64, |acc, (i, &bit)| acc | (u64::from(bit != FALSE) << i));
        if mask == 0 {
            return Ok(None);
        }
        for &displacement in displacements.iter().take(8) {
            let gate = arithmetic(m, &b, &literal(displacement, width), false)?;
            for inverted in [false, true] {
                'candidate: for shift in 0..width {
                    m.charge(width)?;
                    for (i, &bit) in rest.iter().enumerate() {
                        if bit == FALSE {
                            continue;
                        }
                        let g = if i < shift { FALSE } else { gate[i - shift] };
                        if m.and(data[i], g ^ u32::from(inverted))? != bit {
                            continue 'candidate;
                        }
                    }
                    return Ok(Some(MaskedDelta {
                        mask,
                        displacement,
                        shift: shift as u8,
                        inverted,
                    }));
                }
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
include!("../../../../tests/unit/ir/paths_word.rs");

fn literal(n: u64, width: usize) -> Vec<Bit> {
    (0..width).map(|i| (n >> i & 1) as Bit).collect()
}

fn concrete(word: &[Bit]) -> Option<u64> {
    word.iter().enumerate().try_fold(0u64, |value, (i, &bit)| {
        (bit <= TRUE).then_some(value | ((bit as u64) << i))
    })
}

// Full adder or subtractor. For subtraction carry denotes the borrow.
pub(super) fn arithmetic_bit(
    m: &mut Manager,
    x: Bit,
    y: Bit,
    carry: &mut Bit,
    sub: bool,
    last: bool,
) -> Checked<Bit> {
    let diff = m.xor(x, y)?;
    let result = m.xor(diff, *carry)?;
    if !last {
        *carry = if sub {
            m.ite(diff, y, *carry)?
        } else {
            m.ite(diff, *carry, x)?
        };
    }
    Ok(result)
}

fn arithmetic(m: &mut Manager, a: &[Bit], b: &[Bit], sub: bool) -> Checked<Vec<Bit>> {
    let mut carry = FALSE;
    let mut out = Vec::with_capacity(a.len());
    for (&x, &y) in a.iter().zip(b) {
        out.push(arithmetic_bit(
            m,
            x,
            y,
            &mut carry,
            sub,
            out.len() + 1 == a.len(),
        )?);
    }
    Ok(out)
}

// A computed high bit can already depend on every lower input. Check
// the low bits first in that case to reuse carry prefixes. Plain words
// have no such dependencies and can share the suffix of the diagram.
pub(super) fn equal(m: &mut Manager, a: &[Bit], b: &[Bit]) -> Checked<Bit> {
    let simple = m.aligned(a) && m.aligned(b);
    let mut eq = TRUE;
    for i in 0..a.len() {
        let j = if simple { a.len() - 1 - i } else { i };
        let different = m.xor(a[j], b[j])?;
        eq = m.and(eq, different ^ 1)?;
        if eq == FALSE {
            break;
        }
    }
    Ok(eq)
}

// Build the predicates for a suffix of the variable order, from the
// most significant bit down. When the higher bits tie, the current
// pair decides between strict and inclusive comparison. No subtraction
// result or intermediate borrow words are needed.
fn less(m: &mut Manager, a: &[Bit], b: &[Bit], signed: bool) -> Checked<Bit> {
    if b.iter().all(|&v| v == FALSE) {
        return Ok(if signed { a[a.len() - 1] } else { FALSE });
    }
    if !m.aligned(a) || !m.aligned(b) {
        // On arithmetic inputs the carry chain already runs low to high.
        // Propagate just a borrow in the same order. Flipping both sign
        // bits converts signed order to unsigned order.
        let mut borrow = FALSE;
        for (i, (&x, &y)) in a.iter().zip(b).enumerate() {
            let diff = m.xor(x, y)?;
            let flip = Bit::from(signed && i + 1 == a.len());
            borrow = m.ite(diff, y ^ flip, borrow)?;
        }
        return Ok(borrow);
    }
    let (mut lt, mut le) = (FALSE, TRUE);
    for (i, (&x, &y)) in a.iter().zip(b).enumerate().rev() {
        let flip = Bit::from(signed && i == a.len() - 1);
        let (x, y) = (x ^ flip, y ^ flip);
        if x == y {
            continue;
        }
        let smaller = m.and(x ^ 1, y)?;
        let next = m.ite(smaller, le, lt)?;
        if i != 0 {
            let larger = m.and(x, y ^ 1)?;
            le = m.ite(larger, lt, le)?;
        }
        lt = next;
        if i != 0 && lt == le {
            break;
        }
    }
    Ok(lt)
}

fn shift(m: &mut Manager, kind: Binary, a: &[Bit], count: &[Bit]) -> Checked<Vec<Bit>> {
    // IR shifts saturate. Any x64 count masking has already been lifted.
    let fill = if kind == Binary::AShr {
        a[a.len() - 1]
    } else {
        FALSE
    };
    let mut word = a.to_vec();
    for (i, &bit) in count.iter().enumerate() {
        if bit == FALSE {
            continue;
        }
        let step = 1u64 << i;
        let mut next = vec![fill; a.len()];
        if step < a.len() as u64 {
            let n = step as usize;
            if kind == Binary::Shl {
                next[n..].copy_from_slice(&word[..a.len() - n]);
            } else {
                next[..a.len() - n].copy_from_slice(&word[n..]);
            }
        }
        for (dst, src) in word.iter_mut().zip(next) {
            *dst = m.ite(bit, src, *dst)?;
        }
    }
    Ok(word)
}

pub(super) fn operation<'a>(
    m: &mut Manager,
    width: usize,
    op: Op,
    get: impl Fn(Value) -> &'a [Bit],
) -> Checked<Option<Vec<Bit>>> {
    let out = match op {
        Op::Constant { bits } => literal(bits, width),
        Op::Extract { source, offset } => {
            get(source)[offset as usize..offset as usize + width].to_vec()
        }
        Op::Insert { base, part, offset } => {
            let mut v = get(base).to_vec();
            v[offset as usize..offset as usize + get(part).len()].copy_from_slice(get(part));
            v
        }
        Op::Extend { source, signed } => {
            let mut v = get(source).to_vec();
            let fill = if signed { v[v.len() - 1] } else { FALSE };
            v.resize(width, fill);
            v
        }
        Op::Not { source } => get(source).iter().map(|b| b ^ 1).collect(),
        Op::Parity { source } => {
            let mut p = TRUE;
            for &b in get(source).iter().take(8) {
                p = m.xor(p, b)?;
            }
            vec![p]
        }
        Op::ByteSwap { source } => get(source)
            .as_chunks::<8>()
            .0
            .iter()
            .rev()
            .flatten()
            .copied()
            .collect(),
        Op::Select { condition, yes, no } => get(yes)
            .iter()
            .zip(get(no))
            .map(|(&a, &b)| m.ite(get(condition)[0], a, b))
            .collect::<Checked<_>>()?,
        Op::FlagPreserve {
            input,
            prior,
            saved,
            overflow,
            rotate,
            mask,
            ..
        } => {
            let mut v = literal(2, width);
            for i in [0usize, 2, 4, 6, 7] {
                let j = (i + rotate as usize) % 8;
                let kept = if let Some(old) = prior {
                    get(old)[j]
                } else if mask >> j & 1 == 1 {
                    get(input)[j]
                } else {
                    FALSE
                };
                v[i] = m.or(kept, get(saved)[j])?;
            }
            v[11] = get(overflow)[0];
            v
        }
        Op::Count { kind, source } => {
            let n = (usize::BITS - width.leading_zeros()) as usize;
            let mut v = vec![FALSE; width];
            match kind {
                Count::Ones => {
                    for &one in get(source) {
                        let mut carry = one;
                        for b in &mut v[..n] {
                            let prior = *b;
                            *b = m.xor(prior, carry)?;
                            carry = m.and(prior, carry)?;
                        }
                    }
                }
                Count::LeadingZeros | Count::TrailingZeros => {
                    v = literal(width as u64, width);
                    for index in (0..width).rev() {
                        let pos = if kind == Count::TrailingZeros {
                            index
                        } else {
                            width - 1 - index
                        };
                        for (i, b) in v[..n].iter_mut().enumerate() {
                            *b = m.ite(get(source)[pos], (index >> i & 1) as Bit, *b)?;
                        }
                    }
                }
            }
            v
        }
        Op::Binary { kind, lhs, rhs } => {
            use Binary::*;
            let (a, b) = (get(lhs), get(rhs));
            match kind {
                Add | Sub => arithmetic(m, a, b, kind == Sub)?,
                Ult => vec![less(m, a, b, false)?],
                Eq => vec![equal(m, a, b)?],
                And | Or | Xor => a
                    .iter()
                    .zip(b)
                    .map(|(&x, &y)| match kind {
                        And => m.and(x, y),
                        Or => m.or(x, y),
                        _ => m.xor(x, y),
                    })
                    .collect::<Checked<_>>()?,
                Shl | LShr | AShr => shift(m, kind, a, b)?,
                Mul => {
                    let Some((mut scale, word)) = concrete(b)
                        .map(|n| (n, a))
                        .or_else(|| concrete(a).map(|n| (n, b)))
                    else {
                        return Ok(None);
                    };
                    if scale.count_ones() > 3 {
                        return Ok(None);
                    }
                    let mut v = vec![FALSE; width];
                    while scale != 0 {
                        let i = scale.trailing_zeros() as usize;
                        let mut term = vec![FALSE; width];
                        term[i..].copy_from_slice(&word[..width - i]);
                        v = arithmetic(m, &v, &term, false)?;
                        scale &= scale - 1;
                    }
                    v
                }
                Pext | Pdep => {
                    let Some(mut mask) = concrete(b) else {
                        return Ok(None);
                    };
                    let mut v = vec![FALSE; width];
                    let mut j = 0;
                    while mask != 0 {
                        let i = mask.trailing_zeros() as usize;
                        if kind == Pext {
                            v[j] = a[i];
                        } else {
                            v[i] = a[j];
                        }
                        mask &= mask - 1;
                        j += 1;
                    }
                    v
                }
                UMulHigh | SMulHigh => return Ok(None),
            }
        }
        Op::Divide { .. }
        | Op::KnownPrefix { .. }
        | Op::FlagBundle { .. }
        | Op::Undefined
        | Op::MaskedBytes { .. }
        | Op::SimdLane { .. }
        | Op::ScalarFloat { .. }
        | Op::ScanString { .. }
        | Op::ScanLast { .. }
        | Op::RepeatString { .. }
        | Op::Prefetch { .. }
        | Op::SystemBarrier { .. }
        | Op::ProcessorRead { .. }
        | Op::WriteCr8 { .. }
        | Op::WriteMxcsr { .. }
        | Op::ProcessorWrite { .. }
        | Op::PortIo { .. }
        | Op::ProcessorQuery { .. }
        | Op::LFence
        | Op::Load { .. }
        | Op::Store { .. } => return Ok(None),
    };
    Ok(Some(out))
}
