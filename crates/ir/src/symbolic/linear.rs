//! Fixed-width sums of bitwise intersections. Each term is a coefficient
//! times a word. The empty intersection is the all-ones word, i.e. -1.
//! AND distributes over the *per-bit* polynomials of Boolean expressions.
//! A sum carrying between positions must instead become a fresh atom when
//! used as an operand of AND, OR or XOR.
use super::*;

const MAX_TERMS: usize = 24;
const MAX_FACTORS: usize = 6;

// Keep a complement visible even when the source already has a
// multi-term arithmetic form. All identities use wrapping subtraction.
pub(super) fn complement(op: Op, ty: Type, slots: &[(Type, Bits)], ops: &HashMap<Value, Op>) -> Op {
    use Binary::*;
    let Op::Binary { kind, lhs, rhs } = op else {
        return op;
    };
    let is = |v: Value, n| slots[v.0 as usize].1.concrete(ty) == Some(n);
    if kind == Add {
        for (x, y) in [(lhs, rhs), (rhs, lhs)] {
            if is(x, ty.mask())
                && let Some(&binary_op!(Mul, a, b)) = ops.get(&y)
            {
                if is(a, ty.mask()) {
                    return Op::Not { source: b };
                }
                if is(b, ty.mask()) {
                    return Op::Not { source: a };
                }
            }
        }
    }
    match kind {
        Sub if let Some(&binary_op!(Or, a, b)) = ops.get(&lhs)
            && let Some(&binary_op!(And, c, d)) = ops.get(&rhs)
            && ((a, b) == (c, d) || (a, b) == (d, c)) =>
        {
            Op::Binary {
                kind: Xor,
                lhs: a,
                rhs: b,
            }
        }
        Xor if is(rhs, ty.mask()) => Op::Not { source: lhs },
        Xor | Sub if is(lhs, ty.mask()) => Op::Not { source: rhs },
        Sub if is(lhs, 0)
            && let Some(&Op::Extend {
                source,
                signed: false,
            }) = ops.get(&rhs)
            && slots[source.0 as usize].0 == Type::I1 =>
        {
            Op::Extend {
                source,
                signed: true,
            }
        }
        Sub if is(rhs, 1)
            && let Some(&binary_op!(Sub, a, b)) = ops.get(&lhs)
            && is(a, 0) =>
        {
            Op::Not { source: b }
        }
        Sub if is(lhs, 0)
            && let Some(&binary_op!(Add, a, b)) = ops.get(&rhs) =>
        {
            if is(a, 1) {
                Op::Not { source: b }
            } else if is(b, 1) {
                Op::Not { source: a }
            } else {
                op
            }
        }
        _ => op,
    }
}

// Both ordinary SSA expressions and paired, edge-specific memory/register
// queries use the same ring. The atom type determines when two inputs match.
#[derive(Clone, Eq, PartialEq, Hash)]
pub(in crate::ir) struct Form<A = Value>(pub(in crate::ir) BTreeMap<Vec<A>, u64>);

impl<A> Default for Form<A> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<A: Ord + Clone> Form<A> {
    pub(in crate::ir) fn atom(v: A) -> Self {
        Self(BTreeMap::from([(vec![v], 1)]))
    }

    pub(in crate::ir) fn add(&mut self, key: Vec<A>, k: u64, mask: u64) -> Option<()> {
        if key.len() > MAX_FACTORS {
            return None;
        }
        let n = self.0.get(&key).copied().unwrap_or(0).wrapping_add(k) & mask;
        if n == 0 {
            self.0.remove(&key);
        } else {
            self.0.insert(key, n);
        }
        (self.0.len() <= MAX_TERMS).then_some(())
    }

    pub(in crate::ir) fn scaled(&mut self, other: &Self, factor: u64, mask: u64) -> Option<()> {
        for (key, &n) in &other.0 {
            self.add(key.clone(), n.wrapping_mul(factor), mask)?;
        }
        Some(())
    }

    pub(in crate::ir) fn intersection(
        &mut self,
        a: &Self,
        b: &Self,
        k: u64,
        mask: u64,
    ) -> Option<()> {
        if a.0.len() * b.0.len() > MAX_TERMS * 2 {
            return None;
        }
        for (left, &x) in &a.0 {
            for (right, &y) in &b.0 {
                let mut key = left.clone();
                key.extend_from_slice(right);
                key.sort_unstable();
                key.dedup();
                self.add(key, x.wrapping_mul(y).wrapping_mul(k), mask)?;
            }
        }
        Some(())
    }
}

impl<A: Eq> Form<A> {
    // A sum of intersections can itself be a bitwise function. Evaluate
    // the polynomial on a single bit of each atom. If every assignment
    // yields 0 or 1 modulo the word width, reassembling those bits cannot
    // carry between positions. Otherwise keep the sum as an opaque atom.
    pub(in crate::ir) fn bitwise(&self, mask: u64) -> bool {
        const VARIABLES: usize = 4;
        let mut atoms = [None; VARIABLES];
        let mut n = 0;
        let mut table = [0u64; 1 << VARIABLES];
        for (term, &k) in &self.0 {
            let mut index = 0;
            for v in term {
                let i = atoms[..n].iter().position(|&x| x == Some(v)).unwrap_or(n);
                if i == VARIABLES {
                    return false;
                }
                atoms[i] = Some(v);
                n = n.max(i + 1);
                index |= 1 << i;
            }
            table[index] = k;
        }
        // Subset sums give all terms active under each assignment.
        for i in 0..n {
            for j in 0..1 << n {
                if j & (1 << i) != 0 {
                    table[j] = table[j].wrapping_add(table[j ^ (1 << i)]);
                }
            }
        }
        table[..1 << n].iter().all(|k| k & mask <= 1)
    }

    pub(in crate::ir) fn bit_pair(&self, mask: u64) -> Option<(Binary, &A, &A)> {
        if self.0.len() != 3 {
            return None;
        }
        let mut terms = self.0.iter();
        let (first, &weight) = terms.next()?;
        let [a] = first.as_slice() else {
            return None;
        };
        let (middle, &k) = terms.next()?;
        let (last, &n) = terms.next()?;
        let [b] = last.as_slice() else {
            return None;
        };
        if weight != 1 || n != 1 || !matches!(middle.as_slice(),[x,y] if x==a && y==b) {
            return None;
        }
        if k == mask {
            Some((Binary::Or, a, b))
        } else if k == mask - 1 {
            Some((Binary::Xor, a, b))
        } else {
            None
        }
    }
}

impl Form {
    fn simple(&self, mask: u64) -> Option<Reduced> {
        use Binary::*;
        let binary = |kind, lhs, rhs| Some(Reduced::Op(Op::Binary { kind, lhs, rhs }));
        let mut terms = self.0.iter();
        let Some((key, &k)) = terms.next() else {
            return Some(Reduced::Op(Op::Constant { bits: 0 }));
        };
        if self.0.len() == 1 {
            return match key.as_slice() {
                [] => Some(Reduced::Op(Op::Constant {
                    bits: k.wrapping_neg() & mask,
                })),
                &[v] if k == 1 => Some(Reduced::Copy(v)),
                &[a, b] if k == 1 => binary(And, a, b),
                _ => None,
            };
        }
        let (second, &s) = terms.next()?;
        if self.0.len() == 2 {
            return match (key.as_slice(), second.as_slice()) {
                ([], &[a]) if k == 1 && s == mask => Some(Reduced::Op(Op::Not { source: a })),
                (&[a], &[b]) if k == 1 && s == 1 => binary(Add, a, b),
                (&[a], &[b]) if k == 1 && s == mask => binary(Sub, a, b),
                (&[a], &[b]) if k == mask && s == 1 => binary(Sub, b, a),
                _ => None,
            };
        }
        let (kind, &a, &b) = self.bit_pair(mask)?;
        binary(kind, a, b)
    }
}

#[derive(Default)]
pub(in crate::ir) struct Relations {
    by_value: HashMap<Value, (Form, bool)>,
    by_form: HashMap<(Type, Form), Value>,
    complements: HashMap<Value, Form>,
}

impl Relations {
    // An exact base plus displacement, modulo 2^64. Keep the original
    // graph as evidence when presenting this shorter expression.
    pub fn offset(&self, v: Value) -> Option<(Value, u64)> {
        let f = self.get(v, false);
        let mut base = None;
        let mut offset = 0;
        for (key, k) in f.0 {
            match key.as_slice() {
                [] => offset = k.wrapping_neg(),
                [id] if k == 1 && base.is_none() => base = Some(*id),
                _ => return None,
            }
        }
        Some((base?, offset))
    }
    /// Each even coefficient on a term containing x gains at least
    /// one low zero over x. The remaining terms supply a fixed bound.
    pub fn progress(&self, x: Value, next: Value, ty: Type) -> u8 {
        let mut n = ty.bits();
        for (key, k) in self.get(next, false).0 {
            if key.contains(&x) && k & 1 == 0 {
                continue;
            }
            n = n.min(k.trailing_zeros() as u8);
        }
        n
    }

    /// Return the largest n such that every coefficient of the difference
    /// is divisible by 2^n. The fact is unconditional for this slice.
    pub fn sum_bits(&self, before: [Value; 2], after: [Value; 2], ty: Type) -> u8 {
        let mut delta = Form::default();
        for (pair, scale) in [(before, 1), (after, ty.mask())] {
            for id in pair {
                if delta
                    .scaled(&self.get(id, false), scale, ty.mask())
                    .is_none()
                {
                    return 0;
                }
            }
        }
        delta
            .0
            .values()
            .fold(ty.bits(), |bits, k| bits.min(k.trailing_zeros() as u8))
    }
    fn get(&self, v: Value, bitwise: bool) -> Form {
        if bitwise && let Some(f) = self.complements.get(&v) {
            return f.clone();
        }
        if let Some((f, pure)) = self.by_value.get(&v)
            && (!bitwise || *pure)
        {
            f.clone()
        } else {
            Form::atom(v)
        }
    }

    pub(in crate::ir) fn reduce(
        &mut self,
        v: Value,
        ty: Type,
        op: Op,
        slots: &[(Type, Bits)],
        ops: &HashMap<Value, Op>,
        stats: &mut Stats,
    ) -> Reduced {
        use Binary::*;
        let mask = ty.mask();
        let mut out = Form::default();
        let mut pure = false;
        let unchanged = Reduced::Op(op);
        let exact = |id: Value| slots[id.0 as usize].1.concrete(ty);
        let build = (|| {
            match op {
                Op::Constant { bits } => {
                    pure = bits == 0 || bits == mask;
                    out.add(vec![], bits.wrapping_neg(), mask)?;
                }
                Op::Not { source } => {
                    // Arithmetic negation minus one, including non-Boolean inputs.
                    pure = self.by_value.get(&source).is_none_or(|(_, b)| *b);
                    out.add(vec![], 1, mask)?;
                    out.scaled(&self.get(source, false), mask, mask)?;
                }
                // Writing back a low slice after adding a constant is
                // equivalent to a full-width addition only if no carry
                // can escape the slice.
                Op::Insert {
                    base,
                    part,
                    offset: 0,
                } => {
                    let &binary_op!(Add, lhs, rhs) = ops.get(&part)? else {
                        return None;
                    };
                    let narrow = slots[part.0 as usize].0;
                    let delta = [(lhs, rhs), (rhs, lhs)].into_iter().find_map(|(lo, k)| {
                        let Some(&Op::Extract { source, offset: 0 }) = ops.get(&lo) else {
                            return None;
                        };
                        if source != base && !matches!(ops.get(&base),Some(Op::Extend{source:s,..}) if *s == source) {
                            return None;
                        }
                        let b = slots[lo.0 as usize].1;
                        let max = b.value | (!b.known & narrow.mask());
                        let n = slots[k.0 as usize].1.concrete(narrow)?;
                        (n <= narrow.mask() - max).then_some(n)
                    })?;
                    out = self.get(base, false);
                    out.add(vec![], delta.wrapping_neg(), mask)?;
                }
                Op::Binary { kind, lhs, rhs } => match kind {
                    Add | Sub => {
                        out = self.get(lhs, false);
                        out.scaled(
                            &self.get(rhs, false),
                            if kind == Add { 1 } else { mask },
                            mask,
                        )?;
                    }
                    Mul | Shl => {
                        let (src, scale) = if kind == Shl {
                            (
                                lhs,
                                1u64.checked_shl(exact(rhs)?.min(64) as u32).unwrap_or(0),
                            )
                        } else if let Some(k) = exact(lhs) {
                            (rhs, k)
                        } else {
                            (lhs, exact(rhs)?)
                        };
                        out.scaled(&self.get(src, false), scale, mask)?;
                    }
                    And | Or | Xor => {
                        pure = true;
                        let (a, b) = (self.get(lhs, true), self.get(rhs, true));
                        if kind == And {
                            out.intersection(&a, &b, 1, mask)?;
                        } else {
                            out.scaled(&a, 1, mask)?;
                            out.scaled(&b, 1, mask)?;
                            out.intersection(
                                &a,
                                &b,
                                if kind == Or { mask } else { mask - 1 },
                                mask,
                            )?;
                        }
                    }
                    _ => return None,
                },
                _ => return None,
            }
            Some(())
        })();
        if build.is_none() {
            if matches!(
                op,
                Op::Binary {
                    kind: Add | Sub | And | Or | Xor,
                    ..
                } | Op::Not { .. }
            ) {
                stats.form_cuts += 1;
            }
            return unchanged;
        }
        if let Some(&root) = self.by_form.get(&(ty, out.clone())) {
            stats.reused += 1;
            return Reduced::Copy(root);
        }
        let result = out.simple(mask).unwrap_or(unchanged);
        if result != unchanged {
            stats.algebraic += 1;
        }
        if let Reduced::Op(reduced) = result {
            let pure = pure || out.bitwise(mask);
            // A complement has a bitwise description even when its
            // source carries between positions. Treat that source as
            // one opaque input instead of distributing through it.
            if !pure && let Op::Not { source } = reduced {
                let mut bits = Form::default();
                if bits.add(Vec::new(), 1, mask).is_some()
                    && bits.scaled(&self.get(source, true), mask, mask).is_some()
                {
                    self.complements.insert(v, bits);
                }
            }
            self.by_form.insert((ty, out.clone()), v);
            self.by_value.insert(v, (out, pure));
        }
        result
    }
}
