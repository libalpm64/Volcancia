//! Sparse polynomial signatures in two different rings. In word mode
//! x*x is a square. In bit mode x&x is x and coefficients are lane masks.
//! An unsupported subtree becomes an indivisible, typed class variable.
use super::*;
use Binary::*;

const TERMS: usize = 16;
const DEGREE: usize = 5;
const PAIRS: usize = 36;

#[derive(Clone, Default, Hash, Eq, PartialEq)]
struct Polynomial(BTreeMap<Vec<Value>, u64>);

impl Polynomial {
    fn add<const BIT: bool>(&mut self, mut key: Vec<Value>, c: u64, mask: u64) -> Option<()> {
        if c == 0 {
            return Some(());
        }
        key.sort_unstable();
        if BIT {
            key.dedup()
        }
        if key.len() > DEGREE {
            return None;
        }
        let prev = self.0.get(&key).copied().unwrap_or(0);
        let new = if BIT {
            prev ^ c
        } else {
            prev.wrapping_add(c) & mask
        };
        if new == 0 {
            self.0.remove(&key);
        } else {
            self.0.insert(key, new);
        }
        (self.0.len() <= TERMS).then_some(())
    }

    fn scaled<const BIT: bool>(&mut self, other: &Self, scale: u64, mask: u64) -> Option<()> {
        for (key, &coeff) in &other.0 {
            let c = if BIT {
                coeff & scale
            } else {
                coeff.wrapping_mul(scale)
            };
            self.add::<BIT>(key.clone(), c, mask)?;
        }
        Some(())
    }

    fn product<const BIT: bool>(&mut self, a: &Self, b: &Self, mask: u64) -> Option<()> {
        if a.0.len() * b.0.len() > PAIRS {
            return None;
        }
        for (left, &x) in &a.0 {
            for (right, &y) in &b.0 {
                let c = if BIT { x & y } else { x.wrapping_mul(y) };
                let mut key = left.clone();
                key.extend_from_slice(right);
                self.add::<BIT>(key, c, mask)?;
            }
        }
        Some(())
    }

    fn simple<const BIT: bool>(&self, mask: u64) -> Option<Reduced> {
        let one = if BIT { mask } else { 1 };
        let binary = |kind, lhs, rhs| Some(Reduced::Op(Op::Binary { kind, lhs, rhs }));
        let mut it = self.0.iter();
        let Some((key, &c)) = it.next() else {
            return Some(Reduced::Op(Op::Constant { bits: 0 }));
        };
        let Some((key2, &d)) = it.next() else {
            return match key.as_slice() {
                [] => Some(Reduced::Op(Op::Constant { bits: c })),
                &[v] if c == one => Some(Reduced::Copy(v)),
                &[a, b] if c == one => binary(if BIT { And } else { Mul }, a, b),
                _ => None,
            };
        };
        if self.0.len() == 2 {
            match (key.as_slice(), key2.as_slice()) {
                ([], &[source]) if c == mask && d == mask => Some(Reduced::Op(Op::Not { source })),
                (&[a], &[b]) if c == one && d == one => binary(if BIT { Xor } else { Add }, a, b),
                (&[a], &[b]) if !BIT && c == 1 && d == mask => binary(Sub, a, b),
                (&[a], &[b]) if !BIT && d == 1 && c == mask => binary(Sub, b, a),
                _ => None,
            }
        } else {
            None
        }
    }

    // A surviving lane mask or multiplier belongs in the extracted
    // expression, even when the whole word isn't constant.
    fn single_variable<const BIT: bool>(&self, graph: &mut Graph, ty: Type) -> Option<Reduced> {
        if self.0.len() > 2 {
            return None;
        }
        let mut terms = self.0.iter().filter(|(k, _)| !k.is_empty());
        let (key, &coefficient) = terms.next()?;
        let &[x] = key.as_slice() else { return None };
        if terms.next().is_some() {
            return None;
        }
        let bias = self.0.get(&Vec::new()).copied().unwrap_or(0);
        let mut lhs = x;
        if coefficient != if BIT { ty.mask() } else { 1 } {
            let rhs = graph.intern(ty, Term::Expr(Op::Constant { bits: coefficient }))?;
            let op = Op::binary(if BIT { And } else { Mul }, lhs, rhs);
            if bias == 0 {
                return Some(Reduced::Op(op));
            }
            lhs = graph.intern(ty, Term::Expr(op))?;
        }
        if bias == 0 {
            return Some(Reduced::Copy(lhs));
        }
        let rhs = graph.intern(ty, Term::Expr(Op::Constant { bits: bias }))?;
        Some(Reduced::Op(Op::binary(
            if BIT { Xor } else { Add },
            lhs,
            rhs,
        )))
    }
}

#[derive(Default)]
struct Domain<const BIT: bool> {
    forms: HashMap<Value, Polynomial>,
    seen: HashMap<(Type, Polynomial), Value>,
}

impl<const BIT: bool> Domain<BIT> {
    fn expr(&self, graph: &Graph, ty: Type, op: Op) -> Option<Polynomial> {
        let mask = ty.mask();
        let one = if BIT { mask } else { 1 };
        let form = |v| {
            if let Some(bits) = graph.literal(v) {
                if bits == 0 {
                    Polynomial::default()
                } else {
                    Polynomial(BTreeMap::from([(vec![], bits)]))
                }
            } else {
                self.forms
                    .get(&v)
                    .cloned()
                    .unwrap_or_else(|| Polynomial(BTreeMap::from([(vec![v], one)])))
            }
        };
        let mut out = Polynomial::default();
        match op {
            Op::Not { source } => {
                out.add::<BIT>(vec![], mask, mask)?;
                out.scaled::<BIT>(&form(source), mask, mask)?;
            }
            binary_op!(Shl, lhs, rhs) if !BIT => {
                let scale = 1u64
                    .checked_shl(graph.literal(rhs)?.min(64) as u32)
                    .unwrap_or(0);
                out.scaled::<BIT>(&form(lhs), scale, mask)?;
            }
            Op::Binary { kind, lhs, rhs } => {
                let (a, b) = (form(lhs), form(rhs));
                if matches!(kind, Mul | And | Or) {
                    out.product::<BIT>(&a, &b, mask)?;
                }
                if matches!(kind, Add | Sub | Xor | Or) {
                    out.scaled::<BIT>(&a, one, mask)?;
                    out.scaled::<BIT>(&b, if kind == Sub { mask } else { one }, mask)?;
                }
            }
            _ => return None,
        }
        Some(out)
    }

    fn visit(&mut self, graph: &mut Graph, id: Value, ty: Type, op: Op) -> Option<bool> {
        let name = if BIT {
            "bit_polynomial"
        } else {
            "word_polynomial"
        };
        let poly = self.expr(graph, ty, op)?;
        // Masked Boolean terms can only contribute on their own lanes.
        // For arithmetic products only the common low zero prefix is safe.
        let variable = poly
            .0
            .iter()
            .filter(|(k, _)| !k.is_empty())
            .fold(0u64, |acc, (_, &c)| acc | c);
        let known = ty.mask()
            & if BIT {
                !variable
            } else {
                !variable & variable.wrapping_sub(1)
            };
        let value = known & poly.0.get(&Vec::new()).copied().unwrap_or(0);
        let learned = graph.learn(graph.root(id), Bits { known, value });
        if let Some(&prior) = self.seen.get(&(ty, poly.clone())) {
            graph.union(id, prior, name);
        } else {
            if let Some(to) = poly
                .simple::<BIT>(ty.mask())
                .or_else(|| poly.single_variable::<BIT>(graph, ty))
                && to != Reduced::Op(op)
            {
                graph.equate(id, to, name);
            }
            self.seen.insert((ty, poly.clone()), id);
        }
        // Preserve a form from a non-representative member as well. Never
        // unfold a cyclic alternative into itself.
        let root = graph.root(id);
        if !poly.0.keys().any(|k| k.contains(&root)) {
            self.forms.entry(root).or_insert(poly);
        }
        Some(learned)
    }
}

#[derive(Default)]
pub(super) struct Signatures {
    bits: Domain<true>,
    words: Domain<false>,
    pub cuts: usize,
    pub learned: bool,
}

impl Signatures {
    pub fn visit(&mut self, g: &mut Graph, v: Value, ty: Type, op: Op) {
        if matches!(
            op,
            Op::Binary {
                kind: And | Or | Xor,
                ..
            } | Op::Not { .. }
        ) {
            let change = self.bits.visit(g, v, ty, op);
            self.cuts += usize::from(change.is_none());
            self.learned |= change.unwrap_or(false);
        }
        if matches!(
            op,
            Op::Binary {
                kind: Add | Sub | Mul,
                ..
            } | Op::Not { .. }
        ) || matches!(op,Op::Binary{kind:Shl,rhs,..} if g.literal(rhs).is_some())
        {
            let change = self.words.visit(g, v, ty, op);
            self.cuts += usize::from(change.is_none());
            self.learned |= change.unwrap_or(false);
        }
    }
}
