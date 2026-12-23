//! Exact simplification of short linear combinations of bitwise words.
//! For each input assignment at bit i, retain its *word-sized* change
//! from the all-zero baseline. Changes already include their positional
//! weight and can carry into higher bits. Nothing here assumes that
//! testing a few whole-word inputs proves an identity.
use super::*;
use Binary::*;

const INPUTS: usize = 4;
const NODES: usize = 96;

enum Gate {
    Input(usize),
    Constant(u64),
    Invert(usize),
    Combine(Binary, usize, usize),
}

#[derive(Default)]
struct Slice {
    atoms: Vec<Value>,
    gates: Vec<Gate>,
    terms: Vec<(u64, usize)>,
    bias: u64,
    visited: usize,
    keep_masks: bool,
    has_mask: bool,
}

struct Graph<'a> {
    slots: &'a [(Type, Bits)],
    ops: &'a HashMap<Value, Op>,
    ty: Type,
}

impl Graph<'_> {
    fn constant(&self, v: Value) -> Option<u64> {
        self.slots[v.0 as usize].1.concrete(self.ty)
    }
}

impl Slice {
    fn step(&mut self) -> Option<()> {
        self.visited += 1;
        (self.visited <= NODES).then_some(())
    }

    // Only bitwise gates are allowed below a Boolean operation.
    // A nested sum, shift, slice or read is one independent word.
    fn gate(&mut self, g: &Graph<'_>, v: Value) -> Option<usize> {
        self.step()?;
        let gate = match g.ops.get(&v).copied() {
            _ if let Some(k) = g.constant(v) => Gate::Constant(k),
            Some(Op::Not { source }) => Gate::Invert(self.gate(g, source)?),
            Some(binary_op!(k @ (And | Or | Xor), lhs, rhs))
                if {
                    let masked = g.constant(lhs).is_some() || g.constant(rhs).is_some();
                    self.has_mask |= masked;
                    !(self.keep_masks && masked)
                } =>
            {
                Gate::Combine(k, self.gate(g, lhs)?, self.gate(g, rhs)?)
            }
            _ => {
                let i = self
                    .atoms
                    .iter()
                    .position(|x| *x == v)
                    .unwrap_or(self.atoms.len());
                if i == self.atoms.len() {
                    self.atoms.push(v);
                }
                Gate::Input(i)
            }
        };
        self.gates.push(gate);
        Some(self.gates.len() - 1)
    }

    fn collect(&mut self, g: &Graph<'_>, v: Value, k: u64, cut: &[Value]) -> Option<()> {
        self.step()?;
        if let Some(n) = g.constant(v) {
            self.bias = self.bias.wrapping_add(k.wrapping_mul(n));
            return Some(());
        }
        if !cut.contains(&v) {
            match g.ops.get(&v).copied() {
                Some(Op::Not { source }) => {
                    self.bias = self.bias.wrapping_sub(k);
                    return self.collect(g, source, k.wrapping_neg(), cut);
                }
                Some(binary_op!(kind @ (Add | Sub), lhs, rhs)) => {
                    self.collect(g, lhs, k, cut)?;
                    return self.collect(
                        g,
                        rhs,
                        if kind == Add { k } else { k.wrapping_neg() },
                        cut,
                    );
                }
                Some(binary_op!(Mul, lhs, rhs)) => {
                    for (arg, factor) in [(lhs, rhs), (rhs, lhs)] {
                        if let Some(n) = g.constant(factor) {
                            return self.collect(g, arg, k.wrapping_mul(n), cut);
                        }
                    }
                }
                Some(binary_op!(Shl, lhs, rhs)) if let Some(n) = g.constant(rhs) => {
                    let scale = k.checked_shl(n.min(64) as u32).unwrap_or(0);
                    return self.collect(g, lhs, scale, cut);
                }
                _ => {}
            }
        }
        let gate = self.gate(g, v)?;
        self.terms.push((k, gate));
        Some(())
    }

    fn evaluate(&self, row: usize, gates: &mut [u64; NODES]) {
        for (i, g) in self.gates.iter().enumerate() {
            gates[i] = match *g {
                Gate::Input(n) => 0u64.wrapping_sub((row >> n & 1) as u64),
                Gate::Constant(n) => n,
                Gate::Invert(n) => !gates[n],
                Gate::Combine(And, a, b) => gates[a] & gates[b],
                Gate::Combine(Or, a, b) => gates[a] | gates[b],
                Gate::Combine(Xor, a, b) => gates[a] ^ gates[b],
                Gate::Combine(..) => unreachable!(),
            }
        }
    }

    fn recognize(&self, ty: Type) -> Option<Choice> {
        let mask = ty.mask();
        let width = ty.bits() as usize;
        let rows = 1usize << self.atoms.len();
        let mut zero = [0; NODES];
        self.evaluate(0, &mut zero);
        let base = self.terms.iter().fold(self.bias, |n, &(k, i)| {
            n.wrapping_add(k.wrapping_mul(zero[i]))
        }) & mask;
        let mut gates = [0; NODES];
        let mut delta = vec![[0u64; 64]; rows];
        for (row, changes) in delta.iter_mut().enumerate().skip(1) {
            self.evaluate(row, &mut gates);
            for &(k, i) in &self.terms {
                let mut changed = (gates[i] ^ zero[i]) & mask;
                while changed != 0 {
                    let bit = changed.trailing_zeros() as usize;
                    changed &= changed - 1;
                    let weight = if gates[i] >> bit & 1 == 1 {
                        k
                    } else {
                        k.wrapping_neg()
                    };
                    changes[bit] = changes[bit].wrapping_add(weight << bit) & mask;
                }
            }
        }
        // Remove an input only when toggling it changes no column under
        // any assignment to the other inputs.
        let mut active = (0..self.atoms.len())
            .filter(|i| (0..rows).any(|row| delta[row] != delta[row ^ (1 << i)]));
        let Some(i) = active.next() else {
            return Some(Choice::Op(Op::Constant { bits: base }));
        };
        let x = self.atoms[i];
        let a = &delta[1 << i];
        let scaled = |row: &[u64; 64], k: u64| (0..width).all(|b| row[b] == (k << b) & mask);
        if let Some(j) = active.next() {
            if active.next().is_some() || base != 0 {
                return None;
            }
            let (b, ab) = (&delta[1 << j], &delta[(1 << i) | (1 << j)]);
            let pair = |kind| {
                Some(Choice::Op(Op::Binary {
                    kind,
                    lhs: x,
                    rhs: self.atoms[j],
                }))
            };
            if scaled(a, 1) && scaled(b, 1) {
                if scaled(ab, 0) {
                    return pair(Xor);
                }
                if scaled(ab, 1) {
                    return pair(Or);
                }
                if scaled(ab, 2) {
                    return pair(Add);
                }
            }
            if scaled(a, 0) && scaled(b, 0) && scaled(ab, 1) {
                return pair(And);
            }
            if scaled(ab, 0) {
                if scaled(a, 1) && scaled(b, mask) {
                    return pair(Sub);
                }
                if scaled(b, 1) && scaled(a, mask) {
                    return Some(Choice::Op(Op::Binary {
                        kind: Sub,
                        lhs: self.atoms[j],
                        rhs: x,
                    }));
                }
            }
            return None;
        }
        if scaled(a, 1) {
            return Some(if base == 0 {
                Choice::Copy(x)
            } else {
                Choice::Immediate(Add, x, base)
            });
        }
        if scaled(a, mask) && base == mask {
            return Some(Choice::Op(Op::Not { source: x }));
        }
        if base == 0 && scaled(a, a[0]) {
            return Some(Choice::Immediate(Mul, x, a[0]));
        }
        let mut toggle = 0;
        for (bit, &diff) in a.iter().enumerate().take(width) {
            if diff == 0 {
                continue;
            }
            let m = 1u64 << bit;
            if diff != ((base ^ m).wrapping_sub(base) & mask) {
                return None;
            }
            toggle |= m;
        }
        if base == 0 {
            Some(Choice::Immediate(And, x, toggle))
        } else if base ^ toggle == mask {
            Some(Choice::Immediate(Or, x, base))
        } else if toggle == mask {
            Some(Choice::Immediate(Xor, x, base))
        } else if base == toggle {
            Some(Choice::Inverted(And, x, toggle))
        } else if base == mask {
            Some(Choice::Inverted(Or, x, mask ^ toggle))
        } else {
            None
        }
    }
}

enum Choice {
    Copy(Value),
    Op(Op),
    Immediate(Binary, Value, u64),
    Inverted(Binary, Value, u64),
}

pub(super) struct Columns {
    pub remaining: usize,
}

impl Columns {
    fn find(&mut self, g: &Graph<'_>, v: Value) -> Option<Choice> {
        let mut cut = Vec::new();
        for (pass, keep_masks) in [false, false, true].into_iter().enumerate() {
            if self.remaining <= NODES {
                return None;
            }
            let mut slice = Slice {
                keep_masks,
                ..Slice::default()
            };
            let ok = slice.collect(g, v, 1, &cut);
            self.remaining = self.remaining.checked_sub(slice.visited)?;
            ok?;
            if slice.visited <= 5 || slice.atoms.contains(&v) {
                return None;
            }
            if slice.atoms.len() <= INPUTS {
                let cost = (slice.gates.len()
                    + slice.terms.len() * usize::from(g.ty.bits()).div_ceil(8))
                    << slice.atoms.len();
                self.remaining = self.remaining.checked_sub(cost)?;
                if let Some(c) = slice.recognize(g.ty) {
                    return Some(c);
                }
            }
            // In x - (x & y), x itself may have been produced by
            // arithmetic. Retry with those shared operands left intact.
            cut = slice.atoms;
            if !slice.has_mask
                && (pass > 0
                    || !cut.iter().any(|id| {
                        matches!(
                            g.ops.get(id),
                            Some(Op::Binary {
                                kind: Add | Sub | Mul | Shl,
                                ..
                            })
                        )
                    }))
            {
                break;
            }
        }
        None
    }

    pub fn reduce(
        &mut self,
        v: Value,
        op: Op,
        ops: &mut HashMap<Value, Op>,
        slots: &mut Vec<(Type, Bits)>,
        reuse: &mut HashMap<(Type, Op), Value>,
    ) -> Option<Reduced> {
        if self.remaining == 0
            || !matches!(
                op,
                Op::Binary {
                    kind: Add | Sub | And | Or | Xor,
                    ..
                }
            )
        {
            return None;
        }
        let ty = slots[v.0 as usize].0;
        ops.insert(v, op);
        let choice = self.find(&Graph { slots, ops, ty }, v)?;
        let out = match choice {
            Choice::Copy(id) => return Some(Reduced::Copy(id)),
            Choice::Op(o) => o,
            Choice::Immediate(kind, x, bits) | Choice::Inverted(kind, x, bits) => {
                let x = if matches!(choice, Choice::Inverted(..)) {
                    *reuse.get(&(ty, Op::Not { source: x }))?
                } else {
                    x
                };
                let c = Op::Constant { bits };
                let y = *reuse.entry((ty, c)).or_insert_with(|| {
                    let id = Value(slots.len() as u32);
                    slots.push((
                        ty,
                        Bits {
                            known: ty.mask(),
                            value: bits,
                        },
                    ));
                    ops.insert(id, c);
                    id
                });
                Op::Binary {
                    kind,
                    lhs: x,
                    rhs: y,
                }
            }
        };
        Some(Reduced::Op(out))
    }
}
