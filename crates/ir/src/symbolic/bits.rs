//! Track exact bit copies without constructing a Boolean circuit. A bit
//! that needs an actual computation stays attached to that SSA definition.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Bit {
    Zero,
    One,
    Source(Value, u8),
}
use Bit::*;

impl Bit {
    fn or(self, other: Self, fallback: Self) -> Self {
        match (self, other) {
            (One, _) | (_, One) => One,
            (Zero, x) | (x, Zero) => x,
            (x, y) if x == y => x,
            _ => fallback,
        }
    }
}

#[derive(Default)]
pub(super) struct Copies {
    lanes: HashMap<Value, Vec<Bit>>,
    seen: HashMap<Vec<Bit>, Value>,
}

impl Copies {
    /// x times the indicator of x != 0 equals x, including the zero case.
    /// The indicator may have traveled through several partial registers.
    fn nonzero(
        &self,
        x: Value,
        y: Value,
        slots: &[(Type, Bits)],
        ops: &HashMap<Value, Op>,
    ) -> bool {
        let (ty, b) = slots[y.0 as usize];
        if b.known & !b.value & !1 != ty.mask() & !1 {
            return false;
        }
        let Source(flag, 0) = self.source(y, 0, slots) else {
            return false;
        };
        let Some(&Op::Not { source }) = ops.get(&flag) else {
            return false;
        };
        let Some(&binary_op!(Binary::Eq, lhs, rhs)) = ops.get(&source) else {
            return false;
        };
        let zero = |id: Value| slots[id.0 as usize].1.concrete(ty) == Some(0);
        (lhs == x && zero(rhs)) || (rhs == x && zero(lhs))
    }
    fn source(&self, id: Value, i: u8, slots: &[(Type, Bits)]) -> Bit {
        let (ty, b) = slots[id.0 as usize];
        debug_assert!(i < ty.bits());
        if b.known >> i & 1 != 0 {
            if b.value >> i & 1 == 1 { One } else { Zero }
        } else if let Some(bits) = self.lanes.get(&id) {
            bits[i as usize]
        } else {
            Source(id, i)
        }
    }

    fn lane(&self, v: Value, i: u8, op: Op, slots: &[(Type, Bits)]) -> Bit {
        let get = |id, k| self.source(id, k, slots);
        let ty = |id: Value| slots[id.0 as usize].0;
        let fallback = Source(v, i);
        match op {
            Op::Extract { source, offset } => get(source, i + offset),
            Op::Insert { base, part, offset } if i < offset || i - offset >= ty(part).bits() => {
                get(base, i)
            }
            Op::Insert { part, offset, .. } => get(part, i - offset),
            Op::Extend { source, signed } => {
                let n = ty(source).bits();
                if i < n {
                    get(source, i)
                } else if signed {
                    get(source, n - 1)
                } else {
                    Zero
                }
            }
            Op::ByteSwap { source } => get(source, i ^ (ty(source).bits() - 8)),
            binary_op!(Binary::And, lhs, rhs) => match (get(lhs, i), get(rhs, i)) {
                (Zero, _) | (_, Zero) => Zero,
                (One, x) | (x, One) => x,
                (x, y) if x == y => x,
                _ => fallback,
            },
            binary_op!(Binary::Xor, lhs, rhs) => match (get(lhs, i), get(rhs, i)) {
                (Zero, x) | (x, Zero) => x,
                (x, y) if x == y => Zero,
                _ => fallback,
            },
            binary_op!(Binary::Or, lhs, rhs) => get(lhs, i).or(get(rhs, i), fallback),
            binary_op!(kind @ (Binary::Shl | Binary::LShr | Binary::AShr), lhs, rhs) => {
                let width = ty(lhs).bits();
                let Some(n) = slots[rhs.0 as usize].1.concrete(ty(rhs)) else {
                    return fallback;
                };
                let n = n.min(width as u64) as u8;
                if kind == Binary::Shl {
                    if i < n { Zero } else { get(lhs, i - n) }
                } else if i + n < width {
                    get(lhs, i + n)
                } else if kind == Binary::AShr {
                    get(lhs, width - 1)
                } else {
                    Zero
                }
            }
            Op::Select { yes, no, .. } if get(yes, i) == get(no, i) => get(yes, i),
            Op::FlagPreserve {
                input,
                prior,
                saved,
                overflow,
                mask,
                rotate,
                ..
            } => match i {
                0 | 2 | 4 | 6 | 7 => {
                    let j = i.wrapping_add(rotate) % 8;
                    let a = if let Some(old) = prior {
                        get(old, j)
                    } else if mask >> j & 1 == 1 {
                        get(input, j)
                    } else {
                        Zero
                    };
                    a.or(get(saved, j), fallback)
                }
                11 => get(overflow, 0),
                1 => One,
                _ => Zero,
            },
            _ => fallback,
        }
    }

    // For one AND lane, a condition can be assumed true to evaluate
    // its other operand. When it is false the lane is already zero.
    // Evaluate just the producer, without specializing shared state.
    fn excludes(cond: Bit, other: Bit, slots: &[(Type, Bits)], ops: &HashMap<Value, Op>) -> bool {
        let (Source(test, 0), Source(target, k)) = (cond, other) else {
            return false;
        };
        let Some(&binary_op!(Binary::Eq, lhs, rhs)) = ops.get(&test) else {
            return false;
        };
        let Some(mut op) = ops.get(&target).copied() else {
            return false;
        };
        if !common(op) {
            return false;
        }
        for (var, val) in [(lhs, rhs), (rhs, lhs)] {
            let (ty, fixed) = slots[val.0 as usize];
            if fixed.concrete(ty).is_none() {
                continue;
            }
            let mut deps = Vec::new();
            op.operands(|arg| {
                let fact = if *arg == var {
                    (ty, fixed)
                } else {
                    slots[arg.0 as usize]
                };
                *arg = Value(deps.len() as u32);
                deps.push(fact);
            });
            let b = eval::eval(
                &Definition {
                    value: target,
                    ty: slots[target.0 as usize].0,
                    rva: 0,
                    op,
                },
                &deps,
            );
            return (b.known & !b.value) >> k & 1 == 1;
        }
        false
    }

    pub fn reduce(
        &mut self,
        v: Value,
        op: Op,
        slots: &mut [(Type, Bits)],
        ops: &HashMap<Value, Op>,
    ) -> Reduced {
        if let binary_op!(Binary::Mul, lhs, rhs) = op {
            if self.nonzero(lhs, rhs, slots, ops) {
                return Reduced::Copy(lhs);
            }
            if self.nonzero(rhs, lhs, slots, ops) {
                return Reduced::Copy(rhs);
            }
        }
        let (ty, known) = slots[v.0 as usize];
        let mut row = Vec::with_capacity(ty.bits() as usize);
        let mut first = None;
        let mut b = known;
        for i in 0..ty.bits() {
            let mut bit = if known.known >> i & 1 != 0 {
                self.source(v, i, slots)
            } else {
                self.lane(v, i, op, slots)
            };
            if bit == Source(v, i)
                && let binary_op!(Binary::And, lhs, rhs) = op
            {
                let (a, b) = (self.source(lhs, i, slots), self.source(rhs, i, slots));
                if Self::excludes(a, b, slots, ops) || Self::excludes(b, a, slots, ops) {
                    bit = Zero;
                }
            }
            match bit {
                One | Zero => {
                    b.known |= 1 << i;
                    if bit == One {
                        b.value |= 1 << i;
                    }
                }
                Source(id, j) if id != v && first.is_none() => first = Some((id, i, j)),
                _ => {}
            }
            row.push(bit);
        }
        slots[v.0 as usize].1 = b;
        if let Some(bits) = b.concrete(ty) {
            return Reduced::Op(Op::Constant { bits });
        }
        if let Some(&prev) = self.seen.get(&row) {
            return Reduced::Copy(prev);
        }
        let mut result = Reduced::Op(op);
        if let Some((src, i, j)) = first
            && let Some(offset) = j.checked_sub(i)
            && slots[src.0 as usize].0.bits() >= offset + ty.bits()
            && (0..ty.bits()).all(|k| row[k as usize] == self.source(src, offset + k, slots))
        {
            if slots[src.0 as usize].0 == ty {
                return Reduced::Copy(src);
            }
            result = Reduced::Op(Op::Extract {
                source: src,
                offset,
            });
        }
        self.seen.insert(row.clone(), v);
        self.lanes.insert(v, row);
        result
    }
}
