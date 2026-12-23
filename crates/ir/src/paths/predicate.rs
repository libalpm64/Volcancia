//! Recognize comparisons in the lifted flag expressions before asking
//! for their operands. The original arithmetic and all flag definitions
//! remain available whenever a different consumer needs them.
use super::word::Expr;
use crate::ir::{Binary, Bits, Op, Type, Value};
use std::collections::HashMap;

pub(super) struct Predicates<'a> {
    pub defs: &'a HashMap<Value, Expr>,
    pub slots: &'a [(Type, Bits)],
}

impl Predicates<'_> {
    fn constant(&self, v: Value) -> Option<u64> {
        let (ty, bits) = self.slots[v.0 as usize];
        bits.concrete(ty)
    }

    fn binary(&self, v: Value, kind: Binary) -> Option<(Value, Value)> {
        match self.defs.get(&v)? {
            Expr::Operation(Op::Binary { kind: k, lhs, rhs }) if *k == kind => Some((*lhs, *rhs)),
            _ => None,
        }
    }

    fn sign(&self, v: Value) -> Option<Value> {
        let Expr::Operation(Op::Extract { source, offset }) = self.defs.get(&v)? else {
            return None;
        };
        (*offset + 1 == self.slots[source.0 as usize].0.bits()).then_some(*source)
    }

    // SF XOR OF is signed less-than only if both flags describe exactly
    // this subtraction. A borrow input, a partial flag update or a different
    // subtraction must leave the full flag expression in place.
    fn signed_less(&self, sf: Value, of: Value) -> Option<Expr> {
        let diff = self.sign(sf)?;
        let (x, y) = self.binary(diff, Binary::Sub)?;
        let (signs, changed) = self.binary(self.sign(of)?, Binary::And)?;
        (self.binary(signs, Binary::Xor)? == (x, y)
            && self.binary(changed, Binary::Xor)? == (x, diff))
            .then_some(Expr::SignedLess(x, y))
    }

    fn equal_constant(&self, mut v: Value, mut k: u64) -> Option<Expr> {
        let mask = self.slots[v.0 as usize].0.mask();
        // Invert one-to-one operations modulo the operand width. Keep
        // the search bounded even if many nested comparisons share a DAG.
        for _ in 0..8 {
            let Some(&Expr::Operation(Op::Binary { kind, lhs, rhs })) = self.defs.get(&v) else {
                break;
            };
            if k == 0 && matches!(kind, Binary::Sub | Binary::Xor) {
                return Some(Expr::Operation(Op::binary(Binary::Eq, lhs, rhs)));
            }
            if !matches!(kind, Binary::Add | Binary::Sub | Binary::Xor) {
                break;
            }
            let (next, c, first) = if let Some(c) = self.constant(rhs) {
                (lhs, c, false)
            } else if let Some(c) = self.constant(lhs) {
                (rhs, c, true)
            } else {
                break;
            };
            k = match kind {
                Binary::Add => k.wrapping_sub(c),
                Binary::Sub if first => c.wrapping_sub(k),
                Binary::Sub => k.wrapping_add(c),
                _ => k ^ c,
            } & mask;
            v = next;
        }
        Some(Expr::EqualConstant(v, k))
    }

    pub fn simplify(&self, op: Op) -> Option<Expr> {
        match op {
            binary_op!(Binary::Eq, lhs, rhs) => {
                if let Some(k) = self.constant(rhs) {
                    self.equal_constant(lhs, k)
                } else {
                    self.equal_constant(rhs, self.constant(lhs)?)
                }
            }
            binary_op!(Binary::Xor, lhs, rhs) if self.slots[lhs.0 as usize].0 == Type::I1 => self
                .signed_less(lhs, rhs)
                .or_else(|| self.signed_less(rhs, lhs)),
            Op::Select { condition, yes, no } => {
                let chosen = if self.constant(condition)? == 0 {
                    no
                } else {
                    yes
                };
                Some(Expr::Alias(chosen))
            }
            _ => None,
        }
    }
}
