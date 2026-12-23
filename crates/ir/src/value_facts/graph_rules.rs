//! Width-preserving bridges between otherwise independent signatures.
use super::*;
use Binary::*;

impl Graph {
    fn inner(&self, id: Value) -> Option<Op> {
        match self.cheapest(id)?.0 {
            Term::Expr(op) => Some(op),
            Term::Input(_) => None,
        }
    }

    pub(super) fn simplify(&self, ty: Type, op: Op) -> Option<(Reduced, &'static str)> {
        let copy = |v, name| Some((Reduced::Copy(v), name));
        let expr = |op, name| Some((Reduced::Op(op), name));
        match op {
            Op::ByteSwap { source } => {
                if let Op::ByteSwap { source: x } = self.inner(source)? {
                    return copy(x, "double_swap");
                }
            }
            Op::Select { condition, yes, no } => {
                if yes == no {
                    return copy(yes, "equal_arms");
                }
                if let Some(bit) = self.literal(condition) {
                    return copy(if bit == 0 { no } else { yes }, "constant_guard");
                }
                if ty == Type::I1 {
                    match (self.literal(yes), self.literal(no)) {
                        (Some(1), Some(0)) => return copy(condition, "boolean_select"),
                        (Some(0), Some(1)) => {
                            return expr(Op::Not { source: condition }, "boolean_select");
                        }
                        _ => {}
                    }
                }
                if let Some(Op::Select {
                    condition: c,
                    yes: y,
                    ..
                }) = self.inner(yes)
                    && c == condition
                    && y != yes
                {
                    return expr(Op::select(condition, y, no), "same_guard");
                }
                if let Some(Op::Select {
                    condition: c,
                    no: n,
                    ..
                }) = self.inner(no)
                    && c == condition
                    && n != no
                {
                    return expr(Op::select(condition, yes, n), "same_guard");
                }
            }
            Op::Extract { source, offset } => {
                if ty == self.slot(source).0 {
                    return copy(source, "full_extract");
                }
                let slice = |v, at| {
                    if ty == self.slot(v).0 {
                        copy(v, "slice")
                    } else {
                        expr(Op::extract(v, at), "slice")
                    }
                };
                let end = offset + ty.bits();
                match self.inner(source)? {
                    Op::Extract {
                        source: x,
                        offset: n,
                    } => return slice(x, offset + n),
                    Op::Extend { source: x, .. } if end <= self.slot(x).0.bits() => {
                        return slice(x, offset);
                    }
                    Op::Insert {
                        base,
                        part,
                        offset: n,
                    } => {
                        let hi = n + self.slot(part).0.bits();
                        if offset >= n && end <= hi {
                            return slice(part, offset - n);
                        }
                        if end <= n || offset >= hi {
                            return slice(base, offset);
                        }
                    }
                    binary_op!(LShr, lhs, rhs) => {
                        let n = self.literal(rhs)?;
                        if n <= u64::from(self.slot(lhs).0.bits() - end) {
                            return slice(lhs, offset + n as u8);
                        }
                    }
                    _ => {}
                }
            }
            Op::Insert { base, part, offset } => {
                if ty == self.slot(part).0 {
                    return copy(part, "full_insert");
                }
                if let Some(Op::Extract { source, offset: n }) = self.inner(part)
                    && base == source
                    && offset == n
                {
                    return copy(base, "restore_slice");
                }
                if let Some(Op::Insert {
                    base: x,
                    part: y,
                    offset: n,
                }) = self.inner(base)
                    && offset <= n
                    && offset + self.slot(part).0.bits() >= n + self.slot(y).0.bits()
                {
                    return expr(Op::insert(x, part, offset), "overwrite_slice");
                }
            }
            binary_op!(Pdep, lhs, rhs) => {
                if let binary_op!(Pext, x, mask) = self.inner(lhs)?
                    && mask == rhs
                {
                    return expr(Op::binary(And, x, mask), "gather_scatter");
                }
            }
            binary_op!(Shl | LShr | AShr, lhs, rhs) if self.literal(rhs) == Some(0) => {
                return copy(lhs, "zero_shift");
            }
            binary_op!(kind @ (And | Or | Xor | Add), lhs, rhs) => {
                let a = self.slot(lhs).1;
                let b = self.slot(rhs).1;
                let possible = |b: Bits| (b.value | !b.known) & ty.mask();
                if possible(a) & possible(b) == 0 {
                    if kind == And {
                        return expr(Op::Constant { bits: 0 }, "disjoint");
                    }
                    if kind != Xor {
                        return expr(Op::binary(Xor, lhs, rhs), "disjoint");
                    }
                }
                for (x, y) in [(lhs, rhs), (rhs, lhs)] {
                    if let Some(k) = self.literal(y) {
                        let bits = self.slot(x).1;
                        if (kind == And && possible(bits) & !k == 0)
                            || (kind == Or && k & !bits.value == 0)
                        {
                            return copy(x, "redundant_mask");
                        }
                        if kind == Xor && k == ty.mask() {
                            return expr(Op::Not { source: x }, "complement");
                        }
                    }
                    if let Some(binary_op!(inner, a, b)) = self.inner(x)
                        && matches!((kind, inner), (And, Or) | (Or, And))
                        && (y == a || y == b)
                    {
                        return copy(y, "absorption");
                    }
                }
            }
            _ => {}
        }
        None
    }
}
