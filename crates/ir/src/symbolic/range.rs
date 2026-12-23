//! Cheap bounds for the low product and its high-half overflow test.
use super::*;

fn signed(v: Value, slots: &[(Type, Bits)], ops: &HashMap<Value, Op>) -> (i128, i128) {
    let (ty, b) = slots[v.0 as usize];
    let top = 1u64 << (ty.bits() - 1);
    let possible = b.value | (!b.known & ty.mask());
    let signed = |x| (ty.extend(x) as i64) as i128;
    let mut min = signed(b.value | (possible & top));
    let mut max = signed((possible & !top) | (b.value & top));
    // Preserve the correlation between replicated sign bits. There
    // are at most four strictly increasing integer widths.
    if let Some(&Op::Extend {
        source,
        signed: true,
    }) = ops.get(&v)
    {
        let (lo, hi) = self::signed(source, slots, ops);
        min = min.max(lo);
        max = max.min(hi);
    }
    (min, max)
}

fn bounds(a: Value, b: Value, slots: &[(Type, Bits)], ops: &HashMap<Value, Op>) -> (i128, i128) {
    let (l, h) = signed(a, slots, ops);
    let (s, t) = signed(b, slots, ops);
    let ends = [l * s, l * t, h * s, h * t];
    (*ends.iter().min().unwrap(), *ends.iter().max().unwrap())
}

// A low product and signed high product from exactly the same pair.
// Only then is high == sign_extend(low.msb) an overflow test.
pub(super) fn fits(
    high: Value,
    extension: Value,
    slots: &[(Type, Bits)],
    ops: &HashMap<Value, Op>,
) -> bool {
    let Some(&binary_op!(Binary::SMulHigh, lhs, rhs)) = ops.get(&high) else {
        return false;
    };
    let Some(&Op::Extend {
        source,
        signed: true,
    }) = ops.get(&extension)
    else {
        return false;
    };
    let Some(&Op::Extract {
        source: low,
        offset,
    }) = ops.get(&source)
    else {
        return false;
    };
    let Some(&binary_op!(Binary::Mul, a, b)) = ops.get(&low) else {
        return false;
    };
    if !((lhs, rhs) == (a, b) || (lhs, rhs) == (b, a))
        || slots[source.0 as usize].0 != Type::I1
        || offset + 1 != slots[high.0 as usize].0.bits()
    {
        return false;
    }
    let (min, max) = bounds(lhs, rhs, slots, ops);
    let limit = 1i128 << offset;
    min >= -limit && max < limit
}

pub(super) fn product(
    ty: Type,
    kind: Binary,
    lhs: Value,
    rhs: Value,
    slots: &[(Type, Bits)],
    ops: &HashMap<Value, Op>,
) -> Bits {
    let width = ty.bits();
    let max = |id: Value| {
        let b = slots[id.0 as usize].1;
        u128::from(b.value | (!b.known & ty.mask()))
    };
    let upper = max(lhs) * max(rhs);
    let high_zeros = |x: u128| {
        if x == 0 {
            ty.mask()
        } else {
            ty.mask() & u64::MAX.checked_shl(128 - x.leading_zeros()).unwrap_or(0)
        }
    };
    let mut result = Bits::default();
    match kind {
        Binary::Mul => {
            result.known = high_zeros(upper);
            // The low two bits of a square can only be 00 or 01.
            if lhs == rhs && width > 1 {
                result.known |= 2;
            }
        }
        Binary::UMulHigh => result.known = high_zeros(upper >> width),
        Binary::SMulHigh => {
            let (lo, hi) = bounds(lhs, rhs, slots, ops);
            if lo >> width == hi >> width {
                result = Bits {
                    known: ty.mask(),
                    value: (lo >> width) as u64 & ty.mask(),
                };
            }
        }
        _ => unreachable!(),
    }
    result
}
