//! Backward bit demand through pure SSA expressions. Each returned mask
//! is in the operand's own coordinates. A set bit can affect the result,
//! it need not affect it for every input. Memory versions are path-specific
//! and the caller supplies the reaching writer of each byte.
use crate::ir::{Binary, Bits, Op, Type, Value};

pub(in crate::ir) fn inputs(
    op: Op,
    mask: u64,
    info: impl Fn(Value) -> (Type, Bits),
    mut visit: impl FnMut(Value, u64),
) {
    if mask == 0 {
        return;
    }
    let ty = |v| info(v).0;
    let fixed = |v| {
        let (t, b) = info(v);
        b.concrete(t)
    };
    let low = u64::MAX >> mask.leading_zeros();
    let mut push = |v, m| {
        let bits = m & ty(v).mask();
        if bits != 0 {
            visit(v, bits);
        }
    };
    let all = u64::MAX;
    match op {
        Op::MaskedBytes {
            address,
            data,
            fallback,
            mask,
            ..
        } => {
            if let Some(v) = address {
                push(v, all)
            }
            push(data, all);
            push(fallback, all);
            push(mask, all);
        }
        Op::SimdLane { inputs, .. } => {
            for v in inputs {
                push(v, all);
            }
        }
        Op::ScalarFloat { lhs, rhs, .. } => {
            push(lhs, all);
            push(rhs, all);
        }
        Op::ScanLast { scan } => push(scan, all),
        Op::ScanString {
            dst,
            source,
            count,
            backwards,
            ..
        }
        | Op::RepeatString {
            dst,
            source,
            count,
            backwards,
            ..
        } => {
            for v in [dst, source, count, backwards] {
                push(v, all);
            }
        }
        Op::ProcessorRead { selector, .. } => {
            if let Some(value) = selector {
                push(value, all);
            }
        }
        Op::WriteCr8 { source } | Op::WriteMxcsr { source } => push(source, all),
        Op::ProcessorWrite {
            selector,
            low,
            high,
        } => {
            for v in [selector, low, high] {
                push(v, all);
            }
        }
        Op::PortIo { port, output } => {
            push(port, all);
            if let Some(value) = output {
                push(value, all);
            }
        }
        Op::ProcessorQuery { leaf, selector, .. } => {
            if let Some(value) = leaf {
                push(value, all);
            }
            push(selector, all);
        }
        Op::Constant { .. } | Op::Undefined | Op::LFence | Op::SystemBarrier { .. } => {}
        Op::Store { source, .. } => push(source, mask),
        Op::Load { address, .. } | Op::Prefetch { address, .. } => push(address, all),
        Op::Extract { source, offset } => push(source, mask << offset),
        Op::Insert { base, part, offset } => {
            push(base, mask & !(ty(part).mask() << offset));
            push(part, mask >> offset);
        }
        Op::Extend { source, signed } => {
            let width = ty(source);
            let sign = if signed && mask & !width.mask() != 0 {
                1 << (width.bits() - 1)
            } else {
                0
            };
            push(source, mask | sign);
        }
        Op::Select { condition, yes, no } => {
            push(condition, 1);
            push(yes, mask);
            push(no, mask);
        }
        Op::Not { source } => push(source, mask),
        Op::FlagBundle {
            kind,
            lhs,
            rhs,
            first,
            result,
            ..
        } => {
            if mask & 0xc4 != 0 {
                push(result, all);
            }
            if kind != crate::ir::FlagKind::Logic && mask & 0x811 != 0 {
                for id in [lhs, rhs, first, result] {
                    push(id, all);
                }
            }
        }
        Op::Parity { source } => push(source, 255),
        Op::ByteSwap { source } => push(source, mask.swap_bytes() >> (64 - ty(source).bits())),
        Op::Count { source, .. } => push(source, all),
        Op::KnownPrefix { source } => push(source, low),
        Op::FlagPreserve {
            input,
            prior,
            saved,
            overflow,
            rotate,
            mask: keep,
            ..
        } => {
            let lanes = ((mask & 0xd5) as u8).rotate_left(u32::from(rotate));
            if let Some(v) = prior {
                push(v, lanes.into());
            } else {
                push(input, (lanes & keep).into());
            }
            push(saved, lanes.into());
            push(overflow, (mask >> 11) & 1);
        }
        Op::Divide {
            high, low, divisor, ..
        } => {
            push(high, all);
            push(low, all);
            push(divisor, all);
        }
        Op::Binary { kind, lhs, rhs } => {
            use Binary::*;
            if lhs == rhs && matches!(kind, Eq | Sub | Xor | Ult) {
                return;
            }
            let (left, right) = match kind {
                And | Or => {
                    let enabled = |v| {
                        let b = info(v).1;
                        mask & if kind == And {
                            b.value | !b.known
                        } else {
                            !b.value
                        }
                    };
                    (enabled(rhs), enabled(lhs))
                }
                Xor => (mask, mask),
                Add | Sub | Mul => (low, low),
                Eq | Ult | UMulHigh | SMulHigh => (all, all),
                Shl | LShr | AShr => {
                    let width = ty(lhs).bits();
                    let src = if let Some(count) = fixed(rhs) {
                        let n = count.min(u64::from(width)) as u32;
                        if kind == Shl {
                            mask.checked_shr(n).unwrap_or(0)
                        } else {
                            let mut v = mask.checked_shl(n).unwrap_or(0);
                            if kind == AShr
                                && mask.checked_shr(u32::from(width) - n).unwrap_or(0) != 0
                            {
                                v |= 1 << (width - 1);
                            }
                            v
                        }
                    } else {
                        all
                    };
                    (src, all)
                }
                Pext | Pdep => {
                    let src = if let Some(mut selection) = fixed(rhs) {
                        let mut needed = 0;
                        let mut rank = 1;
                        while selection != 0 {
                            let bit = selection.isolate_lowest_one();
                            let (from, to) = if kind == Pext {
                                (bit, rank)
                            } else {
                                (rank, bit)
                            };
                            if mask & to != 0 {
                                needed |= from;
                            }
                            rank <<= 1;
                            selection &= selection - 1;
                        }
                        needed
                    } else {
                        all
                    };
                    (src, all)
                }
            };
            push(lhs, left);
            push(rhs, right);
        }
    }
}
