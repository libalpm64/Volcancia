use super::*;
use Binary::*;
use Type::*;

const X: Value = Value(0);
const Y: Value = Value(1);

struct Graph {
    ops: HashMap<Value, Op>,
    slots: Vec<(Type, Bits)>,
}
impl Graph {
    fn new(ty: Type) -> Self {
        Self {
            ops: HashMap::new(),
            slots: vec![(ty, Bits::default()); 2],
        }
    }
    fn push(&mut self, ty: Type, op: Op) -> Value {
        let v = Value(self.slots.len() as u32);
        self.slots.push((ty, Bits::default()));
        self.ops.insert(v, op);
        v
    }
    fn binary(&mut self, kind: Binary, lhs: Value, rhs: Value) -> Value {
        let ty = if matches!(kind, Eq | Ult) {
            I1
        } else {
            self.slots[lhs.0 as usize].0
        };
        self.push(ty, Op::Binary { kind, lhs, rhs })
    }
    fn check(&mut self, roots: &[Value], samples: impl Iterator<Item = (u64, u64)>) -> Stats {
        let mut after = self.ops.clone();
        let mut reduced = self.slots.clone();
        let mut alias = HashMap::new();
        let (stats, _) = reduce(roots, &mut after, &mut reduced, &mut alias, 250_000);
        assert!(stats.work <= 250_000);
        let facts = reduced.clone();
        let mapped = roots
            .iter()
            .map(|r| *alias.get(r).unwrap_or(r))
            .collect::<Vec<_>>();
        let mut before = self.slots.clone();
        let original = order(roots, &self.ops);
        let final_order = order(&mapped, &after);
        let run = |inputs: [u64; 2],
                   slots: &mut [(Type, Bits)],
                   seq: &[Value],
                   ops: &HashMap<Value, Op>| {
            for (i, bits) in inputs.into_iter().enumerate() {
                let mask = slots[i].0.mask();
                slots[i].1 = Bits {
                    known: mask,
                    value: bits & mask,
                };
            }
            for &value in seq {
                let i = value.0 as usize;
                slots[i].1 = eval::eval(
                    &Definition {
                        ty: slots[i].0,
                        value,
                        rva: 0,
                        op: ops[&value],
                    },
                    slots,
                );
            }
        };
        for (x, y) in samples {
            run([x, y], &mut before, &original, &self.ops);
            for &v in &original {
                let i = v.0 as usize;
                let fact = facts[i].1;
                assert_eq!(
                    (fact.value ^ before[i].1.value) & fact.known,
                    0,
                    "incorrect known bits for {v} at {x:#x} {y:#x}"
                );
            }
            run([x, y], &mut reduced, &final_order, &after);
            for (&v, &replacement) in roots.iter().zip(&mapped) {
                let (ty, b) = before[v.0 as usize];
                let (new_ty, a) = reduced[replacement.0 as usize];
                assert_eq!(ty, new_ty);
                assert_eq!(
                    b.concrete(ty).unwrap(),
                    a.concrete(ty).unwrap(),
                    "{x:#x} {y:#x} {v} -> {replacement}"
                );
            }
        }
        stats
    }
}

#[test]
fn exhaustive_byte_pairs_include_carry_boundaries_and_conditional_copies() {
    let mut g = Graph::new(I8);
    let zero = g.push(I8, Op::Constant { bits: 0 });
    let a = g.binary(Add, X, Y);
    let b = g.binary(And, X, Y);
    let c = g.binary(Or, X, Y);
    let d = g.binary(Add, b, c);
    let e = g.binary(Sub, c, b);
    let f = g.binary(Xor, X, Y);
    let both = g.binary(And, a, c);
    let neg = g.push(I8, Op::Not { source: a });
    let cut = g.binary(And, neg, d);
    let eq = g.binary(Eq, X, zero);
    let count = g.push(
        I8,
        Op::Count {
            source: X,
            kind: crate::ir::Count::Ones,
        },
    );
    let flag = g.push(
        I8,
        Op::Extend {
            source: eq,
            signed: false,
        },
    );
    let z = g.binary(And, count, flag);
    let sel = g.push(
        I8,
        Op::Select {
            condition: eq,
            yes: c,
            no: X,
        },
    );
    let m = g.binary(And, sel, X);
    let stats = g.check(
        &[a, b, c, d, e, f, both, neg, cut, z, m],
        (0..65536).map(|i| (i >> 8, i & 255)),
    );
    assert!(stats.reduced_ops < stats.slice_ops);
    assert!(stats.reused > 0);
}

#[test]
fn mixed_width_random_dags_agree_at_every_definition() {
    let mut seed = 0x7cc5_366a_2890_f8ddu64;
    let mut rand = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for ty in [I8, I16, I32, I64] {
        let mut g = Graph::new(ty);
        let mut values = vec![X, Y];
        for bits in [0, 1, ty.mask(), ty.mask() - 1, rand() & ty.mask()] {
            values.push(g.push(ty, Op::Constant { bits }));
        }
        for _ in 0..320 {
            let a = values[rand() as usize % values.len()];
            let b = values[rand() as usize % values.len()];
            let kind = [
                Add, Sub, And, Or, Xor, Mul, Shl, LShr, AShr, UMulHigh, SMulHigh,
            ];
            let v = match rand() % 19 {
                11 => g.push(ty, Op::Not { source: a }),
                12 => g.push(ty, Op::ByteSwap { source: a }),
                13 => {
                    let condition = g.binary(Eq, a, b);
                    g.push(
                        ty,
                        Op::Select {
                            condition,
                            yes: a,
                            no: b,
                        },
                    )
                }
                14 => {
                    let offset = rand() as u8 % ty.bits();
                    let part = g.push(I1, Op::Extract { source: a, offset });
                    g.push(
                        ty,
                        Op::Insert {
                            base: b,
                            part,
                            offset,
                        },
                    )
                }
                _ => g.binary(kind[rand() as usize % kind.len()], a, b),
            };
            values.push(v);
        }
        let stats = g.check(&values, (0..256).map(|_| (rand(), rand())));
        assert!(!stats.budget_cut);
    }
}

#[test]
fn shared_inputs_are_sliced_once_and_distinct_unknowns_stay_distinct() {
    let mut g = Graph::new(I64);
    let a = g.push(I64, Op::Undefined);
    let b = g.push(I64, Op::Undefined);
    let result = g.binary(Xor, a, b);
    let unused = g.binary(Add, X, Y);
    let mut aliases = HashMap::new();
    let (stats, _) = reduce(
        &[result, result],
        &mut g.ops,
        &mut g.slots,
        &mut aliases,
        250_000,
    );
    assert_eq!(
        (stats.available_ops, stats.slice_ops, stats.reduced_ops),
        (4, 3, 3)
    );
    assert!(!g.ops.contains_key(&unused));
    assert!(aliases.is_empty());
    let (stats, _) = reduce(&[result], &mut g.ops, &mut g.slots, &mut aliases, 0);
    assert!(stats.budget_cut);
    assert_eq!(stats.reduced_ops, 3);
}

fn byte_pairs() -> impl Iterator<Item = (u64, u64)> {
    (0..65536).map(|i| (i >> 8, i & 255))
}

#[test]
fn mixed_columns_keep_carries_and_nonuniform_masks() {
    let mut g = Graph::new(I8);
    let m = g.push(I8, Op::Constant { bits: 0x53 });
    let either = g.binary(Or, X, m);
    let different = g.binary(Xor, X, m);
    let common = g.binary(Sub, either, different);
    let stats = g.check(&[common], byte_pairs());
    assert_eq!(stats.reduced_ops, 2);

    // A positional delta of two is a carry, even where the low bit
    // disappears. Only the exact weighted combination cancels Y.
    let union = g.binary(Or, X, Y);
    let both = g.binary(And, X, Y);
    let one = g.push(I8, Op::Constant { bits: 1 });
    let twice = g.binary(Shl, both, one);
    let mix = g.binary(Add, union, both);
    let off = g.binary(Add, union, twice);
    let valid = g.binary(Sub, mix, Y);
    let invalid = g.binary(Sub, off, Y);
    g.check(&[valid, invalid], byte_pairs());
    assert_eq!(g.check(&[valid], byte_pairs()).reduced_ops, 0);
    assert_ne!(g.check(&[invalid], byte_pairs()).reduced_ops, 0);
}

#[test]
fn inferred_immediates_are_local_typed_definitions() {
    let mut g = Graph::new(I8);
    let a = g.push(I8, Op::Constant { bits: 0xed });
    let b = g.push(I8, Op::Constant { bits: 0x4a });
    let biased = g.binary(Add, X, a);
    let value = g.binary(Add, biased, b);
    let stats = g.check(&[value], byte_pairs());
    assert_eq!(stats.reduced_ops, 2);
    assert!(stats.column_rewrites > 0 && stats.column_work > 0);
}

#[test]
fn zero_count_needs_the_same_pre_shift_zero_test() {
    let mut g = Graph::new(I8);
    let zero = g.push(I8, Op::Constant { bits: 0 });
    let condition = g.binary(Eq, Y, zero);
    let old = g.binary(Eq, X, zero);
    let shifted = g.binary(Shl, X, Y);
    let no = g.binary(Eq, shifted, zero);
    let same = g.push(
        I1,
        Op::Select {
            condition,
            yes: old,
            no,
        },
    );
    let unrelated = g.push(
        I1,
        Op::Select {
            condition,
            yes: condition,
            no,
        },
    );
    g.check(&[same, unrelated], byte_pairs());
    let differs = g.binary(Xor, same, no);
    assert_eq!(g.check(&[differs], byte_pairs()).reduced_ops, 1);
}

#[test]
fn signed_overflow_proof_needs_the_matching_product_and_sign_bit() {
    let mut g = Graph::new(I8);
    let a = g.push(
        I16,
        Op::Extend {
            source: X,
            signed: true,
        },
    );
    let b = g.push(
        I16,
        Op::Extend {
            source: Y,
            signed: true,
        },
    );
    let hi = g.binary(SMulHigh, a, b);
    let lo = g.binary(Mul, b, a);
    let square = g.binary(Mul, a, a);
    let mut roots = vec![];
    for (source, offset) in [(lo, 15), (square, 15), (lo, 7)] {
        let sign = g.push(I1, Op::Extract { source, offset });
        let ext = g.push(
            I16,
            Op::Extend {
                source: sign,
                signed: true,
            },
        );
        roots.push(g.binary(Eq, hi, ext));
    }
    let s = g.check(&roots, byte_pairs());
    assert!(s.range_facts > 0);
    let mut aliases = HashMap::new();
    reduce(&roots, &mut g.ops, &mut g.slots, &mut aliases, 250_000);
    assert_eq!(g.slots[roots[0].0 as usize].1.concrete(I1), Some(1));
    for v in &roots[1..] {
        assert_eq!(g.slots[v.0 as usize].1.concrete(I1), None);
    }
}

#[test]
fn count_cases_correlate_only_the_same_count() {
    // Byte shifts also have a direct Boolean proof. Use a wider word
    // here so the count enumerator has to establish the equality.
    let mut g = Graph::new(I16);
    let one = g.push(I16, Op::Constant { bits: 1 });
    let mask = g.push(I16, Op::Constant { bits: 15 });
    let [a, b] = [X, Y].map(|source| {
        let n = g.push(
            I16,
            Op::Count {
                source,
                kind: crate::ir::Count::Ones,
            },
        );
        g.binary(And, n, mask)
    });
    let left = g.binary(Shl, one, a);
    let same = g.binary(LShr, left, a);
    let different = g.binary(LShr, left, b);
    let s = g.check(&[same, different], byte_pairs().map(|(x, y)| (x * 257, y)));
    assert!(s.case_facts > 0);
    assert_eq!(g.check(&[same], byte_pairs()).reduced_ops, 1);
}

#[test]
fn self_shift_count_requires_the_same_low_bits() {
    for (index, source) in [X, Y].into_iter().enumerate() {
        let mut g = Graph::new(I32);
        let mask = g.push(I32, Op::Constant { bits: 31 });
        let count = g.binary(And, source, mask);
        let shifted = g.binary(Shl, X, count);
        let inverted = g.push(I32, Op::Not { source: shifted });
        let one = g.push(I32, Op::Constant { bits: 1 });
        let high = g.binary(LShr, inverted, one);
        let result = g.binary(And, high, mask);
        let byte = g.push(
            I8,
            Op::Extract {
                source: result,
                offset: 0,
            },
        );
        let data = g.push(I8, Op::Constant { bits: 255 });
        let out = g.binary(Shl, data, byte);
        g.check(&[out], (0..64).flat_map(|x| (0..64).map(move |y| (x, y))));
        let mut aliases = HashMap::new();
        reduce(&[out], &mut g.ops, &mut g.slots, &mut aliases, 250_000);
        let root = aliases.get(&out).copied().unwrap_or(out);
        assert_eq!(
            g.slots[root.0 as usize].1.concrete(I8),
            (index == 0).then_some(0)
        );
    }
}

#[test]
fn shifts_by_self_use_ir_counts_and_preserve_negative_signs() {
    let mut g = Graph::new(I8);
    let mask = g.push(I8, Op::Constant { bits: 127 });
    let unsigned = g.binary(LShr, X, X);
    let signed = g.binary(AShr, X, X);
    let positive = g.binary(And, X, mask);
    let known = g.binary(AShr, positive, positive);
    let masked_count = g.binary(And, X, mask);
    let masked = g.binary(LShr, X, masked_count);
    g.check(
        &[unsigned, signed, known, masked],
        (0..=255).map(|x| (x, 0)),
    );
    assert_eq!(
        g.check(&[unsigned, known], (0..=255).map(|x| (x, 0)))
            .reduced_ops,
        1
    );
}

#[test]
fn low_lane_increment_must_not_lose_a_carry() {
    for mask in [0x7f, 0xff] {
        let mut g = Graph::new(I16);
        let m = g.push(
            I16,
            Op::Constant {
                bits: 0xff00 | mask,
            },
        );
        let base = g.binary(And, X, m);
        let low = g.push(
            I8,
            Op::Extract {
                source: base,
                offset: 0,
            },
        );
        let one = g.push(I8, Op::Constant { bits: 1 });
        let part = g.binary(Add, low, one);
        let result = g.push(
            I16,
            Op::Insert {
                base,
                part,
                offset: 0,
            },
        );
        let diff = g.binary(Sub, result, base);
        let stats = g.check(&[diff], (0..=65535).map(|x| (x, 0)));
        assert_eq!(stats.reduced_ops == 1, mask == 0x7f);
    }
}

#[test]
fn masked_partial_writes_and_broadcast_conditions_have_local_consumers() {
    let mut g = Graph::new(I16);
    let [a, b] = [X, Y].map(|source| g.push(I8, Op::Extract { source, offset: 0 }));
    let part = g.binary(And, a, b);
    let write = g.push(
        I16,
        Op::Insert {
            base: X,
            part,
            offset: 0,
        },
    );
    let masked = g.binary(And, write, Y);
    let visible = g.binary(Or, write, Y);
    let zero = g.push(I16, Op::Constant { bits: 0 });
    let cond = g.binary(Ult, X, Y);
    let flag = g.push(
        I16,
        Op::Extend {
            source: cond,
            signed: false,
        },
    );
    let mask = g.binary(Sub, zero, flag);
    let gate = g.binary(And, X, mask);
    let test = g.binary(Eq, zero, gate);
    let selected = g.push(
        I16,
        Op::Select {
            condition: test,
            yes: X,
            no: gate,
        },
    );
    g.check(
        &[visible, selected, write, masked],
        byte_pairs().map(|(x, y)| (x * 257, y * 257)),
    );
    let s = g.check(&[selected, masked], byte_pairs());
    assert_eq!(s.reduced_ops, 1);
    assert!(s.boolean_copies > 0);
}

#[test]
fn sums_used_as_masks_must_be_bitwise_at_every_position() {
    let mut g = Graph::new(I8);
    let and = g.binary(And, X, Y);
    let sum = g.binary(Add, X, Y);
    let twice = g.binary(Add, and, and);
    let not_x = g.push(I8, Op::Not { source: X });
    let difference = g.binary(Sub, not_x, Y);
    let inverse = g.binary(Add, difference, twice);
    let valid = g.binary(And, inverse, and);
    let invalid = g.binary(And, sum, and);
    g.check(&[valid, invalid], byte_pairs());
    assert_eq!(g.check(&[valid], byte_pairs()).reduced_ops, 1);
    assert!(g.check(&[invalid], byte_pairs()).reduced_ops > 1);
}

#[test]
fn a_borrow_across_a_replaced_slice_can_recover_a_complement() {
    let mut g = Graph::new(I64);
    let low = g.push(
        I16,
        Op::Extract {
            source: X,
            offset: 0,
        },
    );
    let inv = g.push(I16, Op::Not { source: low });
    let part = g.push(
        I64,
        Op::Insert {
            base: X,
            part: inv,
            offset: 0,
        },
    );
    let signed = g.push(
        I64,
        Op::Extend {
            source: low,
            signed: true,
        },
    );
    let diff = g.binary(Sub, signed, part);
    let result = g.push(
        I64,
        Op::Insert {
            base: diff,
            part: inv,
            offset: 0,
        },
    );
    // The low bit is also known on this path. It must not hide the
    // stronger equality that holds even without the path restriction.
    g.slots[result.0 as usize].1 = Bits { known: 1, value: 1 };
    let s = g.check(
        &[result],
        (0..=65535u64).step_by(2).map(|x| (x * 0x0001_0001_0001, 0)),
    );
    assert_eq!(s.reduced_ops, 1);
    assert!(s.boolean_copies > 0);
}
