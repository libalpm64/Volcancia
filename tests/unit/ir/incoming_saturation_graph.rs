use super::*;
use Binary::*;

fn check(g: &Graph, inputs: &[u64], slots: &mut Vec<(Type, Bits)>) {
    // Replay the original term of every node independently of the proof,
    // including generated alternatives. Only the final comparison uses roots.
    slots.clear();
    for (i, &term) in g.terms.iter().enumerate() {
        let id = Value(i as u32);
        let ty = g.slots[i].0;
        let bits = match term {
            Term::Input(v) => Bits {
                known: ty.mask(),
                value: inputs[v.0 as usize] & ty.mask(),
            },
            Term::Expr(op) => eval::eval(
                &Definition {
                    ty,
                    value: id,
                    op,
                    rva: 0,
                },
                slots,
            ),
        };
        assert_eq!(bits.known, ty.mask());
        slots.push((ty, bits));
        let root = g.root(id);
        assert_eq!(
            slots[root.0 as usize],
            (ty, bits),
            "node {i} vs {root} inputs {inputs:x?}"
        );
        let proof = g.slot(root).1;
        assert_eq!(
            bits.value & proof.known,
            proof.value,
            "node {i} inputs {inputs:x?}"
        );
    }
}

fn generated(ty: Type, n: usize) -> Graph {
    let mut g = Graph::default();
    let x = g.intern(ty, Term::Input(Value(0))).unwrap();
    let y = g.intern(ty, Term::Input(Value(1))).unwrap();
    let mut ids = vec![x, y];
    for k in [0, 1, 2, 7, 8, 63, 64, 0x55, 0xaa, ty.mask(), ty.mask() >> 1] {
        ids.push(
            g.intern(
                ty,
                Term::Expr(Op::Constant {
                    bits: k & ty.mask(),
                }),
            )
            .unwrap(),
        );
    }
    let mut seed = 0xb20ff634ad72e537u64;
    let mut pick = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as usize % n
    };
    for _ in 0..n {
        let lhs = ids[pick(ids.len())];
        let rhs = ids[pick(ids.len())];
        let kinds = [Add, Sub, Mul, And, Or, Xor, Shl, LShr, AShr, Xor, And, Or];
        let op = match pick(16) {
            0 => Op::Not { source: lhs },
            1 if ty.bits() >= 32 => Op::ByteSwap { source: lhs },
            2 if ty.bits() >= 32 => {
                let a = g
                    .intern(ty, Term::Expr(Op::binary(Pext, lhs, rhs)))
                    .unwrap();
                Op::binary(Pdep, a, rhs)
            }
            3 if ty.bits() > 8 => {
                let part = g.intern(Type::I8, Term::Expr(Op::extract(rhs, 0))).unwrap();
                Op::insert(lhs, part, 8)
            }
            4 => {
                let condition = g
                    .intern(Type::I1, Term::Expr(Op::binary(Ult, lhs, rhs)))
                    .unwrap();
                Op::select(condition, lhs, rhs)
            }
            _ => Op::binary(kinds[pick(kinds.len())], lhs, rhs),
        };
        ids.push(g.intern(ty, Term::Expr(op)).unwrap());
    }
    g
}

#[test]
fn all_byte_inputs_agree_with_every_equivalence_and_bit() {
    let mut g = generated(Type::I8, 180);
    let mut work = 100_000;
    g.saturate(&mut work);
    assert!(g.stats.saturated, "{:?}", g.stats.limit);
    assert!(g.stats.classes < g.stats.nodes);
    let mut slots = Vec::new();
    for x in 0..256 {
        for y in 0..256 {
            check(&g, &[x, y], &mut slots);
        }
    }
}

#[test]
fn mixed_width_alternatives_and_partial_saturation_are_sound() {
    let mut slots = Vec::new();
    for ty in [Type::I1, Type::I16, Type::I32, Type::I64] {
        for cut in [true, false] {
            let mut g = generated(ty, 512);
            let budget = if cut { g.terms.len() } else { 500_000 };
            let mut left = budget;
            g.saturate(&mut left);
            assert_eq!(g.stats.node_visits + left, budget);
            assert_eq!(g.stats.limit, cut.then_some("work"));
            for i in 0u64..1024 {
                let x = i.wrapping_mul(0xa24baed4963ee407);
                let y = x.rotate_left(19) ^ !i;
                check(&g, &[x, y], &mut slots);
            }
            for &root in &g.roots {
                if let Some((Term::Expr(mut op), cost)) = g.cheapest(root) {
                    op.operands(|v| assert!(g.cheapest(*v).unwrap().1 < cost));
                }
            }
        }
    }
}
