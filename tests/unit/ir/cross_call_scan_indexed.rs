use super::*;

// Different layout from either image. The induction is over types,
// operands and edge transfers. It must not depend on fixed byte offsets.
fn table() -> Function {
    use Binary::*;
    use Location::Rbp;
    use Type::*;
    let arg = |n| BTreeMap::from([(Rbp, Value(n))]);
    let target = |rva, n| Target {
        rva,
        arguments: arg(n),
    };
    let block = |id: u32, ops: Vec<(Type, Op)>, exit| Block {
        params: arg(id),
        definitions: ops
            .into_iter()
            .enumerate()
            .map(|(i, (ty, op))| Definition {
                value: Value(id + i as u32 + 1),
                ty,
                op,
                rva: id,
            })
            .collect(),
        exit_rva: id,
        exit,
    };
    let cond = |id, a, b, v| Exit::Branch {
        condition: Value(id),
        taken: target(a, v),
        otherwise: target(b, v),
    };
    let c = |bits| (I64, Op::Constant { bits });
    let op = Op::test_binary;
    let add = |x, y| (I64, op(Add, x, y));
    let ext = |ty, x| {
        (
            ty,
            Op::Extend {
                source: Value(x),
                signed: false,
            },
        )
    };
    let load = |ty, x| (ty, Op::test_load(Value(x)));
    let store = |ty, x, y| (ty, Op::test_store(Value(x), Value(y)));
    let header = block(
        10,
        vec![
            load(I64, 10),
            load(I16, 11),
            ext(I32, 12),
            c(8),
            add(10, 14),
            load(I32, 15),
            (I1, op(Ult, 16, 13)),
        ],
        cond(17, 20, 70, 10),
    );
    let lower = block(
        20,
        vec![
            c(16),
            add(20, 21),
            load(I64, 22),
            load(I32, 23),
            ext(I64, 24),
            c(24),
            add(20, 26),
            load(I64, 27),
            (I1, op(Ult, 28, 25)),
        ],
        cond(29, 50, 30, 20),
    );
    let upper = block(
        30,
        vec![
            c(16),
            add(30, 31),
            load(I64, 32),
            load(I32, 33),
            load(I64, 32),
            c(4),
            add(35, 36),
            load(I32, 37),
            (I32, op(Add, 38, 34)),
            ext(I64, 39),
            c(24),
            add(30, 41),
            load(I64, 42),
            (I1, op(Ult, 43, 40)),
            (I1, Op::Not { source: Value(44) }),
        ],
        cond(45, 50, 60, 30),
    );
    let latch = block(
        50,
        vec![
            c(8),
            add(50, 51),
            load(I32, 52),
            (I32, Op::Constant { bits: 1 }),
            (I32, op(Add, 53, 54)),
            store(I32, 52, 55),
            c(16),
            add(50, 57),
            load(I64, 58),
            c(12),
            add(59, 60),
            store(I64, 58, 61),
        ],
        Exit::Jump {
            target: target(10, 50),
        },
    );
    let end = |n| block(n, vec![], Exit::Return { outputs: arg(n) });
    Function {
        origin: cfg::Origin::Runtime,
        range: cfg::CodeRange {
            begin_rva: 10,
            end_rva: 71,
            unwind_rva: None,
        },
        blocks: BTreeMap::from([
            (10, header),
            (20, lower),
            (30, upper),
            (50, latch),
            (60, end(60)),
            (70, end(70)),
        ]),
    }
}

#[test]
fn induction_requires_both_unsigned_bounds_and_exact_wrapping_add() {
    let f = table();
    let s = find(&f).unwrap();
    assert!(s.valid(&f));
    assert_eq!((s.stride, s.lower_field, s.size_field), (12, 0, 4));
    assert!(!Search { stride: 40, ..s }.valid(&f));
    assert!(
        !Search {
            lower_field: 8,
            ..s
        }
        .valid(&f)
    );
    let reject = |at, idx: usize, op| {
        let mut g = f.clone();
        g.blocks.get_mut(&at).unwrap().definitions[idx].op = op;
        assert!(find(&g).is_none());
        assert!(!s.valid(&g));
    };
    reject(
        10,
        2,
        Op::Extend {
            source: Value(12),
            signed: true,
        },
    );
    reject(20, 8, Op::test_binary(Binary::Ult, 25, 28));
    reject(30, 8, Op::test_binary(Binary::Sub, 38, 34));
    reject(
        30,
        9,
        Op::Extend {
            source: Value(39),
            signed: true,
        },
    );
    reject(50, 3, Op::Constant { bits: 2 });
    reject(50, 6, Op::Constant { bits: 11 });
    reject(50, 9, Op::Constant { bits: 0 });
    reject(50, 11, Op::LFence);
}

#[test]
fn bypasses_and_changed_bases_are_not_inductive() {
    let f = table();
    let mut g = f.clone();
    let Exit::Jump { target } = &mut g.blocks.get_mut(&50).unwrap().exit else {
        panic!()
    };
    target.arguments.insert(Location::Rbp, Value(61));
    assert!(find(&g).is_none());
    let mut g = f.clone();
    g.blocks.get_mut(&70).unwrap().exit = Exit::Jump {
        target: Target {
            rva: 30,
            arguments: BTreeMap::from([(Location::Rbp, Value(70))]),
        },
    };
    assert!(find(&g).is_none());
    let mut g = f.clone();
    g.blocks.get_mut(&30).unwrap().definitions[8].ty = Type::I64;
    assert!(find(&g).is_none());
    let mut g = f.clone();
    let ops = &mut g.blocks.get_mut(&50).unwrap().definitions;
    ops.push(Definition {
        value: Value(63),
        ..ops[5]
    });
    assert!(find(&g).is_none());
}
