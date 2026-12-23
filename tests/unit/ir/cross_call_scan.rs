use super::*;

fn machine(width: Type) -> Function {
    use Binary::*;
    use Location::{Rax, Rbp};
    use Type::{I1, I64};
    let base = |n| BTreeMap::from([(Rbp, Value(n))]);
    let edge = |rva, n| Target {
        rva,
        arguments: base(n),
    };
    let d = |id, ty, op| Definition {
        value: Value(id),
        ty,
        op,
        rva: if id < 6 {
            10
        } else if id < 13 {
            11
        } else if id < 25 {
            12
        } else {
            13
        },
    };
    let c = |bits| Op::Constant { bits };
    let op = Op::test_binary;
    let load = |a| Op::test_load(Value(a));
    let store = |a, v| Op::test_store(Value(a), Value(v));
    let header = Block {
        params: base(0),
        exit_rva: 10,
        definitions: vec![
            d(1, I64, c(24)),
            d(2, I64, op(Add, 0, 1)),
            d(3, I64, load(2)),
            d(4, I64, c(0)),
            d(5, I1, op(Eq, 3, 4)),
        ],
        exit: Exit::Branch {
            condition: Value(5),
            taken: edge(13, 0),
            otherwise: edge(11, 0),
        },
    };
    let test = Block {
        params: base(6),
        exit_rva: 11,
        definitions: vec![
            d(7, I64, c(16)),
            d(8, I64, op(Add, 6, 7)),
            d(9, I64, load(8)),
            d(10, width, load(9)),
            d(11, width, c(0)),
            d(12, I1, op(Eq, 10, 11)),
            Definition {
                rva: 11,
                ..d(28, I1, Op::Not { source: Value(12) })
            },
        ],
        exit: Exit::Branch {
            condition: Value(28),
            taken: edge(12, 6),
            otherwise: edge(13, 6),
        },
    };
    let latch = Block {
        params: base(13),
        exit_rva: 12,
        definitions: vec![
            d(14, I64, c(16)),
            d(15, I64, op(Add, 13, 14)),
            d(16, I64, load(15)),
            d(17, I64, c(u64::from(width.bits() / 8))),
            d(18, I64, op(Add, 16, 17)),
            d(19, I64, store(15, 18)),
            d(20, I64, c(24)),
            d(21, I64, op(Add, 13, 20)),
            d(22, I64, load(21)),
            d(23, I64, c(1)),
            d(24, I64, op(Sub, 22, 23)),
            Definition {
                rva: 12,
                ..d(29, I64, store(21, 24))
            },
        ],
        exit: Exit::Jump {
            target: edge(10, 13),
        },
    };
    let end = Block {
        params: base(25),
        exit_rva: 13,
        definitions: vec![
            d(26, I64, c(24)),
            d(27, I64, op(Add, 25, 26)),
            d(30, I64, load(27)),
            d(31, I1, Op::Undefined),
        ],
        exit: Exit::Return {
            outputs: Location::FLAGS
                .into_iter()
                .map(|flag| (flag, Value(31)))
                .chain([(Rax, Value(30))])
                .collect(),
        },
    };
    Function {
        origin: cfg::Origin::Runtime,
        range: cfg::CodeRange {
            begin_rva: 10,
            end_rva: 14,
            unwind_rva: None,
        },
        blocks: BTreeMap::from([(10, header), (11, test), (12, latch), (13, end)]),
    }
}

fn copy_fixture(width: Type) -> Function {
    let mut f = machine(width);
    let d = |n, ty, op| Definition {
        value: Value(n),
        ty,
        op,
        rva: 12,
    };
    let add = |x, y| Op::binary(Binary::Add, Value(x), Value(y));
    let load = |n| Op::test_load(Value(n));
    let store = |a, v| Op::test_store(Value(a), Value(v));
    let ops = &mut f.blocks.get_mut(&12).unwrap().definitions;
    ops.splice(
        6..6,
        [
            d(32, Type::I64, Op::Constant { bits: 8 }),
            d(33, Type::I64, add(13, 32)),
            d(34, Type::I64, load(33)),
            d(35, Type::I64, add(34, 17)),
            d(36, Type::I64, store(33, 35)),
            d(37, width, load(16)),
            d(38, width, store(34, 37)),
        ],
    );
    f
}

#[test]
fn copy_requires_ordered_effects_and_unchanged_base() {
    for width in [Type::I8, Type::I16, Type::I32, Type::I64] {
        let f = copy_fixture(width);
        f.verify().unwrap();
        let rule = copying::find(&f).unwrap();
        assert!(rule.valid(&f));
        assert_eq!(rule.element_bytes, width.bits() / 8);
        assert!(!copying::CopyLoop { source: 8, ..rule }.valid(&f));
        let reject = |change: fn(&mut Block)| {
            let mut g = f.clone();
            change(g.blocks.get_mut(&12).unwrap());
            assert!(copying::find(&g).is_none());
            assert!(!rule.valid(&g));
        };
        reject(|b| b.definitions.swap(10, 11));
        reject(|b| b.definitions[6].op = Op::Constant { bits: 17 });
        reject(|b| b.definitions[16].op = Op::Constant { bits: 2 });
        reject(|b| {
            let Op::Store { address, .. } = &mut b.definitions[12].op else {
                panic!()
            };
            *address = Value(35);
        });
        reject(|b| {
            let Exit::Jump { target } = &mut b.exit else {
                panic!()
            };
            target.arguments.insert(Location::Rbp, Value(35));
        });
    }
}

#[test]
fn copy_reloads_the_source_after_pointer_writes() {
    let f = copy_fixture(Type::I8);
    let s = copying::find(&f).unwrap();
    let base = 0x10010u64;
    let mut snapshot = Snapshot::default();
    let mut bytes = [0u8; 40];
    bytes[8..16].copy_from_slice(&(base + 32).to_le_bytes());
    bytes[16..24].copy_from_slice(&(base + 16).to_le_bytes());
    bytes[24..32].copy_from_slice(&1u64.to_le_bytes());
    snapshot.insert_writable(base, &bytes).unwrap();
    let run = f
        .run_with_memory(&BTreeMap::from([(s.base, base)]), &snapshot, 10000)
        .unwrap();
    assert_eq!(run.stores, 4);
    assert_eq!(run.outputs[&Location::Rax].value, 0);
    assert_eq!(run.written[&(base + 32)].value, 0x21);
}

#[test]
fn only_the_proven_back_edge_can_be_removed() {
    for ty in [Type::I8, Type::I16, Type::I32, Type::I64] {
        let f = machine(ty);
        let rule = find(&f).unwrap();
        assert_eq!(rule.element_bytes * 8, ty.bits());
        assert!(routes(&f, None).cut);
        let exits = enumerate(&f, None, Some(rule));
        assert!(!exits.cut);
        assert_eq!(exits.paths.len(), 2);
        let covers = |r: &[Route], s| replay::covers_with_scan(&f, None, r, Some(s));
        assert!(covers(&exits.paths, rule));
        assert!(!covers(&exits.paths[..1], rule));
        assert!(!covers(
            &[exits.paths[0].clone(), exits.paths[0].clone()],
            rule
        ));
        assert!(!covers(
            &exits.paths,
            Scan {
                count_offset: 0,
                ..rule
            }
        ));
        assert!(!replay::covers(&f, None, &exits.paths));
    }
}

#[test]
fn invalid_steps_aliases_clobbers_and_secondary_entries_fail_closed() {
    let f = machine(Type::I16);
    let rule = find(&f).unwrap();
    let reject = |g: &Function| {
        assert!(!rule.valid(g));
        assert!(find(g).is_none())
    };
    for (block, id, n) in [(12, 17, 1), (12, 23, 2), (10, 4, 1), (11, 11, 7)] {
        let mut g = f.clone();
        g.blocks
            .get_mut(&block)
            .unwrap()
            .definitions
            .iter_mut()
            .find(|d| d.value == Value(id))
            .unwrap()
            .op = Op::Constant { bits: n };
        reject(&g);
    }
    let mut g = f.clone();
    for block in g.blocks.values_mut() {
        for d in &mut block.definitions {
            if d.op == (Op::Constant { bits: 24 }) {
                d.op = Op::Constant { bits: 20 }
            }
        }
    }
    reject(&g);
    let mut g = f.clone();
    let latch = g.blocks.get_mut(&12).unwrap();
    let Exit::Jump { target } = &mut latch.exit else {
        unreachable!()
    };
    target.arguments.insert(Location::Rbp, Value(18));
    reject(&g);
    let mut g = f.clone();
    let defs = &mut g.blocks.get_mut(&12).unwrap().definitions;
    defs.push(Definition {
        value: Value(32),
        ..defs[5]
    });
    reject(&g);
    let mut g = f.clone();
    g.blocks.get_mut(&13).unwrap().exit = Exit::Jump {
        target: Target {
            rva: 11,
            arguments: BTreeMap::from([(Location::Rbp, Value(25))]),
        },
    };
    reject(&g);
}

#[test]
fn checked_scan_matches_the_interpreter_even_when_a_probe_reads_an_updated_slot() {
    // The cursor initially points at its own ff 00 01 00 bytes. Incrementing
    // it changes the next byte from zero to one. A frozen-table shortcut
    // would stop at index one instead of three.
    let f = machine(Type::I8);
    let s = find(&f).unwrap();
    let base = 0x100ef;
    let mut snapshot = Snapshot::default();
    let mut bytes = [0u8; 40];
    bytes[16..24].copy_from_slice(&(base + 16u64).to_le_bytes());
    bytes[24..32].copy_from_slice(&5u64.to_le_bytes());
    snapshot.insert_writable(base, &bytes).unwrap();
    let run = f
        .run_with_memory(&BTreeMap::from([(s.base, base)]), &snapshot, 10000)
        .unwrap();
    assert_eq!(run.outputs[&Location::Rax].value, 2);
    assert_eq!(run.stores, 6);
}
