use super::*;
use Location::{Rax, Rsp, Zf};

const LOAD: Value = Value(14);

// Two incoming edges reach block 10. The loop body writes eight bytes,
// then replaces byte zero. The exit load and the latch each introduce a
// single-input memory phi between the load, the header and its sources.
fn fixture() -> Function {
    let args = |n| BTreeMap::from([(Rsp, Value(n)), (Zf, Value(n + 1))]);
    let jump = |rva, n| Exit::Jump {
        target: Target {
            rva,
            arguments: args(n),
        },
    };
    let def = |rva, id, ty, op| Definition {
        rva,
        value: Value(id),
        ty,
        op,
    };
    let store = |address, source| Op::test_store(Value(address), Value(source));
    let initial = Block {
        params: args(0),
        definitions: vec![def(1, 2, Type::I64, store(0, 0))],
        exit_rva: 2,
        exit: jump(10, 0),
    };
    let header = Block {
        params: args(3),
        definitions: vec![],
        exit_rva: 10,
        exit: Exit::Branch {
            condition: Value(4),
            taken: Target {
                rva: 40,
                arguments: args(3),
            },
            otherwise: Target {
                rva: 20,
                arguments: args(3),
            },
        },
    };
    let body = Block {
        params: args(5),
        definitions: vec![
            def(20, 7, Type::I64, store(5, 5)),
            def(21, 8, Type::I8, Op::Constant { bits: 7 }),
            def(22, 9, Type::I8, store(5, 8)),
        ],
        exit_rva: 23,
        exit: jump(30, 5),
    };
    let latch = Block {
        params: args(10),
        definitions: vec![],
        exit_rva: 30,
        exit: jump(10, 10),
    };
    let end = Block {
        params: args(12),
        definitions: vec![def(40, LOAD.0, Type::I64, Op::test_load(Value(12)))],
        exit_rva: 41,
        exit: Exit::Return {
            outputs: Location::FLAGS
                .into_iter()
                .map(|l| (l, Value(13)))
                .chain([(Rax, LOAD)])
                .collect(),
        },
    };
    Function {
        range: cfg::CodeRange {
            begin_rva: 1,
            end_rva: 42,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: BTreeMap::from([
            (1, initial),
            (10, header),
            (20, body),
            (30, latch),
            (40, end),
        ]),
    }
}

fn result(f: &Function, a: &flow::Analysis, budget: &mut usize) -> Option<Json> {
    let copies = Copies::new(f, &a.control, &a.memory);
    describe(&a.memory, &a.control, &copies, LOAD, budget)
}

#[test]
fn split_first_and_carried_writers_across_a_partial_overwrite() {
    let f = fixture();
    let a = f.flow().unwrap();
    let r = result(&f, &a, &mut 256).unwrap();
    assert_eq!(r["header"], 10);
    assert_eq!(r["bytes"], 8);
    assert_eq!(r["initial_sites"], json!([1]));
    assert_eq!(r["carried_sites"], json!([20, 22]));
    let mut small = 2;
    assert!(result(&f, &a, &mut small).is_none());
    assert_eq!(small, 0);
}

#[test]
fn one_unknown_byte_or_unverified_edge_precludes_the_report() {
    let f = fixture();
    let mut a = f.flow().unwrap();
    let back = a.control.edges.iter().position(|e| e.back_edge).unwrap();
    a.control.edges[back].boundary = Some(flow::Boundary::UnknownCall);
    assert!(result(&f, &a, &mut 256).is_none());
    a.control.edges[back].boundary = Some(flow::Boundary::Call);
    assert!(result(&f, &a, &mut 256).is_none());
    a.control.edges[back].boundary = None;
    a.control.edges[back].back_edge = false;
    assert!(result(&f, &a, &mut 256).is_none());
    a.control.edges[back].back_edge = true;
    let p = a.memory.phis.iter_mut().find(|p| p.block == 30).unwrap();
    p.inputs[0].source = ByteDef::Unknown {
        reason: flow::Stop::PossibleAlias,
        site: 22,
    };
    assert!(result(&f, &a, &mut 256).is_none());
}
