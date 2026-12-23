use super::*;
use crate::cfg::{CodeRange, Origin};
use crate::ir::{Block, Location::*, Target, flow::Analysis};

// A verified IR-only fixture. The preheader reload feeds one operand of
// the carry loop. Its address and the stored data are independent inputs.
fn fixture(spill: bool, overwrite: Option<(Type, Op)>) -> Function {
    let store = |source| Op::test_store(Value(1), Value(source));
    let target = |rva, x, y| Target {
        rva,
        arguments: BTreeMap::from([(Rdx, Value(x)), (Rax, Value(y))]),
    };
    let def = |rva, id, ty, op| Definition {
        rva,
        value: Value(id),
        ty,
        op,
    };
    let binary = Op::test_binary;
    let (ty, last) = overwrite.unwrap_or((Type::I64, Op::Undefined));
    let pre = Block {
        params: BTreeMap::from([(Rax, Value(0)), (Rsp, Value(1))]),
        definitions: vec![
            def(1, 2, Type::I32, Op::extract(Value(1), 0)),
            def(
                2,
                3,
                Type::I64,
                if spill { store(0) } else { Op::Undefined },
            ),
            def(3, 4, ty, last),
        ],
        exit_rva: 4,
        exit: Exit::Jump {
            target: Target {
                rva: 5,
                arguments: BTreeMap::from([(Rsp, Value(1))]),
            },
        },
    };
    let reload = Block {
        params: BTreeMap::from([(Rsp, Value(5))]),
        definitions: vec![
            def(5, 6, Type::I64, Op::test_load(Value(5))),
            def(6, 7, Type::I64, Op::Constant { bits: 3 }),
        ],
        exit_rva: 7,
        exit: Exit::Jump {
            target: target(8, 7, 6),
        },
    };
    let header = Block {
        params: target(8, 8, 9).arguments,
        definitions: vec![
            def(8, 10, Type::I64, binary(Binary::And, 8, 8)),
            def(9, 11, Type::I64, Op::Constant { bits: 0 }),
            def(10, 12, Type::I1, binary(Binary::Eq, 10, 11)),
        ],
        exit_rva: 11,
        exit: Exit::Branch {
            condition: Value(12),
            taken: Target {
                rva: 16,
                arguments: BTreeMap::from([(Rax, Value(9))]),
            },
            otherwise: target(12, 8, 9),
        },
    };
    let body = Block {
        params: target(12, 13, 14).arguments,
        definitions: vec![
            def(12, 15, Type::I64, binary(Binary::And, 13, 14)),
            def(13, 16, Type::I64, binary(Binary::Add, 15, 15)),
            def(14, 17, Type::I64, binary(Binary::Xor, 13, 14)),
        ],
        exit_rva: 15,
        exit: Exit::Jump {
            target: target(8, 16, 17),
        },
    };
    let end = Block {
        params: BTreeMap::from([(Rax, Value(18))]),
        definitions: vec![def(16, 19, Type::I1, Op::Constant { bits: 0 })],
        exit_rva: 17,
        exit: Exit::Return {
            outputs: Location::FLAGS
                .into_iter()
                .map(|loc| (loc, Value(19)))
                .chain([(Rax, Value(18))])
                .collect(),
        },
    };
    Function {
        origin: Origin::Runtime,
        range: CodeRange {
            begin_rva: 1,
            end_rva: 18,
            unwind_rva: None,
        },
        blocks: BTreeMap::from([(1, pre), (5, reload), (8, header), (12, body), (16, end)]),
    }
}

fn analyze(f: Function) -> RegisterPair {
    f.verify().unwrap();
    let (analysis, ev) = Analysis::build(&f);
    let mut facts = Facts::build(
        &Copies::new(&f, &analysis.control, &analysis.memory),
        &ev.slots,
    );
    facts
        .iterations
        .visits
        .pop()
        .unwrap()
        .register_pair
        .unwrap()
}

#[test]
fn complete_spill_reaches_the_entry_gpr_across_a_memory_phi() {
    let p = analyze(fixture(true, None));
    assert!(p.grounded);
    assert_eq!(p.entry_offset, Some((Rax, 3)));
    assert_eq!(p.exit_value.as_deref(), Some("u64(entry.rax + 0x3)"));
    let first = p.first_visit.unwrap();
    assert_eq!(first.path.len(), 2);
    assert_eq!(first.reads[0].store_rva, Some(2));
    assert_eq!(first.reads[0].lanes.len(), 8);
}

#[test]
fn entry_bytes_remain_symbolic_and_are_not_an_affine_register() {
    let p = analyze(fixture(false, None));
    assert!(p.grounded);
    assert_eq!(p.entry_offset, None);
    assert_eq!(
        p.exit_value.as_deref(),
        Some("u64(entry.read64(entry.rsp) + 0x3)")
    );
}

#[test]
fn partial_overwrite_and_fence_do_not_borrow_a_full_spill() {
    let low = Op::test_store(Value(1), Value(2));
    for (ty, op, reason) in [
        (Type::I32, low, "mixed_or_partial_store"),
        (Type::I1, Op::LFence, "memory_barrier"),
    ] {
        let p = analyze(fixture(true, Some((ty, op))));
        let first = p.first_visit.unwrap();
        assert!(!p.grounded);
        assert!(first.driver.grounded);
        assert_eq!(first.other.blockers[&Value(6)], reason);
        assert_eq!(p.entry_offset, None);
    }
}

#[test]
fn join_needs_independent_agreement_on_both_memory_arms() {
    for same in [true, false] {
        let mut f = fixture(true, None);
        let pre = f.blocks.get_mut(&1).unwrap();
        pre.params.insert(Zf, Value(20));
        let arm = |id| Target {
            rva: 5,
            arguments: BTreeMap::from([(Rsp, Value(id))]),
        };
        pre.exit = Exit::Branch {
            condition: Value(20),
            taken: arm(1),
            otherwise: arm(if same { 1 } else { 0 }),
        };
        let p = analyze(f);
        let first = p.first_visit.unwrap();
        assert_eq!(first.stop, Some("multiple_or_missing_inputs"));
        assert_eq!(first.copies.contains_key(&Value(6)), same);
        assert_eq!(p.grounded, same);
        assert_eq!(p.entry_offset, same.then_some((Rax, 3)));
    }
}
