use super::*;

fn def(id: u32, ty: Type, op: Op) -> Definition {
    Definition {
        value: Value(id),
        ty,
        op,
        rva: 0x100 + id,
    }
}

fn spill(alias: Option<Location>) -> Block {
    let params = Bindings::from([
        (Location::Rsp, Value(0)),
        (Location::Rbx, Value(1)),
        (Location::Rdx, Value(2)),
    ]);
    let mut definitions = vec![def(3, Type::I64, Op::test_store(Value(0), Value(1)))];
    if let Some(loc) = alias {
        definitions.push(def(4, Type::I8, Op::Constant { bits: 0 }));
        definitions.push(def(5, Type::I8, Op::test_store(params[&loc], Value(4))));
    }
    definitions.push(def(
        6,
        Type::I64,
        Op::Load {
            address: Value(0),
            alignment: 1,
            range: RangeTag::ProgramVisible,
            forwarded_from: Some(Value(3)),
        },
    ));
    Block {
        params,
        definitions,
        exit_rva: 0x110,
        exit: Exit::Return {
            outputs: Bindings::from([(Location::Rbx, Value(6))]),
        },
    }
}

#[test]
fn intact_spill_only_and_no_stale_forwarding() {
    for alias in [None, Some(Location::Rsp), Some(Location::Rdx)] {
        let b = spill(alias);
        let args = b
            .params
            .keys()
            .map(|&loc| (loc, (Fact::input(loc), Some(loc))))
            .collect();
        let mut frame = Frame::default();
        frame.block(&b, &args).unwrap();
        assert_eq!(
            frame.origins.get(&Value(6)).copied(),
            alias.is_none().then_some(Location::Rbx)
        );
        assert_eq!(frame.writes.untouched(8, 8), alias != Some(Location::Rdx));
        assert!(!frame.writes.untouched(-1, 2));
        frame.opaque();
        assert!(frame.machine.bytes.is_empty());
        assert!(!frame.writes.untouched(80, 8));
    }
}

#[test]
fn return_address_is_written_and_rebased_pointers_follow_adjustments() {
    let mut b = spill(None);
    b.definitions = vec![
        def(3, Type::I64, Op::Constant { bits: 32 }),
        def(4, Type::I64, Op::test_binary(Binary::Sub, 0, 3)),
    ];
    let args = arguments(
        &b,
        &Bindings::from([(Location::Rsp, Value(4)), (Location::Rdx, Value(0))]),
    )
    .unwrap();
    assert_eq!(args[&Location::Rsp].0.offset, Some(-8));
    assert_eq!(args[&Location::Rdx].0.offset, Some(32));
    let mut writes = Footprint::default();
    writes.store(Some(-8), 8);
    assert!(!writes.untouched(-1, 8));
    assert!(writes.untouched(0, 8));
    writes.store(args[&Location::Rdx].0.offset, 4);
    assert!(!writes.untouched(35, 8));
    assert!(writes.untouched(36, 8));
}

#[test]
fn one_opaque_alternative_prevents_a_common_fact() {
    let mut all = None;
    intersection(&mut all, &Bindings::from([(Location::Rbx, Value(8))]));
    intersection(&mut all, &Bindings::new());
    intersection(&mut all, &Bindings::from([(Location::Rbx, Value(8))]));
    assert!(all.unwrap().is_empty());
}
