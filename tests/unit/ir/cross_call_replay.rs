#[test]
fn only_an_intact_store_restores_a_relative_pointer() {
    let mut machine = Machine {
        track_slots: true,
        ..Machine::default()
    };
    machine.facts.insert(Value(5), Fact::input(Location::Rsp));
    machine.facts.insert(
        Value(6),
        Fact {
            offset: Some(-48),
            ..Fact::input(Location::Rsp)
        },
    );
    let store = Definition {
        value: Value(7),
        rva: 1,
        ty: Type::I64,
        op: Op::test_store(Value(5), Value(6)),
    };
    let load = Definition {
        value: Value(8),
        rva: 2,
        ty: Type::I64,
        op: Op::test_load(Value(5)),
    };
    let written = machine.step(store.value, store.op, &store).unwrap();
    machine.facts.insert(store.value, written);
    let reload = |m: &mut Machine| m.step(load.value, load.op, &load).unwrap().offset;
    assert_eq!(reload(&mut machine), Some(-48));
    machine.write(Some(7), Value(9), Type::I8, Bits::default());
    assert_eq!(reload(&mut machine), None);
    machine.write(None, Value(10), Type::I64, Bits::default());
    assert_eq!(reload(&mut machine), None);
}
