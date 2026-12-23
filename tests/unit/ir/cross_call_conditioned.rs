use super::*;

fn branch() -> Block {
    Block {
        params: Bindings::new(),
        definitions: vec![Definition {
            value: Value(3),
            rva: 10,
            ty: Type::I1,
            op: Op::test_binary(Binary::Eq, 1, 2),
        }],
        exit_rva: 11,
        exit: Exit::Branch {
            condition: Value(3),
            taken: Target {
                rva: 12,
                arguments: Bindings::new(),
            },
            otherwise: Target {
                rva: 13,
                arguments: Bindings::new(),
            },
        },
    }
}
#[test]
fn equality_only_on_matching_edge() {
    for arm in [0, 1] {
        let mut f = Frame::default();
        f.machine.facts.insert(Value(1), unknown(Type::I32));
        let mut zero = unknown(Type::I32);
        zero.bits.known = u32::MAX as u64;
        f.machine.facts.insert(Value(2), zero);
        f.machine.facts.insert(Value(3), unknown(Type::I1));
        assume(&mut f, &branch(), arm).unwrap();
        assert_eq!(
            f.machine.facts[&Value(1)].bits.concrete(Type::I32),
            (arm == 0).then_some(0)
        );
    }
}
#[test]
fn contradictory_branch_fails_closed() {
    let mut f = Frame::default();
    let mut fact = unknown(Type::I1);
    fact.bits.known = 1;
    f.machine.facts.insert(Value(3), fact);
    assert!(assume(&mut f, &branch(), 0).is_none());
    assert!(assume(&mut f, &branch(), 1).is_some());
}
