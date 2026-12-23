impl Op {
    fn test_load(address: Value) -> Self {
        Self::Load {
            address,
            alignment: 1,
            range: RangeTag::ProgramVisible,
            forwarded_from: None,
        }
    }

    fn test_store(address: Value, source: Value) -> Self {
        Self::Store {
            address,
            source,
            alignment: 1,
            range: RangeTag::ProgramVisible,
        }
    }

    fn test_binary(kind: Binary, lhs: u32, rhs: u32) -> Self {
        Self::Binary {
            kind,
            lhs: Value(lhs),
            rhs: Value(rhs),
        }
    }
}

#[test]
fn register_dependency_is_not_a_value_claim() {
    let deps = |bytes: &[u8], marked| {
        let d = volcanica_x64::decode_typed(bytes, 0x1000).unwrap();
        lowering::pattern(0x1000, &d, false)
            .unwrap()
            .register_dependencies(marked)
    };
    // A low-byte overwrite preserves the incoming upper bits.
    assert_eq!(deps(&[0xb0, 1], 1), Some((1, 1)));
    assert_eq!(deps(&[0xb8, 1, 0, 0, 0], 1), Some((1, 0)));
    // Three-operand IMUL overwrites the destination independently.
    assert_eq!(deps(&[0x6b, 0xc1, 37], 1), Some((1, 0)));
    assert_eq!(deps(&[0x6b, 0xc1, 37], 2), Some((1, 1)));
    assert_eq!(deps(&[0x0f, 0xbd, 0xc1], 1), Some((1, 1)));
    assert_eq!(deps(&[0x48, 0x8b, 0x01], 2), None);
    assert_eq!(deps(&[0x48, 0x89, 0x01], 2), None);
    assert_eq!(deps(&[0x48, 0x89, 0xe0], 0), None);
}

#[test]
fn unknown_load_and_forwarded_load_have_the_same_obligation() {
    let original = Op::test_load(Value(1));
    let mut forwarded = original;
    if let Op::Load { forwarded_from, .. } = &mut forwarded {
        *forwarded_from = Some(Value(2));
    }
    assert_eq!(original.memory_effect(), forwarded.memory_effect());
    assert_ne!(original.memory_effect(), Op::Undefined.memory_effect());
    let mut block = Block {
        params: Bindings::new(),
        exit_rva: 8,
        exit: Exit::Return {
            outputs: Bindings::new(),
        },
        definitions: vec![
            Definition {
                op: original,
                rva: 2,
                value: Value(3),
                ty: Type::I64,
            },
            Definition {
                op: Op::test_store(Value(1), Value(3)),
                rva: 4,
                value: Value(4),
                ty: Type::I64,
            },
        ],
    };
    let effects: Vec<_> = block.ordered_effects().collect();
    assert_eq!(effects.len(), 2);
    block.definitions.reverse();
    assert!(!block.ordered_effects().eq(effects));
}
