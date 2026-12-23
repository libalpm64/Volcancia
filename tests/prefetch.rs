use volcanica::x64::{Flow, Operand, decode_typed, encode::encode};

#[test]
fn prefetch_memory_forms_round_trip() {
    for (bytes, name) in [
        (&[0x0f, 0x0d, 0x0a][..], "prefetchw"),
        (&[0x0f, 0x18, 0x00][..], "prefetchnta"),
        (&[0x0f, 0x18, 0x18], "prefetcht2"),
        (&[0x0f, 0x18, 0x09][..], "prefetcht0"),
        (&[0x0f, 0x18, 0x12], "prefetcht1"),
        (&[0x43, 0x0f, 0x18, 0x4c, 0xac, 0xc0], "prefetcht0"),
        (&[0x67, 0x0f, 0x18, 0x10], "prefetcht1"),
        (&[0x65, 0x0f, 0x18, 0x08], "prefetcht0"),
        (&[0x0f, 0x18, 0x15, 0x00, 0xfe, 0xff, 0xff], "prefetcht1"),
    ] {
        let i = decode_typed(bytes, 0x1000).unwrap();
        assert_eq!((i.mnemonic, i.flow), (name, Flow::Next));
        assert!(matches!(
            i.operands.as_slice(),
            [Operand::Memory { bits: 8, .. }]
        ));
        let encoded = encode(&i).unwrap();
        assert_eq!(encoded.bytes, bytes);
        assert_eq!(decode_typed(&encoded.bytes, 0x1000).unwrap(), i);
    }
}

#[test]
fn reject_other_groups_and_invalid_hint_operands() {
    for m in [0x00, 0x10, 0xc8, 0x0d] {
        assert!(decode_typed(&[0x0f, 0x0d, m], 0).is_err());
    }
    for m in [0x20, 0x28, 0x30, 0x38, 0xc0, 0xc8, 0xd0, 0xd8, 0x0c, 0x15] {
        assert!(decode_typed(&[0x0f, 0x18, m], 0).is_err(), "{m:#x}");
    }
    assert!(decode_typed(&[0xf0, 0x0f, 0x18, 0x08], 0).is_err());
    let mut inst = decode_typed(&[0x0f, 0x18, 0x10], 0).unwrap();
    inst.modifier = Some("lock");
    assert!(encode(&inst).is_err());
    inst.modifier = None;
    inst.operands[0] = Operand::Register {
        name: "rax",
        bits: 64,
    };
    assert!(encode(&inst).is_err());
}
