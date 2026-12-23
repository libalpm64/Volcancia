#[test]
fn offset_guards_leave_unrelated_inputs_and_unaligned_cases_free() {
    let mut c = Circuit::default();
    let (base, mask, masked, extra, sum) = (Value(0), Value(1), Value(2), Value(3), Value(4));
    let mut slots = [(Type::I8, Bits::default()); 5];
    slots[1].1 = Bits {
        known: 255,
        value: 0xf0,
    };
    c.record(masked, Expr::Operation(Op::binary(Binary::And, base, mask)));
    c.record(sum, Expr::Operation(Op::binary(Binary::Add, masked, extra)));
    assert_eq!(c.aligned_offset(masked, base, &slots, 3), Ok(None));
    assert_eq!(c.aligned_offset(masked, base, &slots, 6), Ok(Some((4, 0))));
    assert_eq!(c.aligned_offset(sum, base, &slots, 6), Ok(None));
    assert_eq!(c.aligned_offset(masked, base, &slots, 0), Ok(None));
}

#[test]
fn masked_relative_offset_needs_the_entire_difference() {
    let mut c = Circuit::default();
    let slots = [(Type::I8, Bits::default()); 13];
    let (base, data) = (Value(0), Value(1));
    let binary = Op::test_binary;
    // output = base + 7 + (data & 0x56 & ~((base + 0x13) << 1)).
    for (i, op) in [
        Op::Constant { bits: 7 },
        Op::Constant { bits: 0x56 },
        Op::Constant { bits: 0x13 },
        Op::Constant { bits: 1 },
        binary(Binary::Add, 0, 4),
        binary(Binary::Shl, 6, 5),
        Op::Not { source: Value(7) },
        binary(Binary::And, 1, 3),
        binary(Binary::And, 8, 9),
        binary(Binary::Add, 0, 2),
        binary(Binary::Add, 11, 10),
    ]
    .into_iter()
    .enumerate()
    {
        c.record(Value(i as u32 + 2), Expr::Operation(op));
    }
    let mut check = |offset, displacement| {
        c.masked_delta(Value(12), base, data, offset, &[displacement], &slots)
            .unwrap()
    };
    let d = check(7, 0x13).unwrap();
    assert_eq!((d.mask, d.shift, d.inverted), (0x56, 1, true));
    assert!(check(8, 0x13).is_none());
    assert!(check(7, 0x12).is_none());
}
