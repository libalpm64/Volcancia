use super::*;
#[test]
fn leaf_limits_join_every_return() {
    // CMP CL,4 / JA zero / MOV EAX,4 / RET / XOR EAX,EAX / RET.
    let code = [
        0x80, 0xf9, 4, 0x77, 6, 0xb8, 4, 0, 0, 0, 0xc3, 0x31, 0xc0, 0xc3,
    ];
    let (v, end) = returns(&code, 0x1000).unwrap();
    assert_eq!((v.lo, v.hi, end), (0, 4, 0x100e));
    for n in 0..code.len() {
        assert!(returns(&code[..n], 0x1000).is_none());
    }
}
#[test]
fn leaf_limits_reject_unwritten_and_impure_paths() {
    for body in [
        &[0x75, 5, 0xb8, 1, 0, 0, 0, 0xc3][..],
        &[0xb0, 1, 0xc3],
        &[0x31, 0xc0, 0x88, 0x01, 0xc3],
        &[0x31, 0xc0, 0xe8, 0, 0, 0, 0, 0xc3],
        &[0x31, 0xc0, 0x75, 0xfc, 0xc3],
        &[0x31, 0xc0, 0x8b, 0x01, 0xc3],
        &[0x31, 0xc0, 0xc2, 8, 0],
    ] {
        assert!(returns(body, 0x1000).is_none(), "{body:x?}");
    }
}
