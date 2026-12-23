use super::*;
#[test]
fn conservative_subregister_and_call_effects() {
    let e = |bytes: &[u8]| effects(&decode_typed(bytes, 0).unwrap());
    assert_eq!(e(&[0x31, 0xc0]), (1 << 32, 1));
    assert_eq!(e(&[0xb4, 1]), (1 << 32 | 1, 0));
    assert_eq!(e(&[0x8b, 0x01]), (1 << 32 | 2, 1));
    assert_eq!(e(&[0xff, 0xd0]), (ALL, 0));
    assert_eq!(relative(128, 0, 8).unwrap(), -128);
    assert!(relative(129, 0, 8).is_err());
}
