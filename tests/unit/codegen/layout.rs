use super::*;
#[test]
fn backend_rejects_stream_corruption_and_trailing_bytes() {
    let expected = [Instruction {
        offset: 0,
        sources: vec![0x1000],
        decoded: decode_typed(&[0xc3], 0x1000).unwrap(),
    }];
    assert!(verify_stream(0x1000, &[0xc3], &expected).is_ok());
    assert!(verify_stream(0x1000, &[0xcc], &expected).is_err());
    assert!(verify_stream(0x1000, &[0xc3, 0xcc], &expected).is_err());
    assert!(verify_stream(0x1000, &[], &expected).is_err());
}
