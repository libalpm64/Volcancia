use super::*;

#[test]
fn protected_slots_require_exact_reproduction() {
    for (bytes, reason) in [
        (&[0x48, 0x89, 0xe5][..], "prologue"),
        (&[0x48, 0x8b, 0xec], "prologue"),
        (&[0xe8, 0x00, 0xff, 0xff, 0xff], "original_transfer"),
        (&[0x5d], "frame_or_padding"),
    ] {
        let s = SourceSlot {
            rva: 0x1120,
            instruction: decode_typed(bytes, 0x1120).unwrap(),
            ids: vec![],
            encoding: None,
            reason: Some(reason),
        };
        assert_eq!(s.exact_encoding(bytes).as_deref(), Some(bytes));
        assert!(s.exact_encoding(&bytes[1..]).is_none());
        let mut altered = bytes.to_vec();
        altered[0] ^= 1;
        assert!(s.exact_encoding(&altered).is_none());
    }
}
