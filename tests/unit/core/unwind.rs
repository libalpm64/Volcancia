use super::*;

#[test]
fn multi_slot_operations_and_offsets() {
    let (codes, bytes) = decode_codes(
        &[
            12, 0x68, 2, 0, 10, 0x34, 3, 0, 8, 3, 5, 0x11, 0, 0, 8, 0, 1, 0x50,
        ],
        12,
        5,
    )
    .unwrap();
    assert_eq!(bytes, 524296);
    assert_eq!(
        codes[0].op,
        Operation::SaveXmm {
            register: 6,
            offset: 32
        }
    );
    assert_eq!(
        codes[1].op,
        Operation::Save {
            register: 3,
            offset: 24
        }
    );
    assert_eq!(codes[2].op, Operation::SetFrame);
    assert_eq!(codes[4].op, Operation::Push { register: 5 });
}

#[test]
fn reject_truncated_slots_bad_order_and_unknown_ops() {
    for bytes in [
        &[1, 0x11, 0, 1][..],
        &[3, 2, 4, 2],
        &[1, 6],
        &[5, 0],
        &[1, 3],
    ] {
        assert!(decode_codes(bytes, 4, 0).is_err());
    }
}

#[test]
fn repeated_frame_bias_is_caller_only_and_must_match() {
    let raw = [10, 0x23, 5, 0x92, 1, 0x50];
    assert!(decode_codes(&raw, 10, 5).is_err());
    let (ops, depth) = decode_slots(&raw, 10, 5, Some(2)).unwrap();
    assert_eq!(depth, 88);
    assert_eq!(ops[0].op, Operation::SetFrame);
    assert!(decode_slots(&raw, 10, 5, Some(4)).is_err());
    assert!(decode_slots(&raw, 10, 3, Some(2)).is_err());
    assert!(decode_slots(&raw[2..], 10, 5, Some(2)).is_err());
    assert!(decode_slots(&[10, 0x23, 8, 0x23], 10, 5, Some(2)).is_err());
    assert!(decode_slots(&[10, 3], 10, 5, Some(2)).is_err());
}
