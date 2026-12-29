use super::*;

#[test]
fn paired_seed_requires_a_complete_local_store() {
    let mut frame = Frame {
        allocation: 96,
        saved: vec![5],
        frame_pointer: Some(-8),
        frame_offset: 0,
        prologue: vec![],
    };
    let check = |f: &Frame, bytes: &[u8], at| {
        seed_width(&volcanica_x64::decode_typed(bytes, 0).unwrap(), f, at)
    };
    let mov = [0x48, 0x89, 0x45, 0xe0];
    assert_eq!(check(&frame, &mov, -40), Some(64));
    assert_eq!(check(&frame, &mov, -39), None);
    assert_eq!(check(&frame, &[0x89, 0x45, 0xe0], -40), None);
    assert_eq!(check(&frame, &[0x48, 0x8b, 0x45, 0xe0], -40), None);
    let wide = [0x0f, 0x11, 0x45, 0xe0];
    assert_eq!(check(&frame, &wide, -40), Some(128));
    assert_eq!(check(&frame, &wide, -32), Some(128));
    assert_eq!(check(&frame, &wide, -31), None);
    assert_eq!(check(&frame, &[0x0f, 0x11, 0x45, 0xf8], -16), None);
    frame.frame_pointer = None;
    assert_eq!(check(&frame, &mov, -40), None);
}

#[test]
fn paired_seed_requires_exact_argument_and_unconditional_clear() {
    let frame = Frame {
        allocation: 96,
        saved: vec![5],
        frame_pointer: Some(-8),
        frame_offset: 0,
        prologue: vec![],
    };
    let decode = |bytes: &[u8]| volcanica_x64::decode_typed(bytes, 0).unwrap();
    let arg = decode(&[0x48, 0x8d, 0x4d, 0xe0]);
    assert!(first_argument_slot(&arg, &frame, -40));
    assert!(!first_argument_slot(&arg, &frame, -39));
    assert!(!first_argument_slot(
        &decode(&[0x48, 0x8d, 0x55, 0xe0]),
        &frame,
        -40
    ));
    assert!(!first_argument_slot(
        &decode(&[0x48, 0x8d, 0x4d, 0xfc]),
        &frame,
        -12
    ));
    let clear = decode(&[0x48, 0x83, 0x21, 0]);
    let prefix = [
        decode(&[0x48, 0x89, 0x5c, 0x24, 8]),
        decode(&[0x57]),
        decode(&[0x48, 0x83, 0xec, 32]),
        clear.clone(),
    ];
    assert!(clears_first_argument(prefix.iter()));
    assert!(!clears_first_argument(prefix[..3].iter()));
    for bytes in [
        &[0x83, 0x21, 0][..],
        &[0x48, 0x83, 0x21, 1],
        &[0x48, 0x83, 0x22, 0],
        &[0x48, 0x83, 0x61, 1, 0],
        &[0x48, 0x89, 0xd1],
        &[0x75, 4],
        &[0xe8, 0, 0, 0, 0],
    ] {
        assert!(
            !clears_first_argument([decode(bytes), clear.clone()].iter()),
            "{bytes:x?}"
        );
    }
}
