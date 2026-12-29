use super::*;
#[test]
fn redundant_stack_rex_is_a_fixed_slot_candidate_only() {
    for opcode in 0x50..=0x5f {
        let bytes = [0x40, opcode];
        let i = crate::decode_typed(&bytes, 0).unwrap();
        assert_eq!(prefixed_stack_register(&i).unwrap().bytes, bytes);
        assert_eq!(selected(&i).unwrap().bytes, [opcode]);
        for other in [vec![opcode], vec![0x41, opcode]] {
            let d = crate::decode_typed(&other, 0).unwrap();
            assert!(prefixed_stack_register(&d).is_err());
            assert_eq!(encode(&d).unwrap().bytes, other);
        }
    }
}
#[test]
fn extended_indirect_transfer_slots() {
    for bytes in [
        &[0x49, 0xff, 0xe0][..],
        &[0x49, 0xff, 0xd3],
        &[0x4b, 0xff, 0x64, 0x8c, 0x20],
    ] {
        let i = crate::decode_typed(bytes, 0).unwrap();
        assert_eq!(wide_transfer(&i).unwrap().bytes, bytes);
        assert_eq!(encode(&i).unwrap().bytes[0], bytes[0] & !8);
    }
    for bytes in [&[0xff, 0xe0][..], &[0x41, 0xff, 0xc0], &[0xeb, 0]] {
        assert!(wide_transfer(&crate::decode_typed(bytes, 0).unwrap()).is_err());
    }
}
#[test]
fn fixed_width_candidates_preserve_memory_forms() {
    for bytes in [
        &[0x3b, 0x8a, 4, 0, 0, 0][..],
        &[0x80, 0xb8, 8, 0, 0, 0, 0],
        &[0x49, 0x8b, 0x85, 0, 0, 0, 0],
        &[0x48, 0x8b, 0x84, 0x24, 0x80, 0xff, 0xff, 0xff],
        &[0x8b, 0x85, 127, 0, 0, 0],
    ] {
        let i = crate::decode_typed(bytes, 0x1000).unwrap();
        assert_eq!(wide_displacement(&i).unwrap().bytes, bytes);
        assert!(encode(&i).unwrap().bytes.len() < bytes.len());
    }
    let rip = crate::decode_typed(&[0x8b, 5, 4, 0, 0, 0], 0x1000).unwrap();
    assert!(wide_displacement(&rip).is_err());
}
#[test]
fn anchored_alignment_and_opaque_transfers() {
    for prefixes in 2..=7 {
        let mut bytes = vec![0x66; prefixes];
        bytes.extend([0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]);
        let nop = crate::decode_typed(&bytes, 0).unwrap();
        assert_eq!(selected(&nop).unwrap().bytes, bytes);
        *bytes.last_mut().unwrap() = 1;
        assert!(selected(&crate::decode_typed(&bytes, 0).unwrap()).is_err());
    }
    for bytes in [
        &[0x90][..],
        &[0x66, 0x90],
        &[0x0f, 0x1f, 0],
        &[0x0f, 0x1f, 0x40, 0],
        &[0x0f, 0x1f, 0x44, 0, 0],
        &[0x66, 0x0f, 0x1f, 0x44, 0, 0],
        &[0x0f, 0x1f, 0x80, 0, 0, 0, 0],
        &[0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        &[0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        &[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        &[0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
        &[0xff, 0xd0],
        &[0x41, 0xff, 0xd3],
        &[0xff, 0x54, 0x24, 0x38],
        &[0xff, 0x15, 0x40, 0, 0, 0],
        &[0xff, 0xe1],
        &[0x48, 0xff, 0xe0],
        &[0x48, 0xff, 0x60, 0x20],
        &[0xf0, 0x4c, 0x0f, 0xb1, 0x49, 0x50],
        &[0xf0, 0x49, 0x0f, 0xc1, 0x55, 0x00],
        &[0xf0, 0x0f, 0xc1, 0x11],
        &[0xf0, 0x0f, 0xb0, 0x11],
        &[0xf0, 0x66, 0x0f, 0xc1, 0x11],
        &[0xff, 0x25, 0x40, 0, 0, 0],
    ] {
        let i = crate::decode_typed(bytes, 0x1200).unwrap();
        assert_eq!(anchored(&i).unwrap().bytes, bytes, "{i}");
    }
    let different = crate::decode_typed(&[0x0f, 0x1f, 0x40, 1], 0).unwrap();
    assert!(anchored(&different).is_err());
}
#[test]
fn integer_and_sse_move_widths_roundtrip() {
    for bytes in [
        &[0x0f, 0xc8][..],
        &[0x49, 0x0f, 0xcf],
        &[0x0f, 0x29, 0x45, 0xe0],
        &[0x44, 0x0f, 0x28, 0x4c, 0x24, 0x20],
        &[0x0f, 0x11, 0x01],
        &[0x66, 0x0f, 0x28, 0xc1],
        &[0x66, 0x0f, 0x11, 0x02],
        &[0x66, 0x0f, 0x7f, 0x03],
        &[0xf2, 0x0f, 0x11, 0x12],
        &[0xf3, 0x0f, 0x10, 0x09],
        &[0x66, 0x49, 0x0f, 0x6e, 0xc1],
        &[0x66, 0x48, 0x0f, 0x7e, 0xc1],
        &[0x66, 0x0f, 0x6e, 0x08],
        &[0x66, 0x0f, 0x7e, 0xc1],
        &[0xf3, 0x0f, 0x7e, 0x11],
        &[0x66, 0x0f, 0xd6, 0x48, 0x20],
        &[0xf3, 0x0f, 0x7e, 0xd1],
    ] {
        let decoded = crate::decode_typed(bytes, 0x1500).unwrap();
        assert_eq!(encode(&decoded).unwrap().bytes, bytes, "{decoded}");
    }
}
#[test]
fn backend_encoder_known_forms_and_rex_exclusions() {
    for bytes in [
        &[0x4f, 0x8b, 0x4c, 0xec, 0xf0][..], // extended base, index and destination
        &[0x65, 0x48, 0x8b, 4, 0x25, 0x60, 0, 0, 0],
        &[0x48, 0x8d, 0x14, 0x85, 0, 0, 0, 0],
        &[0x49, 0x8b, 0x45, 0],
        &[0x40, 0x88, 0xe6],
        &[0x88, 0xe0],
        &[0x86, 0xe0],
        &[0xc4, 0xe2, 0xf9, 0xf7, 0xc2],
        &[0xc4, 0x42, 0x2b, 0xf7, 0xc1],
        &[0xc4, 0x02, 0xaa, 0xf7, 0x44, 0x8c, 0x08],
        &[0xf2, 0x45, 0x0f, 0x10, 0x08],
        &[0xf0, 0x48, 0x83, 0, 1],
        &[0xf3, 0x0f, 0xbc, 0xc0],
        &[0x41, 0x0f, 0x95, 0xc2],
        &[0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff],
        &[0x0f, 0xae, 0xe8],
        &[0x0f, 0x85, 0x80, 0, 0, 0],
        &[0xeb, 0x80],
        &[0xe8, 1, 0, 0, 0],
    ] {
        let i = crate::decode_typed(bytes, 0x1000).unwrap();
        assert_eq!(encode(&i).unwrap().bytes, bytes, "{i}");
    }
    let mut invalid = crate::decode_typed(&[0x88, 0xe0], 0).unwrap();
    invalid.operands[0] = Register {
        name: "r8b",
        bits: 8,
    };
    assert!(encode(&invalid).is_err());
}

#[test]
fn fixed_movq_preserves_long_rip_load_and_canonical_alternatives() {
    for disp in [-64i32, 0, 0x12345678] {
        let mut bytes = vec![0x66, 0x48, 0x0f, 0x6e, 0x1d];
        bytes.extend(disp.to_le_bytes());
        let i = crate::decode_typed(&bytes, 0).unwrap();
        let out = selected(&i).unwrap();
        assert_eq!(out.bytes, bytes);
        assert_eq!(out.field, Some(5));
        let short = encode(&i).unwrap();
        assert_eq!(&short.bytes[..4], &[0xf3, 0x0f, 0x7e, 0x1d]);
        assert_eq!(short.field, Some(4));
    }
    for bytes in [
        &[0xf3, 0x0f, 0x7e, 0x1d, 0, 0, 0, 0][..],
        &[0xf3, 0x44, 0x0f, 0x7e, 0x1d, 0, 0, 0, 0],
        &[0x66, 0x0f, 0xd6, 0x1d, 0, 0, 0, 0],
        &[0x66, 0x48, 0x0f, 0x6e, 0xc1],
    ] {
        let i = crate::decode_typed(bytes, 0).unwrap();
        assert_eq!(selected(&i).unwrap().bytes, bytes);
        assert_eq!(encode(&i).unwrap().bytes, bytes);
    }
}
