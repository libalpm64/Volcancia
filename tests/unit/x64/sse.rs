use crate::{Operand, decode_typed, decode_with_pc_field, encode};

#[test]
fn xmm_forms_keep_memory_width_immediate_and_pc_field() {
    for &(prefix, opcode) in super::FORMS {
        let f = super::decode(prefix, opcode).unwrap();
        for memory in [true, false] {
            let mut bytes = Vec::new();
            if prefix != 0 {
                bytes.push(prefix);
            }
            bytes.extend([0x44, 0x0f]); // XMM8
            if opcode > 255 {
                bytes.push((opcode >> 8) as u8);
            }
            bytes.extend([opcode as u8, if memory { 0x05 } else { 0xc1 }]);
            let field = bytes.len();
            if memory {
                bytes.extend([0x88, 0xff, 0xff, 0xff]);
            }
            if f.immediate {
                bytes.push(0x87);
            }
            if !memory && f.memory_only {
                assert!(decode_typed(&bytes, 0).is_err());
                continue;
            }
            let (i, pc) = decode_with_pc_field(&bytes, 0x1000).unwrap();
            assert_eq!(i.mnemonic, f.name);
            assert_eq!(i.operands.len(), 2 + usize::from(f.immediate));
            assert_eq!(pc, memory.then_some(field));
            assert!(matches!(
                i.operands[0],
                Operand::Register {
                    name: "xmm8",
                    bits: 128
                }
            ));
            match i.operands[1] {
                Operand::Memory {
                    bits,
                    base: Some("rip"),
                    ..
                } if memory => assert_eq!(bits, f.mem_bits),
                Operand::Register {
                    name: "xmm1",
                    bits: 128,
                } if !memory => (),
                _ => panic!("bad source in {i}"),
            }
            let encoded = if super::encode(f.name, false).is_some() {
                encode::encode(&i).unwrap()
            } else {
                assert!(encode::encode(&i).is_err());
                encode::selected(&i).unwrap()
            };
            assert_eq!(encoded.field, pc);
            assert_eq!(encoded.bytes, bytes);
            for n in 0..bytes.len() {
                assert!(
                    decode_typed(&bytes[..n], 0).is_err(),
                    "{i} truncated to {n}"
                );
            }
        }
    }
}

#[test]
fn lock_order_preserves_both_forms_and_rejects_registers() {
    let bytes = [0x66, 0xf0, 0x45, 0x0f, 0xb1, 0x08];
    let i = decode_typed(&bytes, 0).unwrap();
    assert_eq!(i.modifier, Some("lock"));
    assert_eq!(encode::size_before_lock(&i).unwrap().bytes, bytes);
    assert_eq!(
        decode_typed(&encode::encode(&i).unwrap().bytes, 0).unwrap(),
        i
    );
    assert!(decode_typed(&[0x66, 0xf0, 0x0f, 0xb1, 0xc0], 0).is_err());
    assert!(decode_typed(&[0xf0, 0x66, 0xf0, 0x0f, 0xb1, 0x08], 0).is_err());
}

#[test]
fn immediate_shift_groups_and_vector_move_directions() {
    for (opcode, names) in [
        (0x71, ["", "", "psrlw", "", "psraw", "", "psllw", ""]),
        (0x72, ["", "", "psrld", "", "psrad", "", "pslld", ""]),
        (0x73, ["", "", "psrlq", "psrldq", "", "", "psllq", "pslldq"]),
    ] {
        for (field, name) in names.into_iter().enumerate() {
            let bytes = [0x66, 0x0f, opcode, 0xc1 | (field as u8) << 3, 0xff];
            let decoded = decode_typed(&bytes, 0);
            if name.is_empty() {
                assert!(decoded.is_err());
            } else {
                let i = decoded.unwrap();
                assert_eq!(i.mnemonic, name);
                assert_eq!(encode::encode(&i).is_err(), name == "pslldq");
                assert_eq!(encode::selected(&i).unwrap().bytes, bytes);
            }
        }
    }
    for &(prefix, load, store, _, bits) in super::MOVES {
        for (opcode, mem) in [(load, 1), (store, 0)] {
            let mut bytes = vec![0x0f, opcode, 0x01];
            if prefix != 0 {
                bytes.insert(0, prefix);
            }
            let i = decode_typed(&bytes, 0).unwrap();
            assert!(matches!(i.operands[mem], Operand::Memory { bits: b, .. } if b == bits));
            assert_eq!(encode::encode(&i).unwrap().bytes, bytes);
        }
    }
}

#[test]
fn selected_lane_forms_roundtrip() {
    for bytes in [
        &[0x66, 0x0f, 0x38, 0, 0xc1][..],
        &[0x66, 0x0f, 0x38, 0, 5, 1, 0, 0, 0],
        &[0x66, 0x0f, 0x3a, 14, 0xc1, 0xaa],
        &[0x66, 0x0f, 0x3a, 14, 5, 1, 0, 0, 0, 0xaa],
    ] {
        let i = decode_typed(bytes, 0).unwrap();
        let encoded = encode::selected(&i).unwrap();
        assert_eq!(encoded.bytes, bytes);
        assert_eq!(encoded.field.is_some(), bytes[4] == 5);
        assert_eq!(decode_typed(&encoded.bytes, 0).unwrap(), i);
    }
}

#[test]
fn scalar_lanes_and_vex_sources() {
    for b in [
        &[0x66, 0x0f, 0x3a, 0x14, 0x00, 3][..],
        &[0x66, 0x48, 0x0f, 0x3a, 0x16, 0xc1, 1],
        &[0x66, 0x0f, 0x3a, 0x20, 0xc1, 2],
        &[0xf2, 0x48, 0x0f, 0x2d, 0xc1],
    ] {
        let i = decode_typed(b, 0).unwrap();
        assert_eq!(encode::encode(&i).unwrap().bytes, b);
    }
    for (b, s) in [
        ([0xc5, 0xf2, 0x10, 0xc2], "vmovss xmm0, xmm1, xmm2"),
        ([0xc5, 0xf3, 0x11, 0xc2], "vmovsd xmm2, xmm1, xmm0"),
    ] {
        assert_eq!(decode_typed(&b, 0).unwrap().to_string(), s);
        assert!(decode_typed(&b[..3], 0).is_err());
    }
    assert!(decode_typed(&[0xc5, 0xf2, 0x10, 0x02], 0).is_err());
    assert!(decode_typed(&[0xc5, 0xf3, 0x2d, 0xc2], 0).is_err());
}

#[test]
fn vex_broadcast_widths_and_reserved_fields() {
    for (op, bits) in [(0x79, 16), (0x58, 32), (0x18, 32), (0x19, 64)] {
        let mut b = [0xc4, 0xe2, 0x7d, op, 0x01];
        let i = decode_typed(&b, 0).unwrap();
        assert!(matches!(i.operands[1],Operand::Memory{bits:w,..} if w==bits));
        b[2] = 0x75;
        assert!(decode_typed(&b, 0).is_err());
        b[2] = 0xfd;
        assert!(decode_typed(&b, 0).is_err());
    }
    assert!(decode_typed(&[0xc4, 0xe2, 0x79, 0x19, 0xc0], 0).is_err());
    let i = decode_typed(&[0xc5, 0xf5, 0x76, 0xca], 0).unwrap();
    assert_eq!(i.to_string(), "vpcmpeqd ymm1, ymm1, ymm2");
}

#[test]
fn emms_is_a_distinct_instruction_with_no_integer_lowering() {
    let i = decode_typed(&[0x0f, 0x77, 0xc3], 0).unwrap();
    assert_eq!(i.mnemonic, "emms");
    assert_eq!(i.len, 2);
    assert!(i.operands.is_empty());
    assert!(encode::encode(&i).is_err());
    for prefix in [0x66, 0xf0, 0xf2, 0xf3] {
        assert!(decode_typed(&[prefix, 0x0f, 0x77], 0).is_err());
    }
}
