use super::{PACKED, SCALARS};
use crate::{Operand, decode_typed, decode_with_pc_field, encode};

fn round_trip(bytes: &[u8], mnemonic: &str, field: Option<usize>) -> Vec<Operand> {
    let (decoded, actual) = decode_with_pc_field(bytes, 0x1000).unwrap();
    assert_eq!(decoded.mnemonic, mnemonic);
    assert_eq!(usize::from(decoded.len), bytes.len());
    assert_eq!(actual, field);
    let encoded = encode::selected(&decoded).unwrap();
    assert_eq!(encoded.bytes, bytes);
    assert_eq!(encoded.field, field);
    for end in 0..bytes.len() {
        assert!(decode_typed(&bytes[..end], 0x1000).is_err());
    }
    decoded.operands
}

#[test]
fn scalar_forms_check_each_source_and_displacement() {
    for &(map, pp, op, name, width) in SCALARS {
        check_three_operand_form(map, pp, op, name, Some(width));
    }
}

#[test]
fn packed_forms_check_each_source_and_displacement() {
    for &(map, pp, op, name) in PACKED {
        check_three_operand_form(map, pp, op, name, None);
    }
}

fn check_three_operand_form(map: u8, pp: u8, op: u8, name: &str, scalar_width: Option<u16>) {
    // XMM8/YMM8 is written. XMM3/YMM3 comes from inverted vvvv.
    for long in [false, true] {
        let bits = if long { 256 } else { 128 };
        let regs = if long {
            ["ymm8", "ymm3", "ymm1"]
        } else {
            ["xmm8", "xmm3", "xmm1"]
        };
        let expected = regs.map(|name| Operand::Register { name, bits });
        for memory in [false, true] {
            let q = 0x60 | pp | (u8::from(long) << 2);
            let mut bytes = if map == 1 {
                vec![0xc5, q]
            } else {
                vec![0xc4, 0x60 | map, q]
            };
            bytes.extend([op, if memory { 0x05 } else { 0xc1 }]);
            let field = bytes.len();
            if memory {
                bytes.extend((-8i32).to_le_bytes());
            }
            if long && scalar_width.is_some() {
                assert!(decode_typed(&bytes, 0).is_err(), "{name} accepted L=1");
                continue;
            }
            let operands = round_trip(&bytes, name, memory.then_some(field));
            assert_eq!(operands.len(), 3);
            if memory {
                assert_eq!(operands[..2], expected[..2]);
                let width = scalar_width.unwrap_or(bits);
                assert!(
                    matches!(operands[2], Operand::Memory { base: Some("rip"), bits, displacement: -8, .. } if bits == width)
                );
            } else {
                assert_eq!(operands, expected);
            }
        }
    }
}

#[test]
fn vex_selection_keeps_decode_only_forms_and_ignored_w_distinct() {
    for &(op, digit, name, selected) in super::SHIFTS {
        let bytes = [0xc5, 0xed, op, 0xc1 | (digit << 3), 7];
        let i = decode_typed(&bytes, 0).unwrap();
        assert_eq!(i.mnemonic, name);
        assert_eq!(selected, !matches!(name, "vpsrlw" | "vpsraw"));
        assert_eq!(
            encode::selected(&i).ok().map(|x| x.bytes),
            selected.then(|| bytes.to_vec())
        );
    }
    for (op, pp, name) in [(0x5b, 1, "vcvtps2dq"), (0x12, 3, "vmovddup")] {
        let i = decode_typed(&[0xc5, 0xfc | pp, op, 0xc1], 0).unwrap();
        assert_eq!(i.mnemonic, name);
        assert!(encode::selected(&i).is_err());
    }
    let i = decode_typed(&[0xc4, 0xe1, 0xfe, 0xe6, 0x01], 0).unwrap();
    assert_eq!(i.mnemonic, "vcvtdq2pd");
    assert!(matches!(i.operands[1], Operand::Memory { bits: 128, .. }));
    assert_eq!(
        encode::selected(&i).unwrap().bytes,
        [0xc5, 0xfe, 0xe6, 0x01]
    );
}

#[test]
fn mixed_width_and_fused_operations_preserve_operand_types() {
    let xmm = |name| Operand::Register { name, bits: 128 };
    let ymm = |name| Operand::Register { name, bits: 256 };
    let mask = Operand::Register {
        name: "ebp",
        bits: 32,
    };
    assert_eq!(
        round_trip(&[0xc5, 0xfd, 0x50, 0xe8], "vmovmskpd", None),
        [mask, ymm("ymm0")]
    );
    assert_eq!(
        round_trip(&[0xc5, 0xf9, 0x50, 0xe8], "vmovmskpd", None),
        [mask, xmm("xmm0")]
    );
    let mem = Operand::Memory {
        base: Some("rip"),
        index: None,
        segment: None,
        address_bits: 64,
        displacement: 8,
        scale: 1,
        bits: 32,
    };
    assert_eq!(
        round_trip(&[0xc5, 0xf8, 0x2f, 0x0d, 8, 0, 0, 0], "vcomiss", Some(4)),
        [xmm("xmm1"), mem]
    );
    assert_eq!(
        round_trip(&[0xc5, 0xf2, 0x5a, 0x15, 8, 0, 0, 0], "vcvtss2sd", Some(4)),
        [xmm("xmm2"), xmm("xmm1"), mem]
    );
    for (control, name) in [(0x75, "vfnmsub231ps"), (0xf5, "vfnmsub231pd")] {
        assert_eq!(
            round_trip(&[0xc4, 0x42, control, 0xbe, 0xc7], name, None),
            [ymm("ymm8"), ymm("ymm1"), ymm("ymm15")]
        );
    }
}

#[test]
fn packed_minimum_distinguishes_signed_dwords_and_unsigned_words() {
    for (op, name) in [(0x39, "vpminsd"), (0x3a, "vpminuw")] {
        round_trip(&[0xc4, 0xe2, 0x75, op, 0xc2], name, None);
    }
}

#[test]
fn packed_and_conversion_forms_reject_invalid_inputs() {
    for bytes in [
        [0xc5, 0xf0, 0x2f, 0xc0], // reserved comparison vvvv
        [0xc5, 0xfc, 0x2f, 0xc0], // unsupported scalar length
        [0xc5, 0xfe, 0x5a, 0xc0],
        [0xc5, 0xf5, 0x50, 0xc0], // reserved mask vvvv
        [0xc5, 0xfd, 0x50, 0x00], // memory mask source
    ] {
        assert!(decode_typed(&bytes, 0).is_err(), "{bytes:x?}");
    }
    let mut i = decode_typed(&[0xc5, 0xed, 0x55, 0xc1], 0).unwrap();
    assert_eq!(i.mnemonic, "vandnpd");
    i.operands[2] = Operand::Register {
        name: "xmm1",
        bits: 128,
    };
    assert!(encode::selected(&i).is_err());
    i.operands.pop();
    assert!(encode::selected(&i).is_err());
}

#[test]
fn float_lane_controls_preserve_source_direction_and_width() {
    let ymm = |name| Operand::Register { name, bits: 256 };
    let xmm = |name| Operand::Register { name, bits: 128 };
    let (dst, a, b) = (ymm("ymm0"), ymm("ymm1"), ymm("ymm2"));
    for (op, control, name, expected) in [
        (0x04, 0x7d, "vpermilps", vec![dst, b]),
        (0x06, 0x75, "vperm2f128", vec![dst, a, b]),
        (0x0c, 0x75, "vblendps", vec![dst, a, b]),
        (0x18, 0x75, "vinsertf128", vec![dst, a, xmm("xmm2")]),
        (0x19, 0x7d, "vextractf128", vec![xmm("xmm2"), dst]),
        (0x39, 0x7d, "vextracti128", vec![xmm("xmm2"), dst]),
    ] {
        let mut bytes = [0xc4, 0xe3, control, op, 0xc2, 1];
        let v = round_trip(&bytes, name, None);
        assert_eq!(v[..v.len() - 1], expected);
        let memory = [0xc4, 0xe3, control, op, 5, 8, 0, 0, 0, 1];
        let v = round_trip(&memory, name, Some(5));
        let index = if matches!(op, 0x19 | 0x39) {
            0
        } else {
            expected.len() - 1
        };
        let width = if matches!(op, 0x18 | 0x19 | 0x39) {
            128
        } else {
            256
        };
        assert!(matches!(v[index],Operand::Memory{bits,..} if bits==width));
        if matches!(op, 0x06 | 0x18 | 0x19 | 0x39) {
            bytes[2] &= !4;
            assert!(decode_typed(&bytes, 0).is_err());
        }
        if matches!(op, 0x04 | 0x19 | 0x39) {
            bytes[2] = 0x75;
            assert!(decode_typed(&bytes, 0).is_err());
        }
    }
}

#[test]
fn packed_shuffles_preserve_trailing_control_and_displacement() {
    for (pp, name) in [(0, "vshufps"), (1, "vshufpd")] {
        for (length, width) in [(0, 128), (4, 256)] {
            let q = 0x70 | length | pp;
            let reg = round_trip(&[0xc4, 0x41, q, 0xc6, 0xc7, 0xe4], name, None);
            let mem = round_trip(&[0xc5, q, 0xc6, 5, 8, 0, 0, 0, 0xe4], name, Some(4));
            assert_eq!(reg[..2], mem[..2]);
            assert!(matches!(reg[2], Operand::Register { bits, .. } if bits == width));
            assert!(matches!(mem[2], Operand::Memory { bits, .. } if bits == width));
            assert_eq!(reg[3], mem[3]);
            assert!(matches!(
                mem[3],
                Operand::Immediate {
                    raw: 0xe4,
                    encoded_bits: 8,
                    ..
                }
            ));
        }
    }
}
