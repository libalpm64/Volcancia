use super::*;
use crate::{Location, Snapshot, Type, cfg, lift_independent, x64};
use std::collections::BTreeMap;
#[test]
fn lane_semantics() {
    let x = 0x00102030405060708090a0b0c0d0e0f0u128.swap_bytes();
    let y = 0xd6aa74fdd2af72fadaa678f1d6ab76feu128.swap_bytes();
    let z = 0x89d810e8855ace682d1843d8cb128fe4u128.swap_bytes();
    for hi in [false, true] {
        assert_eq!(
            SimdLane::AesRound.eval(hi, [x as u64, (x >> 64) as u64, y as u64, (y >> 64) as u64]),
            (z >> (64 * u32::from(hi))) as u64
        );
    }
    assert_eq!(SimdLane::Carryless(17).eval(true, [1, 1 << 63, 1, 2]), 1);
    assert_eq!(SimdLane::ShiftLeft(16).eval(true, [!0; 4]), 0);
    assert_eq!(
        SimdLane::ByteShuffle.eval(false, [3, 4, 0x8080808080808008, 0]),
        4
    );
}
#[test]
fn masked_access_only_touches_active_bytes() {
    use Location::*;
    for (mode, opcode) in [(0xc9, 0x6f), (0x49, 0x6f), (0x49, 0x7f)] {
        let mut pc = 0;
        let instructions = [
            &[0xc4, 0xc1, 0xfb, 0x92, 0xca][..],
            &[0x62, 0xf1, 0x7f, mode, opcode, 1],
            &[0xc3],
        ]
        .into_iter()
        .map(|bytes| {
            let rva = pc;
            let instruction = x64::decode_typed(bytes, rva).unwrap();
            pc += u32::from(instruction.len);
            cfg::Located { rva, instruction }
        })
        .collect();
        let g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: 0,
                end_rva: pc,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            exception: None,
            issues: vec![],
            unvisited: vec![],
            blocks: vec![cfg::Block {
                begin_rva: 0,
                end_rva: pc,
                instructions,
                edges: vec![],
            }],
        };
        let f = lift_independent(&g).unwrap();
        f.verify().unwrap();
        let lane = Vector { reg: 0, lane: 0 };
        let run = |mask, mem: &Snapshot| {
            f.run_with_memory(
                &BTreeMap::from([(Rcx, 4096), (R10, mask), (lane, !0)]),
                mem,
                1000,
            )
        };
        run(0, &Snapshot::default()).unwrap();
        let mut mem = Snapshot::default();
        mem.insert_writable(4096, &[42]).unwrap();
        let out = run(1, &mem).unwrap();
        if opcode == 0x6f {
            assert_eq!(
                out.outputs[&lane].concrete(Type::I64),
                Some(if mode == 0xc9 { 42 } else { !255 | 42 })
            );
        }
        assert!(run(3, &mem).is_err());
    }
}
#[test]
fn evex_reserved_and_round_trip() {
    for (reg, lane) in [(31, 7), (16, 1), (0, 6)] {
        let loc = Location::Vector { reg, lane };
        assert_eq!(loc.to_string().parse::<Location>().unwrap(), loc);
    }
    let mut b = [0x62, 0xd1, 0x7f, 0xc9, 0x6f, 0x6a, 3];
    let i = x64::decode_typed(&b, 0).unwrap();
    assert_eq!(x64::encode::selected(&i).unwrap().bytes, b);
    for bad in [0xc8, 0xd9, 0xe9] {
        b[3] = bad;
        assert!(x64::decode_typed(&b, 0).is_err());
    }
}

fn packed_graph(bytes: &[u8], slots: bool) -> cfg::Graph {
    let mut pc = 0;
    let instructions = [bytes, &[0xc3]]
        .into_iter()
        .map(|bytes| {
            let rva = pc;
            let instruction = if slots {
                x64::decode_slot(bytes, rva)
            } else {
                x64::decode_typed(bytes, rva)
            }
            .unwrap();
            assert_eq!(x64::encode::selected(&instruction).unwrap().bytes, bytes);
            pc += u32::from(instruction.len);
            cfg::Located { rva, instruction }
        })
        .collect();
    cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: pc,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: vec![cfg::Block {
            begin_rva: 0,
            end_rva: pc,
            instructions,
            edges: vec![],
        }],
    }
}

fn packed_program(bytes: &[u8]) -> crate::Function {
    let f = lift_independent(&packed_graph(bytes, false)).unwrap();
    f.verify().unwrap();
    f
}

fn packed(bytes: &[u8], mask: u128, src: u128) -> u128 {
    let f = packed_program(bytes);
    let mut regs = BTreeMap::new();
    for (reg, val) in [(0, mask), (1, src)] {
        for lane in [0, 1] {
            regs.insert(Location::Vector { reg, lane }, (val >> (64 * lane)) as u64);
        }
    }
    let mut memory = Snapshot::default();
    // Deliberately map just one dword for INSERTPS and scalar broadcast loads.
    regs.insert(Location::Rcx, 4096);
    memory
        .insert_writable(4096, &(src as u32).to_le_bytes())
        .unwrap();
    let out = f.run_with_memory(&regs, &memory, 1000).unwrap();
    let read = |lane| {
        u128::from(
            out.outputs[&Location::Vector { reg: 0, lane }]
                .concrete(Type::I64)
                .unwrap(),
        )
    };
    read(0) | (read(1) << 64)
}

#[test]
fn vex_scalar_compare_and_extraction_read_xmm_without_writing_it() {
    use Location::*;
    for (pp, lhs, rhs, flags) in [
        (0xf8, 0x3f800000, 0x40000000, [1, 0, 0]),
        (0xf8, 0x7fc01234, 0x40000000, [1, 1, 1]),
        (0xf9, 0x3ff0000000000000, 0x3ff0000000000000, [0, 0, 1]),
        (0xf9, 0x4000000000000000, 0x3ff0000000000000, [0, 0, 0]),
    ] {
        let regs = BTreeMap::from([
            (Vector { reg: 0, lane: 0 }, lhs),
            (Vector { reg: 1, lane: 0 }, rhs),
        ]);
        for opcode in [0x2e, 0x2f] {
            let out = packed_program(&[0xc5, pp, opcode, 0xc1])
                .run(&regs, 1000)
                .unwrap();
            let flag = |loc| out.outputs[&loc].concrete(Type::I1).unwrap();
            assert_eq!([flag(Cf), flag(Pf), flag(Zf)], flags);
            assert_eq!([flag(Of), flag(Af), flag(Sf)], [0; 3]);
            assert!(!out.outputs.keys().any(|loc| matches!(loc, Vector { .. })));
        }
    }
    let regs = BTreeMap::from([(Vector { reg: 0, lane: 1 }, 0xfedcba98_76543210)]);
    for (control, want) in [(0xf9, 0xfedcba98_76543210), (0x79, 0xfedcba98)] {
        let out = packed_program(&[0xc4, 0xc3, control, 0x16, 0xc0, 0xff])
            .run(&regs, 1000)
            .unwrap();
        assert_eq!(out.outputs[&R8].concrete(Type::I64), Some(want));
        assert!(!out.outputs.keys().any(|loc| matches!(loc, Vector { .. })));
    }
    for bad in [
        &[0xc5, 0xfc, 0x2e, 0xc1][..],
        &[0xc5, 0xf0, 0x2e, 0xc1],
        &[0xc4, 0xe3, 0xfd, 0x16, 0xc1, 0],
        &[0xc4, 0xe3, 0x71, 0x16, 0xc1, 0],
    ] {
        assert!(x64::decode_typed(bad, 0).is_err(), "{bad:x?}");
    }
}

#[test]
fn vex_scalar_math_merges_first_input_and_clears_upper_register() {
    use Location::*;
    let input = 0x1122334455667788_ffeeddcc40c00000;
    let other = 0x40000000;
    for (op, expected) in [
        (0x59, 0x41400000),
        (0x5c, 0x40800000),
        (0x5e, 0x40400000),
        (0x5f, 0x40c00000),
    ] {
        let bytes = [0xc5, 0xf2, op, 0xc0]; // xmm0,xmm1,xmm0
        assert_eq!(
            packed(&bytes, other, input),
            (input & !0xffffffff) | expected
        );
    }
    let regs = BTreeMap::from([
        (Rcx, 4096),
        (Vector { reg: 1, lane: 0 }, 0xffff_ffff_40800000),
        (Vector { reg: 1, lane: 1 }, !0),
        (Vector { reg: 0, lane: 7 }, !0),
    ]);
    let mut mem = Snapshot::default();
    mem.insert_writable(4096, &2f32.to_le_bytes()).unwrap();
    for (bytes, expected) in [
        ([0xc5, 0xfa, 0x10, 0x01], 0x40000000),
        ([0xc5, 0xf2, 0x59, 0x01], 0xffffffff_41000000),
    ] {
        let result = packed_program(&bytes)
            .run_with_memory(&regs, &mem, 1000)
            .unwrap();
        let read = |lane| result.outputs[&Vector { reg: 0, lane }].concrete(Type::I64);
        assert_eq!(read(0), Some(expected));
        assert_eq!(read(1), Some(if bytes[2] == 0x10 { 0 } else { !0 }));
        assert_eq!(read(7), Some(0));
    }
    let store = packed_program(&[0xc5, 0xfa, 0x11, 0x09])
        .run_with_memory(&regs, &mem, 1000)
        .unwrap();
    assert_eq!(store.written.len(), 4);
    assert!(x64::decode_typed(&[0xc5, 0xf6, 0x59, 0xc0], 0).is_err());
}

#[test]
fn vex_sign_tests_and_blends_read_all_lanes_before_writing() {
    use Location::*;
    let mut regs = BTreeMap::new();
    for lane in 0..4 {
        regs.insert(
            Vector { reg: 0, lane },
            if lane == 3 { 0x80000000_00000000 } else { 1 },
        );
        regs.insert(
            Vector { reg: 1, lane },
            if lane == 3 { 0x80000000_00000001 } else { 1 },
        );
        regs.insert(Vector { reg: 2, lane }, 0x01234567_89abcdef);
    }
    let test = packed_program(&[0xc4, 0xe2, 0x7d, 0x0e, 0xc1]);
    let flags = |regs: &BTreeMap<Location, u64>| {
        let out = test.run(regs, 1000).unwrap();
        assert!(!out.outputs.keys().any(|r| matches!(r, Vector { .. })));
        [Zf, Cf, Of, Sf, Af, Pf].map(|f| out.outputs[&f].concrete(Type::I1).unwrap())
    };
    assert_eq!(flags(&regs), [0, 1, 0, 0, 0, 0]);
    let moved = packed_program(&[0xc5, 0xfc, 0x50, 0xc1])
        .run(&regs, 1000)
        .unwrap();
    assert_eq!(moved.outputs[&Rax].concrete(Type::I64), Some(0x80));
    // Use the original destination as the mask, including its top sign bit.
    let blend = packed_program(&[0xc4, 0xe3, 0x75, 0x4a, 0xc2, 0])
        .run(&regs, 1000)
        .unwrap();
    let lane = |lane| blend.outputs[&Vector { reg: 0, lane }].concrete(Type::I64);
    assert_eq!(lane(0), Some(1));
    assert_eq!(lane(3), Some(0x01234567_00000001));
    assert_eq!(lane(4), Some(0));
    regs.insert(Vector { reg: 0, lane: 3 }, 1);
    assert_eq!(flags(&regs), [1, 0, 0, 0, 0, 0]);
    regs.insert(Vector { reg: 1, lane: 3 }, 1);
    assert_eq!(flags(&regs), [1, 1, 0, 0, 0, 0]);
    // W=1 selects packed doubles. The decoder can now distinguish this
    // form, but the single-precision lifter must still reject it.
    let doubles = &[0xc4, 0xe2, 0xf1, 0xaa, 0xc2];
    assert_eq!(
        x64::decode_typed(doubles, 0).unwrap().mnemonic,
        "vfmsub213pd"
    );
    assert!(lift_independent(&packed_graph(doubles, false)).is_err());
    for bad in [
        &[0xc4, 0xe3, 0x75, 0x4a, 0xc2, 0x1][..], // unsupported low control bits
        &[0xc4, 0xe2, 0x75, 0x0e, 0xc1],          // reserved vvvv
        &[0xc5, 0xfc, 0x50, 0x01],                // register-only source
        &[0xc5, 0xf8, 0xc2, 0xc1, 0x08],          // unmodeled predicate
        &[0xc4, 0xe2, 0xf0, 0xaa, 0xc2],          // missing mandatory 66 prefix
    ] {
        assert!(x64::decode_typed(bad, 0).is_err(), "{bad:x?}");
    }
}

#[test]
fn vex_lane_math_predicates_conversions_and_shift_endpoints() {
    let a = 0x40000000_80000000_7fc12345_3f800000;
    let b = 0x3f800000_00000000_00000000_40000000;
    for (predicate, expected) in [
        (1, 0x00000000_00000000_00000000_ffffffff),
        (2, 0x00000000_ffffffff_00000000_ffffffff),
        (6, 0xffffffff_00000000_ffffffff_00000000),
    ] {
        assert_eq!(packed(&[0xc5, 0xf8, 0xc2, 0xc1, predicate], a, b), expected);
    }
    let signed = 0xffffffff_00000002_80000000_7fffffff;
    assert_eq!(
        packed(&[0xc5, 0xf9, 0x72, 0xe1, 32], 0, signed),
        0xffffffff_00000000_ffffffff_00000000
    );
    assert_eq!(packed(&[0xc5, 0xf9, 0x72, 0xf1, 255], 0, signed), 0);
    assert_eq!(
        packed(&[0xc5, 0xf8, 0x5b, 0xc1], 0, signed),
        0xbf800000_40000000_cf000000_4f000000
    );
    let numbers = 0xbfc00000_3fc00000_7fc12345_7f800000;
    assert_eq!(
        packed(&[0xc5, 0xfa, 0x5b, 0xc1], 0, numbers),
        0xffffffff_00000001_80000000_80000000
    );
    assert_eq!(
        packed(&[0xc4, 0xe3, 0x79, 8, 0xc1, 9], 0, numbers),
        0xc0000000_3f800000_7fc12345_7f800000
    );
    assert_eq!(
        packed(&[0xc4, 0xe2, 0x79, 0x58, 0x01], 0, 0xa55a55aa),
        0xa55a55aa_a55a55aa_a55a55aa_a55a55aa
    );
    packed_program(&[0xc5, 0x7c, 0x29, 0xf8]);
    packed_program(&[0xc4, 0xc1, 0x7c, 0x28, 0xc7]);
}

#[test]
fn fused_subtraction_negates_arithmetic_without_flipping_nan_payloads() {
    use Location::Vector;
    let mut regs = BTreeMap::new();
    for (reg, bits) in [(0, 0x40000000), (1, 0x40400000), (2, 0x40a00000)] {
        regs.insert(Vector { reg, lane: 0 }, bits);
        regs.insert(Vector { reg, lane: 1 }, 0x7fc12345);
    }
    for (op, expected) in [
        (0xaa, 0x3f800000),
        (0xba, 0x41500000),
        (0xac, 0xbf800000),
        (0xbc, 0xc1500000),
    ] {
        let out = packed_program(&[0xc4, 0xe2, 0x71, op, 0xc2])
            .run(&regs, 1000)
            .unwrap();
        let read = |lane| {
            out.outputs[&Vector { reg: 0, lane }]
                .concrete(Type::I64)
                .map(|v| v as u32)
        };
        assert_eq!(read(0), Some(expected));
        assert_eq!(read(1), Some(0x7fc12345));
    }
}

#[test]
fn evex_half_max_selects_second_on_nan_and_ties() {
    let bytes = [0x62, 0xf5, 0x7c, 0x08, 0x5f, 0xc1];
    let a = 0xbc00_8001_0002_3c00_3c00_7e00_0000_c000;
    let b = 0xc000_8002_0001_bc00_7c01_bc00_8000_bc00;
    assert_eq!(
        packed(&bytes, a, b),
        0xbc00_8001_0002_3c00_7c01_bc00_8000_bc00
    );
    packed_program(&[0x62, 0x95, 0x7c, 0x48, 0x5f, 0x44, 0x6e, 0xfb]);
}

#[test]
fn packed_fma_orders_nan_precedence_and_rounding() {
    use Location::Vector;
    let mut regs = BTreeMap::new();
    for (reg, value, rounding) in [
        (0, 0x7f800001_40000000, 0x3f800001),
        (1, 0x7fc00002_40400000, 0xbf800000),
        (2, 0x7fc00003_40a00000, 0x3f7ffffe),
    ] {
        regs.insert(Vector { reg, lane: 0 }, value);
        regs.insert(Vector { reg, lane: 1 }, rounding);
    }
    for (op, expected) in [
        (0x98, 0x7fc00001_41500000), // 2*5+3
        (0xa8, 0x7fc00002_41300000), // 3*2+5
        (0xb8, 0x7fc00002_41880000), // 3*5+2
    ] {
        for bytes in [
            &[0xc4, 0xe2, 0x71, op, 0xc2][..],
            &[0x62, 0xf2, 0x75, 0x08, op, 0xc2],
        ] {
            let out = packed_program(bytes).run(&regs, 1000).unwrap();
            let read = |lane| out.outputs[&Vector { reg: 0, lane }].concrete(Type::I64);
            assert_eq!(read(0), Some(expected));
            if op == 0x98 {
                // A separate multiply and add would round this to zero.
                assert_eq!(read(1), Some(0xa8800000));
            }
            assert_eq!(read(7), Some(0));
        }
    }
}

#[test]
fn scalar_broadcast_uses_one_dword_for_all_lanes() {
    for bytes in [
        &[0xc4, 0xe2, 0x79, 0x18, 0x01][..],
        &[0x62, 0xf2, 0x7d, 0x08, 0x18, 0x01],
    ] {
        assert_eq!(
            packed(bytes, 0, 0x40400000),
            0x40400000_40400000_40400000_40400000
        );
    }
    let fma = [0x62, 0xf2, 0x75, 0x18, 0xb8, 0x01];
    let src = 0x40000000_40000000_40000000_40400000;
    assert_eq!(packed(&fma, 0, src), 0x40c00000_40c00000_40c00000_41100000);
    packed_program(&[0x62, 0xf2, 0x75, 0x58, 0x98, 0x53, 0xf1]);
    assert_eq!(packed(&[0xc5, 0xf8, 0x57, 0xc0], !0, 0), 0);
    for bad in [
        &[0x62, 0xf5, 0x7c, 0x49, 0x5f, 0xc1][..],
        &[0x62, 0xf5, 0xfc, 0x48, 0x5f, 0xc1],
        &[0x62, 0xf5, 0x7c, 0x58, 0x5f, 0xc1],
        &[0x62, 0xf2, 0x75, 0x58, 0x98, 0xc2],
        &[0xc4, 0xe2, 0x71, 0x18, 0x01],
    ] {
        assert!(x64::decode_typed(bad, 0).is_err(), "{bad:x?}");
    }
}

#[test]
fn min_position_unsigned_ties_and_alias() {
    for i in 0..8 {
        let x = !0u128 ^ (0x8000u128 << (16 * i));
        let expected = 0x7fff | ((i as u128) << 16);
        assert_eq!(packed(&[0x66, 0x0f, 0x38, 0x41, 0xc0], x, 0), expected);
    }
    let ties = 0x0001_ffff_0001_ffff_ffff_ffff_ffff_ffff;
    assert_eq!(packed(&[0x66, 0x0f, 0x38, 0x41, 0xc1], !0, ties), 0x50001);
}

#[test]
fn align_bytes_uses_both_sources_and_zero_fills() {
    let dst = 0x01020304_05060708_090a0b0c_0d0e0f10u128;
    let src = !dst;
    let bytes = [src.to_le_bytes(), dst.to_le_bytes(), [0; 16]].concat();
    for count in 0..=255u8 {
        let start = usize::from(count.min(32));
        let expected = u128::from_le_bytes(bytes[start..start + 16].try_into().unwrap());
        assert_eq!(
            packed(&[0x66, 0x0f, 0x3a, 0x0f, 0xc1, count], dst, src),
            expected
        );
    }
}

#[test]
fn ptest_reduces_both_halves_and_clears_other_arithmetic_flags() {
    use Location::*;
    let f = packed_program(&[0x66, 0x0f, 0x38, 0x17, 0xc1]);
    for rhs in [0u128, 1, 1 << 127, (1 << 127) | 1] {
        let regs = BTreeMap::from([
            (Vector { reg: 0, lane: 0 }, 1),
            (Vector { reg: 0, lane: 1 }, 0),
            (Vector { reg: 1, lane: 0 }, rhs as u64),
            (Vector { reg: 1, lane: 1 }, (rhs >> 64) as u64),
        ]);
        let out = f
            .run_with_memory(&regs, &Snapshot::default(), 1000)
            .unwrap();
        let flag = |loc| out.outputs[&loc].concrete(Type::I1).unwrap();
        assert_eq!(flag(Zf), u64::from(rhs & 1 == 0));
        assert_eq!(flag(Cf), u64::from(rhs & !1 == 0));
        for loc in [Af, Of, Pf, Sf] {
            assert_eq!(flag(loc), 0);
        }
    }
}

#[test]
fn sse41_mask_alias_insert_and_saturation() {
    let x = 0x80000001_7fffffff_ffffffff_00000000;
    let y = 0x01234567_89abcdef_00000001_0000ffff;
    assert_eq!(
        packed(&[0x66, 0x0f, 0x38, 0x14, 0xc1], x, y),
        0x01234567_7fffffff_00000001_00000000
    );
    assert_eq!(
        packed(&[0x66, 0x0f, 0x3a, 0x21, 0xc1, 0xd4], x, y),
        0x80000001_00000000_01234567_00000000
    );
    assert_eq!(
        packed(&[0x66, 0x0f, 0x38, 0x2b, 0xc1], x, y),
        0xffff0000_0001ffff_0000ffff_00000000
    );
}

#[test]
fn roundps_modes_negative_zero_and_nan() {
    let src = 0x7f800001_be800000_c0200000_40200000;
    for (mode, want) in [
        (0, 0x7fc00001_80000000_c0000000_40000000),
        (1, 0x7fc00001_bf800000_c0400000_40000000),
        (2, 0x7fc00001_80000000_c0000000_40400000),
        (11, 0x7fc00001_80000000_c0000000_40000000),
        (7, 0x7fc00001_80000000_c0000000_40000000),
    ] {
        assert_eq!(packed(&[0x66, 0x0f, 0x3a, 0x08, 0xc1, mode], !0, src), want);
    }
}

#[test]
fn insertps_register_and_memory_selectors() {
    let original = 0x00000004_00000003_00000002_00000001u128;
    let source = 0x00000008_00000007_00000006_00000005u128;
    for control in 0..=255u8 {
        for modrm in [0xc1, 0x01] {
            let mut expected = [1u32, 2, 3, 4];
            let selector = if modrm == 0x01 { 0 } else { control >> 6 };
            expected[usize::from((control >> 4) & 3)] = 5 + u32::from(selector);
            let mut want = 0;
            for (i, x) in expected.into_iter().enumerate() {
                if control & (1 << i) == 0 {
                    want |= u128::from(x) << (32 * i);
                }
            }
            assert_eq!(
                packed(&[0x66, 0x0f, 0x3a, 0x21, modrm, control], original, source),
                want
            );
        }
    }
}

#[test]
fn pextrw_memory_writes_only_selected_word() {
    let src = 0xcdef_ab89_4567_0123_fedc_ba98_7654_3210u128;
    let mut regs = BTreeMap::from([(Location::Rbx, 4096), (Location::Rcx, 3)]);
    for lane in [0, 1] {
        regs.insert(
            Location::Vector { reg: 11, lane },
            (src >> (64 * lane)) as u64,
        );
    }
    let mut memory = Snapshot::default();
    memory.insert_writable(4099, &[0; 2]).unwrap();
    for index in 0..=255u8 {
        let f = packed_program(&[0x66, 0x44, 0x0f, 0x3a, 0x15, 0x1c, 0x0b, index]);
        let out = f.run_with_memory(&regs, &memory, 1000).unwrap();
        let word = (src >> (16 * (index & 7))) as u16;
        assert_eq!(out.stores, 1);
        assert_eq!(out.written.len(), 2);
        for (i, byte) in word.to_le_bytes().into_iter().enumerate() {
            assert_eq!(
                out.written[&(4099 + i as u64)].concrete(Type::I8),
                Some(u64::from(byte))
            );
        }
    }
}

#[test]
fn evex_register_broadcast_preserves_gpr_width_and_clears_upper_lanes() {
    let input = 0xfedc_ba98_7654_3210u64;
    let regs = BTreeMap::from([
        (Location::Rdx, input),
        (Location::R10, input),
        (Location::R9, input),
    ]);
    let dwords = 0x7654_3210_7654_3210u64;
    for (bytes, reg, active, expected) in [
        ([0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xd2], 2, 8, dwords),
        ([0x62, 0x42, 0xfd, 0x28, 0x7c, 0xca], 25, 4, input),
        ([0x62, 0xc2, 0x7d, 0x08, 0x7c, 0xc1], 16, 2, dwords),
    ] {
        let out = packed_program(&bytes).run(&regs, 1000).unwrap();
        for lane in 0..8 {
            let value = out.outputs[&Location::Vector { reg, lane }].concrete(Type::I64);
            assert_eq!(value, Some(if lane < active { expected } else { 0 }));
        }
    }
    // Opcode 7C accepts only an integer register and a reserved vvvv.
    for (index, invalid) in [(5, 0x12), (2, 0x75), (3, 0x40), (3, 0x49)] {
        let mut bytes = [0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xd2];
        bytes[index] = invalid;
        assert!(x64::decode_typed(&bytes, 0).is_err());
    }
}

#[test]
fn vcvtdq2pd_snapshots_aliases_and_reads_only_half_the_output_width() {
    let input = [i32::MIN, i32::MAX, -1, 17];
    let raw = input.map(i32::to_le_bytes).concat();
    let loc = |lane| Location::Vector { reg: 0, lane };
    let regs = BTreeMap::from([
        (Location::Rcx, 0x1001),
        (loc(0), u64::from_le_bytes(raw[..8].try_into().unwrap())),
        (loc(1), u64::from_le_bytes(raw[8..].try_into().unwrap())),
    ]);
    for (prefix, count) in [(0xfa, 2usize), (0xfe, 4)] {
        for modrm in [0x01, 0xc0] {
            let f = packed_program(&[0xc5, prefix, 0xe6, modrm]);
            let mut memory = Snapshot::default();
            if modrm == 0x01 {
                memory.insert_writable(0x1001, &raw[..count * 4]).unwrap();
                let mut short = Snapshot::default();
                short
                    .insert_writable(0x1001, &raw[..count * 4 - 1])
                    .unwrap();
                assert!(f.run_with_memory(&regs, &short, 1000).is_err());
            }
            let out = f.run_with_memory(&regs, &memory, 1000).unwrap();
            for lane in 0..8 {
                let want = input[..count]
                    .get(lane)
                    .map_or(0, |&v| f64::from(v).to_bits());
                assert_eq!(
                    out.outputs[&loc(lane as u8)].concrete(Type::I64),
                    Some(want)
                );
            }
        }
    }
    assert!(x64::decode_typed(&[0xc5, 0xf6, 0xe6, 0xc0], 0).is_err());
}

#[test]
fn wide_streams_are_unmasked_aligned_full_width_slots_only() {
    use Location::*;
    for (bytes, size) in [
        (&[0xc5, 0xf8, 0x2b, 0x01][..], 16usize),
        (&[0xc5, 0xfc, 0x2b, 0x01], 32),
        (&[0xc5, 0xfd, 0xe7, 0x01], 32),
        (&[0x62, 0xf1, 0x7c, 0x48, 0x2b, 0x01], 64),
        (&[0x62, 0xf1, 0x7d, 0x48, 0xe7, 0x01], 64),
    ] {
        assert!(x64::decode_typed(bytes, 0).is_err());
        let graph = packed_graph(bytes, true);
        assert!(lift_independent(&graph).is_err());
        let f = crate::lift_slot_effects(&graph).unwrap();
        f.verify().unwrap();
        let run = |address, span| {
            let mut mem = Snapshot::default();
            mem.insert_writable(address, &vec![0; span]).unwrap();
            let mut regs = BTreeMap::from([(Rcx, address)]);
            for lane in 0..8 {
                regs.insert(Vector { reg: 0, lane }, u64::from(lane) + 10);
            }
            f.run_with_memory(&regs, &mem, 1000)
        };
        let out = run(0x1000, size).unwrap();
        assert_eq!(out.written.len(), size);
        for i in 0..size / 8 {
            assert_eq!(
                out.written[&(0x1000 + i as u64 * 8)].concrete(Type::I8),
                Some(i as u64 + 10)
            );
        }
        assert!(run(0x1000, size - 1).is_err());
        assert!(run(0x1000 + (size / 2) as u64, size).is_err());
    }
    for invalid in [
        &[0xc5, 0xfc, 0x2b, 0xc1][..],
        &[0xc5, 0xf4, 0x2b, 0x01],
        &[0x62, 0xf1, 0x7c, 0x48, 0x2b, 0xc1],
        &[0x62, 0xf1, 0x7c, 0x49, 0x2b, 0x01],
        &[0x62, 0xf1, 0x74, 0x48, 0x2b, 0x01],
        &[0x62, 0xf1, 0x7c, 0x58, 0x10, 0x01],
        &[0x62, 0xf1, 0x7c, 0x49, 0x10, 0x01],
    ] {
        assert!(x64::decode_slot(invalid, 0).is_err());
    }
}

#[test]
fn wide_float_moves_use_full_tuples_and_max_keeps_rhs_bits() {
    use Location::*;
    // An EVEX disp8 of -1 addresses the preceding 64-byte vector.
    for op in [0x10, 0x11, 0x28, 0x29] {
        let f = packed_program(&[0x62, 0xf1, 0x7c, 0x48, op, 0x41, 0xff]);
        let run = |address| {
            let mut mem = Snapshot::default();
            mem.insert_writable(address, &[42; 64]).unwrap();
            let mut regs = BTreeMap::from([(Rcx, address + 64)]);
            for lane in 0..8 {
                regs.insert(Vector { reg: 0, lane }, 7);
            }
            f.run_with_memory(&regs, &mem, 1000)
        };
        let out = run(0x1000).unwrap();
        if op & 1 == 0 {
            assert_eq!(
                out.outputs[&Vector { reg: 0, lane: 7 }].concrete(Type::I64),
                Some(u64::from_le_bytes([42; 8]))
            );
        } else {
            assert_eq!(out.written.len(), 64);
        }
        assert_eq!(run(0x1001).is_ok(), op == 0x10 || op == 0x11);
    }
    for (bytes, active) in [
        (&[0xc5, 0xfc, 0x5f, 0xc1][..], 4),
        (&[0x62, 0xf1, 0x7c, 0x48, 0x5f, 0xc1], 8),
    ] {
        let mut regs = BTreeMap::new();
        for lane in 0..8 {
            regs.insert(Vector { reg: 0, lane }, 0x40800000_00000000);
            regs.insert(Vector { reg: 1, lane }, 0x7fc01234_80000000);
        }
        let out = packed_program(bytes).run(&regs, 1000).unwrap();
        for lane in 0..8 {
            let got = out.outputs[&Vector { reg: 0, lane }].concrete(Type::I64);
            assert_eq!(
                got,
                Some(if lane < active {
                    0x7fc01234_80000000
                } else {
                    0
                })
            );
        }
    }
}

#[test]
fn widening_keeps_signedness_and_reads_only_the_source_tuple() {
    let input = [0x8000_0000u32, 1, 0xffff_ffff, 3, 0x8123_4567, 5, 6, 7];
    let bytes = input.map(u32::to_le_bytes).concat();
    let reg = |lane| Location::Vector { reg: 0, lane };
    for opcode in [0x25, 0x35] {
        for (mut prefix, n) in [
            (vec![0xc4, 0xe2, 0x79], 2),
            (vec![0xc4, 0xe2, 0x7d], 4),
            (vec![0x62, 0xf2, 0x7d, 0x48], 8),
        ] {
            prefix.extend([opcode, 0x01]);
            let f = packed_program(&prefix);
            let mut memory = Snapshot::default();
            let registers = BTreeMap::from([(Location::Rcx, 4096)]);
            memory.insert_writable(4096, &bytes[..4 * n]).unwrap();
            let out = f.run_with_memory(&registers, &memory, 1000).unwrap();
            for lane in 0..8 {
                let want = input[..n].get(lane).map_or(0, |&x| {
                    if opcode == 0x25 {
                        x as i32 as u64
                    } else {
                        u64::from(x)
                    }
                });
                assert_eq!(
                    out.outputs[&reg(lane as u8)].concrete(Type::I64),
                    Some(want)
                );
            }
            let mut short = Snapshot::default();
            short.insert_writable(4096, &bytes[..4 * n - 1]).unwrap();
            assert!(f.run_with_memory(&registers, &short, 1000).is_err());
        }
    }
    assert!(x64::decode_typed(&[0x62, 0xf2, 0x75, 0x48, 0x25, 0x01], 0).is_err());
}

#[test]
fn packed_index_arithmetic_respects_each_lane_and_shift_limit() {
    let a = 0x02030405_ffffffff_ffffffff_80000000;
    let b = 0x0708090a_00000002_ffffffff_00000003;
    assert_eq!(
        packed(&[0xc5, 0xf9, 0xf4, 0xc1], a, b),
        0x00000001_fffffffe_00000001_80000000
    );
    assert_eq!(packed(&[0xc5, 0xf9, 0x73, 0xd1, 64], 0, b), 0);
    assert_eq!(
        packed(
            &[0x62, 0xf1, 0x7d, 0x08, 0x71, 0xf1, 15],
            0,
            0x1010_0001_ffff_8000
        ),
        0x8000_8000_0000
    );
    assert_eq!(
        packed(&[0x62, 0xf1, 0x7d, 0x08, 0x72, 0xf1, 6], 0, 0xff00_0001),
        0xc000_0040
    );
    assert_eq!(packed(&[0x62, 0xf1, 0x7d, 0x08, 0xeb, 0xc1], a, b), a | b);
    assert_eq!(packed(&[0x62, 0xf1, 0x7d, 0x08, 0xef, 0xc1], a, b), a ^ b);
    assert_eq!(
        packed(&[0x62, 0xf1, 0xfd, 0x08, 0xd4, 0xc1], u64::MAX.into(), 1),
        0
    );
    assert_eq!(
        packed(&[0x62, 0xf2, 0xfd, 0x08, 0x40, 0xc1], u64::MAX.into(), 2),
        u128::from(u64::MAX - 1)
    );
    assert_eq!(
        packed(&[0x62, 0xf1, 0x7d, 0x18, 0xfe, 0x01], 0, 3),
        0x00000003_00000003_00000003_00000003
    );
    assert_eq!(
        packed(&[0x62, 0xf2, 0xfd, 0x08, 0x59, 0xc1], 0, 3),
        0x00000000_00000003_00000000_00000003
    );
    assert!(x64::decode_typed(&[0x62, 0xf1, 0x7d, 0x18, 0xfe, 0xc1], 0).is_err());
}

#[test]
fn mask_xnor_clears_high_bits_and_half_moves_touch_two_bytes() {
    use Location::*;
    for (prefix, expected) in [(0xfc, 0xffff), (0xf4, 0xedcb)] {
        let f = packed_program(&[0xc5, prefix, 0x46, 0xc8]);
        let out = f
            .run_with_memory(
                &BTreeMap::from([(Mask(0), 0), (Mask(1), 0xffff1234)]),
                &Snapshot::default(),
                1000,
            )
            .unwrap();
        assert_eq!(out.outputs[&Mask(1)].concrete(Type::I64), Some(expected));
    }
    let mut memory = Snapshot::default();
    memory.insert_writable(4096, &[0x34, 0x12]).unwrap();
    let loc = |lane| Vector { reg: 0, lane };
    let regs = BTreeMap::from([(Rcx, 4096), (loc(0), !0)]);
    let load = packed_program(&[0x62, 0xf5, 0x7e, 0x08, 0x10, 0x01]);
    let out = load.run_with_memory(&regs, &memory, 1000).unwrap();
    for lane in 0..8 {
        assert_eq!(
            out.outputs[&loc(lane)].concrete(Type::I64),
            Some(if lane == 0 { 0x1234 } else { 0 })
        );
    }
    let store = packed_program(&[0x62, 0xf5, 0x7e, 0x08, 0x11, 0x01]);
    let out = store.run_with_memory(&regs, &memory, 1000).unwrap();
    assert_eq!(out.written.len(), 2);
    for byte in out.written.values() {
        assert_eq!(byte.concrete(Type::I8), Some(255));
    }
    for r in [0x09, 0x28, 0x48] {
        assert!(x64::decode_typed(&[0x62, 0xf5, 0x7e, r, 0x11, 0x01], 0).is_err());
    }
    assert!(x64::decode_typed(&[0xc5, 0xbc, 0x46, 0xc8], 0).is_err());
}

#[test]
fn vex_packed_equality_aliases_and_exact_memory_width() {
    use Location::*;
    for (pp, len) in [(0xf9, 16), (0xfd, 32)] {
        for (op, stride) in [(0x74, 1), (0x75, 2)] {
            let lhs: [u8; 32] = std::array::from_fn(|n| (n * 7) as u8);
            let mut rhs = lhs;
            let mut expected = [0u8; 64];
            for start in (0..len).step_by(stride) {
                if start / stride % 3 == 0 || start + stride == len {
                    expected[start..start + stride].fill(255);
                } else {
                    rhs[start + (start / stride % stride)] ^= 1;
                }
            }
            let mut regs = BTreeMap::from([(Rcx, 4097)]);
            for (reg, data) in [(0, lhs), (1, rhs)] {
                for lane in 0..8 {
                    let word = data
                        .chunks_exact(8)
                        .nth(lane)
                        .map_or(!0, |b| u64::from_le_bytes(b.try_into().unwrap()));
                    regs.insert(
                        Vector {
                            reg,
                            lane: lane as u8,
                        },
                        word,
                    );
                }
            }
            // Alias either operand, or use a deliberately unaligned memory source.
            for (modrm, dst) in [(0xc1, 0), (0xc9, 1), (0x09, 1)] {
                let f = packed_program(&[0xc5, pp, op, modrm]);
                let run = |n| {
                    let mut mem = Snapshot::default();
                    mem.insert_writable(4097, &rhs[..n]).unwrap();
                    f.run_with_memory(&regs, &mem, 2000)
                };
                if modrm == 0x09 {
                    assert!(run(len - 1).is_err());
                }
                let out = run(len).unwrap();
                for (lane, word) in expected.chunks_exact(8).enumerate() {
                    let key = Vector {
                        reg: dst,
                        lane: lane as u8,
                    };
                    assert_eq!(
                        out.outputs[&key].concrete(Type::I64),
                        Some(u64::from_le_bytes(word.try_into().unwrap()))
                    );
                }
            }
        }
    }
    packed_program(&[0xc4, 0x41, 0x35, 0x74, 0xc2]); // ymm8,ymm9,ymm10
}

#[test]
fn vex_packed_byte_mask_orders_bits_and_zero_extends() {
    use Location::*;
    for (pp, expected) in [(0xf9, 0x0180), (0xfd, 0x8042_0180)] {
        let mut regs = BTreeMap::from([(Rax, !0)]);
        for (lane, word) in [
            0x807f7f7f7f7f7f7f,
            0x80,
            0x0080000000008000,
            0x8000000000000000,
        ]
        .into_iter()
        .enumerate()
        {
            regs.insert(
                Vector {
                    reg: 1,
                    lane: lane as u8,
                },
                word,
            );
        }
        let out = packed_program(&[0xc5, pp, 0xd7, 0xc1])
            .run(&regs, 1000)
            .unwrap();
        assert_eq!(out.outputs[&Rax].concrete(Type::I64), Some(expected));
        assert!(!out.outputs.keys().any(|loc| matches!(loc, Vector { .. })));
    }
    packed_program(&[0xc4, 0x41, 0x7d, 0xd7, 0xc0]); // r8d,ymm8
    for bad in [[0xc5, 0xf5, 0xd7, 0xc1], [0xc5, 0xfd, 0xd7, 0x01]] {
        assert!(x64::decode_typed(&bad, 0).is_err());
    }
}

#[test]
fn scalar_widening_reads_one_dword_and_merges_the_first_xmm() {
    use Location::*;
    let merge = 0xaabbccddeeff0011_8877665544332211u128;
    let high = merge & (!0u128 << 64);
    for (single, double) in [
        (0xc0200000, 0xc004000000000000), // -2.5
        (0x80000000, 0x8000000000000000), // negative zero
        (1, 0x36a0000000000000),          // smallest positive subnormal
        (0x7f800000, 0x7ff0000000000000),
    ] {
        let src = 0x1122334455667788_deadbeef00000000u128 | single;
        // Alias each source in turn. The old destination cannot supply
        // the merge lane when the second source is the destination.
        assert_eq!(packed(&[0xc5, 0xf2, 0x5a, 0xc0], src, merge), high | double);
        assert_eq!(packed(&[0xc5, 0xfa, 0x5a, 0xc1], merge, src), high | double);
    }
    let f = packed_program(&[0xc5, 0xf2, 0x5a, 0x01]); // xmm0,xmm1,[rcx]
    let mut regs = BTreeMap::from([(Rcx, 4096), (Vector { reg: 1, lane: 1 }, 0x12345678)]);
    for lane in 0..8 {
        regs.insert(Vector { reg: 0, lane }, !0);
    }
    let mut mem = Snapshot::default();
    mem.insert_writable(4096, &1.25f32.to_le_bytes()).unwrap();
    let out = f.run_with_memory(&regs, &mem, 1000).unwrap();
    let read = |lane| out.outputs[&Vector { reg: 0, lane }].concrete(Type::I64);
    assert_eq!(read(0), Some(1.25f64.to_bits()));
    assert_eq!(read(1), Some(0x12345678));
    for lane in 2..8 {
        assert_eq!(read(lane), Some(0));
    }
    regs.insert(Rcx, 4097);
    assert!(f.run_with_memory(&regs, &mem, 1000).is_err());
}

#[test]
fn qword_comparisons_extracts_and_sign_masks_preserve_lane_order() {
    use Location::*;
    let mut regs = BTreeMap::from([(Rax, !0)]);
    for lane in 0..4 {
        let value = [7, 1 << 63, 5, u64::MAX][usize::from(lane)];
        regs.insert(Vector { reg: 0, lane }, value);
        regs.insert(
            Vector { reg: 1, lane },
            if lane < 2 { value } else { value ^ (1 << 48) },
        );
    }
    for (q, want) in [(0xf9, 2), (0xfd, 10)] {
        let out = packed_program(&[0xc5, q, 0x50, 0xc0])
            .run(&regs, 1000)
            .unwrap();
        assert_eq!(out.outputs[&Rax].concrete(Type::I64), Some(want));
        assert!(!out.outputs.keys().any(|loc| matches!(loc, Vector { .. })));
    }
    for (bytes, expected) in [
        (&[0xc4, 0xe2, 0x75, 0x29, 0xc0][..], [!0, !0, 0, 0]),
        (&[0xc4, 0xe3, 0x7d, 0x39, 0xc0, 0xff], [5, !0, 0, 0]),
    ] {
        let out = packed_program(bytes).run(&regs, 1000).unwrap();
        for (lane, want) in expected.into_iter().enumerate() {
            let key = Vector {
                reg: 0,
                lane: lane as u8,
            };
            assert_eq!(out.outputs[&key].concrete(Type::I64), Some(want));
        }
    }
}

#[test]
fn packed_shuffles_select_independently_in_each_half() {
    use Location::Vector;
    let mut regs = BTreeMap::new();
    for reg in [0, 1] {
        for lane in 0..4 {
            let lo = u64::from(8 * reg + lane * 2);
            regs.insert(Vector { reg, lane }, lo | ((lo + 1) << 32));
        }
    }
    for imm in 0u8..=255 {
        // The destination aliases the second source.
        let out = packed_program(&[0xc5, 0xf4, 0xc6, 0xc0, imm])
            .run(&regs, 1000)
            .unwrap();
        for lane in 0..4 {
            let pair = (lane / 2) * 4;
            let base = u64::from(pair + if lane % 2 == 0 { 8 } else { 0 });
            let mask = imm >> ((lane % 2) * 4);
            let lo = base + u64::from(mask & 3);
            let hi = base + u64::from((mask >> 2) & 3);
            assert_eq!(
                out.outputs[&Vector { reg: 0, lane }].concrete(Type::I64),
                Some(lo | (hi << 32))
            );
        }
    }
    let a = 0x01234567_89abcdef_13579bdf_2468ace0;
    let b = 0x55555555_aaaaaaaa_ffffffff_12345678;
    assert_eq!(packed(&[0xc5, 0xf1, 0x55, 0xc0], a, b), !b & a);
}

#[test]
fn scalar_fma_rounds_once_and_preserves_the_original_destination() {
    use Location::Vector;
    // (1+2^-23)*(1-2^-23)-1 rounds to zero if the multiply is separate.
    let x = 0x3f800001;
    let y = 0x3f7ffffe;
    for (op, old, rhs) in [
        (0xa9, y, 0xbf800000),
        (0xb9, 0xbf800000, y),
        (0xab, y, 0x3f800000),
    ] {
        let regs = BTreeMap::from([
            (Vector { reg: 0, lane: 0 }, 0x11223344_00000000 | old),
            (Vector { reg: 0, lane: 1 }, 0xaabbccdd_eeff0011),
            (Vector { reg: 0, lane: 2 }, !0),
            (Vector { reg: 1, lane: 0 }, x),
            (Vector { reg: 2, lane: 0 }, rhs),
            (Location::Rcx, 4096),
        ]);
        let mut mem = Snapshot::default();
        mem.insert_writable(4096, &(rhs as u32).to_le_bytes())
            .unwrap();
        for rm in [0xc2, 0x01] {
            let f = packed_program(&[0xc4, 0xe2, 0x71, op, rm]);
            let out = f.run_with_memory(&regs, &mem, 1000).unwrap();
            let read = |lane| out.outputs[&Vector { reg: 0, lane }].concrete(Type::I64);
            assert_eq!(read(0), Some(0x11223344_a8800000));
            assert_eq!(read(1), Some(0xaabbccdd_eeff0011));
            for lane in 2..8 {
                assert_eq!(read(lane), Some(0));
            }
        }
    }
}
