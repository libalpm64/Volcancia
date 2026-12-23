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
