use super::*;
use crate::fixtures::unwind_code;
#[test]
fn guarded_leaf_keeps_only_recorded_shadow_accesses() {
    let mut pc = 0x1000u32;
    let mut block = |bytes: &[u8], edges: &[(EdgeKind, u32)]| {
        let b = crate::fixtures::local_block(pc, bytes, edges);
        pc = b.end_rva;
        b
    };
    let mut g = crate::fixtures::graph(
        0x1000,
        0x1012,
        Some(0x2000),
        vec![
            block(
                &[0x85, 0xc0, 0x74, 13],
                &[(EdgeKind::Taken, 0x1011), (EdgeKind::Fallthrough, 0x1004)],
            ),
            block(
                &[
                    0x48, 0x89, 0x5c, 0x24, 8, 0x48, 0x8b, 0xd9, 0x48, 0x8b, 0x5c, 0x24, 8,
                ],
                &[(EdgeKind::Fallthrough, 0x1011)],
            ),
            block(&[0xc3], &[]),
        ],
    );
    let mut u = UnwindInfo {
        prologue_size: 9,
        codes: vec![unwind_code::save(9, 3, 8)],
        ..crate::fixtures::unwind()
    };
    assert_eq!(guarded_home_leaf(&g, &u), Some(32));
    u.codes[0].end_offset = 8;
    assert!(guarded_home_leaf(&g, &u).is_none());
    u.codes[0].end_offset = 9;
    for code in [
        &[0x48, 0x8b, 0xdc][..],
        &[0x48, 0x8b, 0x5c, 0x24, 40],
        &[0x53],
        &[0xff, 0xd0],
    ] {
        g.blocks[1].instructions[1].instruction =
            volcanica_x64::decode_typed(code, 0x1009).unwrap();
        assert!(guarded_home_leaf(&g, &u).is_none());
    }
}
