use super::*;

#[test]
fn mixed_padding_requires_a_safe_decode_at_every_byte() {
    let mut bytes = [0xcc; 15];
    bytes[9..].copy_from_slice(&[0x66, 0x66, 0x66, 0x90, 0x66, 0x90]);
    assert!(synchronized_padding(&bytes, 0x1001));
    assert!(!synchronized_padding(&bytes[1..], 0x1002));
    bytes[12] = 0x91;
    assert!(!synchronized_padding(&bytes, 0x1001));
    // The suffix starting at 0x1f is not a NOP.
    bytes[9..].copy_from_slice(&[0x0f, 0x1f, 0x40, 0, 0x66, 0x90]);
    assert!(!synchronized_padding(&bytes, 0x1001));
}

#[test]
fn isolated_tail_must_skip_to_a_separate_interval() {
    let jump = decode_typed(&[0xe9, 0x30, 0, 0, 0], 0x1000).unwrap();
    let pending = BTreeSet::from([0x1005]);
    assert!(isolated_tail(&jump, 0x1020, 0x1005, &pending));
    assert!(!isolated_tail(&jump, 0x1036, 0x1005, &pending));
    assert!(!isolated_tail(&jump, 0x1020, 0x1005, &BTreeSet::new()));
    let call = decode_typed(&[0xe8, 0x30, 0, 0, 0], 0x1000).unwrap();
    assert!(!isolated_tail(&call, 0x1020, 0x1005, &pending));
}

#[test]
fn inherited_base_needs_a_unique_linear_boundary() {
    use volcanica_core::cfg::{Block, Edge, Located};
    let mut blocks = [Block {
        begin_rva: 10,
        end_rva: 11,
        instructions: vec![Located {
            rva: 10,
            instruction: decode_typed(&[0x90], 10).unwrap(),
        }],
        edges: vec![Edge {
            from_rva: 10,
            kind: EdgeKind::Fallthrough,
            target_rva: Some(11),
            resolution: Resolution::Block,
            target_owner_rva: None,
            slot_rva: None,
        }],
    }];
    assert!(sole_fallthrough(&blocks, 11));
    assert!(!sole_fallthrough(&blocks, 12));
    let extra = blocks[0].edges[0].clone();
    blocks[0].edges.push(extra);
    assert!(!sole_fallthrough(&blocks, 11));
    blocks[0].edges.pop();
    blocks[0].edges[0].kind = EdgeKind::Continuation;
    assert!(!sole_fallthrough(&blocks, 11));
}

#[test]
fn v2_cookie_load_is_bound_to_its_original_global() {
    let load = [0x48, 0x8b, 0x05, 0xf9, 0x0f, 0, 0, 0x48, 0x33, 0xc4];
    assert!(unwind_v2::cookie_load(0x1000, &load, 0x2000));
    assert!(!unwind_v2::cookie_load(0x1001, &load, 0x2000));
    assert!(!unwind_v2::cookie_load(0x1000, &load, 0x2001));
    for n in 0..load.len() {
        let mut altered = load;
        altered[n] ^= 1;
        assert!(!unwind_v2::cookie_load(0x1000, &altered, 0x2000));
    }
}

#[test]
fn chained_table_must_cover_the_complete_record() {
    let row = RuntimeFunction {
        begin_rva: 0x1200,
        end_rva: 0x1248,
        unwind_rva: 0x3010,
    };
    let p = bounds::Proof {
        image_load: Some(0x1070),
        remap: None,
        table: 0x1200,
        slots: 18,
        producer: 0x1060,
        branch: Some(0x1068),
    };
    assert!(covers_table(row, [p].iter()));
    for slots in [0, 17, 19] {
        assert!(!covers_table(row, [bounds::Proof { slots, ..p }].iter()));
    }
    assert!(!covers_table(
        row,
        [bounds::Proof {
            image_load: None,
            ..p
        }]
        .iter()
    ));
    assert!(!covers_table(
        row,
        [bounds::Proof { table: 0x1204, ..p }].iter()
    ));
    let first = bounds::Proof {
        slots: 6,
        remap: Some((0x106c, 8)),
        ..p
    };
    let second = bounds::Proof {
        slots: 10,
        table: 0x1220,
        ..p
    };
    assert!(covers_table(row, [second, first].iter()));
    assert!(!covers_table(
        row,
        [
            first,
            bounds::Proof {
                table: 0x1224,
                slots: 9,
                ..p
            }
        ]
        .iter()
    ));
    assert!(!covers_table(
        row,
        [
            first,
            bounds::Proof {
                table: 0x121c,
                slots: 11,
                ..p
            }
        ]
        .iter()
    ));
}

#[test]
fn relay_needs_one_direct_hop_to_another_gap() {
    let jump = decode_typed(&[0xe9, 11, 0, 0, 0], 0x1000).unwrap();
    assert!(direct_relay(&jump, 0x1010, 0x1000..0x100c));
    assert!(!direct_relay(&jump, 0x1011, 0x1000..0x100c));
    assert!(!direct_relay(&jump, 0x1010, 0x1000..0x1020));
    let call = decode_typed(&[0xe8, 11, 0, 0, 0], 0x1000).unwrap();
    assert!(!direct_relay(&call, 0x1010, 0x1000..0x100c));
}

#[test]
fn import_jump_must_be_outside_the_leaf() {
    for target in [94, 110, 200] {
        assert!(separate_thunk(100, 110, target));
    }
    for target in [95, 100, 109, u32::MAX] {
        assert!(!separate_thunk(100, 110, target));
    }
}

#[test]
fn packed_returns_must_not_pop_arguments() {
    for (code, ok) in [
        ([0xc2, 0, 0], true),
        ([0xc2, 8, 0], false),
        ([0xc2, 0, 1], false),
    ] {
        assert_eq!(zero_pop_return(&decode_typed(&code, 0x1000).unwrap()), ok);
    }
}
#[test]
fn corroboration_requires_another_owner_and_clear_padding() {
    let mut i = Transfers::default();
    i.add(32, (1, 10));
    i.add(32, (1, 12));
    assert_eq!(i.other(1, 32), None);
    i.add(32, (2, 20));
    assert_eq!(i.other(1, 32), Some((2, 20)));
    assert!(!i.conflicts(30, 32, 35));
    i.add(31, (3, 24));
    assert!(i.conflicts(30, 32, 35));
    i.add(33, (4, 28));
    assert!(i.conflicts(32, 32, 35));
}
