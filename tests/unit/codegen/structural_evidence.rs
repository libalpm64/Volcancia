use super::*;

#[path = "../core/split_fixture.rs"]
mod landing_pe;

#[test]
fn relocated_direct_call_requires_a_complete_independent_tiling() {
    use landing_pe::{CODE, image};
    let check = |gap: &[u8], owner: u32, target: u32, handler: bool| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 11] = 0xc3;
        file[CODE + 12..CODE + 12 + gap.len()].copy_from_slice(gap);
        let a = Analyzer::new(&file).unwrap();
        let layout = Image::new(&a).unwrap();
        layout
            .relocated_call_landing(owner, target, handler)
            .map(|e| (e.target, e.length))
    };
    // A branch over RET must land on the next instruction boundary.
    let single = [0x85, 0xc9, 0x74, 1, 0xc3, 0x33, 0xc0, 0xc3];
    let packed = [0x8b, 0xc1, 0xc3, 0xcc, 0x48, 0x8b, 0xc1, 0xc3];
    for handler in [false, true] {
        assert_eq!(check(&single, 0x1040, 0x100c, handler), Some((0x100c, 2)));
        assert_eq!(check(&packed, 0x1040, 0x1010, handler), Some((0x1010, 3)));
        assert_eq!(check(&single, 0x1000, 0x100c, handler), None);
        assert_eq!(check(&packed, 0x1040, 0x1011, handler), None);
        assert_eq!(check(&packed, 0x1040, 0x100f, handler), None);
        let mut interior = single;
        interior[3] = 2;
        assert_eq!(check(&interior, 0x1040, 0x100c, handler), None);
        let mut unclosed = packed;
        unclosed[7] = 0x90;
        assert_eq!(check(&unclosed, 0x1040, 0x1010, handler), None);
    }
}

#[test]
fn relocated_stack_store_retains_only_explicit_zero_displacement() {
    for rex in [0x48, 0x4c] {
        let bytes = [rex, 0x89, 0x54, 0x24, 0];
        let d = decode_typed(&bytes, 0).unwrap();
        assert_eq!(relocated_form(&d).unwrap(), bytes);
    }
    for bytes in [
        &[0x48, 0x89, 0x14, 0x24][..],
        &[0x48, 0x89, 0x54, 0x24, 1],
        &[0x48, 0x8b, 0x54, 0x24, 0],
    ] {
        assert!(relocated_form(&decode_typed(bytes, 0).unwrap()).is_none());
    }
}

#[test]
fn relocated_mask_preserves_rex_width_and_extended_registers() {
    for bytes in [
        &[0x66, 0x48, 0x0f, 0x50, 0xc0][..],
        &[0x66, 0x4d, 0x0f, 0x50, 0xc1],
        &[0x4c, 0x0f, 0x50, 0xca],
    ] {
        let d = decode_typed(bytes, 0).unwrap();
        assert_eq!(relocated_form(&d).unwrap(), bytes);
    }
    // With extended registers the two prefixes have equal length and
    // decode identically. The source-byte comparison selects the form.
    let canonical = [0x66, 0x45, 0x0f, 0x50, 0xc1];
    let wide = [0x66, 0x4d, 0x0f, 0x50, 0xc1];
    let d = decode_typed(&canonical, 0).unwrap();
    assert_eq!(d, decode_typed(&wide, 0).unwrap());
    assert_eq!(encode::encode(&d).unwrap().bytes, canonical);
    assert_eq!(relocated_form(&d).unwrap(), wide);
    for bytes in [&[0x66, 0x0f, 0x50, 0xc0][..], &[0x48, 0x89, 0xc8]] {
        assert!(relocated_form(&decode_typed(bytes, 0).unwrap()).is_none());
    }
}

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
fn guarded_switch_requires_one_uninterrupted_selector_across_the_row() {
    use volcanica_core::cfg::{Block, CodeRange, Edge, Located};
    let block = |start, code: &[u8], kind| {
        let mut pc = start;
        let mut instructions = Vec::new();
        while pc - start < code.len() as u32 {
            let instruction = decode_typed(&code[(pc - start) as usize..], pc).unwrap();
            let rva = pc;
            pc += u32::from(instruction.len);
            instructions.push(Located { rva, instruction });
        }
        let jump = kind == EdgeKind::Jump;
        let edge = Edge {
            from_rva: instructions.last().unwrap().rva,
            kind,
            target_rva: (!jump).then_some(i64::from(pc)),
            resolution: if jump {
                Resolution::Indirect
            } else {
                Resolution::Block
            },
            target_owner_rva: None,
            slot_rva: None,
        };
        Block {
            begin_rva: start,
            end_rva: pc,
            instructions,
            edges: vec![edge],
        }
    };
    let guard = block(0x1000, &[0x83, 0xf8, 7, 0x77, 0x30], EdgeKind::Fallthrough);
    let extend = block(0x1005, &[0x48, 0x98], EdgeKind::Fallthrough);
    let lookup = block(
        0x1007,
        &[
            0x48, 0x89, 0x5c, 0x24, 32, // save rbx
            0x44, 0x8b, 0x84, 0x82, 0x80, 0x10, 0, 0, // mov r8d,[rdx+rax*4+1080h]
            0x4c, 0x03, 0xc2, 0x41, 0xff, 0xe0, // add r8,rdx and jump
        ],
        EdgeKind::Jump,
    );
    let mut g = Graph {
        range: CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1100,
            unwind_rva: None,
        },
        origin: Origin::Runtime,
        blocks: vec![guard, extend, lookup],
        unvisited: vec![],
        exception: None,
        issues: vec![],
    };
    let rows = BTreeSet::from([0x1007]);
    let prove = |g: &Graph, cases: &BTreeSet<u32>, base, clear| {
        let b = row_dispatch(g, &g.blocks[2], &rows, cases)?;
        bounds::joined_image(g, &b, &rows, |_| clear, |reg| reg == base)
    };
    let empty = BTreeSet::new();
    let p = prove(&g, &empty, 2, true).unwrap();
    assert_eq!((p.table, p.slots, p.branch), (0x1080, 8, Some(0x1003)));
    assert!(prove(&g, &empty, 3, true).is_none());
    assert!(prove(&g, &empty, 2, false).is_none());
    for target in [0x1005, 0x1007] {
        assert!(prove(&g, &BTreeSet::from([target]), 2, true).is_none());
    }
    let mut bypass = g.blocks[0].edges[0].clone();
    bypass.kind = EdgeKind::Taken;
    bypass.target_rva = Some(0x1007);
    g.blocks[0].edges.push(bypass);
    assert!(prove(&g, &empty, 2, true).is_none());
    g.blocks[0].edges.pop();
    g.blocks[2].instructions[0].instruction = decode_typed(&[0xb8, 23, 0, 0, 0], 0x1007).unwrap();
    assert!(prove(&g, &empty, 2, true).is_none());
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

#[test]
fn split_argument_saves_need_a_second_caller_and_exact_runtime_boundary() {
    // Two direct callers, then a NOP-aligned register save prefix that
    // falls through into the recorded argument remap.
    const OPT: usize = 0x80 + 24;
    const TEXT: usize = OPT + 240;
    const DATA: usize = TEXT + 40;
    let mut file = [0u8; 0x600];
    file[..2].copy_from_slice(b"MZ");
    file[0x80..0x84].copy_from_slice(b"PE\0\0");
    for (at, value) in [
        (60, 0x80u32),
        (0x84, 0x0002_8664),
        (0x94, 240),
        (OPT, 0x20b),
        (OPT + 56, 0x3000),
        (OPT + 60, 0x200),
        (OPT + 108, 16),
        (OPT + 112 + 3 * 8, 0x2000),
        (OPT + 116 + 3 * 8, 36),
        (TEXT + 8, 0x200),
        (TEXT + 12, 0x1000),
        (TEXT + 16, 0x200),
        (TEXT + 20, 0x200),
        (TEXT + 36, 0x6000_0020),
        (DATA + 8, 0x200),
        (DATA + 12, 0x2000),
        (DATA + 16, 0x200),
        (DATA + 20, 0x400),
        (DATA + 36, 0x4000_0040),
        (0x400, 0x1000),
        (0x404, 0x1006),
        (0x408, 0x2040),
        (0x40c, 0x1010),
        (0x410, 0x1016),
        (0x414, 0x2040),
        (0x418, 0x104d),
        (0x41c, 0x1054),
        (0x420, 0x2044),
        (0x440, 1),
        (0x444, 1),
    ] {
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    file[0x200..0x206].copy_from_slice(&[0xe8, 0x3b, 0, 0, 0, 0xc3]);
    file[0x210..0x216].copy_from_slice(&[0xe8, 0x2b, 0, 0, 0, 0xc3]);
    file[0x23c..0x240].fill(0x90);
    file[0x240..0x254].copy_from_slice(&[
        0x48, 0x89, 0x7c, 0x24, 8, 0x48, 0x89, 0x74, 0x24, 16, 0x48, 0x89, 0xe0, 0x48, 0x89, 0xcf,
        0x48, 0x89, 0xd6, 0xc3,
    ]);
    let check = |bytes: &[u8]| {
        let a = Analyzer::new(bytes).unwrap();
        Image::new(&a).unwrap().padded_call(0x1000, 0x1040)
    };
    let proof = check(&file).unwrap();
    assert_eq!(proof.padding_start, 0x103c);
    assert_eq!(proof.corroborating_edge, Some((0x1010, 0x1010)));
    for (at, value) in [
        (0x211, 0x2c), // second call enters an instruction
        (0x211, 0x1b), // no other owner
        (0x23f, 0xc3), // no adjacent NOP
        (0x244, 0),    // store would clobber the return address
        (0x249, 8),    // overlapping home slots
        (0x24c, 0xe4), // wrong saved stack pointer
        (0x24f, 0xce), // mismatched remap
        (0x418, 0x4e), // runtime boundary inside remap
        (0x445, 1),    // nonempty recorded prologue
    ] {
        let mut bad = file;
        bad[at] = value;
        assert!(check(&bad).is_none(), "offset {at:#x}");
    }
}

#[test]
fn register_tail_uses_the_loaded_pointer_and_the_load_next_pc() {
    let code = [0x48, 0x8b, 0x05, 0xf9, 0x0f, 0, 0, 0xff, 0xe0];
    assert_eq!(register_import_slot(0x1000, &code), Some(0x2000));
    let mut backwards = code;
    backwards[3..7].copy_from_slice(&(-0x1007i32).to_le_bytes());
    assert_eq!(register_import_slot(0x2000, &backwards), Some(0x1000));
    assert!(register_import_slot(0x0fff, &backwards).is_none());
    assert!(register_import_slot(u32::MAX - 6, &code).is_none());
    assert!(register_import_slot(0x1000, &code[..8]).is_none());
    for (at, value) in [(0, 0x4c), (1, 0x8d), (2, 0x0d), (8, 0xe1), (8, 0xd0)] {
        let mut bad = code;
        bad[at] = value;
        assert!(register_import_slot(0x1000, &bad).is_none());
    }
}

#[test]
fn leaf_call_checks_entry_extent_and_loop_destinations() {
    use landing_pe::{CODE, SECTION, image};
    let check = |body: &[u8], offset: u8, writable: bool| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 11] = 0xc3;
        if offset != 0 {
            file[CODE..CODE + 5].copy_from_slice(&[0xe8, offset - 5, 0, 0, 0]);
        }
        if writable {
            file[SECTION + 39] |= 0x80;
        }
        // Mixed trap and NOP padding, followed by a standalone leaf.
        // Uninterpreted data after its return cannot supply a boundary.
        file[CODE + 12..CODE + 16].copy_from_slice(&[0xcc, 0x0f, 0x1f, 0x00]);
        file[CODE + 16..CODE + 32].fill(0xff);
        file[CODE + 16..CODE + 16 + body.len()].copy_from_slice(body);
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a).unwrap().closed_leaf_call(0x1040, 0x1010)
    };
    let valid = [0x31, 0xc0, 0xff, 0xc0, 0x39, 0xc8, 0x72, 0xfa, 0xc3];
    let proof = check(&valid, 0, false).unwrap();
    assert_eq!(
        (proof.target, proof.padding_start, proof.length),
        (0x1010, 0x100c, 2)
    );
    let mut interior = valid;
    interior[7] = 0xfb;
    assert!(check(&interior, 0, false).is_none());
    assert!(check(&valid, 0x11, false).is_none());
    assert!(check(&valid, 0x0e, false).is_none());
    assert!(check(&valid, 0, true).is_none());
    for bad in [
        &[0x48, 0x83, 0xec, 8, 0xc3][..],
        &[0xe8, 0, 0, 0, 0, 0xc3],
        &[0x31, 0xc0, 0xc2, 8, 0],
        &[0x31, 0xc0, 0xff, 0xe0],
        &[0x31, 0xc0, 0x74, 0x10, 0xc3],
        &[0x31, 0xc0, 0x90],
    ] {
        assert!(check(bad, 0, false).is_none(), "{bad:x?}");
    }
}

#[test]
fn leaf_call_checks_a_separate_tail_before_resuming_the_other_arm() {
    use landing_pe::{CODE, image};
    let check = |delta: u8, pad: u8, exit: u8| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        // A branch reaches the local return. Its other arm is a tail
        // transfer to a separate leaf after the next recorded function.
        file[CODE + 12..CODE + 22]
            .copy_from_slice(&[0x85, 0xc9, 0x74, 5, 0xe9, delta, 0, 0, 0, 0xc3]);
        file[CODE + 0x21] = pad;
        file[CODE + 0x24..CODE + 0x27].copy_from_slice(&[0x31, 0xc0, exit]);
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a).unwrap().closed_leaf_call(0x1040, 0x100c)
    };
    assert!(check(15, 0xcc, 0xc3).is_some());
    assert!(check(16, 0xcc, 0xc3).is_none());
    assert!(check(15, 0x90, 0xc3).is_none());
    assert!(check(15, 0xcc, 0xc2).is_none());
}

#[test]
fn preceding_leaf_checks_home_extent_and_duplicate_jump() {
    use landing_pe::{CODE, image};
    let check = |disp: u8, delta: u8, pad: u8| {
        let mut file = image();
        file[CODE + 0x52..CODE + 0x60].fill(pad);
        file[CODE + 0x60..CODE + 0x70].copy_from_slice(&[
            0x89, 0x4c, 0x24, disp, 0x85, 0xc9, 0x74, 4, 0xeb, 4, 0xeb, delta, 0x31, 0xc0, 0xc3,
            0xcc,
        ]);
        file[CODE + 0x70..CODE + 0x73].copy_from_slice(&[0x31, 0xc0, 0xc3]);
        let a = Analyzer::new(&file).unwrap();
        let layout = Image::new(&a).unwrap();
        layout
            .preceding_leaves(0x1000, 0x106f, 0x1070, &layout.transfer_index())
            .is_some()
    };
    assert!(check(8, 2, 0xcc));
    assert!(check(36, 2, 0xcc));
    assert!(!check(7, 2, 0xcc));
    assert!(!check(37, 2, 0xcc));
    assert!(!check(8, 1, 0xcc));
    assert!(!check(8, 2, 0x41));
}

#[test]
fn guarded_leaf_needs_exact_metadata_two_owners_and_both_boundaries() {
    use landing_pe::{CODE, PDATA, SECTION, image};
    let mut file = image();
    let opt = SECTION - 240;
    let config = PDATA + 0x80;
    let table = PDATA + 0x180;
    for (at, n) in [
        (opt + 112 + 10 * 8, 0x2080u32),
        (opt + 116 + 10 * 8, 148),
        (config, 148),
        (config + 136, 1),
        (config + 144, 0x1080_0400),
        (table, 0x1030),
    ] {
        file[at..at + 4].copy_from_slice(&n.to_le_bytes());
    }
    file[config + 128..config + 136].copy_from_slice(&0x140002180u64.to_le_bytes());
    file[table + 4] = 8;
    file[CODE + 7] = 0x25;
    file[CODE + 0x28..CODE + 0x30].fill(0xff);
    file[CODE + 0x30..CODE + 0x3e].copy_from_slice(&[
        0x48, 0x89, 0x4c, 0x24, 0x10, 0x8b, 0x44, 0x24, 0x10, 0xe9, 0xe2, 0xff, 0xff, 0xff,
    ]);
    let check = |bytes: &[u8]| {
        let a = Analyzer::new(bytes).unwrap();
        Image::new(&a).unwrap().closed_leaf_call(0x1040, 0x1030)
    };
    assert_eq!(check(&file).unwrap().padding_start, 0x1030);
    for (at, value) in [
        (table + 4, 0),
        (table + 4, 9),
        (table, 0x31),
        (config + 146, 0),
        (CODE + 7, 0x15),
        (CODE + 0x27, 0x90),
        (CODE + 0x3e, 0x90),
        (CODE + 0x34, 0x00),
    ] {
        let mut bad = file.clone();
        bad[at] = value;
        assert!(check(&bad).is_none(), "{at:x} {value:x}");
    }
    file.copy_within(table..table + 5, table + 5);
    file[config + 136] = 2;
    assert!(check(&file).is_none());
}

#[test]
fn leaf_call_requires_synchronized_traps_without_a_left_tiling() {
    use landing_pe::{CODE, image};
    let check = |suffix: &[u8]| {
        let mut file = image();
        // A malformed prefix prevents a forward walk from the recorded end.
        file[CODE + 0x52..CODE + 0x71].fill(0xff);
        file[CODE + 0x71..CODE + 0x80].fill(0x90);
        file[CODE + 0x80 - suffix.len()..CODE + 0x80].copy_from_slice(suffix);
        file[CODE + 0x80..CODE + 0x83].copy_from_slice(&[0x31, 0xc0, 0xc3]);
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a).unwrap().closed_leaf_call(0x1000, 0x1080)
    };
    assert!(check(&[0xc3, 0xcc, 0xcc, 0xcc]).is_some());
    // MOV r32, imm32 can overlap the candidate despite a RET byte.
    assert!(check(&[0xb8, 0xc3, 0xcc, 0xcc]).is_none());
    assert!(check(&[0x90, 0xcc, 0xcc]).is_none());
}

#[test]
fn runtime_table_base_is_rechecked_on_new_case_edges() {
    use volcanica_core::cfg::{Block, CodeRange, Edge, Located};
    let make = |pc: u32, code: &[u8], next: Option<u32>| {
        let instruction = decode_typed(code, pc).unwrap();
        let end_rva = pc + u32::from(instruction.len);
        Block {
            begin_rva: pc,
            end_rva,
            instructions: vec![Located {
                rva: pc,
                instruction,
            }],
            edges: vec![Edge {
                from_rva: pc,
                kind: if next.is_some() {
                    EdgeKind::Fallthrough
                } else {
                    EdgeKind::Jump
                },
                resolution: if next.is_some() {
                    Resolution::Block
                } else {
                    Resolution::Indirect
                },
                target_rva: next.map(i64::from),
                target_owner_rva: None,
                slot_rva: None,
            }],
        }
    };
    let g = Graph {
        range: CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1100,
            unwind_rva: None,
        },
        origin: Origin::Runtime,
        unvisited: vec![],
        exception: None,
        issues: vec![],
        blocks: vec![
            make(
                0x1000,
                &[0x48, 0x8d, 0x15, 0xf9, 0xef, 0xff, 0xff],
                Some(0x1007),
            ),
            make(0x1007, &[0xff, 0xe0], None),
            make(0x1010, &[0xb2, 1], Some(0x1012)),
            make(0x1012, &[0xff, 0xe1], None),
        ],
    };
    let seen = |cases: BTreeSet<u32>, roots: BTreeSet<u32>| {
        let edges = BTreeMap::from([(0x1007, cases)]);
        volcanica_core::cfg::image_facts::propagate(&g, &edges, &roots, true).unwrap()[&0x1012][2]
    };
    assert!(matches!(
        seen(BTreeSet::from([0x1012]), BTreeSet::new()),
        Some(registers::Value::Base(0))
    ));
    assert!(seen(BTreeSet::from([0x1012]), BTreeSet::from([0x1012])).is_none());
    assert!(seen(BTreeSet::from([0x1010, 0x1012]), BTreeSet::new()).is_none());
}

#[test]
fn runtime_calls_use_synchronized_padding_without_declaring_the_target() {
    use landing_pe::{CODE, image};
    let check = |bad: Option<(usize, u8)>| {
        let mut file = image();
        file[CODE..CODE + 6].fill(0x90);
        file[CODE + 7] = 0x75; // call 1080 from the primary range
        file[CODE + 0x71..CODE + 0x80].fill(0x90);
        file[CODE + 0x80..CODE + 0x85].copy_from_slice(&[0x48, 0x83, 0xec, 0x28, 0xc3]);
        if let Some((offset, value)) = bad {
            file[CODE + offset] = value;
        }
        let a = Analyzer::new(&file).unwrap();
        let layout = Image::new(&a).unwrap();
        assert!(layout.verify_declared_entry(0x1080).is_err());
        let ranges = [a.map().lookup(0x1000).unwrap().range];
        let (graph, resumes) = a.runtime_graph_with_resumes(&ranges).unwrap();
        let ir = layout
            .runtime_layout(
                &ranges,
                graph,
                &resumes,
                (None, Landings::Fixed),
                None,
                BTreeMap::new(),
            )
            .ok()?;
        ir.landing_evidence
            .get(&0x1006)
            .map(|p| (p.target, p.padding_start))
    };
    assert_eq!(check(None), Some((0x1080, 0x1071)));
    for edit in [(0x78, 0x91), (0x7f, 0x66), (0x80, 0xcc), (7, 0x76)] {
        assert_eq!(check(Some(edit)), None, "{edit:x?}");
    }
}

#[test]
fn isolated_argument_dispatch_requires_a_complete_unreferenced_gap() {
    use landing_pe::{CODE, SECTION, image};
    let check = |owner, change: Option<(usize, u8)>| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 11] = 0xc3;
        file[CODE + 16..CODE + 23].copy_from_slice(&[0x48, 0xff, 0xa1, 0x20, 3, 0, 0]);
        if let Some((off, val)) = change {
            file[off] = val;
        }
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a).unwrap().closed_leaf_call(owner, 0x1010)
    };
    let p = check(0x1040, None).unwrap();
    assert_eq!((p.target, p.length, p.padding_start), (0x1010, 7, 0x100c));
    assert!(check(0x1000, None).is_none());
    for bad in [
        (CODE + 14, 0x90),
        (CODE + 23, 0x90),
        (CODE + 18, 0xa3),
        (CODE + 18, 0x91),
        (CODE + 16, 0x67),
        (SECTION + 39, 0xe0),
    ] {
        assert!(check(0x1040, Some(bad)).is_none(), "{bad:x?}");
    }
}

#[test]
fn closed_leaf_accepts_only_a_zero_pop_return() {
    use landing_pe::{CODE, image};
    for pop in [0u16, 1, 8, 256, u16::MAX] {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 11] = 0xc3;
        file[CODE + 16] = 0xc2;
        file[CODE + 17..CODE + 19].copy_from_slice(&pop.to_le_bytes());
        let a = Analyzer::new(&file).unwrap();
        let p = Image::new(&a).unwrap().closed_leaf_call(0x1040, 0x1010);
        assert_eq!(p.is_some(), pop == 0);
    }
}

#[test]
fn switch_replay_can_replace_only_the_bound_witness() {
    use super::super::discovery::same_dispatch;
    let p = bounds::Proof {
        image_load: Some(0x1030),
        remap: Some((0x1028, 7)),
        table: 0x1100,
        slots: 2,
        producer: 0x1010,
        branch: Some(0x1013),
    };
    let cases = BTreeSet::from([0x1040, 0x1050]);
    let old = (p, cases.clone());
    let next = bounds::Proof {
        producer: 0x1070,
        branch: Some(0x1073),
        ..p
    };
    assert!(same_dispatch(&old, &(next, cases.clone())));
    for other in [
        bounds::Proof {
            table: 0x1104,
            ..next
        },
        bounds::Proof { slots: 3, ..next },
        bounds::Proof {
            image_load: None,
            ..next
        },
        bounds::Proof {
            image_load: Some(0x1031),
            ..next
        },
        bounds::Proof {
            remap: None,
            ..next
        },
        bounds::Proof {
            remap: Some((0x1028, 6)),
            ..next
        },
    ] {
        assert!(!same_dispatch(&old, &(other, cases.clone())));
    }
    assert!(!same_dispatch(&old, &(next, BTreeSet::from([0x1040]))));
    assert!(!same_dispatch(
        &old,
        &(next, BTreeSet::from([0x1040, 0x1060]))
    ));
}

fn packed_status_file() -> Vec<u8> {
    use landing_pe::{CODE, PDATA, image};
    let mut file = image();
    // The preceding runtime function calls the second leaf. A different
    // caller must still verify the first leaf from 100c through 1016.
    file[CODE..CODE + 12].copy_from_slice(&[
        0xe8, 0x11, 0, 0, 0, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0xc3,
    ]);
    file[PDATA + 12] = 0x30;
    file[PDATA + 16] = 0x31;
    file[CODE + 0x30] = 0xc3;
    file[CODE + 12..CODE + 41].copy_from_slice(&[
        0x89, 0x4c, 0x24, 8, 0x0f, 0xae, 0x54, 0x24, 8, 0xc3, 0x0f, 0xae, 0x5c, 0x24, 8, 0x21,
        0x4c, 0x24, 8, 0x90, 0x0f, 0xae, 0x54, 0x24, 8, 0xc3, 0xcc, 0xcc, 0xcc,
    ]);
    file
}

#[test]
fn status_boundary_checks_both_mxcsr_leaves_and_second_caller() {
    use landing_pe::CODE;
    let check = |file: &[u8], owner| {
        let a = Analyzer::new(file).unwrap();
        Image::new(&a).unwrap().closed_leaf_call(owner, 0x1016)
    };
    let file = packed_status_file();
    let p = check(&file, 0x1040).unwrap();
    assert_eq!((p.target, p.length, p.padding_start), (0x1016, 5, 0x1016));
    assert_eq!(p.corroborating_edge, Some((0x1000, 0x1000)));
    assert!(check(&file, 0x1000).is_none());
    for (offset, value) in [
        (0, 0x90),
        (21, 0x90),
        (26, 0),
        (26, 37),
        (36, 40),
        (37, 0xcc),
    ] {
        let mut bad = file.clone();
        bad[CODE + offset] = value;
        assert!(check(&bad, 0x1040).is_none(), "{offset} {value}");
    }
}
#[test]
fn status_boundary_restricts_control_register_reads() {
    use landing_pe::{CODE, SECTION, image};
    let check = |opcode, dest, writable| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 11] = 0xc3;
        file[CODE + 16..CODE + 21].copy_from_slice(&[0x44, 0x0f, opcode, dest, 0xc3]);
        if writable {
            file[SECTION + 39] |= 0x80;
        }
        let a = Analyzer::new(&file).unwrap();
        let index = Image::new(&a).unwrap();
        assert!(index.external_instruction(0x1010, 0x1010).is_err());
        index.closed_leaf_call(0x1040, 0x1010)
    };
    assert_eq!(check(0x20, 0xc1, false).unwrap().length, 4);
    assert!(check(0x20, 0xc4, false).is_none());
    assert!(check(0x20, 0xc3, false).is_none());
    assert!(check(0x22, 0xc1, false).is_none());
    assert!(check(0x20, 0xc1, true).is_none());
}

#[test]
fn status_boundary_checks_backward_jump_and_following_entry() {
    use landing_pe::{CODE, image};
    let check = |skip, back| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 11] = 0xc3;
        // Shared return, then a jump back to its first instruction.
        file[CODE + 16..CODE + 27]
            .copy_from_slice(&[0x74, 3, 0xb0, 1, 0xc3, 0x74, skip, 0xeb, back, 0x90, 0xc3]);
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a).unwrap().closed_leaf_call(0x1040, 0x1010)
    };
    assert!(check(2, 0xf9).is_some());
    assert!(check(2, 0xfa).is_none());
    assert!(check(3, 0xf9).is_none());
}

#[test]
fn checkpoint_home_leaf_fallback_requires_padding_and_complete_decode() {
    use landing_pe::{CODE, image};
    let check = |padding: bool, code: &[u8], enabled| {
        let mut bytes = image();
        bytes[CODE + 11] = 0xc3;
        if !padding {
            bytes[CODE + 19] = 0x90;
        }
        bytes[CODE + 20..CODE + 20 + code.len()].copy_from_slice(code);
        let a = Analyzer::new(&bytes).unwrap();
        let layout = Image::new(&a).unwrap();
        layout
            .checked_landing(0x1040, 0x1014, None, enabled)
            .map(|v| (v.target, v.padding_start))
    };
    let leaf = [0x33, 0xc0, 0xc3];
    assert_eq!(check(true, &leaf, true), Some((0x1014, 0x100c)));
    assert_eq!(check(true, &leaf, false), None);
    assert_eq!(check(false, &leaf, true), None);
    assert_eq!(check(true, &[0x33, 0xc0, 0x90], true), None);
    assert_eq!(check(true, &[0x75, 1, 0x33, 0xc0, 0xc3], true), None);
}

fn dispatch_fixture() -> Vec<u8> {
    use landing_pe::{CODE, PDATA};
    let mut file = landing_pe::image();
    file[0x124..0x128].copy_from_slice(&24u32.to_le_bytes());
    file[PDATA + 16..PDATA + 20].copy_from_slice(&0x1021u32.to_le_bytes());
    let code = &mut file[CODE..PDATA];
    code.fill(0xcc);
    // A separate runtime row calls both dispatchers.
    code[..12].copy_from_slice(&[0xe8, 0x4b, 0, 0, 0, 0xe8, 0x96, 0, 0, 0, 0x90, 0xc3]);
    code[0x20] = 0xc3;
    code[0x21..0x30].fill(0x90);
    for i in [0x30, 0x40, 0x80, 0x90] {
        code[i..i + 5].copy_from_slice(&[0xf3, 0x0f, 0x1e, 0xfa, 0xe9]);
        code[i + 5..i + 9].copy_from_slice(&(0x120i32 - i as i32 - 9).to_le_bytes());
        code[i + 9..i + 16].fill(0x90);
    }
    code[0x120] = 0xc3;
    // Two conditional arms, two stack releases, and a retry after
    // calling the independently recorded initializer at 1020.
    let mut body = vec![0xf3, 0x0f, 0x1e, 0xfa, 0x48, 0x83, 0xec, 8];
    for dest in [0x40i32, 0x30] {
        body.extend([0x85, 0xc0, 0x74, 9, 0x48, 0x83, 0xc4, 8, 0xe9]);
        body.extend((dest - 0x50 - body.len() as i32 - 4).to_le_bytes());
    }
    body.push(0xe8);
    body.extend((0x20i32 - 0x50 - body.len() as i32 - 4).to_le_bytes());
    body.extend([0xeb, 0xdf]);
    code[0x50..0x50 + body.len()].copy_from_slice(&body);
    code[0x50 + body.len()..0x80].fill(0x90);
    // Repeat the dispatcher with the same relative slot layout.
    body[35..39].copy_from_slice(&(0x20i32 - 0xa0 - 39).to_le_bytes());
    code[0xa0..0xa0 + body.len()].copy_from_slice(&body);
    file
}

#[test]
fn checkpoint_dispatch_requires_clean_relay_slots() {
    use landing_pe::CODE;
    let file = dispatch_fixture();
    let check = |file: &[u8], owner| {
        let a = Analyzer::new(file).unwrap();
        Image::new(&a).unwrap().dispatcher_call(owner, 0x1050)
    };
    let proof = check(&file, 0x1100).unwrap();
    assert_eq!(
        (proof.target, proof.padding_start, proof.length),
        (0x1050, 0x1049, 4)
    );
    assert!(check(&file, 0x1000).is_none());
    for (off, value) in [
        (0x21, 0xcc),
        (0x30, 0x90),
        (0x34, 0xe8),
        (0x39, 0x50),
        (0x4f, 0xcc),
        (0x50, 0x90),
    ] {
        let mut bad = file.clone();
        bad[CODE + off] = value;
        assert!(check(&bad, 0x1100).is_none(), "offset {off}");
    }
    let mut bad = file.clone();
    bad[CODE + 0x35..CODE + 0x39].copy_from_slice(&8i32.to_le_bytes());
    assert!(check(&bad, 0x1100).is_none());
}

#[test]
fn checkpoint_dispatch_checks_earlier_retry_and_each_release() {
    use landing_pe::CODE;
    let file = dispatch_fixture();
    let check = |file: &[u8]| {
        let a = Analyzer::new(file).unwrap();
        Image::new(&a).unwrap().dispatcher_call(0x1100, 0x10a0)
    };
    assert!(check(&file).is_some());
    for (off, value) in [
        (0x57, 16),
        (0x5b, 8),
        (0x5f, 16),
        (0x60, 0xe8),
        (0x73, 0),
        (0x78, 0xe0),
        (0x84, 0xcc),
    ] {
        let mut bad = file.clone();
        bad[CODE + off] = value;
        assert!(check(&bad).is_none(), "offset {off}");
    }
}

#[test]
fn checkpoint_dispatch_padding_needs_a_proven_stop() {
    use landing_pe::CODE;
    let mut file = dispatch_fixture();
    file[CODE..CODE + 12]
        .copy_from_slice(&[0xe8, 0x1b, 0, 0, 0, 0x90, 0x66, 0x90, 0x0f, 0x1f, 0x40, 0]);
    let a = Analyzer::new(&file).unwrap();
    let g = a.at(0x1000).unwrap();
    let roots = BTreeSet::new();
    let (site, call) = padding_site(&a, &g, &roots).unwrap().unwrap();
    assert_eq!((site, call.from_rva), (0x1008, 0x1000));
    assert!(
        padding_site(&a, &g, &BTreeSet::from([0x1006]))
            .unwrap()
            .is_none()
    );
    assert!(padding_call(&a, &g, &roots).unwrap().is_none());
    assert!(
        terminal::check(&a, &g, &roots, false, None)
            .unwrap()
            .is_none()
    );
    file[CODE + 5] = 0xf8;
    let a = Analyzer::new(&file).unwrap();
    assert!(
        padding_site(&a, &a.at(0x1000).unwrap(), &roots)
            .unwrap()
            .is_none()
    );
}

#[test]
fn c_call_adapter_checks_the_register_target_and_all_prior_boundaries() {
    use landing_pe::{CODE, image};
    let check = |gap: &[u8], pc: u32, with_c: bool| {
        let mut file = image();
        file[CODE + 12..CODE + 12 + gap.len()].copy_from_slice(gap);
        let a = Analyzer::new(&file).unwrap();
        let layout = Image::new(&a).unwrap();
        let graph = a.survey_graph(0x1040).unwrap();
        layout
            .closed_leaf_landing(0x1040, pc, with_c.then_some(&graph))
            .map(|e| (e.target, e.length))
    };
    // One adapter jumps through RDX. The next saves it in RAX before
    // moving the third argument to RDX. Each transfer ends in a trap gap.
    let gap = [
        0xcc, 0xcc, 0xcc, 0xcc, 0x48, 0xff, 0xe2, 0xcc, 0x48, 0x8b, 0xc2, 0x49, 0x8b, 0xd0, 0x48,
        0xff, 0xe0, 0xcc,
    ];
    assert_eq!(check(&gap, 0x1010, true), Some((0x1010, 3)));
    assert_eq!(check(&gap, 0x1014, true), Some((0x1014, 3)));
    assert_eq!(check(&gap, 0x1014, false), None);
    assert_eq!(check(&gap, 0x1015, true), None);
    for (at, byte) in [
        (6, 0xe1),
        (7, 0x90),
        (8, 0x40),
        (10, 0xc4),
        (13, 0xe0),
        (16, 0xe2),
        (17, 0x90),
    ] {
        let mut bad = gap;
        bad[at] = byte;
        assert_eq!(check(&bad, 0x1014, true), None, "mutation at {at}");
    }
}

#[test]
fn leaf_boundary_requires_a_single_external_relay_with_a_known_endpoint() {
    use landing_pe::{CODE, SECTION, image};
    let check = |dest: i32, writable: bool| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        // One stack-neutral register move then a jump from the first
        // gap to a linker stub in the second gap.
        file[CODE + 12..CODE + 20].copy_from_slice(&[0x48, 0x8b, 0xca, 0xe9, 16, 0, 0, 0]);
        for (off, target) in [(0x24, dest), (0x2c, 0x1000)] {
            file[CODE + off] = 0xe9;
            file[CODE + off + 1..CODE + off + 5]
                .copy_from_slice(&(target - (0x1005 + off as i32)).to_le_bytes());
        }
        if writable {
            file[SECTION + 39] |= 0x80;
        }
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a)
            .unwrap()
            .closed_leaf_call(0x1040, 0x100c)
            .map(|e| e.target)
    };
    assert_eq!(check(0x1000, false), Some(0x100c));
    assert_eq!(check(0x1000, true), None);
    for target in [0x1001, 0x100c, 0x1024, 0x102c, 0x1060] {
        assert_eq!(check(target, false), None, "destination {target:x}");
    }
}

#[test]
fn fast_fail_leaf_boundary_rejects_resumable_interrupts() {
    use landing_pe::{CODE, image};
    let check = |trap: [u8; 2]| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 16..CODE + 24].copy_from_slice(&[0xb9, 7, 0, 0, 0, trap[0], trap[1], 0xc3]);
        let a = Analyzer::new(&file).unwrap();
        let index = Image::new(&a).unwrap();
        index
            .closed_leaf_call(0x1040, 0x1010)
            .map(|e| (e.target, e.length))
    };
    assert_eq!(check([0xcd, 0x29]), Some((0x1010, 5)));
    for trap in [[0xcc, 0xcc], [0xcd, 3], [0xcd, 0x2a], [0x0f, 0x0b]] {
        assert_eq!(check(trap), None);
    }
}

#[test]
fn external_tail_requires_a_complete_preceding_leaf_and_clean_gap() {
    use landing_pe::{CODE, image};
    let check = |edit: Option<(usize, u8)>| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        // The taken arm returns here. The other arm jumps over a
        // separate runtime function to the second leaf in a packed gap.
        file[CODE + 12..CODE + 22].copy_from_slice(&[0x85, 0xc9, 0x74, 5, 0xe9, 31, 0, 0, 0, 0xc3]);
        file[CODE + 0x24..CODE + 0x33].copy_from_slice(&[
            0x0f, 0xba, 0xe9, 0x16, 0x89, 0x4c, 0x24, 8, 0xf3, 0x0f, 0x10, 0x44, 0x24, 8, 0xc3,
        ]);
        file[CODE + 0x34..CODE + 0x37].copy_from_slice(&[0x31, 0xc0, 0xc3]);
        if let Some((off, ch)) = edit {
            file[CODE + off] = ch;
        }
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a)
            .unwrap()
            .closed_leaf_call(0x1040, 0x100c)
            .is_some()
    };
    assert!(check(None));
    for mutation in [
        (0x2b, 0),
        (0x32, 0xcc),
        (0x33, 0x90),
        (0x36, 0xcc),
        (0x38, 0x90),
        (0x11, 30),
    ] {
        assert!(!check(Some(mutation)), "mutation {mutation:x?}");
    }
}

#[test]
fn closed_leaf_requires_a_witnessed_branch_to_a_body_after_return() {
    use landing_pe::{CODE, image};
    let check = |body: &[u8]| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 16..CODE + 16 + body.len()].copy_from_slice(body);
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a)
            .unwrap()
            .closed_leaf_call(0x1040, 0x1010)
            .is_some()
    };
    // The entry jumps to the test at +7, which alone reaches the
    // increment at +5. The path not taking the initial branch returns.
    let body = [
        0x85, 0xc9, 0x75, 3, 0xc3, 0xff, 0xc0, 0x85, 0xc0, 0x75, 0xfa, 0xc3,
    ];
    assert!(check(&body));
    for (at, value) in [(3, 4), (5, 0x50), (9, 0xeb), (10, 0xfb), (10, 0xfc)] {
        let mut bad = body;
        bad[at] = value;
        assert!(!check(&bad), "mutation {at}");
    }
    // A string scan can end with a back edge only to a previously
    // decoded instruction. The implicit ECX result supplies no pointer.
    let scan = [
        0x66, 0x41, 0x0f, 0x3a, 0x63, 0x00, 0x40, 0x74, 1, 0xc3, 0xeb, 0xf4,
    ];
    assert!(check(&scan));
    let mut interior = scan;
    interior[11] = 0xf5;
    assert!(!check(&interior));
    assert!(!check(&[0x66, 0x0f, 0x3a, 0x63, 0x44, 0x24, 8, 0x40, 0xc3]));
}

#[test]
fn leaf_jump_to_a_later_test_needs_the_exact_body_edge() {
    use landing_pe::{CODE, image};
    let check = |body: &[u8]| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        file[CODE + 16..CODE + 16 + body.len()].copy_from_slice(body);
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a)
            .unwrap()
            .closed_leaf_call(0x1040, 0x1010)
            .is_some()
    };
    // Jump to TEST, then branch back to the first byte of INC.
    let bytes = [0xeb, 2, 0xff, 0xc0, 0x85, 0xc9, 0x75, 0xfa, 0xc3];
    assert!(check(&bytes));
    for (index, value) in [
        (1, 3),
        (2, 0x50),
        (6, 0xeb),
        (7, 0xfb),
        (7, 0xfc),
        (8, 0xcc),
    ] {
        let mut bad = bytes;
        bad[index] = value;
        assert!(!check(&bad), "mutation {index}");
    }
}

#[test]
fn adjacent_discovery_requires_independent_decode_and_clear_padding() {
    use landing_pe::{CODE, image};
    let check = |edit: Option<(usize, u8)>| {
        let mut file = image();
        // The only reference to the preceding leaf comes from the owner.
        file[CODE..CODE + 12]
            .copy_from_slice(&[0xe8, 7, 0, 0, 0, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0xc3]);
        file[CODE + 12..CODE + 19].copy_from_slice(&[0x31, 0xc0, 0xc3, 0xcc, 0x89, 0xc8, 0xc3]);
        if let Some((at, byte)) = edit {
            file[CODE + at] = byte;
        }
        let a = Analyzer::new(&file).unwrap();
        if edit.is_none() {
            assert!(a.discovery().unwrap().lookup(0x100c).is_some());
        }
        Image::new(&a)
            .unwrap()
            .closed_leaf_call(0x1000, 0x1010)
            .is_some()
    };
    assert!(check(None));
    for mutation in [(11, 0x90), (12, 0x50), (14, 0x90), (15, 0x50), (18, 0xcc)] {
        assert!(!check(Some(mutation)), "mutation {mutation:?}");
    }
}

#[test]
fn external_leaf_dispatch_requires_exact_runtime_destinations() {
    use landing_pe::{CODE, image};
    let check = |taken: u8, jump: u8| {
        let mut file = image();
        file[CODE..CODE + 11].fill(0x90);
        // The callee's second arm goes to a separate leaf. Both of its
        // successors must be independently established runtime entries.
        file[CODE + 12..CODE + 22].copy_from_slice(&[0x85, 0xc9, 0x74, 5, 0xe9, 15, 0, 0, 0, 0xc3]);
        file[CODE + 0x24..CODE + 0x2a].copy_from_slice(&[0x85, 0xd2, 0x74, taken, 0xeb, jump]);
        let a = Analyzer::new(&file).unwrap();
        Image::new(&a)
            .unwrap()
            .closed_leaf_call(0x1040, 0x100c)
            .is_some()
    };
    assert!(check(0x18, 0x26));
    assert!(!check(0x19, 0x26));
    assert!(!check(0x18, 0x27));
    assert!(!check(0x18, 0x18));
}
