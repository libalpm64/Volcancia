use super::*;
use volcanica_x64::decode_typed;

fn frame() -> Frame {
    Frame {
        saved: vec![],
        allocation: 64,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    }
}

fn block(begin: u32, bytes: &[u8], edges: &[(EdgeKind, u32)]) -> cfg::Block {
    let mut instructions = vec![];
    let mut at = begin;
    while at - begin < bytes.len() as u32 {
        let instruction = decode_typed(&bytes[(at - begin) as usize..], at).unwrap();
        let len = instruction.len;
        instructions.push(cfg::Located {
            rva: at,
            instruction,
        });
        at += u32::from(len);
    }
    cfg::Block {
        begin_rva: begin,
        end_rva: at,
        edges: edges
            .iter()
            .map(|&(kind, to)| cfg::Edge {
                from_rva: instructions.last().unwrap().rva,
                kind,
                target_rva: Some(i64::from(to)),
                resolution: Resolution::Block,
                target_owner_rva: None,
                slot_rva: None,
            })
            .collect(),
        instructions,
    }
}

fn diamond(rhs: u8) -> cfg::Graph {
    // Both arms define EAX independently before the same three-operand
    // IMUL. The memory operand still uses the unmodified RAX index.
    let blocks = vec![
        block(
            0x1000,
            &[0x85, 0xd2, 0x74, 7],
            &[(EdgeKind::Taken, 0x100b), (EdgeKind::Fallthrough, 0x1004)],
        ),
        block(
            0x1004,
            &[0xb8, 8, 0, 0, 0, 0xeb, 5],
            &[(EdgeKind::Jump, 0x1010)],
        ),
        block(
            0x100b,
            &[0xb8, rhs, 0, 0, 0],
            &[(EdgeKind::Fallthrough, 0x1010)],
        ),
        block(
            0x1010,
            &[0x48, 0x6b, 0xc0, 3, 0x88, 0x4c, 0x04, 0x20, 0xc3],
            &[],
        ),
    ];
    cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1019,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks,
        issues: vec![],
        unvisited: vec![],
        exception: None,
    }
}

#[test]
fn private_index_requires_the_same_element_on_every_path() {
    let g = diamond(8);
    let extent = invariants::Bounds::default()
        .range(&g, 0x1014, true)
        .unwrap();
    assert_eq!(extent, (24, 24));
    let shift = private_singleton(&frame(), 32, 8, 1, extent).unwrap();
    let loc = &g.blocks[3].instructions[1];
    let source = loc.instruction.clone();
    let exact = event(&frame(), loc, shift, 0).unwrap();
    assert_eq!(loc.instruction, source);
    assert_eq!(
        (exact.entry_offset, exact.bytes, exact.read, exact.write),
        (-8, 1, false, true)
    );
    let g = diamond(4);
    let extent = invariants::Bounds::default()
        .range(&g, 0x1014, true)
        .unwrap();
    assert_eq!(extent, (12, 24));
    assert_eq!(private_singleton(&frame(), 32, 8, 1, extent), None);
    let variable = event(&frame(), &g.blocks[3].instructions[1], 0, 24).unwrap();
    assert!(!variable.write);
}

#[test]
fn private_index_width_conversions_require_unsigned_endpoints() {
    let range = |rhs: u8, code: &[u8]| {
        let mut g = diamond(rhs);
        let mut bytes = code.to_vec();
        bytes.extend([0x88, 0x4c, 0x04, 0x20, 0xc3]);
        g.blocks[3] = block(0x1010, &bytes, &[]);
        g.range.end_rva = g.blocks[3].end_rva;
        invariants::Bounds::default().range(&g, 0x1010 + code.len() as u32, true)
    };
    assert_eq!(
        range(3, &[0x48, 0x63, 0xc0, 0x48, 0xd1, 0xe8]),
        Some((1, 4))
    );
    assert_eq!(range(3, &[0x48, 0x98, 0x48, 0xc1, 0xf8, 2]), Some((0, 2)));
    assert_eq!(range(8, &[0xd1, 0xe8, 0x48, 0x98]), Some((4, 4)));
    for op in [&[0x48, 0x98][..], &[0x48, 0x63, 0xc0], &[0xc1, 0xf8, 3]] {
        // Only one predecessor sets the sign bit of EAX.
        let mut g = diamond(8);
        g.blocks[2] = block(
            0x100b,
            &[0xb8, 0, 0, 0, 0x80],
            &[(EdgeKind::Fallthrough, 0x1010)],
        );
        let mut bytes = op.to_vec();
        bytes.extend([0x88, 0x4c, 0x04, 0x20, 0xc3]);
        g.blocks[3] = block(0x1010, &bytes, &[]);
        g.range.end_rva = g.blocks[3].end_rva;
        assert_eq!(
            invariants::Bounds::default().range(&g, 0x1010 + op.len() as u32, true),
            None
        );
    }
    assert_eq!(range(8, &[0xd3, 0xe8]), None); // shift by CL
    assert_eq!(range(8, &[0xc1, 0xe8, 32]), None); // masked count
    assert_eq!(range(8, &[0x48, 0x63, 0x04, 0x24]), None); // unknown stack load
}

#[test]
fn private_index_rejects_clobbers_wrap_and_out_of_frame_elements() {
    let range = |code: &[u8]| {
        let mut g = diamond(8);
        let mut bytes = code.to_vec();
        bytes.extend([0x88, 0x4c, 0x04, 0x20, 0xc3]);
        g.blocks[3] = block(0x1010, &bytes, &[]);
        g.range.end_rva = g.blocks[3].end_rva;
        invariants::Bounds::default().range(&g, 0x1010 + code.len() as u32, true)
    };
    assert_eq!(range(&[0x48, 0x6b, 0xc0, 3, 0xb0, 1]), None);
    assert_eq!(range(&[0x48, 0x6b, 0xc0, 0xff]), None);
    assert_eq!(range(&[0xb8, 0, 0, 0, 0x40, 0x6b, 0xc0, 4]), None);
    assert_eq!(private_singleton(&frame(), 32, 64, 4, (6, 6)), Some(24));
    assert_eq!(private_singleton(&frame(), 32, 64, 4, (7, 7)), None);
    assert_eq!(
        private_singleton(&frame(), 32, 8, 8, (u64::MAX, u64::MAX)),
        None
    );
    assert_eq!(private_singleton(&frame(), -8, 8, 1, (7, 7)), None);
}

#[test]
fn bounded_scalar_source_needs_all_bytes_defined_on_both_arms() {
    // EAX = 4 or 8, then IMUL RAX, RAX, 3. The second IMUL consumes
    // four bytes starting at RSP+44 or RSP+56. Require the entire hull.
    let mut g = diamond(4);
    g.blocks[3] = block(
        0x1010,
        &[0x48, 0x6b, 0xc0, 3, 0x6b, 0x4c, 0x04, 0x20, 3, 0xc3],
        &[],
    );
    g.range.end_rva = g.blocks[3].end_rva;
    let loc = &g.blocks[3].instructions[1];
    assert!(scalar_read(&loc.instruction));
    let range = invariants::Bounds::default()
        .range(&g, loc.rva, true)
        .unwrap();
    let (shift, extra) = private_span(&frame(), 32, 32, 1, range).unwrap();
    let read = event(&frame(), loc, shift, extra).unwrap();
    assert_eq!(
        (read.entry_offset, read.bytes, read.read, read.write),
        (-20, 16, true, false)
    );
    let f = ir::lift_independent(&g).unwrap();
    let write = Access {
        source_rva: 0x1004,
        entry_offset: -20,
        bytes: 16,
        read: false,
        write: true,
        preserves_bytes: false,
    };
    let args = BTreeMap::from([(0x1000, 4)]);
    let mut events = BTreeMap::from([
        (0x1000, vec![]),
        (0x1004, vec![write.clone()]),
        (
            0x100b,
            vec![Access {
                source_rva: 0x100b,
                ..write
            }],
        ),
        (0x1010, vec![read]),
    ]);
    assert!(slots::check(&f, &frame(), &args, &events).is_ok());
    events.get_mut(&0x100b).unwrap()[0].bytes -= 1;
    assert!(slots::check(&f, &frame(), &args, &events).is_err());
    assert_eq!(private_span(&frame(), 32, 32, 1, (12, 29)), None);
    assert_eq!(private_span(&frame(), 32, 32, 1, (24, 12)), None);
}

#[test]
fn scalar_indexed_read_needs_full_private_bytes_and_a_saved_destination() {
    for (prefix, op, width) in [(0xf2, 0x59, 8), (0x66, 0x2f, 8), (0xf3, 0x5c, 4)] {
        let b = block(0x1000, &[prefix, 0x0f, op, 0x44, 0x04, 0x20], &[]);
        let l = &b.instructions[0];
        assert!(scalar_read(&l.instruction));
        let ev = event(&frame(), l, 24, 0).unwrap();
        assert_eq!(
            (ev.read, ev.write, ev.entry_offset, ev.bytes),
            (true, false, -8, width)
        );
        assert!(event(&frame(), l, 32, 0).is_err());
    }
    let bad = block(0x1000, &[0xf2, 0x0f, 0x59, 0x74, 0x04, 0x20], &[]);
    assert!(event(&frame(), &bad.instructions[0], 24, 0).is_err());
    for bytes in [
        &[0xf7, 0x6c, 0x04, 0x20][..], // implicit RDX:RAX product
        &[0xf2, 0x0f, 0x11, 0x44, 0x04, 0x20][..],
        &[0xf2, 0x0f, 0x59, 0xc1],
        &[0xf2, 0x0f, 0x59, 0x44, 0x03, 0x20],
    ] {
        assert!(!scalar_read(&decode_typed(bytes, 0).unwrap()));
    }
}

#[test]
fn negative_displacement_requires_the_entire_private_span() {
    let mut f = frame();
    let span = private_span(&f, -16, 128, 1, (16, 64)).unwrap();
    assert_eq!(span, (16, 48));
    let store = block(0x1000, &[0x0f, 0x11, 0x64, 0x14, 0xf0], &[]);
    let access = event(&f, &store.instructions[0], span.0, span.1).unwrap();
    assert_eq!((access.entry_offset, access.bytes), (-64, 64));
    assert!(!access.write && !access.read);
    assert!(private_span(&f, -16, 128, 1, (15, 64)).is_none());
    assert!(private_span(&f, -16, 128, 1, (16, 65)).is_none());
    assert!(private_span(&f, -16, 128, 8, (2, u64::MAX)).is_none());
    f.saved.push(3);
    assert!(private_span(&f, -16, 128, 1, (16, 72)).is_none());
}

fn split_counter(stop: u8) -> cfg::Graph {
    let mut g = diamond(8);
    // RCX counts bits, R9 indexes bytes, and each pass stores one byte.
    g.blocks = vec![
        block(
            0x1000,
            &[0x31, 0xc9, 0x45, 0x31, 0xc9],
            &[(EdgeKind::Fallthrough, 0x1005)],
        ),
        block(
            0x1005,
            &[
                0x48, 0x83, 0xc1, 8, 0x42, 0x88, 0x44, 0x0c, 0x20, 0x49, 0xff, 0xc1, 0x48, 0x83,
                0xf9, stop, 0x72, 0xee,
            ],
            &[(EdgeKind::Taken, 0x1005), (EdgeKind::Fallthrough, 0x1017)],
        ),
        block(0x1017, &[0xc3], &[]),
    ];
    g.range.end_rva = 0x1018;
    g
}

#[test]
fn early_iterations_keep_distinct_counters_correlated() {
    let g = split_counter(32);
    assert_eq!(
        invariants::Bounds::new(true).early_iterations(&g, 0x1009),
        Some((0, 3))
    );
    assert_eq!(
        invariants::Bounds::new(false).early_iterations(&g, 0x1009),
        None
    );
}

#[test]
fn saturated_iterations_include_late_unknown_indexes() {
    let mut g = split_counter(96);
    // The twelfth iteration is beyond the separate initial states.
    let range = invariants::Bounds::new(true).early_iterations(&g, 0x1009);
    assert!(range.is_none_or(|(lo, hi)| lo == 0 && hi >= 11));
    g.blocks[1].instructions[2].instruction = decode_typed(&[0x4d, 0x89, 0xd1], 0x100e).unwrap();
    assert_eq!(
        invariants::Bounds::new(true).early_iterations(&g, 0x1009),
        None
    );
}

#[test]
fn loop_guard_on_reloaded_counter_keeps_all_store_offsets() {
    let mut g = diamond(8);
    // A dword counter is compared via a sign-extended reload, then read
    // again for the indexed store. The update and guard are separate.
    g.blocks = vec![
        block(
            0x1000,
            &[0xc7, 0x44, 0x24, 0x20, 0, 0, 0, 0, 0xeb, 0x0a],
            &[(EdgeKind::Jump, 0x1014)],
        ),
        block(
            0x100a,
            &[0x8b, 0x44, 0x24, 0x20, 0xff, 0xc0, 0x89, 0x44, 0x24, 0x20],
            &[(EdgeKind::Fallthrough, 0x1014)],
        ),
        block(
            0x1014,
            &[
                0x48, 0x63, 0x44, 0x24, 0x20, 0x48, 0x83, 0xf8, 4, 0x73, 0x0b,
            ],
            &[(EdgeKind::Taken, 0x102a), (EdgeKind::Fallthrough, 0x101f)],
        ),
        block(
            0x101f,
            &[
                0x48, 0x63, 0x4c, 0x24, 0x20, 0x88, 0x44, 0x0c, 0x28, 0xeb, 0xe0,
            ],
            &[(EdgeKind::Jump, 0x100a)],
        ),
        block(0x102a, &[0xc3], &[]),
    ];
    g.range.end_rva = 0x102b;
    assert_eq!(
        invariants::Bounds::new(true).early_iterations(&g, 0x1024),
        Some((0, 3))
    );
}
