use super::*;
use crate::cfg::{CodeRange, Edge, Origin};
use crate::x64::decode_typed;

fn block(start: u32, bytes: &[u8]) -> Block {
    let mut pc = start;
    let mut instructions = vec![];
    while let Some(rest) = bytes.get((pc - start) as usize..)
        && !rest.is_empty()
    {
        let instruction = decode_typed(rest, pc).unwrap();
        let rva = pc;
        pc += u32::from(instruction.len);
        instructions.push(Located { rva, instruction });
    }
    Block {
        begin_rva: start,
        end_rva: pc,
        instructions,
        edges: vec![],
    }
}

fn dispatch(extra: &[u8]) -> Graph {
    // lea rdx,[image]; add ecx,1; cmp ecx,7; ja default
    let mut code = vec![0x48, 0x8d, 0x15, 0xf9, 0xef, 0xff, 0xff, 0x83, 0xc1, 1];
    code.extend(extra);
    code.extend([0x83, 0xf9, 7, 0x77, 0x30]);
    let mut guard = block(0x1000, &code);
    let body = block(
        guard.end_rva,
        &[
            0x44, 0x8b, 0x84, 0x8a, 0x80, 0x10, 0, 0, 0x4c, 0x03, 0xc2, 0x41, 0xff, 0xe0,
        ],
    );
    guard.edges.push(Edge {
        from_rva: guard.end_rva - 2,
        kind: EdgeKind::Fallthrough,
        target_rva: Some(body.begin_rva.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    });
    Graph {
        range: CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1100,
            unwind_rva: None,
        },
        origin: Origin::Runtime,
        exception: None,
        blocks: vec![guard, body],
        issues: vec![],
        unvisited: vec![],
    }
}

#[test]
fn hoisted_base_requires_an_unbroken_guard() {
    let g = dispatch(&[]);
    let b = &g.blocks[1];
    let p = image_dispatch(&g, b, &BTreeSet::new()).unwrap();
    assert_eq!(
        (p.slots, p.table, p.image_load, p.branch),
        (8, 0x1080, Some(b.begin_rva), Some(b.begin_rva - 2))
    );
    assert!(image_dispatch(&g, b, &BTreeSet::from([b.begin_rva])).is_none());
    for bytes in [
        &[0xb2, 1][..],
        &[0x89, 0xca],
        &[0xf7, 0xe1],
        &[0x48, 0x8b, 0xc9],
    ] {
        let g = dispatch(bytes);
        assert!(image_dispatch(&g, &g.blocks[1], &BTreeSet::new()).is_none());
    }
}

#[test]
fn scheduled_image_load_tracks_both_registers() {
    let prove = |setup: &[u8], local: bool| {
        let mut g = dispatch(&[]);
        let start = g.blocks[1].begin_rva;
        let mut code = Vec::new();
        if local {
            code.extend([0x48, 0x8d, 0x15]);
            code.extend((-(start as i32 + 7)).to_le_bytes());
        }
        code.extend(setup);
        // mov r8d,[rdx+rax*4+1080h]; add r8,rdx; jmp r8
        code.extend([
            0x44, 0x8b, 0x84, 0x82, 0x80, 0x10, 0, 0, 0x4c, 0x03, 0xc2, 0x41, 0xff, 0xe0,
        ]);
        g.blocks[1] = block(start, &code);
        image_dispatch(&g, &g.blocks[1], &BTreeSet::new())
    };
    for local in [false, true] {
        // Either copy or sign extend the guarded ECX, then spill XMM6.
        for copy in [
            &[0x89, 0xc8][..],
            &[0x48, 0x63, 0xc1],
            &[0x89, 0xc8, 0x48, 0x98],
        ] {
            let mut setup = copy.to_vec();
            setup.extend([0x0f, 0x29, 0x74, 0x24, 0x20]);
            let p = prove(&setup, local).unwrap();
            assert_eq!((p.table, p.slots), (0x1080, 8));
            for clobber in [
                &[0xb2, 1][..],
                &[0x88, 0xcc],
                &[0xff, 0xc0],
                &[0xf7, 0xe1],
                &[0xe8, 0, 0, 0, 0],
            ] {
                let mut changed = setup.clone();
                changed.extend(clobber);
                assert!(prove(&changed, local).is_none(), "{changed:?}");
            }
        }
        assert!(prove(&[0x48, 0x63, 0xc3], local).is_none());
    }
}

#[test]
fn image_base_crosses_only_checked_single_entry_edges() {
    let mut g = dispatch(&[]);
    let mut guard = g.blocks.remove(0);
    let mut base = block(guard.begin_rva, &[0x48, 0x8d, 0x15, 0xf9, 0xef, 0xff, 0xff]);
    guard.begin_rva = base.end_rva;
    guard.instructions.remove(0);
    base.edges.push(Edge {
        from_rva: base.begin_rva,
        kind: EdgeKind::Fallthrough,
        target_rva: Some(guard.begin_rva.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    });
    g.blocks.insert(0, guard);
    g.blocks.insert(0, base);
    let roots = BTreeSet::new();
    let b = &g.blocks[2];
    assert!(image_dispatch(&g, b, &roots).is_none());
    let proof = guarded_image(&g, b, &roots, |_| true).unwrap();
    assert_eq!((proof.table, proof.slots), (0x1080, 8));
    for pc in [0x1000, 0x1007] {
        assert!(guarded_image(&g, b, &roots, |p| p.begin_rva != pc).is_none());
    }
    assert!(guarded_image(&g, b, &BTreeSet::from([0x1007]), |_| true).is_none());
    let extra = g.blocks[0].edges[0].clone();
    g.blocks[0].edges.push(extra);
    assert!(guarded_image(&g, &g.blocks[2], &roots, |_| true).is_none());
    g.blocks[0].edges.pop();
    g.blocks[1].instructions[0].instruction = decode_typed(&[0x83, 0xc2, 1], 0x1007).unwrap();
    assert!(guarded_image(&g, &g.blocks[2], &roots, |_| true).is_none());
}

#[test]
fn shifted_selector_requires_a_definite_dword_write() {
    let proved = |code: &[u8]| small_dword_index(&block(0x1000, code).instructions, 0);
    assert!(proved(&[0xd1, 0xf8])); // sar eax,1
    assert!(proved(&[0xc1, 0xe8, 3, 0x40, 0xb5, 1])); // shr eax,3 then mov bpl,1
    assert!(proved(&[0x0f, 0xac, 0xc8, 2])); // shrd eax,ecx,2
    assert!(!proved(&[0xc1, 0xe8, 32]));
    assert!(!proved(&[0xd3, 0xf8]));
    assert!(!proved(&[0x48, 0xd1, 0xf8]));
    assert!(!proved(&[0x66, 0xd1, 0xf8]));
}

#[test]
fn predecessor_width_stops_at_alternate_entries_and_clobbers() {
    let mut g = dispatch(&[]);
    let mut base = block(0x1000, &[0x83, 0xc1, 1, 0x75, 0x20]);
    base.edges.push(Edge {
        from_rva: 0x1003,
        kind: EdgeKind::Fallthrough,
        target_rva: Some(0x1005),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    });
    g.blocks = vec![base, block(0x1005, &[0x83, 0xf9, 7, 0x77, 0x30])];
    let check = |g: &Graph, roots: &BTreeSet<u32>| {
        predecessor_width(
            g,
            roots,
            (&g.blocks[1], false),
            Index { reg: 1, bits: 64 },
            &|_| true,
        )
    };
    let roots = BTreeSet::new();
    assert_eq!(check(&g, &roots), Some((8, 0x1005, Some(0x1008))));
    assert!(check(&g, &BTreeSet::from([0x1005])).is_none());
    let extra = g.blocks[0].edges[0].clone();
    g.blocks[0].edges.push(extra);
    assert!(check(&g, &roots).is_none());
    g.blocks[0].edges.pop();
    g.blocks[1] = block(0x1005, &[0x48, 0x89, 0xd1, 0x83, 0xf9, 7, 0x77, 0x30]);
    assert!(check(&g, &roots).is_none());
}

#[test]
fn joined_image_base_requires_every_path_to_establish_the_same_address() {
    let mut g = dispatch(&[0x90; 9]);
    let edge = |from_rva, kind, to: u32| Edge {
        from_rva,
        kind,
        target_rva: Some(to.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    let mut head = block(0x1000, &[0x48, 0x8d, 0x15, 0xf9, 0xef, 0xff, 0xff, 0x74, 7]);
    head.edges.push(edge(0x1007, EdgeKind::Taken, 0x1010));
    head.edges.push(edge(0x1007, EdgeKind::Fallthrough, 0x1009));
    let mut reload = block(0x1009, &[0x48, 0x8d, 0x15, 0xf0, 0xef, 0xff, 0xff]);
    reload
        .edges
        .push(edge(0x1009, EdgeKind::Fallthrough, 0x1010));
    let mut guard = block(0x1010, &[0x83, 0xc1, 1, 0x83, 0xf9, 7, 0x77, 0x30]);
    assert_eq!(guard.end_rva, g.blocks[1].begin_rva);
    guard.edges = g.blocks[0].edges.clone();
    g.blocks.splice(..1, [head, reload, guard]);
    let check = |g: &Graph| guarded_image(g, &g.blocks[3], &BTreeSet::new(), |_| true);
    let proof = check(&g).unwrap();
    assert_eq!((proof.slots, proof.table), (8, 0x1080));
    assert!(guarded_image(&g, &g.blocks[3], &BTreeSet::from([0x1010]), |_| true).is_none());
    for i in 0..=1 {
        let pc = g.blocks[i].begin_rva;
        assert!(guarded_image(&g, &g.blocks[3], &BTreeSet::new(), |b| b.begin_rva != pc).is_none());
        let saved = g.blocks[i].instructions[0].clone();
        g.blocks[i].instructions[0].instruction =
            decode_typed(&[0x48, 0x8d, 0x15, 1, 0, 0, 0], pc).unwrap();
        assert!(check(&g).is_none());
        g.blocks[i].instructions[0].instruction = decode_typed(&[0xba, 1, 0, 0, 0], pc).unwrap();
        assert!(check(&g).is_none());
        g.blocks[i].instructions[0] = saved;
    }
}

#[test]
fn inline_selector_uses_unsigned_field_width_and_masked_shift() {
    let slots = |code: &[u8]| finite_selector(0, &block(0x1000, code).instructions);
    // movzx ecx, byte ptr [rdx] / mov rax, rcx / shr rax, 6
    assert_eq!(
        slots(&[0x0f, 0xb6, 0x0a, 0x48, 0x89, 0xc8, 0x48, 0xc1, 0xe8, 6]),
        Some((4, 0x1000, None))
    );
    assert_eq!(
        slots(&[0x0f, 0xb7, 2, 0xc1, 0xe8, 0x28]),
        Some((256, 0x1000, None))
    );
    assert_eq!(
        slots(&[0x83, 0xe0, 0x3f, 0xc1, 0xe8, 3]),
        Some((8, 0x1000, None))
    );
    for tail in [
        &[0xc1, 0xf8, 6][..],
        &[0xd3, 0xe8],
        &[0xc1, 0xe8, 32],
        &[0xb0, 0xff],
        &[0x89, 0xd0],
    ] {
        assert_eq!(slots(&[&[0x0f, 0xb6, 2][..], tail].concat()), None);
    }
    assert_eq!(slots(&[0x48, 0x83, 0xe0, 0xff, 0x48, 0xc1, 0xe8, 6]), None);
}

#[test]
fn unsigned_guard_rejects_negative_sign_extended_indices() {
    // The guard compares ECX with 7. Negative signed dwords take JA.
    let g = dispatch(&[0x48, 0x63, 0x08, 0x0f, 0x29, 0x44, 0x24, 0x20]);
    assert_eq!(
        image_dispatch(&g, &g.blocks[1], &BTreeSet::new())
            .unwrap()
            .slots,
        8
    );
    for code in [
        &[0x48, 0x63, 0x08, 0x66, 0x89, 0xc1][..],
        &[0x48, 0x63, 0x08, 0x48, 0x89, 0xc1],
        &[0x48, 0x63, 0x08, 0x0f, 0x95, 0xc5],
    ] {
        let g = dispatch(code);
        assert!(image_dispatch(&g, &g.blocks[1], &BTreeSet::new()).is_none());
    }
}

#[test]
fn loop_carried_base_needs_a_seed_and_all_backedges() {
    let mut g = dispatch(&[0x90; 4]);
    let mut guard = g.blocks.remove(0);
    // Materialize RDX once, then spin on EAX before the range guard.
    let mut base = block(0x1000, &[0x48, 0x8d, 0x15, 0xf9, 0xef, 0xff, 0xff]);
    let mut cycle = block(0x1007, &[0xff, 0xc8, 0x75, 0xfc]);
    guard.begin_rva = cycle.end_rva;
    guard.instructions =
        block(guard.begin_rva, &[0x83, 0xc1, 1, 0x83, 0xf9, 7, 0x77, 0x30]).instructions;
    let edge = |from_rva, kind, target| Edge {
        from_rva,
        kind,
        target_rva: Some(target),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    base.edges.push(edge(0x1000, EdgeKind::Fallthrough, 0x1007));
    cycle.edges.push(edge(0x1009, EdgeKind::Taken, 0x1007));
    cycle
        .edges
        .push(edge(0x1009, EdgeKind::Fallthrough, 0x100b));
    g.blocks.splice(0..0, [base, cycle, guard]);
    let check = |g: &Graph, roots: &BTreeSet<u32>| guarded_image(g, &g.blocks[3], roots, |_| true);
    let roots = BTreeSet::new();
    assert_eq!(check(&g, &roots).unwrap().slots, 8);
    assert!(check(&g, &BTreeSet::from([0x1007])).is_none());
    g.blocks[1].instructions[0] = block(0x1007, &[0xff, 0xca]).instructions.remove(0);
    assert!(check(&g, &roots).is_none());
    g.blocks[1].instructions[0] = block(0x1007, &[0xff, 0xc8]).instructions.remove(0);
    g.blocks[0].edges.clear();
    assert!(check(&g, &roots).is_none());
}

#[test]
fn scheduled_dispatch_preserves_offset_base_and_target() {
    let check = |between: &[u8], after: &[u8]| {
        let mut g = dispatch(&[]);
        let mut code = vec![0x44, 0x8b, 0x84, 0x8a, 0x80, 0x10, 0, 0];
        code.extend(between);
        code.extend([0x4c, 0x03, 0xc2]);
        code.extend(after);
        code.extend([0x41, 0xff, 0xe0]);
        g.blocks[1] = block(g.blocks[1].begin_rva, &code);
        image_dispatch(&g, &g.blocks[1], &BTreeSet::new())
    };
    assert_eq!(check(&[0x31, 0xc0], &[0x31, 0xff]).unwrap().slots, 8);
    assert!(check(&[0x31, 0xd2], &[]).is_none());
    assert!(check(&[0x44, 0x89, 0xc0], &[]).is_none());
    assert!(check(&[], &[0x45, 0x31, 0xc0]).is_none());
    assert!(check(&[], &[0x4c, 0x89, 0xc0]).is_none());
}

#[test]
fn switch_width_evidence_distinguishes_shift_dependencies() {
    let check = |bytes: &[u8]| {
        let b = block(0x1000, bytes);
        let mut shifted = false;
        let proof = bound_with_evidence(
            Index { reg: 0, bits: 64 },
            &[],
            Some((&b, false)),
            &mut shifted,
            false,
        );
        (proof.map(|p| p.0), shifted)
    };
    // sar eax,1 and cmp eax,7 supply an eight-way unsigned guard.
    assert_eq!(
        check(&[0xd1, 0xf8, 0x83, 0xf8, 7, 0x77, 5]),
        (Some(8), true)
    );
    // A later independent write terminates the backwards proof.
    assert_eq!(
        check(&[0xd1, 0xf8, 0x89, 0xd0, 0x83, 0xf8, 7, 0x77, 5]),
        (Some(8), false)
    );
    assert_eq!(check(&[0xd3, 0xf8, 0x83, 0xf8, 7, 0x77, 5]).0, None);
}

#[test]
fn inherited_switch_base_needs_one_verified_source_and_no_bypass() {
    let mut g = dispatch(&[]);
    g.range.begin_rva = 0xff0;
    g.blocks[0].instructions.remove(0);
    g.blocks[0].begin_rva = 0x1007;
    // The predecessor materializes the image base and dispatches via RAX.
    let mut src = block(0xff0, &[0x48, 0x8d, 0x15, 9, 0xf0, 0xff, 0xff, 0xff, 0xe0]);
    src.edges.push(Edge {
        from_rva: 0xff7,
        kind: EdgeKind::Jump,
        resolution: Resolution::Indirect,
        target_owner_rva: None,
        target_rva: None,
        slot_rva: None,
    });
    g.blocks.insert(0, src);
    let roots = BTreeSet::from([0x1007]);
    let sources = std::collections::BTreeMap::from([(0x1007, 0xff7)]);
    let prove = |g: &Graph| guarded_image_from_cases(g, &g.blocks[2], &roots, |_| true, &sources);
    assert!(image_dispatch(&g, &g.blocks[2], &roots).is_none());
    assert_eq!(prove(&g).unwrap().slots, 8);
    assert!(
        guarded_image_from_cases(&g, &g.blocks[2], &roots, |p| p.begin_rva != 0xff0, &sources)
            .is_none()
    );
    let saved = std::mem::replace(
        &mut g.blocks[0].instructions[0].instruction,
        decode_typed(&[0x89, 0xca], 0xff0).unwrap(),
    );
    assert!(prove(&g).is_none());
    g.blocks[0].instructions[0].instruction = saved;
    g.blocks[0].edges[0].target_rva = Some(0x1007);
    assert!(prove(&g).is_none());
    g.blocks[0].edges[0].target_rva = None;
    let mut middle = block(0xff9, &[0xff, 0xe0]);
    middle.edges.push(Edge {
        from_rva: 0xff9,
        kind: EdgeKind::Jump,
        resolution: Resolution::Indirect,
        target_owner_rva: None,
        target_rva: None,
        slot_rva: None,
    });
    g.blocks.insert(1, middle);
    let roots = BTreeSet::from([0xff9, 0x1007]);
    let nested = std::collections::BTreeMap::from([(0xff9, 0xff7), (0x1007, 0xff9)]);
    assert!(guarded_image_from_cases(&g, &g.blocks[3], &roots, |_| true, &nested).is_some());
    let cycle = std::collections::BTreeMap::from([(0xff9, 0xff9), (0x1007, 0xff9)]);
    assert!(guarded_image_from_cases(&g, &g.blocks[3], &roots, |_| true, &cycle).is_none());
}

#[test]
fn guarded_small_signed_and_unsigned_sources() {
    for op in [0xbe, 0xbf, 0xb6, 0xb7] {
        let g = dispatch(&[0x48, 0x0f, op, 0x08]);
        assert_eq!(
            image_dispatch(&g, &g.blocks[1], &BTreeSet::new())
                .unwrap()
                .slots,
            8
        );
        let g = dispatch(&[0x48, 0x0f, op, 0x08, 0x66, 0x89, 0xc1]);
        assert!(image_dispatch(&g, &g.blocks[1], &BTreeSet::new()).is_none());
    }
}

#[test]
fn shared_relative_table_checks_every_guard_and_uses_the_widest() {
    let mut g = dispatch(&[]);
    // JA default, or JB dispatch from the other predecessor. The
    // dword self-copy in the dispatch clears unknown upper bits.
    let body = block(
        0x1010,
        &[
            0x89, 0xc9, 0x48, 0x8d, 0x15, 0x67, 0, 0, 0, 0x48, 0x63, 0x0c, 0x8a, 0x48, 0x01, 0xd1,
            0xff, 0xe1,
        ],
    );
    let mut left = block(0x100b, &[0x83, 0xf9, 7, 0x77, 0x30]);
    let mut right = block(0x1030, &[0x83, 0xf9, 10, 0x72, 0xdb]);
    let edge = |from_rva, kind| Edge {
        from_rva,
        kind,
        target_rva: Some(0x1010),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    left.edges.push(edge(0x100e, EdgeKind::Fallthrough));
    right.edges.push(edge(0x1033, EdgeKind::Taken));
    g.blocks = vec![left, body, right];
    let verify = |g: &Graph| guarded_relative(g, &g.blocks[1], &BTreeSet::new(), |_| true);
    let proof = verify(&g).unwrap();
    assert_eq!(
        (proof.table, proof.slots, proof.branch),
        (0x1080, 10, Some(0x1033))
    );
    assert!(guarded_relative(&g, &g.blocks[1], &BTreeSet::from([0x1010]), |_| true).is_none());
    assert!(
        guarded_relative(&g, &g.blocks[1], &BTreeSet::new(), |b| b.begin_rva
            != 0x100b)
        .is_none()
    );
    for bytes in [
        [0x83, 0xf8, 10, 0x72, 0xdb],
        [0x83, 0xf9, 10, 0x73, 0xdb],
        [0x83, 0xf9, 10, 0x72, 0xdc],
    ] {
        g.blocks[2].instructions = block(0x1030, &bytes).instructions;
        assert!(verify(&g).is_none());
    }
}
