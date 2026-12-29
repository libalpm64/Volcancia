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
    switch_with_guard(&code)
}

fn switch_with_guard(code: &[u8]) -> Graph {
    let mut guard = block(0x1000, code);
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

fn reloaded_dispatch(copy: bool, first: i32, second: i32, add: u8) -> Graph {
    let mut g = dispatch(&[]);
    let start = g.blocks[1].begin_rva;
    let mut bytes = Vec::new();
    if copy {
        bytes.extend([0x89, 0xc8]); // mov eax,ecx
    }
    // Load the RVA into EDX, overwriting the first base.
    bytes.extend([0x48, 0x8d, 0x15]);
    bytes.extend((first - (start as i32 + bytes.len() as i32 + 4)).to_le_bytes());
    bytes.extend([0x8b, 0x94, if copy { 0x82 } else { 0x8a }, 0x80, 0x10, 0, 0]);
    // Reload the base into RAX, add to RDX, and jump via RDX.
    bytes.extend([0x48, 0x8d, 0x05]);
    bytes.extend((second - (start as i32 + bytes.len() as i32 + 4)).to_le_bytes());
    bytes.extend([0x48, 0x03, add, 0xff, 0xe2]);
    g.blocks[1] = block(start, &bytes);
    g
}

#[test]
fn reloaded_dispatch_tracks_direct_and_copied_dword_indices() {
    for copy in [false, true] {
        let g = reloaded_dispatch(copy, 0, 0, 0xd0);
        let b = &g.blocks[1];
        let p = image_dispatch(&g, b, &BTreeSet::new()).unwrap();
        let load = b.begin_rva + if copy { 9 } else { 7 };
        assert_eq!(
            (p.slots, p.table, p.image_load, p.branch),
            (8, 0x1080, Some(load), Some(b.begin_rva - 2))
        );
        assert!(image_dispatch(&g, b, &BTreeSet::from([b.begin_rva])).is_none());
    }
}

#[test]
fn reloaded_dispatch_requires_two_exact_bases_and_a_full_index_bound() {
    for (first, second, add) in [(1, 0, 0xd0), (0, 1, 0xd0), (0, 0, 0xd1)] {
        let g = reloaded_dispatch(false, first, second, add);
        assert!(image_dispatch(&g, &g.blocks[1], &BTreeSet::new()).is_none());
    }
    // Keep the comparison and branch. Remove the dword producer, so
    // the comparison cannot establish the upper half of RCX.
    let mut g = reloaded_dispatch(false, 0, 0, 0xd0);
    let mut guard = block(0x100a, &[0x83, 0xf9, 7, 0x77, 0x30]);
    guard.edges = g.blocks[0].edges.clone();
    g.blocks[0] = guard;
    assert!(image_dispatch(&g, &g.blocks[1], &BTreeSet::new()).is_none());
}

fn base_accumulator(g: &mut Graph, add: &[u8], tail: &[u8]) {
    // mov r8d,[rdx+rcx*4+0x1080]; add rdx,r8; ...; jmp rdx
    let mut bytes = vec![0x44, 0x8b, 0x84, 0x8a, 0x80, 0x10, 0, 0];
    bytes.extend(add);
    bytes.extend(tail);
    bytes.extend([0xff, 0xe2]);
    g.blocks[1] = block(g.blocks[1].begin_rva, &bytes);
}

#[test]
fn image_sum_allows_reusing_the_rva_temporary() {
    let mut g = dispatch(&[]);
    base_accumulator(&mut g, &[0x49, 0x03, 0xd0], &[0x45, 0x33, 0xc0]);
    let b = &g.blocks[1];
    let p = image_dispatch(&g, b, &BTreeSet::new()).unwrap();
    assert_eq!(
        (p.table, p.slots, p.image_load, p.branch),
        (0x1080, 8, Some(b.begin_rva), Some(b.begin_rva - 2))
    );
    assert!(image_dispatch(&g, b, &BTreeSet::from([b.begin_rva])).is_none());
}

#[test]
fn image_sum_rejects_clobbers_and_wrong_operands() {
    let add = &[0x49, 0x03, 0xd0][..];
    for (sum, tail) in [
        (&[0x41, 0x03, 0xd0][..], &[][..]),           // truncated sum
        (&[0x49, 0x03, 0xd1], &[]),                   // unrelated RVA
        (&[0x45, 0x33, 0xc0, 0x49, 0x03, 0xd0], &[]), // overwritten load
        (add, &[0x33, 0xd2]),                         // overwritten target
        (add, &[0xb2, 0x01]),                         // low byte of target
    ] {
        let mut g = dispatch(&[]);
        base_accumulator(&mut g, sum, tail);
        assert!(image_dispatch(&g, &g.blocks[1], &BTreeSet::new()).is_none());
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

#[test]
fn masked_image_selector_covers_the_base_and_sign_extension() {
    let check = |selector: &[u8]| {
        let g = dispatch(&[]);
        let mut bytes = vec![0x4c, 0x8d, 0x25, 0xf9, 0xef, 0xff, 0xff]; // lea r12,[image]
        bytes.extend(selector);
        bytes.extend([
            0x48, 0x98, // cdqe
            0x41, 0x8b, 0x84, 0x84, 0x80, 0x10, 0, 0, // mov eax,[r12+rax*4+0x1080]
            0x49, 0x03, 0xc4, 0xff, 0xe0,
        ]); // add rax,r12 / jmp rax
        image_dispatch(&g, &block(0x1000, &bytes), &BTreeSet::new())
    };
    let p = check(&[0x83, 0xe0, 7]).unwrap();
    assert_eq!(
        (p.table, p.slots, p.producer, p.branch),
        (0x1080, 8, 0x1000, None)
    );
    for invalid in [
        &[][..],
        &[0x24, 7], // and al,7 leaves bits 8..31 unbounded
        &[0x83, 0xe0, 0xff],
        &[0x83, 0xe0, 7, 0xb4, 1],
        &[0x83, 0xe0, 7, 0x41, 0xb4, 1], // partial base write
        &[0x83, 0xe0, 7, 0x48, 0xff, 0xc0],
    ] {
        assert!(check(invalid).is_none(), "{invalid:x?}");
    }
}

#[test]
fn guarded_stack_reload_matches_slot_width_base_and_branch() {
    let check = |cmp: &[u8], between: &[u8], load: &[u8], extra_entry: bool| {
        let mut g = dispatch(&[]);
        let mut guard = block(0x1000, &[cmp, &[0x77, 0x40]].concat());
        let at = guard.end_rva;
        let mut lea = vec![0x48, 0x8d, 0x15];
        lea.extend((0u32.wrapping_sub(at + 7)).to_le_bytes());
        let body = block(
            at,
            &[
                lea.as_slice(),
                between,
                load,
                &[
                    0x44, 0x8b, 0x84, 0x8a, 0x80, 0x10, 0, 0, 0x4c, 0x03, 0xc2, 0x41, 0xff, 0xe0,
                ],
            ]
            .concat(),
        );
        guard.edges.push(Edge {
            from_rva: at - 2,
            kind: EdgeKind::Fallthrough,
            target_rva: Some(at.into()),
            resolution: Resolution::Block,
            target_owner_rva: None,
            slot_rva: None,
        });
        g.blocks = vec![guard, body];
        let roots = if extra_entry {
            BTreeSet::from([at])
        } else {
            BTreeSet::new()
        };
        image_dispatch(&g, &g.blocks[1], &roots).map(|p| (p.slots, p.producer, p.branch))
    };
    let cmp = &[0x48, 0x83, 0x7c, 0x24, 0x30, 7];
    let load = &[0x48, 0x8b, 0x4c, 0x24, 0x30];
    assert_eq!(
        check(cmp, &[], load, false),
        Some((8, 0x1000, Some(0x1006)))
    );
    assert!(check(&cmp[1..], &[], &load[1..], false).is_some());
    assert!(check(&cmp[1..], &[], load, false).is_none());
    assert!(check(cmp, &[], &load[1..], false).is_none());
    assert!(check(cmp, &[], &[0x48, 0x8b, 0x4c, 0x24, 0x38], false).is_none());
    assert!(check(cmp, &[0x89, 0x44, 0x24, 0x30], load, false).is_none());
    assert!(check(cmp, &[0x48, 0x83, 0xec, 8], load, false).is_none());
    assert!(check(cmp, &[], load, true).is_none());
}

fn split_loop_dispatch() -> Graph {
    let mut g = dispatch(&[]);
    // Both paths compare EAX before CDQE. Only the first path
    // materializes the image base before the alignment NOP.
    let edge = |from_rva, kind, target| Edge {
        from_rva,
        kind,
        target_rva: Some(target),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    let mut first = block(0x1000, &[0x83, 0xf8, 6, 0x77, 0x3b]);
    first
        .edges
        .push(edge(0x1003, EdgeKind::Fallthrough, 0x1005));
    let mut prefix = block(0x1005, &[0x48, 0x8d, 0x15, 0xf4, 0xef, 0xff, 0xff, 0x90]);
    prefix
        .edges
        .push(edge(0x100c, EdgeKind::Fallthrough, 0x100d));
    let body = block(
        0x100d,
        &[
            0x48, 0x98, 0x8b, 0x8c, 0x82, 0x80, 0x10, 0, 0, 0x48, 0x03, 0xca, 0xff, 0xe1,
        ],
    );
    let mut back = block(0x1030, &[0x83, 0xf8, 6, 0x76, 0xd8]);
    back.edges.push(edge(0x1033, EdgeKind::Taken, 0x100d));
    g.blocks = vec![first, prefix, body, back];
    g
}

#[test]
fn switch_replay_requires_both_guards_through_alignment() {
    let mut g = split_loop_dispatch();
    let check = |g: &Graph| joined_image(g, &g.blocks[2], &BTreeSet::new(), |_| true, |r| r == 2);
    let p = check(&g).unwrap();
    assert_eq!((p.table, p.slots), (0x1080, 7));
    assert!(check(&g).unwrap().branch.is_some());
    for pc in [0x1000, 0x1005, 0x100d, 0x1030] {
        assert!(
            joined_image(
                &g,
                &g.blocks[2],
                &BTreeSet::new(),
                |b| b.begin_rva != pc,
                |r| r == 2
            )
            .is_none()
        );
    }
    for pc in [0x1005, 0x100d] {
        assert!(
            joined_image(
                &g,
                &g.blocks[2],
                &BTreeSet::from([pc]),
                |_| true,
                |r| r == 2
            )
            .is_none()
        );
    }
    g.blocks[3].instructions = block(0x1030, &[0x83, 0xf8, 9, 0x76, 0xd8]).instructions;
    assert_eq!(check(&g).unwrap().slots, 10);
}

#[test]
fn switch_replay_rejects_clobbered_selector_or_extra_entry() {
    let mut g = split_loop_dispatch();
    let fails =
        |g: &Graph| joined_image(g, &g.blocks[2], &BTreeSet::new(), |_| true, |r| r == 2).is_none();
    let edge = g.blocks[0].edges[0].clone();
    g.blocks[0].edges.push(edge);
    assert!(fails(&g));
    g.blocks[0].edges.pop();
    g.blocks[1].instructions =
        block(0x1005, &[0x48, 0x8d, 0x05, 0xf4, 0xef, 0xff, 0xff, 0x90]).instructions;
    assert!(fails(&g));
    let mut g = split_loop_dispatch();
    g.blocks[3].instructions = block(0x1030, &[0x83, 0xf8, 6, 0x77, 0xd8]).instructions;
    assert!(fails(&g));
}

// mov r15d,edx; mov rsi,rcx; mov r12d,edx; call other
fn copied_switch(between: &[u8], after: &[u8]) -> Graph {
    let mut entry = block(
        0x1000,
        &[
            &[0x41, 0x89, 0xd7][..],
            between,
            &[0x41, 0x89, 0xd4, 0xe8, 0, 2, 0, 0],
        ]
        .concat(),
    );
    let mut guard = block(
        entry.end_rva,
        &[after, &[0x41, 0x83, 0xff, 7, 0x77, 0x30]].concat(),
    );
    // lea rax,[rip+0x80]; movsxd rcx,[rax+r12*4]; add rcx,rax; jmp rcx
    let body = block(
        guard.end_rva,
        &[
            0x48, 0x8d, 5, 0x80, 0, 0, 0, 0x4a, 0x63, 0x0c, 0xa0, 0x48, 1, 0xc1, 0xff, 0xe1,
        ],
    );
    let mut g = dispatch(&[]);
    let mut edge = g.blocks[0].edges[0].clone();
    edge.from_rva = guard.end_rva - 2;
    edge.target_rva = Some(body.begin_rva.into());
    guard.edges.push(edge.clone());
    edge.from_rva = entry.end_rva - 5;
    edge.kind = EdgeKind::Continuation;
    edge.target_rva = Some(guard.begin_rva.into());
    entry.edges.push(edge);
    g.blocks = vec![entry, guard, body];
    g
}

#[test]
fn copied_win64_switch_requires_both_unmodified_copies() {
    let check = |g: &Graph| win64_copied_relative(g, &g.blocks[2], &BTreeSet::new(), |_, _| true);
    let g = copied_switch(&[0x48, 0x89, 0xce], &[0x31, 0xd2]);
    let b = &g.blocks[2];
    assert!(guarded_relative(&g, b, &BTreeSet::new(), |_| true).is_none());
    let p = check(&g).unwrap();
    assert_eq!(
        (p.slots, p.table, p.branch),
        (8, b.begin_rva + 7 + 0x80, Some(b.begin_rva - 2))
    );
    for bytes in [&[0xb6, 0xff][..], &[0x31, 0xd2], &[0xe8, 0, 2, 0, 0]] {
        assert!(check(&copied_switch(bytes, &[])).is_none());
    }
    for bytes in [
        &[0x41, 0xb4, 1][..],
        &[0x41, 0xb7, 1],
        &[0x49, 0x87, 0xc4],
        &[0x45, 0x31, 0xff],
    ] {
        assert!(check(&copied_switch(&[], bytes)).is_none());
    }
}

#[test]
fn copied_win64_switch_rejects_bypass_paths() {
    let mut g = copied_switch(&[], &[]);
    let guard = g.blocks[1].begin_rva;
    for root in [guard, g.blocks[2].begin_rva] {
        assert!(
            win64_copied_relative(&g, &g.blocks[2], &BTreeSet::from([root]), |_, _| true).is_none()
        );
    }
    for pc in [0x1003, guard, guard + 1, g.blocks[2].begin_rva] {
        assert!(
            win64_copied_relative(&g, &g.blocks[2], &BTreeSet::new(), |lo, hi| !(lo..hi)
                .contains(&pc))
            .is_none()
        );
    }
    let mut bad = block(0x1080, &[0x41, 0xff, 0xc4, 0xe9, 0x83, 0xff, 0xff, 0xff]);
    let mut edge = g.blocks[0].edges[0].clone();
    edge.from_rva = 0x1083;
    edge.kind = EdgeKind::Jump;
    bad.edges.push(edge);
    g.blocks.push(bad);
    assert!(win64_copied_relative(&g, &g.blocks[2], &BTreeSet::new(), |_, _| true).is_none());
}

fn register_dispatch(edit: &[u8], definition: &[u8], cmp: &[u8]) -> Graph {
    let mut code = vec![0x48, 0x8d, 0x15, 0xf9, 0xef, 0xff, 0xff];
    code.extend(definition);
    code.extend(edit);
    code.extend(cmp);
    code.extend([0x77, 0x30]);
    switch_with_guard(&code)
}

#[test]
fn image_switch_literal_requires_exact_width_and_reaching_value() {
    let literal = [0x41, 0xb9, 15, 0, 0, 0]; // mov r9d,15
    let compare = [0x44, 0x39, 0xc9]; // cmp ecx,r9d
    let prove = |g: Graph| {
        let facts =
            crate::cfg::image_facts::propagate(&g, &Default::default(), &Default::default(), true)?;
        runtime_image(&g, &g.blocks[1], &Default::default(), |_| true, &facts)
    };
    let good = register_dispatch(&[0x83, 0xe9, 1], &literal, &compare);
    let mut strict = register_dispatch(&[0x83, 0xe9, 1], &literal, &compare);
    let branch = strict.blocks[0].instructions.last_mut().unwrap();
    branch.instruction = decode_typed(&[0x73, 0x30], branch.rva).unwrap(); // jae
    assert_eq!(prove(strict).unwrap().slots, 15);
    let proof = prove(good).unwrap();
    assert_eq!((proof.table, proof.slots), (0x1080, 16));
    // Unknown upper half of the selector, partial limit clobber, self
    // comparison, variable bound and oversized bound all fail closed.
    assert!(prove(register_dispatch(&[], &literal, &compare)).is_none());
    for edit in [
        &[0x41, 0xb1, 1][..],
        &[0x45, 0x8b, 0xcb],
        &[0x41, 0xff, 0xc1],
        &[0x66, 0x41, 0xb9, 1, 0],
        &[0x66, 0x44, 0x0f, 0xd7, 0xc8], // pmovmskb r9d,xmm0
    ] {
        let mut sequence = vec![0x83, 0xe9, 1];
        sequence.extend(edit);
        assert!(prove(register_dispatch(&sequence, &literal, &compare)).is_none());
    }
    assert!(prove(register_dispatch(&[0x83, 0xe9, 1], &literal, &[0x39, 0xc9])).is_none());
    assert!(prove(register_dispatch(&[0x83, 0xe9, 1], &[], &compare)).is_none());
    assert!(
        prove(register_dispatch(
            &[0x83, 0xe9, 1],
            &[0x41, 0xb9, 0, 0x40, 0, 0],
            &compare
        ))
        .is_none()
    );
}

#[test]
fn literal_switch_bound_is_intersected_across_case_and_entry_edges() {
    use crate::cfg::image_facts::{Cases, propagate};
    let mut g = register_dispatch(
        &[
            0x66, 0x0f, 0x73, 0xd9, 3, // psrldq xmm1,3
            0x66, 0x0f, 0x74, 0xc1, // pcmpeqb xmm0,xmm1
            0x66, 0x0f, 0xd7, 0xc0, // pmovmskb eax,xmm0
            0x83, 0xe9, 1, // sub ecx,1
        ],
        &[0x41, 0xb9, 15, 0, 0, 0],
        &[0x44, 0x39, 0xc9],
    );
    let mut seed = block(
        0x1000,
        &[
            0x48, 0x8d, 0x15, 0xf9, 0xef, 0xff, 0xff, 0x41, 0xb9, 15, 0, 0, 0,
        ],
    );
    g.blocks[0].instructions.drain(..2);
    g.blocks[0].begin_rva = seed.end_rva;
    let split = seed.end_rva;
    seed.edges.push(Edge {
        from_rva: seed.instructions[1].rva,
        kind: EdgeKind::Fallthrough,
        target_rva: Some(split.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    });
    g.blocks.insert(0, seed);
    let prove = |g: &Graph, roots: &BTreeSet<u32>, cases: &Cases| {
        let states = propagate(g, cases, roots, true)?;
        runtime_image(g, &g.blocks[2], roots, |_| true, &states)
    };
    assert_eq!(
        prove(&g, &BTreeSet::new(), &Cases::new()).unwrap().slots,
        16
    );
    assert!(prove(&g, &BTreeSet::from([split]), &Cases::new()).is_none());
    // A detached case that overwrites the known literal reaches the guard.
    let from = block(0x1090, &[0x41, 0xb9, 3, 0, 0, 0, 0xff, 0xe0]);
    let at = from.begin_rva;
    let jump = from.instructions.last().unwrap();
    let cases = Cases::from([(jump.rva, BTreeSet::from([split]))]);
    g.blocks.push(from);
    assert!(prove(&g, &BTreeSet::from([at]), &cases).is_none());
}
