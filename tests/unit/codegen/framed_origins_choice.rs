use super::*;

#[test]
fn input_origin_respects_partial_register_writes_and_selector() {
    use Origin::*;
    for (code, full) in [
        (&[0xec][..], false),
        (&[0x66, 0xed], false),
        (&[0xed], true),
    ] {
        let i = volcanica_x64::decode_slot(code, 0).unwrap();
        let mut state = [Other; 16];
        assert_eq!(input_origin(&i, &state).unwrap(), Other);
        for prior in [Stack(0), Mixed, MaybeStack(-16), PairedChoice] {
            state[0] = prior;
            assert_eq!(
                input_origin(&i, &state).unwrap(),
                if full { Other } else { Mixed }
            );
        }
        state[2] = Stack(-8);
        assert!(input_origin(&i, &state).is_err());
    }
}

#[test]
fn masked_pair_requires_owned_inputs_and_two_distinct_sinks() {
    let frame = Frame {
        allocation: 32,
        saved: vec![5],
        frame_pointer: Some(-8),
        frame_offset: 0,
        prologue: vec![Code {
            end_offset: 13,
            op: Operation::Save {
                register: 3,
                offset: 72,
            },
        }],
    };
    let bytes = [
        0x8b, 0x45, 32, 0x48, 0x8d, 0x4d, 16, 0x48, 0xc1, 0xe0, 32, 0x48, 0x33, 0x45, 32, 0x48,
        0x33, 0x45, 16, 0x48, 0x33, 0xc1, 0x48, 0xb9, 255, 255, 255, 255, 255, 255, 0, 0, 0x48,
        0x23, 0xc1, 0x48, 0xb9, 33, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x3b, 0xc3, 0x48, 0x0f, 0x44, 0xc1,
        0x48, 0x89, 5, 32, 0, 0, 0, 0x48, 0x8b, 0x5c, 0x24, 72, 0x48, 0xf7, 0xd0, 0x48, 0x89, 5, 9,
        0, 0, 0, 0x48, 0x83, 0xc4, 32, 0x5d, 0xc3,
    ];
    let check = |bytes: &[u8], slot| {
        let mut code = vec![];
        let mut at = 0;
        while at < bytes.len() {
            let instruction = volcanica_x64::decode_typed(&bytes[at..], at as u32).unwrap();
            let len = instruction.len;
            code.push(cfg::Located {
                rva: at as u32,
                instruction,
            });
            at += usize::from(len);
        }
        scalar_mix(&frame, slot, &code[..12], &code[12..])
    };
    assert!(check(&bytes, 8).is_some());
    assert!(check(&bytes, 0).is_none());
    for (offset, value) in [
        (2, 40),
        (14, 16),
        (24, 0),
        (bytes.len() - 10, 17),
        (bytes.len() - 2, 0x5b),
    ] {
        let mut bad = bytes;
        bad[offset] = value;
        assert!(check(&bad, 8).is_none(), "{offset}");
    }
}

#[test]
fn choice_address_preserves_uncertainty_and_cannot_cross_saved_bytes() {
    let frame = Frame {
        allocation: 48,
        saved: vec![3],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![Code {
            end_offset: 10,
            op: Operation::Save {
                register: 6,
                offset: 72,
            },
        }],
    };
    assert_eq!(
        choice_address(&frame, -24, 1).unwrap(),
        Origin::MaybeStack(-23)
    );
    assert_eq!(
        choice_address(&frame, 32, -8).unwrap(),
        Origin::MaybeStack(24)
    );
    for (base, step) in [(-9, 1), (-16, 24), (8, 16), (39, 1), (8, -1), (8, i32::MAX)] {
        assert!(choice_address(&frame, base, step).is_err());
    }
}

#[test]
fn conditional_join_checks_every_origin() {
    use Origin::*;
    let frame = Frame {
        allocation: 48,
        saved: vec![3],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let local = Stack(-24);
    assert_eq!(local.merge(Stack(-16), &frame, false), Mixed);
    let choice = local.merge(Stack(-16), &frame, true);
    assert_eq!(choice, PairedChoice);
    let possible = local.merge(Other, &frame, true);
    assert_eq!(possible, MaybeStack(-24));
    assert_eq!(possible.merge(local, &frame, true), possible);
    assert_eq!(possible.merge(Stack(-16), &frame, true), PairedChoice);
    assert_eq!(possible.offset(1).unwrap(), Mixed);
    assert_eq!(choice.merge(Other, &frame, true), choice);
    for bad in [Stack(-57), Stack(-8), Stack(0), Stack(40), Mixed] {
        assert_eq!(choice.merge(bad, &frame, true), Mixed);
    }
    assert_eq!(choice.offset(1).unwrap(), Mixed);
}

#[test]
fn paired_spill_comparisons_are_reads_only_on_external_bases() {
    let mut frame = Frame {
        allocation: 48,
        saved: vec![5],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let check = |bytes: &[u8], frame: &Frame, origin| {
        let i = volcanica_x64::decode_typed(bytes, 0x1000).unwrap();
        let mut state = [Origin::Other; 16];
        state[1] = origin;
        paired_spill_read(frame, &state, &i, slots::memory_operand(&i).unwrap())
    };
    let cmp = [0x83, 0x39, 0]; // cmp dword ptr [rcx], 0
    assert!(check(&cmp, &frame, Origin::Other));
    assert!(check(&[0x85, 0x11], &frame, Origin::Other)); // test [rcx], edx
    assert!(check(&[0x8b, 0x01], &frame, Origin::Other)); // mov eax, [rcx]
    for origin in [Origin::Stack(-24), Origin::Mixed, Origin::MaybeStack(-24)] {
        assert!(!check(&cmp, &frame, origin));
    }
    for bad in [
        &[0x89, 0x11][..],      // mov [rcx], edx
        &[0x83, 0x21, 0],       // and dword ptr [rcx], 0
        &[0x87, 0x11],          // xchg [rcx], edx
        &[0x83, 0x3c, 0x24, 0], // cmp dword ptr [rsp], 0
    ] {
        assert!(!check(bad, &frame, Origin::Other));
    }
    // RBP can be an ordinary nonvolatile base only in a frameless body.
    let rbp = [0x83, 0x7d, 0, 0];
    assert!(check(&rbp, &frame, Origin::Other));
    let load = [0x44, 0x8b, 0x45, 0x18];
    assert!(check(&load, &frame, Origin::Other));
    assert!(check(&[0x48, 0x8b, 0x4d, 8], &frame, Origin::Other));
    assert!(!check(&[0x44, 0x87, 0x45, 0x18], &frame, Origin::Other));
    assert!(!check(&[0x44, 0x89, 0x45, 0x18], &frame, Origin::Other));
    frame.frame_pointer = Some(-8);
    assert!(!check(&rbp, &frame, Origin::Other));
    assert!(!check(&load, &frame, Origin::Other));
}

#[test]
fn spill_summary_must_cover_implicit_frame_base_and_nonvolatile_aliases() {
    let mut frame = Frame {
        allocation: 48,
        saved: vec![5],
        frame_pointer: Some(-24),
        frame_offset: 32,
        prologue: vec![],
    };
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(-16);
    assert!(!spill_registers(&frame, &state, |_| false));
    state[6] = Origin::Stack(-32);
    assert!(spill_registers(&frame, &state, |physical| {
        physical[5] == Origin::Stack(-24) && physical[6] == Origin::Stack(-32)
    }));
    assert_eq!(state[5], Origin::Other);
    state[5] = Origin::Mixed;
    assert!(!spill_registers(&frame, &state, |_| true));
    state[5] = Origin::Other;
    state[6] = Origin::Mixed;
    assert!(!spill_registers(&frame, &state, |_| true));
    frame.frame_pointer = None;
    state[6] = Origin::Other;
    assert!(spill_registers(&frame, &state, |_| panic!("no aliases")));
}

#[test]
fn local_choices_keep_all_offsets_without_authorizing_a_store() {
    use Origin::*;
    let frame = Frame {
        allocation: 96,
        saved: vec![5],
        frame_pointer: Some(-8),
        frame_offset: 0,
        prologue: vec![],
    };
    let range = Stack(-64).merge_local(Stack(-32), &frame);
    assert_eq!(range, LocalChoice(-64, -32));
    assert_eq!(Other.merge_local(range, &frame), range);
    assert_eq!(range.merge_local(Stack(-48), &frame), range);
    assert_eq!(range.merge_local(Stack(-72), &frame), LocalChoice(-72, -32));
    assert_eq!(range.merge_local(Stack(8), &frame), PairedChoice);
    assert_eq!(range.merge_local(Stack(-8), &frame), Mixed);
    assert_eq!(range.merge_local(Mixed, &frame), Mixed);
    assert_eq!(range.offset(1).unwrap(), Mixed);
    let mut state = [Other; 16];
    state[1] = range;
    let i = volcanica_x64::decode_typed(&[0x89, 0x11], 0).unwrap();
    assert!(address(&frame, &state, i.operands[0]).is_err());
}

#[test]
fn carry_mask_selects_null_or_one_checked_pointer() {
    use Origin::*;
    let frame = Frame {
        allocation: 96,
        saved: vec![5],
        frame_pointer: Some(-8),
        frame_offset: 0,
        prologue: vec![],
    };
    let check = |a: &[u8], b: &[u8], gap, origin| {
        let mut state = [Other; 16];
        state[1] = origin;
        let loc = |bytes: &[u8], rva| cfg::Located {
            rva,
            instruction: volcanica_x64::decode_typed(bytes, rva).unwrap(),
        };
        masked_choice(&[loc(a, 0), loc(b, a.len() as u32 + gap)], &state, &frame)
    };
    let sbb = [0x48, 0x1b, 0xd2];
    let and = [0x48, 0x23, 0xd1];
    assert_eq!(check(&sbb, &and, 0, Stack(-40)), Some((2, MaybeStack(-40))));
    assert_eq!(
        check(&sbb, &[0x48, 0x23, 0xca], 0, Stack(-40)),
        Some((1, MaybeStack(-40)))
    );
    assert_eq!(check(&sbb, &and, 1, Stack(-40)), None);
    assert_eq!(check(&sbb, &and, 0, Stack(0)), None);
    assert_eq!(check(&sbb, &and, 0, Mixed), None);
    assert_eq!(check(&sbb[1..], &and, 0, Stack(-40)), None);
    assert_eq!(check(&[0x48, 0x1b, 0xd0], &and, 0, Stack(-40)), None);
}

fn block(start: u32, bytes: &[u8]) -> cfg::Block {
    let mut pc = start;
    let mut instructions = vec![];
    while (pc - start) < bytes.len() as u32 {
        let instruction = volcanica_x64::decode_typed(&bytes[(pc - start) as usize..], pc).unwrap();
        let rva = pc;
        pc += u32::from(instruction.len);
        instructions.push(cfg::Located { rva, instruction });
    }
    cfg::Block {
        begin_rva: start,
        end_rva: pc,
        instructions,
        edges: vec![],
    }
}
fn edge(from_rva: u32, kind: cfg::EdgeKind, to: u32) -> cfg::Edge {
    cfg::Edge {
        from_rva,
        kind,
        target_rva: Some(to.into()),
        resolution: cfg::Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    }
}

#[test]
fn local_cursor_requires_invariant_inputs_and_single_entry() {
    use cfg::EdgeKind;
    let frame = Frame {
        allocation: 64,
        saved: vec![3],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let check = |count: u8, computed: bool, reset: bool, body: &[u8], bypass: bool| {
        // RBX starts at [RSP+32]. R12 counts down, R13 optionally holds R12-4.
        let mut setup = vec![0x48, 0x8d, 0x5c, 0x24, 32, 0x41, 0xbc, count, 0, 0, 0];
        if computed {
            setup.extend([0x45, 0x8d, 0x6c, 0x24, 0xfc]);
        }
        if reset {
            setup.extend([0x41, 0xbc, 3, 0, 0, 0]);
        }
        let mut pre = block(0x1000, &setup);
        let mut head = block(pre.end_rva, body);
        let mut tail = if computed {
            vec![0x4c, 0x01, 0xeb]
        } else {
            vec![0x48, 0x83, 0xc3, 4]
        };
        tail.extend([
            0x49,
            0x83,
            0xec,
            1,
            0x75,
            0u8.wrapping_sub((tail.len() + body.len() + 6) as u8),
        ]);
        let mut latch = block(head.end_rva, &tail);
        let end = latch.end_rva;
        let mut exit = block(end, &[0xc3]);
        let key = (latch.begin_rva, head.begin_rva);
        pre.edges.push(edge(
            pre.instructions.last().unwrap().rva,
            EdgeKind::Fallthrough,
            head.begin_rva,
        ));
        head.edges.push(edge(
            head.instructions.last().unwrap().rva,
            EdgeKind::Fallthrough,
            latch.begin_rva,
        ));
        latch
            .edges
            .push(edge(end - 2, EdgeKind::Taken, head.begin_rva));
        latch.edges.push(edge(end - 2, EdgeKind::Fallthrough, end));
        if bypass {
            exit.edges.push(edge(end, EdgeKind::Taken, latch.begin_rva));
        }
        let g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: pre.begin_rva,
                end_rva: end + 1,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            blocks: vec![pre, head, latch, exit],
            issues: vec![],
            unvisited: vec![],
            exception: None,
        };
        let bodies = g
            .blocks
            .iter()
            .map(|b| (b.begin_rva, 0..b.instructions.len()))
            .collect();
        local_cursor::prove(&frame, &g, &bodies).get(&key).copied()
    };
    let load = &[0x8b, 3];
    for computed in [false, true] {
        assert_eq!(
            check(8, computed, false, load, false),
            Some((3, Origin::LocalChoice(-40, -12)))
        );
        assert_eq!(check(8, computed, false, load, true), None);
        assert_eq!(check(9, computed, false, load, false), None);
        assert_eq!(check(0, computed, false, load, false), None);
        assert_eq!(check(8, computed, false, &[0xb3, 0], false), None);
        assert_eq!(check(8, computed, false, &[0x41, 0xff, 0xc4], false), None);
    }
    assert_eq!(check(8, true, true, load, false), None);
    assert_eq!(check(8, true, false, &[0x41, 0xff, 0xc5], false), None);
}

#[test]
fn local_repeat_needs_a_constant_contiguous_count_and_private_extent() {
    let frame = Frame {
        allocation: 96,
        saved: vec![7],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let decode = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: volcanica_x64::decode_typed(bytes, rva).unwrap(),
    };
    let mut code = [decode(32, &[0xb9, 64, 0, 0, 0]), decode(37, &[0xf3, 0xaa])];
    let mut state = [Origin::Other; 16];
    let mut spills = Spills::new();
    state[7] = Origin::Stack(-72);
    assert_eq!(private_fill_end(&frame, &code, &state, &spills), Some(-8));
    spills.insert(-16, Origin::Stack(8));
    assert_eq!(private_fill_end(&frame, &code, &state, &spills), None);
    spills.clear();
    for prior in [
        Origin::Mixed,
        Origin::MaybeStack(-72),
        Origin::Stack(-73),
        Origin::Stack(-71),
    ] {
        state[7] = prior;
        assert_eq!(private_fill_end(&frame, &code, &state, &spills), None);
    }
    state[7] = Origin::Stack(-72);
    for bytes in [
        &[0xb9, 65, 0, 0, 0][..],
        &[0xb9, 0xff, 0xff, 0xff, 0x7f],
        &[0x89, 0xd1],
        &[0xba, 64, 0, 0, 0],
    ] {
        code[0] = decode(32, bytes);
        code[1].rva = 32 + u32::from(code[0].instruction.len);
        assert_eq!(private_fill_end(&frame, &code, &state, &spills), None);
    }
    code[0] = decode(32, &[0xb9, 8, 0, 0, 0]);
    code[1] = decode(37, &[0xf3, 0x48, 0xab]);
    assert_eq!(private_fill_end(&frame, &code, &state, &spills), Some(-8));
    code[1].rva += 1;
    assert_eq!(private_fill_end(&frame, &code, &state, &spills), None);
    code[1] = decode(37, &[0xf3, 0xa4]);
    assert_eq!(private_fill_end(&frame, &code, &state, &spills), None);
}

fn selector(bytes: &[u8], a: i32, b: Origin) -> Option<(usize, Origin)> {
    let frame = Frame {
        allocation: 32,
        saved: vec![5],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![Code {
            end_offset: 8,
            op: Operation::Save {
                register: 3,
                offset: 56,
            },
        }],
    };
    let mut state = [Origin::Other; 16];
    state[0] = Origin::Stack(a);
    state[2] = Origin::Stack(a);
    state[1] = b;
    state[4] = Origin::Stack(-40);
    let mut code = vec![];
    let mut pos = 0;
    while pos < bytes.len() {
        let rva = pos as u32;
        let instruction = volcanica_x64::decode_typed(&bytes[pos..], rva).unwrap();
        pos += usize::from(instruction.len);
        code.push(cfg::Located { rva, instruction });
    }
    selected_return(&frame, &state, &code)
}

#[test]
fn selector_preserves_both_possible_bases() {
    use Origin::*;
    let copy = [0x48, 0x0f, 0x43, 0xd1, 0x48, 0x8b, 0xc2, 0xc3];
    assert_eq!(
        selector(&copy, -16, Stack(-32)),
        Some((2, LocalChoice(-32, -16)))
    );
    let direct = [0x48, 0x0f, 0x4d, 0xc1, 0xc3];
    assert_eq!(
        selector(&direct, 24, Stack(32)),
        Some((0, LocalChoice(24, 32)))
    );
}

#[test]
fn selector_rejects_unowned_or_ambiguous_intervals() {
    use Origin::*;
    let direct = [0x48, 0x0f, 0x42, 0xc1, 0xc3];
    for (a, b) in [
        (-41, Stack(-32)),
        (-32, Stack(-8)),
        (-16, Stack(8)),
        (8, Stack(24)),
        (24, Stack(40)),
        (24, Stack(i32::MAX)),
        (-16, Other),
        (-16, Mixed),
        (-16, MaybeStack(-32)),
    ] {
        assert!(selector(&direct, a, b).is_none());
    }
}

#[test]
fn selector_requires_full_register_return_suffix() {
    for bytes in [
        &[0x0f, 0x43, 0xc1, 0xc3][..],
        &[0x48, 0x0f, 0x43, 0x01, 0xc3],
        &[0x48, 0x0f, 0x43, 0xc4, 0xc3],
        &[0x48, 0x0f, 0x43, 0xd1, 0xc3],
        &[0x48, 0x0f, 0x43, 0xd1, 0x48, 0x8b, 0xc1, 0xc3],
        &[0x48, 0x0f, 0x43, 0xc1, 0x90, 0xc3],
        &[0x48, 0x0f, 0x43, 0xc1, 0xc2, 8, 0],
        &[0x48, 0x0f, 0x43, 0xc1],
    ] {
        assert!(selector(bytes, -32, Origin::Stack(-16)).is_none());
    }
}

#[test]
fn choice_store_accepts_only_scalar_values_at_distinct_bases() {
    use Origin::*;
    let state = [Other; 16];
    let check = |code: &[u8], origin| {
        local_choice_store(
            &volcanica_x64::decode_typed(code, 0).unwrap(),
            &state,
            origin,
        )
    };
    let bases = LocalChoice(-64, -32);
    assert!(check(&[0x89, 0x01], bases));
    assert!(check(&[0xc7, 0x41, 8, 1, 0, 0, 0], bases));
    assert!(!check(&[0x89, 0x01], MaybeStack(-64)));
    assert!(!check(&[0x89, 0x01], LocalChoice(-64, -64)));
    assert!(!check(&[0x8b, 0x01], bases));
    assert!(!check(&[0x01, 0x01], bases));
    assert!(!check(&[0x48, 0x89, 0x21], bases));
    assert!(!check(&[0x48, 0x89, 0x29], bases));
}

#[test]
fn choice_store_rejects_pointer_spills_and_unknown_sources() {
    use Origin::*;
    let i = volcanica_x64::decode_typed(&[0x48, 0x89, 0x01], 0).unwrap();
    let mut state = [Other; 16];
    let dst = LocalChoice(-64, -32);
    state[1] = dst;
    assert!(local_choice_store(&i, &state, dst));
    for src in [Stack(-40), Mixed, MaybeStack(-24), PairedChoice, dst] {
        state[0] = src;
        assert!(!local_choice_store(&i, &state, dst));
    }
}

fn growth_path() -> cfg::Graph {
    use cfg::EdgeKind::{Continuation, Fallthrough};
    // A 32-bit length, two unsigned guards, a direct call, and a
    // reference rebased on the replacement pointer in the same field.
    let mut blocks = vec![];
    let mut start = 0x1000;
    for (code, kind) in [
        (&[0x8b, 0x4b, 8, 0x83, 0xf9, 0, 0x74, 0x41][..], Fallthrough),
        (
            &[
                0x48, 0x8b, 0x3b, 0x48, 0x8d, 0x44, 0x24, 32, 0x48, 0x3b, 0xc7, 0x72, 0x34,
            ],
            Fallthrough,
        ),
        (
            &[
                0x48, 0xc1, 0xe1, 5, 0x48, 0x8d, 0x44, 0x24, 32, 0x48, 3, 0xcf, 0x48, 0x3b, 0xc1,
                0x73, 0x23,
            ],
            Fallthrough,
        ),
        (
            &[
                0x48, 0x8d, 0x53, 16, 0x41, 0xb9, 32, 0, 0, 0, 0x48, 0x8b, 0xcb, 0xe8, 0, 4, 0, 0,
            ],
            Continuation,
        ),
    ] {
        let mut b = block(start, code);
        start = b.end_rva;
        let pc = b.instructions.last().unwrap().rva;
        b.edges.push(edge(pc, kind, start));
        if kind == Fallthrough {
            b.edges.push(edge(pc, cfg::EdgeKind::Taken, 0x1049));
        }
        blocks.push(b);
    }
    blocks.push(block(
        start,
        &[
            0x48, 0x8d, 0x54, 0x24, 32, 0x48, 0x2b, 0xd7, 0x48, 0x83, 0xe2, 0xe0, 0x48, 3, 0x13,
            0xeb, 0,
        ],
    ));
    blocks.push(block(0x1049, &[0xc3]));
    cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x104a,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks,
        issues: vec![],
        unvisited: vec![],
        exception: None,
    }
}

fn growth_offset(g: &cfg::Graph, origin: Origin, external: u32) -> Option<usize> {
    let frame = Frame {
        allocation: 64,
        saved: vec![3],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut state = [Origin::Other; 16];
    state[2] = Origin::Stack(-40);
    state[7] = origin;
    local_cursor::element_offset(&frame, g, &g.blocks[4], &state, |lo, hi| {
        !(lo..hi).contains(&external)
    })
}

#[test]
fn element_offset_requires_unsigned_enclosure() {
    assert_eq!(growth_offset(&growth_path(), Origin::Other, 0), Some(2));
    for (b, n, bytes) in [
        (0, 0, &[0x48, 0x8b, 0x4b, 8][..]),    // unbounded count
        (0, 1, &[0xb1, 1]),                    // partial count overwrite
        (1, 3, &[0x7c, 0x34]),                 // signed lower bound
        (2, 1, &[0x48, 0x8d, 0x44, 0x24, 33]), // different local
        (2, 4, &[0x77, 0x23]),                 // accepts one past end
        (4, 2, &[0x48, 0x83, 0xe2, 0xf0]),     // wrong element width
    ] {
        let mut g = growth_path();
        let loc = &mut g.blocks[b].instructions[n];
        loc.instruction = volcanica_x64::decode_typed(bytes, loc.rva).unwrap();
        assert_eq!(growth_offset(&g, Origin::Other, 0), None, "{b} {n}");
    }
}

#[test]
fn element_offset_rejects_changed_bases_and_entries() {
    let mut g = growth_path();
    for r in [Origin::Stack(-40), Origin::Mixed, Origin::MaybeStack(-40)] {
        assert_eq!(growth_offset(&g, r, 0), None);
    }
    for pc in [0x1003, 0x1008, 0x1020, g.blocks[4].begin_rva] {
        assert_eq!(growth_offset(&g, Origin::Other, pc), None);
    }
    let target = g.blocks[3].begin_rva;
    g.blocks[5]
        .edges
        .push(edge(0x1049, cfg::EdgeKind::Jump, target));
    assert_eq!(growth_offset(&g, Origin::Other, 0), None);
    g.blocks[5].edges.clear();
    let mov = &mut g.blocks[3].instructions[2];
    mov.instruction = volcanica_x64::decode_typed(&[0x48, 0x8b, 0xfb], mov.rva).unwrap();
    assert_eq!(growth_offset(&g, Origin::Other, 0), None);
}

#[test]
fn vector_bypass_keeps_the_whole_accumulator_observable() {
    let valid = |b: &[u8]| preserves_capture(&volcanica_x64::decode_typed(b, 0).unwrap());
    assert!(valid(&[0x89, 0x50, 0xe0]));
    assert!(valid(&[0x41, 0x83, 0xe8, 1]));
    for bad in [
        &[0xb0, 1][..],
        &[0xb4, 1],
        &[0x31, 0xc0],
        &[0x48, 0x8b, 0xc1],
        &[0x48, 0x89, 0x01],
        &[0x48, 0x8b, 0x08],
        &[0x48, 0x89, 0x14, 0x01],
        &[0xf7, 0xe1],
        &[0x48, 0x83, 0x00, 1],
    ] {
        assert!(!valid(bad), "{bad:x?}");
    }
}

#[test]
fn vector_exit_requires_the_exact_unwind_save() {
    let frame = Frame {
        allocation: 104,
        saved: vec![],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![Code {
            end_offset: 11,
            op: Operation::SaveXmm {
                register: 6,
                offset: 80,
            },
        }],
    };
    let bytes = [
        0x0f, 0x28, 0xc6, 0x0f, 0x28, 0x74, 0x24, 80, 0x48, 0x83, 0xc4, 104, 0xc3,
    ];
    let check = |bytes: &[u8]| {
        let mut code = vec![];
        let mut i = 0;
        while i < bytes.len() {
            let instruction = volcanica_x64::decode_typed(&bytes[i..], i as u32).unwrap();
            code.push(cfg::Located {
                rva: i as u32,
                instruction,
            });
            i += usize::from(code.last().unwrap().instruction.len);
        }
        vector_exit(&code, &frame)
    };
    assert!(check(&bytes));
    for (pos, x) in [(2, 0xc7), (2, 0xce), (5, 0x7c), (7, 64), (10, 0xec)] {
        let mut bad = bytes;
        bad[pos] = x;
        assert!(!check(&bad), "{pos}");
    }
    assert!(!check(&bytes[3..]));
}

#[test]
fn cancelling_address_requires_a_matching_base_and_unclobbered_difference() {
    use Origin::*;
    let frame = Frame {
        allocation: 64,
        saved: vec![3],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let decode = |bytes: &[u8]| volcanica_x64::decode_typed(bytes, 0).unwrap();
    let mut before = [Other; 16];
    before[1] = Stack(-40);
    let mut state = before;
    state[15] = Mixed;
    let mut lanes = Lanes::default();
    lanes.advance(&decode(&[0x49, 0x29, 0xcf]), &before, &state);
    assert_eq!(lanes.difference, Some((15, -40)));
    state[0] = Stack(-40);
    let add = decode(&[0x4c, 0x01, 0xc8]);
    let check =
        |base, hi| local_cursor::local_sum(&frame, &state, (15, base), &add, || Some((0, hi)));
    assert_eq!(check(-40, 12), Some((0, LocalChoice(-40, -28))));
    assert_eq!(check(-36, 12), None);
    assert_eq!(check(-40, 32), None);
    assert_eq!(check(-40, u64::MAX), None);
    for (sib, ok) in [(0x07, true), (0x47, false), (0x0f, false)] {
        let i = decode(&[0x41, 0x8b, 0x4c, sib, 0x50]);
        assert_eq!(local_cursor::cancelled_load(&i, 15, 0), ok);
    }
    for bytes in [
        &[0x41, 0xff, 0xc7][..],
        &[0x41, 0xb7, 1],
        &[0xe8, 0, 0, 0, 0],
    ] {
        let mut changed = lanes;
        changed.advance(&decode(bytes), &state, &state);
        assert_eq!(changed.difference, None);
    }
    lanes.meet(&Lanes::default());
    assert_eq!(lanes.difference, None);
}

#[test]
fn increment_cursor_requires_zero_seed_and_no_counter_clobber() {
    use cfg::EdgeKind;
    let frame = Frame {
        allocation: 64,
        saved: vec![7],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let check = |src, body: &[u8], limit| {
        let mut init = block(
            0,
            &[0x48, 0x8d, 0x7c, 0x24, 0x20, 0x31, 0xf6, 0x41, 0x89, src],
        );
        let mut code = body.to_vec();
        code.extend_from_slice(&[
            0x41,
            0xff,
            0xc1,
            0x48,
            0x83,
            0xc7,
            4,
            0x41,
            0x83,
            0xf9,
            limit,
            0x72,
            0u8.wrapping_sub(body.len() as u8 + 13),
        ]);
        let mut latch = block(10, &code);
        let end = latch.end_rva;
        init.edges.push(edge(7, EdgeKind::Fallthrough, 10));
        latch.edges = vec![
            edge(end - 2, EdgeKind::Taken, 10),
            edge(end - 2, EdgeKind::Fallthrough, end),
        ];
        let g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: 0,
                end_rva: end + 1,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            issues: vec![],
            unvisited: vec![],
            exception: None,
            blocks: vec![init, latch, block(end, &[0xc3])],
        };
        let bodies = g
            .blocks
            .iter()
            .map(|b| (b.begin_rva, 0..b.instructions.len()))
            .collect();
        local_cursor::prove(&frame, &g, &bodies)
            .get(&(10, 10))
            .copied()
    };
    assert_eq!(
        check(0xf1, &[0x8b, 7], 4),
        Some((7, Origin::LocalChoice(-40, -28)))
    );
    assert_eq!(check(0xc1, &[0x8b, 7], 4), None);
    assert_eq!(check(0xf1, &[0x41, 0xb1, 0], 4), None);
    assert_eq!(check(0xf1, &[0x8b, 7], 9), None);
}

#[test]
fn shared_copy_requires_an_immediate_nonstack_destination() {
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: volcanica_x64::decode_typed(bytes, rva).unwrap(),
    };
    let mut state = [Origin::Other; 16];
    state[2] = Origin::Stack(40);
    let setup = loc(100, &[0x48, 0x89, 0xf1]);
    let call = loc(103, &[0xe8, 1, 0, 0, 0]);
    let accepted = |s: &State, op: &cfg::Located, c: &cfg::Located| {
        copy_consumer(&[op.clone(), c.clone()], s).is_some()
    };
    assert!(accepted(&state, &setup, &call));
    for origin in [Origin::Stack(48), Origin::Mixed, Origin::MaybeStack(-16)] {
        state[6] = origin;
        assert!(!accepted(&state, &setup, &call));
    }
    state[6] = Origin::Other;
    for op in [
        [0x48, 0x89, 0xd1],
        [0x48, 0x89, 0xe1],
        [0x4c, 0x89, 0xc1],
        [0x48, 0x89, 0xf2],
        [0x49, 0x89, 0xf0],
        [0x48, 0x8b, 0x0e],
    ] {
        assert!(!accepted(&state, &loc(100, &op), &call), "{op:x?}");
    }
    assert!(!accepted(&state, &setup, &loc(104, &[0xe8, 0, 0, 0, 0])));
    assert!(!accepted(&state, &setup, &loc(103, &[0xff, 0xd0])));
    assert!(copy_consumer(&[setup, loc(103, &[0x90]), call], &state).is_none());
}
