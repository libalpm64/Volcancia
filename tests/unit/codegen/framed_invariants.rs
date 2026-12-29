use super::*;
use volcanica_x64::decode_typed;

#[test]
fn only_uncredited_home_stores_can_pair_with_an_opaque_call() {
    let access = Access {
        source_rva: 1,
        entry_offset: 8,
        bytes: 3,
        read: false,
        write: false,
        preserves_bytes: false,
    };
    assert!(opaque_home_store(&access));
    for bad in [
        Access {
            entry_offset: 7,
            ..access
        },
        Access {
            entry_offset: 38,
            ..access
        },
        Access {
            read: true,
            ..access
        },
        Access {
            write: true,
            ..access
        },
        Access {
            preserves_bytes: true,
            ..access
        },
    ] {
        assert!(!opaque_home_store(&bad));
    }
}

#[test]
fn repeated_transfers_exclude_frame_addresses() {
    for (bytes, ok) in [
        (&[0x48, 0x83, 0xec, 40][..], true),
        (&[0x48, 0x8d, 0x7e, 8], true),
        (&[0x48, 0x8d, 0x7c, 0x24, 8], false),
        (&[0x48, 0x89, 0xe6], false),
        (&[0x89, 0xe7], false),
        (&[0x48, 0x01, 0xe7], false),
    ] {
        assert_eq!(
            external_repeat_frame(&decode_typed(bytes, 0).unwrap()),
            ok,
            "{bytes:x?}"
        );
    }
}

#[test]
fn home_updates_must_discard_every_input_bit() {
    for (bytes, ok) in [
        (&[0x48, 0x83, 0x64, 0x24, 0x30, 0][..], true),
        (&[0x83, 0x4c, 0x24, 0x30, 0xff], true),
        (&[0x48, 0x83, 0x64, 0x24, 0x30, 1], false),
        (&[0x83, 0x4c, 0x24, 0x30, 0xfe], false),
        (&[0x83, 0x74, 0x24, 0x30, 0xff], false),
        (&[0xf0, 0x83, 0x4c, 0x24, 0x30, 0xff], false),
    ] {
        assert_eq!(
            constant_update(&decode_typed(bytes, 0).unwrap()),
            ok,
            "{bytes:x?}"
        );
    }
}

#[test]
fn home_constant_updates_respect_operand_width() {
    for (code, ok) in [
        (&[0x80, 0x64, 0x24, 0x30, 0][..], true),
        (&[0x80, 0x4c, 0x24, 0x30, 0xff], true),
        (&[0x66, 0x81, 0x4c, 0x24, 0x30, 0xff, 0xff], true),
        (&[0x66, 0x81, 0x4c, 0x24, 0x30, 0xff, 0], false),
        (&[0x80, 0x64, 0x24, 0x30, 1], false),
    ] {
        assert_eq!(
            constant_update(&decode_typed(code, 0).unwrap()),
            ok,
            "{code:x?}"
        );
    }
}

#[test]
fn working_base_after_home_needs_the_exact_pushed_register() {
    let setup = block(
        0x1000,
        &[
            0x89, 0x54, 0x24, 0x10, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x20,
        ],
    );
    let g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: setup.begin_rva,
            end_rva: setup.end_rva,
            unwind_rva: Some(0x2000),
        },
        origin: cfg::Origin::Runtime,
        blocks: vec![setup],
        issues: vec![],
        unvisited: vec![],
        exception: None,
    };
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 12,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 12,
                op: Operation::Allocate { bytes: 32 },
            },
            Code {
                end_offset: 5,
                op: Operation::Push { register: 5 },
            },
        ],
        stack_bytes: 40,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    assert_eq!(
        homes::relocated_rbp(&g, &u).unwrap().frame_pointer,
        Some(-8)
    );
    u.codes[1].op = Operation::Push { register: 3 };
    assert!(homes::relocated_rbp(&g, &u).is_none());
}

fn block(start: u32, bytes: &[u8]) -> cfg::Block {
    let mut pc = start;
    let mut instructions = Vec::new();
    while let Some(rest) = bytes.get((pc - start) as usize..)
        && !rest.is_empty()
    {
        let instruction = decode_typed(rest, pc).unwrap();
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

#[test]
fn checked_home_argument_needs_matching_call_edges() {
    let frame = Frame {
        saved: vec![],
        allocation: 40,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut setup = block(0, &[0x48, 0x8d, 0x4c, 0x24, 0x30, 0xe8, 0xf6, 0, 0, 0]);
    let edge = |kind, resolution, to| cfg::Edge {
        from_rva: 5,
        kind,
        resolution,
        target_rva: Some(to),
        target_owner_rva: None,
        slot_rva: None,
    };
    setup.edges = vec![
        edge(cfg::EdgeKind::Call, cfg::Resolution::OtherRange, 256),
        edge(cfg::EdgeKind::Continuation, cfg::Resolution::Block, 10),
    ];
    let range = cfg::CodeRange {
        begin_rva: 0,
        end_rva: 15,
        unwind_rva: None,
    };
    let mut g = cfg::Graph {
        range,
        origin: cfg::Origin::Runtime,
        issues: vec![],
        unvisited: vec![],
        exception: None,
        blocks: vec![setup, block(10, &[0x8b, 0x44, 0x24, 0x30, 0xc3])],
    };
    let body = |exit_rva, exit| ir::Block {
        exit,
        exit_rva,
        params: BTreeMap::new(),
        definitions: vec![],
    };
    let check = |g: &cfg::Graph, target, cont, offset, write| {
        let site = ir::UnknownTarget {
            frontier: ir::Frontier {
                site_rva: 5,
                kind: ir::FrontierKind::CrossRange,
                transfer: ir::Transfer::DirectCall,
                target: ir::TargetExpr::Rva { rva: target },
                verified: true,
                continuation_rva: Some(cont),
            },
            instruction_len: 5,
            inputs: BTreeMap::new(),
            condition: None,
            otherwise: None,
            dispatch: vec![],
            continuation: Some(ir::Target {
                rva: cont,
                arguments: BTreeMap::new(),
            }),
        };
        let f = Function {
            range,
            origin: g.origin,
            blocks: BTreeMap::from([
                (
                    0,
                    body(
                        5,
                        ir::Exit::UnknownTarget {
                            site: Box::new(site),
                        },
                    ),
                ),
                (
                    10,
                    body(
                        14,
                        ir::Exit::Return {
                            outputs: BTreeMap::new(),
                        },
                    ),
                ),
            ]),
        };
        let access = Access {
            entry_offset: offset,
            source_rva: 10,
            bytes: 4,
            read: true,
            write,
            preserves_bytes: false,
        };
        home_outputs::paired_homes(
            g,
            &f,
            &frame,
            &[access],
            &BTreeSet::new(),
            &[],
            &BTreeMap::new(),
        )
    };
    assert!(check(&g, 256, 10, 8, false));
    assert!(!check(&g, 257, 10, 8, false));
    assert!(!check(&g, 256, 11, 8, false));
    assert!(!check(&g, 256, 10, 9, false));
    assert!(!check(&g, 256, 10, 8, true));
    g.blocks[0].edges[0].target_rva = Some(255);
    assert!(!check(&g, 256, 10, 8, false));
    g.blocks[0].edges[0].target_rva = Some(256);
    g.blocks[0].edges.pop();
    assert!(!check(&g, 256, 10, 8, false));
}

#[test]
fn paired_home_needs_the_exact_call_argument_on_every_arm() {
    let frame = Frame {
        saved: vec![],
        allocation: 40,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let target = |rva| ir::Target {
        rva,
        arguments: BTreeMap::new(),
    };
    let body = |exit| ir::Block {
        exit,
        exit_rva: 0,
        params: BTreeMap::new(),
        definitions: vec![],
    };
    let range = cfg::CodeRange {
        begin_rva: 0,
        end_rva: 68,
        unwind_rva: None,
    };
    let f = Function {
        range,
        origin: cfg::Origin::Runtime,
        blocks: BTreeMap::from([
            (
                0,
                body(ir::Exit::Branch {
                    condition: ir::Value(0),
                    taken: target(16),
                    otherwise: target(32),
                }),
            ),
            (16, body(ir::Exit::Jump { target: target(64) })),
            (32, body(ir::Exit::Jump { target: target(64) })),
            (
                64,
                body(ir::Exit::Return {
                    outputs: BTreeMap::new(),
                }),
            ),
        ]),
    };
    let op = Access {
        entry_offset: 8,
        source_rva: 64,
        bytes: 4,
        read: true,
        write: false,
        preserves_bytes: false,
    };
    let paired = |call_rva| PairedCallRead {
        opaque_guard: None,
        opaque_barrier: true,
        call_rva,
        callee_rva: 0x100,
        path: [None; 4],
        read_rva: call_rva,
        entry_offset: 0,
        bytes: 0,
    };
    let setup = [0x48, 0x8d, 0x4c, 0x24, 0x30, 0xe8, 0, 0, 0, 0];
    let check = |other: &[u8], access, include| {
        let g = cfg::Graph {
            range,
            origin: cfg::Origin::Runtime,
            issues: vec![],
            unvisited: vec![],
            exception: None,
            blocks: vec![
                block(0, &[0x75, 14]),
                block(16, &setup),
                block(32, other),
                block(64, &[0x8b, 0x44, 0x24, 0x30]),
            ],
        };
        let mut calls = vec![paired(21)];
        if include {
            calls.push(paired(g.blocks[2].instructions.last().unwrap().rva));
        }
        home_outputs::paired_homes(
            &g,
            &f,
            &frame,
            &[access],
            &BTreeSet::new(),
            &calls,
            &BTreeMap::new(),
        )
    };
    assert!(check(&setup, op.clone(), true));
    assert!(!check(&setup, op.clone(), false));
    assert!(!check(
        &setup,
        Access {
            entry_offset: 9,
            ..op
        },
        true
    ));
    assert!(!check(&setup, Access { write: true, ..op }, true));
    let mut clobber = setup.to_vec();
    clobber.splice(5..5, [0xb1, 1]); // mov cl,1
    assert!(!check(&clobber, op.clone(), true));
    let indirect = [0x48, 0x8d, 0x4c, 0x24, 0x30, 0xff, 0xd2];
    assert!(!check(&indirect, op.clone(), true));
    let mut different = setup;
    different[4] += 8;
    assert!(!check(&different, op, true));
}

// MOV ESI,start; loop: MOV EAX,[RSP+RSI+32]; ADD RSI,-8;
// optional CMP RSI,sentinel; JNE loop; RET.
fn descending(start: u8, sentinel: Option<u8>) -> Option<u64> {
    let edge = |from_rva, kind, to: u32| cfg::Edge {
        from_rva,
        kind,
        target_rva: Some(to.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    let mut head = block(0x1000, &[0xbe, start, 0, 0, 0]);
    head.edges.push(edge(0x1000, EdgeKind::Fallthrough, 0x1005));
    let mut code = vec![0x8b, 0x44, 0x34, 0x20, 0x48, 0x83, 0xc6, 0xf8];
    if let Some(n) = sentinel {
        code.extend([0x48, 0x83, 0xfe, n]);
    }
    code.extend([0x75, 0u8.wrapping_sub(code.len() as u8 + 2)]);
    let mut body = block(head.end_rva, &code);
    let end = body.end_rva;
    body.edges
        .push(edge(end - 2, EdgeKind::Taken, body.begin_rva));
    body.edges.push(edge(end - 2, EdgeKind::Fallthrough, end));
    let g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: head.begin_rva,
            end_rva: end + 1,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: vec![head, body, block(end, &[0xc3])],
        issues: vec![],
        unvisited: vec![],
        exception: None,
    };
    Bounds::default().at(&g, 0x1005)
}

#[test]
fn register_stride_is_checked_at_native_width() {
    let mut state = [None; 16];
    state[7] = Some(Span::cap(1));
    state[15] = Some(Span::one(1));
    let add = decode_typed(&[0x49, 0x03, 0xff], 0).unwrap();
    let mut ordinary = state;
    step(&add, &mut ordinary, false);
    assert_eq!(ordinary[7], None);
    step(&add, &mut state, true);
    assert_eq!(
        state[7],
        Some(Span {
            lo: 1,
            hi: 2,
            step: 1
        })
    );
    state[7] = Some(Span::one(u64::MAX));
    step(&add, &mut state, true);
    assert_eq!(state[7], None);
    state[7] = Some(Span::one(u32::MAX.into()));
    step(
        &decode_typed(&[0x41, 0x03, 0xff], 0).unwrap(),
        &mut state,
        true,
    );
    assert_eq!(state[7], None);
    step(
        &decode_typed(&[0x49, 0x0f, 0xba, 0xef, 1], 0).unwrap(),
        &mut state,
        true,
    );
    assert_eq!(state[15], None);
}

#[test]
fn reverse_stride_requires_a_reachable_exit() {
    for start in 0..=64 {
        let aligned = start % 8 == 0;
        assert_eq!(
            descending(start, None),
            (aligned && start != 0).then_some(u64::from(start))
        );
        assert_eq!(
            descending(start, Some(0xf8)),
            aligned.then_some(u64::from(start))
        );
    }
    assert_eq!(descending(32, Some(0xf9)), None);
}

#[test]
fn negative_immediates_keep_their_encoded_width() {
    for bytes in [
        &[0x48, 0x83, 0xc6, 0xc8][..],
        &[0x48, 0x81, 0xc6, 0xc8, 0xff, 0xff, 0xff],
    ] {
        let i = decode_typed(bytes, 0).unwrap();
        assert_eq!(delta(i.mnemonic, i.operands[1]), Some(-56));
    }
}

#[test]
fn relocated_index_on_an_alternative_base_needs_reaching_bounds() {
    // AND ECX,7 followed by MOV EAX,[RSI+RCX*4].
    let run = |code: &[u8], pc| {
        let b = block(0, code);
        let g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: 0,
                end_rva: b.end_rva,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            blocks: vec![b],
            issues: vec![],
            unvisited: vec![],
            exception: None,
        };
        Bounds::default().range(&g, pc, true)
    };
    assert_eq!(run(&[0x83, 0xe1, 7, 0x8b, 4, 0x8e], 3), Some((0, 7)));
    assert_eq!(run(&[0x8b, 4, 0x8e], 0), None);
    assert_eq!(
        run(&[0x83, 0xe1, 7, 0x48, 0x8b, 0x0a, 0x8b, 4, 0x8e], 6),
        None
    );
}

#[test]
fn countdown_keeps_body_and_exit_indexes_separate() {
    // mov eax,[rsp+rcx*4+32]; inc rcx; sub rdx,1; jne head
    let mut b = block(
        0x1000,
        &[
            0x8b, 0x44, 0x8c, 0x20, 0x48, 0xff, 0xc1, 0x48, 0x83, 0xea, 1, 0x75, 0xf3,
        ],
    );
    for (kind, pc) in [
        (EdgeKind::Taken, b.begin_rva),
        (EdgeKind::Fallthrough, b.end_rva),
    ] {
        b.edges.push(cfg::Edge {
            from_rva: b.end_rva - 2,
            kind,
            target_rva: Some(pc.into()),
            resolution: Resolution::Block,
            target_owner_rva: None,
            slot_rva: None,
        });
    }
    let mut input = [None; 16];
    input[1] = Some(Span::one(3));
    for n in [1, 2, 8, 64] {
        input[2] = Some(Span::one(n));
        let (body, exit) = counted_loop(&b, input, &mut 10000).unwrap();
        let range = body[1].unwrap();
        assert_eq!((range.lo, range.hi), (3, n + 2));
        assert_eq!(exit[1], Some(Span::one(n + 3)));
        assert_eq!(exit[2], Some(Span::one(0)));
    }
    for counter in [
        None,
        Some(Span::one(0)),
        Some(Span::one(65)),
        Some(Span::cap(5)),
    ] {
        input[2] = counter;
        assert!(counted_loop(&b, input, &mut 10000).is_none());
    }
    input[2] = Some(Span::one(8));
    assert!(counted_loop(&b, input, &mut 12).is_none());
    b.edges[0].target_rva = Some(0x1004);
    assert!(counted_loop(&b, input, &mut 10000).is_none());
}

#[test]
fn signed_upper_guards_need_nonnegative_inputs() {
    for (opcode, edge, upper) in [
        (0x7c, EdgeKind::Taken, 3),
        (0x7d, EdgeKind::Fallthrough, 3),
        (0x7e, EdgeKind::Taken, 4),
        (0x7f, EdgeKind::Fallthrough, 4),
    ] {
        let b = block(0, &[0x83, 0xf9, 4, opcode, 1]);
        let mut s = [None; 16];
        s[1] = Some(Span::cap(25));
        assert!(constrain(&b, edge, &mut s, &[None; 16], true));
        assert_eq!(s[1], Some(Span::cap(upper)));
        for x in [
            None,
            Some(Span::cap(u32::MAX.into())),
            Some(Span::one(1 << 31)),
        ] {
            s[1] = x;
            assert!(constrain(&b, edge, &mut s, &[None; 16], true));
            assert_eq!(s[1], x);
        }
    }
}

#[test]
fn dword_load_bounds_exclude_partial_registers() {
    for (bytes, expected) in [
        (&[0x8b, 0x0a][..], Some(Span::cap(u32::MAX.into()))),
        (&[0x66, 0x8b, 0x0a], None),
        (&[0x8a, 0x0a], None),
        (&[0x48, 0x8b, 0x0a], None),
    ] {
        let mut s = [None; 16];
        step(&decode_typed(bytes, 0).unwrap(), &mut s, true);
        assert_eq!(s[1], expected);
    }
}

#[test]
fn repeat_screen_accepts_only_trackable_frame_addresses() {
    let frame = Frame {
        saved: vec![7],
        allocation: 64,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    for (bytes, ok) in [
        (&[0x4c, 0x8d, 0x44, 0x24, 0x20][..], true), // lea r8,[rsp+32]
        (&[0x4c, 0x8d, 0x44, 0x0c, 0x20], false),    // indexed
        (&[0x44, 0x8d, 0x44, 0x24, 0x20], false),    // truncated
        (&[0x48, 0x8d, 0x64, 0x24, 0x20], false),    // changes RSP
        (&[0x49, 0x89, 0xe0], false),                // unrecorded capture
    ] {
        let code = [bytes, &[0xf3, 0xaa]].concat();
        let b = block(0, &code);
        let g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: 0,
                end_rva: b.end_rva,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            blocks: vec![b],
            issues: vec![],
            unvisited: vec![],
            exception: None,
        };
        assert_eq!(repeat_frame(&g, &frame), ok, "{bytes:x?}");
    }
}

fn spill_loop(
    initial: u32,
    limit: u32,
    branch: u8,
    clobber: &[u8],
    bypass: bool,
) -> (cfg::Graph, u32) {
    let edge = |from_rva, kind, to: u32| cfg::Edge {
        from_rva,
        kind,
        target_rva: Some(to.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    // Initialize a spilled dword, guard it with CMP and reload it with MOVSXD.
    let guard_len = if limit <= 127 { 7u8 } else { 10 };
    let mut init = vec![0xc7, 0x44, 0x24, 0x20];
    init.extend(initial.to_le_bytes());
    if bypass {
        init.extend([0x75, guard_len]);
    }
    let mut head = block(0x1000, &init);
    let mut code = clobber.to_vec();
    code.extend([
        0x48, 0x63, 0x44, 0x24, 0x20, 0x88, 0x4c, 0x04, 0x30, 0xff, 0xc0, 0x89, 0x44, 0x24, 0x20,
    ]);
    code.extend([0xeb, 0u8.wrapping_sub(code.len() as u8 + guard_len + 2)]);
    let mut cmp = if guard_len == 7 {
        vec![0x83, 0x7c, 0x24, 0x20, limit as u8]
    } else {
        let mut cmp = vec![0x81, 0x7c, 0x24, 0x20];
        cmp.extend(limit.to_le_bytes());
        cmp
    };
    cmp.extend([branch, code.len() as u8]);
    let mut guard = block(head.end_rva, &cmp);
    let mut body = block(guard.end_rva, &code);
    let pc = body.begin_rva + clobber.len() as u32 + 5;
    let end = body.end_rva;
    let from = if bypass {
        head.end_rva - 2
    } else {
        head.begin_rva
    };
    if bypass {
        head.edges.push(edge(from, EdgeKind::Taken, body.begin_rva));
    }
    head.edges
        .push(edge(from, EdgeKind::Fallthrough, guard.begin_rva));
    guard
        .edges
        .push(edge(guard.end_rva - 2, EdgeKind::Taken, end));
    guard.edges.push(edge(
        guard.end_rva - 2,
        EdgeKind::Fallthrough,
        body.begin_rva,
    ));
    body.edges
        .push(edge(end - 2, EdgeKind::Taken, guard.begin_rva));
    let g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: head.begin_rva,
            end_rva: end + 1,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: vec![head, guard, body, block(end, &[0xc3])],
        issues: vec![],
        unvisited: vec![],
        exception: None,
    };

    (g, pc)
}

#[test]
fn spilled_counter_bounds_require_every_predecessor() {
    let check = |initial, branch, clobber: &[u8], bypass| {
        let (g, pc) = spill_loop(initial, 4, branch, clobber, bypass);
        assert_eq!(Bounds::default().reloaded(&g, pc), None);
        Bounds::new(true).reloaded(&g, pc)
    };
    assert_eq!(check(0, 0x7d, &[], false), Some((0, 3)));
    assert_eq!(check(0, 0x73, &[], false), Some((0, 3)));
    assert_eq!(check(u32::MAX, 0x7d, &[], false), None);
    assert_eq!(check(0, 0x7d, &[0xc6, 0x44, 0x24, 0x21, 1], false), None);
    assert_eq!(check(0, 0x7d, &[0x88, 0x0a], false), None);
    assert_eq!(check(9, 0x7d, &[], true), None);
}

#[test]
fn bounded_index_preserves_unwritten_bits() {
    let mut s = [None; 16];
    let set = decode_typed(&[0x0f, 0x95, 0xc1], 0).unwrap();
    for (old, want) in [
        (None, None),
        (Some(Span::one(0)), Some(Span::cap(1))),
        (
            Some(Span::one(0x1234)),
            Some(Span {
                lo: 0x1200,
                hi: 0x1201,
                step: 1,
            }),
        ),
    ] {
        s[1] = old;
        step(&set, &mut s, true);
        assert_eq!(s[1], want);
    }
    s[0] = Some(Span::one(0));
    step(&decode_typed(&[0x0f, 0x95, 0xc4], 0).unwrap(), &mut s, true);
    assert_eq!(s[0], None);
}

#[test]
fn bounded_index_checks_guard_width_and_copy() {
    let mut s = [None; 16];
    step(
        &decode_typed(&[0xf3, 0x0f, 0xbc, 0xc8], 0).unwrap(),
        &mut s,
        true,
    );
    assert_eq!(s[1], Some(Span::cap(32)));
    let b = block(0, &[0x80, 0xf9, 6, 0x73, 1]);
    let mut other = s;
    assert!(constrain(
        &b,
        EdgeKind::Fallthrough,
        &mut s,
        &[None; 16],
        true
    ));
    assert!(constrain(
        &b,
        EdgeKind::Taken,
        &mut other,
        &[None; 16],
        true
    ));
    let copy = decode_typed(&[0x0f, 0xb6, 0xc1], 0).unwrap();
    step(&copy, &mut s, true);
    step(&copy, &mut other, true);
    assert_eq!(s[0], Some(Span::cap(5)));
    assert_eq!(other[0], Some(Span::cap(32)));
    for v in [Span::one(256), Span::cap(u32::MAX.into())] {
        s[1] = Some(v);
        assert!(constrain(
            &b,
            EdgeKind::Fallthrough,
            &mut s,
            &[None; 16],
            true
        ));
        assert_eq!(s[1], Some(v));
    }
}

#[test]
fn bounded_index_merges_conditional_copies() {
    let mut s = [None; 16];
    let cmov = decode_typed(&[0x0f, 0x4c, 0xc1], 0).unwrap();
    s[1] = Some(Span::one(3));
    step(&cmov, &mut s, true);
    assert_eq!(s[0], None);
    s[0] = Some(Span::one(1));
    step(&cmov, &mut s, true);
    assert_eq!(
        s[0],
        Some(Span {
            lo: 1,
            hi: 3,
            step: 2
        })
    );
    s[1] = Some(Span::one(0x100000003));
    step(&cmov, &mut s, true);
    assert_eq!(s[0].unwrap().hi, u64::from(u32::MAX));
}

#[test]
fn dividend_schedule_requires_both_halves() {
    let divide = decode_typed(&[0xf7, 0xf9], 0).unwrap();
    for (middle, ok) in [
        (&[0x41, 0xff, 0xc2][..], true),
        (&[0x49, 0xc1, 0xfb, 2], true),
        (&[0xf3, 0x0f, 0x10, 0x01], true),
        (&[0x0f, 0xaf, 0xf1], true),
        (&[0xf7, 0xe9], false),
        (&[0x66, 0xff, 0xc2], false),
        (&[0xfe, 0xc4], false),
        (&[0x0f, 0x94, 0xc6], false),
        (&[0x66, 0x0f, 0x7e, 0xc2], false),
        (&[0xe8, 0, 0, 0, 0], false),
    ] {
        let prior = [
            Selected::new(0, decode_typed(&[0x99], 0).unwrap()),
            Selected::new(1, decode_typed(middle, 1).unwrap()),
        ];
        assert_eq!(dividend_prepared(&prior, &divide), ok, "{middle:x?}");
    }
}

#[test]
fn dividend_join_requires_zero_on_every_path() {
    let edge = |pc, kind, to: u32| cfg::Edge {
        from_rva: pc,
        kind,
        target_rva: Some(to.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    for (op, ok) in [
        ([0x29, 0xd2], true),
        ([0xb2, 0], false),
        ([0x8b, 0xd1], false),
        ([0x90, 0x90], false),
    ] {
        let mut first = block(0x1000, &[0x85, 0xc9, 0x75, 4]);
        first.edges = vec![
            edge(0x1002, EdgeKind::Taken, 0x1008),
            edge(0x1002, EdgeKind::Fallthrough, 0x1004),
        ];
        let mut left = block(0x1004, &[0x31, 0xd2, 0xeb, 2]);
        left.edges.push(edge(0x1006, EdgeKind::Taken, 0x100a));
        let mut right = block(0x1008, &op);
        right
            .edges
            .push(edge(0x1008, EdgeKind::Fallthrough, 0x100a));
        let mut g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: 0x1000,
                end_rva: 0x100e,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            blocks: vec![first, left, right, block(0x100a, &[0x8b, 0xc3, 0xf7, 0xf1])],
            issues: vec![],
            unvisited: vec![],
            exception: None,
        };
        assert_eq!(inherited_zero_high(&g, &g.blocks[3], 1), ok);
        for clobber in [&[0xfe, 0xc6][..], &[0xe8, 0, 0, 0, 0], &[0xf7, 0xe3]] {
            g.blocks[3] = block(0x100a, &[clobber, &[0xf7, 0xf1]].concat());
            assert!(!inherited_zero_high(&g, &g.blocks[3], 1));
        }
    }
}

fn vector_loop(n: u8, stride: u8, body: &[u8]) -> cfg::Graph {
    // mov edx,count; lea r8d,[rdx + delta]; movups / add loop
    let mut setup = block(0x1000, &[0xba, n, 0, 0, 0, 0x44, 0x8d, 0x42, stride]);
    let head = setup.end_rva;
    let edge = |pc, kind, to: u32| cfg::Edge {
        from_rva: pc,
        kind,
        target_rva: Some(to.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    setup
        .edges
        .push(edge(head - 4, EdgeKind::Fallthrough, head));
    let mut bytes = body.to_vec();
    bytes.extend([
        0x48,
        0x83,
        0xea,
        1,
        0x75,
        0u8.wrapping_sub((body.len() + 6) as u8),
    ]);
    let mut b = block(head, &bytes);
    let end = b.end_rva;
    b.edges = vec![
        edge(end - 2, EdgeKind::Taken, head),
        edge(end - 2, EdgeKind::Fallthrough, end),
    ];
    cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: end + 1,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: vec![setup, b, block(end, &[0xc3])],
        issues: vec![],
        unvisited: vec![],
        exception: None,
    }
}

// movups xmm0,[rax]; add rax,r8; add rcx,r8; movups [rcx-16],xmm0
const COPY: &[u8] = &[
    0x0f, 0x10, 0x00, 0x4c, 0x01, 0xc0, 0x4c, 0x01, 0xc1, 0x0f, 0x11, 0x41, 0xf0,
];

#[test]
fn counted_copy_requires_exact_entry_and_exit() {
    for count in [2, 4, 64] {
        let g = vector_loop(count, 128 - count, COPY);
        let plan = copy_loops(&g).unwrap()[&g.blocks[1].begin_rva];
        assert_eq!((plan.trips, plan.stride), (usize::from(count), 128));
        assert_eq!(plan.cursors, [0, 1]);
        assert_eq!((plan.counter, plan.step), (2, 8));
    }
    for count in [0, 1, 65] {
        assert!(copy_loops(&vector_loop(count, 1, COPY)).is_none());
    }
    let mut g = vector_loop(4, 124, COPY);
    g.blocks[1].edges[0].target_rva = Some(0x1000);
    assert!(copy_loops(&g).is_none());
}
#[test]
fn counted_copy_rejects_clobbered_stride_and_aliased_cursors() {
    for (pos, value) in [
        (8, 0xc0),
        (8, 0xc2),
        (8, 0xc4),
        (8, 0xc5),
        (8, 0xc7),
        (8, 0xc8),
        (11, 0x42),
    ] {
        let mut bytes = COPY.to_vec();
        bytes[pos] = value;
        assert!(
            copy_loops(&vector_loop(2, 126, &bytes)).is_none(),
            "{bytes:x?}"
        );
    }
    for extra in [
        &[0x49, 0xff, 0xc0][..],
        &[0x48, 0xff, 0xc2],
        &[0x31, 0xc0],
        &[0xe8, 0, 0, 0, 0],
    ] {
        assert!(copy_loops(&vector_loop(2, 126, &[COPY, extra].concat())).is_none());
    }
    assert!(copy_loops(&vector_loop(2, 0xfe, COPY)).is_none());
}

#[test]
fn copy_span_checks_first_and_last_vector_and_preserves_gaps() {
    let g = vector_loop(4, 124, COPY);
    let plan = copy_loops(&g).unwrap()[&g.blocks[1].begin_rva];
    let frame = Frame {
        saved: vec![3],
        allocation: 416,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    assert_eq!(plan.span(&frame, 384), Some((0, 384)));
    assert_eq!(plan.span(&frame, 400), Some((16, 384)));
    for bad in [383, 401, i32::MAX, i32::MIN] {
        assert!(plan.span(&frame, bad).is_none());
    }
    for opcode in [0x10, 0x11] {
        let loc = cfg::Located {
            rva: 0x1000,
            instruction: decode_typed(&[0x0f, opcode, 0x44, 0x24, 0x10], 0x1000).unwrap(),
        };
        let event = indexed::event(&frame, &loc, 0, 384).unwrap();
        assert_eq!(
            (event.bytes, event.read, event.write),
            (400, opcode == 0x10, false)
        );
    }
}

#[test]
fn checkpoint_home_import_requires_slot_and_live_address() {
    let frame = Frame {
        saved: vec![],
        allocation: 40,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let check = |middle: &[u8], known: bool, paired: bool| {
        let mut bytes = vec![0x48, 0x8d, 0x54, 0x24, 0x30]; // lea rdx,[rsp+48]
        bytes.extend_from_slice(middle);
        let site = bytes.len() as u32;
        bytes.extend_from_slice(&[0xff, 0x15, 0x20, 0, 0, 0]);
        let b = block(0, &bytes);
        let calls = BTreeSet::from([if paired { site } else { site + 1 }]);
        let imports = BTreeMap::from([(
            site + 6 + if known { 32 } else { 33 },
            String::from("kernel32.dll!ReadFile"),
        )]);
        home_outputs::passed_starts(&b, &frame, &calls, 0, Some(&imports))
    };
    assert_eq!(check(&[], true, true), 1);
    assert_eq!(check(&[0x48, 0xff, 0xc6, 0x0f, 0x10, 0x01], true, true), 1);
    assert_eq!(check(&[], false, true), 0);
    assert_eq!(check(&[], true, false), 0);
    assert_eq!(check(&[0xff, 0xc2], true, true), 0);
    assert_eq!(check(&[0x66, 0x0f, 0x7e, 0xc2], true, true), 0);
}

#[test]
fn checkpoint_home_needs_disjoint_words_on_every_path() {
    let frame = Frame {
        saved: vec![],
        allocation: 40,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let range = cfg::CodeRange {
        begin_rva: 0,
        end_rva: 21,
        unwind_rva: None,
    };
    let g = cfg::Graph {
        range,
        origin: cfg::Origin::Runtime,
        issues: vec![],
        unvisited: vec![],
        exception: None,
        blocks: vec![
            block(
                0,
                &[
                    0x83, 0x64, 0x24, 0x30, 0, 0x48, 0x8d, 0x4c, 0x24, 0x38, 0xe8, 0, 0, 0, 0,
                ],
            ),
            block(15, &[0x48, 0x8b, 0x44, 0x24, 0x38, 0xc3]),
        ],
    };
    let body = |exit_rva, exit| ir::Block {
        exit,
        exit_rva,
        params: BTreeMap::new(),
        definitions: vec![],
    };
    let f = Function {
        range,
        origin: cfg::Origin::Runtime,
        blocks: BTreeMap::from([
            (
                0,
                body(
                    10,
                    ir::Exit::Jump {
                        target: ir::Target {
                            rva: 15,
                            arguments: BTreeMap::new(),
                        },
                    },
                ),
            ),
            (
                15,
                body(
                    20,
                    ir::Exit::Return {
                        outputs: BTreeMap::new(),
                    },
                ),
            ),
        ]),
    };
    let paired = PairedCallRead {
        opaque_guard: None,
        opaque_barrier: true,
        call_rva: 10,
        callee_rva: 15,
        path: [None; 4],
        read_rva: 10,
        entry_offset: 0,
        bytes: 0,
    };
    let check = |offset, valid| {
        let update = Access {
            source_rva: 0,
            entry_offset: offset,
            bytes: 4,
            write: true,
            read: true,
            preserves_bytes: false,
        };
        let read = Access {
            source_rva: 15,
            entry_offset: 16,
            bytes: 8,
            write: false,
            read: true,
            preserves_bytes: false,
        };
        home_outputs::paired_homes(
            &g,
            &f,
            &frame,
            &[update, read],
            &BTreeSet::from([if valid { 0 } else { 1 }]),
            &[paired],
            &BTreeMap::new(),
        )
    };
    assert!(check(8, true));
    assert!(!check(8, false));
    assert!(!check(16, true));
    assert!(!check(14, true));
}

#[test]
fn local_iteration_bounds_restart_and_merge_at_saturation() {
    let edge = |from_rva, kind, to: u32| cfg::Edge {
        from_rva,
        kind,
        target_rva: Some(to.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    let check = |limit: u8| {
        // Twelve iterations consume the global partitions. A separate
        // countdown then limits the index used by the second loop.
        let mut init = block(0, &[0xb9, 12, 0, 0, 0]);
        let mut first = block(5, &[0xff, 0xc9, 0x75, 0xfc]);
        let mut setup = block(9, &[0x31, 0xd2, 0xb8, limit, 0, 0, 0]);
        let mut second = block(
            16,
            &[
                0x8b, 0x4c, 0x94, 0x20, 0x48, 0xff, 0xc2, 0xff, 0xc8, 0x75, 0xf5,
            ],
        );
        init.edges.push(edge(0, EdgeKind::Fallthrough, 5));
        first.edges = vec![
            edge(7, EdgeKind::Taken, 5),
            edge(7, EdgeKind::Fallthrough, 9),
        ];
        setup.edges.push(edge(11, EdgeKind::Fallthrough, 16));
        second.edges = vec![
            edge(25, EdgeKind::Taken, 16),
            edge(25, EdgeKind::Fallthrough, 27),
        ];
        let g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: 0,
                end_rva: 28,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            issues: vec![],
            unvisited: vec![],
            exception: None,
            blocks: vec![init, first, setup, second, block(27, &[0xc3])],
        };
        assert_eq!(Bounds::new(false).local_iterations(&g, 16), None);
        let bounds = Bounds::new(true);
        assert_eq!(bounds.early_iterations(&g, 16), None);
        bounds.local_iterations(&g, 16)
    };
    assert_eq!(check(3), Some((0, 2)));
    assert_eq!(check(17), Some((0, 16)));
    // The saturated state covers every later visit. It must not
    // accidentally publish the bound from just the first 17 iterations.
    assert_eq!(check(80), None);
}

#[test]
fn opaque_indexed_arrays_exclude_home_saves_and_definite_stores() {
    let frame = Frame {
        saved: vec![3],
        allocation: 64,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let load = decode_typed(&[0x8b, 0x4c, 0x94, 0x20], 0).unwrap();
    let store = decode_typed(&[0x89, 0x4c, 0x94, 0x20], 0).unwrap();
    let wide = decode_typed(&[0x48, 0x89, 0x4c, 0xd4, 0x20], 0).unwrap();
    let event = Access {
        source_rva: 0,
        entry_offset: -40,
        bytes: 32,
        read: true,
        write: false,
        preserves_bytes: false,
    };
    assert!(opaque_private_array(&frame, &load, &event));
    for invalid in [
        Access {
            entry_offset: -41,
            ..event
        },
        Access {
            entry_offset: -39,
            ..event
        },
        Access {
            entry_offset: 8,
            ..event
        },
        Access { bytes: 0, ..event },
        Access {
            preserves_bytes: true,
            ..event
        },
        Access {
            read: false,
            ..event
        },
    ] {
        assert!(!opaque_private_array(&frame, &load, &invalid));
    }
    let variable = Access {
        read: false,
        ..event
    };
    assert!(opaque_private_array(&frame, &store, &variable));
    assert!(!opaque_private_array(
        &frame,
        &store,
        &Access {
            write: true,
            ..variable
        }
    ));
    assert!(!opaque_private_array(
        &frame,
        &store,
        &Access {
            bytes: 4,
            ..variable
        }
    ));
    assert!(!opaque_private_array(&frame, &wide, &variable));
}

#[test]
fn sign_extension_preserves_independent_index_bounds() {
    for opcode in [&[0x99][..], &[0x48, 0x99]] {
        let mut state = [None; 16];
        state[0] = Some(Span::one(11));
        state[1] = Some(Span::cap(3));
        state[2] = Some(Span::one(1));
        state[12] = Some(Span::one(7));
        let mut expected = state;
        expected[2] = None;
        step(&decode_typed(opcode, 0).unwrap(), &mut state, true);
        assert_eq!(state, expected);
        step(
            &decode_typed(&[0x48, 0xff, 0xc1], 0).unwrap(),
            &mut state,
            true,
        );
        assert_eq!(state[1].map(|x| (x.lo, x.hi)), Some((1, 4)));
    }
}

#[test]
fn sign_extension_discards_the_high_half_even_with_a_bounded_index() {
    for opcode in [&[0x99][..], &[0x48, 0x99]] {
        let mut state = [None; 16];
        state[2] = Some(Span::one(0));
        step(&decode_typed(opcode, 0).unwrap(), &mut state, true);
        assert_eq!(state[2], None);
        step(
            &decode_typed(&[0x48, 0x89, 0xd1], 0).unwrap(),
            &mut state,
            true,
        );
        assert_eq!(state[1], None);
    }
}

fn reverse_spill_bound(
    branch: u8,
    test_reg: u8,
    reload_slot: u8,
    base: u8,
    clobber: &[u8],
) -> Option<(u64, u64)> {
    // MOVSXD from a stack dword, CMP against four, then reject the high arm.
    let mut load = clobber.to_vec();
    load.extend([
        0x48,
        0x63,
        0x44,
        0x24,
        reload_slot,
        0xb9,
        base,
        0,
        0,
        0,
        0x48,
        0x29,
        0xc1,
    ]);
    let off = load.len() as u32;
    load.extend([0x0f, 0xb6, 0x44, 0x0c, 0x27, 0xc3]);
    let mut guard = block(
        0x1000,
        &[
            0x48,
            0x63,
            0x44,
            0x24,
            0x20,
            0x48,
            0x83,
            test_reg,
            4,
            branch,
            load.len() as u8,
        ],
    );
    let body = block(guard.end_rva, &load);
    let pc = body.begin_rva + off;
    let end = body.end_rva;
    for (kind, target) in [
        (EdgeKind::Taken, end),
        (EdgeKind::Fallthrough, body.begin_rva),
    ] {
        guard.edges.push(cfg::Edge {
            from_rva: guard.end_rva - 2,
            kind,
            target_rva: Some(target.into()),
            resolution: Resolution::Block,
            target_owner_rva: None,
            slot_rva: None,
        });
    }
    let g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: guard.begin_rva,
            end_rva: end + 1,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: vec![guard, body, block(end, &[0xc3])],
        issues: vec![],
        unvisited: vec![],
        exception: None,
    };
    Bounds::new(true).reloaded(&g, pc)
}

#[test]
fn reverse_index_requires_a_nonwrapping_difference() {
    assert_eq!(reverse_spill_bound(0x73, 0xf8, 32, 4, &[]), Some((1, 4)));
    assert_eq!(reverse_spill_bound(0x73, 0xf8, 32, 3, &[]), Some((0, 3)));
    assert_eq!(reverse_spill_bound(0x73, 0xf8, 32, 2, &[]), None);
}

#[test]
fn reverse_index_requires_the_same_guarded_stack_word() {
    // Signed guard, mismatched register, unrelated slot, overlapping store.
    assert_eq!(reverse_spill_bound(0x7d, 0xf8, 32, 4, &[]), None);
    assert_eq!(reverse_spill_bound(0x73, 0xf9, 32, 4, &[]), None);
    assert_eq!(reverse_spill_bound(0x73, 0xf8, 36, 4, &[]), None);
    assert_eq!(
        reverse_spill_bound(0x73, 0xf8, 32, 4, &[0xc6, 0x44, 0x24, 0x21, 1]),
        None
    );
}

#[test]
fn outer_index_and_addend_survive_an_inner_countdown() {
    let edge = |from_rva, kind, to: u32| cfg::Edge {
        from_rva,
        kind,
        target_rva: Some(to.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    let check = |seed, branch, limit| {
        // Independent R9 byte offset and EDX outer iteration counter.
        let mut init = block(0, &[0x31, 0xd2, 0x45, 0x31, seed]);
        let mut head = block(5, &[0xb9, 12, 0, 0, 0]);
        let mut inner = block(10, &[0xff, 0xc9, 0x75, 0xfc]);
        let mut latch = block(
            14,
            &[
                0x4c, 0x01, 0xc8, 0x42, 0x8b, 0x44, 0x0c, 0x20, 0xff, 0xc2, 0x49, 0x83, 0xc1, 4,
                0x83, 0xfa, limit, branch, 0xe4,
            ],
        );
        init.edges.push(edge(2, EdgeKind::Fallthrough, 5));
        head.edges.push(edge(5, EdgeKind::Fallthrough, 10));
        inner.edges = vec![
            edge(12, EdgeKind::Taken, 10),
            edge(12, EdgeKind::Fallthrough, 14),
        ];
        latch.edges = vec![
            edge(31, EdgeKind::Taken, 5),
            edge(31, EdgeKind::Fallthrough, 33),
        ];
        let g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: 0,
                end_rva: 34,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            issues: vec![],
            unvisited: vec![],
            exception: None,
            blocks: vec![init, head, inner, latch, block(33, &[0xc3])],
        };
        let bounds = Bounds::new(true);
        (
            bounds.outer_iterations(&g, 14),
            bounds.outer_iterations(&g, 17),
        )
    };
    assert_eq!(check(0xc9, 0x72, 4), (Some((0, 12)), Some((0, 12))));
    assert_eq!(check(0xc0, 0x72, 4), (None, None));
    assert_eq!(check(0xc9, 0x76, 4), (Some((0, 16)), Some((0, 16))));
    assert_eq!(check(0xc9, 0x72, 96), (Some((0, 380)), Some((0, 380))));
    assert_eq!(check(0xc9, 0x76, 96), (Some((0, 384)), Some((0, 384))));
    assert_eq!(check(0xc0, 0x72, 96), (None, None));
}

#[test]
fn guarded_spills_converge_and_keep_all_predecessors() {
    let check = |initial, limit, branch, clobber: &[u8], bypass| {
        let (g, pc) = spill_loop(initial, limit, branch, clobber, bypass);
        spills::guarded(&g, &BTreeMap::new())?.get(&pc).copied()
    };

    assert_eq!(check(0, 255, 0x7f, &[], false), Some((0, 255)));
    assert_eq!(check(0, 257, 0x7d, &[0x99], false), Some((0, 256)));
    assert_eq!(check(1, 1000000, 0x7d, &[], false), Some((1, 999999)));
    assert_eq!(check(u32::MAX, 257, 0x7d, &[], false), None);
    assert_eq!(check(0, 257, 0x7d, &[0x88, 0x0a], false), None);
    assert_eq!(
        check(0, 257, 0x7d, &[0xc6, 0x44, 0x24, 0x22, 0xff], false),
        None
    );
    assert_eq!(check(0, 257, 0x7d, &[0xe8, 0, 0, 0, 0], false), None);
    assert_eq!(check(400, 257, 0x7d, &[], true), None);
}

#[test]
fn high_product_bounds_read_both_inputs_before_writing() {
    let high = |code: &[u8], a, d| {
        let mut s = [None; 16];
        s[0] = a;
        s[2] = d;
        step(&decode_typed(code, 0).unwrap(), &mut s, true);
        assert_eq!(s[0], None);
        s[2]
    };
    let full = Some(Span::one(u64::MAX));
    let three = Some(Span::cap(3));
    assert_eq!(high(&[0x48, 0xf7, 0xe2], full, three), Some(Span::cap(2)));
    assert_eq!(
        high(&[0x48, 0xf7, 0xe0], full, three),
        Some(Span::cap(u64::MAX - 1))
    );
    assert_eq!(
        high(&[0xf7, 0xe2], full, None),
        Some(Span::cap(u64::from(u32::MAX - 1)))
    );
    assert_eq!(high(&[0x48, 0xf7, 0xea], full, three), None);
    assert_eq!(high(&[0x48, 0xf7, 0xf2], full, three), None);
    assert_eq!(high(&[0x66, 0xf7, 0xe2], full, three), None);
}

// A stored index reaches the access through a short unsigned guard.
// The other arm contains a helper call. It has no preservation summary.
fn checked_qword_index(
    store: &[u8],
    branch: u8,
    limit: u8,
    before_load: &[u8],
    bypass: bool,
) -> Option<(u64, u64)> {
    let edge = |from_rva, kind, to: u32| cfg::Edge {
        from_rva,
        kind,
        target_rva: Some(to.into()),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    let mut entry = block(0, &[0x75, store.len() as u8]);
    let mut init = block(entry.end_rva, store);
    let mut guard = block(
        init.end_rva,
        &[0x48, 0x83, 0x7c, 0x24, 0x28, limit, branch, 2],
    );
    let mut skip = block(guard.end_rva, &[0xeb, 5]);
    let mut call = block(skip.end_rva, &[0xe8, 0x10, 0, 0, 0]);
    let mut bytes = before_load.to_vec();
    bytes.extend([
        0x48, 0x8b, 0x44, 0x24, 0x28, 0xc6, 0x44, 0x04, 0x20, 0, 0xc3,
    ]);
    let body = block(call.end_rva, &bytes);
    let pc = body.begin_rva + before_load.len() as u32 + 5;
    init.edges.push(edge(
        init.instructions.last()?.rva,
        EdgeKind::Fallthrough,
        guard.begin_rva,
    ));
    guard.edges = vec![
        edge(guard.end_rva - 2, EdgeKind::Taken, call.begin_rva),
        edge(guard.end_rva - 2, EdgeKind::Fallthrough, skip.begin_rva),
    ];
    skip.edges
        .push(edge(skip.begin_rva, EdgeKind::Jump, body.begin_rva));
    call.edges
        .push(edge(call.begin_rva, EdgeKind::Continuation, body.begin_rva));
    let mut blocks = vec![];
    if bypass {
        entry.edges = vec![
            edge(0, EdgeKind::Fallthrough, init.begin_rva),
            edge(0, EdgeKind::Taken, guard.begin_rva),
        ];
        blocks.push(entry);
    }
    blocks.extend([init, guard, skip, call, body]);
    let g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: blocks[0].begin_rva,
            end_rva: blocks.last()?.end_rva,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks,
        issues: vec![],
        unvisited: vec![],
        exception: None,
    };
    spills::guarded(&g, &BTreeMap::new())?.get(&pc).copied()
}

const INDEX_ONE: &[u8] = &[0x48, 0xc7, 0x44, 0x24, 0x28, 1, 0, 0, 0];

#[test]
fn qword_index_requires_an_impossible_call_edge() {
    for (op, limit, safe) in [
        (0x73, 2, true),
        (0x73, 1, false), // jae
        (0x72, 1, true),
        (0x72, 2, false), // jb
        (0x77, 1, true),
        (0x77, 0, false), // ja
        (0x76, 0, true),
        (0x76, 1, false), // jbe
        (0x7d, 2, false), // signed branch
    ] {
        assert_eq!(
            checked_qword_index(INDEX_ONE, op, limit, &[], false),
            safe.then_some((1, 1)),
            "{op:x} {limit}"
        );
    }
    // A second predecessor with no slot fact reopens the helper path.
    assert_eq!(checked_qword_index(INDEX_ONE, 0x73, 2, &[], true), None);
}

#[test]
fn qword_index_invalidates_all_eight_bytes() {
    for off in 0x27..=0x30 {
        let store = [0xc6, 0x44, 0x24, off, 0xff];
        assert_eq!(
            checked_qword_index(INDEX_ONE, 0x73, 2, &store, false),
            (!(0x28..0x30).contains(&off)).then_some((1, 1))
        );
    }
    assert_eq!(
        checked_qword_index(INDEX_ONE, 0x73, 2, &[0x88, 0x0a], false),
        None
    );
    assert_eq!(
        checked_qword_index(INDEX_ONE, 0x73, 2, &[0x89, 0x44, 0x24, 0x28], false),
        None
    );
}

#[test]
fn qword_index_requires_full_width_and_preserves_high_bits() {
    // Dword store, same address, unknown upper half.
    assert_eq!(
        checked_qword_index(&INDEX_ONE[1..], 0x73, 2, &[], false),
        None
    );
    let mut store = vec![0x48, 0xb8];
    store.extend(0x1_0000_0001u64.to_le_bytes());
    store.extend([0x48, 0x89, 0x44, 0x24, 0x28]);
    assert_eq!(checked_qword_index(&store, 0x73, 2, &[], false), None);
    assert_eq!(
        checked_qword_index(&store, 0x72, 2, &[], false),
        Some((0x1_0000_0001, 0x1_0000_0001))
    );
}
