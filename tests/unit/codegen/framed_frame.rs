use super::*;
use volcanica_x64::decode_typed;

fn setup(offset: i32) -> [Decoded; 3] {
    let mut lea = vec![0x48, 0x8d, 0xac, 0x24];
    lea.extend(offset.to_le_bytes());
    [
        decode_typed(&[0x55], 0).unwrap(),
        decode_typed(&[0x48, 0x81, 0xec, 0, 1, 0, 0], 1).unwrap(),
        decode_typed(&lea, 8).unwrap(),
    ]
}

#[test]
fn all_unwind_biases_preserve_entry_relative_slots() {
    for units in 0..16u8 {
        let offset = 16 * i32::from(units);
        let code = setup(offset);
        let frame = Frame::decode(code.iter(), code.len()).unwrap();
        assert_eq!(frame.frame_pointer, Some(offset - 264));
        assert_eq!(
            frame.encode_unwind().unwrap(),
            [1, 16, 4, (units << 4) | 5, 16, 3, 8, 1, 32, 0, 1, 0x50]
        );
        let mut load = vec![0x48, 0x8b, 0x85];
        load.extend((32 - offset).to_le_bytes());
        let item = cfg::Located {
            rva: 16,
            instruction: decode_typed(&load, 16).unwrap(),
        };
        let access = slots::access(&frame, &item, 4, false, false)
            .unwrap()
            .unwrap();
        assert_eq!(access.entry_offset, -232);
        assert!(access.read && !access.write);
    }
}

#[test]
fn inherited_cleanup_requires_matching_handler_and_nonoverlapping_saves() {
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 0,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 0,
                op: Operation::Save {
                    register: 3,
                    offset: 40,
                },
            },
            Code {
                end_offset: 0,
                op: Operation::Save {
                    register: 5,
                    offset: 32,
                },
            },
            Code {
                end_offset: 0,
                op: Operation::Allocate { bytes: 56 },
            },
        ],
        stack_bytes: 56,
        exception_handler: true,
        termination_handler: true,
        handler_rva: Some(0x1000),
        chain: None,
    };
    let checked = |u: &UnwindInfo| Frame::inherited_record(u, true, Some(0x1000));
    let frame = checked(&u).unwrap();
    assert!(frame.check_unwind(&u).is_err());
    assert!(Frame::inherited_record(&u, true, Some(0x2000)).is_err());
    u.codes[0].end_offset = 1;
    assert!(checked(&u).is_err());
    u.codes[0].end_offset = 0;
    for offset in [0, 24, 32, 33, 56] {
        u.codes[0].op = Operation::Save {
            register: 3,
            offset,
        };
        assert!(checked(&u).is_err());
    }
}

#[test]
fn reject_invalid_frame_setup_and_release() {
    for displacement in [-16, 1, 8, 248, 256] {
        assert!(Frame::decode(setup(displacement).iter(), 3).is_err());
    }
    let mut code = setup(64);
    assert!(Frame::decode(code[1..].iter(), 2).is_err());
    assert!(Frame::decode(code.iter().chain(&code[2..]), 4).is_err());
    // An indexed expression is not a fixed displacement from RSP.
    code[2] = decode_typed(&[0x48, 0x8d, 0x6c, 0x0c, 0x40], 8).unwrap();
    assert!(Frame::decode(code.iter(), 3).is_err());
    let frame = Frame::decode(setup(64).iter(), 3).unwrap();
    let free = decode_typed(&[0x48, 0x83, 0xec, 0x80], 16).unwrap();
    let pop = decode_typed(&[0x5d], 20).unwrap();
    let ret = decode_typed(&[0xc3], 21).unwrap();
    assert!(frame.epilogue(&[&free, &pop, &ret]).is_err());
}

#[test]
fn delayed_region_save_tracks_breakpoints_calls_and_explicit_clobbers() {
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: decode_typed(bytes, rva).unwrap(),
    };
    let edge = |kind, dst| cfg::Edge {
        kind,
        from_rva: 4,
        target_rva: Some(dst),
        resolution: cfg::Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    for (bytes, valid) in [
        (&[0x99][..], true),                  // cdq
        (&[0x48, 0x99], true),                // cqo
        (&[0x48, 0xf7, 0xfb], true),          // idiv rbx reads the pending save
        (&[0xf7, 0xf3], true),                // div ebx
        (&[0x0f, 0xbd, 0xc3], true),          // bsr eax,ebx
        (&[0x0f, 0xbd, 0xd8], false),         // bsr ebx,eax
        (&[0x0f, 0x48, 0xd8], false),         // cmovs ebx,eax
        (&[0xcc], true),                      // terminal INT3
        (&[0x0f, 0x0b], false),               // no inferred continuation for UD2
        (&[0xff, 0x10], true),                // call [rax]
        (&[0xf0, 0x0f, 0xc1, 0x01], true),    // xadd [rcx], eax
        (&[0xf0, 0x0f, 0xc1, 0x19], false),   // clobbers pending RBX
        (&[0xf0, 0x0f, 0xc1, 0x21], false),   // clobbers ESP
        (&[0x0f, 0x94, 0xc3], false),         // sete bl
        (&[0x0f, 0x2f, 0xf0], true),          // comiss xmm6, xmm0
        (&[0x0f, 0x18, 0x09], true),          // prefetcht0 [rcx]
        (&[0x66, 0x0f, 0x73, 0xd8, 8], true), // psrldq xmm0, 8
        (&[0x0f, 0x94, 0xc0], true),          // sete al
    ] {
        let save = 6 + bytes.len() as u32;
        let end = save + 5;
        let op = loc(6, bytes);
        let mut edges = vec![];
        if op.instruction.flow != Flow::Trap {
            let call = op.instruction.flow == Flow::Call;
            let mut next = edge(
                if call {
                    cfg::EdgeKind::Continuation
                } else {
                    cfg::EdgeKind::Fallthrough
                },
                save.into(),
            );
            next.from_rva = 6;
            edges.push(next);
            if call {
                edges.push(cfg::Edge {
                    from_rva: 6,
                    kind: cfg::EdgeKind::Call,
                    target_rva: None,
                    resolution: cfg::Resolution::Indirect,
                    target_owner_rva: None,
                    slot_rva: None,
                });
            }
        }
        let g = cfg::Graph {
            range: cfg::CodeRange {
                begin_rva: 0,
                end_rva: end,
                unwind_rva: None,
            },
            origin: cfg::Origin::Runtime,
            exception: None,
            issues: vec![],
            unvisited: vec![],
            blocks: vec![
                cfg::Block {
                    begin_rva: 0,
                    end_rva: 6,
                    instructions: vec![
                        loc(0, &[0x48, 0x83, 0xec, 40]),
                        loc(4, &[0x74, bytes.len() as u8]),
                    ],
                    edges: vec![
                        edge(cfg::EdgeKind::Taken, save.into()),
                        edge(cfg::EdgeKind::Fallthrough, 6),
                    ],
                },
                cfg::Block {
                    begin_rva: 6,
                    end_rva: save,
                    instructions: vec![op],
                    edges,
                },
                cfg::Block {
                    begin_rva: save,
                    end_rva: end,
                    instructions: vec![loc(save, &[0x48, 0x89, 0x5c, 0x24, 48])],
                    edges: vec![],
                },
            ],
        };
        let u = UnwindInfo {
            version: 1,
            epilogues: vec![],
            prologue_size: end as u8,
            frame_register: None,
            frame_offset: 0,
            codes: vec![
                Code {
                    end_offset: end as u8,
                    op: Operation::Save {
                        register: 3,
                        offset: 48,
                    },
                },
                Code {
                    end_offset: 4,
                    op: Operation::Allocate { bytes: 40 },
                },
            ],
            stack_bytes: 40,
            exception_handler: false,
            termination_handler: false,
            handler_rva: None,
            chain: None,
        };
        let result = homes::split_region(&g, &u, None);
        assert_eq!(result.is_ok(), valid, "{bytes:x?} {:?}", result.err());
        assert!(homes::decode_split(&g, &u).is_err());
    }
}

#[test]
fn guarded_frame_requires_exact_edges_release_and_plain_return() {
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: decode_typed(bytes, rva).unwrap(),
    };
    let edge = |kind, dst| cfg::Edge {
        kind,
        from_rva: 2,
        target_rva: Some(dst),
        resolution: cfg::Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };

    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: 15,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: vec![
            cfg::Block {
                begin_rva: 0,
                end_rva: 4,
                instructions: vec![loc(0, &[0x85, 0xc9]), loc(2, &[0x74, 10])],
                edges: vec![
                    edge(cfg::EdgeKind::Taken, 14),
                    edge(cfg::EdgeKind::Fallthrough, 4),
                ],
            },
            cfg::Block {
                begin_rva: 4,
                end_rva: 9,
                instructions: vec![loc(4, &[0x53]), loc(5, &[0x48, 0x83, 0xec, 32])],
                edges: vec![],
            },
            cfg::Block {
                begin_rva: 9,
                end_rva: 14,
                instructions: vec![loc(9, &[0x48, 0x83, 0xc4, 32]), loc(13, &[0x5b])],
                edges: vec![],
            },
            cfg::Block {
                begin_rva: 14,
                end_rva: 15,
                instructions: vec![loc(14, &[0xc3])],
                edges: vec![],
            },
        ],
    };
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 9,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 9,
                op: Operation::Allocate { bytes: 32 },
            },
            Code {
                end_offset: 5,
                op: Operation::Push { register: 3 },
            },
        ],
        stack_bytes: 40,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let split = EntrySplit::prove(&g, &u).unwrap();
    assert!(split.released(&g.blocks[2], &u, &BTreeMap::new()));
    let guard = EntrySplit::relocated(&g, &u).unwrap();
    let frame = homes::decode(&g, &u, None, true).unwrap();
    g.blocks[1].edges.push(cfg::Edge {
        from_rva: 5,
        ..edge(cfg::EdgeKind::Fallthrough, 9)
    });
    g.blocks[2].edges.push(cfg::Edge {
        from_rva: 13,
        ..edge(cfg::EdgeKind::Fallthrough, 14)
    });
    assert!(frame.shared_epilogues(&g).is_none());
    assert!(frame.release_paths(&g, Some(guard)).is_some());
    g.blocks[0].instructions[0] = loc(0, &[0x85, 0x09]);
    assert!(EntrySplit::relocated(&g, &u).is_none());
    g.blocks[0].instructions[0] = loc(0, &[0x85, 0xc9]);
    assert_eq!(homes::decode(&g, &u, None, true).unwrap().size(), 40);
    g.blocks[2].instructions[1] = loc(13, &[0x5d]);
    assert!(frame.release_paths(&g, Some(guard)).is_none());
    assert!(!split.released(&g.blocks[2], &u, &BTreeMap::new()));
    g.blocks[2].instructions[1] = loc(13, &[0x5b]);
    g.blocks[2].instructions[0] = loc(9, &[0x48, 0x83, 0xc4, 40]);
    assert!(!split.released(&g.blocks[2], &u, &BTreeMap::new()));
    g.blocks[0].edges[0].target_rva = Some(13);
    assert!(EntrySplit::prove(&g, &u).is_none());
    g.blocks[0].edges[0].target_rva = Some(14);
    g.blocks[3].instructions[0] = loc(14, &[0xc2, 8, 0]);
    assert!(EntrySplit::prove(&g, &u).is_none());
}

#[test]
fn shared_return_requires_exact_primary_and_child_reloads() {
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 10,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 10,
                op: Operation::Save {
                    register: 6,
                    offset: 0x40,
                },
            },
            Code {
                end_offset: 5,
                op: Operation::Allocate { bytes: 0x38 },
            },
        ],
        stack_bytes: 0x38,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let split = EntrySplit {
        captured: false,
        setup: 4,
        leaf: 0x50,
    };
    let block = |bytes: &[u8]| {
        let mut pc = split.leaf - bytes.len() as u32;
        let mut b = cfg::Block {
            begin_rva: pc,
            end_rva: split.leaf,
            instructions: vec![],
            edges: vec![],
        };
        while pc < split.leaf {
            let instruction = decode_typed(&bytes[(pc - b.begin_rva) as usize..], pc).unwrap();
            let rva = pc;
            pc += u32::from(instruction.len);
            b.instructions.push(cfg::Located { rva, instruction });
        }
        b
    };
    let tail = [
        0x0f, 0x28, 0x74, 0x24, 0x20, // xmm6
        0x48, 0x8b, 0x74, 0x24, 0x40, // rsi
        0x48, 0x83, 0xc4, 0x38,
    ];
    let saves = BTreeMap::from([(22, (0x20, 0x30))]);
    assert!(split.released(&block(&tail), &u, &saves));
    let swapped = [&tail[5..10], &tail[..5], &tail[10..]].concat();
    assert!(split.released(&block(&swapped), &u, &saves));
    for (at, wrong) in [
        (2, 0x7c),
        (4, 0x10),
        (5, 0x40),
        (7, 0x7c),
        (9, 0x30),
        (13, 0x28),
    ] {
        let mut bad = tail;
        bad[at] = wrong;
        assert!(!split.released(&block(&bad), &u, &saves));
    }
    assert!(!split.released(&block(&tail[5..]), &u, &saves));
    let clobber = [&tail[..10], &[0x31, 0xf6], &tail[10..]].concat();
    assert!(!split.released(&block(&clobber), &u, &saves));
    // Restore one child XMM before computing the alias for the
    // primary integer reload. The physical pop still follows the move.
    let mut via = u.clone();
    via.codes.push(Code { end_offset: 1, op: Operation::Push { register: 7 } });
    via.stack_bytes += 8;
    let r11 = [
        0x0f, 0x28, 0x74, 0x24, 0x20, // movaps xmm6,[rsp+32]
        0x4c, 0x8d, 0x5c, 0x24, 0x38, // lea r11,[rsp+56]
        0x49, 0x8b, 0x73, 0x08, // mov rsi,[r11+8]
        0x49, 0x8b, 0xe3, 0x5f, // mov rsp,r11 then pop rdi
    ];
    assert!(split.released(&block(&r11), &via, &saves));
    for (at, wrong) in [(4, 0x30), (9, 0x30), (13, 0x10), (16, 0xe2), (17, 0x5e)] {
        let mut bad = r11;
        bad[at] = wrong;
        assert!(!split.released(&block(&bad), &via, &saves));
    }
    let interrupted = [&r11[..14], &[0x45, 0x31, 0xdb], &r11[14..]].concat();
    assert!(!split.released(&block(&interrupted), &via, &saves));
    let late_alias = [&r11[..5], &r11[10..14], &r11[5..10], &r11[14..]].concat();
    assert!(!split.released(&block(&late_alias), &via, &saves));
    let late = BTreeMap::from([(22, (0x20, 0x48))]);
    assert!(!split.released(&block(&tail), &u, &late));
    u.codes[0].op = Operation::SaveXmm {
        register: 6,
        offset: 0x20,
    };
    assert!(!split.released(&block(&tail), &u, &saves));
}

#[test]
fn guarded_probe_has_a_unique_continuation_and_exact_size() {
    use cfg::EdgeKind::*;
    let edge = |kind, from_rva, to| cfg::Edge {
        kind,
        from_rva,
        target_rva: Some(to),
        resolution: cfg::Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: decode_typed(bytes, rva).unwrap(),
    };
    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: 24,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: vec![
            cfg::Block {
                begin_rva: 0,
                end_rva: 4,
                instructions: vec![loc(0, &[0x85, 0xc9]), loc(2, &[0x74, 19])],
                edges: vec![edge(Taken, 2, 23), edge(Fallthrough, 2, 4)],
            },
            cfg::Block {
                begin_rva: 4,
                end_rva: 15,
                instructions: vec![
                    loc(4, &[0x53]),
                    loc(5, &[0xb8, 32, 0, 0, 0]),
                    loc(10, &[0xe8, 32, 0, 0, 0]),
                ],
                edges: vec![edge(Continuation, 10, 15)],
            },
            cfg::Block {
                begin_rva: 15,
                end_rva: 23,
                instructions: vec![
                    loc(15, &[0x48, 0x2b, 0xe0]),
                    loc(18, &[0x48, 0x83, 0xc4, 32]),
                    loc(22, &[0x5b]),
                ],
                edges: vec![edge(Fallthrough, 22, 23)],
            },
            cfg::Block {
                begin_rva: 23,
                end_rva: 24,
                instructions: vec![loc(23, &[0xc3])],
                edges: vec![],
            },
        ],
    };
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 18,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 18,
                op: Operation::Allocate { bytes: 32 },
            },
            Code {
                end_offset: 5,
                op: Operation::Push { register: 3 },
            },
        ],
        stack_bytes: 40,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let p = allocate::Probe {
        call: 10,
        subtract: 15,
        bytes: 32,
    };
    assert!(EntrySplit::prove(&g, &u).is_none());
    assert_eq!(homes::decode(&g, &u, Some(p), true).unwrap().size(), 40);
    for bad in [
        allocate::Probe { call: 5, ..p },
        allocate::Probe { subtract: 18, ..p },
        allocate::Probe { bytes: 48, ..p },
    ] {
        assert!(homes::decode(&g, &u, Some(bad), true).is_err());
    }
    g.blocks[2].edges.push(edge(Jump, 22, 15));
    assert!(EntrySplit::with_probe(&g, &u, Some(p)).is_none());
    assert!(homes::decode(&g, &u, Some(p), true).is_err());
}

#[test]
fn guard_capture_requires_an_unconditional_full_overwrite() {
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: decode_typed(bytes, rva).unwrap(),
    };
    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: 11,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: vec![
            cfg::Block {
                begin_rva: 0,
                end_rva: 2,
                instructions: vec![loc(0, &[0x74, 8])],
                edges: vec![],
            },
            cfg::Block {
                begin_rva: 2,
                end_rva: 8,
                instructions: vec![loc(2, &[0x48, 0x89, 0xe0]), loc(5, &[0x48, 0x89, 0xce])],
                edges: vec![cfg::Edge {
                    kind: cfg::EdgeKind::Fallthrough,
                    from_rva: 5,
                    target_rva: Some(8),
                    resolution: cfg::Resolution::Block,
                    target_owner_rva: None,
                    slot_rva: None,
                }],
            },
            cfg::Block {
                begin_rva: 8,
                end_rva: 10,
                instructions: vec![loc(8, &[0x31, 0xc0])],
                edges: vec![],
            },
        ],
    };
    assert!(killed_capture(&g, 5, 0));
    assert!(!killed_capture(&g, 5, 11));
    for bytes in [
        [0x48, 0x89, 0xc6], // copy the alias
        [0x48, 0x8b, 0x00], // read through it before redefining RAX
        [0x48, 0x89, 0x01], // store the alias
        [0x66, 0x31, 0xc0], // clear AX only
    ] {
        g.blocks[1].instructions[1] = loc(5, &bytes);
        assert!(!killed_capture(&g, 5, 0));
    }
    g.blocks[1].instructions[1] = loc(5, &[0x48, 0x89, 0xce]);
    g.blocks[1].edges[0].kind = cfg::EdgeKind::Taken;
    assert!(!killed_capture(&g, 5, 0));
}
