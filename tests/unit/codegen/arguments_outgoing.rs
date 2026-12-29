use super::*;
use volcanica_x64::decode_typed;

#[test]
fn vector_reads_preserve_caller_state_without_creating_writes() {
    let frame = Frame {
        saved: vec![],
        allocation: 88,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let step = |state: State, bytes: &[u8]| state.step(&frame, &decode_typed(bytes, 0).unwrap());
    let state = step(State::default(), &[0x48, 0x8d, 0x4c, 0x24, 0x20]).unwrap();
    assert_eq!(state.aliases[1], Some(32));
    let state = step(state, &[0x0f, 0x54, 0x31]).unwrap(); // andps xmm6,[rcx]
    assert_eq!(state.written, 0);
    let state = step(state, &[0x48, 0x89, 0x11]).unwrap(); // mov [rcx],rdx
    assert_eq!(state.written, 0xff);
    let again = step(state, &[0x0f, 0x54, 0xf0]).unwrap();
    assert!(state == again);
    assert!(step(state, &[0x0f, 0x50, 0xe0]).is_none()); // movmskps esp,xmm0
}

// Physical frame setup is complete at +4. The outgoing argument store
// precedes the delayed XMM save and must survive to the first call only.
#[test]
fn interleaved_caller_replays_post_allocation_bytes_and_loop_edges() {
    let mut pc = 0x1000;
    let mut block = |bytes: &[u8]| {
        let begin_rva = pc;
        let mut instructions = vec![];
        let mut rest = bytes;
        while !rest.is_empty() {
            let instruction = decode_typed(rest, pc).unwrap();
            let rva = pc;
            pc += u32::from(instruction.len);
            rest = &rest[usize::from(instruction.len)..];
            instructions.push(cfg::Located { rva, instruction });
        }
        cfg::Block {
            begin_rva,
            end_rva: pc,
            instructions,
            edges: vec![],
        }
    };
    let mut blocks = vec![
        block(&[
            0x48, 0x83, 0xec, 88, 0x48, 0x89, 0x4c, 0x24, 32, 0x0f, 0x29, 0x74, 0x24, 64,
        ]),
        block(&[0xe8, 0, 1, 0, 0]),
        block(&[0x85, 0xc9, 0x66, 0x90]),
        block(&[0xe8, 0, 2, 0, 0]),
        block(&[0x0f, 0x28, 0x74, 0x24, 64, 0x48, 0x83, 0xc4, 88, 0xc3]),
    ];
    let edge = |from, to, kind| cfg::Edge {
        from_rva: from,
        target_rva: Some(to),
        kind,
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    for i in 0..4 {
        let from = blocks[i].instructions.last().unwrap().rva;
        let to = i64::from(blocks[i + 1].begin_rva);
        let kind = if i % 2 == 1 {
            EdgeKind::Continuation
        } else {
            EdgeKind::Fallthrough
        };
        if kind == EdgeKind::Continuation {
            let dst = blocks[i].instructions[0]
                .instruction
                .direct_target()
                .unwrap();
            blocks[i].edges.push(cfg::Edge {
                resolution: Resolution::OtherRange,
                ..edge(from, dst, EdgeKind::Call)
            });
        }
        blocks[i].edges.push(edge(from, to, kind));
    }
    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: pc,
            unwind_rva: Some(0x2000),
        },
        blocks,
        issues: vec![],
        unvisited: vec![],
        origin: cfg::Origin::Runtime,
        exception: None,
    };
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 14,
        frame_register: None,
        frame_offset: 0,
        stack_bytes: 88,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
        codes: vec![
            Code {
                end_offset: 14,
                op: Operation::SaveXmm {
                    register: 6,
                    offset: 64,
                },
            },
            Code {
                end_offset: 4,
                op: Operation::Allocate { bytes: 88 },
            },
        ],
    };
    let replay = |g: &cfg::Graph, u: &UnwindInfo| {
        let (frame, start) = chained_setup(g, u, None).unwrap();
        assert_eq!(start, 0x1004);
        let (capacity, sites) = outgoing_in_frame(g, None, frame, start).unwrap();
        assert_eq!(capacity, 64);
        assert_eq!(sites[&0x1017], Some(0));
        // The physical store to the saved XMM slot is outside capacity.
        sites[&0x100e].map(|written| written & bytes(0, (capacity - 32) as u16))
    };
    assert_eq!(replay(&g, &u), Some(0xff));
    g.blocks[2].instructions[1].instruction = decode_typed(&[0x75, 0xf7], 0x1015).unwrap();
    g.blocks[2]
        .edges
        .push(edge(0x1015, 0x100e, EdgeKind::Taken));
    assert_eq!(replay(&g, &u), Some(0));
    g.blocks[2].edges.pop();
    g.blocks[2].instructions[1].instruction = decode_typed(&[0x66, 0x90], 0x1015).unwrap();
    u.codes[0].end_offset -= 1;
    assert!(chained_setup(&g, &u, None).is_none());
    u.codes[0].end_offset += 1;
    u.handler_rva = Some(0x2000);
    assert!(chained_setup(&g, &u, None).is_none());
    u.handler_rva = None;
    g.blocks[2].instructions[1].instruction = decode_typed(&[0x75, 0xe9], 0x1015).unwrap();
    g.blocks[2]
        .edges
        .push(edge(0x1015, 0x1000, EdgeKind::Taken));
    assert!(chained_setup(&g, &u, None).is_none());
}

fn caller_block(begin: u32, code: &[u8], edges: &[(EdgeKind, u32)]) -> cfg::Block {
    let mut pc = begin;
    let mut instructions = vec![];
    while pc - begin < code.len() as u32 {
        let i = decode_typed(&code[(pc - begin) as usize..], pc).unwrap();
        let len = i.len;
        instructions.push(cfg::Located {
            rva: pc,
            instruction: i,
        });
        pc += u32::from(len);
    }
    let edges = edges
        .iter()
        .map(|&(kind, to)| cfg::Edge {
            from_rva: instructions.last().unwrap().rva,
            kind,
            target_rva: Some(i64::from(to)),
            resolution: if matches!(kind, EdgeKind::Call | EdgeKind::Jump) {
                Resolution::OtherRange
            } else {
                Resolution::Block
            },
            target_owner_rva: None,
            slot_rva: None,
        })
        .collect();
    cfg::Block {
        begin_rva: begin,
        end_rva: pc,
        instructions,
        edges,
    }
}

fn caller_fixture(blocks: Vec<cfg::Block>, alloc: u8) -> (cfg::Graph, UnwindInfo) {
    use volcanica_core::unwind::Code;
    let g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: blocks.last().unwrap().end_rva,
            unwind_rva: Some(0x2000),
        },
        blocks,
        origin: cfg::Origin::Runtime,
        issues: vec![],
        unvisited: vec![],
        exception: None,
    };
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: alloc,
        frame_register: None,
        frame_offset: 0,
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
        codes: vec![Code {
            end_offset: alloc,
            op: Operation::Allocate { bytes: 56 },
        }],
    };
    (g, u)
}

#[test]
fn guarded_caller_proves_only_the_allocated_arm() {
    let (mut g, mut u) = caller_fixture(
        vec![
            caller_block(
                0x1000,
                &[0x85, 0xd2, 0x7e, 0x12],
                &[(EdgeKind::Taken, 0x1016), (EdgeKind::Fallthrough, 0x1004)],
            ),
            caller_block(
                0x1004,
                &[
                    0x48, 0x83, 0xec, 56, 0x48, 0x89, 0x4c, 0x24, 32, 0xe8, 0xee, 0x0f, 0, 0,
                ],
                &[(EdgeKind::Call, 0x2000), (EdgeKind::Continuation, 0x1012)],
            ),
            caller_block(
                0x1012,
                &[0x48, 0x83, 0xc4, 56],
                &[(EdgeKind::Fallthrough, 0x1016)],
            ),
            caller_block(0x1016, &[0xc3], &[]),
        ],
        8,
    );
    let (frame, start) = chained_setup(&g, &u, None).unwrap();
    assert_eq!(start, 0x1008);
    let (capacity, sites) = outgoing_in_frame(&g, None, frame, start).unwrap();
    assert_eq!((capacity, sites[&0x100d]), (56, Some(255)));
    u.codes[0].end_offset -= 1;
    assert!(chained_setup(&g, &u, None).is_none());
    u.codes[0].end_offset += 1;
    g.blocks[0].edges[0].target_rva = Some(0x1008);
    assert!(chained_setup(&g, &u, None).is_none());
    g.blocks[0].edges[0].target_rva = Some(0x1016);
    g.blocks[3] = caller_block(0x1016, &[0x90, 0xc3], &[]);
    assert!(chained_setup(&g, &u, None).is_none());
}

#[test]
fn delayed_caller_tail_requires_complete_release() {
    use volcanica_core::unwind::Code;
    let (mut g, mut u) = caller_fixture(
        vec![
            caller_block(
                0x1000,
                &[0x48, 0x83, 0xec, 56, 0x85, 0xd2, 0x75, 9],
                &[(EdgeKind::Taken, 0x1011), (EdgeKind::Fallthrough, 0x1008)],
            ),
            caller_block(
                0x1008,
                &[0x48, 0x83, 0xc4, 56, 0xe9, 0xef, 0x0f, 0, 0],
                &[(EdgeKind::Jump, 0x2000)],
            ),
            caller_block(
                0x1011,
                &[
                    0x48, 0x89, 0x5c, 0x24, 48, 0x48, 0x8b, 0x5c, 0x24, 48, 0x48, 0x83, 0xc4, 56,
                    0xc3,
                ],
                &[],
            ),
        ],
        4,
    );
    u.prologue_size = 22;
    u.codes.insert(
        0,
        Code {
            end_offset: 22,
            op: Operation::Save {
                register: 3,
                offset: 48,
            },
        },
    );
    let (frame, start) = chained_setup(&g, &u, None).unwrap();
    assert_eq!((start, frame.usable()), (0x1004, 48));
    g.blocks[1].instructions[0].instruction =
        decode_typed(&[0x48, 0x83, 0xc4, 40], 0x1008).unwrap();
    assert!(chained_setup(&g, &u, None).is_none());
}

#[test]
fn stack_extent_counts_only_fully_determined_updates() {
    let frame = Frame {
        allocation: 88,
        saved: vec![],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let step = |s: State, b: &[u8]| s.step_constants(&frame, &decode_typed(b, 0).unwrap());
    let ones = &[0x48, 0x83, 0x4c, 0x24, 0x28, 0xff]; // or qword [rsp+40],-1
    let word = step(State::default(), ones).unwrap();
    assert_eq!(word.written, 0xff00);
    assert!(
        State::default()
            .step(&frame, &decode_typed(ones, 0).unwrap())
            .is_none_or(|s| s.written == 0)
    );
    let both = step(word, &[0x83, 0x64, 0x24, 0x20, 0]).unwrap();
    assert_eq!(both.written, 0xff0f);
    assert_eq!(both.meet(word).written, 0xff00);
    assert_eq!(both.meet(State::default()).written, 0);
    for bytes in [
        &[0x48, 0x83, 0x4c, 0x24, 0x28, 0x7f][..], // partial OR
        &[0x48, 0x81, 0x4c, 0x24, 0x28, 0xff, 0, 0, 0], // only low byte set
        &[0x83, 0x64, 0x24, 0x20, 1],              // partial AND
        &[0xf0, 0x48, 0x83, 0x4c, 0x24, 0x28, 0xff], // atomic
        &[0x48, 0x83, 0x4c, 0x04, 0x28, 0xff],     // unknown index
        &[0x48, 0x83, 0x4c, 0x24, 0x18, 0xff],     // shadow space
    ] {
        assert!(
            step(State::default(), bytes).is_none_or(|x| x.written == 0),
            "{bytes:x?}"
        );
    }
}
