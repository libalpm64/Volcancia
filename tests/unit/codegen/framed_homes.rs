use super::*;
use volcanica_x64::decode_typed;

fn setup_blocks(blocks: &[&[u8]]) -> cfg::Graph {
    let mut pc = 0x1000;
    let blocks = blocks
        .iter()
        .map(|bytes| {
            let begin_rva = pc;
            let mut bytes = *bytes;
            let mut instructions = Vec::new();
            while !bytes.is_empty() {
                let instruction = decode_typed(bytes, pc).unwrap();
                let rva = pc;
                pc += u32::from(instruction.len);
                bytes = &bytes[usize::from(instruction.len)..];
                instructions.push(cfg::Located { rva, instruction });
            }
            cfg::Block {
                begin_rva,
                end_rva: pc,
                instructions,
                edges: vec![],
            }
        })
        .collect();
    cfg::Graph {
        origin: cfg::Origin::Runtime,
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: pc,
            unwind_rva: Some(0x2000),
        },
        blocks,
        exception: None,
        issues: vec![],
        unvisited: vec![],
    }
}

#[test]
fn native_dispatch_argument_prefix_is_tied_to_the_v2_stack_record() {
    let code = [
        0x48, 0x8b, 0xc4, // mov rax,rsp
        0x44, 0x88, 0x40, 24, // mov [rax+24],r8b
        0x48, 0x89, 0x50, 16, // mov [rax+16],rdx
        0x53, 0x48, 0x83, 0xec, 32, // push rbx; sub rsp,32
        0x48, 0x83, 0xc4, 32, 0x5b, 0xc3,
    ];
    let g = setup_blocks(&[&code]);
    let mut u = UnwindInfo {
        version: 2,
        epilogues: vec![volcanica_core::unwind::Epilogue {
            begin_rva: 0x1010,
            size: 6,
        }],
        prologue_size: 16,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 16,
                op: Operation::Allocate { bytes: 32 },
            },
            Code {
                end_offset: 12,
                op: Operation::Push { register: 3 },
            },
        ],
        stack_bytes: 40,
        exception_handler: true,
        termination_handler: false,
        handler_rva: Some(0x3000),
        chain: None,
    };
    assert!(v2_dispatch_prefix(&g, &u).is_some());
    let mut wrong_home = code;
    wrong_home[6] = 16;
    assert!(v2_dispatch_prefix(&setup_blocks(&[&wrong_home]), &u).is_none());
    u.codes[1].end_offset -= 1;
    assert!(v2_dispatch_prefix(&g, &u).is_none());
    u.codes[1].end_offset += 1;
    u.termination_handler = true;
    assert!(v2_dispatch_prefix(&g, &u).is_none());
    u.termination_handler = false;
    u.epilogues.clear();
    assert!(v2_dispatch_prefix(&g, &u).is_none());
}

#[test]
fn cleanup_trailer_must_exactly_fill_the_declared_prologue() {
    let code = [
        0x48, 0x83, 0xec, 56, // sub rsp,56
        0x48, 0xc7, 0x44, 0x24, 40, 0xfe, 0xff, 0xff, 0xff,
    ]; // mov qword [rsp+40],-2
    let g = setup_blocks(&[&code]);
    let f = Frame::decode(g.instructions().map(|l| &l.instruction), 1).unwrap();
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 13,
        frame_register: None,
        frame_offset: 0,
        codes: vec![Code {
            end_offset: 4,
            op: Operation::Allocate { bytes: 56 },
        }],
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: true,
        handler_rva: Some(0x3000),
        chain: None,
    };
    assert!(f.check_fixed_record(&u, Some(0x3000)).is_err());
    assert!(cleanup_trailer(&g, &f, &u, 40, 0x3000).is_ok());
    assert_eq!(u.prologue_size, 13);
    assert!(cleanup_trailer(&g, &f, &u, 48, 0x3000).is_err());
    assert!(cleanup_trailer(&g, &f, &u, 40, 0x3001).is_err());
    assert!(cleanup_trailer(&setup_blocks(&[&code[..4], &code[4..]]), &f, &u, 40, 0x3000).is_err());
    for (at, value, slot) in [(8, 24, 24), (8, 56, 56), (9, 0xff, 40)] {
        let mut bad = code;
        bad[at] = value;
        assert!(cleanup_trailer(&setup_blocks(&[&bad]), &f, &u, slot, 0x3000).is_err());
    }
    for size in [4, 12, 14] {
        u.prologue_size = size;
        assert!(cleanup_trailer(&g, &f, &u, 40, 0x3000).is_err());
    }
    u.prologue_size = 13;
    u.codes[0].op = Operation::Allocate { bytes: 48 };
    assert!(cleanup_trailer(&g, &f, &u, 40, 0x3000).is_err());
}

#[test]
fn integer_first_prefix_keeps_existing_paired_inputs() {
    let code = [
        0x48, 0x89, 0x54, 0x24, 16, // mov [rsp+16],rdx
        0xf2, 0x0f, 0x11, 0x44, 0x24, 8, // movsd [rsp+8],xmm0
    ];
    let g = setup_blocks(&[&code]);
    let events = argument_events(&g.blocks[0], 2);
    assert_eq!(events.len(), 1);
    assert_eq!((events[0].entry_offset, events[0].bytes), (16, 8));
}

#[test]
fn nonvolatile_save_can_precede_a_disjoint_scalar_home() {
    let code = [
        0x48, 0x89, 0x5c, 0x24, 24, // mov [rsp+24],rbx
        0xf2, 0x0f, 0x11, 0x44, 0x24, 8, // movsd [rsp+8],xmm0
        0x57, 0x48, 0x83, 0xec, 48, // push rdi, sub rsp,48
        0x0f, 0x57, 0xc9, // xorps xmm1,xmm1
        0x0f, 0x29, 0x74, 0x24, 32, // movaps [rsp+32],xmm6
    ];
    let g = setup_blocks(&[&code]);
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 24,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 24,
                op: Operation::SaveXmm {
                    register: 6,
                    offset: 32,
                },
            },
            Code {
                end_offset: 16,
                op: Operation::Save {
                    register: 3,
                    offset: 80,
                },
            },
            Code {
                end_offset: 16,
                op: Operation::Allocate { bytes: 48 },
            },
            Code {
                end_offset: 12,
                op: Operation::Push { register: 7 },
            },
        ],
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let f = decode(&g, &u, None, false).unwrap();
    let b = &g.blocks[0];
    assert_eq!(f.body_start(b), 4);
    let events = argument_events(b, f.body_start(b));
    assert_eq!(events.len(), 1);
    assert_eq!((events[0].entry_offset, events[0].bytes), (8, 8));
    assert_eq!(events[0].source_rva, 0x1005);
    for (at, value) in [(4, 8), (10, 16), (8, 0x4c)] {
        let mut bad = code;
        bad[at] = value;
        assert!(decode(&setup_blocks(&[&bad]), &u, None, false).is_err());
    }
}

#[test]
fn scalar_homes_before_cleanup_use_original_allocation_pc() {
    let code = [
        0xf2, 0x0f, 0x11, 0x4c, 0x24, 16, // movsd [rsp+16], xmm1
        0x48, 0x89, 0x4c, 0x24, 8, // mov [rsp+8],rcx
        0x48, 0x83, 0xec, 56, // sub rsp,56
        0x48, 0xc7, 0x44, 0x24, 40, 0xfe, 0xff, 0xff, 0xff, // mov [rsp+40],-2
    ];
    let g = setup_blocks(&[&code]);
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 24,
        frame_register: None,
        frame_offset: 0,
        codes: vec![Code {
            end_offset: 15,
            op: Operation::Allocate { bytes: 56 },
        }],
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let f = scalar_cleanup_prefix(&g, &u, None).unwrap();
    let b = &g.blocks[0];
    assert_eq!(f.body_start(b), 3);
    assert_eq!(argument_events(b, f.body_start(b)).len(), 2);
    let mut original = u.clone();
    original.termination_handler = true;
    original.handler_rva = Some(0x3000);
    assert!(cleanup_trailer(&g, &f, &original, 40, 0x3000).is_ok());
    assert!(cleanup_trailer(&g, &f, &original, 48, 0x3000).is_err());
    for (at, value) in [(5, 8), (10, 16), (14, 48)] {
        let mut bad = code;
        bad[at] = value;
        assert!(scalar_cleanup_prefix(&setup_blocks(&[&bad]), &u, None).is_none());
    }
    u.codes[0].end_offset = 14;
    assert!(scalar_cleanup_prefix(&g, &u, None).is_none());
}

#[test]
fn post_push_capture_is_biased_by_verified_pushes() {
    let code = [
        0x53, 0x55, // push rbx; push rbp
        0x4c, 0x8b, 0xdc, // mov r11,rsp
        0x48, 0x83, 0xec, 56, // sub rsp,56
        0x49, 0x89, 0x4b, 24, // mov [r11+24],rcx
    ];
    let g = setup_blocks(&[&code]);
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 9,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 9,
                op: Operation::Allocate { bytes: 56 },
            },
            Code {
                end_offset: 2,
                op: Operation::Push { register: 5 },
            },
            Code {
                end_offset: 1,
                op: Operation::Push { register: 3 },
            },
        ],
        stack_bytes: 72,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let frame = pushed_setup(&g, &u).unwrap();
    let first = &g.blocks[0];
    let prefix = &first.instructions[..frame.body_start(first)];
    assert_eq!(pushed_capture(prefix), Some((11, -16)));
    assert_eq!(entry_capture(prefix), None);
    assert_eq!(frame.size(), 72);
    assert_eq!(frame.prologue.last().unwrap().end_offset, 9);
    for (at, value) in [(0, 0x50), (1, 0x53), (4, 0xd9), (8, 48)] {
        let mut bad = code;
        bad[at] = value;
        assert!(pushed_setup(&setup_blocks(&[&bad]), &u).is_none());
    }
    assert!(pushed_setup(&setup_blocks(&[&code[..2], &code[2..]]), &u).is_none());
    u.codes[0].end_offset = 6;
    assert!(pushed_setup(&g, &u).is_none());
}

#[test]
fn outgoing_stack_copy_needs_a_bounded_store_and_direct_call() {
    let frame = Frame {
        allocation: 56,
        saved: vec![],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let code = [
        0x48, 0x8b, 0xc4, // mov rax,rsp
        0x48, 0x8b, 0xca, // mov rcx,rdx
        0x48, 0x89, 0x50, 32, // mov [rax+32],rdx
        0xc7, 0x40, 40, 8, 0, 0, 0, // mov dword [rax+40],8
        0xe8, 0, 1, 0, 0, // call
    ];
    let check = |bytes: &[u8]| {
        let g = setup_blocks(&[bytes]);
        outgoing_capture(&frame, &g, &g.blocks[0].instructions)
    };
    assert_eq!(check(&code), Some(vec![0x1006, 0x100a]));
    assert!(check(&code[..17]).is_none());
    for (at, value) in [
        (2, 0xcc), // argument register
        (5, 0xc8), // escapes into RCX
        (5, 0xc2), // RAX overwritten
        (8, 0x40), // pointer stored as data
        (9, 24),   // shadow space
        (9, 33),   // unaligned slot
        (12, 56),  // return address
    ] {
        let mut bad = code;
        bad[at] = value;
        assert!(check(&bad).is_none(), "{at}, {value}");
    }
    let mut indirect = code[..17].to_vec();
    indirect.extend([0xff, 0xd0]);
    assert!(check(&indirect).is_none());
    let mut rip = code[..17].to_vec();
    rip.extend([0xff, 0x15, 0, 1, 0, 0]);
    assert!(check(&rip).is_some());
    let mut arg = vec![0x48, 0x8b, 0xcc, 0x48, 0x89, 0x51, 32]; // mov rcx,rsp; mov [rcx+32],rdx
    arg.extend(&code[17..]);
    assert!(check(&arg).is_none());
    arg.splice(7..7, [0x33, 0xc9]); // xor ecx,ecx
    assert!(check(&arg).is_some());
    let saved = Frame {
        allocation: 48,
        saved: vec![3],
        ..frame
    };
    let scratch = [
        0x48, 0x8b, 0xdc, // mov rbx,rsp
        0x48, 0x89, 0x53, 32, // mov [rbx+32],rdx
        0xe8, 0, 1, 0, 0,
    ];
    for (pop, expected) in [(0x5b, true), (0x5d, false)] {
        let g = setup_blocks(&[&scratch, &[0x48, 0x83, 0xc4, 48, pop, 0xc3]]);
        assert_eq!(
            outgoing_capture(&saved, &g, &g.blocks[0].instructions).is_some(),
            expected
        );
    }
}

#[test]
fn probe_immediate_must_repeat_the_loaded_size_and_unwind_amount() {
    let prefix = [
        0x55, // push rbp
        0xb8, 0, 0x20, 0, 0, // mov eax,8192
        0xe8, 0, 1, 0, 0, // call probe
    ];
    let subtract = [0x48, 0x81, 0xec, 0, 0x20, 0, 0];
    let probe = allocate::Probe {
        call: 0x1006,
        subtract: 0x100b,
        bytes: 8192,
    };
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 18,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 18,
                op: Operation::Allocate { bytes: 8192 },
            },
            Code {
                end_offset: 1,
                op: Operation::Push { register: 5 },
            },
        ],
        stack_bytes: 8200,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let g = setup_blocks(&[&prefix, &subtract]);
    let direct = |g: &cfg::Graph, size| {
        Frame::decode_frame(g.instructions().map(|l| &l.instruction), 2, size)
    };
    direct(&g, Some(8192))
        .unwrap()
        .check_fixed_record(&u, None)
        .unwrap();
    assert!(decode(&g, &u, Some(probe), false).is_ok());
    assert!(direct(&g, None).is_err());
    assert!(direct(&g, Some(4096)).is_err());
    for (at, value) in [(4, 0x10), (6, 0x80), (2, 0xc4)] {
        let mut bad = subtract;
        bad[at] = value;
        let bad = setup_blocks(&[&prefix, &bad]);
        assert!(direct(&bad, Some(8192)).is_err());
        assert!(decode(&bad, &u, Some(probe), false).is_err());
    }
    u.codes[0].op = Operation::Allocate { bytes: 4096 };
    assert!(decode(&g, &u, Some(probe), false).is_err());
}

#[test]
fn captured_probe_checks_each_save_and_kills_the_rax_alias() {
    let prefix = [
        0x48, 0x8b, 0xc4, // mov rax,rsp
        0x48, 0x89, 0x58, 16, // mov [rax+16],rbx
        0x48, 0x89, 0x48, 8,    // mov [rax+8],rcx
        0x57, // push rdi
        0xb8, 32, 0, 0, 0, 0xe8, 0, 1, 0, 0, // mov eax,32; call probe
    ];
    let subtract = [0x48, 0x2b, 0xe0];
    let g = setup_blocks(&[&prefix, &subtract]);
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 25,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 25,
                op: Operation::Save {
                    register: 3,
                    offset: 56,
                },
            },
            Code {
                end_offset: 25,
                op: Operation::Allocate { bytes: 32 },
            },
            Code {
                end_offset: 12,
                op: Operation::Push { register: 7 },
            },
        ],
        stack_bytes: 40,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    assert_eq!(aliased_probe(&g, &u), Some(32));
    let first = &g.blocks[0];
    assert_eq!(entry_capture(&first.instructions[..4]), Some("rax"));
    assert_eq!(entry_capture(&first.instructions), None);
    let events = argument_events(first, first.instructions.len());
    assert_eq!(events.len(), 1);
    assert_eq!((events[0].entry_offset, events[0].bytes), (8, 8));
    for (at, value) in [(2, 0xc1), (6, 8), (10, 16), (13, 40)] {
        let mut bad = prefix;
        bad[at] = value;
        assert!(aliased_probe(&setup_blocks(&[&bad, &subtract]), &u).is_none());
    }
    assert!(aliased_probe(&setup_blocks(&[&prefix, &[0x48, 0x2b, 0xe1]]), &u).is_none());
    u.codes[0].end_offset = 24;
    assert!(aliased_probe(&g, &u).is_none());
    let rbp = [
        0x55, 0x48, 0x8b, 0xec, // push rbp; mov rbp,rsp
        0xb8, 32, 0, 0, 0, 0xe8, 0, 1, 0, 0,
    ];
    let g = setup_blocks(&[&rbp, &subtract]);
    u.codes.remove(0);
    u.codes[0].end_offset = 17;
    u.codes[1].end_offset = 1;
    u.codes[1].op = Operation::Push { register: 5 };
    u.prologue_size = 17;
    assert_eq!(aliased_probe(&g, &u), Some(32));
    u.codes[1].op = Operation::Push { register: 7 };
    assert!(aliased_probe(&g, &u).is_none());
}

#[test]
fn cleanup_slot_uses_the_verified_working_rbp_bias() {
    let code = [
        0x55, // push rbp
        0x48, 0x8d, 0x6c, 0x24, 0xf0, // lea rbp,[rsp-16]
        0x48, 0x83, 0xec, 64, // sub rsp,64
        0x48, 0xc7, 0x45, 0xf8, 0xfe, 0xff, 0xff, 0xff, // mov [rbp-8],-2
    ];
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 18,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 10,
                op: Operation::Allocate { bytes: 64 },
            },
            Code {
                end_offset: 1,
                op: Operation::Push { register: 5 },
            },
        ],
        stack_bytes: 72,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let g = setup_blocks(&[&code]);
    let f = working_cleanup_prefix(&g, &u).unwrap();
    assert_eq!(f.frame_pointer, Some(-24));
    let mut original = u.clone();
    original.handler_rva = Some(0x3000);
    original.termination_handler = true;
    assert!(cleanup_trailer(&g, &f, &original, 40, 0x3000).is_ok());
    assert!(cleanup_trailer(&g, &f, &original, 48, 0x3000).is_err());
    let mut bad = code;
    bad[5] = 0xe8;
    let bad = setup_blocks(&[&bad]);
    let shifted = working_cleanup_prefix(&bad, &u).unwrap();
    assert!(cleanup_trailer(&bad, &shifted, &original, 40, 0x3000).is_err());
    u.frame_register = Some(5);
    assert!(working_cleanup_prefix(&g, &u).is_none());
}

#[test]
fn probed_region_requires_the_exact_continuation_and_early_release() {
    use cfg::{EdgeKind, Resolution};
    let mut g = setup_blocks(&[
        &[0x53, 0xb8, 0, 0x20, 0, 0, 0xe8, 0, 1, 0, 0], // push rbx, size, probe
        &[0x48, 0x2b, 0xe0, 0x85, 0xc9, 0x74, 13],      // sub rsp,rax; test ecx,ecx; je save
        &[0x48, 0x81, 0xc4, 0, 0x20, 0, 0, 0x5b, 0xe9, 0, 1, 0, 0], // release and tail
        &[0x0f, 0x29, 0x74, 0x24, 32],                  // movaps [rsp+32],xmm6
    ]);
    let edge = |from_rva, kind, target, resolution| cfg::Edge {
        from_rva,
        kind,
        target_rva: Some(target),
        resolution,
        target_owner_rva: None,
        slot_rva: None,
    };
    let p = allocate::Probe {
        call: 0x1006,
        subtract: 0x100b,
        bytes: 8192,
    };
    g.blocks[0].edges = vec![
        edge(p.call, EdgeKind::Call, 0x110b, Resolution::OtherRange),
        edge(p.call, EdgeKind::Continuation, 0x100b, Resolution::Block),
    ];
    g.blocks[1].edges = vec![
        edge(0x1010, EdgeKind::Taken, 0x101f, Resolution::Block),
        edge(0x1010, EdgeKind::Fallthrough, 0x1012, Resolution::Block),
    ];
    g.blocks[2].edges = vec![edge(0x101a, EdgeKind::Jump, 0x111f, Resolution::OtherRange)];
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 36,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 36,
                op: Operation::SaveXmm {
                    register: 6,
                    offset: 32,
                },
            },
            Code {
                end_offset: 14,
                op: Operation::Allocate { bytes: 8192 },
            },
            Code {
                end_offset: 1,
                op: Operation::Push { register: 3 },
            },
        ],
        stack_bytes: 8200,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let prove = |g: &cfg::Graph| split_region(g, &u, Some(p));
    prove(&g).unwrap();
    assert!(split_region(&g, &u, None).is_err());
    assert!(split_region(&g, &u, Some(allocate::Probe { bytes: 4096, ..p })).is_err());
    g.blocks[0].edges[1].kind = EdgeKind::Fallthrough;
    assert!(prove(&g).is_err());
    g.blocks[0].edges[1].kind = EdgeKind::Continuation;
    for target in [0x100b, 0x1024] {
        g.blocks[1].edges[0].target_rva = Some(target);
        assert!(prove(&g).is_err());
    }
    g.blocks[1].edges[0].target_rva = Some(0x101f);
    g.blocks[2].instructions[1].instruction = decode_typed(&[0x5e], 0x1019).unwrap();
    assert!(prove(&g).is_err());
}

#[test]
fn verified_probe_allows_scheduled_work_before_checked_vector_saves() {
    let header = [0x53, 0xb8, 0, 0x20, 0, 0, 0xe8, 0, 1, 0, 0];
    let body = [
        0x48, 0x2b, 0xe0, // sub rsp,rax
        0x83, 0x3d, 0, 1, 0, 0, 0, // cmp dword [rip+256],0
        0x48, 0x8b, 0xd9, // mov rbx,rcx
        0x0f, 0x29, 0x74, 0x24, 32,
    ]; // movaps [rsp+32],xmm6
    let g = setup_blocks(&[&header, &body]);
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 29,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 29,
                op: Operation::SaveXmm {
                    register: 6,
                    offset: 32,
                },
            },
            Code {
                end_offset: 14,
                op: Operation::Allocate { bytes: 8192 },
            },
            Code {
                end_offset: 1,
                op: Operation::Push { register: 3 },
            },
        ],
        stack_bytes: 8200,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let p = allocate::Probe {
        call: 0x1006,
        subtract: 0x100b,
        bytes: 8192,
    };
    assert_eq!(decode(&g, &u, Some(p), false).unwrap().allocation, 8192);
    assert!(decode(&g, &u, None, false).is_err());
    assert!(decode(&g, &u, Some(allocate::Probe { bytes: 4096, ..p }), false).is_err());
    for (index, value) in [
        (12, 0xf1), // unsaved RSI
        (12, 0xdc), // exposed RSP
        (17, 48),
    ] {
        // wrong XMM save offset
        let mut b = body;
        b[index] = value;
        let bad = setup_blocks(&[&header, &b]);
        assert!(decode(&bad, &u, Some(p), false).is_err());
    }
    u.codes[1].end_offset = 15;
    assert!(decode(&g, &u, Some(p), false).is_err());
}

#[test]
fn cleanup_state_uses_the_completed_frame_coordinates() {
    let frame = Frame {
        allocation: 56,
        saved: vec![],
        frame_pointer: Some(-16),
        frame_offset: 0,
        prologue: vec![],
    };
    let state = |address: &[u8], value: u8| {
        let mut bytes = address.to_vec();
        bytes.extend([value, 0xff, 0xff, 0xff]);
        decode_typed(&bytes, 0).unwrap()
    };
    let rsp = state(&[0x48, 0xc7, 0x44, 0x24, 40], 0xfe);
    let rbp = state(&[0x48, 0xc7, 0x45, 0], 0xfe);
    let alias = state(&[0x48, 0xc7, 0x40, 0xf0], 0xfe);
    for i in [&rsp, &rbp] {
        assert!(cleanup_state(i, &frame, 40, None));
        assert!(!cleanup_state(i, &frame, 48, None));
    }
    assert!(cleanup_state(&alias, &frame, 40, Some("rax")));
    assert!(!cleanup_state(&alias, &frame, 40, None));
    assert!(!cleanup_state(
        &state(&[0x48, 0xc7, 0x45, 0], 0xff),
        &frame,
        40,
        None
    ));
}

#[test]
fn c_dispatch_cannot_protect_or_resume_inside_setup() {
    let range = cfg::ProtectedRange {
        start_offset: 12,
        end_offset: 18,
        landing_offset: Some(18),
        action: 1,
    };
    assert!(protected_after_setup(
        std::slice::from_ref(&range),
        12,
        false
    ));
    assert!(!protected_after_setup(
        std::slice::from_ref(&range),
        13,
        false
    ));
    assert!(!protected_after_setup(
        &[
            range.clone(),
            cfg::ProtectedRange {
                landing_offset: Some(11),
                ..range
            }
        ],
        12,
        false
    ));
    assert!(!protected_after_setup(
        &[cfg::ProtectedRange {
            landing_offset: None,
            ..range
        }],
        12,
        false
    ));
}

#[test]
fn cleanup_without_landing_pad_still_needs_complete_setup() {
    let r = cfg::ProtectedRange {
        start_offset: 8,
        end_offset: 15,
        landing_offset: None,
        action: 0x1200,
    };
    assert!(protected_after_setup(std::slice::from_ref(&r), 8, true));
    assert!(!protected_after_setup(std::slice::from_ref(&r), 9, true));
    assert!(!protected_after_setup(&[r], 8, false));
}

#[test]
fn relocated_packed_double_save_must_match_slot_and_register() {
    let g = cfg::Graph {
        origin: cfg::Origin::Runtime,
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x100a,
            unwind_rva: Some(0x2000),
        },
        blocks: vec![cfg::Block {
            begin_rva: 0x1000,
            end_rva: 0x100a,
            edges: vec![],
            instructions: vec![
                cfg::Located {
                    rva: 0x1000,
                    instruction: decode_typed(&[0x48, 0x83, 0xec, 0x38], 0x1000).unwrap(),
                },
                cfg::Located {
                    rva: 0x1004,
                    instruction: decode_typed(&[0x66, 0x0f, 0x11, 0x74, 0x24, 0x20], 0x1004)
                        .unwrap(),
                },
            ],
        }],
        exception: None,
        issues: vec![],
        unvisited: vec![],
    };
    let record = |register, offset| UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 10,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 10,
                op: Operation::SaveXmm { register, offset },
            },
            Code {
                end_offset: 4,
                op: Operation::Allocate { bytes: 56 },
            },
        ],
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    assert!(delayed::decode_split(&g, &record(6, 32)).is_err());
    for (r, off, ok) in [(6, 32, true), (7, 32, false), (6, 16, false)] {
        assert_eq!(
            delayed::split_frame(&g, &record(r, off), delayed::Split::Relocated).is_ok(),
            ok
        );
    }
}

#[test]
fn delayed_division_tracks_implicit_writes_only() {
    for (bytes, mask) in [
        (&[0x48, 0x99][..], Some(4)),
        (&[0x99], Some(4)),
        (&[0x48, 0xf7, 0xfb], Some(5)),
        (&[0x49, 0xf7, 0x7b, 8], Some(5)),
        (&[0xf7, 0xf3], Some(5)),
        (&[0x66, 0xf7, 0xfb], None),
        (&[0xf6, 0xfb], None),
        (&[0x48, 0x89, 0xc3], None),
    ] {
        let decoded = decode_typed(bytes, 0x1000).unwrap();
        assert_eq!(delayed::dividend_writes(&decoded), mask, "{bytes:x?}");
    }
}

#[test]
fn captured_stores_require_entry_base_exact_depth_and_saved_source() {
    let c = Code {
        end_offset: 11,
        op: Operation::Save {
            register: 3,
            offset: 32,
        },
    };
    let store = decode_typed(&[0x49, 0x89, 0x5b, 0xf8], 0).unwrap();
    assert!(delayed::captured_store(&store, &c, Some("r11"), 40));
    assert!(!delayed::captured_store(&store, &c, None, 40));
    assert!(!delayed::captured_store(&store, &c, Some("rax"), 40));
    assert!(!delayed::captured_store(&store, &c, Some("r11"), 48));
    let other = decode_typed(&[0x49, 0x89, 0x73, 0xf8], 0).unwrap();
    assert!(!delayed::captured_store(&other, &c, Some("r11"), 40));
}

#[test]
fn cookie_prefix_requires_matching_xmm_save_pc_and_source() {
    let frame = Frame {
        allocation: 72,
        saved: vec![],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![Code {
            end_offset: 9,
            op: Operation::SaveXmm {
                register: 6,
                offset: 48,
            },
        }],
    };
    assert!(frame.cookie_slot_available(40));
    for slot in [24, 41, 48, 56, 72, u32::MAX] {
        assert!(!frame.cookie_slot_available(slot));
    }
    let save = |modrm| cfg::Located {
        rva: 0x1004,
        instruction: decode_typed(&[0x0f, 0x29, modrm, 0x24, 48], 0x1004).unwrap(),
    };
    assert!(frame.vector_save_at(0x1000, &save(0x74)));
    assert!(!frame.vector_save_at(0x1001, &save(0x74)));
    assert!(!frame.vector_save_at(0x1000, &save(0x7c)));
}

#[test]
fn processor_queries_have_distinct_implicit_writes() {
    assert_eq!(writes(&decode_typed(&[0x0f, 0xa2], 0).unwrap()), 0xf);
    assert_eq!(writes(&decode_typed(&[0x0f, 0x01, 0xd0], 0).unwrap()), 0x5);
    assert_eq!(writes(&decode_typed(&[0x90], 0).unwrap()), 0);
}
#[test]
fn trailing_initialization_stays_within_the_allocated_frame() {
    let store = decode_typed(&[0x48, 0x89, 0x44, 0x24, 0x18], 0).unwrap();
    assert!(initialization(&store, 32, false));
    assert!(!initialization(&store, 31, false));
    let base = decode_typed(&[0x48, 0x8d, 0x6a, 0x10], 0).unwrap();
    assert!(initialization(&base, 32, true));
    assert!(!initialization(&base, 32, false));
    let adjust = decode_typed(&[0x48, 0x83, 0xec, 8], 0).unwrap();
    assert!(!initialization(&adjust, 32, true));
}

#[test]
fn working_base_requires_full_width_stack_copy() {
    assert!(copies_stack_base(
        &decode_typed(&[0x48, 0x89, 0xe5], 0).unwrap()
    ));
    for bytes in [&[0x89, 0xe5][..], &[0x48, 0x89, 0xdd], &[0x48, 0x89, 0xec]] {
        assert!(!copies_stack_base(&decode_typed(bytes, 0).unwrap()));
    }
}

#[test]
fn release_scheduling_checks_views_and_addresses() {
    for (bytes, ok) in [
        (&[0xf2, 0x45, 0x0f, 0x11, 0x09][..], true),
        (&[0x0f, 0x95, 0xc0], true),
        (&[0x41, 0x0f, 0x95, 0xc3], false),
        (&[0x40, 0x0f, 0x95, 0xc4], false),
        (&[0xf3, 0x41, 0x0f, 0x10, 0x03], false),
        (&[0xf2, 0x42, 0x0f, 0x11, 0x04, 0x58], false),
        (&[0xf2, 0x0f, 0x10, 0x04, 0x24], false),
        (&[0x44, 0x0f, 0x45, 0xd8], false),
        (&[0xe8, 0, 0, 0, 0], false),
        (&[0xa5], false),
    ] {
        assert_eq!(
            independent_of_release(&decode_typed(bytes, 0).unwrap()),
            ok,
            "{bytes:x?}"
        );
    }
}

#[test]
fn scalar_first_prefix_tracks_physical_offsets_and_only_written_bytes() {
    let block = |begin: u32, mut bytes: &[u8]| {
        let mut instructions = Vec::new();
        let mut rva = begin;
        while !bytes.is_empty() {
            let instruction = decode_typed(bytes, rva).unwrap();
            let len = instruction.len;
            instructions.push(cfg::Located { rva, instruction });
            rva += u32::from(len);
            bytes = &bytes[usize::from(len)..];
        }
        cfg::Block {
            begin_rva: begin,
            end_rva: rva,
            instructions,
            edges: vec![],
        }
    };
    let mut prefix = [
        0xf3, 0x0f, 0x11, 0x44, 0x24, 8, // movss [rsp+8], xmm0
        0xf2, 0x0f, 0x11, 0x4c, 0x24, 16, // movsd [rsp+16], xmm1
        0x4c, 0x89, 0x44, 0x24, 24, // mov [rsp+24], r8
        0x53, 0x48, 0x83, 0xec, 32, // push rbx, sub rsp, 32
    ];
    let mut g = cfg::Graph {
        origin: cfg::Origin::Runtime,
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1016,
            unwind_rva: Some(0x2000),
        },
        blocks: vec![block(0x1000, &prefix)],
        exception: None,
        issues: vec![],
        unvisited: vec![],
    };
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 22,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 22,
                op: Operation::Allocate { bytes: 32 },
            },
            Code {
                end_offset: 18,
                op: Operation::Push { register: 3 },
            },
        ],
        stack_bytes: 40,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let frame = scalar_setup(&g, &u, None).unwrap();
    let b = &g.blocks[0];
    let writes = argument_events(b, frame.body_start(b));
    assert!(
        writes
            .iter()
            .all(|op| op.write && !op.read && !op.preserves_bytes)
    );
    assert_eq!(
        writes
            .iter()
            .map(|op| (op.entry_offset, op.bytes))
            .collect::<Vec<_>>(),
        [(8, 4), (16, 8), (24, 8)]
    );
    u.codes[1].end_offset = 17;
    assert!(scalar_setup(&g, &u, None).is_none());
    u.codes[1].end_offset = 18;
    prefix[11] = 8;
    g.blocks[0] = block(0x1000, &prefix);
    assert!(scalar_setup(&g, &u, None).is_none()); // wrong home for XMM1
    prefix[9] = 0x44;
    g.blocks[0] = block(0x1000, &prefix);
    assert!(scalar_setup(&g, &u, None).is_none()); // duplicate XMM0 home
    prefix[5] = 0;
    g.blocks[0] = block(0x1000, &prefix);
    assert!(scalar_setup(&g, &u, None).is_none()); // protected return slot

    // A verified helper splits setup at its unique call continuation.
    g.range.end_rva = 0x1013;
    g.blocks = vec![
        block(
            0x1000,
            &[
                0xf2, 0x0f, 0x11, 0x44, 0x24, 8, 0xb8, 40, 0, 0, 0, 0xe8, 0, 1, 0, 0,
            ],
        ),
        block(0x1010, &[0x48, 0x2b, 0xe0]),
    ];
    g.blocks[0].edges.push(cfg::Edge {
        from_rva: 0x100b,
        kind: cfg::EdgeKind::Continuation,
        target_rva: Some(0x1010),
        resolution: cfg::Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    });
    u.prologue_size = 19;
    u.codes = vec![Code {
        end_offset: 19,
        op: Operation::Allocate { bytes: 40 },
    }];
    let probe = allocate::Probe {
        call: 0x100b,
        subtract: 0x1010,
        bytes: 40,
    };
    assert!(scalar_setup(&g, &u, Some(probe)).is_some());
    assert!(scalar_setup(&g, &u, None).is_none());
    assert!(scalar_setup(&g, &u, Some(allocate::Probe { bytes: 48, ..probe })).is_none());
    g.blocks[0].edges[0].kind = cfg::EdgeKind::Jump;
    assert!(scalar_setup(&g, &u, Some(probe)).is_none());
}

#[test]
fn scoped_release_needs_all_homes_in_one_return_block() {
    let frame = Frame {
        saved: vec![7],
        allocation: 48,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![
            Code {
                end_offset: 5,
                op: Operation::Save {
                    register: 3,
                    offset: 64,
                },
            },
            Code {
                end_offset: 10,
                op: Operation::Save {
                    register: 6,
                    offset: 80,
                },
            },
            Code {
                end_offset: 11,
                op: Operation::Push { register: 7 },
            },
            Code {
                end_offset: 15,
                op: Operation::Allocate { bytes: 48 },
            },
        ],
    };
    let code = [
        0x4c, 0x8d, 0x5c, 0x24, 0x30, // lea r11,[rsp+48]
        0x49, 0x8b, 0x5b, 0x10, // mov rbx,[r11+16]
        0x49, 0x8b, 0x73, 0x20, // mov rsi,[r11+32]
        0x49, 0x8b, 0xe3, 0x5f, 0xc3, // mov rsp,r11 / pop rdi / ret
    ];
    let proof = |bytes: &[u8]| frame.scoped_home_release(&setup_blocks(&[bytes]).blocks[0]);
    assert_eq!(proof(&code), Some((0x100d, 48)));
    for (i, value) in [(4, 40), (8, 24), (12, 16), (15, 0xe2), (16, 0x5e)] {
        let mut bad = code;
        bad[i] = value;
        assert!(proof(&bad).is_none());
    }
    let mut duplicate = code;
    duplicate.copy_within(5..9, 9);
    assert!(proof(&duplicate).is_none());
    assert!(proof(&[&code[..9], &code[13..]].concat()).is_none());
    assert!(proof(&code[5..]).is_none());
}

#[test]
fn outgoing_prefix_accepts_only_positional_scalar_homes_before_allocation() {
    let code = [
        0x44, 0x89, 0x4c, 0x24, 0x20, // mov [rsp+32],r9d
        0xf2, 0x0f, 0x11, 0x54, 0x24, 0x18, // movsd [rsp+24],xmm2
        0x48, 0x83, 0xec, 0x38, // sub rsp,56
        0xc3,
    ];
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 15,
        frame_register: None,
        frame_offset: 0,
        codes: vec![Code {
            end_offset: 15,
            op: Operation::Allocate { bytes: 56 },
        }],
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let run = |bytes: &[u8]| linear(&setup_blocks(&[bytes]), &u, None);
    let frame = run(&code).unwrap();
    assert_eq!(frame.usable(), 56);
    for (at, v) in [(10, 16), (10, 32), (8, 0x4c)] {
        let mut bad = code;
        bad[at] = v;
        assert!(run(&bad).is_err());
    }
}

#[test]
fn only_outer_fixed_trace_can_pair_locked_updates() {
    let g = setup_blocks(&[&[0xf0, 0x09, 0x41, 0x14, 0xc3]]);
    let tails = BTreeSet::new();
    assert!(!paired_calls::closed_relocated(&g, &tails, false, false));
    assert!(paired_calls::closed_relocated(&g, &tails, false, true));
    assert!(!paired_calls::closed(&g));
    let mut trap = g;
    trap.blocks[0].instructions[0].instruction.modifier = Some("rep");
    assert!(!paired_calls::closed_relocated(&trap, &tails, false, true));
}

#[test]
fn low_fh3_slot_requires_a_complete_call_free_frame() {
    let code = [
        0x48, 0x83, 0xec, 24, // sub rsp,24
        0x48, 0xc7, 4, 0x24, 0xfe, 0xff, 0xff, 0xff, // mov qword [rsp],-2
        0x48, 0x89, 0x11, // mov [rcx],rdx
        0x48, 0x83, 0xc4, 24, 0xc3,
    ];
    let g = setup_blocks(&[&code]);
    let f = Frame::decode(g.instructions().map(|l| &l.instruction), 1).unwrap();
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 12,
        frame_register: None,
        frame_offset: 0,
        codes: vec![Code {
            end_offset: 4,
            op: Operation::Allocate { bytes: 24 },
        }],
        stack_bytes: 24,
        exception_handler: false,
        termination_handler: true,
        handler_rva: Some(0x3000),
        chain: None,
    };
    assert!(cleanup_trailer(&g, &f, &u, 0, 0x3000).is_ok());
    assert!(!f.cookie_slot_available(0));
    for slot in [1, 8, 24, 32, u32::MAX] {
        assert!(!g.private_fh3_leaf_slot(&u, slot));
    }
    for (at, value) in [(3, 16), (8, 0xff), (18, 16)] {
        let mut bad = code;
        bad[at] = value;
        assert!(!setup_blocks(&[&bad]).private_fh3_leaf_slot(&u, 0));
    }
    for op in [
        &[0xe8, 0, 0, 0, 0][..],
        &[0x48, 0x8b, 0xc4],
        &[0x48, 0x89, 4, 0x24],
        &[0xeb, 0],
        &[0x50],
    ] {
        let bad = [&code[..12], op, &code[15..]].concat();
        assert!(!setup_blocks(&[&bad]).private_fh3_leaf_slot(&u, 0));
    }
    let mut dispatch = u.clone();
    dispatch.exception_handler = true;
    assert!(!g.private_fh3_leaf_slot(&dispatch, 0));
    assert!(!setup_blocks(&[&code[..12], &code[12..]]).private_fh3_leaf_slot(&u, 0));
}

#[test]
fn c_dispatch_requires_one_complete_release_before_the_shared_return() {
    use cfg::{Edge, EdgeKind, Resolution};
    let edge = |from_rva, kind, target| Edge {
        from_rva,
        kind,
        target_rva: Some(target),
        resolution: Resolution::Block,
        target_owner_rva: Some(0x1000),
        slot_rva: None,
    };
    let mut g = setup_blocks(&[
        &[0x48, 0x85, 0xc9, 0x74, 0x0e],
        &[
            0x88, 0x54, 0x24, 0x10, 0x48, 0x83, 0xec, 0x48, 0x90, 0x90, 0x48, 0x83, 0xc4, 0x48,
        ],
        &[0xc3],
    ]);
    g.blocks[0].edges = vec![
        edge(0x1003, EdgeKind::Taken, 0x1013),
        edge(0x1003, EdgeKind::Fallthrough, 0x1005),
    ];
    g.blocks[1].edges = vec![edge(0x100f, EdgeKind::Fallthrough, 0x1013)];
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 13,
        frame_register: None,
        frame_offset: 0,
        codes: vec![Code {
            end_offset: 13,
            op: Operation::Allocate { bytes: 72 },
        }],
        stack_bytes: 72,
        exception_handler: true,
        termination_handler: false,
        handler_rva: Some(0x3000),
        chain: None,
    };
    let mut r = cfg::ProtectedRange {
        start_offset: 13,
        end_offset: 14,
        landing_offset: Some(14),
        action: 1,
    };
    let ok = |g: &cfg::Graph, r: &cfg::ProtectedRange| {
        split_dispatch(g, &u, std::slice::from_ref(r)).is_some()
    };
    assert!(ok(&g, &r));
    r.landing_offset = Some(19);
    assert!(!ok(&g, &r));
    r.landing_offset = Some(14);
    g.blocks[1]
        .edges
        .push(edge(0x100e, EdgeKind::Taken, 0x1013));
    assert!(!ok(&g, &r));
    g.blocks[1].edges.pop();
    g.blocks[1].instructions.last_mut().unwrap().instruction =
        decode_typed(&[0x48, 0x83, 0xc4, 0x40], 0x100f).unwrap();
    assert!(!ok(&g, &r));
}

#[test]
fn release_arithmetic_preserves_both_stack_bases() {
    for (bytes, ok) in [
        (&[0xc1, 0xe7, 8][..], true),       // shl edi,8
        (&[0x48, 0xd1, 0xc8], true),        // ror rax,1
        (&[0xd3, 0xe0], true),              // shl eax,cl
        (&[0x0f, 0xaf, 0xcb], true),        // imul ecx,ebx
        (&[0xf3, 0x0f, 0xe6, 0xc1], true),  // cvtdq2pd xmm0,xmm1
        (&[0x0f, 0x5a, 0xc1], true),        // cvtps2pd xmm0,xmm1
        (&[0x41, 0xd1, 0xeb], false),       // shr r11d,1
        (&[0x40, 0xd0, 0xec], false),       // shr spl,1
        (&[0x49, 0xd3, 0xfb], false),       // sar r11,cl
        (&[0x48, 0xc1, 0xc4, 8], false),    // rol rsp,8
        (&[0x41, 0x0f, 0xaf, 0x03], false), // imul eax,[r11]
        (&[0x41, 0x0f, 0x5a, 0x03], false), // cvtps2pd xmm0,[r11]
    ] {
        assert_eq!(
            independent_of_release(&decode_typed(bytes, 0).unwrap()),
            ok,
            "{bytes:x?}"
        );
    }
}

#[test]
fn release_local_moves_respect_allocation_and_save_slots() {
    let frame = Frame {
        saved: vec![7],
        allocation: 64,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![
            Code {
                end_offset: 1,
                op: Operation::Push { register: 7 },
            },
            Code {
                end_offset: 5,
                op: Operation::Allocate { bytes: 64 },
            },
            Code {
                end_offset: 10,
                op: Operation::SaveXmm {
                    register: 6,
                    offset: 32,
                },
            },
        ],
    };
    let lea = [0x4c, 0x8d, 0x5c, 0x24, 0x40]; // lea r11,[rsp+64]
    let exit = [0x41, 0x0f, 0x28, 0x73, 0xe0, 0x49, 0x8b, 0xe3, 0x5f, 0xc3]; // restore xmm6, rsp, rdi
    for (op, ok) in [
        (&[0x0f, 0x10, 0x44, 0x24, 48][..], true),
        (&[0x89, 0x44, 0x24, 28], true),
        (&[0x0f, 0x10, 0x44, 0x24, 49], false), // reaches pushed RDI
        (&[0x89, 0x44, 0x24, 29], false),       // reaches saved XMM6
        (&[0x8b, 0x44, 0x24, 72], false),       // return PC
        (&[0x44, 0x8b, 0x5c, 0x24, 48], false), // overwrites R11D
        (&[0x48, 0x8b, 0x64, 0x24, 48], false), // overwrites RSP
        (&[0x4c, 0x89, 0x5c, 0x24, 48], false), // stores R11
        (&[0x8b, 0x44, 0x8c, 48], false),       // indexed access
    ] {
        let bytes = [&lea[..], op, &exit].concat();
        let graph = setup_blocks(&[&bytes]);
        let proof = frame.home_release(&graph.blocks[0]);
        assert_eq!(proof.is_some(), ok, "{op:x?}");
        if let Some(proof) = proof {
            assert_eq!(proof.delta(), (0x100a + op.len() as u32, 64));
            assert_eq!(proof.vectors.len(), 1);
        }
    }
}

#[test]
fn early_tail_checks_prefix_homes_and_deferred_registers() {
    use cfg::{EdgeKind, Resolution};
    // Save RBP before allocation. Only the continuation saves RBX.
    let mut g = setup_blocks(&[
        &[
            0x48, 0x89, 0x6c, 0x24, 16, 0x56, 0x48, 0x83, 0xec, 32, 0x89, 0xd5, 0x85, 0xc9, 0x74,
            15,
        ],
        &[
            0x48, 0x8b, 0x6c, 0x24, 56, 0x48, 0x83, 0xc4, 32, 0x5e, 0xe9, 0, 1, 0, 0,
        ],
        &[0x48, 0x89, 0x5c, 0x24, 48],
    ]);
    let edge = |from_rva, kind, target, resolution| cfg::Edge {
        from_rva,
        kind,
        target_rva: Some(target),
        resolution,
        target_owner_rva: None,
        slot_rva: None,
    };
    g.blocks[0].edges = vec![
        edge(0x100e, EdgeKind::Taken, 0x101f, Resolution::Block),
        edge(0x100e, EdgeKind::Fallthrough, 0x1010, Resolution::Block),
    ];
    g.blocks[1].edges = vec![edge(0x101a, EdgeKind::Jump, 0x111f, Resolution::OtherRange)];
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 36,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 36,
                op: Operation::Save {
                    register: 3,
                    offset: 48,
                },
            },
            Code {
                end_offset: 10,
                op: Operation::Save {
                    register: 5,
                    offset: 56,
                },
            },
            Code {
                end_offset: 10,
                op: Operation::Allocate { bytes: 32 },
            },
            Code {
                end_offset: 6,
                op: Operation::Push { register: 6 },
            },
        ],
        stack_bytes: 40,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let prove = |graph: &cfg::Graph| split_region(graph, &u, None);
    prove(&g).unwrap();
    assert!(decode_split(&g, &u).is_err());
    for (block, pos, bytes) in [
        (1, 0, &[0x48, 0x8b, 0x6c, 0x24, 48][..]), // wrong slot
        (1, 0, &[0x48, 0x8b, 0x5c, 0x24, 48]),     // reload of deferred RBX
        (1, 1, &[0x48, 0x83, 0xc4, 40]),           // wrong release
        (0, 3, &[0x89, 0xd3]),                     // overwrite EBX before the save
    ] {
        let original = g.blocks[block].instructions[pos].clone();
        let loc = &mut g.blocks[block].instructions[pos];
        loc.instruction = decode_typed(bytes, loc.rva).unwrap();
        assert!(prove(&g).is_err(), "{bytes:x?}");
        g.blocks[block].instructions[pos] = original;
    }
    g.blocks[1].edges[0].resolution = Resolution::Indirect;
    assert!(prove(&g).is_err());
}

#[test]
fn scheduled_rbp_argument_needs_a_completed_save_and_an_unchanged_source() {
    let code = [
        0x48, 0x89, 0x6c, 0x24, 8, // save rbp to its incoming home
        0x48, 0x83, 0xec, 56, 0x48, 0x8b, 0xe9, // mov rbp,rcx
        0x0f, 0x29, 0x74, 0x24, 32, // save xmm6
    ];
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 17,
        frame_register: None,
        frame_offset: 0,
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
        codes: vec![
            Code {
                end_offset: 17,
                op: Operation::SaveXmm {
                    register: 6,
                    offset: 32,
                },
            },
            Code {
                end_offset: 9,
                op: Operation::Save {
                    register: 5,
                    offset: 64,
                },
            },
            Code {
                end_offset: 9,
                op: Operation::Allocate { bytes: 56 },
            },
        ],
    };
    let g = setup_blocks(&[&code]);
    let frame = decode(&g, &u, None, true).unwrap();
    assert_eq!(frame.home_slot(5), Some(8));
    assert!(frame.frame_pointer.is_none());
    assert!(decode(&g, &u, None, false).is_err());
    for (at, wrong) in [(4, 16), (11, 0xeb), (16, 16)] {
        let mut bad = code;
        bad[at] = wrong;
        assert!(decode(&setup_blocks(&[&bad]), &u, None, true).is_err());
    }
    u.codes[1].end_offset = 12;
    assert!(decode(&g, &u, None, true).is_err());
    u.codes[1].end_offset = 9;
    let changed = [&code[..9], &[0x48, 0x8b, 0xca], &code[9..]].concat();
    u.prologue_size += 3;
    u.codes[0].end_offset += 3;
    assert!(decode(&setup_blocks(&[&changed]), &u, None, true).is_err());
}
