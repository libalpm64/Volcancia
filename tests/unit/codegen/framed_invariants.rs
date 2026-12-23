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
