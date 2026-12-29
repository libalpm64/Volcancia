use super::*;
use ir::{Block, Target, Value};
fn frame() -> Frame {
    Frame {
        saved: vec![3],
        allocation: 32,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    }
}
#[test]
fn relocated_immediate_bits_retain_the_entire_word_footprint() {
    let at = |code: &[u8]| cfg::Located {
        rva: 0x1000,
        instruction: volcanica_x64::decode_typed(code, 0x1000).unwrap(),
    };
    for m in [0x24, 0x2c, 0x34, 0x3c] {
        let op = at(&[0x0f, 0xba, m, 0x24, 31]);
        assert!(fixed_access(&frame(), &op, 4).is_err());
        let event = relocated_access(&frame(), &op, 4).unwrap().unwrap();
        assert_eq!((event.entry_offset, event.bytes), (-40, 4));
        assert!(event.read);
        assert_eq!(event.write, m != 0x24);
    }
    for code in [
        &[0x0f, 0xab, 0x14, 0x24][..],
        &[0x0f, 0xba, 0x2c, 0x24, 32],
        &[0x0f, 0xba, 0x6c, 0x24, 32, 1],
        &[0x0f, 0xba, 0x6c, 0x24, 40, 1],
        &[0xf0, 0x0f, 0xba, 0x2c, 0x24, 1],
    ] {
        assert!(relocated_access(&frame(), &at(code), 4).is_err());
    }
}

#[test]
fn locked_stack_zero_or_preserves_exact_width() {
    for (code, width) in [
        (&[0xf0, 0x83, 0x0c, 0x24, 0][..], 4),
        (&[0xf0, 0x48, 0x83, 0x0c, 0x24, 0][..], 8),
    ] {
        let loc = cfg::Located {
            rva: 0,
            instruction: volcanica_x64::decode_typed(code, 0).unwrap(),
        };
        assert!(identity_barrier(&loc.instruction));
        let op = fixed_access(&frame(), &loc, 4).unwrap().unwrap();
        assert!(op.read && op.write && !op.preserves_bytes);
        assert_eq!(op.bytes, width);
        let mut other = code.to_vec();
        *other.last_mut().unwrap() = 1;
        assert!(!identity_barrier(
            &volcanica_x64::decode_typed(&other, 0).unwrap()
        ));
    }
}
#[test]
fn stack_mix_is_a_full_width_source_only() {
    let at = |bytes: &[u8]| cfg::Located {
        rva: 0,
        instruction: volcanica_x64::decode_typed(bytes, 0).unwrap(),
    };
    let read = at(&[0x48, 0x31, 0xe0]); // xor rax,rsp
    assert!(fixed_access(&frame(), &read, 4).unwrap().is_none());
    assert!(access(&frame(), &read, 4, true, true).unwrap().is_none());
    assert!(access(&frame(), &read, 4, true, false).is_err());
    for bytes in [
        &[0x48, 0x31, 0xc4][..], // xor rsp,rax
        &[0x48, 0x31, 0xe4],     // xor rsp,rsp
        &[0x31, 0xe0],           // xor eax,esp
        &[0x48, 0x31, 0xe6],     // unsaved rsi
        &[0x48, 0x31, 0x21],     // xor [rcx],rsp
        &[0x48, 0x87, 0xe0],     // xchg rax,rsp
        &[0x48, 0x89, 0xe0],     // mov rax,rsp
    ] {
        assert!(fixed_access(&frame(), &at(bytes), 4).is_err(), "{bytes:x?}");
    }
}

fn diamond() -> Function {
    // Only the CFG topology and the events are inputs to this analysis.
    let target = |rva| Target {
        rva,
        arguments: BTreeMap::new(),
    };
    let block = |exit| Block {
        exit,
        exit_rva: 0,
        params: BTreeMap::new(),
        definitions: vec![],
    };
    Function {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: 4,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: BTreeMap::from([
            (
                0,
                block(Exit::Branch {
                    condition: Value(0),
                    taken: target(1),
                    otherwise: target(2),
                }),
            ),
            (1, block(Exit::Jump { target: target(3) })),
            (2, block(Exit::Jump { target: target(3) })),
            (
                3,
                block(Exit::Return {
                    outputs: BTreeMap::new(),
                }),
            ),
        ]),
    }
}

#[test]
fn locked_register_or_requires_zero_on_every_incoming_path() {
    let mut f = diamond();
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: volcanica_x64::decode_typed(bytes, 0).unwrap(),
    };
    let mut g = cfg::Graph {
        range: f.range,
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: (0..4)
            .map(|pc| cfg::Block {
                begin_rva: pc,
                end_rva: pc + 1,
                instructions: vec![],
                edges: vec![],
            })
            .collect(),
    };
    g.blocks[0].instructions.push(loc(0, &[0x31, 0xdb])); // xor ebx,ebx
    g.blocks[1].instructions.push(loc(1, &[0xe8, 0, 0, 0, 0]));
    g.blocks[3]
        .instructions
        .push(loc(3, &[0xf0, 0x09, 0x1c, 0x24]));
    let rmw = &g.blocks[3].instructions[0];
    let op = fixed_access(&frame(), rmw, 4).unwrap().unwrap();
    assert!(op.read && op.write && !op.preserves_bytes);
    assert!(!identity_barrier(&rmw.instruction));
    assert!(proven_barriers(&g, &f).contains(&3));
    assert_eq!(transfer_zero(1 << 7, &loc(2, &[0xf3, 0xa5]).instruction), 0);
    for bytes in [&[0xb7, 1][..], &[0x5b], &[0x48, 0x87, 0xd8], &[0x89, 0xcb]] {
        g.blocks[2].instructions = vec![loc(2, bytes)];
        assert!(proven_barriers(&g, &f).is_empty(), "{bytes:x?}");
    }
    g.blocks[2].instructions.clear();
    g.blocks[3].instructions.push(loc(4, &[0xb3, 1]));
    f.blocks.get_mut(&3).unwrap().exit = Exit::Jump {
        target: Target {
            rva: 3,
            arguments: BTreeMap::new(),
        },
    };
    assert!(proven_barriers(&g, &f).is_empty());
}

#[test]
fn home_and_needs_a_zero_source_on_every_path() {
    let mut f = diamond();
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: volcanica_x64::decode_typed(bytes, rva).unwrap(),
    };
    let mut g = cfg::Graph {
        range: f.range,
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: (0..4)
            .map(|pc| cfg::Block {
                begin_rva: pc,
                end_rva: pc + 1,
                instructions: vec![],
                edges: vec![],
            })
            .collect(),
    };
    g.blocks[0].instructions.push(loc(0, &[0x31, 0xdb]));
    g.blocks[1].instructions.push(loc(1, &[0xe8, 0, 0, 0, 0]));
    for opcode in [
        &[0x21, 0x5c, 0x24, 0x30][..],
        &[0x48, 0x21, 0x5c, 0x24, 0x30],
        &[0x20, 0x5c, 0x24, 0x30],
    ] {
        g.blocks[3].instructions = vec![loc(3, opcode)];
        assert!(zero_updates(&g, &f).contains(&3));
        assert!(proven_barriers(&g, &f).is_empty());
    }
    for bad in [&[0xb7, 1][..], &[0x5b], &[0x48, 0x87, 0xd8], &[0x89, 0xcb]] {
        g.blocks[2].instructions = vec![loc(2, bad)];
        assert!(zero_updates(&g, &f).is_empty(), "{bad:x?}");
    }
    g.blocks[2].instructions.clear();
    for bad in [
        &[0xf0, 0x21, 0x5c, 0x24, 0x30][..],
        &[0x09, 0x5c, 0x24, 0x30],
        &[0x21, 0x44, 0x24, 0x30],
    ] {
        g.blocks[3].instructions = vec![loc(3, bad)];
        assert!(zero_updates(&g, &f).is_empty());
    }
    g.blocks[3].instructions = vec![loc(3, &[0x21, 0x5c, 0x24, 0x30]), loc(4, &[0xb3, 1])];
    f.blocks.get_mut(&3).unwrap().exit = Exit::Jump {
        target: Target {
            rva: 3,
            arguments: BTreeMap::new(),
        },
    };
    assert!(zero_updates(&g, &f).is_empty());
}

#[test]
fn reject_partial_slot_at_a_diamond_join() {
    let f = diamond();
    let slot = |read, bytes| Access {
        entry_offset: -24,
        source_rva: 3,
        preserves_bytes: false,
        read,
        write: !read,
        bytes,
    };
    let mut events = BTreeMap::from([
        (0, vec![]),
        (1, vec![slot(false, 8)]),
        (2, vec![slot(false, 4)]),
        (3, vec![slot(true, 8)]),
    ]);
    let args = BTreeMap::from([(0, 4)]);
    assert!(check(&f, &frame(), &args, &events).is_err());
    events.insert(2, vec![slot(false, 8)]);
    check(&f, &frame(), &args, &events).unwrap();
}

#[test]
fn protect_saves_return_address_and_argument_bounds() {
    for (offset, valid) in [
        (24, true),
        (25, false),
        (32, false),
        (40, false),
        (48, true),
        (80, true),
        (81, false),
    ] {
        let load = cfg::Located {
            rva: 0,
            instruction: volcanica_x64::decode_typed(&[0x48, 0x8b, 0x44, 0x24, offset], 0).unwrap(),
        };
        assert_eq!(
            access(&frame(), &load, 5, false, false).is_ok(),
            valid,
            "offset {offset}"
        );
    }
}

#[test]
fn identity_barrier_flags_survive_simd_and_partial_overwrites() {
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: volcanica_x64::decode_typed(bytes, rva).unwrap(),
    };
    let mut g = cfg::Graph {
        range: diamond().range,
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: vec![cfg::Block {
            begin_rva: 0,
            end_rva: 16,
            edges: vec![],
            instructions: vec![
                loc(0, &[0xf0, 0x83, 0x0c, 0x24, 0]),
                loc(5, &[0x0f, 0x57, 0xc0]),       // xorps
                loc(8, &[0xf3, 0x0f, 0x59, 0xc8]), // mulss
                loc(12, &[0xff, 0xc0]),            // inc eax preserves CF
                loc(14, &[0x85, 0xc0]),
            ],
        }],
    };
    assert!(flags_unused(&g, 0, 0));
    for consumer in [&[0x11, 0xc0][..], &[0x0f, 0x92, 0xc0], &[0x72, 0]] {
        g.blocks[0].instructions[4] = loc(14, consumer);
        assert!(!flags_unused(&g, 0, 0));
    }
}

#[test]
fn zero_proof_tracks_full_register_copies_and_kills_partial_writes() {
    let step =
        |state, code: &[u8]| transfer_zero(state, &volcanica_x64::decode_typed(code, 0).unwrap());
    let zero = step(0, &[0x45, 0x31, 0xe4]); // xor r12d,r12d
    let copied = step(zero, &[0x44, 0x89, 0xe3]); // mov ebx,r12d
    assert_ne!(copied & (1 << 3), 0);
    assert_eq!(step(0, &[0x44, 0x89, 0xe3]), 0);
    assert_eq!(step(copied, &[0xb7, 1]) & (1 << 3), 0); // mov bh,1
    assert_eq!(step(copied, &[0x89, 0xcb]) & (1 << 3), 0);
}
