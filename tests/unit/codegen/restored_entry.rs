use super::*;

fn block(mut bytes: &[u8], begin_rva: u32) -> cfg::Block {
    let mut instructions = Vec::new();
    let mut end_rva = begin_rva;
    while !bytes.is_empty() {
        let instruction = volcanica_x64::decode_typed(bytes, end_rva).unwrap();
        bytes = &bytes[usize::from(instruction.len)..];
        let rva = end_rva;
        end_rva += u32::from(instruction.len);
        instructions.push(cfg::Located { rva, instruction });
    }
    cfg::Block {
        begin_rva,
        end_rva,
        instructions,
        edges: vec![],
    }
}

#[test]
fn recursive_jump_requires_matching_frame_and_restores() {
    let setup = block(
        &[0x53, 0x48, 0x83, 0xec, 0x30, 0x0f, 0x29, 0x74, 0x24, 0x20],
        0x1000,
    );
    let frame = Frame::decode(setup.instructions.iter().map(|l| &l.instruction), 3).unwrap();
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 10,
        frame_register: None,
        frame_offset: 0,
        codes: frame.prologue.into_iter().rev().collect(),
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1016,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        blocks: vec![setup],
        issues: vec![],
        unvisited: vec![],
    };
    let tail = [
        0x0f, 0x28, 0x74, 0x24, 0x20, 0x48, 0x83, 0xc4, 0x30, 0x5b, 0xeb, 0xea,
    ];
    assert!(restored_entry(&g, &u, &block(&tail, 0x100a)).is_some());
    for (at, wrong) in [(2, 0x7c), (4, 0x10), (8, 0x20), (9, 0x5f), (10, 0x74)] {
        let mut bad = tail;
        bad[at] = wrong;
        assert!(restored_entry(&g, &u, &block(&bad, 0x100a)).is_none());
    }
    assert!(restored_entry(&g, &u, &block(&tail[5..], 0x100f)).is_none());
    u.stack_bytes += 8;
    assert!(restored_entry(&g, &u, &block(&tail, 0x100a)).is_none());
}

fn repeat_fixture() -> (UnwindInfo, [RuntimeFunction; 2], [Saves; 2]) {
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 1,
        frame_register: None,
        frame_offset: 0,
        codes: vec![volcanica_core::unwind::Code {
            end_offset: 1,
            op: Operation::Push { register: 6 },
        }],
        stack_bytes: 8,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    let rows = [
        RuntimeFunction {
            begin_rva: 0x1000,
            end_rva: 0x1010,
            unwind_rva: 0x2000,
        },
        RuntimeFunction {
            begin_rva: 0x1010,
            end_rva: 0x1020,
            unwind_rva: 0x2010,
        },
    ];
    (u, rows, [Saves::new(), Saves::from([(7, (16, 0x1015))])])
}

#[test]
fn repeat_needs_active_save_at_each_site() {
    let (u, rows, states) = repeat_fixture();
    let allowed = |pc| {
        repeat_saved(
            &block(&[0x66, 0xf3, 0xab], pc).instructions[0],
            &u,
            &rows,
            &states,
        )
    };
    assert!(allowed(0x1015));
    assert!(!allowed(0x1014));
    assert!(!allowed(0x1005));
    assert!(!allowed(0x101e));
    assert!(!allowed(0x1020));
}

#[test]
fn repeat_copy_needs_both_registers() {
    let (mut u, rows, states) = repeat_fixture();
    let copy = block(&[0x66, 0xf3, 0xa5], 0x1015);
    let fill = block(&[0xf3, 0x66, 0xab], 0x1015);
    assert!(repeat_saved(&copy.instructions[0], &u, &rows, &states));
    u.codes.clear();
    assert!(!repeat_saved(&copy.instructions[0], &u, &rows, &states));
    assert!(repeat_saved(&fill.instructions[0], &u, &rows, &states));
    u.frame_register = Some(7);
    assert!(!repeat_saved(&fill.instructions[0], &u, &rows, &states));
}

#[test]
fn repeat_group_checks_other_widths_and_prologue() {
    let (mut u, rows, states) = repeat_fixture();
    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1020,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        blocks: vec![block(&[0x66, 0xf3, 0xab, 0xf3, 0xa4], 0x1015)],
        issues: vec![],
        unvisited: vec![],
    };
    assert!(verified_word_repeats(&g, &u, &rows, &states));
    u.codes.clear();
    assert!(!verified_word_repeats(&g, &u, &rows, &states));
    g.blocks[0] = block(&[0xf3, 0xab], 0x1015);
    assert!(!verified_word_repeats(&g, &u, &rows, &states));
    u.codes.push(volcanica_core::unwind::Code {
        end_offset: 1,
        op: Operation::Push { register: 7 },
    });
    g.blocks[0] = block(&[0x66, 0xf3, 0xab], 0x1000);
    assert!(!verified_word_repeats(&g, &u, &rows, &states));
}

#[test]
fn return_only_row_requires_matching_live_save_and_complete_restore() {
    use cfg::EdgeKind::*;
    use volcanica_core::unwind::Code;
    let edge = |kind, from_rva, to| cfg::Edge {
        kind,
        from_rva,
        target_rva: Some(to),
        resolution: cfg::Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    let row = |begin_rva, end_rva| RuntimeFunction {
        begin_rva,
        end_rva,
        unwind_rva: 0x3000,
    };
    let mut gate = block(&[0x48, 0x85, 0xc9, 0x74, 20], 0x1000);
    gate.edges = vec![
        edge(Taken, 0x1003, 0x1019),
        edge(Fallthrough, 0x1003, 0x1005),
    ];
    let mut setup = block(&[0x53, 0x48, 0x83, 0xec, 48], 0x1005);
    setup.edges = vec![edge(Fallthrough, 0x1006, 0x100a)];
    let mut body = block(
        &[
            0x0f, 0x29, 0x74, 0x24, 32, // save xmm6
            0x0f, 0x28, 0x74, 0x24, 32, // reload xmm6
            0x48, 0x83, 0xc4, 48, 0x5b,
        ],
        0x100a,
    );
    body.edges = vec![edge(Fallthrough, 0x1018, 0x1019)];
    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x101a,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        blocks: vec![gate, setup, body, block(&[0xc3], 0x1019)],
        issues: vec![],
        unvisited: vec![],
    };
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 10,
        frame_register: None,
        frame_offset: 0,
        stack_bytes: 56,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
        codes: vec![
            Code {
                end_offset: 10,
                op: Operation::Allocate { bytes: 48 },
            },
            Code {
                end_offset: 6,
                op: Operation::Push { register: 3 },
            },
        ],
    };
    let rows = [
        row(0x1000, 0x100a),
        row(0x100a, 0x1019),
        row(0x1019, 0x101a),
    ];
    let test = |g: &cfg::Graph, rows: &[RuntimeFunction], current: Saves, target: Saves| {
        verify_depth(
            g,
            rows,
            &u,
            &[Saves::new(), current, target],
            None,
            (&BTreeSet::new(), &BTreeSet::new(), None),
            &Releases::new(),
        )
    };
    let saved = Saves::from([(22, (32, 0x100f))]);
    let repeat = Saves::from([(22, (32, 0x1019))]);
    let check =
        |g: &cfg::Graph, rows: &[RuntimeFunction]| test(g, rows, saved.clone(), repeat.clone());
    assert!(check(&g, &rows).is_ok());
    assert!(test(&g, &rows, Saves::new(), repeat.clone()).is_err());
    assert!(test(&g, &rows, saved.clone(), Saves::from([(22, (16, 0x1019))])).is_err());
    let mut longer = rows;
    longer[2].end_rva += 1;
    assert!(check(&g, &longer).is_err());
    g.blocks[1].edges.push(edge(Taken, 0x1006, 0x1019));
    assert!(check(&g, &rows).is_err());
    g.blocks[1].edges.pop();
    g.blocks[2].instructions[1].instruction =
        volcanica_x64::decode_typed(&[0x0f, 0x28, 0x74, 0x24, 16], 0x100f).unwrap();
    assert!(check(&g, &rows).is_err());
}
