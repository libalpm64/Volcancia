use super::*;

#[path = "../core/split_fixture.rs"]
mod split_fixture;

#[test]
fn split_child_accepts_only_the_indexed_predecessor_fallthrough() {
    use split_fixture::{CODE, PDATA};
    let mut file = split_fixture::image();
    file[PDATA + 28] = 0x50;
    file[PDATA + 0x68] = 0x50;
    file[CODE + 0x40..CODE + 0x50].fill(0x90);
    let a = Analyzer::new(&file).unwrap();
    let rows = [0x1000, 0x1040, 0x1050].map(|pc| a.map().lookup(pc).unwrap().range);
    let g = a.split_chain_graph(&rows).unwrap();
    let mut index = CallerIndex::build(&a).unwrap();
    let proof = |index: &CallerIndex<'_, '_>| {
        index.internal_child_entries(&g, 0x1050, 0x1052, Some((rows[1], rows[2])))
    };
    assert_eq!(index.sole_transfer(0x1050), Some((0x1040, 0x104f)));
    assert!(proof(&index));
    for sites in [
        vec![(0x1000, 0x104f)],
        vec![(0x1040, 0x104e)],
        vec![(0x1040, 0x104f), (0x1020, 0x1020)],
    ] {
        index.transfers.insert(0x1050, sites);
        assert!(!proof(&index));
    }
    index.transfers.insert(0x1050, vec![(0x1040, 0x104f)]);
    index.materialized.insert(0x1050);
    assert!(!proof(&index));
}

#[test]
fn unindexed_direct_child_excludes_additional_transfers() {
    let file = split_fixture::image();
    let a = Analyzer::new(&file).unwrap();
    let rows = [0x1000, 0x1040, 0x1050].map(|pc| a.map().lookup(pc).unwrap().range);
    let g = a.split_chain_graph(&rows).unwrap();
    let mut index = CallerIndex::build(&a).unwrap();
    let proof = |index: &CallerIndex<'_, '_>| {
        index.internal_child_entries(&g, 0x1050, 0x1052, Some((rows[1], rows[2])))
    };
    assert!(proof(&index));
    index.transfers.insert(0x1050, vec![(0x1020, 0x1020)]);
    assert!(!proof(&index));
    index.transfers.clear();
    index.materialized.insert(0x1050);
    assert!(!proof(&index));
}

#[test]
fn slot_replay_needs_identical_direct_call_sites() {
    let sites = [Site {
        definition: None,
        handler: None,
        owner: 10,
        pc: 20,
        allocation: None,
        written: 0,
        blocker: Some("unverified caller frame"),
    }];
    let mut calls = BTreeSet::from([(20, Some(80)), (30, None)]);
    assert!(direct_sites_match(&calls, 10, 80, &sites));
    assert!(!direct_sites_match(&calls, 10, 81, &sites));
    calls.insert((40, Some(80)));
    assert!(!direct_sites_match(&calls, 10, 80, &sites));
}

#[test]
fn home_wrapper_copies_only_full_width_volatile_registers() {
    let copy = |bytes: &[u8]| volatile_copy(&volcanica_x64::decode_typed(bytes, 0x1000).unwrap());
    assert!(copy(&[0x49, 0x89, 0xc9]));
    assert!(!copy(&[0x48, 0x89, 0xe1]));
    assert!(!copy(&[0x48, 0x89, 0xcc]));
    assert!(!copy(&[0x48, 0x89, 0xcb]));
    assert!(!copy(&[0x89, 0xca]));
    assert!(!copy(&[0x48, 0x8b, 0x11]));
}

#[test]
fn secondary_caller_requires_exact_internal_branch() {
    let edge = cfg::Edge {
        from_rva: 30,
        kind: EdgeKind::Taken,
        target_rva: Some(50),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    assert!(replayed_branch(&edge, 30, EdgeKind::Taken, 50));
    assert!(!replayed_branch(&edge, 31, EdgeKind::Taken, 50));
    assert!(!replayed_branch(&edge, 30, EdgeKind::Taken, 51));
    assert!(!replayed_branch(&edge, 30, EdgeKind::Jump, 50));
    let mut edge = edge;
    edge.kind = EdgeKind::Call;
    assert!(!replayed_branch(&edge, 30, EdgeKind::Call, 50));
    edge.kind = EdgeKind::Jump;
    edge.resolution = Resolution::OtherRange;
    assert!(!replayed_branch(&edge, 30, EdgeKind::Jump, 50));
}

#[test]
fn plain_v2_replay_needs_all_argument_bytes_at_each_call() {
    let frame = ReplayedCaller {
        handler: None,
        capacity: 40,
        sites: [(10, Some(0xff)), (20, Some(0x7f))].into(),
    };
    assert!(frame.covers_site(10, 5, 0xff));
    assert!(!frame.covers_site(20, 5, 0xff));
    assert!(!frame.covers_site(10, 6, 0xff));
}

#[test]
fn indirect_argument_witness_requires_a_single_relay() {
    let jump = [0xe9, 0xfb, 0, 0, 0];
    assert!(binding::single_relay(0x1000, &jump, 0x1100));
    assert!(!binding::single_relay(0x1000, &jump, 0x1200));
    assert!(!binding::single_relay(
        0x1000,
        &[0xe8, 0xfb, 0, 0, 0],
        0x1100
    ));
    assert!(!binding::single_relay(u32::MAX, &jump, 0xff));
}

#[test]
fn inherited_site_requires_capacity_and_definite_writes() {
    let frame = ReplayedCaller {
        handler: None,
        capacity: 40,
        sites: CallStates::from([(100, Some(0xff)), (110, None)]),
    };
    assert!(frame.covers_site(100, 5, 0xff));
    assert!(!frame.covers_site(100, 6, 0xff));
    assert!(!frame.covers_site(100, 5, 0x100));
    assert!(!frame.covers_site(110, 5, 1));
    assert!(!frame.covers_site(120, 5, 1));
}

#[test]
fn cookie_boundary_limits_the_call_site_even_after_a_full_write() {
    let mut frame = ReplayedCaller {
        handler: Some(0x1000),
        capacity: 32,
        sites: CallStates::from([(100, Some(0xff)), (110, Some(0xf))]),
    };
    assert!(!frame.covers_site(100, 5, 0xff));
    frame.capacity = 40;
    assert!(frame.covers_site(100, 5, 0xff));
    assert!(!frame.covers_site(110, 5, 0xff));
    assert!(!frame.covers_site(120, 5, 0xff));
}

#[test]
fn materialization_requires_full_rip_lea() {
    let target = |bytes: &[u8]| {
        binding::materialized_entry(&cfg::Located {
            rva: 0x1000,
            instruction: volcanica_x64::decode_typed(bytes, 0x1000).unwrap(),
        })
    };
    assert_eq!(target(&[0x48, 0x8d, 5, 0xf9, 0, 0, 0]), Some(0x1100));
    assert_eq!(target(&[0x48, 0x8b, 5, 0xf9, 0, 0, 0]), None);
    assert_eq!(target(&[0x8d, 5, 0xfa, 0, 0, 0]), None);
}
#[test]
fn forwarding_requires_all_bytes() {
    assert!(covers(&[40..44, 48..56], &[41..43, 52..56]));
    assert!(!covers(&[40..44, 48..56], &[41..45, 52..56]));
    assert!(!covers(&[40..44, 48..56], &[]));
}

#[test]
fn replayed_arguments_pair_exact_reads_across_all_direct_callers() {
    let site = |pc, missing| CallerEvidence {
        caller_rva: 10,
        site_rva: pc,
        allocation: Some(48),
        missing: ranges(missing),
        blocker: Some("missing outgoing bytes"),
        via_stub: None,
        handler_rva: None,
        target_definition: None,
    };
    let extent = 0xffff;
    let contract = || StackContract {
        entry_rva: 100,
        minimum_slots: 6,
        required: ranges(extent),
        callers: vec![site(12, 0x03), site(18, 0x100)],
        tail_callers: vec![],
        blocker: Some("unverified caller frame"),
    };
    let read = |pc, offset, n| Access {
        source_rva: pc,
        entry_offset: offset,
        bytes: n,
        read: true,
        write: false,
        preserves_bytes: false,
    };
    for (a, b) in [(0x03, extent), (0xff, 0xff00)] {
        let mut c = contract();
        c.callers = vec![site(12, a), site(18, b)];
        let all = [read(110, 40, 8), read(120, 48, 8)];
        assert!(c.pair_replayed_reads(extent, all.iter()).is_none());
        assert_eq!(c.required, ranges(extent));
        assert!(c.blocker.is_some());
    }
    let ops = [read(110, 40, 4), read(120, 48, 1)];
    let mut c = contract();
    assert_eq!(
        c.pair_replayed_reads(extent, ops.iter()),
        Some(BTreeSet::from([110, 120]))
    );
    assert_eq!(c.minimum_slots, 6);
    assert_eq!(c.required, ranges(0xfefc));
    assert!(
        c.callers
            .iter()
            .all(|s| s.blocker.is_none() && s.missing.is_empty())
    );
    let mut c = contract();
    assert!(c.pair_replayed_reads(extent, ops[..1].iter()).is_none());
    assert!(c.blocker.is_some());
    assert_eq!(c.required, ranges(extent));
    for extra in [
        Access {
            write: true,
            read: false,
            ..read(130, 48, 1)
        },
        Access {
            write: true,
            ..read(130, 40, 4)
        },
        Access {
            preserves_bytes: true,
            ..read(130, 40, 1)
        },
        read(130, 39, 2),
        read(110, 40, 1),
    ] {
        assert!(
            contract()
                .pair_replayed_reads(extent, ops.iter().chain([&extra]))
                .is_none()
        );
    }
    for bad in [
        CallerEvidence {
            allocation: Some(47),
            ..site(18, 0x100)
        },
        CallerEvidence {
            allocation: None,
            ..site(18, 0x100)
        },
        CallerEvidence {
            via_stub: Some(300),
            ..site(18, 0x100)
        },
        CallerEvidence {
            target_definition: Some(14),
            ..site(18, 0x100)
        },
        CallerEvidence {
            blocker: Some("unverified caller frame"),
            ..site(18, 0x100)
        },
    ] {
        let mut c = contract();
        c.callers[1] = bad;
        assert!(c.pair_replayed_reads(extent, ops.iter()).is_none());
    }
}

#[test]
fn rbp_caller_requires_exact_physical_saves_and_cookie() {
    let c = cfg::CookieHandler {
        handler_rva: 0x3000,
        cookie_rva: 0x2000,
        slot: 72,
    };
    let u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 28,
        frame_register: Some(5),
        frame_offset: 32,
        codes: vec![
            Code {
                end_offset: 14,
                op: Operation::Save {
                    register: 3,
                    offset: 96,
                },
            },
            Code {
                end_offset: 10,
                op: Operation::SetFrame,
            },
            Code {
                end_offset: 5,
                op: Operation::Allocate { bytes: 80 },
            },
            Code {
                end_offset: 1,
                op: Operation::Push { register: 5 },
            },
        ],
        stack_bytes: 88,
        exception_handler: true,
        termination_handler: true,
        handler_rva: Some(0x3000),
        chain: None,
    };
    let raw = [
        0x55, 0x48, 0x83, 0xec, 0x50, 0x48, 0x8d, 0x6c, 0x24, 0x20, 0x48, 0x89, 0x5d, 0x40, 0x48,
        0x8b, 0x05, 0xeb, 0x0f, 0, 0, 0x48, 0x33, 0xc5, 0x48, 0x89, 0x45, 0x28,
    ];
    let run = |bytes: &[u8], record: &UnwindInfo| {
        let mut code = Vec::new();
        let mut off = 0;
        while off < bytes.len() {
            let rva = 0x1000 + off as u32;
            let instruction = volcanica_x64::decode_typed(&bytes[off..], rva).ok()?;
            off += usize::from(instruction.len);
            code.push(cfg::Located { rva, instruction });
        }
        rbp_setup(&code, 0x1000, record, c)
    };
    let f = run(&raw, &u).unwrap();
    assert_eq!(f.frame_pointer, Some(-56));
    assert_eq!(f.home_slot(3), Some(8));
    for (i, v) in [
        (4, 0x60),
        (9, 0x10),
        (12, 0x75),
        (13, 0x38),
        (17, 0xee),
        (23, 0xc4),
        (27, 0x20),
    ] {
        let mut bad = raw;
        bad[i] = v;
        assert!(run(&bad, &u).is_none(), "changed byte {i}");
    }
    {
        let mut bad = u.clone();
        bad.codes[0].end_offset = 13;
        assert!(run(&raw, &bad).is_none());
    }
    let mut bad = u.clone();
    bad.frame_offset = 16;
    assert!(run(&raw, &bad).is_none());
    bad = u;
    bad.prologue_size = 27;
    assert!(run(&raw, &bad).is_none());
}

#[test]
fn bounded_probe_requires_same_size_register_guard_and_rounding() {
    let raw = [
        0x48, 0x81, 0xf9, 0, 4, 0, 0, 0x77, 35, 0x48, 0x8d, 0x41, 15, 0x48, 0x3b, 0xc1, 0x77, 10,
        0x48, 0xb8, 0xf0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 15, 0x48, 0x83, 0xe0, 0xf0, 0xe8,
        0xdb, 0x0f, 0, 0, 0x48, 0x2b, 0xe0,
    ];
    assert_eq!(adjustment_sequence(&raw, 0x1000), Some(0x2000));
    for (at, b) in [
        (2, 0xfa),
        (7, 0x76),
        (8, 30),
        (8, 255),
        (6, 255),
        (11, 0x42),
        (12, 14),
        (15, 0xc2),
        (16, 0x76),
        (17, 9),
        (31, 0xf8),
        (32, 0xe9),
        (39, 0xc0),
    ] {
        let mut bad = raw;
        bad[at] = b;
        assert!(
            adjustment_sequence(&bad, 0x1000).is_none(),
            "changed byte {at}"
        );
    }
    assert!(adjustment_sequence(&raw, u32::MAX - 20).is_none());
}

#[test]
fn dynamic_caller_does_not_mix_frame_and_stack_slots() {
    let f = Frame {
        saved: vec![5],
        allocation: 96,
        frame_pointer: Some(-72),
        frame_offset: 32,
        prologue: vec![],
    };
    let step = |s: outgoing::State, b: &[u8]| {
        s.rsp_step(&f, &volcanica_x64::decode_typed(b, 0x1000).unwrap())
    };
    let empty = outgoing::State::default();
    let write = [0x48, 0x89, 0x44, 0x24, 0x20];
    let a = step(empty, &write).unwrap();
    assert_eq!(a.written, 255);
    let b = step(a, &[0x48, 0x89, 0x45, 0x08]).unwrap();
    assert_eq!(b.written, 0);
    let c = step(a, &[0x48, 0x8d, 0x54, 0x24, 0x28]).unwrap();
    assert_eq!(step(c, &[0x48, 0x89, 0x02]).unwrap().written, 0);
    assert!(step(a, &[0x48, 0x2b, 0xe0]).is_none());
}

fn handler_replay_file(probed: bool) -> Vec<u8> {
    use split_fixture::{CODE, PDATA};
    let mut file = split_fixture::image();
    file[CODE..PDATA].fill(0xcc);
    file[PDATA..].fill(0);
    // One caller, a callee at 1060 and a frameless stack probe at 1100.
    let mut body = if probed {
        vec![
            0xb8, 56, 0, 0, 0, 0xe8, 0xf6, 0, 0, 0, 0x48, 0x29, 0xc4, 0x48, 0x8b, 5, 0xec, 0x10, 0,
            0, 0x48, 0x33, 0xc4, 0x48, 0x89, 0x44, 0x24, 48,
        ]
    } else {
        vec![0x48, 0x83, 0xec, 56]
    };
    let start = body.len() as u8;
    let disp = 0x60 - start - 10;
    body.extend([
        0x48, 0x89, 0x4c, 0x24, 32, 0xe8, disp, 0, 0, 0, 0x48, 0x83, 0xc4, 56, 0xc3,
    ]);
    file[CODE..CODE + body.len()].copy_from_slice(&body);
    file[CODE + 0x60] = 0xc3;
    let probe = [
        0x51, 0x50, 0x48, 0x3d, 0, 0x10, 0, 0, 0x48, 0x8d, 0x4c, 0x24, 0x18, 0x72, 0x19, 0x48,
        0x81, 0xe9, 0, 0x10, 0, 0, 0x48, 0x83, 0x09, 0, 0x48, 0x2d, 0, 0x10, 0, 0, 0x48, 0x3d, 0,
        0x10, 0, 0, 0x77, 0xe7, 0x48, 0x29, 0xc1, 0x48, 0x83, 0x09, 0, 0x58, 0x59, 0xc3,
    ];
    file[CODE + 0x100..CODE + 0x100 + probe.len()].copy_from_slice(&probe);
    file[0x124..0x128].copy_from_slice(&24u32.to_le_bytes());
    for (n, word) in [
        0x1000u32,
        0x1000 + body.len() as u32,
        0x2040,
        0x1060,
        0x1061,
        0x2050,
    ]
    .into_iter()
    .enumerate()
    {
        let at = PDATA + n * 4;
        file[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    file[PDATA + 0x40..PDATA + 0x50].copy_from_slice(&[
        0x19,
        start,
        1,
        0,
        if probed { 13 } else { 4 },
        0x62,
        0,
        0,
        0x80,
        0x10,
        0,
        0,
        48,
        0,
        0,
        0,
    ]);
    file[PDATA + 0x50] = 1;
    file
}

// Use decoded PE instructions and unwind records. The caller of replay_handler
// is responsible for recognizing the actual personality and catch table.
fn replay_test_frame(file: &[u8], pads: &[u32], probed: bool) -> Option<ReplayedCaller> {
    let a = Analyzer::new(file).ok()?;
    let caller = a.map().lookup(0x1000)?;
    let pads: BTreeSet<_> = pads.iter().copied().collect();
    let g = a.at_with_local_targets(0x1000, &pads).ok()?;
    let cookie = probed.then_some(cfg::CookieHandler {
        handler_rva: 0x1080,
        cookie_rva: 0x2100,
        slot: 48,
    });
    replay_handler(&a, &g, caller.unwind.as_ref()?, caller.range, pads, cookie)
}

#[test]
fn handler_replay_checks_probe_and_excludes_cookie() {
    let file = handler_replay_file(true);
    let proof = replay_test_frame(&file, &[], true).unwrap();
    assert_eq!(proof.handler, Some(0x1080));
    assert_eq!(proof.capacity, 48);
    assert_eq!(proof.sites.len(), 1);
    assert!(proof.covers_site(0x1021, 5, 0xff));
    assert!(!proof.covers_site(0x1021, 6, 0x100));
    assert!(!proof.covers_site(0x1021, 7, 0));
    assert!(!proof.covers_site(0x1005, 4, 0));
}

#[test]
fn handler_replay_rejects_corrupt_setup_and_reentry() {
    use split_fixture::{CODE, PDATA};
    let file = handler_replay_file(true);
    for offset in [
        CODE + 1,
        CODE + 0x100 + 12,
        CODE + 16,
        CODE + 27,
        PDATA + 0x45,
    ] {
        let mut broken = file.clone();
        broken[offset] ^= 1;
        assert!(
            replay_test_frame(&broken, &[], true).is_none(),
            "{offset:#x}"
        );
    }
    for pc in [0x1000, 0x100a, 0x100d] {
        assert!(replay_test_frame(&file, &[pc], true).is_none());
    }
}

#[test]
fn handler_replay_requires_writes_on_each_catch_path() {
    let file = handler_replay_file(false);
    let before = replay_test_frame(&file, &[0x1004], false).unwrap();
    assert!(before.covers_site(0x1009, 5, 0xff));
    for pads in [&[0x1009][..], &[0x1004, 0x1009]] {
        let after = replay_test_frame(&file, pads, false).unwrap();
        assert!(after.covers_site(0x1009, 5, 0));
        assert!(!after.covers_site(0x1009, 5, 1));
    }
    assert!(replay_test_frame(&file, &[], false).is_none());
}

fn chained_exit_file() -> Vec<u8> {
    use split_fixture::{CODE, PDATA};
    let mut file = split_fixture::image();
    file[CODE..PDATA].fill(0xcc);
    file[CODE..CODE + 27].copy_from_slice(&[
        0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 48, // push rbp; mov rbp,rsp; sub rsp,48
        0xeb, 0, // branch to the child
        0x48, 0x89, 0x4c, 0x24, 32, 0xe8, 0x2c, 0, 0, 0, // fifth argument and direct call
        0x48, 0x83, 0xc4, 48, 0x5d, 0xff, 0xe0, // restore and jump through RAX
    ]);
    file[CODE + 0x40] = 0xc3;
    file[CODE + 0x50] = 0xc3;
    for (i, v) in [
        0x1000u32, 0x100a, 0x2040, 0x100a, 0x101b, 0x2050, 0x1040, 0x1041, 0x2070, 0x1050, 0x1051,
        0x2070,
    ]
    .into_iter()
    .enumerate()
    {
        let p = PDATA + 4 * i;
        file[p..p + 4].copy_from_slice(&v.to_le_bytes());
    }
    file[PDATA + 0x40..PDATA + 0x48].copy_from_slice(&[1, 8, 2, 0, 8, 0x52, 1, 0x50]);
    file.copy_within(PDATA..PDATA + 12, PDATA + 0x54);
    file[PDATA + 0x70] = 1;
    file
}
fn replayed_chain(file: &[u8]) -> Option<ReplayedCaller> {
    let a = Analyzer::new(file).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    compiler
        .callers
        .inherited_sites(&compiler, 0x100a, 0x1040, 0xff, &mut Vec::new())
}

#[test]
fn chained_replay_checks_call_and_restored_exit() {
    use split_fixture::CODE;
    let mut file = chained_exit_file();
    let result = replayed_chain(&file).unwrap();
    assert_eq!(result.capacity, 48);
    assert_eq!(result.sites[&0x100f], Some(0xff));
    file[CODE + 26] = 0xe4; // jmp rsp is not an ABI tail
    assert!(replayed_chain(&file).is_none());
    file[CODE + 26] = 0xe0;
    file[CODE + 23] = 32;
    assert!(replayed_chain(&file).is_none());
}
#[test]
fn chained_replay_rejects_mismatched_unwind_and_missing_bytes() {
    use split_fixture::{CODE, PDATA};
    let mut file = chained_exit_file();
    file[CODE + 14] = 40;
    let result = replayed_chain(&file).unwrap();
    assert!(!result.covers_site(0x100f, 5, 0xff));
    file[PDATA + 0x44] = 7;
    assert!(replayed_chain(&file).is_none());
}

#[test]
fn chained_replay_consumes_writes_before_delayed_save() {
    use split_fixture::{CODE, PDATA};
    let mut file = chained_exit_file();
    let probe = handler_replay_file(true);
    file[CODE..CODE + 13].copy_from_slice(&probe[CODE..CODE + 13]);
    file[CODE + 0x100..PDATA].copy_from_slice(&probe[CODE + 0x100..PDATA]);
    file[CODE + 13..CODE + 45].copy_from_slice(&[
        0x48, 0x89, 0x4c, 0x24, 32, 0xe8, 0x39, 0, 0, 0, // store and call 1050
        0x48, 0x89, 0x7c, 0x24, 64, 0xeb, 0, // save RDI after the call
        0xe8, 0x1d, 0, 0, 0, 0x48, 0x8b, 0x7c, 0x24, 64, 0x48, 0x83, 0xc4, 56, 0xc3,
    ]);
    file[PDATA + 4] = 30;
    file[PDATA + 12] = 30;
    file[PDATA + 16] = 45;
    file.copy_within(PDATA..PDATA + 12, PDATA + 0x54);
    file[PDATA + 0x40..PDATA + 0x4a].copy_from_slice(&[1, 28, 3, 0, 28, 0x74, 8, 0, 13, 0x62]);
    let replay = |file: &[u8]| {
        let a = Analyzer::new(file).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        compiler
            .callers
            .inherited_sites(&compiler, 0x101e, 0x1040, 0xff, &mut Vec::new())
    };
    let result = replay(&file).unwrap();
    assert_eq!(result.capacity, 56);
    // Only the RDI save remains, outside the usable allocation.
    assert_eq!(result.sites[&0x101e], Some(bytes(64 - 32, 8)));
    assert!(!result.covers_site(0x101e, 5, 0xff));
    file[CODE + 1] = 72;
    assert!(replay(&file).is_none());
}

#[test]
fn switch_replay_reconciles_only_direct_supersets() {
    let mut sites = [Site {
        definition: None,
        handler: None,
        owner: 10,
        pc: 20,
        allocation: None,
        written: 0,
        blocker: Some("unverified caller frame"),
    }];
    let mut calls = BTreeSet::from([(20, Some(80)), (30, Some(80)), (40, Some(90))]);
    assert_eq!(
        reconcile_direct_sites(&calls, 10, 80, &sites),
        Some(BTreeSet::from([30]))
    );
    assert!(!direct_sites_match(&calls, 10, 80, &sites));
    assert_eq!(reconcile_direct_sites(&calls, 11, 80, &sites), None);
    sites[0].definition = Some(16);
    assert_eq!(reconcile_direct_sites(&calls, 10, 80, &sites), None);
    sites[0].definition = None;
    calls.remove(&(20, Some(80)));
    assert_eq!(reconcile_direct_sites(&calls, 10, 80, &sites), None);
}

#[test]
fn additional_switch_sites_need_all_bytes_and_capacity() {
    let mut frame = ReplayedCaller {
        handler: None,
        capacity: 48,
        sites: CallStates::from([(100, Some(0xff0f)), (110, Some(0xff0f))]),
    };
    let extra = || BTreeSet::from([100, 110]);
    let proof = frame.switch_evidence(10, extra(), 0xff0f).unwrap();
    assert_eq!(
        proof.iter().map(|p| p.site_rva).collect::<Vec<_>>(),
        [100, 110]
    );
    assert!(
        proof
            .iter()
            .all(|p| p.caller_rva == 10 && p.missing.is_empty() && p.blocker.is_none())
    );
    frame.capacity = 40;
    assert!(frame.switch_evidence(10, extra(), 0xff0f).is_none());
    frame.capacity = 48;
    frame.sites.insert(110, Some(0xfe0f));
    assert!(frame.switch_evidence(10, extra(), 0xff0f).is_none());
    frame.sites.insert(110, None);
    assert!(frame.switch_evidence(10, extra(), 0xff0f).is_none());
}

// Two direct callers of 1040. One supplies a fifth argument in a
// chained child. The other initializes it with AND [rsp+32],0.
fn combined_callers() -> Vec<u8> {
    use split_fixture::{CODE, PDATA};
    let mut file = chained_exit_file();
    file[CODE + 0x50..CODE + 0x64].copy_from_slice(&[
        0x48, 0x83, 0xec, 0x28, 0x48, 0x83, 0x64, 0x24, 0x20, 0, 0xe8, 0xe1, 0xff, 0xff, 0xff,
        0x48, 0x83, 0xc4, 0x28, 0xc3,
    ]);
    file[PDATA + 40..PDATA + 44].copy_from_slice(&0x1064u32.to_le_bytes());
    file[PDATA + 44..PDATA + 48].copy_from_slice(&0x2080u32.to_le_bytes());
    file[PDATA + 0x80..PDATA + 0x88].copy_from_slice(&[1, 4, 1, 0, 4, 0x42, 0, 0]);
    file
}

#[test]
fn combined_callers_require_both_proofs_in_either_order() {
    let file = combined_callers();
    let a = Analyzer::new(&file).unwrap();
    let mut compiler = RangeCompiler::new(&a).unwrap();
    for _ in 0..2 {
        let index = &compiler.callers;
        let before = index.fixed_contract(0x1040, 0xff);
        assert_eq!(before.callers.len(), 2, "{before:?}");
        let c = index
            .combined_contract(&compiler, 0x1040, 0xff)
            .expect("full frame and writes");
        assert_eq!(c.minimum_slots, 5);
        assert_eq!(c.required, ranges(0xff));
        assert!(c.blocker.is_none());
        assert!(
            c.callers.iter().all(|s| s.blocker.is_none()
                && s.missing.is_empty()
                && s.allocation.unwrap() >= 40)
        );
        assert_eq!(index.fixed_contract(0x1040, 0xff).blocker, before.blocker);
        compiler.callers.sites.get_mut(&0x1040).unwrap().reverse();
    }
}
#[test]
fn combined_callers_reject_partial_writes_and_bad_frames() {
    use split_fixture::{CODE, PDATA};
    for (at, value) in [
        (CODE + 0x59, 1),
        (CODE + 0x54, 0x40),
        (CODE + 14, 40),
        (PDATA + 0x44, 7),
        (PDATA + 0x85, 0x52),
    ] {
        let mut file = combined_callers();
        file[at] = value;
        let a = Analyzer::new(&file).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        assert!(
            compiler
                .callers
                .combined_contract(&compiler, 0x1040, 0xff)
                .is_none(),
            "accepted {at:x}"
        );
    }
}

fn guarded_probe(long: bool) -> Vec<u8> {
    let mut code = vec![
        0x48, 0x8d, 0x4a, 16, 0x48, 0x3b, 0xd1, 0x48, 0x1b, 0xc0, 0x48, 0x23, 0xc1, 0x48, 0x3d, 0,
        4, 0, 0, 0x48, 0x8d, 0x42, 16, 0x77, 64, 0x48, 0x3b, 0xd0, 0x48, 0x1b, 0xc9, 0x48, 0x23,
        0xc8, 0x48, 0x8d, 0x41, 15, 0x48, 0x3b, 0xc1, 0x77,
    ];
    if long {
        code.extend([10, 0x48, 0xb8, 0xf0, 255, 255, 255, 255, 255, 255, 15]);
    } else {
        code.extend([3, 0x49, 0x8b, 0xc0]);
    }
    code.extend([0x48, 0x83, 0xe0, 0xf0, 0xe8, 0, 1, 0, 0, 0x48, 0x2b, 0xe0]);
    code
}

#[test]
fn checkpoint_caller_checks_both_size_calculations() {
    for long in [false, true] {
        let raw = guarded_probe(long);
        let sub = raw.len() - 3;
        let shape = adjustment_shape(&raw, 0x1000).unwrap();
        assert_eq!(shape.probe, 0x1100 + sub as u32);
        let mut pc = 0;
        for &offset in shape.offsets {
            assert_eq!(offset, pc);
            pc += u32::from(
                volcanica_x64::decode_typed(&raw[pc as usize..], 0x1000 + pc)
                    .unwrap()
                    .len,
            );
        }
        assert_eq!(pc as usize, raw.len());
        for (pos, byte) in [
            (3, 8),
            (6, 0xd0),
            (9, 0xc9),
            (12, 0xc2),
            (18, 0x80),
            (22, 8),
            (23, 0x76),
            (24, sub as u8 - 23),
            (24, 128),
            (27, 0xd1),
            (30, 0xc0),
            (33, 0xc1),
            (37, 16),
            (40, 0xc2),
            (41, 0x76),
            (42, 1),
            (43, 0x90),
            (sub - 6, 0xf8),
            (sub - 5, 0xe9),
            (sub + 2, 0xc0),
        ] {
            let mut bad = raw.clone();
            bad[pos] = byte;
            assert!(adjustment_shape(&bad, 0x1000).is_none(), "offset {pos}");
        }
        assert!(adjustment_shape(&raw, u32::MAX - 16).is_none());
        assert!(adjustment_shape(&raw[..sub], 0x1000).is_none());
    }
}

#[test]
fn checkpoint_caller_rejects_bypasses_into_probe() {
    for long in [false, true] {
        let raw = guarded_probe(long);
        let shape = adjustment_shape(&raw, 0x1000).unwrap();
        let sub = raw.len() as u32 - 3;
        assert!(shape.permits(23, 25, EdgeKind::Fallthrough));
        assert!(shape.permits(41, sub - 9, EdgeKind::Taken));
        assert!(shape.permits(sub - 5, sub, EdgeKind::Continuation));
        for &pc in shape.offsets {
            assert!(!shape.permits(0, pc, EdgeKind::Jump));
            assert!(!shape.permits(23, pc, EdgeKind::Taken));
            assert!(!shape.permits(41, pc, EdgeKind::Continuation));
            assert!(!shape.permits(sub - 5, pc, EdgeKind::Fallthrough));
        }
    }
}

// Exercise the real decoder and predecessor graph, with a checked page probe
// at 0x1100. Both size guards may skip their own subtraction.
fn two_adjustments() -> Vec<u8> {
    use split_fixture::{CODE, PDATA};
    let mut file = handler_replay_file(false);
    let mut body = guarded_probe(false);
    body[24] = 33;
    body[51..55].copy_from_slice(&(256i32 - 55).to_le_bytes());
    body.extend([0x41, 0xb8, 0, 4, 0, 0, 0x45, 0x85, 0xc0, 0x74, 1, 0xc3]);
    let mut second = guarded_probe(true);
    second.splice(13..19, [0x49, 0x3b, 0xc0]);
    second[21] = 40;
    second[55..59].copy_from_slice(&(256i32 - 70 - 59).to_le_bytes());
    body.extend(second);
    body.push(0xc3);
    file[CODE..CODE + body.len()].copy_from_slice(&body);
    file[0x124..0x128].copy_from_slice(&12u32.to_le_bytes());
    file[PDATA + 4..PDATA + 8].copy_from_slice(&(0x1000 + body.len() as u32).to_le_bytes());
    file[PDATA + 0x40..PDATA + 0x44].copy_from_slice(&[1, 0, 0, 0]);
    file
}

#[test]
fn checkpoint_multiple_probes_require_complete_evidence() {
    use split_fixture::CODE;
    let check = |file: &[u8]| {
        let a = Analyzer::new(file).ok()?;
        let g = a.at(0x1000).ok()?;
        assert!(g.issues.is_empty());
        bounded_adjustments(&a, &g, 0x1000)
    };
    let file = two_adjustments();
    assert_eq!(check(&file), Some(BTreeSet::from([0x1037, 0x1081])));
    for (at, value) in [
        (3, 8),
        (70 + 3, 8),
        (70 + 13, 0x48),
        (70 + 19, 8),
        (70 + 24, 0xd1),
        (70 + 34, 7),
        (70 + 55, 0),
        (0x100, 0x50),
    ] {
        let mut bad = file.clone();
        bad[CODE + at] = value;
        assert!(check(&bad).is_none(), "changed {at}");
    }
}

#[test]
fn checkpoint_multiple_probes_reject_limit_clobber_and_reentry() {
    use split_fixture::CODE;
    let file = two_adjustments();
    let a = Analyzer::new(&file).unwrap();
    let mut g = a.at(0x1000).unwrap();
    let check = |g: &cfg::Graph| bounded_adjustments(&a, g, 0x1000);
    assert!(check(&g).is_some());
    assert!(reaching_limit(&g, 0x1000, 0x1046, 8, &mut 0).is_none());
    let mut edge = g
        .edges()
        .find(|e| e.from_rva == 0x1043 && e.kind == EdgeKind::Taken)
        .unwrap()
        .clone();
    for target in [0x1000, 0x1037, 0x1046, 0x1081] {
        edge.from_rva = if target == 0x1046 { 0x1017 } else { 0x1081 };
        edge.target_rva = Some(target);
        g.blocks[0].edges.push(edge.clone());
        assert!(check(&g).is_none());
        g.blocks[0].edges.pop();
    }
    for replacement in [[0x45, 0x31, 0xc0], [0x41, 0xb0, 0x10]] {
        let mut bad = file.clone();
        bad[CODE + 64..CODE + 67].copy_from_slice(&replacement);
        let analyzer = Analyzer::new(&bad).unwrap();
        let graph = analyzer.at(0x1000).unwrap();
        assert!(bounded_adjustments(&analyzer, &graph, 0x1000).is_none());
    }
}

#[test]
fn checkpoint_multiple_probes_track_only_current_rsp_bytes() {
    let frame = Frame {
        saved: vec![5],
        allocation: 96,
        frame_pointer: Some(-72),
        frame_offset: 32,
        prologue: vec![],
    };
    let step = |s: outgoing::State, raw: &[u8]| {
        s.rsp_step(&frame, &volcanica_x64::decode_typed(raw, 0x1000).unwrap())
            .unwrap()
    };
    let empty = outgoing::State::default();
    let one = step(empty, &[0x83, 0x64, 0x24, 0x28, 0]);
    assert_eq!(one.written, 0xf00);
    let two = step(one, &[0x48, 0x83, 0x4c, 0x24, 0x20, 0xff]);
    assert_eq!(two.written, 0xfff);
    assert_eq!(two.meet(one).written, one.written);
    assert_eq!(step(two, &[0x48, 0x83, 0x65, 0x08, 0]).written, 0);
    assert_eq!(step(empty, &[0x83, 0x64, 0x24, 0x28, 1]).written, 0);
    assert_eq!(
        step(empty, &[0x48, 0x83, 0x4c, 0x24, 0x20, 0x7f]).written,
        0
    );
}

// Two runtime rows. Only the first calls the second. The body writes
// the fifth argument *after* the declared SizeOfProlog unless overridden.
fn fixed_setup_file(prefix: &[u8], allocation_pc: u8, body: &[u8]) -> Vec<u8> {
    use split_fixture::{CODE, PDATA, SECTION};
    let mut file = split_fixture::image();
    file[CODE..PDATA].fill(0xcc);
    file[PDATA..].fill(0);
    let mut code = prefix.to_vec();
    code.extend_from_slice(body);
    code.extend_from_slice(&[0xe8, 0x40 - code.len() as u8 - 5, 0, 0, 0]);
    code.extend_from_slice(&[0x48, 0x83, 0xc4, 56, 0xc3]);
    file[CODE..CODE + code.len()].copy_from_slice(&code);
    file[CODE + 0x40..CODE + 0x46].copy_from_slice(&[0x48, 0x8b, 0x44, 0x24, 40, 0xc3]);
    let words = [
        0x1000u32,
        0x1000 + code.len() as u32,
        0x2040,
        0x1040,
        0x1046,
        0x2050,
    ];
    file[SECTION - 240 + 116 + 3 * 8] = 24;
    for (i, n) in words.into_iter().enumerate() {
        let pos = PDATA + i * 4;
        file[pos..pos + 4].copy_from_slice(&n.to_le_bytes());
    }
    file[PDATA + 0x40..PDATA + 0x48].copy_from_slice(&[
        1,
        prefix.len() as u8,
        1,
        0,
        allocation_pc,
        0x62,
        0,
        0,
    ]);
    file[PDATA + 0x50] = 1;
    file
}

const FIFTH: &[u8] = &[0x48, 0x89, 0x4c, 0x24, 32];
const TRAILING_SETUP: &[u8] = &[
    0x48, 0x83, 0xec, 56, 0x48, 0x8b, 0x05, 0, 0, 0, 0, 0x48, 0x89, 0x44, 0x24, 32,
];
const GUARDED_SETUP: &[u8] = &[0x85, 0xc9, 0x74, 18, 0x48, 0x83, 0xec, 56];
const FLOAT_HOME: &[u8] = &[0xf2, 0x0f, 0x11, 0x44, 0x24, 8, 0x48, 0x83, 0xec, 56];

fn checked_setup_contract(file: &[u8]) -> Option<StackContract> {
    let a = Analyzer::new(file).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    compiler.callers.combined_contract(&compiler, 0x1040, 0xff)
}

#[test]
fn fixed_setup_replays_only_unverified_direct_frames() {
    for (name, file) in [
        ("physical", fixed_setup_file(TRAILING_SETUP, 4, FIFTH)),
        ("guard", fixed_setup_file(GUARDED_SETUP, 8, FIFTH)),
        ("scalar", fixed_setup_file(FLOAT_HOME, 10, FIFTH)),
    ] {
        let a = Analyzer::new(&file).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        let index = &compiler.callers;
        let before = index.relocated_contract(&compiler, 0x1040, 0xff);
        if name == "scalar" {
            // Ordinary relocation already verifies this scalar home.
            // Retain the original proof and its exact argument footprint.
            assert!(before.blocker.is_none());
            assert_eq!(before.required, [40..48]);
            assert_eq!(before.callers.len(), 1);
            assert_eq!(before.callers[0].allocation, Some(56));
            assert!(before.callers[0].missing.is_empty());
            continue;
        }
        assert_eq!(
            before.blocker,
            Some("unverified caller frame"),
            "{name} {before:?}"
        );
        let c = index
            .combined_contract(&compiler, 0x1040, 0xff)
            .unwrap_or_else(|| panic!("{name}"));
        assert_eq!(c.minimum_slots, 5);
        assert_eq!(c.required, [40..48]);
        assert_eq!(c.callers.len(), 1);
        assert_eq!(c.callers[0].allocation, Some(56));
        assert!(c.callers[0].missing.is_empty());
        assert!(c.blocker.is_none());
        assert_eq!(index.fixed_contract(0x1040, 0xff).blocker, before.blocker);
    }
}

#[test]
fn fixed_setup_rejects_incomplete_argument_or_bad_frame() {
    use split_fixture::CODE;
    for (name, file) in [
        ("setup store", fixed_setup_file(TRAILING_SETUP, 4, &[])),
        ("partial", fixed_setup_file(TRAILING_SETUP, 4, &FIFTH[1..])),
        ("offset", fixed_setup_file(TRAILING_SETUP, 5, FIFTH)),
        (
            "consumed",
            fixed_setup_file(TRAILING_SETUP, 4, &[0x48, 0x89, 0x4c, 0x24, 32, 0xff, 0xd0]),
        ),
        (
            "bypass",
            fixed_setup_file(TRAILING_SETUP, 4, &[0x74, 5, 0x48, 0x89, 0x4c, 0x24, 32]),
        ),
        (
            "unbalanced",
            fixed_setup_file(TRAILING_SETUP, 4, &[0x50, 0x48, 0x89, 0x4c, 0x24, 32]),
        ),
        ("guard enters body", {
            let mut file = fixed_setup_file(GUARDED_SETUP, 8, FIFTH);
            file[CODE + 3] = 4;
            file
        }),
        ("misplaced home", {
            let mut file = fixed_setup_file(FLOAT_HOME, 10, FIFTH);
            file[CODE + 5] = 16;
            file
        }),
    ] {
        assert!(checked_setup_contract(&file).is_none(), "{name}");
    }
}

fn fixed_cleanup_file() -> Vec<u8> {
    use split_fixture::{CODE, PDATA, SECTION};
    // Cleanup-only FH3 record. The final prologue store initializes the
    // state at RSP+40. It is not the fifth argument at RSP+32.
    let mut file = fixed_setup_file(
        &[
            0x48, 0x83, 0xec, 56, 0x48, 0xc7, 0x44, 0x24, 40, 0xfe, 0xff, 0xff, 0xff,
        ],
        4,
        FIFTH,
    );
    for (at, words) in [
        (SECTION - 240 + 112 + 8, &[0x2100u32, 40][..]),
        (PDATA + 0x48, &[0x10a0, 0x2060]),
        (
            PDATA + 0x60,
            &[0x19930522, 1, 0x2090, 0, 0, 2, 0x20a0, 40, 0, 1],
        ),
        (PDATA + 0x90, &[u32::MAX, 0]),
        (PDATA + 0xa0, &[0x1000, u32::MAX, 0x100d, 0]),
        (PDATA + 0x100, &[0x2140, 0, 0, 0x2160, 0x2140]),
        (PDATA + 0x140, &[0x2180]),
    ] {
        for (i, n) in words.iter().enumerate() {
            file[at + i * 4..at + i * 4 + 4].copy_from_slice(&n.to_le_bytes());
        }
    }
    file[PDATA + 0x40] = 0x19;
    file[PDATA + 0x160..PDATA + 0x170].copy_from_slice(b"VCRUNTIME140.dll");
    file[PDATA + 0x182..PDATA + 0x194].copy_from_slice(b"__CxxFrameHandler3");
    file[CODE + 0xa0..CODE + 0xa6].copy_from_slice(&[0xff, 0x25, 0x9a, 0x10, 0, 0]);
    file
}

#[test]
fn fixed_setup_binds_cleanup_state_and_reserves_its_slot() {
    use split_fixture::{CODE, PDATA};
    let file = fixed_cleanup_file();
    let a = Analyzer::new(&file).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let index = &compiler.callers;
    let row = a.map().lookup(0x1000).unwrap().range;
    let _ = a.relative_eh_graph(row).unwrap();
    let before = index.relocated_contract(&compiler, 0x1040, 0xff);
    assert_eq!(
        before.blocker,
        Some("unverified caller frame"),
        "{before:?}"
    );
    let c = checked_setup_contract(&file).expect("FH3 setup");
    assert_eq!(c.callers[0].allocation, Some(40));
    assert_eq!(c.callers[0].handler_rva, Some(0x10a0));
    for (at, replacement) in [
        (CODE + 8, 32),
        (CODE + 9, 0xff),
        (PDATA + 0x44, 5),
        (PDATA + 0x7c, 48),
        (CODE + 17, 40),
    ] {
        let mut bad = file.clone();
        bad[at] = replacement;
        assert!(checked_setup_contract(&bad).is_none(), "{at:#x}");
    }
}

#[test]
fn fixed_setup_reaches_final_relocation_without_changing_initial_contract() {
    let file = fixed_setup_file(TRAILING_SETUP, 4, FIFTH);
    let a = Analyzer::new(&file).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut rejected = Vec::new();
    let result =
        compiler.compile_traced(0x1040, |stage, e| rejected.push((stage, format!("{e:#}"))));
    let Ok(CompiledRange::Fixed(body)) = result else {
        panic!("expected fixed relocation: {rejected:?}");
    };
    let contract = body.input_contract.expect("verified direct caller");
    assert!(contract.blocker.is_none());
    assert_eq!(contract.required, [40..48]);
    assert!(
        rejected
            .iter()
            .any(|(stage, err)| *stage == "relocation retry"
                && err.contains("unverified caller frame")),
        "{rejected:?}"
    );
    let bad = fixed_setup_file(TRAILING_SETUP, 4, &[]);
    let a = Analyzer::new(&bad).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    assert!(compiler.compile(0x1040).is_err());
}

#[test]
fn delayed_setup_checks_saves_and_consumes_earlier_arguments() {
    use split_fixture::{CODE, PDATA};
    let mut file = fixed_setup_file(&[0x48, 0x83, 0xec, 56], 4, &[]);
    file[CODE + 4..CODE + 34].copy_from_slice(&[
        0x48, 0x89, 0x4c, 0x24, 32, // fifth argument
        0x48, 0x99, 0x48, 0xf7, 0xf9, // cqo and idiv rcx
        0x48, 0x89, 0x7c, 0x24, 48, // delayed RDI save
        0xe8, 0x28, 0, 0, 0, // call 1040
        0x48, 0x8b, 0x7c, 0x24, 48, 0x48, 0x83, 0xc4, 56, 0xc3,
    ]);
    file[PDATA + 4] = 34;
    file[PDATA + 0x40..PDATA + 0x4a].copy_from_slice(&[1, 19, 3, 0, 19, 0x74, 6, 0, 4, 0x62]);
    let replay = |f: &[u8]| {
        let a = Analyzer::new(f).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        compiler.callers.delayed_sites(&compiler, 0x1000, 0x1040)
    };
    let result = replay(&file).unwrap();
    assert_eq!(result.capacity, 48);
    assert!(result.covers_site(0x1013, 5, 0xff));
    file[CODE + 9..CODE + 14].copy_from_slice(&[0xe8, 0x32, 0, 0, 0]);
    let result = replay(&file).unwrap();
    assert!(result.covers_site(0x1009, 5, 0xff));
    assert!(!result.covers_site(0x1013, 5, 0xff));
    file[CODE + 18] = 40;
    assert!(replay(&file).is_none());
}

#[test]
fn primary_site_requires_a_complete_verified_chain() {
    use split_fixture::{CODE, PDATA};
    let mut file = chained_exit_file();
    file[CODE + 8..CODE + 20].copy_from_slice(&[
        0x48, 0x89, 0x4c, 0x24, 32, 0xe8, 0x2e, 0, 0, 0, // call 1040 from the primary
        0xeb, 0, // enter the child for the restored exit
    ]);
    file[PDATA + 4] = 20;
    file[PDATA + 12] = 20;
    file.copy_within(PDATA..PDATA + 12, PDATA + 0x54);
    let replay = |f: &[u8], external: bool| {
        let a = Analyzer::new(f).unwrap();
        let mut compiler = RangeCompiler::new(&a).unwrap();
        if external {
            compiler.callers.materialized.insert(0x1014);
        }
        compiler.callers.delayed_sites(&compiler, 0x1000, 0x1040)
    };
    assert!(replay(&file, false).is_none()); // indirect tail
    file[CODE + 25] = 0xc3;
    file[CODE + 26] = 0xcc;
    file[PDATA + 16] = 26;
    assert!(replay(&file, false).unwrap().covers_site(0x100d, 5, 0xff));
    assert!(replay(&file, true).is_none());
    file[CODE + 23] = 32; // unmatched release in the child
    assert!(replay(&file, false).is_none());
}

#[test]
fn fixed_replay_requires_a_complete_constant_write_at_each_site() {
    const SUB: &[u8] = &[0x48, 0x83, 0xec, 56];
    const CLEAR: &[u8] = &[0x48, 0x83, 0x64, 0x24, 32, 0];
    const SET: &[u8] = &[0x48, 0x83, 0x4c, 0x24, 32, 0xff];
    let check = |body: &[u8]| {
        let file = fixed_setup_file(SUB, 4, body);
        let a = Analyzer::new(&file).unwrap();
        let index = CallerIndex::build(&a).unwrap();
        let result = index.fixed_constant_contract(0x1040, 0xff);
        assert_eq!(
            index.fixed_contract(0x1040, 0xff).blocker,
            Some("missing outgoing bytes")
        );
        assert_eq!(result.minimum_slots, 5);
        assert_eq!(result.required, [40..48]);
        result
    };
    for body in [CLEAR, SET] {
        let c = check(body);
        assert!(c.blocker.is_none() && c.callers[0].missing.is_empty());
    }
    let mut partial = CLEAR.to_vec();
    partial[0] = 0x40; // only the low dword
    assert!(check(&partial).blocker.is_some());
    let mut dependent = CLEAR.to_vec();
    dependent[5] = 1; // one bit still depends on the previous value
    assert!(check(&dependent).blocker.is_some());
    let mut skipped = vec![0x85, 0xc9, 0x74, 6];
    skipped.extend_from_slice(CLEAR);
    assert!(check(&skipped).blocker.is_some());
    let mut two = CLEAR.to_vec();
    two.extend_from_slice(&[0xe8, 0x31, 0, 0, 0]); // first call consumes the store
    let c = check(&two);
    assert_eq!(c.callers.len(), 2);
    assert_eq!(c.blocker, Some("missing outgoing bytes"));
    two.extend_from_slice(SET);
    let c = check(&two);
    assert!(c.blocker.is_none() && c.callers.iter().all(|s| s.missing.is_empty()));
}

#[test]
fn constant_retry_preserves_an_existing_paired_read() {
    // AND [rsp+32],0 supplies a complete fifth argument. A previous
    // successful paired proof must still win over the constant retry.
    let file = fixed_setup_file(&[0x48, 0x83, 0xec, 56], 4, &[0x48, 0x83, 0x64, 0x24, 32, 0]);
    let a = Analyzer::new(&file).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut alternative = compiler.callers.stack_contract(0x1040, 0xff);
    assert_eq!(alternative.blocker, Some("missing outgoing bytes"));
    constant_arguments(&a, &mut alternative).unwrap();
    assert!(alternative.blocker.is_none());
    assert_eq!(alternative.required, [40..48]);

    let CompiledRange::Fixed(body) = compiler.compile(0x1040).unwrap() else {
        panic!("expected the original fixed product");
    };
    let contract = body.input_contract.unwrap();
    assert!(contract.blocker.is_none() && contract.required.is_empty());
    assert_eq!(contract.minimum_slots, 5);
    let [read] = body.paired_reads.as_slice() else {
        panic!("expected one paired incoming read");
    };
    assert_eq!(
        (read.source_rva, read.entry_offset, read.bytes),
        (0x1040, 40, 8)
    );
    assert!(read.read && !read.write);
}
