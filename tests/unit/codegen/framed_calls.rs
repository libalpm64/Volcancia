use super::*;
use volcanica_x64::decode_typed;

#[test]
fn cross_range_requires_exact_transfer_evidence() {
    use cfg::{EdgeKind::*, Resolution::*};
    let mut last = cfg::Located {
        rva: 100,
        instruction: decode_typed(&[0x75, 8], 100).unwrap(),
    };
    let mut edge = cfg::Edge {
        from_rva: 100,
        kind: Taken,
        target_rva: Some(110),
        resolution: OtherRange,
        target_owner_rva: Some(110),
        slot_rva: None,
    };
    assert_eq!(boundary(&last, &edge, 102), Some(110));
    edge.target_rva = Some(111);
    assert_eq!(boundary(&last, &edge, 102), None);
    edge.target_rva = Some(102);
    edge.kind = Fallthrough;
    edge.resolution = RangeEnd;
    assert_eq!(boundary(&last, &edge, 102), Some(102));
    assert_eq!(boundary(&last, &edge, 103), None);
    last.instruction = decode_typed(&[0xff, 0xe0], 100).unwrap();
    edge.kind = Jump;
    edge.resolution = OtherRange;
    assert_eq!(boundary(&last, &edge, 102), None);
}

#[test]
fn private_bytes_require_all_paths_and_stop_at_calls() {
    let frame = Frame {
        saved: vec![],
        allocation: 128,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(-68);
    let read = decode_typed(&[0x48, 0x8b, 0x01], 0).unwrap().operands[1];
    let mut a = Inputs::default();
    a.write(&frame, -68, -60);
    assert!(a.covers(&state, read));
    let mut b = Inputs::default();
    b.write(&frame, -68, -61);
    assert!(a.intersect(&b));
    assert!(!a.covers(&state, read));
    a.write(&frame, -61, -60);
    assert!(a.covers(&state, read));
    a.observe(&frame, &decode_typed(&[0xe8, 0, 0, 0, 0], 0).unwrap());
    assert!(!a.covers(&state, read));
    state[1] = Origin::Stack(-128);
    a.write(&frame, -128, -120);
    assert!(!a.covers(&state, read));
}

#[test]
fn callee_operands_include_implicit_registers_and_index() {
    let independent = |code: &[u8], tracked: usize| {
        let mut state = [Origin::Other; 16];
        state[tracked] = Origin::Stack(-40);
        independent_operands(&decode_typed(code, 0).unwrap(), &state)
    };
    let mul = &[0x48, 0xf7, 0xe3]; // mul rbx
    assert!(independent(mul, 1));
    for r in [0, 2, 3] {
        assert!(!independent(mul, r));
    }
    let scalar = &[0xf2, 0x0f, 0x10, 0x04, 0x8b]; // movsd xmm0,[rbx+rcx*4]
    assert!(independent(scalar, 6));
    for r in [1, 3] {
        assert!(!independent(scalar, r));
    }
    assert!(!independent(&[0xa5], 6)); // string MOVSD
    let compare = &[0xf0, 0x48, 0x0f, 0xb1, 0x0b]; // lock cmpxchg [rbx],rcx
    assert!(independent(compare, 6));
    for r in [0, 1, 3] {
        assert!(!independent(compare, r));
    }
}

#[test]
fn incoming_homes_need_exact_stores_and_exclude_unwind_slots() {
    let mut frame = Frame {
        saved: vec![],
        allocation: 56,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: decode_typed(bytes, rva).unwrap(),
    };
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(8);
    let read = decode_typed(&[0x48, 0x8b, 0x01], 0).unwrap().operands[1];
    let half = decode_typed(&[0x8b, 0x01], 0).unwrap().operands[1];
    let prefix = [
        loc(0, &[0x89, 0x4c, 0x24, 8]),
        loc(4, &[0x53]),
        loc(5, &[0x48, 0x89, 0x54, 0x24, 16]),
    ];
    let mut facts = Inputs::from_prefix(&frame, &prefix);
    assert!(facts.covers(&state, half));
    assert!(!facts.covers(&state, read));
    state[1] = Origin::Stack(16);
    assert!(!facts.covers(&state, read));
    state[1] = Origin::Stack(8);
    let store = decode_typed(&[0x48, 0x89, 0x4c, 0x24, 64], 0).unwrap();
    facts.observe(&frame, &store);
    assert!(facts.covers(&state, read));
    assert!(facts.intersect(&Inputs::from_prefix(&frame, &prefix)));
    assert!(!facts.covers(&state, read));
    for end_offset in [0, 4] {
        frame.prologue = vec![Code {
            end_offset,
            op: Operation::Save {
                register: 3,
                offset: 64,
            },
        }];
        let mut blocked = Inputs::from_prefix(&frame, &prefix);
        blocked.observe(&frame, &store);
        assert!(!blocked.covers(&state, half));
    }
    frame.prologue.clear();
    for (lo, hi) in [(0, 8), (7, 15), (33, 41), (40, 48)] {
        let mut blocked = Inputs::default();
        blocked.write(&frame, lo, hi);
        assert!(blocked.0.is_empty());
    }
}

#[test]
fn vector_conversion_checks_pointer_inputs_even_when_destination_is_xmm() {
    let mut state = [Origin::Other; 16];
    state[3] = Origin::Stack(8);
    for (code, valid) in [
        (&[0x0f, 0x5a, 0xce][..], true),
        (&[0x0f, 0x5a, 0x0b], false),
        (&[0x0f, 0x5a, 0x0a], true),
        (&[0x0f, 0x5a, 0x0c, 0xda], false),
    ] {
        assert_eq!(
            independent_operands(&decode_typed(code, 0).unwrap(), &state),
            valid
        );
    }
}

#[test]
fn arithmetic_sources_require_exact_private_bytes() {
    let frame = Frame {
        saved: vec![],
        allocation: 104,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(-64);
    let mut inputs = Inputs::default();
    inputs.write(&frame, -64, -60);
    let check = |bytes: &[u8]| inputs.arithmetic_read(&state, &decode_typed(bytes, 0).unwrap());
    assert!(check(&[0xf3, 0x0f, 0x59, 0x01])); // mulss xmm0,[rcx]
    assert!(check(&[0x03, 0x01])); // add eax,[rcx]
    assert!(!check(&[0x03, 0x09])); // add ecx,[rcx]
    assert!(!check(&[0x01, 0x01])); // add [rcx],eax
    assert!(!check(&[0x48, 0x03, 0x01])); // add rax,[rcx]
    assert!(!check(&[0x0f, 0x59, 0x01])); // mulps xmm0,[rcx]
    assert!(!check(&[0xf3, 0x0f, 0x59, 0x41, 1])); // mulss xmm0,[rcx+1]
}

#[test]
fn nested_call_keeps_only_checked_ancestor_initialization() {
    let frame = Frame {
        saved: vec![],
        allocation: 128,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(-72);
    let read = decode_typed(&[0x48, 0x8b, 0x01], 0).unwrap().operands[1];
    let mut inherited = Inputs::default();
    inherited.write(&frame, -72, -70);
    let mut local = inherited.clone();
    local.write(&frame, -70, -68);
    let mut writes = Inputs::default();
    writes.write(&frame, -68, -64);
    let mut unchecked = local.clone();
    unchecked.resume(&inherited, &writes, false);
    assert!(!unchecked.covers(&state, read));
    local.resume(&inherited, &writes, true);
    assert!(local.covers(&state, read));
    assert!(!writes.covers(&state, read));
    // A bypass path missing the local store must revoke the proof.
    assert!(local.intersect(&unchecked));
    assert!(!local.covers(&state, read));
}

#[test]
fn closed_stack_footprint_keeps_only_disjoint_initialized_bytes() {
    let frame = Frame {
        saved: vec![],
        allocation: 216,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let read = decode_typed(&[0x48, 0x8b, 0x01], 0).unwrap().operands[1];
    let tracked = |at| {
        let mut state = [Origin::Other; 16];
        state[1] = Origin::Stack(at);
        state
    };
    let mut init = Inputs::default();
    init.write(&frame, -104, -56);
    init.write(&frame, -40, -32);
    init.write(&frame, 8, 16);
    let clean = [Origin::Other; 16];
    for (limit, regs, local, home) in [
        (Some(128), clean, true, true),
        (None, clean, false, true),
        (Some(224), clean, false, true),
        (Some(128), tracked(-88), false, false),
    ] {
        let mut facts = init.clone();
        facts.after_call(&frame, &regs, limit);
        assert!(!facts.covers(&tracked(-92), read));
        assert!(!facts.covers(&tracked(-40), read));
        assert_eq!(facts.covers(&tracked(-88), read), local);
        assert_eq!(facts.covers(&tracked(-65), read), local);
        assert_eq!(facts.covers(&tracked(8), read), home);
    }
}

#[test]
fn allocator_contract_checks_module_and_consumed_registers() {
    let mut state = [Origin::Other; 16];
    state[9] = Origin::Stack(-64);
    let malloc = "api-ms-win-crt-heap-l1-1-0.dll!malloc";
    assert!(independent_allocation(malloc, &state));
    assert!(!independent_allocation("alternate.dll!malloc", &state));
    assert!(!independent_allocation("ucrtbase.dll!Malloc", &state));
    assert!(!independent_allocation("ucrtbase.dll!realloc", &state));
    state[8] = Origin::Mixed;
    assert!(!independent_allocation(
        "UCRTBASE.dll!_aligned_offset_malloc",
        &state
    ));
    assert!(independent_allocation(
        "UCRTBASE.dll!_aligned_malloc",
        &state
    ));
    state[2] = Origin::Stack(8);
    assert!(!independent_allocation("msvcrt.dll!calloc", &state));
    assert!(independent_allocation(malloc, &state));
    state[1] = Origin::Stack(-16);
    assert!(!independent_allocation(malloc, &state));
}

#[test]
fn import_signatures_exclude_lookalikes_and_output_parameters() {
    let state = [Origin::Stack(-72); 16];
    for valid in [
        "api-ms-win-crt-utility-l1-1-0.dll!rand",
        "KERNEL32.dll!GetCurrentThreadId",
        "baselib.dll!?Baselib_Thread_GetCurrentThreadId@il2cpp_baselib@@YA_JXZ",
    ] {
        assert!(independent_import(valid, &state));
    }
    for invalid in [
        "user.dll!rand",
        "ucrtbase.dll!rand_s",
        "kernel32.dll!QueryPerformanceCounter",
        "kernel32.dll!getcurrentthreadid",
        "baselib.dll!?Baselib_Thread_GetCurrentThreadId@il2cpp_baselib@@YA_JPEAX@Z",
        "ucrtbase.dll!malloc",
    ] {
        assert!(!independent_import(invalid, &state));
    }
}

#[test]
fn bounded_projection_requires_matching_bit_and_word_indices() {
    let projection = |bytes: &[u8]| {
        let mut code = Vec::new();
        let mut at = 0;
        while at < bytes.len() {
            let instruction = decode_typed(&bytes[at..], at as u32).unwrap();
            let len = instruction.len;
            code.push(cfg::Located {
                rva: at as u32,
                instruction,
            });
            at += usize::from(len);
        }
        super::super::origins::projection(&code)
    };
    let code = [
        0x49, 0xc1, 0xe8, 12, // SHR R8,12
        0x41, 0x81, 0xe0, 0xff, 0xff, 0x1f, 0, // AND R8D,0x1fffff
        0x44, 0x89, 0xc0, // MOV EAX,R8D
        0x48, 0xc1, 0xe8, 6, 0x41, 0x83, 0xe0, 63, 0x48, 0x8d, 0x14,
        0xc1, // LEA RDX,[RCX+RAX*8]
        0x0f, 0x0d, 0x0a, // PREFETCHW [RDX]
    ];
    assert_eq!(projection(&code), Some((8, 1, 22, 0x3ffff)));
    for (at, value) in [
        (3, 0),
        (3, 64),
        (13, 0xc1),
        (17, 5),
        (21, 64),
        (25, 0x81),
        (28, 0x09),
    ] {
        let mut bad = code;
        bad[at] = value;
        assert!(projection(&bad).is_none(), "{at}");
    }
    assert!(projection(&code[..26]).is_none());
    let mut signed = code.to_vec();
    signed.splice(4..11, [0x41, 0x83, 0xe0, 0xff]);
    assert!(projection(&signed).is_none());
}

#[test]
fn borrowed_bytes_are_intersected_without_exporting_literals_or_writes() {
    let mut a = Inputs::default();
    a.0.insert(-1, 0xffff);
    a.1.insert(-64, 3);
    let mut b = Inputs::default();
    b.0.insert(-1, 0xff00);
    let mut returned = None;
    for known in [&a, &b] {
        Summary::merge(&mut returned, Origin::Other, &Inputs::default(), known);
    }
    let r = returned.as_ref().unwrap();
    assert_eq!(r.initialized.0, b.0);
    assert!(r.writes.0.is_empty() && r.initialized.1.is_empty());
    Summary::merge(
        &mut returned,
        Origin::Other,
        &Inputs::default(),
        &Inputs::default(),
    );
    assert!(returned.unwrap().initialized.0.is_empty());
}

#[test]
fn checked_arguments_invalidate_the_exposed_region() {
    let frame = Frame {
        saved: vec![],
        allocation: 216,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    for (reg, origin, local, home) in [
        (1, Origin::Stack(-88), false, true),
        (2, Origin::Stack(8), true, false),
        (8, Origin::Stack(32), true, false),
        (9, Origin::Stack(-64), false, true),
        (0, Origin::Stack(8), false, false),
        (10, Origin::Stack(-88), false, false),
        (11, Origin::Stack(8), false, false),
        (1, Origin::Stack(0), false, false),
        (1, Origin::Stack(40), false, false),
        (3, Origin::Stack(-88), true, true),
    ] {
        let mut state = [Origin::Other; 16];
        state[reg] = origin;
        let mut facts = Inputs::default();
        facts.write(&frame, -88, -64);
        facts.write(&frame, 8, 16);
        facts.1.insert(-88, 7);
        facts.retain_regions(&frame, Retained::for_call(&state, true), Some(128));
        assert_eq!(facts.0.contains_key(&0), home);
        assert_eq!(facts.objects().next().is_some(), local);
        assert!(facts.1.is_empty());
    }
}

#[test]
fn partial_argument_setup_requires_every_upper_bit_use_to_be_dead() {
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(-64);
    let check = |init: &[u8], code: &[u8], mut budget| {
        narrow_argument(
            &decode_typed(init, 0).unwrap(),
            &state,
            0,
            &mut budget,
            |pc| decode_typed(code.get(pc as usize..)?, pc).ok(),
        )
    };
    let cl = &[0xb1, 1];
    assert_eq!(check(cl, &[0x0f, 0xb6, 0xc1, 0xc3], 4), Some(1));
    assert_eq!(check(cl, &[0x0f, 0xbe, 0xc1, 0xc3], 4), Some(1));
    assert_eq!(
        check(&[0x66, 0xb9, 1, 0], &[0x0f, 0xb7, 0xc1, 0xc3], 4),
        Some(1)
    );
    assert_eq!(check(cl, &[0x0f, 0xb7, 0xc1, 0xc3], 4), None);
    assert_eq!(check(cl, &[0x48, 0x8b, 0x01, 0xc3], 4), None);
    assert_eq!(check(cl, &[0x75, 1, 0xc3, 0x48, 0x89, 0xc8, 0xc3], 8), None);
    assert_eq!(check(cl, &[0x75, 1, 0xc3, 0xc3], 8), Some(1));
    assert_eq!(check(cl, &[0xff, 0xd0], 8), None);
    assert_eq!(check(cl, &[0xc3], 0), None);
    assert_eq!(check(&[0xb5, 1], &[0xc3], 8), None);
}

#[test]
fn callee_update_needs_all_bytes_and_an_independent_source() {
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(-64);
    let mut facts = Inputs::default();
    facts.0.insert(-1, 0x7f);
    let add = decode_typed(&[0x48, 0x01, 0x11], 0).unwrap();
    assert!(!facts.initialized_update(&state, &add));
    facts.0.insert(-1, 0xff);
    assert!(facts.initialized_update(&state, &add));
    assert!(facts.initialized_update(&state, &decode_typed(&[0x48, 0xff, 0x01], 0).unwrap()));
    assert!(facts.initialized_update(&state, &decode_typed(&[0x48, 0x83, 0x29, 1], 0).unwrap()));
    state[2] = Origin::Stack(-56);
    assert!(!facts.initialized_update(&state, &add));
    assert!(!facts.initialized_update(&state, &decode_typed(&[0x48, 0xff, 0x41, 1], 0).unwrap()));
    assert!(
        !facts.initialized_update(&state, &decode_typed(&[0xf0, 0x48, 0xff, 0x01], 0).unwrap())
    );
}

#[test]
fn aggregate_tail_requires_an_initialized_anchor_and_no_gap() {
    let frame = Frame {
        saved: vec![],
        allocation: 216,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut facts = Inputs::default();
    facts.write(&frame, -88, -64);
    facts.write(&frame, -63, -56);
    facts.1.insert(-65, 42);
    let mut overlap = facts.clone();
    overlap.after_call(&frame, &[Origin::Other; 16], Some(136));
    assert!(overlap.0.is_empty());
    facts.after_call(&frame, &[Origin::Other; 16], Some(128));
    assert_eq!(facts.0, BTreeMap::from([(-2, u64::MAX << 40)]));
    assert!(facts.1.is_empty());
}

#[test]
fn checked_returns_distinguish_preserved_initialization_from_output() {
    let mut result = None;
    let mut inherited = Inputs::default();
    inherited.0.insert(-1, 0b111);
    inherited.1.insert(-64, 42);
    let mut path = inherited.clone();
    path.0.insert(-1, 0b101);
    let mut writes = Inputs::default();
    writes.0.insert(-1, 0b001);
    Summary::merge(&mut result, Origin::Other, &writes, &inherited);
    Summary::merge(&mut result, Origin::Other, &Inputs::default(), &path);
    let summary = result.unwrap();
    assert!(summary.writes.0.is_empty());
    assert_eq!(summary.initialized.0, path.0);
    assert!(summary.initialized.1.is_empty());
}

#[test]
fn image_word_proof_is_local_to_the_exact_address_and_live_register() {
    let decode = |bytes: &[u8]| decode_typed(bytes, 0).unwrap();
    let mut word = Some(2);
    for bytes in [
        &[0x0f, 0x0d, 0x0a][..],
        &[0x48, 0x8b, 0x02],
        &[0x48, 0x89, 0xc1],
        &[0x4c, 0x0f, 0xab, 0xc1],
        &[0xf0, 0x48, 0x0f, 0xb1, 0x0a],
        &[0x75, 0xf0],
    ] {
        word = next_word(word, &decode(bytes));
        assert_eq!(word, Some(2));
    }
    let op = decode(&[0xf0, 0x48, 0x0f, 0xb1, 0x0a]);
    assert!(image_exchange(word, &op));
    assert!(!image_exchange(None, &op));
    assert!(!image_exchange(Some(1), &op));
    assert!(!image_exchange(
        word,
        &decode(&[0xf0, 0x48, 0x0f, 0xb1, 0x4a, 1])
    ));
    assert!(!image_exchange(
        word,
        &decode(&[0xf0, 0x48, 0x0f, 0xb1, 0x0c, 0x02])
    ));
    assert_eq!(next_word(Some(0), &op), None);
    for bytes in [
        &[0x89, 0xca][..],
        &[0xb2, 1],
        &[0xe8, 0, 0, 0, 0],
        &[0x48, 0x83, 0xc2, 8],
    ] {
        assert_eq!(next_word(word, &decode(bytes)), None);
    }
}

#[test]
fn closed_call_boundary_preserves_only_exact_private_bytes() {
    let frame = Frame {
        saved: vec![],
        allocation: 216,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut facts = Inputs::default();
    facts.write(&frame, -92, -84);
    facts.write(&frame, -67, -61);
    facts.write(&frame, -60, -56);
    facts.write(&frame, 8, 12);
    facts.1.insert(-60, 7);
    let clean = [Origin::Other; 16];
    let mut unknown = facts.clone();
    unknown.apply_boundary(&frame, Retained::for_call(&clean, false), None, false);
    assert_eq!(unknown.0, BTreeMap::from([(0, 0xf00)]));
    for n in [32, 64, 120, 128, 136, 152, 160, 216] {
        let mut out = facts.clone();
        out.apply_boundary(&frame, Retained::for_call(&clean, true), Some(n), false);
        assert!(out.1.is_empty());
        for byte in -216i32..40 {
            let has = |v: &Inputs| {
                v.0.get(&(byte >> 6))
                    .is_some_and(|word| word & (1u64 << (byte & 63)) != 0)
            };
            assert_eq!(
                has(&out),
                byte >= n - 216 + 8 && has(&facts),
                "boundary {n} byte {byte}"
            );
        }
    }
    let mut exposed = clean;
    exposed[1] = Origin::Stack(-60);
    facts.apply_boundary(&frame, Retained::for_call(&exposed, true), Some(32), false);
    assert_eq!(facts.0, unknown.0);
}

#[test]
fn nested_write_summary_does_not_export_inputs_or_lost_bytes() {
    let mut writes = Inputs::default();
    writes.0.insert(-1, 0b0011);
    let mut nested = Summary::default();
    nested.initialized.0.insert(-1, 0b1101);
    nested.writes.0.insert(-1, 0b0100);
    writes.compose_writes(&nested);
    assert_eq!(writes.0, BTreeMap::from([(-1, 0b0101)]));
    writes.compose_writes(&Summary::default());
    assert!(writes.0.is_empty());
}

#[test]
fn uncertain_registers_require_overwrite_before_dereference() {
    let at = |bytes: &[u8]| cfg::Located {
        rva: 0x1000,
        instruction: decode_typed(bytes, 0x1000).unwrap(),
    };
    let mut state = [Origin::Other; 16];
    state[0] = Origin::Stack(-40);
    assert!(super::origins::opaque_registers(
        &at(&[0x48, 0xc1, 0xe8, 12]),
        &mut state
    ));
    assert_eq!(state[0], Origin::Mixed);
    let load = at(&[0x48, 0x8b, 0x08]);
    assert!(!independent_address(load.instruction.operands[1], &state));
    assert!(!super::origins::opaque_registers(&load, &mut state));
    assert!(super::origins::opaque_registers(
        &at(&[0xb8, 7, 0, 0, 0]),
        &mut state
    ));
    assert_eq!(state[0], Origin::Other);
}

#[test]
fn private_pointer_spill_excludes_outgoing_arguments() {
    use super::super::origins::private_slot;
    let frame = Frame {
        saved: vec![],
        allocation: 104,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    assert!(private_slot(&frame, -56, 48));
    for slot in [-80, -64, -55, 0, 8, i32::MAX] {
        assert!(!private_slot(&frame, slot, 48));
    }
}

#[test]
fn precise_inputs_distinguish_overwrite_from_pointer_escape() {
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(-40);
    state[2] = Origin::Stack(-48);
    let check = |bytes: &[u8], s: &mut State| {
        independent_pattern(
            &cfg::Located {
                rva: 100,
                instruction: decode_typed(bytes, 100).unwrap(),
            },
            s,
        )
    };
    assert!(!check(&[0x0f, 0x10, 1], &mut state)); // movups xmm0,[rcx]
    assert!(!check(&[0x66, 0x48, 0x0f, 0x6e, 0xca], &mut state)); // movq xmm1,rdx
    assert!(!check(&[0x48, 0x89, 0x10], &mut state)); // mov [rax],rdx
    assert!(check(&[0x0f, 0x1f, 0x01], &mut state));
    assert!(check(&[0x0f, 0x10, 0], &mut state));
    assert_eq!(state[2], Origin::Stack(-48));
    assert!(check(&[0x66, 0x48, 0x0f, 0x7e, 0xca], &mut state)); // movq rdx,xmm1
    assert_eq!(state[2], Origin::Other);
    assert_eq!(state[1], Origin::Stack(-40));
}

#[test]
fn memory_versions_intersect_paths_and_kill_only_written_bytes() {
    let mut graph = memory::Memory::default();
    graph.store(-68, -60);
    graph.load(-68, -60);
    let mut branch = graph.clone();
    branch.store(-66, -62);
    assert!(graph.meet(&branch));
    assert!(!graph.meet(&branch));
    assert_eq!(
        graph.uses().collect::<Vec<_>>(),
        vec![(-2, 3 << 60), (-1, 12)]
    );
    let live = BTreeMap::from([(-1, 4u64)]);
    assert_eq!(
        graph.returned(&live).uses().collect::<Vec<_>>(),
        vec![(-1, 4)]
    );
    for _ in 0..400 {
        graph.store(-65, -63);
        graph.load(-65, -64);
    }
    assert_eq!(
        graph.uses().collect::<Vec<_>>(),
        vec![(-2, 11 << 60), (-1, 12)]
    );
    assert!(graph.meet(&memory::Memory::default()));
    assert_eq!(graph.uses().count(), 0);
}

#[test]
fn interleaved_saves_preserve_only_the_explicit_argument_bytes() {
    let frame = Frame {
        saved: vec![],
        allocation: 56,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![Code {
            end_offset: 5,
            op: Operation::Save {
                register: 3,
                offset: 64,
            },
        }],
    };
    let loc = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: decode_typed(bytes, rva).unwrap(),
    };
    let saved = loc(0, &[0x48, 0x89, 0x5c, 0x24, 8]); // mov [rsp+8],rbx
    let arg = loc(5, &[0x89, 0x54, 0x24, 16]); // mov [rsp+16],edx
    let facts = Inputs::from_prefix(&frame, &[saved.clone(), arg.clone()]);
    assert_eq!(facts.0.get(&0), Some(&(15u64 << 16)));
    assert!(!separate_save(&saved.instruction, 8));
    assert!(separate_save(&saved.instruction, 16));
    let push = loc(5, &[0x57]);
    assert!(
        Inputs::from_prefix(&frame, &[saved, push, arg])
            .0
            .is_empty()
    );
}

#[test]
fn immediate_bit_update_stays_in_the_initialized_word() {
    let mut state = [Origin::Other; 16];
    state[1] = Origin::Stack(-64);
    let mut facts = Inputs::default();
    let check = |facts: &Inputs, code: &[u8]| {
        facts.initialized_update(&state, &decode_typed(code, 0).unwrap())
    };
    facts.0.insert(-1, 7);
    assert!(!check(&facts, &[0x0f, 0xba, 0x29, 11]));
    facts.0.insert(-1, 15);
    for form in [0x29, 0x31, 0x39] {
        assert!(check(&facts, &[0x0f, 0xba, form, 31]));
        assert!(!check(&facts, &[0x0f, 0xba, form, 32]));
    }
    assert!(!check(&facts, &[0x0f, 0xab, 0x11]));
    assert!(!check(&facts, &[0xf0, 0x0f, 0xba, 0x29, 11]));
}

fn word_setup(middle: &[u8]) -> Vec<cfg::Located> {
    let bytes = [&[0x49, 0x63, 0xc0][..], middle, &[0x4c, 0x8d, 0x3c, 0x42]].concat();
    let mut pc = 0;
    let mut code = vec![];
    while pc < bytes.len() {
        let instruction = decode_typed(&bytes[pc..], pc as u32).unwrap();
        let rva = pc as u32;
        pc += usize::from(instruction.len);
        code.push(cfg::Located { rva, instruction });
    }
    code
}

#[test]
fn counted_local_words_require_exact_initialized_bytes() {
    // movsxd rax,r8d / mov ebp,[rdi] / and dword [rdi],0 / lea r15,[rdx+rax*2]
    let code = word_setup(&[0x8b, 0x2f, 0x83, 0x27, 0]);
    let mut state = [Origin::Other; 16];
    let base = Origin::Stack(-56);
    state[2] = base;
    for n in 0..=3 {
        assert_eq!(
            word_endpoint(&code, &state, base, n),
            Some((15, Origin::Stack(-56 + 2 * i32::from(n))))
        );
    }
    let mut known = Inputs::default();
    known.0.insert(-1, 0x3f << 8);
    let read = decode_typed(&[0x45, 0x0f, 0xb7, 0x06], 0).unwrap();
    state[15] = Origin::Stack(-50);
    let cmp = cfg::Located {
        rva: 0,
        instruction: decode_typed(&[0x4d, 0x3b, 0xf7], 0).unwrap(),
    };
    let jne = cfg::Located {
        rva: 3,
        instruction: decode_typed(&[0x75, 0], 3).unwrap(),
    };
    let guard = [cmp, jne];
    for at in [-56, -54, -52, -50] {
        state[14] = Origin::Stack(at);
        assert_eq!(home_comparison(&guard, &state), Some(at != -50));
        assert_eq!(known.covers(&state, read.operands[1]), at != -50);
    }
    state[14] = Origin::Stack(-52);
    known.0.insert(-1, 0x1f << 8);
    assert!(!known.covers(&state, read.operands[1]));
}

#[test]
fn counted_local_words_reject_stale_or_mismatched_bounds() {
    let mut state = [Origin::Other; 16];
    let base = Origin::Stack(-56);
    state[2] = base;
    for op in [
        &[0x8b, 0x07][..],
        &[0x44, 0x8b, 0x07],
        &[0x8b, 0x17],
        &[0x41, 0xb0, 1],
        &[0xe8, 0, 0, 0, 0],
    ] {
        assert!(word_endpoint(&word_setup(op), &state, base, 3).is_none());
    }
    let mut gap = word_setup(&[]);
    gap[1].rva += 1;
    assert!(word_endpoint(&gap, &state, base, 3).is_none());
    let code = word_setup(&[]);
    assert!(word_endpoint(&code, &state, Origin::Stack(-54), 3).is_none());
    state[2] = Origin::Stack(-4);
    assert!(word_endpoint(&code, &state, state[2], 3).is_none());
    state[2] = base;
    state[8] = Origin::Mixed;
    assert!(word_endpoint(&code, &state, base, 3).is_none());
}

fn call_code(bytes: &[u8]) -> Vec<cfg::Located> {
    let mut pc = 0;
    let mut out = vec![];
    while (pc as usize) < bytes.len() {
        let instruction = decode_typed(&bytes[pc as usize..], pc).unwrap();
        let next = pc + u32::from(instruction.len);
        out.push(cfg::Located {
            rva: pc,
            instruction,
        });
        pc = next;
    }
    out
}

#[test]
fn counted_home_bytes_require_live_length_and_initialized_reads() {
    let mut state = [Origin::Other; 16];
    state[2] = Origin::Stack(8);
    state[14] = Origin::Stack(8);
    let setup = call_code(&[0x49, 0x63, 0xe8, 0x48, 0x03, 0xea]); // movsxd rbp,r8d / add rbp,rdx
    let base = state[2];
    assert!(preserves_count(&setup[0].instruction));
    for n in 0..=32 {
        assert_eq!(
            byte_endpoint(&setup, &state, base, n),
            Some((5, Origin::Stack(8 + i32::from(n))))
        );
    }
    assert_eq!(byte_endpoint(&setup, &state, base, 33), None);
    assert_eq!(byte_endpoint(&setup, &state, Origin::Stack(9), 3), None);
    let mut gap = setup.clone();
    gap[1].rva += 1;
    assert_eq!(byte_endpoint(&gap, &state, base, 3), None);
    for op in [
        &[0x41, 0xb0, 1][..],
        &[0x45, 0x31, 0xc0],
        &[0xe8, 0, 0, 0, 0],
        &[0x41, 0x58],
    ] {
        assert!(!preserves_count(&decode_typed(op, 0).unwrap()));
    }
    let equal = call_code(&[0x49, 0x3b, 0xee, 0x74, 0]);
    let more = call_code(&[0x49, 0x3b, 0xee, 0x75, 0]);
    state[5] = Origin::Stack(11);
    let mut known = Inputs::default();
    known.0.insert(0, 7 << 8);
    let load = decode_typed(&[0x41, 0x8a, 0x16], 0).unwrap(); // mov dl,[r14]
    for at in 8..=11 {
        state[14] = Origin::Stack(at);
        assert_eq!(home_comparison(&equal, &state), Some(at == 11));
        assert_eq!(home_comparison(&more, &state), Some(at != 11));
        assert_eq!(known.covers(&state, load.operands[1]), at != 11);
    }
    state[14] = Origin::Mixed;
    assert_eq!(home_comparison(&equal, &state), None);
    assert!(!known.covers(&state, load.operands[1]));
    state[14] = Origin::Stack(8);
    let check = |suffix: &[u8], mut budget| {
        let bytes = [&[0x41, 0x8a, 0x16][..], suffix].concat();
        narrow_argument(&load, &state, 3, &mut budget, |pc| {
            decode_typed(bytes.get(pc as usize..)?, pc).ok()
        })
    };
    let retry = &[
        0x0f, 0xbe, 0xca, 0xc1, 0xe9, 12, 0x75, 0xf5, 0x48, 0x8b, 0x16, 0xc3,
    ];
    assert_eq!(check(retry, 16), Some(2));
    assert_eq!(check(retry, 1), None);
    assert_eq!(check(&[0x0f, 0xb6, 0xc6, 0xc3], 16), None); // DH
    assert_eq!(check(&[0x48, 0x8b, 0x02, 0xc3], 16), None); // pointer
    assert_eq!(check(&[0xc1, 0xea, 12, 0xc3], 16), None); // shr edx
    assert_eq!(check(&[0x75, 1, 0xc3, 0x48, 0x8b, 0xc2, 0xc3], 16), None);
    assert_eq!(check(&[0xe8, 0, 0, 0, 0, 0xc3], 16), None);
}

#[test]
fn scratch_copy_needs_the_entire_size_register() {
    let four = [0x41, 0xb8, 4, 0, 0, 0];
    let setup = [0x48, 0x8d, 0x54, 0x24, 0x60, 0x4c, 0x89, 0xf9];
    assert_eq!(
        copy_width(&call_code(&[&four[..], &setup].concat())),
        Some(4)
    );
    for suffix in [
        &[0x41, 0xb0, 4][..],
        &[0x49, 0xff, 0xc0],
        &[0xe8, 0, 0, 0, 0],
        &[0x75, 0],
        &[0x45, 0x31, 0xc0],
    ] {
        assert_eq!(copy_width(&call_code(&[&four[..], suffix].concat())), None);
    }
    assert_eq!(copy_width(&call_code(&setup)), None);
    assert_eq!(copy_width(&call_code(&[0x41, 0xb8, 4, 0, 0, 1])), None);
}

#[test]
fn scratch_copy_requires_all_paths_and_a_disjoint_destination() {
    let prefix = call_code(&[0x41, 0xb8, 4, 0, 0, 0]);
    let mut inputs = Inputs::default();
    let mut state = [Origin::Other; 16];
    state[2] = Origin::Stack(40);
    inputs.seed_incoming(15);
    assert!(inputs.scratch_source(&prefix, &state));
    let mut short = Inputs::default();
    short.seed_incoming(11);
    assert!(inputs.intersect(&short));
    assert!(!inputs.scratch_source(&prefix, &state));
    inputs.seed_incoming(4);
    for r in [0, 1, 8, 9, 10, 11] {
        state[r] = Origin::Stack(40);
        assert!(!inputs.scratch_source(&prefix, &state));
        state[r] = Origin::Other;
    }
    inputs.seed_incoming(u128::MAX);
    for (start, ok) in [
        (39, false),
        (40, true),
        (62, true),
        (132, true),
        (133, false),
        (136, false),
    ] {
        state[2] = Origin::Stack(start);
        assert_eq!(inputs.scratch_source(&prefix, &state), ok);
    }
}

#[test]
fn scratch_copy_requires_exact_runtime_import() {
    assert!(copy_import("VCRUNTIME140D.dll!memcpy"));
    assert!(copy_import("vcruntime140.dll!memcpy"));
    for name in [
        "VCRUNTIME140D.dll!memcpy_s",
        "xVCRUNTIME140.dll!memcpy",
        "VCRUNTIME140.dll!Memcpy",
        "VCRUNTIME140.dll!memmove",
        "memcpy",
    ] {
        assert!(!copy_import(name));
    }
}
