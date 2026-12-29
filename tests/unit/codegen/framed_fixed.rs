use super::*;
use volcanica_x64::decode_typed;

#[test]
fn query_base_permits_direct_slots_only() {
    let slot = decode_typed(&[0x89, 0x45, 0xf0], 0).unwrap();
    assert!(query_instruction(&slot, true));
    assert!(!query_instruction(&slot, false));
    let indexed = decode_typed(&[0x89, 0x44, 0x85, 0xf0], 0).unwrap();
    assert!(!query_instruction(&indexed, true));
    let address = decode_typed(&[0x48, 0x8d, 0x45, 0xf0], 0).unwrap();
    assert!(!query_instruction(&address, true));
}

#[test]
fn only_entry_captures_can_bypass_the_repeat_screen() {
    for bytes in [[0x48, 0x89, 0xe0], [0x49, 0x89, 0xe3], [0x48, 0x89, 0xe7]] {
        assert!(!external_repeat_frame(&decode_typed(&bytes, 0).unwrap()));
    }
    assert!(external_repeat_frame(
        &decode_typed(&[0x48, 0x89, 0xcf], 0).unwrap()
    ));
}

#[test]
fn callback_update_requires_exact_aligned_dword_and_read_mode() {
    let mut frame = Frame {
        allocation: 48,
        saved: vec![5],
        frame_pointer: Some(-16),
        frame_offset: 0,
        prologue: vec![],
    };
    let store = decode_typed(&[0x89, 0x45, 56], 0).unwrap();
    let add = decode_typed(&[0x83, 0x44, 0x24, 96, 0xff], 0).unwrap();
    assert!(paired_update(&frame, &store, 40, false));
    assert!(paired_update(&frame, &add, 40, true));
    assert!(!paired_update(&frame, &add, 40, false));
    assert!(!paired_update(&frame, &store, 48, false));
    assert!(!paired_update(&frame, &store, 40, true));
    for (code, at) in [
        (&[0x89, 0x45, 48][..], 32),
        (&[0x89, 0x45, 57], 41),
        (&[0x48, 0x89, 0x45, 56], 40),
        (&[0x89, 0x44, 0x85, 56], 40),
    ] {
        assert!(!paired_update(
            &frame,
            &decode_typed(code, 0).unwrap(),
            at,
            false
        ));
    }
    frame.frame_pointer = None;
    assert!(!paired_update(&frame, &store, 40, false));
}

#[test]
fn replay_overwrite_requires_exact_scalar_destination() {
    let frame = Frame {
        allocation: 48,
        saved: vec![5],
        frame_pointer: Some(-16),
        frame_offset: 0,
        prologue: vec![],
    };
    let mut op = Access {
        source_rva: 0,
        entry_offset: 40,
        bytes: 4,
        read: false,
        write: true,
        preserves_bytes: false,
    };
    let valid =
        |bytes: &[u8], op: &Access| scalar_store(&frame, &decode_typed(bytes, 0).unwrap(), op);
    let store = &[0x89, 0x45, 56];
    assert!(valid(store, &op));
    assert!(valid(&[0xc7, 0x44, 0x24, 96, 1, 0, 0, 0], &op));
    for bad in [
        &[0x89, 0x45, 55][..],
        &[0x89, 0x44, 0x85, 56],
        &[0x48, 0x89, 0x45, 56],
        &[0x8b, 0x45, 56],
        &[0x83, 0x45, 56, 1],
        &[0x89, 0x41, 40],
    ] {
        assert!(!valid(bad, &op));
    }
    op.read = true;
    assert!(!valid(store, &op));
    op.read = false;
    op.preserves_bytes = true;
    assert!(!valid(store, &op));
    op.preserves_bytes = false;
    op.bytes = 2;
    assert!(!valid(store, &op));
}

fn indirect(bytes: &[u8]) -> cfg::Located {
    cfg::Located {
        rva: 0x1040,
        instruction: decode_typed(bytes, 0x1040).unwrap(),
    }
}

fn call_frame() -> Frame {
    Frame {
        allocation: 64,
        saved: vec![5],
        frame_pointer: Some(-24),
        frame_offset: 0,
        prologue: vec![],
    }
}

#[test]
fn call_slot_uses_established_frame_bias() {
    let mut frame = call_frame();
    let rbp = indirect(&[0xff, 0x55, 0xf8]);
    let rsp = indirect(&[0xff, 0x54, 0x24, 40]);
    let slot = call_slot(&frame, &rbp, 4).unwrap();
    assert_eq!(slot, call_slot(&frame, &rsp, 4).unwrap());
    assert!(slot.read && !slot.write && slot.bytes == 8 && slot.entry_offset == -32);
    let arg = indirect(&[0xff, 0x55, 64]);
    assert_eq!(call_slot(&frame, &arg, 5).unwrap().entry_offset, 40);
    assert!(call_slot(&frame, &arg, 4).is_err());
    frame.frame_pointer = None;
    assert!(call_slot(&frame, &rbp, 4).is_err());
}

#[test]
fn call_slot_excludes_saves_return_and_index() {
    let frame = call_frame();
    for bytes in [
        &[0xff, 0x55, 16][..],
        &[0xff, 0x55, 24],
        &[0xff, 0x55, 28],
        &[0xff, 0x54, 0xc5, 0xf8],
        &[0xff, 0x65, 0xf8],
    ] {
        assert!(
            checked_call_slot(&frame, &indirect(bytes), 16, &[]).is_err(),
            "{bytes:x?}"
        );
    }
}

#[test]
fn call_home_needs_full_prior_argument_store() {
    let mut frame = call_frame();
    let call = indirect(&[0xff, 0x54, 0x24, 80]);
    let mut store = indirect(&[0x48, 0x89, 0x4c, 0x24, 8]);
    store.rva = 0x1000;
    let full = homes::argument(&store, None).unwrap();
    let check = |a: Access| checked_call_slot(&frame, &call, 4, &[a]).is_ok();
    assert!(check(full.clone()));
    assert!(!check(Access {
        bytes: 4,
        ..full.clone()
    }));
    assert!(!check(Access {
        entry_offset: 16,
        ..full.clone()
    }));
    assert!(!check(Access {
        source_rva: call.rva,
        ..full.clone()
    }));
    assert!(!check(Access {
        write: false,
        ..full.clone()
    }));
    assert!(call_slot(&frame, &call, 4).is_err());
    frame.prologue.push(volcanica_core::unwind::Code {
        end_offset: 3,
        op: Operation::Save {
            register: 3,
            offset: 80,
        },
    });
    assert!(checked_call_slot(&frame, &call, 4, &[full]).is_err());
}

#[test]
fn stack_extent_replays_the_whole_choice_read() {
    let frame = Frame {
        allocation: 64,
        saved: vec![],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let loc = cfg::Located {
        rva: 0x41,
        instruction: decode_typed(&[0x8b, 0x44, 0x24, 0x20], 0x41).unwrap(),
    };
    let read = |argc| access(&frame, &loc, argc, false).unwrap().unwrap();
    let mut expected = read(16);
    assert_eq!((expected.entry_offset, expected.bytes), (-32, 4));
    expected.bytes = 32;
    assert_eq!(choice_read(&frame, read(16), 28).unwrap(), expected);
    assert_eq!(choice_read(&frame, read(6), 28).unwrap(), expected);
    assert!(choice_read(&frame, read(6), 29).is_err());
    assert!(choice_read(&frame, read(6), u16::MAX).is_err());
    let mut home = read(6);
    home.entry_offset = 8;
    assert_eq!(choice_read(&frame, home.clone(), 28).unwrap().bytes, 32);
    assert!(choice_read(&frame, home.clone(), 29).is_err());
    home.write = true;
    assert!(choice_read(&frame, home, 4).is_err());
}

#[test]
fn register_copy_requires_both_saved_values_at_exit() {
    let copy = |bytes: &[&[u8]]| {
        let decoded = bytes
            .iter()
            .map(|b| decode_typed(b, 0).unwrap())
            .collect::<Vec<_>>();
        register_saved_copy(&decoded.iter().collect::<Vec<_>>())
    };
    let good: [&[u8]; 8] = [
        &[0x49, 0x89, 0xfb],
        &[0x48, 0x89, 0xcf],
        &[0x48, 0x89, 0xd1],
        &[0x49, 0x89, 0xf0],
        &[0x48, 0x89, 0xc6],
        &[0xf3, 0xa4],
        &[0x4c, 0x89, 0xc6],
        &[0x4c, 0x89, 0xdf],
    ];
    assert!(copy(&good));
    assert!(!copy(&good[..7]));
    for (index, bad) in [
        (3, &[0x49, 0x89, 0xf3][..]), // reuse R11
        (3, &[0x48, 0x89, 0xf1]),     // counter consumed by REP
        (2, &[0x48, 0x89, 0xe1]),     // expose RSP
        (2, &[0x48, 0x89, 0xcb]),     // clobber RBX
        (6, &[0x44, 0x89, 0xc6]),     // partial restoration
        (6, &[0xf3, 0xa4]),
        (5, &[0xf3, 0xaa]),
    ] {
        let mut sequence = good;
        sequence[index] = bad;
        assert!(!copy(&sequence), "{bad:x?}");
    }
}

#[test]
fn image_exchange_limits_the_return_register_and_address_form() {
    let mut op = decode_typed(&[0x87, 0x0d, 0x34, 0x12, 0, 0], 0).unwrap();
    assert!(paired_calls::extended_exchange(&op));
    op.modifier = Some("lock");
    assert!(!paired_calls::extended_exchange(&op));
    op.modifier = None;
    for reg in ["ebx", "esi", "ebp", "esp", "edi", "r12d"] {
        op.operands[1] = Operand::Register {
            name: reg,
            bits: 32,
        };
        assert!(!paired_calls::extended_exchange(&op));
    }
    op.operands[1] = Operand::Register {
        name: "rcx",
        bits: 64,
    };
    assert!(!paired_calls::extended_exchange(&op));
    op.operands[1] = Operand::Register {
        name: "ecx",
        bits: 32,
    };
    let Operand::Memory { index, .. } = &mut op.operands[0] else {
        panic!()
    };
    *index = Some("r10");
    assert!(!paired_calls::extended_exchange(&op));
}
