use super::*;
use volcanica_x64::decode_typed;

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
