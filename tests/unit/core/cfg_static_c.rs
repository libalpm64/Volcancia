use super::{c_unwind_import, guarded_context};

#[test]
fn static_c_requires_exact_unwind_provider_and_export() {
    for label in [
        "KERNEL32.dll!RtlUnwindEx",
        "ntdll.dll!RtlUnwindEx",
        "API-MS-WIN-CORE-RTLSUPPORT-L1-1-0.DLL!RtlUnwindEx",
    ] {
        assert!(c_unwind_import(label), "{label}");
    }
    for label in [
        "RtlUnwindEx",
        "ntdll.dll!RtlUnwind",
        "ntdll.dll!rtlunwindex",
        "ntdll.dll!#123",
        "ntdll.dll!RtlUnwindEx!other",
        "other.dll!RtlUnwindEx",
        "other-ntdll.dll!RtlUnwindEx",
        "api-ms-win-core-rtlsupport-l1-1-1.dll!RtlUnwindEx",
    ] {
        assert!(!c_unwind_import(label), "{label}");
    }
}

#[test]
fn context_check_requires_complete_control_flow_and_checked_relative_fields() {
    let mut code = [
        0x48, 0x8b, 0x05, 0, 0, 0, 0, 0x48, 0x8d, 0x15, 0, 0, 0, 0, 0x48, 0x3b, 0xc2, 0x74, 0x23,
        0x65, 0x48, 0x8b, 0x04, 0x25, 0x30, 0, 0, 0, 0x48, 0x8b, 0x89, 0x98, 0, 0, 0, 0x48, 0x3b,
        0x48, 0x10, 0x72, 0x06, 0x48, 0x3b, 0x48, 0x08, 0x76, 0x07, 0xb9, 0x0d, 0, 0, 0, 0xcd,
        0x29, 0xc3,
    ];
    let pc = 0x2000;
    code[3..7].copy_from_slice(&(0x4000i32 - 0x2007).to_le_bytes());
    code[10..14].copy_from_slice(&(0x1000i32 - 0x200e).to_le_bytes());
    let expected = [0x4000, 0x1000];
    assert_eq!(guarded_context(pc, &code).unwrap(), expected);
    assert!(guarded_context(u32::MAX - 4, &code).is_err());
    assert!(guarded_context(0, &code).is_err());
    for i in 0..code.len() {
        assert!(guarded_context(pc, &code[..i]).is_err());
        let mut altered = code;
        altered[i] ^= 1;
        assert_ne!(guarded_context(pc, &altered).ok(), Some(expected), "{i}");
    }
}

#[test]
fn guard_check_and_dispatch_use_distinct_readonly_slots() {
    use crate::pe::Pe;

    // A PE32+ image with one read-only section containing the load
    // configuration followed by separate check and dispatch slots.
    const NT: usize = 0x80;
    const OPT: usize = NT + 24;
    const SECTION: usize = OPT + 240;
    const LOAD: usize = 0x200;
    const BASE: u64 = 0x140000000;
    let mut file = [0u8; 0x400];
    file[..2].copy_from_slice(b"MZ");
    file[NT..NT + 4].copy_from_slice(b"PE\0\0");
    for (at, value) in [
        (60, NT as u32),
        (NT + 4, 0x0001_8664),
        (NT + 20, 240),
        (OPT, 0x20b),
        (OPT + 56, 0x2000),
        (OPT + 60, 0x200),
        (OPT + 108, 16),
        (OPT + 112 + 10 * 8, 0x1000),
        (OPT + 112 + 10 * 8 + 4, 148),
        (SECTION + 8, 0x200),
        (SECTION + 12, 0x1000),
        (SECTION + 16, 0x200),
        (SECTION + 20, 0x200),
        (SECTION + 36, 0x4000_0040),
        (LOAD, 148),
        (LOAD + 144, 0x100),
    ] {
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    file[OPT + 24..OPT + 32].copy_from_slice(&BASE.to_le_bytes());
    file[LOAD + 112..LOAD + 120].copy_from_slice(&(BASE + 0x1100).to_le_bytes());
    file[LOAD + 120..LOAD + 128].copy_from_slice(&(BASE + 0x1108).to_le_bytes());
    let pe = Pe::parse(&file).unwrap();
    assert_eq!(pe.guard_check_slot(), Some(0x1100));
    assert_eq!(pe.guard_dispatch_slot(), Some(0x1108));
    assert_eq!(pe.xfg_dispatch_slot(), None);
    let mut extended = file;
    extended[OPT + 112 + 10 * 8 + 4..OPT + 112 + 10 * 8 + 8].copy_from_slice(&296u32.to_le_bytes());
    extended[LOAD + 288..LOAD + 296].copy_from_slice(&(BASE + 0x1150).to_le_bytes());
    for (size, expected) in [(148u32, None), (295, None), (296, Some(0x1150))] {
        extended[LOAD..LOAD + 4].copy_from_slice(&size.to_le_bytes());
        let pe = Pe::parse(&extended).unwrap();
        assert_eq!(pe.xfg_dispatch_slot(), expected);
        assert_eq!(pe.guard_dispatch_slot(), Some(0x1108));
    }

    for (at, value) in [
        (LOAD, 147u32),              // truncated configuration
        (LOAD + 144, 0),             // guard flag absent
        (LOAD + 112, 0x4000_1101),   // misaligned slot
        (LOAD + 112, 0x4000_1200),   // outside section
        (SECTION + 36, 0xc000_0040), // writable section
    ] {
        let mut bad = file;
        bad[at..at + 4].copy_from_slice(&value.to_le_bytes());
        assert_eq!(Pe::parse(&bad).unwrap().guard_check_slot(), None);
    }
}

#[test]
fn gs_c_descriptor_tracks_scope_modes_and_allocation() {
    use super::{Scope, ScopeAction, gs_c_slot};
    let scopes = [
        Scope {
            begin_rva: 0x1020,
            end_rva: 0x1030,
            action: ScopeAction::Except {
                filter_rva: None,
                landing_rva: 0x1040,
            },
        },
        Scope {
            begin_rva: 0x1030,
            end_rva: 0x1040,
            action: ScopeAction::Finally {
                routine_rva: 0x2000,
            },
        },
    ];
    assert_eq!(gs_c_slot(&scopes[..1], 0x39, 64).unwrap(), 56);
    assert_eq!(gs_c_slot(&scopes[1..], 0x3a, 64).unwrap(), 56);
    assert_eq!(gs_c_slot(&scopes, 0x3b, 64).unwrap(), 56);
    assert!(gs_c_slot(&[], 0x38, 64).is_err());
    for descriptor in [0x38, 0x39, 0x3a, 0x3f, 0x43, u32::MAX - 4] {
        assert!(gs_c_slot(&scopes, descriptor, 64).is_err());
    }
}

#[test]
fn gs_c_wrapper_requires_both_direct_calls_and_exact_scope_stride() {
    use super::gs_c_calls;
    let mut code = [
        0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x08, 0x48, 0x89, 0x68, 0x10, 0x48, 0x89, 0x70, 0x18,
        0x48, 0x89, 0x78, 0x20, 0x41, 0x56, 0x48, 0x83, 0xec, 0x20, 0x4d, 0x8b, 0x51, 0x38, 0x48,
        0x8b, 0xf2, 0x4d, 0x8b, 0xf0, 0x48, 0x8b, 0xe9, 0x49, 0x8b, 0xd1, 0x48, 0x8b, 0xce, 0x49,
        0x8b, 0xf9, 0x41, 0x8b, 0x1a, 0x48, 0xc1, 0xe3, 0x04, 0x49, 0x03, 0xda, 0x4c, 0x8d, 0x43,
        0x04, 0xe8, 0, 0, 0, 0, 0x8b, 0x45, 0x04, 0x24, 0x66, 0xf6, 0xd8, 0xb8, 0x01, 0, 0, 0,
        0x1b, 0xd2, 0xf7, 0xda, 0x03, 0xd0, 0x85, 0x53, 0x04, 0x74, 0x11, 0x4c, 0x8b, 0xcf, 0x4d,
        0x8b, 0xc6, 0x48, 0x8b, 0xd6, 0x48, 0x8b, 0xcd, 0xe8, 0, 0, 0, 0, 0x48, 0x8b, 0x5c, 0x24,
        0x30, 0x48, 0x8b, 0x6c, 0x24, 0x38, 0x48, 0x8b, 0x74, 0x24, 0x40, 0x48, 0x8b, 0x7c, 0x24,
        0x48, 0x48, 0x83, 0xc4, 0x20, 0x41, 0x5e, 0xc3,
    ];
    code[62..66].copy_from_slice(&(-0x1042i32).to_le_bytes());
    code[102..106].copy_from_slice(&0xf96i32.to_le_bytes());
    let expected = [0x1000, 0x3000];
    assert_eq!(gs_c_calls(0x2000, &code).unwrap(), expected);
    assert!(gs_c_calls(0, &code).is_err());
    assert!(gs_c_calls(u32::MAX, &code).is_err());
    for i in 0..code.len() {
        assert!(gs_c_calls(0x2000, &code[..i]).is_err());
        let mut altered = code;
        altered[i] ^= 1;
        assert_ne!(gs_c_calls(0x2000, &altered).ok(), Some(expected), "{i}");
    }
}

#[test]
fn gs_c_dispatch_requires_a_named_c_handler() {
    use super::gs_c_import;
    assert!(gs_c_import("VCRUNTIME140.dll!__C_specific_handler"));
    assert!(gs_c_import("ntoskrnl.exe!__C_specific_handler"));
    for label in [
        "foo.dll!__C_specific_handler",
        "ntoskrnl.exe!__C_specific_handler_noexcept",
        "vcruntime140.dll!__CxxFrameHandler3",
        "vcruntime140.dll!#42",
        "__C_specific_handler",
    ] {
        assert!(!gs_c_import(label));
    }
}

#[test]
fn native_c_unwind_requires_a_complete_aligned_named_thunk() {
    use super::{native_unwind_import, native_unwind_slot};
    let mut code = [0xff, 0x25, 0, 0, 0, 0];
    for slot in [0x3000i32, 0x1000] {
        code[2..].copy_from_slice(&(slot - 0x2006).to_le_bytes());
        assert_eq!(native_unwind_slot(0x2000, &code).unwrap(), slot as u32);
    }
    assert!(native_unwind_slot(0, &code).is_err());
    assert!(native_unwind_slot(u32::MAX - 5, &code).is_err());
    assert!(native_unwind_slot(0x2001, &code).is_err());
    for n in 0..code.len() {
        assert!(native_unwind_slot(0x2000, &code[..n]).is_err());
    }
    for opcode in [0x15, 0x20, 0x24] {
        code[1] = opcode;
        assert!(native_unwind_slot(0x2000, &code).is_err());
    }
    assert!(native_unwind_import("NTOSKRNL.EXE!RtlUnwindEx"));
    for label in [
        "ntoskrnl.exe!RtlUnwind",
        "ntoskrnl.exe!rtlunwindex",
        "ntoskrnl.exe!#42",
        "ntoskrnl.exe!RtlUnwindEx!extra",
        "other.exe!RtlUnwindEx",
        "ntdll.dll!RtlUnwindEx",
    ] {
        assert!(!native_unwind_import(label), "{label}");
    }
}

#[test]
fn native_gs_c_wrapper_keeps_scope_stride_and_both_mode_tests() {
    use super::native_gs_calls;
    let mut code = [
        0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x8, 0x48, 0x89, 0x68, 0x10, 0x48, 0x89, 0x70, 0x18,
        0x48, 0x89, 0x78, 0x20, 0x41, 0x54, 0x48, 0x83, 0xec, 0x20, 0x4d, 0x8b, 0x51, 0x38, 0x48,
        0x8b, 0xf2, 0x4d, 0x8b, 0xe0, 0x41, 0x8b, 0x2, 0x48, 0x8b, 0xe9, 0x49, 0x8b, 0xd1, 0x48,
        0x3, 0xc0, 0x48, 0x8b, 0xce, 0x49, 0x8b, 0xf9, 0x49, 0x8d, 0x5c, 0xc2, 0x4, 0x4c, 0x8b,
        0xc3, 0xe8, 0x0, 0x0, 0x0, 0x0, 0x44, 0x8b, 0x1b, 0x44, 0x8b, 0x55, 0x4, 0x41, 0x8b, 0xc3,
        0x41, 0x83, 0xe3, 0x2, 0xba, 0x1, 0x0, 0x0, 0x0, 0x23, 0xc2, 0x41, 0x80, 0xe2, 0x66, 0x44,
        0xf, 0x44, 0xd8, 0x45, 0x85, 0xdb, 0x74, 0x13, 0x4c, 0x8b, 0xcf, 0x4d, 0x8b, 0xc4, 0x48,
        0x8b, 0xd6, 0x48, 0x8b, 0xcd, 0xe8, 0x0, 0x0, 0x0, 0x0, 0x8b, 0xd0, 0x48, 0x8b, 0x5c, 0x24,
        0x30, 0x48, 0x8b, 0x6c, 0x24, 0x38, 0x48, 0x8b, 0x74, 0x24, 0x40, 0x48, 0x8b, 0x7c, 0x24,
        0x48, 0x8b, 0xc2, 0x48, 0x83, 0xc4, 0x20, 0x41, 0x5c, 0xc3,
    ];
    code[62..66].copy_from_slice(&(-0x1042i32).to_le_bytes());
    code[113..117].copy_from_slice(&0xf8bi32.to_le_bytes());
    let expected = [0x1000, 0x3000];
    assert_eq!(native_gs_calls(0x2000, &code).unwrap(), expected);
    for i in 0..code.len() {
        assert!(native_gs_calls(0x2000, &code[..i]).is_err());
        let mut bad = code;
        bad[i] ^= 1;
        assert_ne!(native_gs_calls(0x2000, &bad).ok(), Some(expected));
    }
}

#[test]
fn noexcept_adapter_requires_matching_state_lookups_and_intact_branches() {
    use super::noexcept_c_calls;
    let pc = 0x2000;
    let mut code = [
        0x48, 0x89, 0x5c, 0x24, 8, 0x57, 0x48, 0x83, 0xec, 0x20, 0x49, 0x8b, 0xf8, 0x48, 0x8b,
        0xd9, 0xe8, 0, 0, 0, 0, 0xf6, 0x43, 4, 0x66, 0x75, 0xd, 0x81, 0x3b, 0x63, 0x73, 0x6d, 0xe0,
        0x75, 5, 0x83, 0xf8, 1, 0x74, 0xb, 0x48, 0x8b, 0x5c, 0x24, 0x30, 0x48, 0x83, 0xc4, 0x20,
        0x5f, 0xc3, 0xe8, 0, 0, 0, 0, 0x48, 0x89, 0x58, 0x20, 0xe8, 0, 0, 0, 0, 0x48, 0x89, 0x78,
        0x28, 0xe8, 0, 0, 0, 0, 0xcc,
    ];
    for (at, target) in [(17, 0x1000), (52, 0x3000), (61, 0x3000), (70, 0x4000)] {
        let offset = target - (pc + at as u32 + 4) as i32;
        code[at..at + 4].copy_from_slice(&offset.to_le_bytes());
    }
    let expected = [0x1000, 0x3000, 0x4000];
    assert_eq!(noexcept_c_calls(pc, &code).unwrap(), expected);
    for i in 0..code.len() {
        assert!(noexcept_c_calls(pc, &code[..i]).is_err());
        let mut altered = code;
        altered[i] ^= 1;
        assert_ne!(noexcept_c_calls(pc, &altered).ok(), Some(expected));
    }
    code[61] ^= 1;
    assert!(noexcept_c_calls(pc, &code).is_err());
}

#[test]
fn static_exit_requires_the_zero_mode_thunk_and_exact_direct_edge() {
    use super::exit_thunk;
    let mut code = [0x45, 0x33, 0xc0, 0x41, 0x8d, 0x50, 2, 0xe9, 0, 0, 0, 0];
    code[8..].copy_from_slice(&(-0x100ci32).to_le_bytes());
    assert_eq!(exit_thunk(0x2000, &code), Some(0x1000));
    assert_eq!(exit_thunk(0x2000, &code[..11]), None);
    assert_eq!(exit_thunk(u32::MAX - 8, &code), None);
    assert_eq!(exit_thunk(0, &code), None);
    for n in 0..8 {
        let mut changed = code;
        changed[n] ^= 1;
        assert_eq!(exit_thunk(0x2000, &changed), None, "changed byte {n}");
    }
}

#[test]
fn static_exit_cannot_resume_past_the_nonvolatile_mode_test() {
    use super::{Scope, ScopeAction, exit_actions};
    let make = |landing_rva| {
        [
            Scope {
                begin_rva: 0x1097,
                end_rva: 0x10f5,
                action: ScopeAction::Except {
                    filter_rva: Some(0x2000),
                    landing_rva,
                },
            },
            Scope {
                begin_rva: 0x107b,
                end_rva: 0x113a,
                action: ScopeAction::Finally {
                    routine_rva: 0x3000,
                },
            },
        ]
    };
    let mut scopes = make(0x1134);
    assert_eq!(exit_actions(0x1000, &scopes), Some((0x2000, 0x3000)));
    assert_eq!(exit_actions(0x1000, &scopes[..1]), None);
    assert_eq!(exit_actions(0x1000, &make(0x1151)), None);
    assert_eq!(exit_actions(u32::MAX, &scopes), None);
    scopes[1].end_rva += 1;
    assert_eq!(exit_actions(0x1000, &scopes), None);
    scopes[1].end_rva -= 1;
    scopes[0].action = ScopeAction::Except {
        filter_rva: None,
        landing_rva: 0x1134,
    };
    assert_eq!(exit_actions(0x1000, &scopes), None);
}
