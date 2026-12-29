use super::register_import;

#[test]
fn register_only_contract_requires_the_exact_crt_import() {
    assert!(register_import("api-ms-win-crt-stdio-l1-1-0.dll!fflush"));
    assert!(register_import("UCRTBASE.DLL!fflush"));
    assert!(!register_import("other.dll!fflush"));
    assert!(!register_import("ucrtbase.dll!FFLUSH"));
    assert!(!register_import("ucrtbase.dll!fprintf"));
}

#[test]
fn release_import_requires_the_exact_slot_identity() {
    assert!(register_import("KERNEL32.dll!LeaveCriticalSection"));
    assert!(!register_import("other.dll!LeaveCriticalSection"));
    assert!(!register_import("kernel32.dll!leavecriticalsection"));
    assert!(!register_import("kernel32.dll!LeaveCriticalSectionEx"));
    assert!(!register_import("LeaveCriticalSection"));
}

#[test]
fn exception_filters_require_public_runtime_exports() {
    for dll in ["api-ms-win-crt-runtime-l1-1-0.dll", "UCRTBASE.DLL"] {
        for export in ["_seh_filter_dll", "_seh_filter_exe"] {
            assert!(register_import(&format!("{dll}!{export}")));
        }
    }
    for invalid in [
        "api-ms-win-crt-private-l1-1-0.dll!_o__seh_filter_dll",
        "api-ms-win-crt-stdio-l1-1-0.dll!_seh_filter_dll",
        "ucrtbase.dll!_seh_filter_dll@8",
        "ucrtbase.dll!_SEH_FILTER_DLL",
        "other.dll!_seh_filter_dll",
    ] {
        assert!(!register_import(invalid));
    }
}

#[test]
fn memory_and_synchronization_imports_preserve_module_boundaries() {
    for name in ["memcpy", "memmove", "memset"] {
        assert!(register_import(&format!("VCRUNTIME140.dll!{name}")));
        assert!(!register_import(&format!("other.dll!{name}")));
    }
    for name in [
        "LeaveCriticalSection",
        "SetEvent",
        "ResetEvent",
        "ReleaseMutex",
    ] {
        assert!(register_import(&format!("Kernel32.dll!{name}")));
        assert!(register_import(&format!(
            "api-ms-win-core-synch-l1-1-0.dll!{name}"
        )));
    }
    assert!(register_import("KERNEL32.dll!SetConsoleMode"));
    assert!(register_import("KERNEL32.dll!ReleaseSRWLockExclusive"));
    assert!(register_import("api-ms-win-crt-heap-l1-1-0.dll!free"));
    assert!(!register_import("api-ms-win-crt-heap-l1-1-0.dll!fflush"));
    assert!(!register_import(
        "api-ms-win-core-synch-l1-1-0.dll!SetConsoleMode"
    ));
    assert!(!register_import("vcruntime140.dll!memcpy_s"));
    assert!(!register_import("msvcrt.dll!printf"));
}

#[test]
fn tail_slot_requires_corresponding_import_evidence() {
    use super::{ExternalTarget, checked_register_import};
    let name = "ucrtbase.dll!_seh_filter_dll";
    let imports = [(8, name.to_owned()), (16, "ucrtbase.dll!fflush".to_owned())].into();
    let slot = |rva, s: Option<&str>| ExternalTarget::Slot {
        rva,
        symbol: s.map(str::to_owned),
    };
    assert!(checked_register_import(&imports, &slot(8, Some(name))));
    assert!(!checked_register_import(&imports, &slot(8, None)));
    assert!(!checked_register_import(&imports, &slot(16, Some(name))));
    assert!(!checked_register_import(&imports, &slot(32, Some(name))));
    assert!(!checked_register_import(
        &imports,
        &ExternalTarget::Direct { rva: 8 }
    ));
}

#[test]
fn rex_import_jump_accepts_only_a_complete_rip_slot() {
    use super::rex_import_jump;
    for disp in [i32::MIN, -7, 0, 1, i32::MAX] {
        let bytes = [&[0x48, 0xff, 0x25][..], &disp.to_le_bytes()].concat();
        assert!(rex_import_jump(&bytes));
        assert!(!rex_import_jump(&bytes[..6]));
        let decoded = volcanica_x64::decode_typed(&bytes, 0x1000).unwrap();
        assert_eq!(decoded.len, 7);
    }
    for prefix in [
        [0x48, 0xff, 0x15],
        [0x48, 0xff, 0x24],
        [0x67, 0xff, 0x25],
        [0x48, 0xff, 0xe0],
    ] {
        assert!(!rex_import_jump(&[&prefix[..], &[0; 4]].concat()));
    }
    assert!(!rex_import_jump(&[0x48, 0xff, 0x25, 0, 0, 0, 0, 0]));
}

#[test]
fn debug_runtime_free_requires_exact_symbol_and_slot() {
    use super::{ExternalTarget, checked_register_import};
    let imports = [(8, "UCRTBASED.dll!free".to_owned())].into();
    let slot = |rva| ExternalTarget::Slot {
        rva,
        symbol: Some("UCRTBASED.dll!free".to_owned()),
    };
    assert!(checked_register_import(&imports, &slot(8)));
    assert!(!checked_register_import(&imports, &slot(7)));
    for invalid in [
        "ucrtbased.dll!_free_dbg",
        "ucrtbased.dll!Free",
        "ucrtbased.dll!realloc",
        "other.dll!free",
    ] {
        assert!(!register_import(invalid));
    }
}
