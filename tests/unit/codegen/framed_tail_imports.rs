use super::register_import;

#[test]
fn register_only_contract_requires_the_exact_crt_import() {
    assert!(register_import("api-ms-win-crt-stdio-l1-1-0.dll!fflush"));
    assert!(register_import("UCRTBASE.DLL!fflush"));
    assert!(!register_import("other.dll!fflush"));
    assert!(!register_import("ucrtbase.dll!FFLUSH"));
    assert!(!register_import("ucrtbase.dll!fprintf"));
}
