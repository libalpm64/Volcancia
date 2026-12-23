use super::*;
#[test]
fn exact_import_names() {
    assert_eq!(routine("MSVCRT.dll!memcpy"), Some(MemoryRoutine::Memcpy));
    assert_eq!(
        routine("api-ms-win-crt-string-l1-1-0.dll!memset"),
        Some(MemoryRoutine::Memset)
    );
    for name in [
        "unknown.dll!memset",
        "msvcrt.dll!memcpy_s",
        "msvcrt.dll!MEMSET",
        "memcpy",
        "msvcrt.dll!memmove",
    ] {
        assert!(routine(name).is_none());
    }
}
