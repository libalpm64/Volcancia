use super::*;
#[test]
fn only_exact_declared_copy_routines() {
    assert!(supported("NTDLL.dll!memcpy"));
    for label in [
        "x.dll!memcpy",
        "ntdll.dll!memcpy_s",
        "ntdll.dll!memmove",
        "ntdll.dll!MEMCPY",
        "memcpy",
    ] {
        assert!(!supported(label));
    }
}
#[test]
fn byte_offsets_are_checked() {
    assert!(lanes(i64::MAX - 2, 4).is_none());
    assert!(lanes(0, 3).is_none());
    let v = lanes(-2, 4).unwrap();
    assert_eq!(
        v.iter().map(|b| b.offset).collect::<Vec<_>>(),
        vec![-2, -1, 0, 1]
    );
}
