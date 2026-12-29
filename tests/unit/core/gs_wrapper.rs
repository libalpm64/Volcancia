use super::*;

#[test]
fn gs_wrapper_allows_only_the_two_relative_targets() {
    let mut code = GS_WRAPPER;
    code[52..56].copy_from_slice(&(-52i32).to_le_bytes());
    code[96..100].copy_from_slice(&8i32.to_le_bytes());
    assert_eq!(gs_calls(0x100, &code).unwrap(), (0x104, 0x16c));
    assert!(gs_calls(0, &code[..126]).is_err());
    assert!(gs_calls(u32::MAX, &code).is_err());
    for i in 0..code.len() {
        let mut altered = GS_WRAPPER;
        altered[i] ^= 1;
        assert_eq!(
            gs_calls(0, &altered).is_ok(),
            (52..56).contains(&i) || (96..100).contains(&i)
        );
    }
}
