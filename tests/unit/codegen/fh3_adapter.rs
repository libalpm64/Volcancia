use super::*;

#[test]
fn short_fh3_only_varies_the_call_displacements_and_boolean_width() {
    let ends = [34, 47, 60, 109];
    for width in [0x88, 0x89] {
        let mut code = SHORT_ADAPTER;
        code[81] = width;
        assert_eq!(adapter_calls(0, &code).unwrap(), ends);
        assert!(adapter_calls(0, &code[..124]).is_err());
        for i in 0..code.len() {
            let mut different = code;
            different[i] ^= 1;
            let allowed = i == 81 || ends.iter().any(|&end| (end - 4..end).contains(&(i as u32)));
            assert_eq!(adapter_calls(0, &different).is_ok(), allowed, "byte {i}");
        }
    }
}
