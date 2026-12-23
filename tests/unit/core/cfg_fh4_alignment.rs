use super::*;
#[test]
fn exact_alignment_only() {
    let full = [
        0x0f, 0x1f, 0x40, 0, 0x66, 0x66, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0,
    ];
    for start in [0, 4, 5] {
        assert!(long_nop_alignment(&full[start..]));
    }
    let mut fourteen = full.to_vec();
    fourteen.remove(4);
    assert!(long_nop_alignment(&fourteen));
    for i in 0..full.len() {
        let mut bad = full;
        bad[i] = 0xcc;
        assert!(!long_nop_alignment(&bad));
    }
    assert!(!long_nop_alignment(&full[..14]));
    assert!(!long_nop_alignment(&[0x66, 0x66, 0x90]));
}
