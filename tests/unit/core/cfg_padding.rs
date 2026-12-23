use super::canonical_nops;
#[test]
fn long_alignment_requires_exact_prefixes_and_displacement() {
    for count in 3..=6 {
        let mut bytes = vec![0x66; count];
        bytes.extend([0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]);
        assert!(canonical_nops(&bytes));
        assert!(!canonical_nops(&bytes[..bytes.len() - 1]));
        *bytes.last_mut().unwrap() = 1;
        assert!(!canonical_nops(&bytes));
    }
}

#[test]
fn only_complete_canonical_nops() {
    assert!(canonical_nops(&[0x90, 0x66, 0x90, 0x0f, 0x1f, 0x40, 0]));
    for bytes in [
        &[][..],
        &[0x90, 0xcc],
        &[0x90, 0xc3],
        &[0xf3, 0x90],
        &[0x0f, 0x1f, 0x40],
        &[0x0f, 0x1f, 0x40, 1],
        &[0, 0],
    ] {
        assert!(!canonical_nops(bytes));
    }
}
