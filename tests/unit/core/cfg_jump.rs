use super::jump_cleanup;

const INC: &[u8] = &[0x8b, 0x45, 32, 0xff, 0xc0, 0x89, 0x45, 32];
const CALL: &[u8] = &[
    0xba, 1, 0, 0, 0, 0x48, 0x8d, 0x4d, 48, 0xff, 0x15, 0xfc, 0xff, 0xff, 0xff, 0x90,
];

#[test]
fn jump_action_requires_complete_counter_update() {
    assert_eq!(jump_cleanup(INC), Some(None));
    for n in 0..INC.len() {
        assert_eq!(jump_cleanup(&INC[..n]), None);
    }
    let mut changed = INC.to_vec();
    changed[7] = 48;
    assert_eq!(jump_cleanup(&changed), None);
}

#[test]
fn conditional_cleanup_must_skip_to_the_epilogue() {
    let mut code = [INC, &[0x83, 0x7d, 32, 2, 0x75, 24], INC, CALL].concat();
    assert_eq!(jump_cleanup(&code), Some(Some(-4)));
    for distance in [0, 8, 23, 25, 255] {
        code[13] = distance;
        assert_eq!(jump_cleanup(&code), None);
    }
}

#[test]
fn jump_action_requires_owned_context_and_exact_call() {
    let code = [INC, CALL].concat();
    assert_eq!(jump_cleanup(&code), Some(Some(-4)));
    for i in [1, 8, 10, 15] {
        let mut bad = code.clone();
        bad[INC.len() + i] ^= 1;
        assert_eq!(jump_cleanup(&bad), None);
    }
    assert_eq!(jump_cleanup(&code[..code.len() - 1]), None);
    assert_eq!(jump_cleanup(&[code.as_slice(), &[0]].concat()), None);
}
