use super::*;

fn helper(flag: bool) -> UnwindInfo {
    let code = |end_offset, op| Code { end_offset, op };
    UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: if flag { 6 } else { 4 },
        frame_register: None,
        frame_offset: 0,
        codes: if flag {
            vec![
                code(6, Operation::Allocate { bytes: 32 }),
                code(2, Operation::Push { register: 3 }),
            ]
        } else {
            vec![code(4, Operation::Allocate { bytes: 40 })]
        },
        stack_bytes: 40,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    }
}

#[test]
fn termination_stub_must_use_one_leaf_and_restore_its_frame() {
    let code = [
        0x48, 0x83, 0xec, 40, 0x33, 0xc9, 0xe8, 53, 0, 0, 0, 0x48, 0x83, 0xc4, 40, 0xe9, 44, 0, 0,
        0,
    ];
    let mut unwind = helper(false);
    assert_eq!(
        crt_leaf(0x1000, &code, &unwind, false, 0x2000),
        Some(0x1040)
    );
    for i in 0..code.len() {
        let mut bad = code;
        bad[i] ^= 1;
        assert_eq!(crt_leaf(0x1000, &bad, &unwind, false, 0x2000), None);
    }
    unwind.codes[0].end_offset -= 1;
    assert_eq!(crt_leaf(0x1000, &code, &unwind, false, 0x2000), None);
}

#[test]
fn flag_cleanup_checks_branches_bounds_and_saved_register() {
    let code = [
        0x40, 0x53, 0x48, 0x83, 0xec, 0x20, 0x8a, 0xd9, 0xe8, 51, 0, 0, 0, 0x33, 0xd2, 0x85, 0xc0,
        0x74, 0x0b, 0x84, 0xdb, 0x75, 7, 0x48, 0x87, 0x15, 0x42, 0, 0, 0, 0x48, 0x83, 0xc4, 0x20,
        0x5b, 0xc3,
    ];
    let mut unwind = helper(true);
    let check = |code: &[u8], u: &UnwindInfo| crt_leaf(0x1000, code, u, true, 0x1068);
    assert_eq!(check(&code, &unwind), Some(0x1040));
    for i in (0..36).filter(|i| !(9..13).contains(i) && !(26..30).contains(i)) {
        let mut bad = code;
        bad[i] ^= 1;
        assert_eq!(check(&bad, &unwind), None);
    }
    assert_eq!(crt_leaf(0x1000, &code, &unwind, true, 0x1067), None);
    assert_eq!(
        crt_leaf(u32::MAX - 10, &code, &unwind, true, u32::MAX),
        None
    );
    unwind.codes[1].op = Operation::Push { register: 5 };
    assert_eq!(check(&code, &unwind), None);
}
