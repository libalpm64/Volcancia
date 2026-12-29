use super::*;

#[test]
fn catch_frame_requires_matching_unwind_and_establisher() {
    for (fh3, setup, len) in [
        (true, &[0x48, 0x8d, 0x6a, 48][..], 14),
        (false, &[0x48, 0x8b, 0xea][..], 10),
    ] {
        let code = [DISPATCH, setup, EXIT].concat();
        let mut unwind = [25, len, 2, 0, 10, 0x32, 6, 0x50];
        assert_eq!(body(&code, &unwind, fh3).unwrap(), EXIT);
        assert!(body(&code, &unwind, !fh3).is_err());
        for i in 0..usize::from(len) {
            let mut bad = code.clone();
            bad[i] ^= 1;
            assert!(body(&bad, &unwind, fh3).is_err());
        }
        for i in 0..unwind.len() {
            unwind[i] ^= 1;
            assert!(body(&code, &unwind, fh3).is_err());
            unwind[i] ^= 1;
        }
    }
}

#[test]
fn catch_slots_exclude_home_space_and_unwind_state() {
    for offset in 0..64 {
        assert_eq!(object_slot(offset, 4), matches!(offset, 32 | 36));
        assert_eq!(object_slot(offset, 8), offset == 32);
    }
    for invalid in [0, 1, 2, 16, u32::MAX] {
        assert!(!object_slot(32, invalid));
    }
    assert!(!object_slot(u32::MAX, 4));
}

#[test]
fn catch_index_zero_needs_a_balanced_epilogue() {
    let good = [ZERO, EXIT].concat();
    assert!(index_return(&good));
    assert!(index_return(&[good.as_slice(), &[0xcc]].concat()));
    assert!(!index_return(&[good.as_slice(), &[0xcc, 0xcc]].concat()));
    for i in 0..good.len() {
        let mut code = good.clone();
        code[i] ^= 1;
        assert!(!index_return(&code));
        assert!(!index_return(&good[..i]));
    }
}

#[test]
fn catch_call_displacements_are_checked_at_the_instruction_end() {
    let b = [0x90, 0xe8, 0xf0, 0xff, 0xff, 0xff, 0xcc];
    let mut rest = &b[1..];
    assert_eq!(rel(0x100, &b, &mut rest, &[0xe8]).unwrap(), 0xf6);
    assert_eq!(rest, &[0xcc]);
    for n in 1..6 {
        assert!(rel(0x100, &b[..n], &mut &b[1..n], &[0xe8]).is_err());
    }
    for pc in [0, u32::MAX] {
        assert!(rel(pc, &b, &mut &b[1..], &[0xe8]).is_err());
    }
    assert!(rel(0x100, &b, &mut &b[1..], &[0xe9]).is_err());
}
