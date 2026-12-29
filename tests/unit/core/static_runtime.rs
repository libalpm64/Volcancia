use super::{release_call, release_home, unwind_call};

#[test]
fn release_home_must_match_both_the_saved_argument_and_unwind_codes() {
    let mut prefix = [
        0x48, 0x89, 0x5c, 0x24, 24, 0x48, 0x89, 0x4c, 0x24, 8, 0x57, 0x48, 0x83, 0xec, 48, 0x48,
        0x89, 0x64, 0x24, 32,
    ];
    let mut unwind = [17, 15, 4, 0, 15, 0x34, 10, 0, 15, 0x52, 11, 0x70];
    assert_eq!(release_home(&prefix, &unwind), Some(64));
    for i in 0..prefix.len() {
        let mut bad = prefix;
        bad[i] ^= 1;
        assert_eq!(release_home(&bad, &unwind), None, "setup {i}");
        assert_eq!(release_home(&prefix[..i], &unwind), None);
    }
    for i in 0..unwind.len() {
        let mut bad = unwind;
        bad[i] ^= 1;
        assert_eq!(release_home(&prefix, &bad), None, "unwind {i}");
    }
    prefix[4] = 8;
    unwind[6] = 8;
    assert_eq!(release_home(&prefix, &unwind), None);
    prefix[7] = 0x54;
    prefix[9] = 16;
    assert_eq!(release_home(&prefix, &unwind), Some(72));
}

#[test]
fn static_helpers_accept_only_the_call_displacement_as_variable() {
    let wrapper = &[
        0x48, 0x81, 0xec, 0xd8, 4, 0, 0, 0x4d, 0x33, 0xc0, 0x4d, 0x33, 0xc9, 0x48, 0x89, 0x64,
        0x24, 32, 0x4c, 0x89, 0x44, 0x24, 40, 0xe8, 0, 1, 0, 0, 0x48, 0x81, 0xc4, 0xd8, 4, 0, 0,
        0xc3,
    ];
    let action = &[
        0x40, 0x55, 0x48, 0x83, 0xec, 32, 0x48, 0x8b, 0xea, 0x48, 0x8b, 0x4d, 64, 0xe8, 0, 0xff,
        0xff, 0xff, 0x90, 0x48, 0x83, 0xc4, 32, 0x5d, 0xc3, 0xcc,
    ];
    assert_eq!(unwind_call(0x2000, wrapper), Some(0x211c));
    assert_eq!(release_call(0x2000, action, 64), Some(0x1f12));
    assert_eq!(release_call(0x2000, action, 72), None);
    assert_eq!(unwind_call(u32::MAX - 20, wrapper), None);
    assert_eq!(release_call(0, action, 64), None);
    for (body, field) in [(wrapper.as_slice(), 24), (action.as_slice(), 14)] {
        let parse = |b: &[u8]| {
            if field == 24 {
                unwind_call(0x4000000, b)
            } else {
                release_call(0x4000000, b, 64)
            }
        };
        for i in 0..body.len() {
            let mut bad = body.to_vec();
            bad[i] ^= 1;
            assert_eq!(
                parse(&bad).is_some(),
                (field..field + 4).contains(&i),
                "byte {i}"
            );
            assert_eq!(parse(&body[..i]), None);
        }
    }
}
