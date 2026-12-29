use super::*;

#[test]
fn call_requires_exact_rel32_and_checked_target() {
    let backward = [0xe8, 0xf3, 0xff, 0xff, 0xff];
    assert!(direct_call(16, &backward, 8));
    assert!(!direct_call(16, &backward, 9));
    assert!(!direct_call(0, &backward, u32::MAX - 7));
    assert!(!direct_call(16, &backward[..4], 8));
    assert!(!direct_call(16, &[0xe9, 0, 0, 0, 0], 21));
    assert!(!direct_call(u32::MAX - 4, &[0xe8, 0, 0, 0, 0], 0));
}

#[test]
fn all_recovered_calls_must_cover_the_same_slots() {
    let mut site = Evidence {
        capacity: 56,
        written: 0xffff,
    };
    assert!(site.covers(0xffff));
    site.meet(Evidence {
        capacity: 40,
        written: 0xff0f,
    });
    assert!(site.covers(0x0f));
    assert!(!site.covers(0x10));
    assert!(!site.covers(0x100));
    site.meet(Evidence::default());
    assert!(!site.covers(0));
}

#[test]
fn home_space_gives_no_argument_credit() {
    let home = Evidence {
        capacity: 32,
        written: 0,
    };
    assert!(home.covers(0));
    assert!(!home.covers(1));
    assert!(
        !Evidence {
            capacity: 31,
            written: 0
        }
        .covers(0)
    );
    let large = Evidence {
        capacity: 160,
        written: Mask::MAX,
    };
    assert!(large.covers(1 << 95));
    assert!(!large.covers(1 << 96));
}
