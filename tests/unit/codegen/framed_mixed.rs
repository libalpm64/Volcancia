use super::*;

fn frame() -> Frame {
    Frame {
        allocation: 8192,
        saved: vec![3],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    }
}

#[test]
fn mixed_read_checks_entire_envelope_on_both_arms() {
    let check =
        |index, displacement| MixedRead::new(&frame(), 10, -8200, index, 4, displacement, 4);
    let read = check(Some((1, 2048)), -4);
    assert_eq!(read.check_extent(8192), Some(-8200..-8));
    assert_eq!(read.check_extent(8191), None);
    assert_eq!(read.required_index(8191), Some((1, 2047)));
    assert_eq!(check(None, 0).required_index(8192), Some((0, 2047)));
    assert_eq!(check(None, 0).required_index(3), None);
    assert_eq!(check(None, -1).required_index(4), None);
    assert_eq!(check(Some((2, 4)), 0).check_extent(20), Some(-8192..-8180));
    for bad in [
        check(None, 0),
        check(Some((0, 0)), -1),
        check(Some((4, 3)), 0),
        check(Some((1, 2048)), -3),
        check(Some((0, u64::MAX)), 0),
    ] {
        assert_eq!(bad.check_extent(u64::MAX), None);
    }
}

#[test]
fn mixed_read_rejects_crossing_a_saved_register() {
    let mut f = frame();
    f.prologue.push(Code {
        end_offset: 4,
        op: Operation::Save {
            register: 5,
            offset: 16,
        },
    });
    let check = |hi| MixedRead::new(&f, 10, -8200, Some((0, hi)), 4, 0, 4).check_extent(64);
    assert_eq!(check(3), Some(-8200..-8184));
    assert_eq!(check(4), None);
    assert_eq!(check(9), None);
}
