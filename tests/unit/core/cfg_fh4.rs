use super::*;
#[test]
fn validate_intervals_and_continuation_modes() {
    assert!(interval(1, 1, 2, 3).is_ok());
    assert!(interval(2, 1, 2, 3).is_err());
    assert!(interval(0, 1, 1, 2).is_err());
    assert!(interval(0, 1, 2, 2).is_err());
    for b in 0..=255 {
        assert_eq!(
            continuation_count(b).ok(),
            (b < 48).then_some(usize::from(b >> 4))
        );
    }
}
