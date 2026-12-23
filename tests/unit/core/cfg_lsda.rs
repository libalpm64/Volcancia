use super::*;
#[test]
fn bounded_relative_sites() {
    let good = [255, 255, 1, 8, 0, 5, 8, 0, 5, 3, 0, 0];
    assert_eq!(parse(&good, 10, false).unwrap()[0].landing_offset, Some(8));
    for n in 0..good.len() {
        assert!(parse(&good[..n], 10, false).is_err());
    }
    for (i, v) in [(0, 0), (2, 3), (3, 9), (6, 10), (7, 1), (8, 4), (9, 6)] {
        let mut bad = good;
        bad[i] = v;
        assert!(parse(&bad, 10, false).is_err());
    }
}
#[test]
fn type_and_action_bounds() {
    let mut data = [255, 0, 16, 1, 4, 0, 5, 6, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert!(parse(&data, 8, false).is_ok());
    data[9] = 127;
    assert!(parse(&data, 8, true).is_ok());
    assert!(parse(&data, 8, false).is_err());
    data[9] = 1;
    data[10] = 127;
    assert!(parse(&data, 8, false).is_err());
    data[10] = 0;
    data[9] = 2;
    assert!(parse(&data, 8, false).is_err());
}
