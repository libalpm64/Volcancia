#[test]
fn contiguous_store_bytes_require_one_writer_and_ordered_lanes() {
    let lane = |id, offset| ByteDef::Store {
        store: Value(id),
        offset,
    };
    let part = [lane(1, 2), lane(1, 3)];
    assert_eq!(ByteDef::stored_slice(&part), Some((Value(1), 2)));
    assert_eq!(ByteDef::writer(&part), None);
    assert_eq!(ByteDef::writer(&[lane(1, 0), lane(1, 1)]), Some(Value(1)));
    for tail in [
        lane(2, 1),
        lane(1, 2),
        ByteDef::Phi { version: 0 },
        ByteDef::Entry,
    ] {
        assert_eq!(ByteDef::stored_slice(&[lane(1, 0), tail]), None);
    }
}
