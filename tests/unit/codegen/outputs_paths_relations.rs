use super::*;
#[test]
fn overlapping_spills_and_join_widths() {
    let pair = (Place::Register(0), Place::Slot(-16));
    let mut a = Copies(BTreeMap::from([(pair, 64)]));
    a.meet(&Copies(BTreeMap::from([(pair, 32)])));
    assert_eq!(a.aliases(pair.0, 64).count(), 0);
    a.forget(Place::Slot(-12), 8);
    assert_eq!(a.aliases(pair.0, 32).count(), 1);
    a.forget(Place::Slot(-17), 16);
    assert!(a.0.is_empty());
}
