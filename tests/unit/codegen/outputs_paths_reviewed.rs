use super::*;
#[test]
fn unknown_returns_overlap_both_status_classes() {
    let mut s = Summary::default();
    s.cases.insert(Some(1 << 32), Bytes::from([(0, 0), (0, 1)]));
    s.cases.insert(Some(1), Bytes::from([(0, 0), (0, 2)]));
    let candidates = Bytes::from([(1, 0), (1, 1), (1, 2), (1, 3)]);
    let mut review = WriteReview::default();
    review.classify(&s, &candidates);
    assert_eq!(review.always, Bytes::from([(1, 0)]));
    assert_eq!(review.eax_zero, Bytes::from([(1, 1)]));
    assert_eq!(review.eax_nonzero, Bytes::from([(1, 2)]));
    assert_eq!(review.unverified, Bytes::from([(1, 3)]));
    let mut paths = vec![(None, false, Bytes::new(), None)];
    assert!(review.apply(&mut paths, &[Some(0); 16]));
    assert_eq!(paths.len(), 2);
    assert!(paths[0].3 == Some((Predicate::eax_zero(), true)));
    assert_eq!(paths[0].2, Bytes::from([(0, 0), (0, 1)]));
    assert!(paths[1].1);
    assert_eq!(paths[1].2, Bytes::from([(0, 0), (0, 2)]));
    s.cases.insert(None, Bytes::new());
    let mut review = WriteReview::default();
    review.classify(&s, &candidates);
    assert_eq!(review.unverified, candidates);
}
