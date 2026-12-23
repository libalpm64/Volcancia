#[test]
fn intersect_overlapping_arguments_by_byte() {
    let mut inputs = Inputs::default();
    inputs.stack[..3].copy_from_slice(&[Some(48), Some(50), None]);
    inputs.available[..3].copy_from_slice(&[Some(4), Some(4), Some(4)]);
    let mut left = Bytes::from([(0, 1), (0, 2), (0, 3)]);
    let mut right = Bytes::from([(1, 0), (1, 1), (1, 2)]);
    inputs.name_aliases(&mut left);
    inputs.name_aliases(&mut right);
    assert_eq!(
        left.intersection(&right).copied().collect::<Bytes>(),
        Bytes::from([(0, 2), (0, 3), (1, 0), (1, 1)])
    );
}
