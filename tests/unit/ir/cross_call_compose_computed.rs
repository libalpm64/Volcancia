use super::*;
#[test]
fn distinct_invocations_do_not_share_residuals() {
    let models = [json!({"computed_return":{"frontier":[[[],33,"rax"],[[],33,null]]}})];
    let case = json!({"proof":{"nodes":{"1":{"kind":"computed_call","site":12,"use_index":0},
        "2":{"kind":"computed_call","site":14,"use_index":0},
        "3":{"kind":"post_register","site":33,"location":"rax"}}}});
    let (ids, holes) = needs(&case, &models).unwrap();
    assert_eq!(ids.len(), 1);
    assert_eq!(holes.len(), 5);
    assert!(holes.contains(&(vec![12], 33, None)));
    assert!(holes.contains(&(vec![14], 33, Some("rax".into()))));
    assert!(holes.contains(&(vec![], 33, Some("rax".into()))));
    assert!(needs(&case, &[]).is_none());
}
