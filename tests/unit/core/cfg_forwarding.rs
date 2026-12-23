use super::*;
#[test]
fn direct_chain_bounds() {
    assert_eq!(walk(5, |pc| Ok((pc < 45).then_some(pc + 5))).unwrap(), 45);
    assert!(walk(5, |pc| Ok(Some(pc + 5))).is_err());
    assert!(walk(5, |pc| Ok(Some(15 - pc))).is_err());
    assert!(walk(5, |pc| Ok(Some(pc + 4))).is_err());
}
