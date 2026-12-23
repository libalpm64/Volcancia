use super::*;
fn args() -> State {
    State::from([
        (
            Location::Rsp,
            (
                Fact {
                    offset: Some(-32),
                    ..Fact::input(Location::Rsp)
                },
                None,
            ),
        ),
        (
            Location::Rbx,
            (Fact::input(Location::Rbx), Some(Location::Rbx)),
        ),
    ])
}

#[test]
fn preserve_through_disjoint_child_only() {
    for (offset, valid) in [(Some(-8), true), (Some(15), false), (None, false)] {
        let mut f = Frame::default();
        f.machine
            .write(Some(-24), Value(33), Type::I64, Bits::default());
        let mut writes = Footprint::default();
        writes.store(offset, 1);
        let s = Summary {
            preserved: BTreeSet::from([Location::Rsp]),
            writes,
            paths: 1,
        };
        let state = apply(&mut f, args(), &s);
        assert_eq!(f.machine.bytes.len() == 8, valid);
        assert_eq!(f.writes.untouched(-24, 8), valid);
        assert_eq!(state.len(), 1);
        assert_eq!(state[&Location::Rsp].0.offset, Some(-32));
    }
}

#[test]
fn disagreement_removes_identity_and_combines_writes() {
    let mut merged = None;
    for at in [-8, 16] {
        let mut out = Outcome {
            path: Route {
                blocks: vec![],
                arms: vec![],
            },
            post: args(),
            writes: Footprint::default(),
            opaque: vec![],
            push_only: false,
        };
        if at == 16 {
            out.post.remove(&Location::Rbx);
        }
        out.writes.store(Some(at), 8);
        merge(&mut merged, &out);
    }
    let s = merged.unwrap();
    assert_eq!(s.paths, 2);
    assert!(!s.preserved.contains(&Location::Rbx));
    assert_eq!(s.writes.bytes.len(), 16);
}
