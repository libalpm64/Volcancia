use super::*;

#[test]
fn a_late_conflict_crosses_a_back_edge_but_an_unseeded_cycle_stays_unknown() {
    let edges: [&[usize]; 5] = [&[1], &[0], &[1], &[4], &[3]];
    let fact = |id| Provenance {
        bits: Bits {
            known: 255,
            value: id,
        },
        source: Some(id),
    };
    let mut values = [None; 5];
    propagate(
        VecDeque::from([(0, fact(5)), (2, fact(7))]),
        |i, incoming| {
            let next = values[i].map_or(incoming, |old: Provenance<u64>| old.merge(incoming));
            (values[i].replace(next) != Some(next)).then_some(next)
        },
        |i| edges[i],
    );
    let joined = values[0].unwrap();
    assert_eq!(joined.source, None);
    assert_eq!(
        joined.bits,
        Bits {
            known: 253,
            value: 5
        }
    );
    assert!(values[1] == values[0] && values[3..] == [None, None]);
}

#[test]
fn a_pending_block_is_coalesced_but_an_active_block_can_be_rescheduled() {
    let mut work = Worklist::coalesced();
    for id in [1, 2, 1] {
        work.schedule(id);
    }
    assert_eq!(work.pop(), Some(1));
    work.schedule(1);
    assert_eq!(
        [work.pop(), work.pop(), work.pop()],
        [Some(2), Some(1), None]
    );
}
