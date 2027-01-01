#[test]
fn loop_revisits_only_when_facts_change() {
    let mut flow = Worklist::new(1, 0b111u16, intersect);
    flow.seed(3, 0b010);
    assert_eq!(flow.pop(), Some(1));
    flow.send(2, &flow.state(1));
    assert_eq!(flow.pop(), Some(3));
    flow.send(2, &flow.state(3));
    assert_eq!(flow.pop(), Some(2));
    assert_eq!(flow.state(2), 0b010);
    assert_eq!(flow.pop(), Some(2));
    flow.send(1, &flow.state(2));
    assert_eq!(flow.pop(), Some(1));
    flow.send(2, &flow.state(1));
    assert_eq!(flow.pop(), None);
    flow.send(2, &0);
    assert_eq!(flow.pop(), Some(2));
    assert!(flow.reached(2));
    assert!(!flow.reached(4));
}

#[test]
fn provenance_joins_distinguish_possible_aliases_from_exact_reloads() {
    use super::provenance::*;
    let mut exact = Fields::from([(-24, Some(1)), (-16, Some(2))]);
    let mut possible = exact.clone();
    let other = Fields::from([(-24, Some(1)), (-8, Some(3))]);
    intersect(&mut exact, &other);
    assert_eq!(exact, Fields::from([(-24, Some(1))]));
    assert!(join_possible(&mut possible, &other, |a, b| if a == b {
        a
    } else {
        None
    }));
    assert_eq!(
        possible,
        Fields::from([(-24, Some(1)), (-16, None), (-8, None)])
    );
    kill(&mut possible, -17, -15);
    assert_eq!(possible, Fields::from([(-8, None)]));
    assert!(overlaps(i32::MAX - 4, i32::MAX - 2, i32::MAX));
}

#[test]
fn contracts_keep_conditional_writes_out_of_guarantees() {
    use super::provenance::Contract;
    let mut left = Contract::default();
    left.record(-4, 8, true).unwrap();
    let mut right = Contract::default();
    right.record(0, 8, true).unwrap();
    assert!(left.meet(&right));
    assert!(!left.meet(&right));
    assert_eq!(left.0.len(), 12);
    for (&n, v) in &left.0 {
        assert!(v.may_write);
        assert_eq!(v.defined, (0..4).contains(&n));
    }
    let mut read = Contract::default();
    read.record(0, 8, false).unwrap();
    left.compose(-4, &read).unwrap();
    assert!(left.0[&-1].required);
    assert!(!left.0[&0].required);
    assert!(left.0[&0].observed);
}

#[test]
fn rebinding_aliases_is_order_independent_and_unknown_is_not_empty() {
    use super::provenance::Contract;
    let mut a = Contract::default();
    a.record(8, 8, false).unwrap();
    let mut b = Contract::default();
    b.record(0, 4, true).unwrap();
    let mut first = Contract::default();
    first.overlay(-16, &a).unwrap();
    first.overlay(-8, &b).unwrap();
    let mut reverse = Contract::default();
    reverse.overlay(-8, &b).unwrap();
    reverse.overlay(-16, &a).unwrap();
    assert_eq!(first.0, reverse.0);
    assert!(first.0[&-8].required && first.0[&-8].defined);
    assert!(!first.0[&-8].observed && first.0[&-4].observed);
    let writes = std::collections::BTreeSet::from([(0, 0), (1, 1)]);
    assert!(Contract::project(&writes, &[Some((0, 4)), None]).is_none());
    assert!(Contract::project(&writes, &[Some((0, 4)), Some((0, i32::MAX))]).is_none());
    let bound = Contract::project(&writes, &[Some((0, 4)), Some((0, 3))]).unwrap();
    assert_eq!(bound[&0].0.len(), 1);
}

#[test]
fn pending_call_states_merge_before_budget_charge_and_reopen_on_backedge() {
    let mut flow = Worklist::coalesced((1, 0), 7u16, intersect);
    assert_eq!(flow.pop(), Some((1, 0)));
    flow.send((2, 0), &7);
    flow.send((2, 0), &3);
    flow.send((2, 1), &4);
    assert_eq!(flow.pop(), Some((2, 0)));
    assert_eq!(flow.state((2, 0)), 3);
    assert_eq!(flow.pop(), Some((2, 1)));
    assert_eq!(flow.pop(), None);
    flow.send((2, 0), &1);
    assert_eq!(flow.pop(), Some((2, 0)));
    assert_eq!(flow.state((2, 1)), 4);
    flow.send((2, 0), &7);
    assert_eq!(flow.pop(), None);
}

#[test]
fn local_predecessors_keep_parallel_paths_and_reject_invalid_targets() {
    use crate::fixtures::{block, edge, graph, local_block};
    use volcanica_core::cfg::{EdgeKind::*, Resolution};
    let mut first = local_block(10, &[0x75, 0], &[(Taken, 12), (Fallthrough, 12)]);
    first
        .edges
        .push(edge(10, Call, Some(12), Resolution::Block));
    first
        .edges
        .push(edge(10, Jump, Some(12), Resolution::OtherRange));
    let second = local_block(12, &[0x90], &[(Continuation, 12)]);
    let mut g = graph(10, 15, None, vec![first, second, block(14, &[0xc3])]);
    for at in [9, 11, 13, 15] {
        assert!(g.block_at(at).is_none());
    }
    assert_eq!(g.block_index(14), Some(2));
    let incoming = g.local_predecessors().unwrap();
    assert_eq!(
        incoming[&12]
            .iter()
            .map(|b| b.begin_rva)
            .collect::<Vec<_>>(),
        [10, 10, 12]
    );
    for invalid in [None, Some(-1), Some(1 << 32)] {
        g.blocks[0].edges[0].target_rva = invalid;
        assert!(g.local_predecessors().is_none());
    }
}
