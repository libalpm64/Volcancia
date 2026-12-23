use super::*;
use crate::cfg::{CodeRange, Origin};
use crate::ir::Function;

const LOAD: Value = Value(90);

// These unit tests exercise only the incoming edge index and memory SSA.
fn graph(edges: &[(u32, u32)]) -> flow::Control {
    let f = Function {
        range: CodeRange {
            begin_rva: 0,
            end_rva: 10,
            unwind_rva: None,
        },
        origin: Origin::Runtime,
        blocks: BTreeMap::new(),
    };
    let mut control = flow::Control::edges_only(&f);
    for (id, &(from, to)) in edges.iter().enumerate() {
        control.incoming.entry(to).or_default().push(id);
        control.edges.push(flow::Edge {
            from,
            to,
            arm: 0,
            site: from,
            guard: None,
            guarded_by: None,
            boundary: None,
            back_edge: false,
        });
    }
    control
}

fn memory(lanes: Vec<ByteDef>) -> flow::MemorySsa {
    flow::MemorySsa {
        loads: BTreeMap::from([(LOAD, lanes)]),
        ..Default::default()
    }
}

fn store(id: u32, offset: u8) -> ByteDef {
    ByteDef::Store {
        store: Value(id),
        offset,
    }
}

fn phi(block: u32, inputs: &[(usize, ByteDef)]) -> flow::BytePhi {
    flow::BytePhi {
        block,
        base: None,
        offset: 0,
        external: false,
        inputs: inputs
            .iter()
            .map(|&(edge, source)| flow::ByteArm { edge, source })
            .collect(),
        // Deliberately the same hint even when the arms disagree.
        unique: Some((Value(8), 2)),
    }
}

#[test]
fn little_endian_pieces_keep_noncontiguous_and_repeated_bytes_separate() {
    let m = memory(vec![
        store(7, 2),
        store(7, 3),
        store(8, 0),
        store(8, 1),
        store(7, 4),
        store(7, 6),
        store(7, 6),
        store(7, 7),
    ]);
    let mut budget = 8;
    let pieces = plan(&m, &graph(&[]), LOAD, &mut budget).unwrap();
    let got: Vec<_> = pieces.iter().map(|p| (p.store.0, p.byte, p.len)).collect();
    assert_eq!(got, [(7, 2, 2), (8, 0, 2), (7, 4, 1), (7, 6, 1), (7, 6, 2)]);
    assert_eq!(budget, 0);
}

#[test]
fn every_phi_arm_must_prove_the_same_store_and_byte() {
    let g = graph(&[(0, 1), (0, 2), (1, 3), (2, 3)]);
    let mut m = memory(vec![ByteDef::Phi { version: 2 }]);
    m.phis = vec![
        phi(1, &[(0, store(8, 2))]),
        phi(2, &[(1, store(8, 2))]),
        phi(
            3,
            &[
                (2, ByteDef::Phi { version: 0 }),
                (3, ByteDef::Phi { version: 1 }),
            ],
        ),
    ];
    let mut insufficient = 8;
    assert_eq!(plan(&m, &g, LOAD, &mut insufficient), Err("work_limit"));
    assert_eq!(insufficient, 0);
    assert_eq!(
        plan(&m, &g, LOAD, &mut 9).unwrap(),
        [Piece {
            store: Value(8),
            byte: 2,
            len: 1
        }]
    );
    for other in [store(9, 2), store(8, 3)] {
        m.phis[0].inputs[0].source = other;
        assert_eq!(plan(&m, &g, LOAD, &mut 32), Err("ambiguous_writer"));
    }
    m.phis[2].inputs.pop();
    assert_eq!(plan(&m, &g, LOAD, &mut 32), Err("incomplete_phi"));
}

#[test]
fn a_static_writer_on_a_cycle_does_not_prove_the_dynamic_visit() {
    let mut g = graph(&[(0, 1), (1, 2), (2, 1)]);
    let mut m = memory(vec![ByteDef::Phi { version: 0 }]);
    m.phis = vec![
        phi(1, &[(0, store(8, 2)), (2, ByteDef::Phi { version: 1 })]),
        phi(2, &[(1, ByteDef::Phi { version: 0 })]),
    ];
    assert_eq!(plan(&m, &g, LOAD, &mut 32), Err("memory_cycle"));
    g.edges[2].back_edge = true;
    assert_eq!(plan(&m, &g, LOAD, &mut 32), Err("back_edge"));
    g.edges[2].back_edge = false;
    g.edges[2].boundary = Some(Boundary::UnknownCall);
    assert_eq!(plan(&m, &g, LOAD, &mut 32), Err("unknown_call"));
}

#[test]
fn invariant_load_requires_an_acyclic_seed_for_every_byte() {
    let mut g = graph(&[(0, 1), (1, 2), (2, 1)]);
    g.edges[2].back_edge = true;
    let mut m = memory(vec![
        ByteDef::Phi { version: 0 },
        ByteDef::Phi { version: 2 },
    ]);
    m.phis = vec![
        phi(1, &[(0, store(8, 2)), (2, ByteDef::Phi { version: 1 })]),
        phi(2, &[(1, ByteDef::Phi { version: 0 })]),
        phi(1, &[(0, store(8, 3)), (2, ByteDef::Phi { version: 3 })]),
        phi(2, &[(1, ByteDef::Phi { version: 2 })]),
    ];
    let once = |v| v == Value(8);
    assert_eq!(plan(&m, &g, LOAD, &mut 32), Err("back_edge"));
    assert_eq!(invariant(&m, &g, LOAD, &mut 7, once), Err("work_limit"));
    assert_eq!(
        invariant(&m, &g, LOAD, &mut 8, once).unwrap(),
        [Piece {
            store: Value(8),
            byte: 2,
            len: 2
        }]
    );
    assert_eq!(
        invariant(&m, &g, LOAD, &mut 8, |_| false),
        Err("repeating_store")
    );

    m.phis[2].inputs[0].source = store(9, 3);
    assert_eq!(
        invariant(&m, &g, LOAD, &mut 8, once),
        Err("repeating_store")
    );
    m.phis[2].inputs[0].source = store(8, 3);
    m.phis[3].inputs[0].source = store(8, 4);
    assert_eq!(
        invariant(&m, &g, LOAD, &mut 8, once),
        Err("ambiguous_writer")
    );
    m.phis[3].inputs[0].source = ByteDef::Unknown {
        reason: Stop::Atomic,
        site: 2,
    };
    assert_eq!(invariant(&m, &g, LOAD, &mut 8, once), Err("atomic"));
    m.phis[3].inputs[0].source = ByteDef::Entry;
    assert_eq!(invariant(&m, &g, LOAD, &mut 8, once), Err("entry_memory"));
    g.edges[2].boundary = Some(Boundary::UnknownCall);
    assert_eq!(invariant(&m, &g, LOAD, &mut 8, once), Err("unknown_call"));
}

#[test]
fn invariant_does_not_use_the_unique_hint_to_seed_a_closed_cycle() {
    let g = graph(&[(1, 1)]);
    let mut m = memory(vec![ByteDef::Phi { version: 0 }]);
    m.phis = vec![phi(1, &[(0, ByteDef::Phi { version: 0 })])];
    assert_eq!(
        invariant(&m, &g, LOAD, &mut 2, |_| true),
        Err("ungrounded_cycle")
    );
}

#[test]
fn one_unresolved_lane_invalidates_the_entire_load() {
    let g = graph(&[]);
    for lane in [
        ByteDef::Entry,
        ByteDef::OffsetCycle {
            anchor: 0,
            displacement: 1,
        },
        ByteDef::Unknown {
            reason: Stop::Atomic,
            site: 1,
        },
        ByteDef::Unknown {
            reason: Stop::Fence,
            site: 1,
        },
        ByteDef::Unknown {
            reason: Stop::CallWrite,
            site: 1,
        },
        ByteDef::Unknown {
            reason: Stop::PossibleAlias,
            site: 1,
        },
    ] {
        let m = memory(vec![store(1, 0), store(1, 1), store(1, 2), lane]);
        assert!(plan(&m, &g, LOAD, &mut 32).is_err());
    }
}
