use super::*;
use circuit::{Node, key};

fn root(entry: u32, blocks: BTreeMap<u32, Block>) -> Root {
    Root {
        f: Function {
            origin: cfg::Origin::Runtime,
            range: cfg::CodeRange {
                begin_rva: entry,
                end_rva: entry + 16,
                unwind_rva: None,
            },
            blocks,
        },
        calls: Default::default(),
    }
}

#[test]
fn a_missing_or_duplicated_path_cannot_close_and_a_changed_operand_fails_replay() {
    let target = |rva| Target {
        rva,
        arguments: Bindings::new(),
    };
    let ret = |site, v| Block {
        params: Bindings::new(),
        definitions: vec![Definition {
            value: Value(v),
            ty: Type::I64,
            rva: site,
            op: Op::Constant { bits: v.into() },
        }],
        exit_rva: site + 1,
        exit: Exit::Return {
            outputs: BTreeMap::from([(Location::Rax, Value(v))]),
        },
    };
    let callee = root(
        32,
        BTreeMap::from([
            (
                32,
                Block {
                    params: BTreeMap::from([(Location::Cf, Value(0))]),
                    definitions: vec![],
                    exit_rva: 32,
                    exit: Exit::Branch {
                        condition: Value(0),
                        taken: target(34),
                        otherwise: target(36),
                    },
                },
            ),
            (34, ret(34, 1)),
            (36, ret(36, 2)),
        ]),
    );
    let caller = root(
        1,
        BTreeMap::from([
            (
                1,
                Block {
                    params: BTreeMap::from([(Location::Cf, Value(0))]),
                    definitions: vec![],
                    exit_rva: 1,
                    exit: Exit::Call {
                        site: Box::new(DirectCall {
                            target_rva: 32,
                            preferred_base: None,
                            instruction_len: 5,
                            inputs: BTreeMap::from([(Location::Cf, Value(0))]),
                            outputs: Bindings::new(),
                            continuation: target(6),
                            callee: callee.f.clone(),
                        }),
                    },
                },
            ),
            (6, ret(6, 3)),
        ]),
    );
    let before = routes(&caller, Some(1));
    let after = routes(&callee, None);
    assert!(replay::covers(&callee, None, &after.paths));
    assert!(!replay::covers(&callee, None, &after.paths[..1]));
    assert!(!replay::covers(
        &callee,
        None,
        &[after.paths[0].clone(), after.paths[0].clone()]
    ));
    let read = uses::Read {
        location: Location::Rax,
        mask: u64::MAX,
        at: 6,
        instruction: "test".into(),
        role: "data",
        branch: None,
    };
    let q = query(&caller, &callee, 1, &read);
    let (a, b) = (&before.paths[0], &after.paths[0]);
    // Move the same verified call behind an opaque prefix. Block inputs
    // must remain fresh and this proof must fail the entry checker.
    let mut blocks = caller.blocks.clone();
    blocks.insert(
        0,
        Block {
            params: Bindings::new(),
            definitions: vec![],
            exit_rva: 0,
            exit: Exit::UnknownTarget {
                site: Box::new(UnknownTarget {
                    dispatch: vec![],
                    frontier: Frontier {
                        site_rva: 0,
                        kind: FrontierKind::IndirectCall,
                        transfer: Transfer::IndirectCall,
                        target: TargetExpr::Register { value: Value(8) },
                        verified: false,
                        continuation_rva: Some(1),
                    },
                    instruction_len: 1,
                    inputs: Bindings::new(),
                    condition: None,
                    otherwise: None,
                    continuation: Some(target(1)),
                }),
            },
        },
    );
    let partial = root(0, blocks);
    let local = Query {
        caller: &partial,
        ..q
    };
    let mut slice = circuit::build(local, a, b).unwrap();
    assert!(replay::check(local, a, b, &slice).is_none());
    assert!(replay::check_block(local, a, b, &slice).unwrap().complete);
    assert!(replay::check_block(Query { site: 2, ..local }, a, b, &slice).is_none());
    slice.guards.clear();
    assert!(replay::check_block(local, a, b, &slice).is_none());

    // An inferred direct edge is only admissible as a separate conditional
    // leaf result. It cannot upgrade the original full-entry replay.
    let mut leaf = root(32, callee.blocks.clone());
    leaf.f.origin = cfg::Origin::LeafCandidate;
    let mut candidate = root(1, caller.blocks.clone());
    candidate.f.blocks.get_mut(&1).unwrap().exit = Exit::UnknownTarget {
        site: Box::new(UnknownTarget {
            dispatch: vec![],
            frontier: Frontier {
                site_rva: 1,
                kind: FrontierKind::InferredEntry,
                transfer: Transfer::DirectCall,
                target: TargetExpr::Rva { rva: 32 },
                verified: false,
                continuation_rva: Some(6),
            },
            instruction_len: 5,
            inputs: BTreeMap::from([(Location::Cf, Value(0))]),
            condition: None,
            otherwise: None,
            continuation: Some(target(6)),
        }),
    };
    let proposed = Query {
        caller: &candidate,
        callee: &leaf,
        ..q
    };
    let trace = circuit::build(proposed, a, b).unwrap();
    assert!(
        replay::check_block(proposed, a, b, &trace)
            .unwrap()
            .complete
    );
    assert!(!replay::check(proposed, a, b, &trace).unwrap().complete);
    let Exit::UnknownTarget { site } = &mut candidate.f.blocks.get_mut(&1).unwrap().exit else {
        unreachable!()
    };
    site.frontier.target = TargetExpr::Rva { rva: 33 };
    let wrong = Query {
        caller: &candidate,
        callee: &leaf,
        ..q
    };
    assert!(replay::check_block(wrong, a, b, &trace).is_none());
    let mut proof = circuit::build(q, a, b).unwrap();
    assert!(replay::check(q, a, b, &proof).unwrap().complete);
    let Node::Compute { op, .. } = proof.nodes.get_mut(&proof.result).unwrap() else {
        panic!()
    };
    *op = Op::Constant { bits: 12 };
    assert!(replay::check(q, a, b, &proof).is_none());
    let mut proof = circuit::build(q, a, b).unwrap();
    let Node::Argument { source, .. } = proof.nodes.get_mut(&key(1, Value(0))).unwrap() else {
        panic!()
    };
    *source = key(1, Value(0));
    assert!(replay::check(q, a, b, &proof).is_none());
}

#[test]
fn nested_window_checks_the_actual_return_and_cannot_use_the_pre_call_register() {
    use Location::{ImageBase, Rax, Rbx, Rsp};
    let bindings = |values: &[(Location, u32)]| {
        values
            .iter()
            .map(|&(loc, id)| (loc, Value(id)))
            .collect::<Bindings>()
    };
    let input = bindings(&[(Rsp, 0), (Rax, 1), (Rbx, 2), (ImageBase, 3)]);
    let call = UnknownTarget {
        dispatch: vec![],
        frontier: Frontier {
            site_rva: 10,
            kind: FrontierKind::DepthLimit,
            transfer: Transfer::DirectCall,
            target: TargetExpr::Rva { rva: 40 },
            verified: false,
            continuation_rva: Some(15),
        },
        instruction_len: 5,
        inputs: input.clone(),
        condition: None,
        otherwise: None,
        continuation: Some(Target {
            rva: 15,
            arguments: input.clone(),
        }),
    };
    let caller = root(
        10,
        BTreeMap::from([
            (
                10,
                Block {
                    params: input,
                    definitions: vec![],
                    exit_rva: 10,
                    exit: Exit::UnknownTarget {
                        site: Box::new(call),
                    },
                },
            ),
            (
                15,
                Block {
                    params: bindings(&[(Rax, 4)]),
                    definitions: vec![],
                    exit_rva: 16,
                    exit: Exit::Return {
                        outputs: bindings(&[(Rax, 4)]),
                    },
                },
            ),
        ]),
    );
    let callee = root(
        40,
        BTreeMap::from([(
            40,
            Block {
                params: bindings(&[(Rsp, 0)]),
                definitions: vec![Definition {
                    value: Value(1),
                    ty: Type::I64,
                    rva: 40,
                    op: Op::Constant { bits: 17 },
                }],
                exit_rva: 41,
                exit: Exit::Return {
                    outputs: bindings(&[(Rsp, 0), (Rax, 1)]),
                },
            },
        )]),
    );
    let read = uses::Read {
        location: Rax,
        mask: u64::MAX,
        at: 16,
        instruction: "test".into(),
        role: "data",
        branch: None,
    };
    let q = Query {
        window: Some(nested::Window { start: 0, call: 0 }),
        ..query(&caller, &callee, 10, &read)
    };
    let a = &routes(&caller, None).paths[0];
    let b = &routes(&callee, None).paths[0];
    let mut proof = circuit::build(q, a, b).unwrap();
    let checked = replay::check(q, a, b, &proof).unwrap();
    assert!(checked.complete);
    assert_eq!(checked.bits.value, 17);
    assert!(replay::check(Query { site: 11, ..q }, a, b, &proof).is_none());
    assert!(
        replay::check(
            Query {
                window: Some(nested::Window { start: 1, call: 0 }),
                ..q
            },
            a,
            b,
            &proof
        )
        .is_none()
    );
    let mut wrong = caller.f.clone();
    let Exit::UnknownTarget { site } = &mut wrong.blocks.get_mut(&10).unwrap().exit else {
        panic!()
    };
    site.frontier.kind = FrontierKind::InferredEntry;
    let wrong = root(10, wrong.blocks);
    assert!(
        replay::check(
            Query {
                caller: &wrong,
                ..q
            },
            a,
            b,
            &proof
        )
        .is_none()
    );
    proof.nodes.insert(
        key(0, Value(4)),
        Node::Bind {
            source: key(0, Value(1)),
        },
    );
    assert!(replay::check(q, a, b, &proof).is_none());
}

#[test]
fn coverage_ignores_only_cycles_that_cannot_revisit_the_question() {
    let jump = |at, next| Block {
        params: Bindings::new(),
        definitions: vec![],
        exit_rva: at,
        exit: Exit::Jump {
            target: Target {
                rva: next,
                arguments: Bindings::new(),
            },
        },
    };
    let mut f = root(
        1,
        BTreeMap::from([(1, jump(1, 2)), (2, jump(2, 3)), (3, jump(3, 3))]),
    );
    let r = routes(&f, Some(2));
    assert!(!r.cut && replay::covers(&f, Some(2), &r.paths));
    f.f.blocks.insert(3, jump(3, 1));
    assert!(routes(&f, Some(2)).cut);
    assert!(!replay::covers(&f, Some(2), &r.paths));
}

fn wrapper_call(at: u32, target: u32) -> Block {
    let params = Bindings::from([(Location::Rax, Value(0)), (Location::Rbx, Value(1))]);
    Block {
        params: params.clone(),
        definitions: vec![],
        exit_rva: at,
        exit: Exit::UnknownTarget {
            site: Box::new(UnknownTarget {
                dispatch: vec![],
                frontier: Frontier {
                    site_rva: at,
                    kind: FrontierKind::DepthLimit,
                    transfer: Transfer::DirectCall,
                    target: TargetExpr::Rva { rva: target },
                    verified: false,
                    continuation_rva: Some(at + 5),
                },
                instruction_len: 5,
                inputs: params.clone(),
                condition: None,
                otherwise: None,
                continuation: Some(Target {
                    rva: at + 5,
                    arguments: params,
                }),
            }),
        },
    }
}

#[test]
fn wrapper_state_is_fresh_and_a_zeroing_write_can_kill_the_dependency() {
    let caller = root(1, BTreeMap::from([(1, wrapper_call(1, 32))]));
    let read = uses::Read {
        location: Location::Rax,
        mask: u64::MAX,
        at: 6,
        instruction: "test".into(),
        role: "data",
        branch: None,
    };
    for op in [
        Op::test_binary(Binary::Xor, 2, 2),
        Op::test_binary(Binary::Xor, 2, 3),
        Op::test_load(Value(3)),
    ] {
        let tail = Block {
            params: Bindings::from([(Location::Rax, Value(2)), (Location::Rbx, Value(3))]),
            definitions: vec![Definition {
                value: Value(4),
                ty: Type::I64,
                rva: 37,
                op,
            }],
            exit_rva: 40,
            exit: Exit::Return {
                outputs: Bindings::from([(Location::Rax, Value(4))]),
            },
        };
        let callee = root(32, BTreeMap::from([(32, wrapper_call(32, 80)), (37, tail)]));
        let q = query(&caller, &callee, 1, &read);
        let a = Route {
            blocks: vec![1],
            arms: vec![],
        };
        let b = Route {
            blocks: vec![32, 37],
            arms: vec![0],
        };
        let mut proof = circuit::construct(q, &a, &b, true).unwrap();
        let checked = replay::check_effects(q, &a, &b, &proof).unwrap();
        assert!(checked.complete);
        assert!(replay::check_block(q, &a, &b, &proof).is_none());
        assert!(!replay::check(q, &a, &b, &proof).is_some_and(|v| v.complete));
        match op {
            Op::Binary { lhs, rhs, .. } if lhs == rhs => {
                assert_eq!(checked.bits.concrete(Type::I64), Some(0));
                // Pre-call bindings requested by a child are additional
                // proof obligations, even when the old result is constant.
                let extra = key(1, Value(1));
                let mut bound = circuit::with_roots(q, &a, &b, true, &[extra]).unwrap();
                assert!(replay::check_effects(q, &a, &b, &bound).unwrap().complete);
                assert!(!proof.nodes.contains_key(&extra));
                bound.nodes.insert(
                    extra,
                    Node::Argument {
                        location: Location::Rbx,
                        source: key(0, Value(0)),
                    },
                );
                assert!(replay::check_effects(q, &a, &b, &bound).is_none());
                assert!(
                    !proof
                        .nodes
                        .values()
                        .any(|n| matches!(n, Node::PostRegister { .. }))
                );
                let Node::Compute { op, .. } = proof.nodes.get_mut(&proof.result).unwrap() else {
                    panic!()
                };
                *op = Op::Constant { bits: 1 };
            }
            Op::Load { .. } => {
                assert_eq!(
                    proof.nodes[&effects::post_memory(0)],
                    Node::PostMemory { site: 32 }
                );
                proof.nodes.insert(effects::post_memory(0), Node::Memory);
            }
            _ => {
                assert_eq!(
                    proof.nodes[&key(1, Value(2))],
                    Node::PostRegister {
                        site: 32,
                        location: Location::Rax
                    }
                );
                proof.nodes.insert(
                    key(1, Value(2)),
                    Node::Bind {
                        source: key(1, Value(0)),
                    },
                );
            }
        }
        assert!(replay::check_effects(q, &a, &b, &proof).is_none());
    }
}

#[test]
fn a_frontier_in_the_prefix_cannot_be_reused_across_prefixes() {
    for name in ["frontier_result", "call_memory", "undefined_value"] {
        let failure = Failure::new(name);
        assert!(!failure.at(0, 123, None).prefix_independent());
        assert!(!failure.at(2, 123, None).prefix_independent());
        assert!(failure.at(1, 123, None).prefix_independent());
    }
    assert!(!Failure::new("slice_limit").prefix_independent());
    for frame in 0..3 {
        let id = key(frame, Value(72));
        for other in 0..3 {
            assert_eq!(
                circuit::local(other, id),
                (frame == other).then_some(Value(72))
            );
        }
    }
}
