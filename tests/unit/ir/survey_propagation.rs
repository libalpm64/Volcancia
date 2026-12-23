use super::*;
use Location::*;

fn id(loc: Location) -> Value {
    Value(Location::all().position(|l| l == loc).unwrap() as u32)
}

// Build verified SSA fixtures with identical local IDs in distinct frames.
// A call is an opaque frontier locally, with an explicit RET continuation.
fn row(entry: u32, target: Option<u32>, updates: &[(Location, Op)]) -> Row {
    row_with_returns(entry, target, updates, &CallReturns::new(), |_| {})
}

pub(in crate::ir::investigation::survey) fn row_with_returns(
    entry: u32,
    target: Option<u32>,
    updates: &[(Location, Op)],
    returned: &CallReturns,
    configure: impl FnOnce(&mut Function),
) -> Row {
    let params: Bindings = Location::all().map(|l| (l, id(l))).collect();
    let mut state = params.clone();
    let mut next = params.len() as u32;
    let mut fresh = || {
        let v = Value(next);
        next += 1;
        v
    };
    let mut definitions = vec![];
    for &(loc, op) in updates {
        let value = fresh();
        definitions.push(Definition {
            value,
            ty: loc.ty(),
            rva: entry,
            op,
        });
        state.insert(loc, value);
    }
    let mut blocks = BTreeMap::new();
    let mut calls = vec![];
    let site = entry + 1;
    let continuation = site + 5;
    let exit = if let Some(target) = target {
        calls.push(uses::Call {
            site,
            continuation,
            entry: Some(target),
            resolution: cfg::Resolution::OtherRange,
            reads: vec![],
            stop: String::new(),
            import: None,
            predicate: None,
            selections: vec![],
        });
        let outputs: Bindings = Location::all().map(|l| (l, fresh())).collect();
        blocks.insert(
            continuation,
            Block {
                params: outputs.clone(),
                definitions: vec![],
                exit_rva: continuation,
                exit: Exit::Return { outputs },
            },
        );
        Exit::UnknownTarget {
            site: Box::new(UnknownTarget {
                dispatch: vec![],
                frontier: Frontier {
                    site_rva: site,
                    kind: FrontierKind::CrossRange,
                    transfer: Transfer::DirectCall,
                    target: TargetExpr::Rva { rva: target },
                    verified: false,
                    continuation_rva: Some(continuation),
                },
                instruction_len: 5,
                inputs: state.clone(),
                condition: None,
                otherwise: None,
                continuation: Some(Target {
                    rva: continuation,
                    arguments: state,
                }),
            }),
        }
    } else {
        Exit::Return { outputs: state }
    };
    blocks.insert(
        entry,
        Block {
            params,
            definitions,
            exit,
            exit_rva: site,
        },
    );
    let mut f = Function {
        range: cfg::CodeRange {
            begin_rva: entry,
            end_rva: continuation + 1,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks,
    };
    configure(&mut f);
    f.verify().unwrap();
    let (a, ev) = flow::Analysis::build(&f);
    let ix = Index {
        copies: flow::copies::Copies::new(&f, &a.control, &a.memory),
        f: &f,
        ev,
        control: &a.control,
        memory: &a.memory,
        layout: None,
        instructions: BTreeMap::new(),
    };
    let facts = Facts::with_returns(&ix.copies, &ix.ev.slots, returned);
    let (returns, stack_reads, _) = outputs::analyze(&ix, &facts);
    let summary = Summary {
        exchange: worklist::snapshot(&f, &facts),
        inputs: inputs(&ix, &facts),
        sources: Default::default(),
        effects: Json::Null,
        returns,
        stack_reads,
        partial: f.is_partial(),
        limits: vec![],
        loops: 0,
        sums: vec![],
        boundaries: Json::Null,
        frontiers: f.frontier_counts(),
        findings: vec![],
    };
    Row {
        entry,
        origin: Some(f.origin),
        instructions: 0,
        unvisited_bytes: 0,
        calls,
        jumps: vec![],
        summary: Some(summary),
        error: None,
    }
}

fn query(rows: &BTreeMap<u32, Row>, loc: Location) -> Json {
    resolve(rows, 10, &rows[&10].calls[0], loc).unwrap()
}

#[test]
fn nested_call_uses_parent_values_and_widths() {
    let rows = BTreeMap::from([
        (
            10,
            row(
                10,
                Some(20),
                &[
                    (Rcx, Op::Constant { bits: u64::MAX }),
                    (Zf, Op::Constant { bits: 1 }),
                ],
            ),
        ),
        (
            20,
            row(
                20,
                Some(30),
                &[(Rdx, Op::binary(Binary::Add, id(Rcx), id(Rcx)))],
            ),
        ),
        (
            30,
            row(
                30,
                None,
                &[
                    (Rax, Op::Not { source: id(Rdx) }),
                    (Zf, Op::Not { source: id(Zf) }),
                ],
            ),
        ),
    ]);
    let r = query(&rows, Rax);
    assert_eq!(r["status"], "partial");
    assert_eq!(r["value_status"], "constant");
    assert_eq!(r["form"], "0x1");
    assert_eq!(r["frames"][1]["parent"], 1);
    assert_eq!(r["bindings"][0]["location"], "rdx");
    assert_eq!(r["bindings"][1]["location"], "rcx");
    let flag = query(&rows, Zf);
    assert_eq!(flag["bits"], 1);
    assert_eq!(flag["form"], "0x0");
}

#[test]
fn caller_entry_and_memory_keep_separate_namespaces() {
    let rows = BTreeMap::from([
        (10, row(10, Some(20), &[(Rdx, Op::Not { source: id(Rsi) })])),
        (20, row(20, None, &[(Rax, Op::test_load(id(Rdx)))])),
    ]);
    let r = query(&rows, Rax);
    assert_eq!(r["value_status"], "expression");
    assert_eq!(r["form"], "read64(not(entry.rsi))@0x14#f1");
    assert_eq!(r["blockers"], json!([]));
}

#[test]
fn missing_binding_or_conflicting_returns_never_become_constants() {
    let mut rows = BTreeMap::from([
        (10, row(10, Some(20), &[(Rax, Op::Constant { bits: 1 })])),
        (20, row(20, None, &[])),
    ]);
    let caller = rows.get_mut(&10).unwrap().summary.as_mut().unwrap();
    caller
        .inputs
        .sites
        .get_mut(&11)
        .unwrap()
        .values
        .remove(&Rax);
    let r = query(&rows, Rax);
    assert_eq!(r["status"], "open");
    assert_eq!(r["blockers"][0]["reason"], "missing_input");
    let other = row(20, None, &[(Rax, Op::Constant { bits: 2 })])
        .summary
        .unwrap()
        .returns
        .pop()
        .unwrap();
    rows.get_mut(&20)
        .unwrap()
        .summary
        .as_mut()
        .unwrap()
        .returns
        .push(other);
    assert_eq!(
        query(&rows, Rax)["blockers"][0]["reason"],
        "varies_by_return"
    );
}

#[test]
fn recursion_and_indirect_transfers_stop() {
    let mut rows = BTreeMap::from([(10, row(10, Some(20), &[])), (20, row(20, Some(10), &[]))]);
    assert_eq!(query(&rows, Rax)["blockers"][0]["reason"], "cycle");
    rows.get_mut(&20).unwrap().calls[0].resolution = cfg::Resolution::Indirect;
    assert_eq!(
        query(&rows, Rax)["blockers"][0]["reason"],
        "external_or_unknown"
    );
    assert!(resolve(&rows, 20, &rows[&20].calls[0], Rax).is_none());
}

#[test]
fn affine_sum_wraps_only_when_its_source_is_grounded() {
    let mut rows = BTreeMap::from([
        (
            10,
            row(10, Some(20), &[(Rsi, Op::Constant { bits: u64::MAX })]),
        ),
        (20, row(20, None, &[])),
    ]);
    for (affine, status) in [(Some((Rsi, 1)), "constant"), (None, "open")] {
        let summary = rows.get_mut(&20).unwrap().summary.as_mut().unwrap();
        let output = summary.returns[0].outputs.get_mut(&Rax).unwrap();
        output.text = "local loop equation".into();
        output.status = "loop_sum";
        output.expr = Expr::Sum(id(Rax), affine);
        let r = query(&rows, Rax);
        assert_eq!(r["value_status"], status);
        if affine.is_some() {
            assert_eq!(r["form"], "0x0");
        } else {
            assert_eq!(r["blockers"][0]["reason"], "frame_loop_sum");
        }
    }
}

#[test]
fn same_image_base_is_symbolic_in_direct_calls() {
    let rows = BTreeMap::from([
        (10, row(10, Some(20), &[])),
        (20, row(20, None, &[(Rax, Op::test_load(id(ImageBase)))])),
    ]);
    let p = query(&rows, Rax);
    assert_eq!(p["status"], "partial", "{p}");
    assert_eq!(p["value_status"], "expression");
    assert_eq!(p["form"], "read64(entry.imagebase)@0x14#f1");
    assert_eq!(p["known_bits"]["known"], 0);
}

#[test]
fn mismatched_sites_and_stack_dependencies_stay_open() {
    let mut rows = BTreeMap::from([
        (10, row(10, Some(20), &[])),
        (20, row(20, None, &[(Rax, Op::Not { source: id(Rsp) })])),
    ]);
    assert_eq!(
        query(&rows, Rax)["blockers"][0]["reason"],
        "untracked_source"
    );
    rows.get_mut(&10).unwrap().calls[0].entry = Some(30);
    assert_eq!(
        query(&rows, Rax)["blockers"][0]["reason"],
        "target_mismatch"
    );
}

// The fixture gives the first definition the ID after the last parameter.
fn temp(i: u32) -> Value {
    Value(Location::all().count() as u32 + i)
}

fn load_stack() -> Op {
    Op::test_load(id(Rsp))
}

#[test]
fn only_proven_entry_bytes_in_the_root_become_symbolic_reads() {
    let mut rows = BTreeMap::from([
        (10, row(10, Some(20), &[(Rax, load_stack())])),
        (20, row(20, None, &[(Rcx, load_stack())])),
    ]);
    let r = query(&rows, Rax);
    assert_eq!(r["value_status"], "expression");
    assert_eq!(r["form"], "read64(entry.rsp + 0x0)@0xa#f0");
    assert_eq!(r["blockers"], json!([]));
    assert_eq!(
        query(&rows, Rcx)["blockers"][0]["reason"],
        "frame_stack_read"
    );
    let inputs = &mut rows.get_mut(&10).unwrap().summary.as_mut().unwrap().inputs;
    assert_eq!(inputs.stack_reads[&10]["all_lanes_from_entry"], true);
    let binding = inputs
        .sites
        .get_mut(&11)
        .unwrap()
        .values
        .get_mut(&Rax)
        .unwrap();
    let Expr::StackRead { conditional, .. } = &mut binding.form.expr else {
        panic!()
    };
    *conditional = true;
    assert_eq!(query(&rows, Rax)["status"], "open");
}

#[test]
fn select_demands_the_chosen_arm_or_both_for_an_unknown_flag() {
    let callee = row(
        20,
        None,
        &[
            (Rbx, load_stack()),
            (Rax, Op::select(id(Zf), id(Rcx), temp(0))),
        ],
    );
    let mut rows = BTreeMap::from([(20, callee)]);
    for condition in [Some(1), Some(0), None] {
        let mut inputs = vec![(Rcx, Op::Constant { bits: 0x55 })];
        if let Some(bits) = condition {
            inputs.push((Zf, Op::Constant { bits }));
        }
        rows.insert(10, row(10, Some(20), &inputs));
        let r = query(&rows, Rax);
        if condition == Some(1) {
            assert_eq!(r["form"], "0x55");
            assert_eq!(r["value_status"], "constant");
            assert_eq!(r["status"], "partial");
            assert_eq!(r["blockers"], json!([]));
        } else {
            assert_eq!(r["blockers"][0]["reason"], "frame_stack_read");
            assert_eq!(r["value_status"], "open");
            if condition.is_none() {
                assert!(r["form"].as_str().unwrap().contains("select("));
            }
        }
        assert!(
            rows[&20]
                .summary
                .as_ref()
                .unwrap()
                .stack_reads
                .contains_key(&20)
        );
    }
}

#[test]
fn caller_masks_can_suppress_a_stack_operand_on_either_side() {
    for (kind, mask) in [(Binary::And, 0), (Binary::Or, u64::MAX)] {
        for (lhs, rhs) in [(temp(0), id(Rcx)), (id(Rcx), temp(0))] {
            let mut rows = BTreeMap::from([
                (10, row(10, Some(20), &[(Rcx, Op::Constant { bits: mask })])),
                (
                    20,
                    row(
                        20,
                        None,
                        &[(Rdx, load_stack()), (Rax, Op::Binary { kind, lhs, rhs })],
                    ),
                ),
            ]);
            let r = query(&rows, Rax);
            assert_eq!(r["value_status"], "constant");
            assert_eq!(r["form"], format!("{mask:#x}"));
            assert_eq!(r["blockers"], json!([]));
            rows.insert(
                10,
                row(10, Some(20), &[(Rcx, Op::Constant { bits: mask ^ 1 })]),
            );
            assert_eq!(
                query(&rows, Rax)["blockers"][0]["reason"],
                "frame_stack_read"
            );
        }
    }
}

#[test]
fn extracted_bit_reaches_an_insert_across_a_frame_boundary() {
    let rows = BTreeMap::from([
        (10, row(10, Some(20), &[(Zf, Op::Constant { bits: 1 })])),
        (
            20,
            row(
                20,
                Some(30),
                &[(Rdx, load_stack()), (Rcx, Op::insert(temp(0), id(Zf), 12))],
            ),
        ),
        (
            30,
            row(
                30,
                None,
                &[
                    (Cf, Op::extract(id(Rcx), 12)),
                    (Pf, Op::extract(id(Rcx), 11)),
                ],
            ),
        ),
    ]);
    let r = query(&rows, Cf);
    assert_eq!(r["flag"], true);
    assert_eq!(r["bindings"][0]["mask"], 1 << 12);
    assert_eq!(r["blockers"], json!([]));
    let other = query(&rows, Pf);
    assert_eq!(other["blockers"][0]["reason"], "frame_stack_read");
    assert_eq!(other["blockers"][0]["frame"], 1);
}

#[test]
fn extension_demands_the_sign_bit_only_for_a_signed_cast() {
    for signed in [false, true] {
        let rows = BTreeMap::from([
            (
                10,
                row(10, Some(20), &[(Rcx, Op::Constant { bits: 0x100 })]),
            ),
            (
                20,
                row(
                    20,
                    None,
                    &[
                        (Rbx, load_stack()),
                        (Cf, Op::extract(temp(0), 2)),
                        (
                            Rdx,
                            Op::Extend {
                                source: temp(1),
                                signed,
                            },
                        ),
                        (Rax, Op::binary(Binary::And, id(Rcx), temp(2))),
                    ],
                ),
            ),
        ]);
        let r = query(&rows, Rax);
        if signed {
            assert_eq!(r["blockers"][0]["reason"], "frame_stack_read");
        } else {
            assert_eq!(r["form"], "0x0");
            assert_eq!(r["value_status"], "constant");
        }
    }
}

#[test]
fn masked_queries_keep_inserted_bits_aligned_and_other_lanes_open() {
    let insert = Op::insert(temp(0), id(Zf), 12);
    let rows = BTreeMap::from([
        (10, row(10, Some(20), &[(Zf, Op::Constant { bits: 1 })])),
        (20, row(20, Some(30), &[(Rdx, load_stack()), (Rcx, insert)])),
        (30, row(30, None, &[])),
    ]);
    let call = &rows[&10].calls[0];
    let bit = resolve_mask(&rows, 10, call, Rcx, 0x1000).unwrap();
    assert_eq!(bit["mask"], 0x1000);
    assert_eq!(bit["form"], "0x1000");
    assert_eq!(bit["value_status"], "constant");
    assert_eq!(bit["status"], "partial");
    assert_eq!(bit["blockers"], json!([]));
    for mask in [0x800, 0x1800] {
        let open = resolve_mask(&rows, 10, call, Rcx, mask).unwrap();
        assert_eq!(open["value_status"], "open");
        assert_eq!(open["mask"], mask);
        let blocker = &open["blockers"][0];
        assert_eq!(blocker["entry"], 20);
        assert_eq!(blocker["site"], 20);
        assert_eq!(blocker["table"], "inputs/stack_reads");
        assert_eq!(blocker["reason"], "frame_stack_read");
        assert_eq!(blocker["reason_detail"], "callee_entry_memory");
    }
    assert_eq!(query(&rows, Rcx)["status"], "open");
}

#[test]
fn masked_queries_reject_invalid_masks_and_qualify_symbolic_results() {
    let rows = BTreeMap::from([
        (
            10,
            row(10, Some(20), &[(Rdx, Op::Constant { bits: 0x1234 })]),
        ),
        (20, row(20, None, &[])),
    ]);
    let call = &rows[&10].calls[0];
    assert!(resolve_mask(&rows, 10, call, Rcx, 0).is_none());
    assert!(resolve_mask(&rows, 10, call, Zf, 3).is_none());
    let symbolic = resolve_mask(&rows, 10, call, Rcx, 0xf0).unwrap();
    assert_eq!(symbolic["form"], "(entry.rcx & 0xf0)");
    assert_eq!(symbolic["value_status"], "expression");
    let constant = resolve_mask(&rows, 10, call, Rdx, 0xf0).unwrap();
    assert_eq!(constant["form"], "0x30");
    assert_eq!(constant["mask"], 0xf0);
    assert_eq!(query(&rows, Rdx)["mask"], u64::MAX);
}
