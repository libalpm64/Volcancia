use super::*;
use Location::*;
use propagation::tests::row_with_returns;

fn chain(entry: u32, args: &CallReturns) -> Row {
    let target = (entry < 30).then_some(entry + 10);
    let updates = if target.is_some() {
        vec![(Rcx, Op::Constant { bits: 123 })]
    } else {
        vec![
            (Rax, Op::Constant { bits: 42 }),
            (Zf, Op::Constant { bits: 1 }),
        ]
    };
    row_with_returns(entry, target, &updates, args, |f| {
        if target.is_none() {
            return;
        }
        let Exit::UnknownTarget { site } = &mut f.blocks.get_mut(&entry).unwrap().exit else {
            unreachable!()
        };
        site.frontier.kind = FrontierKind::DepthLimit;
        if entry == 20 {
            let next = Value(f.value_count() as u32);
            let b = f.blocks.get_mut(&(entry + 6)).unwrap();
            b.definitions.push(Definition {
                value: next,
                ty: Rax.ty(),
                rva: entry + 6,
                op: Op::Not {
                    source: b.params[&Rax],
                },
            });
            b.exit_rva += 1;
            f.range.end_rva += 1;
            let Exit::Return { outputs } = &mut b.exit else {
                unreachable!()
            };
            outputs.insert(Rax, next);
        }
    })
}

#[test]
fn two_hops_recompute_arithmetic_and_never_forward_pre_call_registers() {
    let mut rows = BTreeMap::from([10, 20, 30].map(|at| (at, chain(at, &CallReturns::new()))));
    let audit = run(&mut rows, chain).unwrap();
    assert_eq!((audit.rounds, audit.revisits, audit.sites), (2, 2, 2));
    let result = &state(&rows[&10]).unwrap().common;
    assert_eq!(result[&Rax].concrete(Rax.ty()), Some(!42));
    assert_eq!(result[&Zf].concrete(Zf.ty()), Some(1));
    assert!(!result.contains_key(&Rcx));
    assert!(!result.contains_key(&Rsp));
}

#[test]
fn recursion_without_a_fact_cannot_bootstrap_itself() {
    let mut rows = BTreeMap::new();
    for (entry, target) in [(10, 20), (20, 10)] {
        rows.insert(
            entry,
            row_with_returns(entry, Some(target), &[], &CallReturns::new(), |f| {
                let Exit::UnknownTarget { site } = &mut f.blocks.get_mut(&entry).unwrap().exit
                else {
                    unreachable!()
                };
                site.frontier.kind = FrontierKind::DepthLimit;
            }),
        );
    }
    assert_eq!(run(&mut rows, |_, _| unreachable!()).unwrap().revisits, 0);
}

#[test]
fn only_intersection_of_all_return_masks_is_published() {
    let a = Registers::from([
        (
            Rax,
            Bits {
                known: 15,
                value: 7,
            },
        ),
        (Zf, Bits { known: 1, value: 1 }),
    ]);
    let b = Registers::from([(Rax, Bits { known: 7, value: 5 })]);
    assert!(delta(&a, &b).is_err());
    assert_eq!(
        meet(a, &b),
        Registers::from([(Rax, Bits { known: 5, value: 5 })])
    );
}

#[test]
fn inferred_targets_do_not_receive_summary_facts() {
    let mut rows = BTreeMap::from([20, 30].map(|at| (at, chain(at, &CallReturns::new()))));
    rows.get_mut(&20).unwrap().calls[0].resolution = cfg::Resolution::InferredEntry;
    assert_eq!(run(&mut rows, |_, _| unreachable!()).unwrap().sites, 0);
}
