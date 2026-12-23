use super::*;
use serde_json::Value as Json;

// Evaluate the published graph independently of the lifter, including
// all width changes. Display strings and reported known bits aren't inputs.
struct Terms<'a> {
    rows: BTreeMap<u64, &'a Json>,
    inputs: [u64; 3],
}

impl<'a> Terms<'a> {
    fn new(table: &'a Json) -> Self {
        assert_eq!(table["omitted_expressions"], 0);
        Self {
            rows: table["expressions"]
                .as_array()
                .unwrap()
                .iter()
                .map(|r| (r["ssa"].as_u64().unwrap(), r))
                .collect(),
            inputs: [0; 3],
        }
    }

    fn eval(&self, id: &Json) -> u64 {
        let r = self.rows[&id.as_u64().unwrap()];
        if let Some(input) = r["input"].as_str() {
            return match input {
                "entry.rcx" => self.inputs[0],
                "entry.rdx" => self.inputs[1],
                "entry.r8" => self.inputs[2],
                _ => panic!("unexpected input {r}"),
            };
        }
        let op = &r["op"];
        let val = |k: &str| self.eval(&op[k]);
        let result = match op["op"].as_str().unwrap() {
            "constant" => op["bits"].as_u64().unwrap(),
            "binary" => {
                let (a, b) = (val("lhs"), val("rhs"));
                match op["kind"].as_str().unwrap() {
                    "add" => a.wrapping_add(b),
                    "sub" => a.wrapping_sub(b),
                    "mul" => a.wrapping_mul(b),
                    "and" => a & b,
                    "or" => a | b,
                    "xor" => a ^ b,
                    "l_shr" => a >> b,
                    "shl" => a << b,
                    "eq" => u64::from(a == b),
                    _ => panic!("unexpected binary {op}"),
                }
            }
            "select" => val(if val("condition") != 0 { "yes" } else { "no" }),
            "not" => !val("source"),
            "insert" => {
                let part = self.rows[&op["part"].as_u64().unwrap()];
                let width: u32 = part["ty"].as_str().unwrap()[1..].parse().unwrap();
                let shift = op["offset"].as_u64().unwrap();
                let mask = (u64::MAX >> (64 - width)) << shift;
                (val("base") & !mask) | (val("part") << shift)
            }
            "extend" if op["signed"] == false => val("source"),
            "extract" => val("source") >> op["offset"].as_u64().unwrap(),
            _ => panic!("unexpected expression {r}"),
        };
        let width: u32 = r["ty"].as_str().unwrap()[1..].parse().unwrap();
        result & (u64::MAX >> (64 - width))
    }
}

fn expected(name: &str, [x, y, n]: [u64; 3]) -> (u64, u64) {
    let pairs = (u128::from(n) * u128::from(n.saturating_sub(1)) / 2) as u64;
    let sum = x
        .wrapping_add(y.wrapping_mul(n))
        .wrapping_add(3u64.wrapping_mul(pairs));
    let result = match name {
        "sum_old" => sum,
        "sum_new" => sum.wrapping_add(3u64.wrapping_mul(n)),
        "cancel_trips" => 37,
        "count_by_two" => {
            let count = n & (u64::MAX >> 1);
            return (count, x.wrapping_add(count.wrapping_mul(7)));
        }
        "narrow_trip" => {
            let count = n as u32;
            let result = if count == 0 {
                x
            } else {
                (x as u32).wrapping_add(count.wrapping_mul(5)).into()
            };
            return (count.into(), result);
        }
        "fixed_trips" => return (6, 2),
        "linear_tail" => 13,
        "drifting_tail" => 13u64.wrapping_sub(n),
        _ => unreachable!(),
    };
    (n, result)
}

#[test]
fn changing_words_and_registers_flow_through_the_exit() {
    let (image, rows) = native::<16>("evolution");
    assert_eq!(rows.len(), 512);
    let a = Analyzer::new(&image).unwrap();
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x2008, 40).unwrap();
    let names = [
        "sum_old",
        "sum_new",
        "cancel_trips",
        "count_by_two",
        "narrow_trip",
        "one_changed_byte",
        "different_updates",
        "fixed_trips",
        "linear_tail",
        "drifting_tail",
        "fixed_guard",
        "varying_guard",
        "bypass_guard",
    ];
    for (i, name) in names.into_iter().enumerate() {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, exports)| exports.iter().any(|n| n == name))
            .unwrap();
        let f = ir::lift_at(&a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let graph = f.visit_states().unwrap();
        assert_eq!(graph.limit, None, "{name}");
        let bits = graph.return_rax.unwrap();
        let doc = investigate(&a, entry, "rax", None, None, 2000).unwrap();
        let evolution = &doc.full["cross_block"]["iterations"]["evolution"];
        assert_eq!(evolution["limited"], false);
        let loops = evolution["loops"].as_array().unwrap();
        for row in &rows {
            let args = BTreeMap::from([(Rcx, row[0]), (Rdx, row[1]), (R8, row[2]), (Rsp, 0x2008)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 5000).unwrap();
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(row[i + 3]),
                "{name} {args:?}"
            );
            assert_eq!(bits.value, bits.known & row[i + 3], "{name} {args:?}");
        }
        if name == "different_updates" {
            assert!(loops.is_empty());
            assert_eq!(bits.known, 0);
            continue;
        }
        assert_eq!(loops.len(), 1, "{name}");
        let l = &loops[0];
        if name.ends_with("_guard") {
            let branch = &l["branch"];
            if name == "fixed_guard" {
                let selected = branch["selected_edge"].as_u64().unwrap() as usize;
                let site = branch["site"].as_u64().unwrap() as u32;
                let visits = graph
                    .visits
                    .iter()
                    .filter(|v| v.site == site)
                    .collect::<Vec<_>>();
                assert!(!visits.is_empty());
                for v in visits {
                    assert_eq!(v.next.len(), 1);
                    assert_eq!(v.next[0].edge, selected);
                }
                assert_eq!(bits.concrete(Type::I64), Some(41));
            } else {
                assert_eq!(branch.is_null(), name == "bypass_guard");
                assert!(branch["selected_edge"].is_null());
                assert_eq!(
                    rows.iter().map(|r| r[i + 3]).collect::<BTreeSet<_>>(),
                    BTreeSet::from([41, 79])
                );
                assert_eq!(bits.concrete(Type::I64), None);
            }
            continue;
        }
        let state = l["state"].as_array().unwrap();
        let word = state.iter().find(|s| s["entry_rsp_offset"] == 8);
        if name == "one_changed_byte" {
            assert!(word.is_none());
            assert!(l["reloads"].as_object().unwrap().is_empty());
            assert_eq!(bits.known, 0);
            continue;
        }
        if !matches!(name, "narrow_trip" | "count_by_two") {
            let word = word.unwrap();
            assert_eq!(word["versions"].as_array().unwrap().len(), 8);
            assert!(
                l["reloads"]
                    .as_object()
                    .unwrap()
                    .values()
                    .any(|p| p == &word["parameter"])
            );
            if matches!(name, "sum_old" | "sum_new" | "cancel_trips") {
                assert_eq!(word["driver_step"], 3);
                assert_eq!(word["delta"], if name == "sum_new" { 3 } else { 0 });
            }
        }
        if matches!(name, "linear_tail" | "cancel_trips" | "fixed_trips") {
            assert_eq!(bits.concrete(Type::I64), Some(rows[0][i + 3]), "{name}");
        }
        let mut terms = Terms::new(l);
        let mut check = |values: [u64; 3]| {
            terms.inputs = values;
            let (n, rax) = expected(name, values);
            assert_eq!(terms.eval(&l["back_edges"]["ssa"]), n, "{name} {values:?}");
            assert_eq!(
                terms.eval(&l["return_rax"]["ssa"]),
                rax,
                "{name} {values:?}"
            );
            rax
        };
        for row in &rows {
            assert_eq!(check([row[0], row[1], row[2]]), row[i + 3]);
        }
        // Formula only. Never execute a loop this long.
        for n in [1 << 32, 1 << 63, u64::MAX - 1, u64::MAX] {
            check([u64::MAX - 3, 17, n]);
        }
    }
    eprintln!(
        "{} native evolution comparisons across {} functions",
        rows.len() * names.len(),
        names.len()
    );
}

#[test]
fn loop_exit_joins_pair_registers_and_memory_by_edge() {
    let (image, rows) = native::<15>("rejoin");
    let a = Analyzer::new(&image).unwrap();
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x2008, 40).unwrap();
    let names = [
        "paired",
        "changed",
        "guarded",
        "guard_changed",
        "partial_store",
        "external_arm",
        "fence_arm",
        "independent",
        "three_arms",
        "two_joins",
        "kept_word",
        "possible_alias",
    ];
    assert_eq!(rows.len(), 512);
    let mut replayed = 0;
    for (i, name) in names.into_iter().enumerate() {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, exports)| exports.iter().any(|n| n == name))
            .unwrap();
        let f = ir::lift_at(&a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let graph = f.visit_states().unwrap();
        assert_eq!(graph.limit, None, "{name}");
        let bits = graph.return_rax.unwrap();
        let doc = investigate(&a, entry, "rax", None, None, 2000).unwrap();
        let evo = &doc.full["cross_block"]["iterations"]["evolution"];
        assert_eq!(evo["limited"], false, "{name}");
        let analysis = &evo["loops"][0]["reconvergence"];
        let results = rows.iter().map(|r| r[i + 3]).collect::<BTreeSet<_>>();

        for row in &rows {
            let args = BTreeMap::from([(Rcx, row[0]), (Rdx, row[1]), (R8, row[2]), (Rsp, 0x2008)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 5000).unwrap();
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(row[i + 3]),
                "{name} {args:?}"
            );
            assert_eq!(bits.value, bits.known & row[i + 3], "{name} {args:?}");
        }
        if matches!(name, "external_arm" | "fence_arm") {
            assert!(analysis.is_null(), "{name}");
            assert_eq!(bits.known, 0);
            continue;
        }
        let joins = analysis["joins"].as_array().unwrap();
        assert_eq!(
            joins.len(),
            if matches!(name, "independent" | "two_joins") {
                2
            } else {
                1
            }
        );
        assert_eq!(
            joins[0]["incoming"].as_object().unwrap().len(),
            if name == "three_arms" { 3 } else { 2 }
        );
        let outcomes = analysis["outcomes"].as_array().unwrap();
        match name {
            "paired" | "three_arms" | "two_joins" | "kept_word" => {
                assert_eq!(bits.concrete(Type::I64), Some(13), "{name}");
                assert_eq!(joins[0]["memory_words"], 1);
            }
            "changed" => {
                assert_eq!(results, BTreeSet::from([13, 14]));
                assert_eq!((bits.known, bits.value), (!3, 12));
            }
            "guarded" | "guard_changed" => {
                let branch = outcomes.iter().find(|o| o["kind"] == "branch").unwrap();
                let site = branch["site"].as_u64().unwrap() as u32;
                let visited = graph
                    .visits
                    .iter()
                    .filter(|v| v.site == site)
                    .collect::<Vec<_>>();
                assert!(!visited.is_empty());
                if name == "guarded" {
                    assert_eq!(bits.concrete(Type::I64), Some(41));
                    for visit in visited {
                        assert_eq!(visit.next.len(), 1);
                        assert_eq!(branch["selected_edge"], visit.next[0].edge);
                    }
                } else {
                    assert!(branch["selected_edge"].is_null());
                    assert_eq!(results, BTreeSet::from([41, 79]));
                    assert!(bits.concrete(Type::I64).is_none());
                }
            }
            "independent" => assert_eq!(results, BTreeSet::from([9, 13, 17])),
            "partial_store" => {
                assert!(results.len() > 2);
                assert!(
                    analysis["expressions"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .any(|r| r["op"]["op"] == "insert")
                );
            }
            "possible_alias" => {
                assert_eq!(analysis["unresolved_loads"].as_array().unwrap().len(), 1);
                assert_eq!(bits.known, 0);
                continue;
            }
            _ => unreachable!(),
        }
        assert!(analysis["unresolved_loads"].as_array().unwrap().is_empty());
        let mut terms = Terms::new(analysis);
        for row in &rows {
            terms.inputs = [row[0], row[1], row[2]];
            for join in joins {
                // Each of these fixture joins is reached exactly once.
                let taken = join["incoming"]
                    .as_object()
                    .unwrap()
                    .values()
                    .filter(|g| terms.eval(&g["ssa"]) != 0)
                    .count();
                assert_eq!(taken, 1, "{name}");
            }
            let returns = outcomes
                .iter()
                .filter(|o| o["kind"] == "return_rax" && terms.eval(&o["when"]["ssa"]) != 0)
                .map(|o| terms.eval(&o["value"]["ssa"]))
                .collect::<Vec<_>>();
            assert_eq!(returns, [row[i + 3]], "{name} {:?}", terms.inputs);
            replayed += 1;
        }
    }
    assert_eq!(replayed, 4608);
    eprintln!(
        "{} native join comparisons across {} functions, {replayed} JSON replays",
        rows.len() * names.len(),
        names.len()
    );
}
