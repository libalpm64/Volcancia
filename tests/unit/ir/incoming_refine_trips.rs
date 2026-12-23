use super::*;

#[test]
fn unrestricted_plan_ignores_assumptions_and_wrong_entry_edges() {
    let shapes = BTreeMap::from([(
        10,
        Shape {
            entry: 2,
            exit: 3,
            back: 5,
            parent: None,
        },
    )]);
    let rule = |entry_edge, zero_low_image_bits, bounds, excluded| TripRule {
        header: 10,
        entry_edge,
        zero_low_image_bits,
        bounds,
        excluded,
    };
    let rules = [
        rule(2, 0, [0, 64], 1 << 3),
        rule(2, 0, [2, 64], 0),
        rule(2, 14, [5, 50], 0),
        rule(7, 0, [0, 1], 0),
    ];
    let plain = Plan::compile(&shapes, rules.iter(), 0).unwrap();
    assert_eq!(plain.ranges()[&10], [[2, 2], [4, 64]]);
    let branch = |done, exit| {
        plain.0[&10].permits(
            Cursor {
                done,
                required: None,
            },
            exit,
        )
    };
    assert!(!branch(3, true) && branch(3, false));
    assert!(branch(64, true) && !branch(64, false));
    let aligned = Plan::compile(&shapes, rules.iter(), 14).unwrap();
    assert_eq!(aligned.ranges()[&10], [[5, 50]]);
    assert_eq!(
        Plan::compile(&shapes, rules[2..].iter(), 0).unwrap().len(),
        0
    );
    let conflict = rule(2, 0, [3, 3], 0);
    assert!(Plan::compile(&shapes, rules.iter().chain([&conflict]), 0).is_err());
}
