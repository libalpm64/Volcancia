use super::*;

#[test]
fn use_counts_deduplicate_repeated_blockers_across_frames() {
    let uses = [
        json!({"propagation":{"blockers":[
            {"frame":1,"reason":"frame_stack_read"},
            {"frame":3,"reason":"frame_stack_read"},
            {"frame":1,"reason":"depth_limit"}]}}),
        json!({"propagation":{"blockers":[{"frame":0,"reason":"frame_stack_read"}]}}),
        json!({"propagation":{"blockers":[]}}),
        json!({"status":"external_or_unknown"}),
    ];
    let blocked = blocked_uses(&uses);
    assert_eq!(blocked["projected"], 3);
    assert_eq!(blocked["blocked"], 2);
    assert_eq!(
        blocked["by_reason"],
        json!({"frame_stack_read":2,"depth_limit":1})
    );
    assert_eq!(
        blocked["examples"]["depth_limit"]["evidence"],
        "#/uses/0/propagation/blockers/2"
    );
}

#[test]
fn count_once_per_entry_and_site_without_inventing_values() {
    let open = json!({"all_lanes_have_writers":true,"requires_stack_restoration":true,
        "value_proof":{"status":"open","reason":"unresolved_source",
            "pieces":[{"site":7}],"cuts":{"unknown_call":4}}});
    let bound = json!({"all_lanes_have_writers":true,
        "value_proof":{"status":"constant","form":"0x5","pieces":[{"site":6}]}});
    let unknown =
        json!({"stop_examples":[{"reason":"possible_alias"},{"reason":"possible_alias"}]});
    let mut rows = BTreeMap::new();
    for entry in 1..=10 {
        let mut inputs = propagation::Inputs::default();
        let mut stack_reads = BTreeMap::from([(41, open.clone())]);
        if entry == 1 {
            inputs.stack_reads.insert(41, bound.clone());
            stack_reads.insert(42, unknown.clone());
        }
        let summary = Summary {
            exchange: Default::default(),
            sources: Default::default(),
            inputs,
            stack_reads,
            effects: Json::Null,
            returns: vec![],
            partial: false,
            limits: vec![],
            loops: 0,
            sums: vec![],
            boundaries: Json::Null,
            frontiers: BTreeMap::new(),
            findings: vec![],
        };
        rows.insert(
            entry,
            Row {
                entry,
                summary: Some(summary),
                origin: None,
                instructions: 0,
                unvisited_bytes: 0,
                calls: vec![],
                jumps: vec![],
                error: None,
            },
        );
    }
    let (view, _) = summarize(&rows, &[]);
    assert_eq!(view["entries_with_reads"], 10);
    assert_eq!(view["reads"], 11);
    assert_eq!(view["values"]["constant"], 1);
    assert_eq!(view["values"]["open"], 10);
    assert_eq!(view["provenance"]["writers"], 10);
    assert_eq!(view["writers_but_open"], 9);
    assert_eq!(view["requires_stack_restoration"], 9);
    assert_eq!(view["piece_plans"], 10);
    assert_eq!(view["bound_from_pieces"], 1);
    assert_eq!(view["open_cuts"]["unknown_call"], 9);
    assert_eq!(view["stop_reasons"]["possible_alias"], 1);
    assert_eq!(view["open_reasons"]["no_value_proof"], 1);
    assert_eq!(view["top_entries"].as_array().unwrap().len(), TOP);
    let survey = json!({"entries":rows.values().collect::<Vec<_>>()});
    let sample = &view["examples"][0];
    let path = sample["evidence"]
        .as_str()
        .unwrap()
        .strip_prefix('#')
        .unwrap();
    assert_eq!(survey.pointer(path), Some(&bound));
}
