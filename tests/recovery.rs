//! Synthetic evidence documents exercise the scorer independently of lifting.
use serde_json::{Value as Json, json};
use volcanica::ir::investigation::survey::recovery::{Scorecard, compare};

fn fixture() -> Json {
    let read = json!({"at":15,"location":"rax","mask":0xff00});
    let binding = json!({"frame":1,"parent":0,"site":10,"location":"rsi",
        "form":{"status":"input","text":"entry.rbx"}});
    let open = json!({"status":"open","value_status":"open","mask":u64::MAX,
        "known_bits":{"known":255,"value":1},"bindings":[binding.clone(),binding],
        "blockers":[{"reason":"unknown_source"},{"reason":"unknown_source"}]});
    let full = json!({"status":"constant","value_status":"constant","mask":0xff00,
        "known_bits":{"known":0xff00,"value":0x5a00},"form":"0x5a00","bindings":[],"blockers":[]});
    let load = json!({"all_lanes_have_writers":true,"value_proof":{"status":"open"}});
    let mut proven = load.clone();
    proven["value_proof"] = json!({"status":"expression","form":"entry.rsi"});
    json!({"schema":"volcanica.survey.x64.v1","sha256":"a".repeat(64),
        "summary":{"entries":2,"calls":1,"queried_entries":1,"single_flag_decisions":0,
            "caller_predicates":1,"conditional_moves":{"total":0},"read_status":{"open":1}},
        "entries":[
            {"entry":1,"summary":{"partial":false,"limits":[],"returns":[{"site":19}],
                "stack_reads":{"7":load},"inputs":{"stack_reads":{"7":proven}},
                "effects":{"opaque_calls":[],"writes":{"below_entry_rsp":0,"reaches_entry_rsp_or_higher":1,"unlocated":1}}},
                "calls":[{"site":10,"reads":[read.clone()]}]},
            {"entry":20,"summary":{"partial":true,"limits":[],"returns":[{"site":35}],
                "effects":{"opaque_calls":[],"writes":{"below_entry_rsp":0,"reaches_entry_rsp_or_higher":0,"unlocated":0}}},
                "calls":[]}],
        "demands":{"20":["rax","rbx"]},
        "uses":[{"caller":1,"callee":20,"site":10,"read":read,"propagation":open,"consumed_bits":full}],
        "caller_predicates":[{"caller":1,"site":10,"branch":17,
            "outcome":{"status":"open","reason":"different_outcomes","callee_branch":{"site":30,"relation":"inverted"}}}],
        "behavior":{"entries":[{"entry":1},{"entry":20,"preserved":["rbx"],"open":["rax"]}],
            "selections":[],"stack":{"reads":1}}})
}

fn score(doc: &Json) -> Scorecard {
    let mut s = Scorecard::new();
    s.include(doc).unwrap();
    s
}

#[test]
fn legacy_survey_and_scorecard_remain_comparable() {
    let current = score(&fixture());
    let mut survey = fixture();
    survey["schema"] = json!("volcanca.survey.x64.v1");
    let mut old = json!(score(&survey));
    assert_eq!(old["schema"], "volcanica.recovery.x64.v1");
    old["schema"] = json!("volcanca.recovery.x64.v1");
    let prior: Scorecard = serde_json::from_value(old).unwrap();
    assert_eq!(compare(&prior, &current).unwrap()["counts"]["regressed"], 0);
    survey["schema"] = json!("volcanca.survey.x64.v2");
    assert!(Scorecard::new().include(&survey).is_err());
}

#[test]
fn conditional_evidence_never_counts_as_closed_and_lost_touches_regress() {
    let mut doc = fixture();
    doc["uses"][0]["consumed_bits"] = Json::Null;
    let prior = score(&doc);
    let mask = doc["uses"][0]["propagation"]["mask"].clone();
    doc["uses"][0]["propagation"]["value_cases"] =
        json!({"coverage":"some","mask":mask,"known_cases":1,"total_cases":2});
    let conditional = score(&doc);
    let t = json!(&conditional.totals);
    assert_eq!(t["counts"]["touched_reads"], 1);
    assert!(t["counts"]["closed_reads"].is_null());
    let diff = compare(&prior, &conditional).unwrap();
    assert_eq!(diff["counts"]["newly_touched"], 1);
    assert_eq!(diff["counts"]["gained_closures"], 0);
    assert_eq!(
        compare(&conditional, &prior).unwrap()["counts"]["regressed"],
        1
    );
    doc["uses"][0]["cross_call"] =
        json!({"method":"ssa_replay_v1","closed":true,"mask":255,"paths_checked":1,"cases":[]});
    assert!(Scorecard::new().include(&doc).is_err());
}

#[test]
fn masked_consumer_is_scored_once_and_independent_of_full_register() {
    let doc = fixture();
    let card = json!(score(&doc));
    let t = &card["totals"];
    assert_eq!(t["counts"]["fixed_consumed_bits"], 8);
    assert_eq!(t["counts"]["consumed_bits"], 8);
    assert_eq!(t["counts"]["answered_by_mask_only"], 1);
    assert_eq!(t["counts"]["entries_without_demand"], 1);
    assert_eq!(t["counts"]["preserved_outputs"], 1);
    assert_eq!(t["questions"]["caller_read"]["answered"], 1);
    assert_eq!(t["questions"]["demanded_output"]["partial"], 1);
    assert_eq!(t["questions"]["call_input"]["total"], 1);
    assert_eq!(t["questions"]["caller_predicate"]["fragment"], 1);
    assert_eq!(t["questions"]["stack_value"]["total"], 1);
    assert_eq!(t["questions"]["stack_value"]["answered"], 1);
    assert!(card["verified_claims"].is_null());
    for entry in card["images"]["a".repeat(64)]["entries"]
        .as_object()
        .unwrap()
        .values()
    {
        for item in entry["items"].as_object().unwrap().values() {
            assert!(
                doc.pointer(&item["evidence"].as_str().unwrap()[1..])
                    .is_some()
            );
        }
    }
}

#[test]
fn irrelevant_bits_and_duplicate_blockers_cannot_inflate_coverage() {
    let mut doc = fixture();
    doc["uses"][0]["consumed_bits"] = Json::Null;
    let old = score(&doc);
    let t = json!(&old.totals);
    assert_eq!(t["questions"]["caller_read"]["open"], 1);
    assert_eq!(t["read_blockers"]["unknown_source"], 1);
    assert!(t["counts"]["fixed_consumed_bits"].is_null());
    doc["uses"][0]["propagation"]["known_bits"]["known"] = json!(511);
    let diff = compare(&old, &score(&doc)).unwrap();
    assert_eq!(diff["counts"]["gained_bits"], 1);
    assert_eq!(diff["counts"]["improved"], 1);
    assert_eq!(diff["changes"][0]["after"]["grade"], "fragment");
}

#[test]
fn a_different_blocker_is_not_an_answer() {
    let mut doc = fixture();
    doc["uses"][0]["consumed_bits"] = Json::Null;
    let old = score(&doc);
    doc["uses"][0]["propagation"]["blockers"] = json!([
        {"reason":"frame_stack_read"},{"reason":"external_or_unknown"},{"reason":"frame_stack_read"}
    ]);
    let diff = compare(&old, &score(&doc)).unwrap();
    let b = &diff["read_blockers"]["unknown_source"];
    assert_eq!(b["baseline"], 1);
    assert_eq!(b["other_blocked"], 1);
    assert_eq!(b["other_reasons"]["frame_stack_read"], 1);
    assert_eq!(b["answered"], 0);
    assert_eq!(diff["read_blockers"]["frame_stack_read"]["introduced"], 1);
    let solved = compare(&old, &score(&fixture())).unwrap();
    assert_eq!(solved["read_blockers"]["unknown_source"]["answered"], 1);
    assert_eq!(
        solved["read_blockers"]["unknown_source"]["other_blocked"],
        0
    );
}

#[test]
fn comparison_detects_conflicts_and_keeps_denominator_changes_separate() {
    let mut doc = fixture();
    let original = score(&doc);
    let baseline: Scorecard =
        serde_json::from_slice(&serde_json::to_vec(&original).unwrap()).unwrap();
    let same = compare(&baseline, &original).unwrap();
    assert_eq!(same["changes"], json!([]));
    assert_eq!(same["counts"]["matched"], 6);
    doc["uses"][0]["consumed_bits"]["known_bits"]["value"] = json!(0x5b00);
    doc["uses"][0]["consumed_bits"]["form"] = json!("0x5b00");
    let d = compare(&baseline, &score(&doc)).unwrap();
    assert_eq!(d["counts"]["conflicting_bits"], 1);
    assert_eq!(d["counts"]["changed_answers"], 1);
    doc["uses"][0]["consumed_bits"] = Json::Null;
    doc["uses"][0]["read"]["mask"] = json!(0xff);
    let d = compare(&baseline, &score(&doc)).unwrap();
    assert_eq!(d["counts"]["added"], 1);
    assert_eq!(d["counts"]["removed"], 1);
    assert_eq!(d["counts"]["improved"], 0);
    doc["sha256"] = json!("b".repeat(64));
    assert!(compare(&baseline, &score(&doc)).is_err());
}

#[test]
fn no_success_from_missing_evidence_or_cloned_images() {
    let mut doc = fixture();
    let mut card = score(&doc);
    assert!(card.include(&doc).is_err());
    doc["uses"][0]["propagation"]["known_bits"] = Json::Null;
    assert!(Scorecard::new().include(&doc).is_err());
    doc["uses"][0]["propagation"] = Json::Null;
    doc["uses"][0]["consumed_bits"] = Json::Null;
    let t = json!(&score(&doc).totals);
    assert_eq!(t["questions"]["caller_read"]["unavailable"], 1);
    doc["summary"]["entries"] = json!(0);
    assert!(Scorecard::new().include(&doc).is_err());
}
