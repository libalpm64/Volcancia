//! A projected load can occur in both a return and a pre-call binding.
//! Retain one complete evidence record per (entry, load RVA). Never union
//! the writers or proof pieces of different projections.
use super::*;
use std::cmp::Reverse;

const TOP: usize = 8;

fn coverage(read: &Json) -> &'static str {
    if read["all_lanes_from_entry"] == true {
        "entry"
    } else if read["all_lanes_have_writers"] == true {
        "writers"
    } else {
        "incomplete"
    }
}

fn status(read: &Json) -> &'static str {
    match read["value_proof"]["status"].as_str() {
        Some("constant") => "constant",
        Some("input") => "input",
        Some("expression" | "loop_sum") => "expression",
        Some("post_call") => "post_call",
        _ => "open",
    }
}

pub(super) fn rank(read: &Json) -> (u8, bool, bool, u64) {
    let value = match status(read) {
        "constant" => 3,
        "input" | "expression" => 2,
        "post_call" => 1,
        _ => 0,
    };
    (
        value,
        coverage(read) != "incomplete",
        read["value_proof"].is_object(),
        read["lanes_checked"].as_u64().unwrap_or_default(),
    )
}

fn select<'a>(
    returns: &'a BTreeMap<u32, Json>,
    inputs: &'a BTreeMap<u32, Json>,
) -> BTreeMap<u32, (&'static str, &'a Json)> {
    let mut selected = BTreeMap::new();
    for (path, table) in [("stack_reads", returns), ("inputs/stack_reads", inputs)] {
        for (&site, read) in table {
            let best = selected.entry(site).or_insert((path, read));
            if rank(read) > rank(best.1) {
                *best = (path, read);
            }
        }
    }
    selected
}

#[derive(Default, Serialize)]
struct Coverage {
    entry: usize,
    writers: usize,
    incomplete: usize,
}

#[derive(Default, Serialize)]
struct Values {
    constant: usize,
    input: usize,
    expression: usize,
    post_call: usize,
    open: usize,
}

#[derive(Default, Serialize)]
struct Counts {
    reads: usize,
    requires_stack_restoration: usize,
    provenance: Coverage,
    values: Values,
    piece_plans: usize,
    bound_from_pieces: usize,
    invariant_plans: usize,
    loop_splits: usize,
    writers_but_open: usize,
}

impl Counts {
    fn add(&mut self, read: &Json) {
        self.reads += 1;
        self.invariant_plans += usize::from(read["value_proof"]["invariant_writer"] == true);
        self.loop_splits += usize::from(read["value_proof"]["loop_sources"].is_object());
        self.requires_stack_restoration += usize::from(read["requires_stack_restoration"] == true);
        match coverage(read) {
            "entry" => self.provenance.entry += 1,
            "writers" => self.provenance.writers += 1,
            _ => self.provenance.incomplete += 1,
        }
        let value = status(read);
        if read["value_proof"]["pieces"]
            .as_array()
            .is_some_and(|pieces| !pieces.is_empty())
        {
            self.piece_plans += 1;
            self.bound_from_pieces +=
                usize::from(matches!(value, "constant" | "input" | "expression"));
        }
        match value {
            "constant" => self.values.constant += 1,
            "input" => self.values.input += 1,
            "expression" => self.values.expression += 1,
            "post_call" => self.values.post_call += 1,
            _ => {
                self.values.open += 1;
                self.writers_but_open += usize::from(coverage(read) == "writers");
            }
        }
    }
}

// One expression may visit the same blocker many times in multiple
// frames. Count distinct reasons at the requested caller use instead.
fn blocked_uses(uses: &[Json]) -> Json {
    let mut projected = 0usize;
    let mut blocked = 0usize;
    let mut reasons = BTreeMap::new();
    let mut examples = BTreeMap::new();
    for (i, u) in uses.iter().enumerate() {
        let Some(stops) = u["propagation"]["blockers"].as_array() else {
            continue;
        };
        projected += 1;
        let mut seen = BTreeSet::new();
        for (j, stop) in stops.iter().enumerate() {
            let Some(reason) = stop["reason"].as_str() else {
                continue;
            };
            if seen.insert(reason) {
                *reasons.entry(reason).or_insert(0usize) += 1;
                examples.entry(reason).or_insert_with(|| json!({
                    "caller":u["caller"], "site":u["site"], "location":u["read"]["location"],
                    "frame":stop["frame"], "evidence":format!("#/uses/{i}/propagation/blockers/{j}")
                }));
            }
        }
        blocked += usize::from(!seen.is_empty());
    }
    let mut ranked: Vec<_> = examples.into_iter().collect();
    ranked.sort_by_key(|(reason, _)| (*reason != "frame_stack_read", Reverse(reasons[reason])));
    let examples = ranked.into_iter().take(TOP).collect::<BTreeMap<_, _>>();
    json!({"projected":projected,"blocked":blocked,"by_reason":reasons,"examples":examples})
}

// Include one successfully projected stack input per caller. Keep both
// pointers so a reader can audit the write and the operand it supplies.
fn examples_by_caller(rows: &BTreeMap<u32, Row>, uses: &[Json]) -> Vec<Json> {
    let indices = rows
        .keys()
        .enumerate()
        .map(|(i, &at)| (at, i))
        .collect::<BTreeMap<_, _>>();
    let mut examples = BTreeMap::new();
    for (i, u) in uses.iter().enumerate() {
        let p = &u["propagation"];
        if p["value_status"] != "constant" && p["value_status"] != "expression" {
            continue;
        }
        for binding in p["bindings"].as_array().into_iter().flatten() {
            let input = &binding["stack_source"];
            let (Some(entry), Some(load)) = (input["entry"].as_u64(), input["site"].as_u64())
            else {
                continue;
            };
            let Some(&index) = indices.get(&(entry as u32)) else {
                continue;
            };
            if binding["parent"] != 0 || binding["site"] != u["site"] {
                continue;
            }
            examples.entry(entry).or_insert_with(||json!({
                "caller":entry,"site":u["site"],"read_at":u["read"]["at"],"location":u["read"]["location"],
                "input":binding["location"],"load":load,"status":p["status"],"form":p["form"],
                "load_evidence":format!("#/entries/{index}/summary/inputs/stack_reads/{load}"),
                "evidence":format!("#/uses/{i}")
            }));
        }
        if examples.len() >= 64 {
            break;
        }
    }
    examples.into_values().collect()
}

pub(super) fn summarize(rows: &BTreeMap<u32, Row>, uses: &[Json]) -> (Json, String) {
    let mut total = Counts::default();
    let mut entries = Vec::new();
    let mut examples = BTreeMap::new();
    let mut open_reasons = BTreeMap::new();
    let mut open_cuts = BTreeMap::new();
    let mut stop_reasons = BTreeMap::new();
    let mut loops = BTreeMap::new();
    for (index, row) in rows.values().enumerate() {
        let Some(s) = &row.summary else { continue };
        let mut counts = Counts::default();
        for (site, (path, read)) in select(&s.stack_reads, &s.inputs.stack_reads) {
            total.add(read);
            counts.add(read);
            let proof = &read["value_proof"];
            if let Some(header) = proof["loop_sources"]["header"].as_u64()
                && loops.len() < 128
            {
                loops.entry((row.entry,header)).or_insert_with(||json!({
                        "entry":row.entry,"header":header,"load":site,
                        "initial_sites":proof["loop_sources"]["initial_sites"],
                        "carried_sites":proof["loop_sources"]["carried_sites"],
                        "evidence":format!("#/entries/{index}/summary/{path}/{site}/value_proof/loop_sources")
                    }));
            }
            let value = status(read);
            let origin = coverage(read);
            if value == "open" {
                let reason = proof["reason"].as_str().unwrap_or("no_value_proof");
                *open_reasons.entry(reason).or_insert(0usize) += 1;
                for (reason, _) in proof["cuts"].as_object().into_iter().flatten() {
                    *open_cuts.entry(reason).or_insert(0usize) += 1;
                }
            }
            let stops = read["stop_examples"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|stop| stop["reason"].as_str().or_else(|| stop["kind"].as_str()))
                .collect::<BTreeSet<_>>();
            for reason in stops {
                *stop_reasons.entry(reason).or_insert(0usize) += 1;
            }
            // One example per binding kind, splitting open values by
            // coverage to show where complete writers still fall short.
            let key = (value, if value == "open" { origin } else { "" });
            examples.entry(key).or_insert_with(|| {
                let mut example = json!({"entry":row.entry, "site":site,"bits":read["bits"],
                    "entry_rsp_offset":read["entry_rsp_offset"],
                    "requires_stack_restoration":read["requires_stack_restoration"],
                    "provenance":origin,"status":value,
                    "evidence":format!("#/entries/{index}/summary/{path}/{site}")});
                if value == "open" {
                    example["reason"] = json!(proof["reason"].as_str().unwrap_or("no_value_proof"));
                } else if let Some(form) = proof["form"].as_str().filter(|v| v.len() <= 160) {
                    example["form"] = json!(form);
                }
                if let Some(pieces) = proof["pieces"].as_array() {
                    example["pieces"] = json!(pieces.len());
                }
                example
            });
        }
        if counts.reads > 0 {
            entries.push((row.entry, index, counts));
        }
    }
    entries.sort_by_key(|(at, _, c)| (Reverse(c.values.open), Reverse(c.reads), *at));
    let mut view = json!(total);
    view["entries_with_reads"] = json!(entries.len());
    view["top_entries"] = Json::Array(
        entries
            .into_iter()
            .take(TOP)
            .map(|(at, index, c)| {
                let mut entry = json!(c);
                entry["entry"] = json!(at);
                entry["evidence"] = json!(format!("#/entries/{index}/summary"));
                entry
            })
            .collect(),
    );
    view["open_reasons"] = json!(open_reasons);
    view["open_cuts"] = json!(open_cuts);
    view["stop_reasons"] = json!(stop_reasons);
    view["examples"] = Json::Array(examples.into_values().collect());
    view["blocked_uses"] = blocked_uses(uses);
    view["loop_examples"] = Json::Array(loops.into_values().collect());
    view["caller_examples"] = Json::Array(examples_by_caller(rows, uses));
    view["scope"] = json!(
        "Projected stack loads only. Count each entry and load RVA once, preferring the strongest value proof. Full writer coverage need not identify a unique source. Piece plans record writer slices. Bound values exclude open and post-call dependencies. Stop examples and open cuts count distinct reasons per load. Caller blockers count each reason once per use across frames. Reasons can overlap. Entries ranked by open values then reads."
    );
    let mut text = String::from("Projected stack reads\n");
    let p = total.provenance;
    let v = total.values;
    writeln!(text, "  {} sites, {} from entry memory, {} with writers for all bytes, {} with incomplete provenance.",
        total.reads,p.entry,p.writers,p.incomplete).unwrap();
    writeln!(text, "  {} constants, {} inputs or expressions, {} dependent on calls, {} open ({} with full writer coverage).",
        v.constant,v.input+v.expression,v.post_call,v.open,total.writers_but_open).unwrap();
    if total.piece_plans != 0 {
        writeln!(text,"  Of {} loads with writer slices, {} have a constant or symbolic binding without explicit post-call inputs.",
            total.piece_plans,total.bound_from_pieces).unwrap();
    }
    if total.loop_splits != 0 || total.invariant_plans != 0 {
        writeln!(text,"  {} invariant writer plans. {} loads distinguish initial and loop-carried writes without choosing a value.",total.invariant_plans,total.loop_splits).unwrap();
    }
    let blocked = &view["blocked_uses"];
    let stack = blocked["by_reason"]["frame_stack_read"]
        .as_u64()
        .unwrap_or_default();
    writeln!(
        text,
        "  Frame-local stack reads block {stack} of {} projected caller uses.",
        blocked["projected"]
    )
    .unwrap();
    text.push_str("  Strict memory SSA stops at possible aliases and opaque calls. Restored stack offsets alone cannot prove a value.\n");
    (view, text)
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/survey_provenance.rs"]
mod tests;
