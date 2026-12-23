//! Import saved, serial checkout evidence. Validate scope and provenance before
//! binding anything. The saved replay is never an input to the new replay.
use super::*;
use serde_json::{Value as Json, json};
use std::{fs, path::Path};
use volcanica_ir::investigation::{
    Investigation,
    observation::{Replay, Sample},
};

fn read(path: &Path, limit: u64) -> Result<Vec<u8>> {
    ensure!(
        fs::metadata(path)?.len() <= limit,
        "oversized evidence file {}",
        path.display()
    );
    fs::read(path).with_context(|| format!("reading {}", path.display()))
}

pub fn import_report(path: &Path, dll: &Analyzer<'_>, graph: &Investigation) -> Result<Json> {
    let report_bytes = read(path, 1 << 20)?;
    let report: Json = serde_json::from_slice(&report_bytes)?;
    ensure!(
        matches!(
            report["schema"].as_str(),
            Some("volcanica.checkout.v2" | "volcanca.checkout.v2")
        ),
        "expected volcanica.checkout.v2"
    );
    let subject = &graph.full["subject"];
    ensure!(
        subject["image_sha256"] == dll.map().sha256,
        "wrong image for graph"
    );
    let layout: Json = serde_json::from_str(LAYOUT_JSON)?;
    ensure!(
        graph.full["layout"] == layout,
        "checkout requires the Cart input layout"
    );
    let builds = report["builds"]
        .as_array()
        .context("missing build records")?;
    let mut found = builds
        .iter()
        .filter(|b| b["dll_sha256"] == subject["image_sha256"]);
    let b = found
        .next()
        .context("no saved build matches the selected image SHA-256")?;
    ensure!(found.next().is_none(), "ambiguous build digest in report");
    let level = b["optimization"].as_str().context("missing build name")?;
    ensure!(matches!(level, "O0" | "O2"), "invalid build name");
    let dir = path
        .parent()
        .context("missing report directory")?
        .join(level);
    let exe = read(&dir.join("checkout.exe"), 16 << 20)?;
    let raw = read(&dir.join("events.jsonl"), 65536)?;
    let trace_hash = volcanica_core::sha256(&raw);
    ensure!(
        b["trace_sha256"] == trace_hash && b["exe_sha256"] == volcanica_core::sha256(&exe),
        "trace or caller SHA-256 differs from saved build"
    );
    let capture = capture(&Analyzer::new(&exe)?, dll, std::str::from_utf8(&raw)?)?;
    ensure!(
        subject["entry_rva"] == format!("{:#x}", capture.total),
        "observations belong to the total entry"
    );
    let saved = b["samples"].as_array().context("missing samples")?;
    ensure!(
        saved.len() == capture.records.len()
            && b["allocations"] == 2
            && b["releases"] == 2
            && b["peak_live_bytes"] == 12,
        "incomplete checkout lifetimes"
    );
    let replay = Replay::new(graph)?;
    let mut events = Vec::new();
    for (record, r) in saved.iter().zip(capture.records) {
        let state = &record["state"];
        ensure!(
            record["object"] == r.object
                && record["frames"] == serde_json::to_value(&r.frames)?
                && state["subtotal"] == r.state.subtotal
                && state["fee"] == r.state.fee
                && state["discount"] == r.state.discount,
            "object, frame, order or captured input mismatch at event {}",
            r.event
        );
        let reported = state["result"]
            .as_u64()
            .and_then(|v| u32::try_from(v).ok())
            .context("invalid saved result")?;
        let mut event = replay
            .apply(&Sample {
                image_sha256: &dll.map().sha256,
                entry_rva: capture.total,
                trace_sha256: &trace_hash,
                event: r.event,
                object: r.object,
                allocated: r.allocated,
                released: r.released,
                ptr: r.ptr,
                bytes: &r.bytes,
                known: &[0xff; 12],
                observed_eax: r.state.result,
            })
            .with_context(|| format!("replaying {level} event {}", r.event))?;
        let mut conflicts = Vec::new();
        if reported != r.state.result {
            conflicts.push("The saved report and raw native result disagree.")
        }
        if !record["replay"].is_null() && record["replay"] != event["prediction_eax"]["value"] {
            conflicts.push("The earlier replay and the new prediction disagree.");
        }
        if event["comparison"] == "contradiction" {
            conflicts.push("Checked replay contradicts the raw native return.");
        }
        // Substitute whole field names for display only. The result is always
        // obtained from the checked evaluator, never by evaluating this text.
        if let Some(case) = graph.full["cases"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["path"] == event["path"])
        {
            let before = graph.full["derived"]["form"]
                .as_str()
                .unwrap_or_else(|| case["form"].as_str().unwrap());
            let mut substitution = String::new();
            for token in before.split_inclusive(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
            {
                let word =
                    token.trim_end_matches(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_');
                match word {
                    "subtotal" => substitution.push_str(&r.state.subtotal.to_string()),
                    "fee" => substitution.push_str(&r.state.fee.to_string()),
                    "discount" => substitution.push_str(&r.state.discount.to_string()),
                    _ => substitution.push_str(word),
                }
                substitution.push_str(&token[word.len()..]);
            }
            event["expression"] =
                json!({"before":before,"substitution":substitution,"output":case["output"]});
        }
        event["conflicts"] = json!(conflicts);
        event["reported_eax"] = json!(reported);
        event["prior_replay"] = record["replay"].clone();
        event["frames"] = json!(r.frames);
        event["frame"] = json!({"root":subject["entry_rva"],"call_site":format!("{:#x}",capture.call_rva),
            "occurrence":events.len()+1,"basis":"One direct total call per checkpoint. Stack PCs were sampled after it returned."});
        event["captured"] = json!({"bytes":r.bytes,"known":vec![255u8;12],"base":"entry.rcx"});
        events.push(event);
    }
    let matched = events
        .iter()
        .filter(|e| e["comparison"] == "matched" && e["conflicts"] == json!([]))
        .count();
    Ok(json!({
        "schema":"volcanica.observations.x64.v1","subject":subject,"build":level,
        "source":{"schema":report["schema"],"report_sha256":volcanica_core::sha256(&report_bytes),
            "exe_sha256":b["exe_sha256"],"trace_sha256":trace_hash,
            "event_number":"1-based events.jsonl line","lifetime":"allocation and release event numbers, exclusive",
            "thread":"unrecorded, serial checkout fixture"},
        "scope":"Only this event and allocation. Predicted stack values use synthetic RSP, RBP and scratch bytes. No global facts changed.",
        "matched":matched,"events":events
    }))
}

/// Keep the static graph separate. Prefer all six scoped outcomes over a
/// longer preview of the evidence list when the compact budget is tight.
pub fn compact_report(base: &Json, overlay: &Json) -> Result<Json> {
    let mut result = base.clone();
    let limit = base["budget"]["byte_limit"].as_u64().unwrap() as usize;
    let rows = overlay["events"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| {
            let mut row = json!({"event":r["event"],"cart":r["object"],
            "inputs":r["inputs"].as_array().unwrap().iter().map(|f|&f["value"]).collect::<Vec<_>>(),
            "native":r["native_eax"],"predicted":r["prediction_eax"]["value"],"path":r["path"],
            "site":r["selection"],"selected":r["selected"]["value"],"unknowns":[r["delta"]["sample_unknowns_before"],r["delta"]["sample_unknowns_after"]],"comparison":r["comparison"]});
            if r["conflicts"] != json!([]) {
                row["conflicts"] = json!(r["conflicts"].as_array().unwrap().len());
                row["report"] = r["reported_eax"].clone();
                row["prior_replay"] = r["prior_replay"].clone();
            }
            row
        })
        .collect::<Vec<_>>();
    result["observations"] = json!({
        "source":"observations.json","build":overlay["build"],"trace_sha256":overlay["source"]["trace_sha256"],
        "inputs":["subtotal","fee","discount"],"global_inputs":overlay["events"][0]["delta"]["open_input_names"],"global_blockers":overlay["events"][0]["delta"]["global_blockers"],"scope":"Per event, unknowns=[before,after]. Inputs are captured u32. Native and predicted compare EAX. Paths and stack writes are predictions. Other runs keep inputs variable.",
        "events":rows,"matched":overlay["matched"]});
    while serde_json::to_vec(&result)?.len() > limit {
        if result["evidence"].as_array_mut().unwrap().pop().is_some() {
            result["omitted_nodes"] = json!(result["omitted_nodes"].as_u64().unwrap() + 1);
        } else if result["context"].get("pressure").is_some() {
            result["context"] = json!({"source":"context.json"});
        } else if result["cases"].as_array_mut().unwrap().pop().is_some() {
            result["omitted_cases"] = json!(result["omitted_cases"].as_u64().unwrap() + 1);
        } else {
            anyhow::bail!("increase --tokens to retain the observation outcomes");
        }
    }
    Ok(result)
}
