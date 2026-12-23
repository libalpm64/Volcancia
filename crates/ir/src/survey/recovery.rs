//! Stable questions about explicit caller demand. Live and saved surveys
//! share the same scorer. No aggregate "percent understood" is inferred.
use super::*;
#[path = "recovery_compare.rs"]
mod compare;
pub use compare::compare;

const SCHEMA: &str = "volcanica.recovery.x64.v1";
const SCOPE: &str = "Static coverage on modeled normal returns. An answer can be symbolic. Partial answers depend on incomplete analysis. Fragments do not settle the question. No independent verification is inferred from static evidence.";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Grade {
    Answered,
    Partial,
    Fragment,
    Open,
    Unavailable,
}

use Grade::*;

fn answer(partial: bool) -> Grade {
    if partial { Partial } else { Answered }
}

#[derive(Default, Serialize, Deserialize)]
struct Counts {
    total: u64,
    answered: u64,
    partial: u64,
    fragment: u64,
    open: u64,
    unavailable: u64,
}

impl Counts {
    fn add(&mut self, grade: Grade) {
        self.total += 1;
        let n = match grade {
            Answered => &mut self.answered,
            Partial => &mut self.partial,
            Fragment => &mut self.fragment,
            Open => &mut self.open,
            Unavailable => &mut self.unavailable,
        };
        *n += 1;
    }
}

type Histogram = BTreeMap<String, u64>;

#[derive(Default, Serialize, Deserialize)]
pub struct Totals {
    questions: BTreeMap<String, Counts>,
    counts: Histogram,
    read_blockers: Histogram,
}

impl Totals {
    fn count(&mut self, name: &str, n: u64) {
        if n > 0 {
            *self.counts.entry(name.into()).or_default() += n;
        }
    }

    fn merge(&mut self, other: &Self) {
        for (key, c) in &other.questions {
            let t = self.questions.entry(key.clone()).or_default();
            t.total += c.total;
            t.answered += c.answered;
            t.partial += c.partial;
            t.fragment += c.fragment;
            t.open += c.open;
            t.unavailable += c.unavailable;
        }
        for (target, source) in [
            (&mut self.counts, &other.counts),
            (&mut self.read_blockers, &other.read_blockers),
        ] {
            for (key, n) in source {
                *target.entry(key.clone()).or_default() += n;
            }
        }
    }
}

/// Independent of the original static projection grade. Closed is a
/// subset of touched. A fixed fragment alone is not a value explanation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Reach {
    Unexplained,
    Touched,
    Closed,
}

#[derive(Serialize, Deserialize)]
struct Question {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    reach: Option<Reach>,
    grade: Grade,
    reason: String,
    evidence: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    answer: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    fixed: Option<Fixed>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    blockers: BTreeSet<String>,
}

#[derive(Clone, Copy, Serialize, Deserialize)]
struct Fixed {
    mask: u64,
    value: u64,
}

impl Question {
    fn new(grade: Grade, reason: &str, evidence: String) -> Self {
        Self {
            reach: None,
            grade,
            reason: reason.into(),
            evidence,
            answer: None,
            fixed: None,
            blockers: BTreeSet::new(),
        }
    }
}

#[derive(Default, Serialize, Deserialize)]
struct Entry {
    evidence: String,
    limited: bool,
    totals: Totals,
    items: BTreeMap<String, Question>,
}

impl Entry {
    fn record(&mut self, kind: &str, key: String, q: Question) -> Result<()> {
        self.totals
            .questions
            .entry(kind.into())
            .or_default()
            .add(q.grade);
        let id = format!("{kind}/{key}");
        ensure!(
            !self.items.contains_key(&id),
            "duplicate question {id} in {}",
            self.evidence
        );
        self.items.insert(id, q);
        Ok(())
    }
}

#[derive(Serialize, Deserialize)]
struct ImageScore {
    totals: Totals,
    entries: BTreeMap<u32, Entry>,
}

#[derive(Serialize, Deserialize)]
pub struct Scorecard {
    schema: String,
    scope: String,
    verified_claims: Option<u64>,
    pub totals: Totals,
    images: BTreeMap<String, ImageScore>,
}

fn array<'a>(v: &'a Json, key: &str) -> Result<&'a [Json]> {
    v[key]
        .as_array()
        .map(Vec::as_slice)
        .with_context(|| format!("missing survey array {key}"))
}

fn rva(v: &Json, key: &str) -> Result<u32> {
    u32::try_from(
        v[key]
            .as_u64()
            .with_context(|| format!("missing {key} RVA"))?,
    )
    .context("RVA outside image range")
}

fn contains(list: &Json, name: &str) -> bool {
    list.as_array().is_some_and(|a| a.iter().any(|s| s == name))
}

fn form_grade(status: &str, limited: bool) -> Grade {
    match status {
        "expression" | "constant" | "input" => answer(limited),
        "loop_sum" | "post_call" => Fragment,
        _ => Open,
    }
}

// Same load may be in both tables. Use exactly the provenance view's
// preference order, never unioning facts across separate projections.
fn stack(entry: &mut Entry, s: &Json) -> Result<()> {
    let mut selected = BTreeMap::new();
    for (path, table) in [
        ("stack_reads", &s["stack_reads"]),
        ("inputs/stack_reads", &s["inputs"]["stack_reads"]),
    ] {
        for (site, read) in table.as_object().into_iter().flatten() {
            let best = selected.entry(site.parse::<u32>()?).or_insert((path, read));
            if provenance::rank(read) > provenance::rank(best.1) {
                *best = (path, read);
            }
        }
    }
    for (site, (path, read)) in selected {
        let proof = &read["value_proof"];
        let status = proof["status"].as_str().unwrap_or("open");
        let limited = entry.limited || read["requires_stack_restoration"] == true;
        let reason = proof["reason"].as_str().unwrap_or(status);
        let mut q = Question::new(
            form_grade(status, limited),
            reason,
            format!("{}/summary/{path}/{site}", entry.evidence),
        );
        q.answer = proof["form"].as_str().map(str::to_owned);
        if read["all_lanes_from_entry"] == true || read["all_lanes_have_writers"] == true {
            entry.totals.count("stack_reads_with_all_byte_sources", 1);
        }
        entry.record("stack_value", format!("{site:#x}"), q)?;
    }
    Ok(())
}

fn entries(doc: &Json) -> Result<BTreeMap<u32, Entry>> {
    let rows = array(doc, "entries")?;
    let behavior = array(&doc["behavior"], "entries")?;
    ensure!(
        rows.len() == behavior.len() && doc["summary"]["entries"] == rows.len(),
        "inconsistent survey entry count"
    );
    let mut result = BTreeMap::new();
    for (i, (row, b)) in rows.iter().zip(behavior).enumerate() {
        let at = rva(row, "entry")?;
        ensure!(
            rva(b, "entry")? == at,
            "behavior entry order mismatch at {at:#x}"
        );
        let s = &row["summary"];
        let mut e = Entry {
            evidence: format!("#/entries/{i}"),
            ..Default::default()
        };
        e.totals.count("entries", 1);
        let calls = array(row, "calls")?;
        e.totals.count("calls", calls.len() as u64);
        e.totals.count(
            "calls_without_recorded_read",
            calls
                .iter()
                .filter(|c| c["reads"].as_array().is_some_and(Vec::is_empty))
                .count() as u64,
        );
        if s.is_null() {
            e.limited = true;
            e.totals.count("failed_lifts", 1);
        } else {
            e.limited = s["partial"] != false
                || !array(s, "limits")?.is_empty()
                || s["inputs"]["limited"] == true;
            e.totals
                .count("partial_lifts", u64::from(s["partial"] == true));
            e.totals.count(
                "no_modeled_return",
                u64::from(array(s, "returns")?.is_empty()),
            );
            e.totals.count(
                "opaque_calls",
                array(&s["effects"], "opaque_calls")?.len() as u64,
            );
            let w = &s["effects"]["writes"];
            for key in [
                "below_entry_rsp",
                "reaches_entry_rsp_or_higher",
                "unlocated",
            ] {
                let n = w[key].as_u64().context("missing write count")?;
                e.totals.count("modeled_writes", n);
                e.totals.count(&format!("writes_{key}"), n);
            }
            stack(&mut e, s)?;
        }
        // One question per distinct location demanded from this callee,
        // independent of how many callers repeat that demand.
        if let Some(demands) = doc["demands"][at.to_string()].as_array() {
            for loc in demands {
                let loc = loc.as_str().context("invalid output location")?;
                let form = &b["outputs"][loc];
                let (grade, reason) = if s.is_null() || array(s, "returns")?.is_empty() {
                    (Unavailable, "no_return")
                } else if contains(&b["preserved"], loc) {
                    e.totals.count("preserved_outputs", 1);
                    (answer(e.limited), "preserved")
                } else if contains(&b["varying"], loc) {
                    (Open, "varies_by_return")
                } else {
                    let status = form["status"].as_str().unwrap_or("open");
                    (form_grade(status, e.limited), status)
                };
                let mut q = Question::new(grade, reason, format!("#/behavior/entries/{i}"));
                q.answer = form["text"].as_str().map(str::to_owned);
                e.record("demanded_output", loc.into(), q)?;
            }
        }
        // A preserved register is useful evidence, but does not establish
        // a computation. Keep entries without questions out of this denominator.
        if let Some(outputs) = e.totals.questions.get("demanded_output") {
            let all = outputs.answered == outputs.total;
            let only_preserved = e.totals.counts.get("preserved_outputs") == Some(&outputs.total);
            e.totals.count("entries_with_demand", 1);
            if all {
                e.totals.count("all_demanded_outputs_answered", 1);
                e.totals.count(
                    if only_preserved {
                        "all_answered_preserved_only"
                    } else {
                        "all_answered_with_computation"
                    },
                    1,
                );
            }
        } else {
            e.totals.count("entries_without_demand", 1);
        }
        ensure!(result.insert(at, e).is_none(), "duplicate entry {at:#x}");
    }
    Ok(result)
}

// Saved coverage, including impossible prefixes, is a product of
// independently enumerated caller, prior-leaf and copy-return paths.
fn copy_coverage(check: &Json, cases: &[Json]) -> Result<usize> {
    let info = &check["loop"];
    let rule = &info["rule"];
    let exits = array(info, "exit_paths")?;
    let priors = info["prior_paths"]
        .as_u64()
        .context("missing prior count")?;
    let prefixes = info["prefix_paths"]
        .as_u64()
        .context("missing caller count")?;
    let scan = &info["prior_scan"];
    let mut seen = BTreeSet::new();
    let mut callers = BTreeSet::new();
    let mut leaves = BTreeSet::new();
    ensure!(
        !exits.is_empty()
            && cases.iter().any(|r| r["excluded_by_guard"].is_null())
            && matches!(rule["element_bytes"].as_u64(), Some(1 | 2 | 4 | 8))
            && rule["header"].is_u64()
            && rule["latch"].is_u64()
            && rule["source"].is_i64()
            && rule["destination"].is_i64()
            && rule["count"].is_i64(),
        "missing copy rule"
    );
    for r in cases {
        let leaf = &r["preceding_call"];
        let route = &r["return_path"];
        let guards = array(&r["proof"], "guards")?;
        let nodes = &r["proof"]["nodes"];
        let excluded = &r["excluded_by_guard"];
        let whole = r["excluded_prefix"] == true;
        ensure!(
            !whole || !excluded.is_null(),
            "missing excluded prefix guard"
        );
        if !excluded.is_null() {
            ensure!(
                guards.iter().any(|g| g[0] == *excluded
                    && g[1]
                        .as_u64()
                        .is_some_and(|v| (!whole || v >= 0x8000_0000 || v % 2 == 0)
                            && nodes[v.to_string()].is_object())),
                "unknown copy guard"
            );
        }
        ensure!(
            exits.contains(route) && !array(route, "blocks")?.contains(&rule["latch"]),
            "invalid copy route"
        );
        let node_ok = |field: &str, kind: &str, rule: &Json| {
            let Some(id) = info[field].as_u64() else {
                return false;
            };
            let node = &nodes[id.to_string()];
            node["kind"] == kind
                && node["rule"] == *rule
                && ["base", "memory"].iter().all(|k| {
                    node[*k]
                        .as_u64()
                        .is_some_and(|v| nodes[v.to_string()].is_object())
                })
        };
        if array(route, "blocks")?.contains(&rule["header"]) {
            ensure!(
                node_ok("memory_node", "copy_memory", rule),
                "missing copy memory"
            );
        }
        ensure!(
            (priors == 0) == leaf.is_null(),
            "inconsistent prior call count"
        );
        if priors > 0 {
            ensure!(
                leaf["target"].is_u64()
                    && leaf["target"] == leaf["path"]["blocks"][0]
                    && leaf["continuation"].is_u64()
                    && leaf["continuation"] == r["prefix"]["blocks"][1]
                    && nodes[(u32::MAX - 2).to_string()]["kind"] == "push"
                    && nodes[(u32::MAX - 2).to_string()]["continuation"] == leaf["continuation"],
                "missing prior call"
            );
        }
        if !scan.is_null() {
            let blocks = array(&leaf["path"], "blocks")?;
            ensure!(
                blocks.contains(&scan["header"])
                    && !blocks.contains(&scan["latch"])
                    && node_ok("prior_memory_node", "scan_memory", scan),
                "missing prior scan"
            );
        }
        callers.insert(r["prefix"].to_string());
        leaves.insert(leaf.to_string());
        for path in exits.iter().filter(|p| whole || *p == route) {
            ensure!(
                seen.insert(json!([r["prefix"], leaf, path]).to_string()),
                "duplicate copy route"
            );
        }
    }
    if check["closed"] == true {
        ensure!(
            callers.len() as u64 == prefixes
                && leaves.len() as u64 == priors.max(1)
                && seen.len() == callers.len() * leaves.len() * exits.len()
                && info["discharged"] == seen.len() - cases.len(),
            "incomplete copy coverage"
        );
    }
    Ok(seen.len())
}

fn reach(p: &Json, check: &Json, mask: u64, grade: Grade) -> Result<Reach> {
    let mut touched = matches!(grade, Answered | Partial)
        || super::propagation::conditional(p).is_some()
        || p["path_cases"]["symbolic_cases"].as_u64().unwrap_or(0) > 0;
    if !check.is_null() {
        let cases = array(check, "cases")?;
        let nested = check["method"] == "ssa_nested_path_v1";
        if nested {
            ensure!(
                check["closed"] == false && check["coverage_verified"] == false && cases.len() == 1,
                "conditional nested path cannot close a read"
            );
            let c = &cases[0];
            let s = &c["summary"];
            let outer = array(&c["outer_path"], "blocks")?;
            let inner = array(&c["child_path"], "blocks")?;
            let start = s["start_index"].as_u64().context("missing state origin")? as usize;
            let call = s["call_index"].as_u64().context("missing inner call")? as usize;
            let proof = &c["proof"];
            let nodes = &proof["nodes"];
            let guards = array(proof, "guards")?;
            ensure!(
                start <= call
                    && call < outer.len().saturating_sub(1)
                    && s["outer_entry"] == outer[0]
                    && s["origin"]["rva"] == outer[start]
                    && s["continuation"] == outer[call + 1]
                    && s["target"].is_u64()
                    && inner.first() == Some(&s["target"])
                    && if start == 0 {
                        s["origin"]["kind"] == "entry"
                    } else {
                        s["origin"]["kind"] == "after_call" && s["origin"]["site"].is_u64()
                    },
                "missing nested path origin or continuation"
            );
            ensure!(
                s["return_slot_verified"] == true
                    && s["rsp_restored"] == true
                    && c["guards_verified"] == true
                    && nodes["2"]["kind"] == "push"
                    && nodes["2"]["continuation"] == s["continuation"]
                    && nodes["1"]["kind"] == "stack"
                    && !array(s, "transfers")?.is_empty()
                    && array(s, "transfers")?.iter().all(|t| t["parameter"]
                        .as_u64()
                        .is_some_and(|v| nodes[v.to_string()]["kind"] == "bind"
                            && nodes[v.to_string()]["source"] == t["source"]))
                    && (s["result_uses_child"] == true
                        || (s["input_lineage"].is_string()
                            && s["candidate_register"].is_string()
                            && s["candidate_register"] != s["output"]
                            && s["decision_register"].is_string()
                            && (s["input_lineage"] != s["output"]
                                || s["decision_register"] == s["output"])
                            && ["candidate_register", "decision_register"].iter().all(|k| {
                                s["transfers"].as_array().is_some_and(|ts| {
                                    ts.iter().any(|t| {
                                        t["location"] == s[*k]
                                            && t["source"].is_u64()
                                            && t["source"] == t["child_output"]
                                    })
                                })
                            })
                            && guards.contains(&s["consuming_guard"]))),
                "missing nested effect or consumer"
            );
        }
        let copy = check["method"] == "ssa_forward_copy_v1";
        let covered = if copy {
            copy_coverage(check, cases)?
        } else {
            cases.len()
        };
        let scan = check["method"] == "ssa_scan_replay_v1";
        let search = check["method"] == "ssa_indexed_search_v1";
        if search {
            let info = &check["loop"];
            let rule = &info["rule"];
            let priors = info["prior_paths"]
                .as_u64()
                .context("missing prior paths")?;
            let prefix = info["prefix_paths"].as_u64().context("missing prefixes")?;
            let exits = info["exit_paths"].as_u64().context("missing exit paths")?;
            ensure!(
                prefix > 0
                    && exits > 0
                    && prefix
                        .checked_mul(exits)
                        .and_then(|n| n.checked_mul(priors.max(1)))
                        == check["pairs_enumerated"].as_u64()
                    && rule["stride"].as_u64().is_some_and(|v| v > 0)
                    && rule["index_offset"].is_i64()
                    && rule["cursor_offset"].is_i64(),
                "incomplete search summary"
            );
            let mut distinct = BTreeSet::new();
            for case in cases {
                let prior = &case["preceding_call"];
                let ret = &case["return_path"];
                ensure!(
                    distinct.insert(json!([case["prefix"], prior, ret]).to_string())
                        && ret["blocks"].as_array().is_some_and(
                            |b| b.contains(&rule["header"]) && !b.contains(&rule["latch"])
                        )
                        && (case["excluded_by_guard"].is_null()
                            || case["proof"]["guards"].as_array().is_some_and(|g| g
                                .iter()
                                .any(|v| v[0] == case["excluded_by_guard"]))),
                    "invalid indexed search route"
                );
                let nodes = &case["proof"]["nodes"];
                let at = info["memory_node"]
                    .as_u64()
                    .context("missing search memory")?;
                let node = &nodes[at.to_string()];
                ensure!(
                    node["kind"] == "search_memory"
                        && node["rule"] == *rule
                        && ["base", "memory"].iter().all(|k| node[*k]
                            .as_u64()
                            .is_some_and(|v| nodes[v.to_string()].is_object())),
                    "missing indexed search induction evidence"
                );
                ensure!(
                    if priors == 0 {
                        prior.is_null()
                    } else {
                        prior["path"]["blocks"][0].is_u64()
                            && prior["target"] == prior["path"]["blocks"][0]
                            && prior["continuation"] == case["prefix"]["blocks"][1]
                            && prior["continuation"].is_u64()
                            && nodes[(u32::MAX - 2).to_string()]["kind"] == "push"
                            && nodes[(u32::MAX - 2).to_string()]["continuation"]
                                == prior["continuation"]
                    },
                    "missing preceding call evidence"
                );
            }
            ensure!(
                cases.iter().any(|r| r["excluded_by_guard"].is_null()),
                "all search routes excluded"
            );
        }
        if scan {
            let rule = &check["loop"]["rule"];
            let id = check["loop"]["memory_node"]
                .as_u64()
                .context("missing iteration memory")?
                .to_string();
            ensure!(
                rule["header"].is_u64()
                    && rule["latch"].is_u64()
                    && matches!(rule["element_bytes"].as_u64(), Some(1 | 2 | 4 | 8))
                    && cases.iter().any(|r| r["excluded_by_guard"].is_null())
                    && cases.iter().all(|r| {
                        let nodes = &r["proof"]["nodes"];
                        let node = &nodes[&id];
                        node["kind"] == "scan_memory"
                            && node["rule"] == *rule
                            && ["base", "memory"].iter().all(|key| {
                                node[*key]
                                    .as_u64()
                                    .is_some_and(|v| nodes[v.to_string()].is_object())
                            })
                            && r["return_path"]["blocks"].as_array().is_some_and(|b| {
                                b.contains(&rule["header"]) && !b.contains(&rule["latch"])
                            })
                            && (r["excluded_by_guard"].is_null()
                                || r["proof"]["guards"].as_array().is_some_and(|guards| {
                                    guards.iter().any(|g| g[0] == r["excluded_by_guard"])
                                }))
                    }),
                "missing or inconsistent loop induction evidence"
            );
        }
        ensure!(
            (check["method"] == "ssa_replay_v1" || scan || search || copy || nested)
                && check["mask"] == mask
                && !cases.is_empty()
                && check["paths_checked"] == cases.len()
                && cases.iter().all(|r| r["checked"] == true
                    && r["proof"]["result"]
                        .as_u64()
                        .is_some_and(|id| r["proof"]["nodes"][id.to_string()].is_object())),
            "missing cross-call evidence"
        );
        if check["closed"] == true {
            ensure!(
                check["coverage_verified"] == true
                    && check["caller_complete"] == true
                    && check["callee_complete"] == true
                    && check["direct_verified"] == true
                    && check["pairs_enumerated"] == covered
                    && check["cut"] == false
                    && cases.iter().all(|r| r["guards_verified"] == true),
                "incomplete cross-call proof marked closed"
            );
            return Ok(Reach::Closed);
        }
        touched = true;
    }
    Ok(if touched {
        Reach::Touched
    } else {
        Reach::Unexplained
    })
}

fn reads(doc: &Json, entries: &mut BTreeMap<u32, Entry>) -> Result<()> {
    let mut inputs = BTreeSet::new();
    let uses = array(doc, "uses")?;
    let recorded = doc["summary"]["read_status"]
        .as_object()
        .context("missing read counts")?
        .values()
        .try_fold(0u64, |n, v| n.checked_add(v.as_u64()?));
    ensure!(
        recorded == Some(uses.len() as u64),
        "inconsistent caller reads"
    );
    for (i, u) in uses.iter().enumerate() {
        let caller = rva(u, "caller")?;
        let e = entries.get_mut(&caller).context("unknown caller")?;
        let site = rva(u, "site")?;
        let r = &u["read"];
        let at = rva(r, "at")?;
        let loc = r["location"].as_str().context("missing read location")?;
        let mask = r["mask"]
            .as_u64()
            .filter(|m| *m != 0)
            .context("invalid read mask")?;
        let key = format!("{site:#x}/{at:#x}/{loc}/{mask:#x}");
        let full = &u["propagation"];
        let part = &u["consumed_bits"];
        let mut q = Question::new(Unavailable, "no_projection", format!("#/uses/{i}"));
        if full.is_object() {
            let p = if !part.is_null() {
                ensure!(part["mask"] == mask, "consumed mask mismatch at {site:#x}");
                part
            } else {
                full
            };
            let mut fixed = Fixed { mask: 0, value: 0 };
            for (name, projection) in [("propagation", full), ("consumed_bits", part)] {
                if projection.is_null() {
                    continue;
                }
                let proof = &projection["known_bits"];
                let known = proof["known"]
                    .as_u64()
                    .context("survey lacks known-bit evidence, rerun survey")?;
                let value = proof["value"].as_u64().context("missing fixed bits")?;
                ensure!(
                    value & !known == 0
                        && known
                            & !projection["mask"]
                                .as_u64()
                                .context("missing projection mask")?
                            == 0,
                    "invalid known bits"
                );
                ensure!(
                    (fixed.value ^ value) & fixed.mask & known == 0,
                    "conflicting bit evidence at {site:#x}"
                );
                fixed.mask |= known & mask;
                fixed.value |= value & mask;
                for (j, b) in array(projection, "bindings")?.iter().enumerate() {
                    if b["parent"] != 0 || b["frame"] != 1 {
                        continue;
                    }
                    let input = b["location"].as_str().context("missing bound location")?;
                    if !inputs.insert((caller, site, input)) {
                        continue;
                    }
                    let f = &b["form"];
                    let status = f["status"].as_str().unwrap_or("open");
                    let mut dep = Question::new(
                        form_grade(status, e.limited),
                        status,
                        format!("#/uses/{i}/{name}/bindings/{j}"),
                    );
                    dep.answer = f["text"].as_str().map(str::to_owned);
                    e.record("call_input", format!("{site:#x}/{input}"), dep)?;
                }
            }
            let status = p["status"].as_str().context("missing propagation status")?;
            q.grade = match status {
                "constant" | "expression" => answer(p["partial"] == true),
                "partial" => Partial,
                "open" if fixed.mask != 0 => Fragment,
                "open" => Open,
                _ => anyhow::bail!("unknown projection status {status}"),
            };
            q.reason = p["value_status"].as_str().unwrap_or(status).to_owned();
            if matches!(q.grade, Answered | Partial) {
                q.answer = Some(
                    p["form"]
                        .as_str()
                        .context("missing projected answer")?
                        .to_owned(),
                );
            }
            if p["status"] == "open" {
                if let Some(cases) = super::propagation::conditional(p) {
                    let kind = if cases["coverage"] == "all" {
                        "all"
                    } else {
                        "some"
                    };
                    e.totals.count(&format!("conditional_reads_{kind}"), 1);
                }
                if p["path_cases"]["symbolic_cases"].as_u64().unwrap_or(0) > 0 {
                    e.totals.count("reads_with_symbolic_cases", 1);
                }
                for blocker in array(p, "blockers")? {
                    q.blockers
                        .insert(blocker["reason"].as_str().unwrap_or("other").to_owned());
                }
                for reason in &q.blockers {
                    *e.totals.read_blockers.entry(reason.clone()).or_default() += 1;
                }
            }
            let known = full["known_bits"]["known"].as_u64().unwrap_or(0);
            if full["status"] == "open" {
                e.totals.count("open_full_register", 1);
                e.totals
                    .count("open_with_known_bits", u64::from(known != 0));
                e.totals.count(
                    "open_with_known_consumed_bits",
                    u64::from(known & mask != 0),
                );
                e.totals
                    .count("answered_by_mask_only", u64::from(q.grade == Answered));
            }
            let mut level = reach(p, &u["cross_call"], mask, q.grade)?;
            let table = &doc["interprocedural"];
            if let Some(cert) = table["certificates"].get(i.to_string()) {
                let proof = &cert["proof"];
                let prior = &proof["preservation"];
                let target = rva(prior, "target")?;
                let site = rva(prior, "site")?;
                let summary = &table["targets"][target.to_string()];
                ensure!(
                    matches!(
                        table["schema"].as_str(),
                        Some("volcanica.preservation.x64.v2" | "volcanca.preservation.x64.v2")
                    ) && ["caller", "callee", "site", "read"]
                        .iter()
                        .all(|k| cert[*k] == u[*k])
                        && table["sites"][site.to_string()] == target
                        && array(summary, "preserved")?.contains(&json!("rsp"))
                        && proof["method"] == "ssa_replay_v1"
                        && proof["mask"] == mask
                        && reach(p, proof, mask, q.grade)? == Reach::Closed,
                    "invalid nested preservation proof"
                );
                let mut triples = BTreeSet::new();
                let mut prefixes = BTreeSet::new();
                let mut leaves = BTreeSet::new();
                let mut exits = BTreeSet::new();
                for case in array(proof, "cases")? {
                    let call = &case["preceding_call"];
                    let blocks = array(&case["prefix"], "blocks")?;
                    ensure!(
                        blocks.len() >= 2
                            && blocks[0] == caller
                            && blocks[1] == call["continuation"]
                            && call["target"] == target
                            && call["path"]["blocks"][0] == target
                            && case["return_path"]["blocks"][0] == u["callee"]
                            && array(summary, "cases")?
                                .iter()
                                .any(|c| c["path"] == call["path"]),
                        "mismatched prior call"
                    );
                    let key = (
                        case["prefix"].to_string(),
                        call["path"].to_string(),
                        case["return_path"].to_string(),
                    );
                    prefixes.insert(key.0.clone());
                    leaves.insert(key.1.clone());
                    exits.insert(key.2.clone());
                    ensure!(triples.insert(key), "duplicate nested route");
                }
                ensure!(
                    !triples.is_empty()
                        && prefixes.len() == prior["prefixes"].as_u64().unwrap_or(0) as usize
                        && prior["prior_paths"] == leaves.len()
                        && leaves.len() == array(summary, "cases")?.len()
                        && prior["exits"] == exits.len()
                        && triples.len() == prefixes.len() * leaves.len() * exits.len(),
                    "missing nested routes"
                );
                level = Reach::Closed;
            }
            q.reach = Some(level);
            e.totals
                .count("closed_reads", u64::from(level == Reach::Closed));
            e.totals
                .count("touched_reads", u64::from(level >= Reach::Touched));
            e.totals
                .count("unexplained_reads", u64::from(level == Reach::Unexplained));
            e.totals.count("projected_reads", 1);
            e.totals
                .count("consumed_bits", u64::from(mask.count_ones()));
            e.totals
                .count("fixed_consumed_bits", u64::from(fixed.mask.count_ones()));
            q.fixed = Some(fixed);
        }
        if let Some(set) = r["branch"]["taken_if_set"].as_bool() {
            let mut test = Question::new(
                if full.is_null() { Unavailable } else { Open },
                "single_flag",
                q.evidence.clone(),
            );
            if let Some(flag) = full["flag"].as_bool() {
                test.grade = answer(full["status"] != "constant");
                test.answer = Some((flag == set).to_string());
            }
            e.record("flag_branch", key.clone(), test)?;
        }
        e.record("caller_read", key, q)?;
    }
    Ok(())
}

fn conditions(doc: &Json, entries: &mut BTreeMap<u32, Entry>) -> Result<()> {
    for (kind, list, path, field) in [
        (
            "caller_predicate",
            array(doc, "caller_predicates")?,
            "caller_predicates",
            "branch",
        ),
        (
            "conditional_move",
            array(&doc["behavior"], "selections")?,
            "behavior/selections",
            "read_at",
        ),
    ] {
        for (i, p) in list.iter().enumerate() {
            let e = entries
                .get_mut(&rva(p, "caller")?)
                .context("missing predicate caller")?;
            let key = format!("{:#x}/{:#x}", rva(p, "site")?, rva(p, field)?);
            let o = &p["outcome"];
            let reason = o["reason"]
                .as_str()
                .context("survey lacks predicate outcomes, rerun survey")?;
            let grade = match o["status"].as_str() {
                Some("constant") if o["taken"].is_boolean() => answer(o["partial"] == true),
                Some("partial") if o["taken"].is_boolean() => Partial,
                Some("open") if reason == "different_outcomes" => Fragment,
                Some("open")
                    if matches!(
                        reason,
                        "no_direct_summary" | "no_modeled_return" | "missing_projection"
                    ) =>
                {
                    Unavailable
                }
                Some("open") => Open,
                _ => anyhow::bail!("invalid condition outcome at {key}"),
            };
            let mut q = Question::new(grade, reason, format!("#/{path}/{i}"));
            q.answer = o["taken"].as_bool().map(|b| b.to_string());
            let gate = &o["callee_branch"];
            if let Some(relation) = gate["relation"].as_str() {
                q.answer = Some(format!("{relation} {:#x}", rva(gate, "site")?));
                e.totals.count(&format!("{kind}_linked"), 1);
                e.totals.count(
                    &format!("{kind}_linked_with_form"),
                    u64::from(gate["form"].is_object()),
                );
            }
            if gate.is_null()
                && o["by_return"].as_array().is_some_and(|cases| {
                    cases.len() == 1 && cases[0]["decision_rule"]["tree"].is_object()
                })
            {
                // A conditional rule can explain a varying outcome. It
                // does not establish which direction the caller takes.
                e.totals.count(&format!("{kind}_decision_rule"), 1);
            }
            e.record(kind, key, q)?;
        }
    }
    Ok(())
}

impl Scorecard {
    pub fn new() -> Self {
        Self {
            schema: SCHEMA.into(),
            scope: SCOPE.into(),
            verified_claims: None,
            totals: Totals::default(),
            images: BTreeMap::new(),
        }
    }

    /// Digest keys keep image-relative identities stable across moves, workers and runs.
    pub fn include(&mut self, doc: &Json) -> Result<()> {
        ensure!(
            matches!(
                doc["schema"].as_str(),
                Some("volcanica.survey.x64.v1" | "volcanca.survey.x64.v1")
            ),
            "expected survey.json (volcanica.survey.x64.v1)"
        );
        let digest = doc["sha256"]
            .as_str()
            .context("missing image digest")?
            .to_ascii_lowercase();
        ensure!(
            digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit()),
            "invalid image digest"
        );
        ensure!(
            !self.images.contains_key(&digest),
            "duplicate image {digest}"
        );
        let mut entries = entries(doc)?;
        reads(doc, &mut entries)?;
        conditions(doc, &mut entries)?;
        let mut totals = Totals::default();
        for e in entries.values() {
            totals.merge(&e.totals);
        }
        // Denominators must agree with the survey that supplied the evidence.
        let questions = |name: &str| totals.questions.get(name).map_or(0, |c| c.total);
        for (key, n) in [
            ("calls", totals.counts.get("calls").copied().unwrap_or(0)),
            (
                "queried_entries",
                totals
                    .counts
                    .get("entries_with_demand")
                    .copied()
                    .unwrap_or(0),
            ),
            ("caller_predicates", questions("caller_predicate")),
            ("single_flag_decisions", questions("flag_branch")),
        ] {
            ensure!(
                doc["summary"][key] == n,
                "inconsistent survey counter {key}"
            );
        }
        ensure!(
            doc["summary"]["conditional_moves"]["total"] == questions("conditional_move"),
            "inconsistent selection count"
        );
        ensure!(
            doc["behavior"]["stack"]["reads"] == questions("stack_value"),
            "inconsistent stack read count"
        );
        self.totals.merge(&totals);
        self.images.insert(digest, ImageScore { totals, entries });
        Ok(())
    }

    pub fn text(&self) -> String {
        let mut text = format!(
            "Behavioral recovery   {} image(s)\n{}\n",
            self.images.len(),
            SCOPE
        );
        let t = &self.totals;
        let count = |key: &str| t.counts.get(key).copied().unwrap_or(0);
        writeln!(
            text,
            "\nClosed {} / {} projected reads. Touched {} including closed. Unexplained {}.",
            count("closed_reads"),
            count("projected_reads"),
            count("touched_reads"),
            count("unexplained_reads")
        )
        .unwrap();
        writeln!(text,"Closure requires complete route coverage and structural SSA replay. Conditional cases count only toward touched.").unwrap();
        writeln!(text,"\n{} entries, {} partial lifts, {} failed lifts, {} entries without a recorded output demand",
            count("entries"),count("partial_lifts"),count("failed_lifts"),count("entries_without_demand")).unwrap();
        writeln!(
            text,
            "{} calls, {} without a recorded read. {} projected reads.",
            count("calls"),
            count("calls_without_recorded_read"),
            count("projected_reads")
        )
        .unwrap();
        writeln!(text,"All demanded outputs answered for {} of {} entries with recorded demand.\n{} include a computation or input transfer, {} only preserve registers or flags.\n",
            count("all_demanded_outputs_answered"),count("entries_with_demand"),
            count("all_answered_with_computation"),count("all_answered_preserved_only")).unwrap();
        writeln!(
            text,
            "{:<21} {:>7} {:>9} {:>8} {:>9} {:>7} {:>12}",
            "Question", "Total", "Answered", "Partial", "Fragment", "Open", "Unavailable"
        )
        .unwrap();
        for (name, c) in &t.questions {
            writeln!(
                text,
                "{name:<21} {:>7} {:>9} {:>8} {:>9} {:>7} {:>12}",
                c.total, c.answered, c.partial, c.fragment, c.open, c.unavailable
            )
            .unwrap();
        }
        writeln!(text,"\n{} preserved outputs included in demanded outputs.\n{} of {} requested bits have fixed values across modeled returns.\n{} caller predicates linked to callee decisions, {} with an expression.\n{} of {} modeled writes lack a location. {} opaque calls.\nIndependent verification of individual claims is unmeasured.",
            count("preserved_outputs"),count("fixed_consumed_bits"),count("consumed_bits"),
            count("caller_predicate_linked"),count("caller_predicate_linked_with_form"),
            count("writes_unlocated"),count("modeled_writes"),count("opaque_calls")).unwrap();
        if count("conditional_reads_all") + count("conditional_reads_some") > 0 {
            writeln!(text, "Open reads with a conditional constant for every modeled case: {}. For some cases only: {}.",
                count("conditional_reads_all"),count("conditional_reads_some")).unwrap();
        }
        if count("reads_with_symbolic_cases") > 0 {
            writeln!(text, "{} open reads have a symbolic expression for at least one case. This can overlap the conditional constants.",
                count("reads_with_symbolic_cases")).unwrap();
        }
        if count("caller_predicate_decision_rule") > 0 {
            writeln!(text, "{} additional caller predicates have a conditional rule at their sole modeled return.",
                count("caller_predicate_decision_rule")).unwrap();
        }
        let mut reasons: Vec<_> = t.read_blockers.iter().collect();
        reasons.sort_by_key(|(name, n)| (std::cmp::Reverse(**n), *name));
        writeln!(
            text,
            "\nOpen read blockers (one count per reason per read, can overlap)"
        )
        .unwrap();
        for (name, n) in reasons.into_iter().take(10) {
            writeln!(text, "  {n:>7}  {name}").unwrap();
        }
        text
    }
}

impl Default for Scorecard {
    fn default() -> Self {
        Self::new()
    }
}
