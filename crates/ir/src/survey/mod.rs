//! Whole-image static survey. Share one SSA and one incoming fixed point
//! across all architectural return queries for an entry.
use super::*;
use crate::cfg;
use flow::{copies::Copies, incoming::Facts};
use std::{
    fmt::Write,
    sync::atomic::{AtomicUsize, Ordering},
};
mod behavioral;
#[path = "../cross_call/mod.rs"]
mod cross_call;
mod loop_sources;
mod outputs;
mod predicates;
mod propagation;
mod provenance;
pub mod recovery;
mod spill;
mod uses;
mod worklist;
use flow::incoming::CallReturns;

#[derive(Serialize)]
struct Summary {
    #[serde(skip)]
    exchange: worklist::State,
    inputs: propagation::Inputs,
    #[serde(skip)]
    sources: outputs::sources::Table,
    effects: Json,
    returns: Vec<outputs::Return>,
    stack_reads: BTreeMap<u32, Json>,
    partial: bool,
    limits: Vec<&'static str>,
    loops: usize,
    sums: Vec<Json>,
    boundaries: Json,
    frontiers: BTreeMap<FrontierKind, usize>,
    findings: Vec<Json>,
}

#[derive(Serialize)]
struct Row {
    entry: u32,
    origin: Option<cfg::Origin>,
    instructions: usize,
    unvisited_bytes: usize,
    calls: Vec<uses::Call>,
    jumps: Vec<Json>,
    summary: Option<Summary>,
    error: Option<String>,
}

pub struct Report {
    pub json: Json,
    pub text: String,
}

fn summarize(a: &Analyzer<'_>, g: &Graph, calls: &CallReturns) -> Result<Summary> {
    let f = lift::survey_root(a, g)?;
    let (analysis, ev) = flow::Analysis::build(&f);
    let ix = Index::new(&f, g, &analysis, ev, None);
    let facts = Facts::with_returns(&ix.copies, &ix.ev.slots, calls);
    let (returns, stack_reads, copy_limit) = outputs::analyze(&ix, &facts);
    let it = &facts.iterations;
    let mut sums = vec![];
    for v in &it.visits {
        if let Some(p) = &v.register_pair {
            sums.push(
                json!({"header":addr(v.header),"kind":"register_pair","driver":v.register,
                "next_driver":v.next_register,"max_steps":v.shift_bound,"pair":p}),
            );
        }
        for w in &v.words {
            if let Some(s) = &w.exit_value {
                sums.push(
                    json!({"header":addr(v.header),"kind":"stack_word","driver":v.register,
                    "max_steps":v.shift_bound,"exit_value":s,"write":addr(w.store_rva),
                    "entry_rsp_offset":w.entry_rsp_offset}),
                );
            }
        }
    }
    let mut copies = ix.copies.fork();
    let transfers = links::transfers(&ix, &mut copies, &facts);
    let boundaries = if transfers.is_empty() && sums.is_empty() {
        json!([])
    } else {
        let mut cross =
            json!({"indirect":transfers,"iterations":it,"stack_origins":it.stack.report});
        behavior::attach(a, &ix, &facts, &mut cross);
        cross["behavior"]["boundaries"].take()
    };
    let limits = [
        (copy_limit || copies.limited(), "copy work"),
        (facts.limited, "incoming work"),
        (it.limited, "loop work"),
        (it.skipped > 0, "unprojected loops"),
        (ix.memory.limited, "memory SSA work"),
        (ix.control.nesting_limited, "loop nesting"),
    ]
    .into_iter()
    .filter_map(|(hit, why)| hit.then_some(why))
    .collect();
    let mut findings = Vec::new();
    f.visit_findings(&mut |f|findings.push(json!({"kind":f.kind,"site":f.site_rva,"mnemonic":f.mnemonic,"reason":f.kind.description()})));
    let inputs = propagation::inputs(&ix, &facts);
    let sources = outputs::sources::collect(&ix, &facts, &returns, &inputs);
    Ok(Summary {
        exchange: worklist::snapshot(&f, &facts),
        inputs,
        sources,
        effects: behavioral::effects(&ix),
        findings,
        returns,
        stack_reads,
        partial: f.is_partial(),
        limits,
        loops: ix.control.loops.len(),
        sums,
        boundaries,
        frontiers: f.frontier_counts(),
    })
}

fn analyze(a: &Analyzer<'_>, entry: u32, calls: &CallReturns) -> Row {
    let mut row = Row {
        entry,
        origin: None,
        instructions: 0,
        unvisited_bytes: 0,
        calls: vec![],
        jumps: vec![],
        summary: None,
        error: None,
    };
    let result = (|| {
        let mut g = lift::graph_for_lift(a, entry)?;
        if !g.issues.is_empty() && g.instructions().count() >= cfg::MAX_INSTRUCTIONS {
            g = a.survey_graph(entry)?;
        }
        ensure!(g.range.begin_rva == entry, "not an entry");
        row.origin = Some(g.origin);
        row.instructions = g.instructions().count();
        row.unvisited_bytes = g.unvisited_bytes() as usize;
        row.calls = uses::calls(a, &g);
        row.jumps = g
            .edges()
            .filter(|e| e.kind == cfg::EdgeKind::Jump && e.resolution != cfg::Resolution::Block)
            .map(|e| {
                json!({"site":e.from_rva,"target":e.target_rva,"resolution":e.resolution,
                "declared_import":e.slot_rva.and_then(|k|a.imports().get(&k))})
            })
            .collect();
        summarize(a, &g, calls)
    })();
    match result {
        Ok(summary) => row.summary = Some(summary),
        Err(e) => row.error = Some(format!("{e:#}")),
    }
    row
}

fn direct(c: &uses::Call) -> Option<u32> {
    matches!(
        c.resolution,
        cfg::Resolution::OtherRange | cfg::Resolution::InferredEntry
    )
    .then_some(c.entry)
    .flatten()
}

// Keep each expression in its own frame. Only follow an exact full-register
// forwarding edge when all modeled return sites agree. Never invent an ABI
// value or specialize a call via an import label.
fn trace(
    rows: &BTreeMap<u32, Row>,
    call: &uses::Call,
    mut loc: Location,
) -> (&'static str, Vec<Json>) {
    let mut chain = Vec::new();
    let mut dest = direct(call);
    let mut seen = BTreeSet::new();
    for _ in 0..16 {
        let Some(entry) = dest else {
            return (
                if chain.is_empty() {
                    "external_or_unknown"
                } else {
                    "post_call"
                },
                chain,
            );
        };
        if !seen.insert((entry, loc)) {
            return ("cycle", chain);
        }
        let Some(row) = rows.get(&entry) else {
            return ("missing", chain);
        };
        let Some(summary) = &row.summary else {
            return ("failed", chain);
        };
        let mut paths = summary.returns.iter().map(|r| r.outputs.get(&loc));
        let Some(Some(first)) = paths.next() else {
            return ("no_return_output", chain);
        };
        if !paths.all(|v| v == Some(first)) {
            return ("varies_by_return", chain);
        }
        chain.push(
            json!({"entry":entry,"location":loc,"form":first,"partial":summary.partial,
            "return_sites":summary.returns.iter().map(|r|r.site).collect::<Vec<_>>()}),
        );
        let Some((site, next)) = first.forwarded else {
            return (first.status, chain);
        };
        dest = row.calls.iter().find(|c| c.site == site).and_then(direct);
        loc = next;
    }
    ("depth_limit", chain)
}

fn report(a: &Analyzer<'_>, mut rows: BTreeMap<u32, Row>) -> Result<Report> {
    let feedback = worklist::solve(a, &mut rows)?;
    let mut uses = Vec::new();
    let mut counts = BTreeMap::new();
    let mut demands: BTreeMap<u32, BTreeSet<Location>> = BTreeMap::new();
    let mut calls = 0;
    let mut direct_calls = 0;
    let mut consumed = 0;
    let mut body = String::new();
    let mut control = String::new();
    let mut decisions = Vec::new();
    let mut caller_predicates = Vec::new();
    let mut predicate_counts = BTreeMap::new();
    let mut outcomes = BTreeMap::new();
    let mut callee_branches = 0usize;
    let mut selections = Vec::new();
    let mut propagation_counts = BTreeMap::new();
    let mut lane_counts = BTreeMap::new();
    let mut open_with_bits = 0usize;
    let mut open_with_consumed_bits = 0usize;
    let mut cross_call = cross_call::Cache::default();
    let mut candidates = Vec::new();
    for row in rows.values() {
        writeln!(
            body,
            "\n{:#x}   {} instructions   {}",
            row.entry,
            row.instructions,
            row.error.as_deref().unwrap_or_else(|| {
                if row.summary.as_ref().is_some_and(|s| s.partial) {
                    "partial lift"
                } else {
                    "lifted"
                }
            })
        )?;
        if let Some(s) = &row.summary {
            for finding in &s.findings {
                writeln!(
                    body,
                    "  {:#x} {}   {}",
                    finding["site"].as_u64().unwrap(),
                    finding["mnemonic"],
                    finding["reason"]
                )?;
            }
        }
        for c in &row.calls {
            calls += 1;
            if let Some(dest) = direct(c) {
                direct_calls += 1;
                if !c.reads.is_empty() {
                    consumed += 1;
                }
                demands
                    .entry(dest)
                    .or_default()
                    .extend(c.reads.iter().map(|r| r.location));
            }
            let target = c
                .import
                .clone()
                .or_else(|| c.entry.map(addr))
                .unwrap_or_else(|| "indirect".into());
            writeln!(body, "  {:#x} call {target}   {}", c.site, c.stop)?;
            if let Some(predicate) = &c.predicate {
                let view = predicate.describe(&rows, row.entry, c);
                writeln!(
                    control,
                    "  {:#x} call {target}   caller at {:#x} branches if {}   {} [{}]",
                    c.site,
                    predicate.branch,
                    view["taken_if"].as_str().unwrap_or("?"),
                    match view["outcome"]["taken"].as_bool() {
                        Some(true) => "taken",
                        Some(false) => "falls through",
                        None => view["outcome"]["reason"].as_str().unwrap_or("?"),
                    },
                    view["outcome"]["status"].as_str().unwrap_or("open")
                )?;
                let outcome = &view["outcome"];
                let reason = outcome["reason"].as_str().unwrap_or("open");
                *outcomes.entry(reason.to_owned()).or_insert(0usize) += 1;
                let gate = &outcome["callee_branch"];
                if let Some(at) = gate["site"].as_u64() {
                    callee_branches += 1;
                    let relation = if gate["relation"] == "same" {
                        "follows"
                    } else {
                        "inverts"
                    };
                    writeln!(
                        control,
                        "      {relation} callee branch at {at:#x} on modeled returns   {}",
                        gate["form"]["text"]
                            .as_str()
                            .unwrap_or("condition unresolved")
                    )?;
                }
                if gate.is_null() {
                    for case in outcome["by_return"].as_array().into_iter().flatten() {
                        if let Some(rule) = case["decision_rule"]["taken_if"].as_str() {
                            writeln!(
                                control,
                                "      after RET at {:#x}, taken if {rule} on modeled paths",
                                case["site"].as_u64().unwrap()
                            )?;
                        }
                    }
                }
                let status = outcome["status"].as_str().unwrap_or("open");
                *predicate_counts.entry(status.to_owned()).or_insert(0usize) += 1;
                caller_predicates.push(view);
            }
            let start = uses.len();
            let mut flag_projections = BTreeMap::new();
            for read in &c.reads {
                let (status, chain) = trace(&rows, c, read.location);
                *counts.entry(status).or_insert(0usize) += 1;
                let form = chain
                    .first()
                    .and_then(|v| v["form"]["text"].as_str())
                    .unwrap_or("?");
                if let Some(b) = &read.branch {
                    let repeats = b.target == i64::from(c.site);
                    let condition = if b.taken_if_set {
                        form.to_string()
                    } else {
                        format!("not({form})")
                    };
                    writeln!(
                        control,
                        "  {:#x} call {target}   {} {:#x} if {condition}   [{status}]",
                        c.site,
                        if repeats { "repeat at" } else { "branch to" },
                        b.target
                    )?;
                    decisions.push(json!({"caller":row.entry,"site":c.site,"callee":direct(c),
                        "branch":read.at,"target":b.target,"fallthrough":b.fallthrough,
                        "repeats_call":repeats,"taken_if":condition,"status":status}));
                } else if read.role == "transfer_target" {
                    writeln!(
                        control,
                        "  {:#x} call {target}   {} via {form}   [{status}]",
                        c.site, read.instruction
                    )?;
                }
                writeln!(
                    body,
                    "    {:#x} {} uses {} = {}  [{}]",
                    read.at, read.instruction, read.location, form, status
                )?;
                let mut usage = json!({"caller":row.entry,"site":c.site,"callee":direct(c),"read":read,"status":status,"frames":chain});
                if let Some(mut projection) = propagation::project(
                    &rows,
                    row.entry,
                    c,
                    read.location,
                    read.location.ty().mask(),
                ) {
                    let binding = projection.report.take();
                    let known = projection.bits;
                    if Location::FLAGS.contains(&read.location) {
                        flag_projections.insert(read.location, projection);
                    }
                    let status = binding["status"].as_str().unwrap_or("open").to_owned();
                    if status == "open" && known.known != 0 {
                        open_with_bits += 1;
                        let relevant = known.known & read.mask;
                        if relevant != 0 {
                            open_with_consumed_bits += 1;
                            writeln!(
                                body,
                                "      {} & {relevant:#x} = {:#x} on modeled returns   [other bits open]",
                                read.location,
                                known.value & relevant
                            )?;
                        }
                    }
                    // A symbolic choice may agree on the entire slice the
                    // caller uses. Preserve its constant alongside the tree.
                    if (status == "open"
                        || (binding["value_status"] == "expression"
                            && known.known & read.mask == read.mask))
                        && read.mask != read.location.ty().mask()
                        && let Some(part) =
                            propagation::resolve_mask(&rows, row.entry, c, read.location, read.mask)
                    {
                        let scope = part["status"].as_str().unwrap_or("open");
                        if status == "open" {
                            *lane_counts.entry(scope.to_owned()).or_insert(0usize) += 1;
                        }
                        if scope != "open" {
                            writeln!(
                                body,
                                "      read mask {:#x} gives {} [{scope}]",
                                read.mask,
                                part["form"].as_str().unwrap_or("?")
                            )?;
                        }
                        if status == "open" || part["value_status"] == "constant" {
                            usage["consumed_bits"] = part;
                        }
                    }
                    *propagation_counts.entry(status).or_insert(0usize) += 1;
                    let demanded = usage.get("consumed_bits").unwrap_or(&binding);
                    if let Some(cases) = propagation::conditional(demanded) {
                        writeln!(
                            body,
                            "      mask {:#x} fixed in {}/{} modeled cases, possible constants {} (conditional)",
                            read.mask,
                            cases["known_cases"],
                            cases["total_cases"],
                            cases["case_constants"]
                        )?;
                    }
                    let paths = &demanded["path_cases"];
                    if paths["symbolic_cases"].as_u64().unwrap_or(0) > 0 {
                        writeln!(
                            body,
                            "      mask {:#x} has a symbolic expression in {}/{} path cases",
                            read.mask, paths["symbolic_cases"], paths["total_cases"]
                        )?;
                    }
                    match cross_call.explain(a, row, c, read, demanded) {
                        Ok(check) => {
                            writeln!(
                                body,
                                "      cross-call {} with {} checked route(s)",
                                if check["closed"] == true {
                                    "closed"
                                } else {
                                    "conditional"
                                },
                                check["paths_checked"]
                            )?;
                            usage["cross_call"] = check;
                        }
                        Err(diagnostic) => usage["replay_blocked"] = diagnostic,
                    }
                    if usage["cross_call"]["closed"] != true {
                        let check = cross_call.dependency(a, row, c, read);
                        if let Some(origin) = check["scope"].as_str() {
                            writeln!(
                                body,
                                "      conditional value slice from {origin} {:#x} on {} routes, inputs {}",
                                check["origin"].as_u64().unwrap(),
                                check["pairs"],
                                check["inputs"]
                            )?;
                        }
                        if check["method"] == "ssa_call_effects_v1" {
                            candidates.push((uses.len(), row.entry, c, read));
                        }
                        usage["dependency_check"] = check;
                    }
                    usage["propagation"] = binding;
                }
                uses.push(usage);
            }
            let summary = direct(c)
                .and_then(|entry| rows.get(&entry))
                .and_then(|r| r.summary.as_ref());
            for selection in &c.selections {
                if let Some(s) = selection.describe(
                    start,
                    &uses[start..],
                    &mut control,
                    summary,
                    &flag_projections,
                ) {
                    selections.push(s);
                }
            }
        }
    }
    let (composition, computed_returns) =
        cross_call.compose_callers(a, &candidates, &mut uses, &mut body)?;
    let preservation = cross_call.preservation(a, &candidates, &mut uses, &mut body)?;
    let library_effects = cross_call.library_effects(a, &candidates, &uses, &mut body)?;
    let return_edges = cross_call.return_edges(a, &uses, &mut body)?;
    let interprocedural = cross_call.interprocedural(a, &rows, &uses, &candidates, &mut body)?;
    let mut text = String::new();
    let lifted = rows.values().filter(|r| r.summary.is_some()).count();
    let partial = rows
        .values()
        .filter(|r| r.summary.as_ref().is_some_and(|s| s.partial))
        .count();
    let (mut behavior, explanations) = behavioral::summarize(&rows, &uses, &decisions);
    let (stack, stack_text) = provenance::summarize(&rows, &uses);
    behavior["stack"] = stack;
    let selection_counts = json!({"total":selections.len(),
        "constant":selections.iter().filter(|s|s["status"]=="constant").count(),
        "partial":selections.iter().filter(|s|s["status"]=="partial").count(),
        "open":selections.iter().filter(|s|s["status"]=="open").count()});
    behavior["selections"] = Json::Array(selections);
    behavior["selection_scope"] = json!(
        "The selected operand supplies the indicated width if the instruction completes. The source memory access may still fault. Partial results require the assumptions of the linked flag projections."
    );
    let pairs = rows
        .values()
        .filter_map(|r| r.summary.as_ref())
        .flat_map(|s| &s.sums)
        .filter_map(|s| s.get("pair"))
        .collect::<Vec<_>>();
    let mut slices = BTreeMap::new();
    for u in &uses {
        if let Some(d) = u.get("dependency_check") {
            let label = d["scope"]
                .as_str()
                .or_else(|| d["blocked"].as_str())
                .unwrap_or("unknown");
            *slices.entry(label).or_insert(0usize) += 1;
        }
    }
    let summary = json!({"entries":rows.len(),"lifted":lifted,"partial_lifts":partial,"errors":rows.len()-lifted,
        "dependency_checks":slices,"composition":composition,"preservation":preservation,"computed_returns":computed_returns,
        "register_sums":{"examined":pairs.len(),"full_width":pairs.iter().filter(|p|p["exit_value"].is_string()).count(),
            "grounded":pairs.iter().filter(|p|p["grounded"]==true).count()},
        "caller_predicates":caller_predicates.len(),"predicate_outcomes":predicate_counts,
        "predicate_reasons":outcomes,"linked_callee_branches":callee_branches,
        "propagation":propagation_counts,"open_with_known_bits":open_with_bits,
        "open_with_known_consumed_bits":open_with_consumed_bits,
        "conditional_moves":selection_counts,"masked_reads_of_open_values":lane_counts,
        "decoded_instructions":rows.values().map(|r|r.instructions).sum::<usize>(),
        "calls":calls,"direct_calls_to_entries":direct_calls,"direct_calls_with_reads":consumed,
        "queried_entries":demands.values().filter(|v|!v.is_empty()).count(),
        "single_flag_decisions":decisions.len(),"read_status":counts});
    writeln!(text, "Offline image survey   {}", a.map().sha256)?;
    writeln!(
        text,
        "{lifted}/{} entries lifted, {consumed}/{direct_calls} direct call sites with explicit reads",
        rows.len()
    )?;
    writeln!(
        text,
        "Conditional on reaching each return. Calls may stop. Loads refer to memory at their named sites."
    )?;
    writeln!(
        text,
        "Return feedback across {} call sites in {} rounds, {} new branch decisions, {} pending callers",
        feedback.sites,
        feedback.rounds,
        feedback.decisions,
        feedback.pending.len()
    )?;
    writeln!(text, "\n{stack_text}")?;
    writeln!(text, "\n{explanations}")?;
    writeln!(text, "\nControl flow after calls\n{control}")?;
    writeln!(text, "\nCaller-selected outputs")?;
    for (&at, locs) in &demands {
        if locs.is_empty() {
            continue;
        }
        let Some(row) = rows.get(&at) else { continue };
        writeln!(text, "\n{at:#x}   {} instructions", row.instructions)?;
        if let Some(s) = &row.summary {
            if s.returns.is_empty() {
                writeln!(text, "  No modeled RET")?;
            }
            for r in &s.returns {
                for loc in locs {
                    if let Some(v) = r.outputs.get(loc) {
                        writeln!(text, "  {:#x}  {loc} = {}  [{}]", r.site, v.text, v.status)?;
                    }
                }
            }
        } else if let Some(err) = &row.error {
            writeln!(text, "  {err}")?;
        }
    }
    text.push_str("\nAll entries and call sites\n");
    text.push_str(&body);
    let json = json!({"schema":"volcanica.survey.x64.v1","sha256":a.map().sha256,
        "scope":"Static. RVAs use image coordinates. Read masks describe the first explicit use of surviving post-call bits in at most 48 straight-line instructions. RSP and vector lanes excluded. No inference from ABI conventions. Expressions describe modeled, fault-free normal returns only. Each frame has its own entry state. Loads refer to site-local memory. No runtime targets verified.",
        "summary":summary,"library_effects":library_effects,"return_edges":return_edges,
        "interprocedural":interprocedural,
        "return_feedback":feedback,"decisions":decisions,"caller_predicates":caller_predicates,
        "read_sources":propagation::annotate(&rows,&uses),
        "behavior":behavior,"demands":demands,"uses":uses,"entries":rows.into_values().collect::<Vec<_>>()});
    Ok(Report { json, text })
}

/// Analyze every entry independently first. Then revisit callers of stronger
/// summaries in deterministic waves, independent of worker scheduling.
pub fn survey(a: &Analyzer<'_>, jobs: usize) -> Result<Report> {
    ensure!((1..=8).contains(&jobs), "jobs must be between 1 and 8");
    let entries: BTreeSet<_> = a
        .map()
        .functions
        .iter()
        .map(|f| f.range.begin_rva)
        .chain(a.discovery()?.candidates.keys().copied())
        .collect();
    let entries: Vec<_> = entries.into_iter().collect();
    let next = AtomicUsize::new(0);
    let rows = std::thread::scope(|scope| -> Result<BTreeMap<u32, Row>> {
        let mut workers = Vec::new();
        for _ in 0..jobs.min(entries.len()) {
            workers.push(
                std::thread::Builder::new()
                    .stack_size(32 << 20)
                    .spawn_scoped(scope, || {
                        let mut rows = Vec::new();
                        while let Some(&at) = entries.get(next.fetch_add(1, Ordering::Relaxed)) {
                            rows.push((at, analyze(a, at, &CallReturns::new())));
                        }
                        rows
                    })?,
            );
        }
        let mut rows = BTreeMap::new();
        for w in workers {
            rows.extend(
                w.join()
                    .map_err(|_| anyhow::anyhow!("survey worker failed"))?,
            );
        }
        Ok(rows)
    })?;
    report(a, rows)
}
