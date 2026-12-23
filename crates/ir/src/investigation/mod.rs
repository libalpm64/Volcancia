//! Offline, question-specific explanations. Static graphs are immutable during
//! optional IR replay. No native execution or dynamic call-target resolution.
use super::*;
use crate::cfg::{Analyzer, Graph};
use anyhow::{Context, Result, ensure};
use optimize::memory_flow::{self, Evidence};
use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};

mod behavior;
pub mod branch;
mod continuation;
mod links;
pub mod observation;
mod project;
mod reduce;
#[path = "../survey/mod.rs"]
pub mod survey;
mod trace;
pub mod trials;
use project::Term;

pub const SCHEMA: &str = "volcanica.investigation.x64.v1";
const MAX_PATHS: usize = 32;
const MAX_BLOCKS: usize = 256;
const MAX_WORK: usize = 500_000;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Field {
    pub offset: i64,
    pub bits: u8,
    pub name: String,
}

pub struct Investigation {
    pub full: Json,
    pub compact: Json,
    pub context: Json,
    pub carry: Option<Json>,
    branch: Option<lift::BranchFlags>,
    function: Function,
    bindings: BTreeMap<String, Value>,
}

fn context_summary(row: &Json) -> Json {
    let gadgets = row["gadgets"].as_array().unwrap();
    let slots = row["slots"].as_array().unwrap();
    let captures = slots
        .iter()
        .filter(|s| s["stores"].get("entry.rcx").is_some())
        .collect::<Vec<_>>();
    json!({
        "source":"context.json",
        "classes":row["classes"],"instructions":row["instructions"],"pressure":row["pressure"],
        "flag_gadgets":gadgets.len(),"gadget_examples":gadgets.iter().take(3).map(|g|addr(g["start_rva"].as_u64().unwrap() as u32)).collect::<Vec<_>>(),
        "cmov_pairs":row["rewrites"]["select_pairs"].as_array().unwrap().len(),
        "slots":slots.len(),"rcx_captures":captures.iter().take(3).map(|s|json!({"offset":s["offset"],"bytes":s["bytes"],"store":addr(s["stores"]["entry.rcx"].as_u64().unwrap()as u32),"reads":s["reads"],"forwarded_reads":s["forwarded_reads"]})).collect::<Vec<_>>(),
        "ssa_before":row["rewrites"]["before"],"ssa_after":row["rewrites"]["after"],
        "frontiers":row["frontiers"].as_array().unwrap().len()
    })
}

// The compact document is a projection, never a second inference pass.
// Only spend the examples if that makes the requested evidence fit.
fn make_room(loops: &mut Json, needed: usize) -> Result<usize> {
    let Some(examples) = loops.get_mut("examples").and_then(Json::as_array_mut) else {
        return Ok(0);
    };
    let mut saved = 0;
    for i in (0..examples.len()).rev() {
        saved += serde_json::to_vec(&examples[i])?.len() + usize::from(i != 0);
        if saved >= needed {
            examples.truncate(i);
            return Ok(saved);
        }
    }
    Ok(0)
}

// Prefer evidence over the optional explanation of the lookup pointer.
fn trim_lookup(result: &mut Json, size: &mut usize, bytes: usize, limit: usize) {
    let pointer = "investigation.json#/nodes";
    let saving = result["lookup"].as_str().unwrap().len() - pointer.len();
    if *size + bytes > limit && *size + bytes - saving <= limit {
        *size -= saving;
        result["lookup"] = json!(pointer);
    }
}

// Use a conservative byte allowance rather than claiming an exact tokenizer.
fn compact(full: &Json, budget: usize) -> Result<Json> {
    let nodes = full["nodes"].as_array().unwrap();
    let cases = full["cases"].as_array().unwrap();
    let mut result = json!({
        "schema":"volcanica.investigation.compact.x64.v1",
        "subject":full["subject"],"status":full["status"],"scope":full["scope"],
        "context":full["context"],"limits":full["limits"],"derived":full["derived"],
        "budget":{"target_tokens":budget,"byte_limit":budget*2},
        "lookup":"investigation.json#/nodes by id. Counts exclude the separate function inventory.",
        "omitted_nodes":nodes.len(),"omitted_cases":cases.len(),"cases":[],"evidence":[]
    });
    let contradicted = cases
        .iter()
        .filter(|c| c["status"] == "contradicted")
        .count();
    if contradicted > 0 {
        result["contradicted_paths"] = json!(contradicted);
    }
    let limit = budget * 2;
    if let Some(b) = full.get("branch") {
        result["branch"] = json!({"rva":b["rva"],"flags":b["flags"],"taken":b["taken"],
            "fallthrough":b["fallthrough"],"header":b["loop"]["header"],"cyclic":b["loop"].is_object()});
    }
    let links = links::compact(&full["cross_block"]);
    if links != json!({})
        && serde_json::to_vec(&result)?.len() + serde_json::to_vec(&links)?.len() + 850 <= limit
    {
        result["cross_block"] = links;
    }
    let mut size = serde_json::to_vec(&result)?.len();
    ensure!(size <= limit, "token budget too small for fixed metadata");
    let mut wanted = BTreeSet::new();
    let mut producers = BTreeSet::new();
    let mut visible = 0;
    for case in cases {
        let mut item = json!({"path":case["path"],"site":case["site"],"output":case["output"],"form":case["form"],"status":case["status"],"requires":case["requires"]});
        if let Some(t) = case.get("lineage") {
            let transfers = t["transfers"].as_array().unwrap();
            let inputs = t["inputs"].as_array().unwrap();
            item["lineage"] = json!({"producer":t["producer"],"producer_rva":t["producer_rva"],"producer_offset":t["producer_offset"],
                "value_nodes":t["value_nodes"],"guard_nodes":t["guard_nodes"],
                "value_blockers":t["value_blockers"].as_array().unwrap().len(),"guard_blockers":t["guard_blockers"].as_array().unwrap().len(),
                "inputs":inputs.iter().take(3).collect::<Vec<_>>(),"more_inputs":inputs.len().saturating_sub(3),
                "transfers":transfers.len(),"longest_transfer":transfers.first()});
        }
        if let Some(calls) = case["call_conditions"].as_array() {
            item["call_conditions"] = json!(calls.iter().take(2).collect::<Vec<_>>());
            item["more_call_conditions"] = json!(calls.len().saturating_sub(2));
        }
        if !case["destination"].is_null() {
            item["destination"] = case["destination"].clone();
        }
        if case["known_bits"]["known"]
            .as_u64()
            .is_some_and(|mask| mask != 0)
        {
            item["known_bits"] = case["known_bits"].clone();
        }
        if let Some(limit) = case["reasoning"]["limit"].as_str() {
            item["proof_limit"] = json!(limit);
        }
        if let Some(at) = case.get("contradicted_at") {
            item["contradicted_at"] = at.clone();
        }
        if let Some(flags) = case.get("flag_sources") {
            item["flag_sources"] = flags.clone();
        }
        let guards = case["guards"].as_array().unwrap();
        let blockers = case["blockers"].as_array().unwrap();
        item["guards"] = json!(guards.iter().take(3).collect::<Vec<_>>());
        item["more_guards"] = json!(guards.len().saturating_sub(3));
        item["blockers"] = json!(blockers.iter().take(3).collect::<Vec<_>>());
        item["more_blockers"] = json!(blockers.len().saturating_sub(3));
        let mut bytes = serde_json::to_vec(&item)?.len() + 1;
        if size + bytes > limit && item["lineage"].is_object() {
            item["guards"] = json!([]);
            item["more_guards"] = json!(guards.len());
            if let Some(calls) = case["call_conditions"].as_array() {
                item["call_conditions"] = json!([]);
                item["more_call_conditions"] = json!(calls.len());
            }
            bytes = serde_json::to_vec(&item)?.len() + 1;
        }
        if size + bytes > limit {
            break;
        }
        size += bytes;
        wanted.insert(case["output"].as_str().unwrap());
        if let Some(id) = case["lineage"]["producer"].as_str() {
            producers.insert(id);
            producers.insert(case["output"].as_str().unwrap());
        }
        for g in guards {
            wanted.insert(g["id"].as_str().unwrap());
        }
        for b in blockers {
            wanted.insert(b.as_str().unwrap());
        }
        result["cases"].as_array_mut().unwrap().push(item);
        visible += 1;
    }
    result["omitted_cases"] = json!(cases.len() - visible);
    // A proved exit expression is more useful than another partially
    // expanded node. Always reserve the existing selected cases first.
    if let Some(mut loops) = links::iteration_summary(&full["cross_block"]) {
        let mut bytes = serde_json::to_vec(&loops)?.len() + r#","iterations":"#.len();
        if size + bytes > limit && loops["composition"].is_object() {
            bytes -= make_room(&mut loops, size + bytes - limit)?;
        }
        if size + bytes > limit
            && let Some(fields) = loops.as_object_mut()
        {
            fields.remove("composition");
            bytes = serde_json::to_vec(&loops)?.len() + r#","iterations":"#.len();
        }
        if size + bytes <= limit {
            size += bytes;
            result["iterations"] = loops;
        }
    }
    // Never displace the selected case or a composed loop equation to
    // make room for a secondary question about the call continuation.
    if result["cross_block"]["indirect"].is_object()
        && let Some(post) = continuation::compact(&full["cross_block"]["indirect"][0]["post_call"])
    {
        let bytes = serde_json::to_vec(&post)?.len() + r#","post_call":"#.len();
        if size + bytes > limit
            && let Some(loops) = result.get_mut("iterations")
        {
            size -= make_room(loops, size + bytes - limit)?;
        }
        if size + bytes <= limit {
            result["cross_block"]["indirect"]["post_call"] = post;
            size += bytes;
        }
    }
    if let Some(mut states) = links::compact_visits(&full["cross_block"]["visit_states"]) {
        let mut overhead = r#","visit_states":"#.len();
        if !result["cross_block"].is_object() {
            overhead += r#","cross_block":{}"#.len();
        }
        // Keep the possible values when individual histories don't fit.
        let mut bytes = serde_json::to_vec(&states)?.len() + overhead;
        for detail in ["return_paths", "nested_exits"] {
            trim_lookup(&mut result, &mut size, bytes, limit);
            if size + bytes > limit && states.as_object_mut().unwrap().remove(detail).is_some() {
                bytes = serde_json::to_vec(&states)?.len() + overhead;
            }
        }
        if size + bytes <= limit {
            result["cross_block"]["visit_states"] = states;
            size += bytes;
        }
    }
    if let Some(mut relations) = links::compact_relations(&full["cross_block"]["relations"]) {
        let mut overhead = r#","relations":"#.len();
        if !result["cross_block"].is_object() {
            overhead += r#","cross_block":{}"#.len();
        }
        let mut bytes = serde_json::to_vec(&relations)?.len() + overhead;
        for detail in [
            "example",
            "pair",
            "expression",
            "propagation",
            "expressions",
        ] {
            if size + bytes > limit && relations.as_object_mut().unwrap().remove(detail).is_some() {
                bytes = serde_json::to_vec(&relations)?.len() + overhead;
            }
        }
        trim_lookup(&mut result, &mut size, bytes, limit);
        if size + bytes <= limit {
            result["cross_block"]["relations"] = relations;
            size += bytes;
        }
    }
    let mut order: Vec<_> = nodes.iter().collect();
    order.sort_by_key(|n| {
        if producers.contains(n["id"].as_str().unwrap()) {
            return -2;
        }
        if n["value_mask"].is_string() && n["unknown"].is_string() {
            return -1;
        }
        if n["unknown"].is_string() {
            0
        } else if wanted.contains(n["id"].as_str().unwrap()) {
            1
        } else if n["field"].is_string() {
            2
        } else if n["op"] == "store" || n["op"] == "load" {
            3
        } else {
            4
        }
    });
    let mut shown = 0;
    for n in order {
        if size + 48 > limit {
            break;
        }
        let mut item = json!({"id":n["id"],"rva":n["rva"],"op":n["op"],"form":n["form"]});
        if n["field"].is_string() {
            item["origin"] = n["rule"].clone();
        }
        if n["unknown"].is_string()
            || n["op"] == "return"
            || n["op"] == "selected_store"
            || n["field"].is_string()
        {
            item["instruction"] = full["instructions"][n["rva"].as_str().unwrap()].clone();
        }
        if n["slot"].is_number() {
            item["entry_rsp_offset"] = n["slot"].clone();
        }
        if let Some(reason) = n["unknown"].as_str() {
            item["unknown"] = json!(reason);
        }
        let bytes = serde_json::to_vec(&item)?.len() + 1;
        if size + bytes <= limit {
            size += bytes;
            result["evidence"].as_array_mut().unwrap().push(item);
            shown += 1;
        }
    }
    result["omitted_nodes"] = json!(nodes.len() - shown);
    // Add short entry-only forms with spare bytes. Keep case, loop
    // and observation evidence ahead of this optional second view.
    if let Some(exprs) = full["cross_block"]["reduced_expressions"].as_object()
        && full["cross_block"]["feedback"]["sources"]
            .get("saturation")
            .is_some()
    {
        let forms = exprs
            .iter()
            .filter_map(|(site, e)| Some((site, e.get("form")?)))
            .collect::<BTreeMap<_, _>>();
        if !forms.is_empty() {
            result["reduced_forms"] = json!(forms);
            if serde_json::to_vec(&result)?.len() > limit {
                result.as_object_mut().unwrap().remove("reduced_forms");
            }
        }
    }
    behavior::compact(full, &mut result, limit)?;
    ensure!(
        serde_json::to_vec(&result)?.len() <= limit,
        "compact export exceeded budget"
    );
    Ok(result)
}

/// Build a static investigation for a root-frame return register or a
/// versioned write. All input names are optional, explicitly supplied facts.
pub fn investigate(
    a: &Analyzer<'_>,
    entry: u32,
    focus: &str,
    return_site: Option<u32>,
    layout: Option<&Layout>,
    tokens: usize,
) -> Result<Investigation> {
    ensure!(
        (1500..=64000).contains(&tokens),
        "token target must be between 1500 and 64000"
    );
    let focus = focus.to_ascii_lowercase();
    let selection = parse_focus(&focus)?;
    if let Some(l) = layout {
        l.validate()?;
    }
    let g = lift::graph_for_lift(a, entry)?;
    ensure!(entry == g.range.begin_rva, "select a function entry");
    let request = match selection {
        Focus::At { point, .. } => Some(point),
        _ => None,
    };
    let (f, flags, marker) = lift::point::root(a, &g, LiftOptions::default(), request)?;
    let branch = match selection {
        Focus::Branch(site) => Some(flags.branch(site)),
        _ => None,
    };
    let roots = roots(&f, selection, return_site, marker)?;
    let (analysis, ev) = flow::Analysis::build(&f);
    let control = &analysis.control;
    let index = Index::new(&f, &g, &analysis, ev, layout);
    let mut nodes = Vec::new();
    let mut cases = Vec::new();
    let incoming = flow::incoming::Facts::build(&index.copies, &index.ev.slots);
    let mut limits = paths(&f, control, &roots, |path| {
        let case = index.slice(path, &mut nodes, branch.as_ref(), &incoming)?;
        let open = case.contradicted_at.is_none();
        cases.push(case);
        Ok(open)
    })?;
    // A compact excerpt should spend its budget on the open cases first.
    cases.sort_by_key(|c| c.contradicted_at.is_some());
    if index.memory.limited {
        limits.push("memory SSA work limit".into());
    }
    if control.nesting_limited {
        limits.push("loop nesting limit".into());
    }
    let carry = matches!(selection, Focus::Register(Location::Cf, _))
        .then(|| super::carry::report(&g, &f, &flags, &index.ev, &incoming));
    let mut sources = BTreeMap::new();
    let mut origins = BTreeMap::<String, Vec<&str>>::new();
    let mut ids = BTreeSet::new();
    let mut clipped = 0;
    for node in &nodes {
        ensure!(ids.insert(&node.id), "duplicate evidence identifier");
        let local = node
            .id
            .split_once('.')
            .context("missing source identifier")?
            .1;
        origins.entry(local.to_string()).or_default().push(&node.id);
        for dep in &node.inputs {
            ensure!(ids.contains(dep), "missing predecessor {dep}");
        }
        if node.rule.as_deref() == Some("expression display limit, expand inputs") {
            clipped += 1;
        }
        let rva = u32::from_str_radix(&node.rva[2..], 16)?;
        sources.insert(
            node.rva.clone(),
            index
                .instructions
                .get(&rva)
                .context("missing node instruction")?,
        );
    }
    for case in &cases {
        for source in case.flag_sources.values() {
            ensure!(ids.contains(source), "missing flag producer {source}");
        }
        for guard in case.guards.iter().chain(case.requires.iter()) {
            let key = guard["rva"].as_str().unwrap();
            let rva = u32::from_str_radix(&key[2..], 16)?;
            sources.insert(
                key.into(),
                index
                    .instructions
                    .get(&rva)
                    .context("missing path instruction")?,
            );
        }
    }
    let row = characterize::describe(&g, Ok(&f))?;
    let mut summary = context_summary(&row);
    if !flags.leaf_limits.is_empty() {
        summary["leaf_limits"] = json!(flags.leaf_limits);
    }
    if let Some(audit) = &carry {
        let stats = &audit["summary"];
        let open: Vec<_> = audit["restores"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["kind"] == "unresolved")
            .take(3)
            .map(|r| json!({"sahf":r["rva"],"form":r["form"],"next_read":r["consumers"][0]}))
            .collect();
        summary["carry"] = json!({"source":"carry.json","scope":"Root frame. Static sources, not runtime values.",
            "reads":stats["reads"],"roles":stats["roles"],"sahf":stats["sahf"],
            "sources":stats["carry_sources"],"stored_cf_known_zero":stats["stored_cf_known_zero"],
            "fixed_restores":stats["fixed_restores"],
            "af_via_bt":stats["af_via_bt"],"open_examples":open});
    }
    let status = if !limits.is_empty() {
        "bounded"
    } else if !cases.is_empty() && cases.iter().all(|c| c.contradicted_at.is_some()) {
        "contradicted"
    } else if cases.iter().any(|c| c.status == "unresolved") {
        // Keep a contradicted path's blockers in its evidence, but only
        // count them against the paths on which the result is possible.
        "unresolved"
    } else if cases.iter().any(|c| c.status == "conditional") {
        "conditional"
    } else {
        "symbolic"
    };
    let name = a
        .map()
        .exports
        .get(&entry)
        .and_then(|n| n.first())
        .cloned()
        .unwrap_or_else(|| {
            format!(
                "sub_{:X}",
                a.map()
                    .headers
                    .preferred_base
                    .wrapping_add(u64::from(entry))
            )
        });
    let mut subject = json!({"name":name,"image_sha256":a.map().sha256,"entry_rva":addr(entry),"focus":focus,"width_bits":roots[0].bits,"frame":"root","return_site":return_site.map(addr)});
    if let Some(m) = marker {
        subject["point"] = json!({"site":addr(m.point.rva),"phase":m.point.phase,"location":m.point.location,"offset":roots[0].offset,"ssa":m.value,"definitions_in_prefix":m.definitions});
    }
    let scope = if layout.is_some() {
        "Static. Supplied fields are stable and disjoint from the stack. Outcomes assume the selected site is reached without fault."
    } else {
        "Static. Outcomes require a modeled normal return from each crossed call and a fault-free path to the selected site. Call conditions are necessary. Stopped paths supply no result."
    };
    let derived = layout
        .filter(|_| {
            limits.is_empty()
                && branch.is_none()
                && marker.is_none()
                && cases.iter().all(|c| c.contradicted_at.is_none())
        })
        .and_then(|l| reduce::common(&nodes, &cases, l));
    let mut full = json!({"schema":SCHEMA,"derived":derived,"subject":subject,"status":status,"scope":scope,"layout":layout,"context":summary,
        "limits":{"path_limits":limits,"abbreviated_expressions":clipped},"cases":cases,"nodes":nodes,"instructions":sources,
        "origins":origins,"lineage":"IDs are local to image SHA-256 and entry. Load inputs include distinct reaching stores. Byte sources run from low to high addresses. Rules describe display-only changes."});
    if let Some(flags) = &branch {
        full["branch"] = branch::describe(&f, control, roots[0].block, flags);
    }
    full["cross_block"] = links::analyze(&index, &roots, &incoming);
    if !incoming.iterations.stack.report.is_null() {
        full["cross_block"]["stack_origins"] = incoming.iterations.stack.report.clone();
    }
    behavior::attach(a, &index, &incoming, &mut full["cross_block"]);
    full["control"] = serde_json::to_value(control)?;
    full["memory_ssa"] = serde_json::to_value(index.memory)?;
    let compact = compact(&full, tokens)?;
    let bindings = nodes.into_iter().map(|n| (n.id, n.source)).collect();
    let carry = carry.map(|mut audit| {
        audit["subject"] = full["subject"].clone();
        audit
    });
    Ok(Investigation {
        carry,
        branch,
        function: f,
        bindings,
        full,
        compact,
        context: json!({"schema":characterize::SCHEMA,"images":[{"sha256":a.map().sha256,"functions":[row]}]}),
    })
}

/// Supplied meaning, deliberately separate from instruction evidence.
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Layout {
    pub register: String,
    pub fields: Vec<Field>,
}
impl Layout {
    fn validate(&self) -> Result<()> {
        let mut slots = BTreeSet::new();
        let mut names = BTreeSet::new();
        ensure!(
            Location::GPRS
                .into_iter()
                .any(|r| r != Location::Rsp && self.register == r.to_string()),
            "layout requires a non-stack entry GPR"
        );
        ensure!(
            !self.fields.is_empty() && self.fields.len() <= 128,
            "expected 1 to 128 input fields"
        );
        for f in &self.fields {
            ensure!(
                matches!(f.bits, 8 | 16 | 32 | 64) && slots.insert((f.offset, f.bits)),
                "invalid or duplicate field width and offset"
            );
            ensure!(
                f.name.len() <= 48
                    && f.name.starts_with(|c: char| c.is_ascii_alphabetic())
                    && f.name
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || c == b'_')
                    && names.insert(&f.name),
                "invalid or duplicate field name"
            );
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy)]
enum Focus {
    Register(Location, u8),
    At {
        point: StatePoint,
        offset: u8,
        bits: u8,
    },
    Write(u32, usize),
    Branch(u32),
}
fn parse_focus(name: &str) -> Result<Focus> {
    if let Some((when, rest)) = name.split_once(':')
        && matches!(when, "before" | "after")
    {
        let (site, reg) = rest
            .split_once(':')
            .context("expected before:HEX_RVA:REGISTER or after:HEX_RVA:REGISTER")?;
        let rva = u32::from_str_radix(site.strip_prefix("0x").unwrap_or(site), 16)
            .context("instruction site must be a hexadecimal RVA")?;
        let phase = if when == "before" {
            Phase::Before
        } else {
            Phase::After
        };
        let (location, offset, bits) = if let Some(view) =
            [8, 16, 32, 64].into_iter().find_map(|bits| {
                crate::x64::integer_view(reg, bits)
                    .map(|(index, offset)| (Location::GPRS[index], offset, bits as u8))
            }) {
            view
        } else {
            let loc = reg.parse::<Location>().map_err(anyhow::Error::msg)?;
            (loc, 0, loc.ty().bits())
        };
        return Ok(Focus::At {
            point: StatePoint {
                rva,
                phase,
                location,
            },
            offset,
            bits,
        });
    }
    if let Some(site) = name.strip_prefix("branch:") {
        return Ok(Focus::Branch(
            u32::from_str_radix(site.trim_start_matches("0x"), 16)
                .context("branch site must be a hexadecimal RVA")?,
        ));
    }
    if let Some(w) = name.strip_prefix("write:") {
        let (site, idx) = w.split_once(':').unwrap_or((w, "0"));
        return Ok(Focus::Write(
            u32::from_str_radix(site.trim_start_matches("0x"), 16)
                .context("write site must be a hexadecimal RVA")?,
            idx.parse().context("write index must be decimal")?,
        ));
    }
    for (i, n) in [
        "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d",
        "r12d", "r13d", "r14d", "r15d",
    ]
    .iter()
    .enumerate()
    {
        if *n == name {
            return Ok(Focus::Register(Location::GPRS[i], 32));
        }
    }
    let reg = name.parse::<Location>().map_err(anyhow::Error::msg)?;
    Ok(Focus::Register(reg, reg.ty().bits()))
}

#[derive(Clone, Copy)]
struct Root {
    block: u32,
    at: u32,
    value: Value,
    bits: u8,
    write: bool,
    point: Option<PointValue>,
    offset: u8,
}

fn roots(
    f: &Function,
    focus: Focus,
    return_site: Option<u32>,
    marker: Option<PointValue>,
) -> Result<Vec<Root>> {
    ensure!(
        return_site.is_none() || matches!(focus, Focus::Register(..)),
        "--return-site only applies to a returned register"
    );
    if let Focus::At { bits, offset, .. } = focus {
        let m = marker.context("missing state point in the verified root")?;
        return Ok(vec![Root {
            block: m.block,
            at: m.point.rva,
            value: m.value,
            bits,
            write: false,
            offset,
            point: Some(m),
        }]);
    }
    let mut result = vec![];
    for (&at, b) in &f.blocks {
        match focus {
            Focus::At { .. } => unreachable!(),
            Focus::Branch(site) => {
                if b.exit_rva == site
                    && let Exit::Branch { condition, .. } = &b.exit
                {
                    result.push(Root {
                        block: at,
                        at: site,
                        value: *condition,
                        bits: 1,
                        write: false,
                        point: None,
                        offset: 0,
                    });
                }
            }
            Focus::Register(loc, bits) => {
                if let Exit::Return { outputs } = &b.exit
                    && return_site.is_none_or(|r| r == b.exit_rva)
                {
                    let value = *outputs.get(&loc).with_context(|| {
                        format!("return {:#x} does not expose {loc} in the IR", b.exit_rva)
                    })?;
                    result.push(Root {
                        block: at,
                        at: b.exit_rva,
                        value,
                        bits,
                        write: false,
                        point: None,
                        offset: 0,
                    });
                }
            }
            Focus::Write(site, idx) => {
                if let Some(d) = b
                    .definitions
                    .iter()
                    .filter(|d| d.rva == site && matches!(d.op, Op::Store { .. }))
                    .nth(idx)
                {
                    result.push(Root {
                        block: at,
                        at: site,
                        value: d.value,
                        bits: d.ty.bits(),
                        write: true,
                        point: None,
                        offset: 0,
                    });
                }
            }
        }
    }
    ensure!(
        !result.is_empty(),
        "no matching return, store or local conditional branch in the verified root frame"
    );
    Ok(result)
}

// Edge numbers refer to Exit::edges(None), including duplicate successors.
// A path begins at entry or at a barrier. Limitations are part of the result.
#[derive(Clone)]
struct Path {
    root: Root,
    rev: Vec<usize>,
    start: u32,
    boundary: Option<(u32, String)>,
}
impl Path {
    fn key(&self, graph: &flow::Control) -> String {
        let mut parts = format!("{:x}:{:?}", self.start, self.boundary);
        for &id in self.rev.iter().rev() {
            let e = graph.edges[id];
            parts.push_str(&format!(".{:x}.{}", e.from, e.arm));
        }
        parts.push_str(&format!(">{:x}", self.root.block));
        crate::sha256(parts.as_bytes())[..12].to_owned()
    }
}

fn paths(
    f: &Function,
    graph: &flow::Control,
    roots: &[Root],
    mut visit: impl FnMut(&Path) -> Result<bool>,
) -> Result<Vec<String>> {
    let mut limits = BTreeSet::new();
    // Keep the evidence for contradictory paths, but allow other paths to
    // take their place. Bound total work even when every path contradicts.
    let mut open = 0;
    let mut attempted = 0;
    let mut work = 0;
    let mut pending: Vec<_> = roots
        .iter()
        .rev()
        .map(|&root| Path {
            root,
            rev: vec![],
            start: root.block,
            boundary: None,
        })
        .collect();
    while let Some(mut path) = pending.pop() {
        if open >= MAX_PATHS {
            limits.insert("32 open path limit".into());
            break;
        }
        if attempted >= 2 * MAX_PATHS {
            limits.insert("64 attempted path limit".into());
            break;
        }
        let at = path.start;
        if path.boundary.is_none() && (at != f.range.begin_rva || !graph.incoming[&at].is_empty()) {
            if path.rev.len() >= MAX_BLOCKS {
                limits.insert("256 block path limit".into());
                path.boundary = Some((at, "path depth limit".into()));
            } else {
                for &id in graph.incoming[&at].iter().rev() {
                    let edge = graph.edges[id];
                    if pending.len() >= 4096 {
                        limits.insert("predecessor queue limit".into());
                        break;
                    }
                    let b = &f.blocks[&edge.from];
                    let mut next = path.clone();
                    let reason = match &b.exit {
                        Exit::UnknownTarget { site } if site.frontier.transfer.is_call() => {
                            Some(match site.frontier.kind {
                                FrontierKind::IndirectCall => "indirect call".into(),
                                FrontierKind::DepthLimit => "call at expansion limit".into(),
                                kind => format!("{kind:?} call"),
                            })
                        }
                        Exit::Call { .. } if !graph.calls[&edge.from].has_return_model() => {
                            Some(format!(
                                "direct call boundary ({:?})",
                                graph.calls[&edge.from].status
                            ))
                        }
                        _ if edge.from == path.root.block
                            || path.rev.iter().any(|&e| graph.edges[e].from == edge.from) =>
                        {
                            limits.insert("loop carried state".into());
                            Some("loop carried state".into())
                        }
                        _ => None,
                    };
                    if let Some(reason) = reason {
                        next.boundary = Some((b.exit_rva, reason));
                    } else {
                        next.start = edge.from;
                        next.rev.push(id);
                    }
                    pending.push(next);
                }
                if at != f.range.begin_rva {
                    continue;
                }
            }
        }
        work += path
            .rev
            .iter()
            .map(|&id| {
                let at = graph.edges[id].from;
                f.blocks[&at].definitions.len() + graph.calls.get(&at).map_or(0, |s| s.terms.len())
            })
            .sum::<usize>()
            + f.blocks[&path.root.block].definitions.len();
        if work > MAX_WORK {
            limits.insert("500000 definition work limit".into());
            break;
        }
        attempted += 1;
        open += usize::from(visit(&path)?);
    }
    Ok(limits.into_iter().collect())
}

#[derive(Serialize)]
struct Node {
    #[serde(rename = "ssa")]
    source: Value,
    id: String,
    block: String,
    rva: String,
    op: String,
    bits: u8,
    form: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    inputs: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    rule: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unknown: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    slot: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    field: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    byte_sources: Vec<Option<ByteSource>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    value_mask: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    guard_mask: Option<String>,
}

#[derive(Serialize)]
struct ByteSource {
    writer: String,
    offset: u8,
}

#[derive(Serialize)]
struct Case {
    path: String,
    blocks: Vec<String>,
    output: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    destination: Option<String>,
    site: String,
    form: String,
    guards: Vec<Json>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    call_conditions: Vec<Json>,
    known_bits: Bits,
    reasoning: flow::Reasoning,
    #[serde(skip_serializing_if = "Option::is_none")]
    lineage: Option<trace::Lineage>,
    #[serde(skip_serializing_if = "Option::is_none")]
    contradicted_at: Option<String>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    flag_sources: BTreeMap<Location, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    requires: Option<Json>,
    blockers: Vec<String>,
    status: &'static str,
}

#[derive(Clone, Copy)]
enum Source<'a> {
    Param(Location, Option<Value>),
    Def(&'a Definition),
    Call(Location, &'a flow::calls::CallSummary),
}
struct Item<'a> {
    id: String,
    at: u32,
    block: u32,
    bits: u8,
    source: Source<'a>,
    deps: Vec<Value>,
    // (store definition, bit offset)
    writer: Option<(Value, u8)>,
    bytes: memory_flow::ByteSources,
    // A possible store to external memory prevents a layout substitution.
    external_dirty: bool,
    barrier: Option<String>,
}

struct Index<'a> {
    copies: flow::copies::Copies<'a>,
    f: &'a Function,
    ev: Evidence,
    control: &'a flow::Control,
    memory: &'a flow::MemorySsa,
    layout: Option<&'a Layout>,
    instructions: BTreeMap<u32, String>,
}

fn addr(n: u32) -> String {
    format!("0x{n:x}")
}

impl<'a> Index<'a> {
    fn new(
        f: &'a Function,
        g: &Graph,
        analysis: &'a flow::Analysis,
        ev: Evidence,
        layout: Option<&'a Layout>,
    ) -> Self {
        Self {
            f,
            layout,
            ev,
            control: &analysis.control,
            memory: &analysis.memory,
            copies: flow::copies::Copies::new(f, &analysis.control, &analysis.memory),
            instructions: g
                .instructions()
                .map(|i| (i.rva, i.instruction.to_string()))
                .collect(),
        }
    }

    fn slice(
        &self,
        p: &Path,
        nodes: &mut Vec<Node>,
        branch: Option<&lift::BranchFlags>,
        global: &flow::incoming::Facts,
    ) -> Result<Case> {
        let path = p.key(self.control);
        let mut index = HashMap::<Value, usize>::new();
        let mut items: Vec<Item<'_>> = Vec::new();
        let mut traversed = Vec::new();
        let mut facts = flow::PathFacts::new(self.f);
        let mut incoming: Option<&Bindings> = None;
        let mut controls = Vec::new();
        let mut return_checks = Vec::new();
        let mut external_dirty = p.boundary.is_some();
        let mut barrier = p
            .boundary
            .as_ref()
            .map(|(site, why)| format!("{why} at {site:#x}"));
        let mut blocks = Vec::new();
        let mut positions = HashMap::new();
        for edge in p.rev.iter().rev().map(Some).chain(std::iter::once(None)) {
            let at = edge.map_or(p.root.block, |&id| self.control.edges[id].from);
            let b = &self.f.blocks[&at];
            blocks.push(addr(at));
            if p.root.point.is_some() {
                let end = if edge.is_some() {
                    b.exit_rva
                } else {
                    p.root.at
                };
                for (&site, _) in self.instructions.range(at..=end) {
                    positions.insert(site, positions.len());
                }
            }
            for (&loc, &id) in &b.params {
                let parent = incoming.map(|args| args[&loc]);
                facts.bind(id, loc, incoming);
                let cut = p.boundary.as_ref().filter(|_| parent.is_none());
                items.push(Item {
                    id: format!("{path}.b{at:x}.{loc}"),
                    at: cut.map_or(at, |c| c.0),
                    block: at,
                    bits: loc.ty().bits(),
                    source: Source::Param(loc, parent),
                    deps: parent.into_iter().collect(),
                    writer: None,
                    bytes: vec![],
                    external_dirty,
                    barrier: cut.map(|c| c.1.clone()),
                });
                index.insert(id, items.len() - 1);
            }
            let mut ordinal = 0;
            let mut prev = None;
            let end = p
                .root
                .point
                .filter(|_| edge.is_none())
                .map_or(b.definitions.len(), |m| m.definitions);
            for d in &b.definitions[..end] {
                if prev != Some(d.rva) {
                    ordinal = 0;
                    prev = Some(d.rva);
                }
                let mut deps = Vec::new();
                let mut op = d.op;
                op.operands(|v| deps.push(*v));
                // The value of a self-cancelling operation has no live
                // input bits. Keep its defining site and the identity used.
                if project::self_result(op).is_some() {
                    deps.clear();
                } else if let Op::Binary {
                    kind: Binary::Ult,
                    rhs,
                    ..
                } = op
                    && let Source::Def(d) = items[index[&rhs]].source
                    && matches!(d.op, Op::Constant { bits: 0 })
                {
                    deps = vec![rhs];
                }
                let mut writer = None;
                let mut bytes = Vec::new();
                let slot = self.ev.slots.get(&d.value).copied();
                let atomic = matches!(op, atomic_access!());
                if atomic || matches!(op, Op::LFence) {
                    barrier = Some(format!("ordered memory barrier at {:#x}", d.rva));
                    external_dirty = true;
                } else if matches!(op, Op::Store { .. }) && slot.is_none() {
                    external_dirty = true;
                    barrier = Some(format!("possible alias at {:#x}", d.rva));
                }
                if matches!(op, Op::Load { .. }) {
                    bytes = self
                        .memory
                        .on_path(d.value, &traversed)
                        .context("missing memory version")?;
                    for &(store, _) in bytes.iter().flatten() {
                        ensure!(
                            index.contains_key(&store),
                            "store outside selected occurrence"
                        );
                        if !deps.contains(&store) {
                            deps.push(store);
                        }
                    }
                    writer = memory_flow::contiguous(&bytes);
                }
                facts.apply(d, &bytes);
                items.push(Item {
                    id: format!("{path}.i{:x}.{ordinal}", d.rva),
                    at: d.rva,
                    block: at,
                    bits: d.ty.bits(),
                    source: Source::Def(d),
                    deps,
                    writer,
                    bytes,
                    external_dirty,
                    barrier: barrier.clone(),
                });
                ordinal += 1;
                index.insert(d.value, items.len() - 1);
                if p.root.write && d.value == p.root.value {
                    break;
                }
            }
            if let Some(&id) = edge {
                let e = self.control.edges[id];
                if let Some(summary) = self.control.calls.get(&at) {
                    let known = facts.call(summary);
                    if !summary.summarized() || !summary.cycles.is_empty() {
                        return_checks.push((at, known));
                    }
                    // A bounded path can start after the dominating store.
                    // Such a read is unresolved in this occurrence.
                    for (&loc, result) in &summary.results {
                        let deps = summary
                            .dependencies(result.term.expect("modeled return"))
                            .into_iter()
                            .filter(|v| index.contains_key(v))
                            .collect();
                        items.push(Item {
                            id: format!("{path}.call{:x}.{loc}", b.exit_rva),
                            at: b.exit_rva,
                            block: at,
                            bits: loc.ty().bits(),
                            source: Source::Call(loc, summary),
                            deps,
                            writer: None,
                            bytes: vec![],
                            external_dirty,
                            barrier: None,
                        });
                        index.insert(result.value, items.len() - 1);
                    }
                    external_dirty = true;
                    barrier = Some(format!("call at {:#x} may affect this byte", e.site));
                }
                traversed.push(id);
                incoming = Some(e.arguments(self.f));
                if let Some(guard) = e.guard {
                    let known = facts.branch(e.site, guard.condition, guard.when);
                    controls.push((e.site, guard.condition, guard.when, known));
                }
            }
        }
        // Demand flows backwards. Resolve in definition order so a giant
        // chain cannot overflow the native call stack.
        let mut live: Vec<bool> = vec![false; items.len()];
        let mut work = Vec::new();
        if let Some(flags) = branch {
            work.extend(flags.reads.values().copied());
        }
        work.extend(controls.iter().map(|(_, v, _, _)| *v));
        // A returned constant can still require a guard whose operands do
        // not appear in the selected value. Give them their own evidence.
        for &(at, _) in &return_checks {
            let summary = &self.control.calls[&at];
            if let Some(guard) = summary.return_guard {
                work.extend(
                    summary
                        .dependencies(guard)
                        .into_iter()
                        .filter(|v| index.contains_key(v)),
                );
            }
        }
        let needed = p
            .root
            .point
            .map(|_| trace::demand(p.root, &work, &mut items, &index, &mut facts));
        let (producer, offset) = if needed.is_some() {
            trace::producer(p.root, &items, &index)
        } else {
            (p.root.value, p.root.offset)
        };
        let mut lineage = needed.as_deref().map(|need| {
            trace::lineage(
                (&items[index[&producer]], offset),
                &items,
                &index,
                need,
                &positions,
                &self.ev,
            )
        });
        work.push(p.root.value);
        while let Some(v) = work.pop() {
            let i = *index.get(&v).context("operand outside static path")?;
            if !live[i] {
                live[i] = true;
                if needed.is_none()
                    && let Source::Def(d) = items[i].source
                    && let Op::Select { condition, yes, no } = d.op
                    && let Some(bit) = facts.choice(v, condition)
                {
                    items[i].deps = vec![condition, if bit { yes } else { no }];
                }
                work.extend(&items[i].deps);
            }
        }
        let mut terms = HashMap::<Value, Term>::new();
        let mut blockers = vec![];
        let mut ordered: Vec<_> = index
            .iter()
            .map(|(&v, &i)| (i, v))
            .filter(|(i, _)| live[*i])
            .collect();
        ordered.sort_by_key(|(i, _)| *i);
        for (i, v) in ordered {
            let item = &items[i];
            let inputs = item
                .deps
                .iter()
                .map(|v| items[index[v]].id.clone())
                .collect();
            let mut note = project::Annotation {
                slot: self.ev.slots.get(&v).copied(),
                ..Default::default()
            };
            let mut term = project::render(item, &terms, &mut note, self.layout, &self.ev);
            let mut node = Node {
                source: v,
                value_mask: needed
                    .as_ref()
                    .filter(|n| n[i].value != 0)
                    .map(|n| format!("{:#x}", n[i].value)),
                guard_mask: needed
                    .as_ref()
                    .filter(|n| n[i].guard != 0)
                    .map(|n| format!("{:#x}", n[i].guard)),
                id: item.id.clone(),
                block: addr(item.block),
                rva: addr(item.at),
                bits: item.bits,
                form: String::new(),
                op: note.op,
                inputs,
                rule: note.rule,
                unknown: note.unknown,
                slot: note.slot,
                field: note.field,
                byte_sources: item
                    .bytes
                    .iter()
                    .map(|src| {
                        src.map(|(id, offset)| ByteSource {
                            writer: items[index[&id]].id.clone(),
                            offset,
                        })
                    })
                    .collect(),
            };
            if term.text.len() > 220 {
                term = Term::plain(format!("ref({})", node.id));
                node.rule = Some("expression display limit, expand inputs".into());
            }
            term.width = item.bits;
            node.form = term.text.clone();
            if node.unknown.is_some() {
                if let (Some(trace), Some(needed)) = (&mut lineage, &needed) {
                    let use_bits = needed[i].relevant(item);
                    if use_bits.value != 0 {
                        trace.value_blockers.push(node.id.clone());
                    }
                    if use_bits.guard != 0 {
                        trace.guard_blockers.push(node.id.clone());
                    }
                    if use_bits.value | use_bits.guard != 0 {
                        blockers.push(node.id.clone());
                    }
                } else {
                    blockers.push(node.id.clone());
                }
            }
            terms.insert(v, term);
            nodes.push(node);
        }
        let contradicted_at = facts.contradicted_at.map(addr).or_else(|| {
            p.rev
                .iter()
                .rev()
                .find(|id| global.feedback.new_unreachable_edges.contains(id))
                .map(|&id| addr(self.control.edges[id].site))
        });
        let guards=controls.into_iter().map(|(at,v,taken,known)|{
            json!({"rva":addr(at),"taken":taken,"known_condition":known,"condition":terms[&v].text,"id":items[index[&v]].id})
        }).collect();
        let mut call_conditions = Vec::new();
        for (at, known) in return_checks {
            let s = &self.control.calls[&at];
            let mut note = project::Annotation::default();
            let form = s
                .return_guard
                .map(|id| project::call_term(id, s, &terms, &mut note, &self.ev).text);
            let inputs: Vec<_> = s
                .return_guard
                .into_iter()
                .flat_map(|id| s.dependencies(id))
                .filter_map(|v| index.get(&v).map(|&i| &items[i].id))
                .collect();
            call_conditions.push(json!({
                "site":addr(s.site),"target":addr(s.target),"block":addr(at),"status":s.status,
                "guard_term":s.return_guard,"condition":form,"known_condition":known,
                "inputs":inputs,"unknown":note.unknown,"stops":s.stops.len(),"cycles":s.cycles.len()
            }));
        }
        let source = &items[index[&p.root.value]];
        let mut flag_sources = BTreeMap::new();
        if let Some(flags) = branch {
            for (&loc, &id) in &flags.reads {
                let mut origin = &items[index[&id]];
                while let Source::Param(_, Some(parent)) = origin.source {
                    origin = &items[index[&parent]];
                }
                flag_sources.insert(loc, origin.id.clone());
            }
        }
        let t = &terms[&producer];
        let form = if offset != 0 {
            format!("bits{}({},{offset})", p.root.bits, t.text)
        } else if p.root.bits < items[index[&producer]].bits {
            t.low(p.root.bits).text
        } else {
            t.text.clone()
        };
        let form = if p.root.bits == 32 {
            format!("u32({form})")
        } else {
            form
        };
        let mut known_bits = facts.project(producer, offset, p.root.bits);
        let mut strengthened = false;
        if contradicted_at.is_none()
            && let Some(b) = global.feedback.known(p.root.value)
        {
            let mask = u64::MAX >> (64 - p.root.bits);
            let extra = (b.known >> p.root.offset) & mask;
            let bits = (b.value >> p.root.offset) & mask;
            if extra & !known_bits.known != 0
                && (known_bits.value ^ bits) & extra & known_bits.known == 0
            {
                known_bits.known |= extra;
                known_bits.value |= bits;
                strengthened = true;
            }
        }
        let reasoning = facts.finish();
        let folded = (strengthened
            || reasoning.extra_known_bits != 0
            || p.root.point.is_some()
            || (contradicted_at.is_none() && global.feedback.known(p.root.value).is_some()))
            && known_bits.known == u64::MAX >> (64 - p.root.bits);
        let form = if folded && p.root.point.is_some() && known_bits.value > 9 {
            format!("{:#x}", known_bits.value)
        } else if folded {
            known_bits.value.to_string()
        } else {
            form
        };
        let destination = p.root.write.then(|| terms[&source.deps[0]].text.clone());
        let output = format!("{path}.out{:x}", p.root.at);
        nodes.push(Node {
            source: p.root.value,
            value_mask: p
                .root
                .point
                .map(|_| format!("{:#x}", u64::MAX >> (64 - p.root.bits))),
            guard_mask: None,
            id: output.clone(),
            block: addr(p.root.block),
            rva: addr(p.root.at),
            bits: p.root.bits,
            form: form.clone(),
            op: if let Some(marker) = p.root.point {
                match marker.point.phase {
                    Phase::Before => "before",
                    Phase::After => "after",
                }
            } else if branch.is_some() {
                "branch"
            } else if p.root.write {
                "selected_store"
            } else {
                "return"
            }
            .into(),
            inputs: vec![source.id.clone()],
            rule: if strengthened {
                Some(format!(
                    "shared SSA facts strengthen the selected bits of {}",
                    p.root.value
                ))
            } else if folded {
                Some("all selected bits follow from the path and SSA expression".into())
            } else if producer != p.root.value {
                Some(format!(
                    "follow exact copies to {} at bit {offset}",
                    items[index[&producer]].id
                ))
            } else {
                (p.root.bits < source.bits)
                    .then(|| format!("project {} bits at offset {}", p.root.bits, p.root.offset))
            },
            unknown: None,
            field: None,
            byte_sources: vec![],
            slot: self.ev.slots.get(&p.root.value).copied(),
        });
        let requires = p
            .boundary
            .as_ref()
            .map(|(at, why)| json!({"rva":addr(*at),"kind":why,"continuation":addr(p.start)}));
        let status = if contradicted_at.is_some() {
            "contradicted"
        } else if !blockers.is_empty() {
            "unresolved"
        } else if requires.is_some() || !call_conditions.is_empty() {
            "conditional"
        } else {
            "symbolic"
        };
        Ok(Case {
            path,
            blocks,
            output,
            destination,
            site: addr(p.root.at),
            form,
            guards,
            call_conditions,
            known_bits,
            lineage,
            reasoning,
            contradicted_at,
            flag_sources,
            requires,
            blockers,
            status,
        })
    }
}
