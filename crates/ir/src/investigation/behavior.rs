//! Bind observable outcomes to the proofs that justify them. This view
//! does not supply solver inputs. A value equality is weaker than an
//! equality of last writers and survives even when the latter is absent.
use super::*;
#[path = "callee.rs"]
mod callee;
#[path = "callers.rs"]
mod callers;
#[path = "effects.rs"]
mod effects;

/// Keep hypotheses separate from cases and the unconditional status.
/// Replace optional inventory examples only if the complete note fits.
pub(super) fn compact(full: &Json, out: &mut Json, limit: usize) -> Result<()> {
    let Some((b, h)) = full["cross_block"]["behavior"]["boundaries"]
        .as_array()
        .into_iter()
        .flatten()
        .find_map(|b| {
            let h = &b["static_candidate"];
            (h["status"] == "conditional_address_return").then_some((b, h))
        })
    else {
        return Ok(());
    };
    let mut note = json!({"call":b["site"],"target_verified":false,"if_low_image_base_bits_zero":h["if_low_image_base_bits_zero"],
        "entry":h["entry"],"leaf":h["leaf"],"leaf_rax":h["leaf_rax"]["expression"],"source":"behavior.json"});
    if let Some(use_site) = h["caller_uses"]["branches"]
        .as_array()
        .and_then(|v| v.first())
    {
        note["caller_zero_branch"] = use_site["branch"].clone();
        if let Some(name) = use_site["nonzero_path"]
            .as_array()
            .into_iter()
            .flatten()
            .find_map(|s| s["import_use"]["import"].as_str())
        {
            note["nonzero_path_import"] = json!(name);
        }
    }
    let mut context = out["context"].clone();
    let used = serde_json::to_vec(out)?.len() - serde_json::to_vec(&context)?.len();
    let needed = used + serde_json::to_vec(&note)?.len() + r#","static_candidate":"#.len();
    for name in ["", "pressure", "gadget_examples", "rcx_captures"] {
        if let Some(map) = context.as_object_mut() {
            map.remove(name);
        }
        if needed + serde_json::to_vec(&context)?.len() <= limit {
            out["context"] = context;
            out["static_candidate"] = note;
            break;
        }
    }
    Ok(())
}

fn rva(n: &Json) -> Option<String> {
    Some(addr(n.as_u64()?.try_into().ok()?))
}

fn from_entry(call: &Json) -> Vec<String> {
    call["register_copies"]
        .as_object()
        .into_iter()
        .flatten()
        .filter(|(reg, p)| {
            p["source"]["kind"] == "entry"
                && p["source"]["location"] == reg.as_str()
                && p["bits"] == 64
                && p["offset"] == 0
        })
        .map(|(reg, _)| reg.clone())
        .collect()
}

// Require the complete, unfiltered set of source bytes. A copied word
// in another slot has the same value but different writer identities.
fn writers(slot: &Json, word: &Json, all: &Json) -> Option<Json> {
    let lanes = slot["bytes"].as_array()?;
    let arms = word["partition"].as_array()?;
    if lanes.len() != 8 || arms.is_empty() || slot["all_bytes_accounted_for"] != true {
        return None;
    }
    let mut conditions = BTreeMap::new();
    let mut rows = Vec::new();
    let mut offset = None;
    for a in arms {
        for (i, lane) in lanes.iter().enumerate() {
            let stores = lane["stores"].as_array()?;
            if !lane["stops"].as_array()?.is_empty() || stores.len() != arms.len() {
                return None;
            }
            let s = stores.iter().find(|s| {
                s["ssa"] == a["store"]
                    && s["byte"] == i
                    && s["rva"] == rva(&a["site"]).unwrap_or_default()
            })?;
            let x = s["entry_rsp_offset"].as_i64()?;
            if *offset.get_or_insert(x) != x {
                return None;
            }
        }
        let ran = rva(&a["ran"]);
        let skipped = a["skipped"]
            .as_array()?
            .iter()
            .map(rva)
            .collect::<Option<Vec<_>>>()?;
        for h in std::iter::once(&a["ran"])
            .chain(a["skipped"].as_array()?)
            .filter(|v| !v.is_null())
        {
            conditions.insert(rva(h)?, all[h.to_string()]["first_test"].as_str()?);
        }
        rows.push(
            json!({"site":rva(&a["site"])?,"ran":ran,"skipped":skipped,"excluded":a["excluded"]}),
        );
    }
    Some(
        json!({"entry_rsp_offset":offset,"tests":conditions,"cases":rows,
        "proof":"Same eight exit versions, byte sources and path. Disjoint last-writer cases reconstruct all 64 bits."}),
    )
}

fn stack_inputs(stack: &Json, inputs: &Json) -> Vec<Json> {
    let mut out = Vec::new();
    for read in stack["reads"]
        .as_object()
        .into_iter()
        .flatten()
        .map(|(_, r)| r)
    {
        let (Some(site), Some(base)) = (read["site"].as_str(), read["entry_rsp_offset"].as_i64())
        else {
            continue;
        };
        if read["source"]["kind"] != "entry_stack" {
            continue;
        }
        let key = format!("read@{site}");
        let Some(bits) = inputs[&key]
            .as_str()
            .and_then(|s| u64::from_str_radix(s.strip_prefix("0x")?, 16).ok())
        else {
            continue;
        };
        let mut positions = BTreeMap::<i64, u64>::new();
        let bytes = (0..8)
            .filter_map(|i| {
                let m = (bits >> (8 * i)) & 255;
                if m == 0 {
                    return None;
                }
                let offset = base.wrapping_add(i);
                if offset >= 40 {
                    *positions.entry(offset / 8).or_default() |= m << (8 * (offset % 8));
                }
                Some(json!({"offset":offset,"mask":format!("{m:#x}")}))
            })
            .collect::<Vec<_>>();
        let positions = positions
            .into_iter()
            .map(|(slot, m)| json!({"position":slot,"mask":format!("{m:#018x}")}))
            .collect::<Vec<_>>();
        out.push(json!({"load":site,"bytes_read":read["bytes"],"offset":base,
            "influential_bits":bits.count_ones(),"bytes_affecting_value":bytes,"windows_x64_stack_slots":positions}));
    }
    out
}

fn outcome(c: &Json, b: &Json, call: &Json) -> Option<Json> {
    let comp = &c["iterations"]["composition"];
    let h = b["exact_sum"].as_u64()?;
    let words = &comp["lineage"]["words"];
    let word = &words[h.to_string()];
    let expr = word["expression"].as_str()?;
    let sum = comp["sums"].as_array()?.iter().find(|s| s["header"] == h)?;
    let mut out = json!({"loop":addr(h.try_into().ok()?),"expression":expr,
        "value_inputs":word["value_inputs"],"entry_stack":stack_inputs(&c["stack_origins"],&word["value_inputs"]),
        "evidence":format!("investigation.json#/cross_block/iterations/composition/lineage/words/{h}")});
    if b["exact_slot"] == h
        && let Some(w) = writers(&call["slot"], word, words)
    {
        out["last_writer"] = w;
    }
    if let Some(k) = sum["linked"]["image_relative"]["required_zero_low_bits"].as_u64()
        && let Some(off) = sum["linked"]["image_relative"]["offset"].as_u64()
    {
        out["conditional"] = json!({"if_low_image_base_bits_zero":k,"expression":format!("u64(entry.imagebase + {off:#x})")});
    }
    Some(out)
}

fn continuation_view(call: &Json) -> Option<Json> {
    let post = &call["post_call"];
    let mut summary = continuation::compact(post)?;
    let [path] = post["paths"].as_array()?.as_slice() else {
        return None;
    };
    if path["contradicted"] != false || post["limited"] != false || summary["guards"] != 0 {
        return None;
    }
    let site = call["site"].as_str()?;
    let result = format!("after_call({site}).rax");
    summary["return_site"] = path["return_site"].clone();
    summary["copies_of_call_rax"] = json!(
        call["returned_copies"]
            .as_object()
            .into_iter()
            .flatten()
            .filter(
                |(k, v)| v.as_str() == Some(&result) && path["outputs"][*k]["form"] == "post.rax"
            )
            .map(|(k, _)| k)
            .collect::<Vec<_>>()
    );
    let mut uses = vec![];
    for a in path["accesses"].as_array()? {
        if a["address"]["relative_to"] == "post.rsp" {
            continue;
        }
        uses.push(json!({"site":a["site"],"kind":a["kind"],"bits":a["bits"],"address":a["address"]["form"],
            "outputs":a["output_bits_from_read"],"later_uses":a["later_uses"],"may_fault":true}));
    }
    summary["other_accesses"] = Json::Array(uses);
    Some(summary)
}

pub(super) fn attach(
    a: &Analyzer<'_>,
    ix: &Index<'_>,
    facts: &flow::incoming::Facts,
    c: &mut Json,
) {
    let comp = &c["iterations"]["composition"];
    let mut observations = vec![];
    let mut budget = MAX_WORK;
    let mut remaining = 8;
    for call in c["indirect"].as_array().into_iter().flatten() {
        let Some(site) = call["site"]
            .as_str()
            .and_then(|s| u32::from_str_radix(s.strip_prefix("0x")?, 16).ok())
        else {
            continue;
        };
        let copies = from_entry(call);
        let mut row = json!({"site":addr(site),"kind":call["kind"],"unchanged_gprs":copies,
            "target_verified":false,"before":effects::before(ix,site,&c["stack_origins"],&mut budget)});
        if let Some(b) = comp["consumers"]["boundaries"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|b| b["site"] == site)
            && let Some(proof) = outcome(c, b, call)
        {
            row["operand"] = proof;
        }
        if let Some(view) = continuation_view(call) {
            row["after_normal_return"] = view;
        }
        if remaining > 0
            && call["kind"] == "indirect_call"
            && row["operand"].is_object()
            && ix.control.incoming[&ix.control.entry].is_empty()
            && let Some(&base) = ix.f.blocks[&ix.control.entry]
                .params
                .get(&Location::ImageBase)
            && let Some((h, k, off)) = facts.iterations.image_operand(site, base)
            && row["operand"]["loop"] == addr(h)
            && let Ok(entry) = u32::try_from(off)
        {
            remaining -= 1;
            let mut hypothesis = callee::inspect(a, entry, k, call, &row["after_normal_return"]);
            if hypothesis["on_return"]["zero_test"].is_object() {
                hypothesis["caller_uses"] =
                    callers::uses(a, ix.control.entry, &hypothesis["on_return"]);
            }
            row["static_candidate"] = hypothesis;
        }
        observations.push(row);
    }
    // A downstream operation can cancel the loop word completely. Query
    // the actual RAX binding at this return, regardless of the selected
    // register or width. A missing or partially known word stays open.
    let mut constants = BTreeMap::new();
    for b in ix.f.blocks.values() {
        if let Exit::Return { outputs } = &b.exit
            && let Some(&v) = outputs.get(&Location::Rax)
            && let (Type::I64, bits) = facts.get(v)
            && let Some(value) = bits.concrete(Type::I64)
        {
            constants.insert(b.exit_rva, (v, value));
        }
    }
    for b in comp["consumers"]["boundaries"]
        .as_array()
        .into_iter()
        .flatten()
    {
        if b["kind"] != "return_rax" {
            continue;
        }
        let Some(site) = b["site"].as_u64().and_then(|n| u32::try_from(n).ok()) else {
            continue;
        };
        let value = outcome(c, b, &Json::Null).or_else(|| {
            let &(v, n) = constants.get(&site)?;
            Some(json!({"ssa":v,"expression":format!("{n:#x}"),"constant":n,
                "value_inputs":{},"evidence":"investigation.json#/cross_block/feedback"}))
        });
        if let Some(value) = value {
            observations.push(json!({"site":rva(&b["site"]),"kind":b["kind"],"value":value}));
        }
    }
    if observations.is_empty() {
        return;
    }
    let origins=c["stack_origins"]["reads"].as_object().into_iter().flatten().map(|(_,r)|
        json!({"site":r["site"],"source":r["source"],"offset":r["entry_rsp_offset"],"bytes":r["bytes"]})).collect::<Vec<_>>();
    c["behavior"] = json!({"schema":"volcanica.behavior.x64.v1","boundaries":observations,"computed_stack_reads":origins,
        "scope":"Static, if reached with modeled normal calls, restored call stacks and successful accesses. Masks describe the indicated value over symbolic inputs, independent of path feasibility. Indirect callees and their effects remain unknown."});
}
