//! Offline function inventory. Lifting, relocation and range selection
//! are separate probes. Imported observations never authorize compilation.
use super::{graph, label, read_checked_image};
use anyhow::{Context, Result, ensure};
use clap::Args;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
    path::PathBuf,
};
use volcanica::{
    cfg::Analyzer,
    codegen::{
        framed::{CompiledRange, RangeCompiler},
        structural::Image,
    },
    ir, sha256,
};

#[derive(Args)]
pub(super) struct Options {
    image: PathBuf,
    /// Exact exports or hexadecimal entry RVAs, repeated or comma separated.
    #[arg(long, value_delimiter = ',', required_unless_present = "all")]
    entry: Vec<String>,
    /// Include every runtime entry and inferred candidate.
    #[arg(long, conflicts_with = "entry")]
    all: bool,
    /// Use the large-image survey limits.
    #[arg(long)]
    large: bool,
    /// Pin the source image by SHA-256.
    #[arg(long)]
    sha256: Option<String>,
    /// Include reported observations from a trusted pilot functions.json.
    #[arg(long)]
    evidence: Option<PathBuf>,
    #[arg(long)]
    json: bool,
}

#[derive(Deserialize)]
struct Inventory {
    schema: String,
    functions: Vec<Recorded>,
}
#[derive(Deserialize)]
struct Recorded {
    image_sha256: String,
    entry_rva: u32,
    observations: Vec<Observation>,
}
#[derive(Deserialize, Serialize)]
struct Observation {
    case: String,
    scope: String,
    route: String,
    backend: String,
    output_sha256: Option<String>,
    total: usize,
    held_out: usize,
    matched: Option<usize>,
    conditional: Option<bool>,
    stop: Option<String>,
}

fn history(path: &std::path::Path, hash: &str) -> Result<BTreeMap<u32, Vec<Observation>>> {
    let data: Inventory = serde_json::from_reader(io::BufReader::new(std::fs::File::open(path)?))?;
    ensure!(
        data.schema == "volcanica.functions.x64.v1",
        "unknown evidence schema"
    );
    let mut rows = BTreeMap::new();
    for r in data
        .functions
        .into_iter()
        .filter(|r| r.image_sha256 == hash)
    {
        let mut seen = BTreeSet::new();
        for o in &r.observations {
            ensure!(seen.insert((&o.case, &o.route)), "duplicate observation");
            ensure!(
                match o.route.as_str() {
                    "structural" | "ssa" | "ir" => o.scope == "function" && o.backend == o.route,
                    "mixed" =>
                        o.scope == "function" && matches!(o.backend.as_str(), "ssa" | "structural"),
                    "ssa_to_structural" | "structural_to_ssa" =>
                        o.scope == "program" && matches!(o.backend.as_str(), "ssa" | "structural"),
                    _ => false,
                } && o.held_out <= o.total,
                "invalid observation scope or counts"
            );
            if o.stop.is_some() {
                ensure!(
                    o.matched.is_none() && o.total == 0 && o.output_sha256.is_none(),
                    "stopped route has results"
                );
            } else {
                ensure!(
                    o.total > 0 && o.matched.is_some_and(|n| n <= o.total),
                    "invalid agreement count"
                );
                if o.route == "ir" {
                    ensure!(o.output_sha256.is_none(), "IR has a linked output");
                } else {
                    ensure!(
                        o.output_sha256.as_ref().is_some_and(|s| s.len() == 64
                            && s.bytes().all(|b| b.is_ascii_hexdigit())
                            && !s.eq_ignore_ascii_case(hash)),
                        "invalid linked image identity"
                    );
                }
            }
        }
        ensure!(
            rows.insert(r.entry_rva, r.observations).is_none(),
            "duplicate entry in evidence"
        );
    }
    ensure!(!rows.is_empty(), "no evidence for this image SHA-256");
    Ok(rows)
}

fn emission(compiler: &RangeCompiler<'_, '_>, at: u32, end: u32) -> Value {
    let mut attempts = vec![];
    let result = compiler.compile_traced(at, |stage, err| {
        attempts.push(json!({"stage":stage,"reason":format!("{err:#}")}))
    });
    let describe = |kind: &str, bytes: &[u8], paired: bool, contract: Option<u8>, pinned: bool| {
        json!({
            "status":"emitted","kind":kind,"bytes":bytes.len(),"sha256":sha256(bytes),
            "paired_memory":paired,"minimum_argument_slots":contract,"pinned_return":pinned,
            "rejected_alternatives":attempts
        })
    };
    match result {
        Ok(CompiledRange::Independent(b, c)) => describe(
            "independent",
            &b.fragment.bytes,
            b.memory_equivalence.is_some(),
            c.map(|c| c.minimum_slots),
            false,
        ),
        Ok(CompiledRange::Joined(b)) => match b.member(at, end) {
            Ok(bytes) => describe("joined", bytes, false, None, b.body.pinned_return.is_some()),
            Err(e) => blocked(e),
        },
        Ok(CompiledRange::Fixed(b)) => describe(
            "fixed",
            &b.fragment.bytes,
            !b.paired_reads.is_empty() || !b.paired_call_reads.is_empty(),
            b.input_contract.as_ref().map(|c| c.minimum_slots),
            b.pinned_return.is_some(),
        ),
        Ok(CompiledRange::Exception(b)) => describe(
            "exception",
            &b.fragment.bytes,
            !b.paired_reads.is_empty() || !b.paired_call_reads.is_empty(),
            b.input_contract.as_ref().map(|c| c.minimum_slots),
            b.pinned_return.is_some(),
        ),
        Ok(CompiledRange::Regions(b)) => describe(
            "regions",
            &b.fragment.bytes,
            !b.paired_reads.is_empty() || !b.paired_call_reads.is_empty(),
            b.input_contract.as_ref().map(|c| c.minimum_slots),
            b.pinned_return.is_some(),
        ),
        Err(e) => {
            json!({"status":"blocked","reason":format!("{e:#}"),"rejected_alternatives":attempts})
        }
    }
}

fn blocked(error: impl std::fmt::Display) -> Value {
    json!({"status":"blocked","reason":format!("{error:#}")})
}

fn probe(
    a: &Analyzer<'_>,
    compiler: &Result<RangeCompiler<'_, '_>>,
    fallback: Option<&Image<'_, '_>>,
    at: u32,
    end: u32,
) -> Value {
    let mut row = json!({"image_sha256":a.map().sha256,"entry_rva":at,"end_rva":end,"name":label(a.map(),at)});
    match a.at(at) {
        Ok(g) => {
            row["discovery"] = json!({"status":"found","origin":g.origin,"blocks":g.blocks.len(),"issues":g.issues.len(),"unvisited_spans":g.unvisited.len()});
            row["ir"] = match ir::lift_independent(&g) {
                Ok(body) => match body.verify() {
                    Ok(()) => {
                        json!({"status":if body.is_partial(){"partial"}else{"verified"},"verified":true,"frontiers":body.frontier_counts(),"findings":body.finding_counts()})
                    }
                    Err(e) => {
                        json!({"status":"invalid","verified":false,"reason":format!("{e:#}")})
                    }
                },
                Err(e) => blocked(e),
            };
        }
        Err(e) => {
            row["discovery"] = blocked(e);
            row["ir"] = json!({"status":"unavailable","reason":"missing graph"});
        }
    }
    let layout = compiler
        .as_ref()
        .ok()
        .map(RangeCompiler::structural_image)
        .or(fallback);
    row["structural"] = match layout {
        Some(image) => match image.lift(at).and_then(|body| {
            let dest = a
                .map()
                .headers
                .image_size
                .checked_next_multiple_of(65536)
                .and_then(|base| base.checked_add(at))
                .context("placement overflow")?;
            body.relocate(dest)
        }) {
            Ok(f) => {
                json!({"status":"relocated","destination_rva":f.begin_rva,"bytes":f.bytes.len(),
                "sha256":sha256(&f.bytes),"retained":f.retained,"references":f.references.len(),
                "pending_unwind":f.pending_unwind.is_some()})
            }
            Err(e) => blocked(e),
        },
        None => blocked("structural index unavailable"),
    };
    row["ssa"] = match compiler {
        Ok(c) => emission(c, at, end),
        Err(e) => blocked(e),
    };
    row
}

pub(super) fn run(o: Options) -> Result<()> {
    let bytes = read_checked_image(&o.image, o.sha256.as_deref())?;
    let a = if o.large {
        Analyzer::large_survey(&bytes)?
    } else {
        Analyzer::new(&bytes)?
    };
    let hash = &a.map().sha256;
    let mut recorded = o
        .evidence
        .as_deref()
        .map(|p| history(p, hash))
        .transpose()?
        .unwrap_or_default();
    let ranges: BTreeMap<_, _> = a
        .map()
        .functions
        .iter()
        .map(|r| (r.range.begin_rva, r.range.end_rva))
        .chain(
            a.discovery()?
                .candidates
                .values()
                .map(|r| (r.range.begin_rva, r.range.end_rva)),
        )
        .collect();
    let entries: BTreeSet<u32> = if o.all {
        ranges.keys().copied().collect()
    } else {
        o.entry
            .iter()
            .map(|s| graph::select(a.map(), s))
            .collect::<Result<_>>()?
    };
    let compiler = RangeCompiler::new(&a);
    let fallback = if compiler.is_err() {
        Image::new(&a).ok()
    } else {
        None
    };
    let mut out = io::BufWriter::new(io::stdout().lock());
    if o.json {
        write!(
            out,
            "{{\"schema\":\"volcanica.functions.x64.v1\",\"functions\":["
        )?;
    } else {
        writeln!(
            out,
            "RVA         Discovery   Structural   IR          SSA          Observations   Name"
        )?;
    }
    for (i, at) in entries.into_iter().enumerate() {
        let mut row = if let Some(&end) = ranges.get(&at) {
            probe(&a, &compiler, fallback.as_ref(), at, end)
        } else {
            json!({"image_sha256":hash,"entry_rva":at,"name":label(a.map(),at),
                "discovery":{"status":"missing","reason":"no exact recorded or inferred entry"},
                "ir":{"status":"unavailable"},"structural":{"status":"unavailable"},"ssa":{"status":"unavailable"}})
        };
        let evidence = recorded.remove(&at).unwrap_or_default();
        ensure!(
            evidence.is_empty() || ranges.contains_key(&at),
            "observation has no exact function entry at {at:#x}"
        );
        if o.json {
            row["observations"] = serde_json::to_value(evidence)?;
            if i != 0 {
                write!(out, ",")?;
            }
            serde_json::to_writer(&mut out, &row)?;
        } else {
            let status = |key: &str| row[key]["status"].as_str().unwrap_or("unknown");
            let ssa = row["ssa"]["kind"].as_str().unwrap_or_else(|| status("ssa"));
            writeln!(
                out,
                "{at:#010x}  {:<11} {:<12} {:<11} {:<12} {:<14} {}",
                status("discovery"),
                status("structural"),
                status("ir"),
                ssa,
                if evidence.is_empty() {
                    "none".to_owned()
                } else {
                    format!("{} reported", evidence.len())
                },
                row["name"].as_str().unwrap()
            )?;
            for key in ["discovery", "structural", "ir", "ssa"] {
                if let Some(reason) = row[key]["reason"].as_str() {
                    writeln!(out, "  {key}  {}", reason.escape_default())?;
                }
            }
            if row["ssa"]["paired_memory"] == true {
                writeln!(out, "  Requires paired memory reads")?;
            }
            if let Some(slots) = row["ssa"]["minimum_argument_slots"].as_u64() {
                writeln!(out, "  Caller contract requires {slots} argument slots")?;
            }
            if row["ssa"]["pinned_return"] == true {
                writeln!(out, "  Return address must remain pinned")?;
            }
            for obs in evidence {
                let result = obs.stop.unwrap_or_else(|| {
                    format!(
                        "{}/{} matched, {} held out",
                        obs.matched.unwrap_or_default(),
                        obs.total,
                        obs.held_out
                    )
                });
                writeln!(
                    out,
                    "  {} {} ({})  {}{}",
                    obs.scope,
                    obs.route.escape_default(),
                    obs.backend.escape_default(),
                    result.escape_default(),
                    if obs.conditional == Some(true) {
                        " (conditional)"
                    } else {
                        ""
                    }
                )?;
            }
        }
    }
    if o.json {
        writeln!(out, "]}}")?;
    }
    out.flush()?;
    Ok(())
}
