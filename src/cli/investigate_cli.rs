//! Standalone investigation bundles. Never load an input as a module.
use anyhow::{Context, Result, ensure};
use clap::Args;
#[path = "behavior.rs"]
mod behavior;
use std::{fs, path::PathBuf};
use volcanica::{
    cfg::Analyzer,
    ir::investigation::{Layout, investigate},
};

#[derive(Args)]
pub struct Options {
    image: PathBuf,
    /// Export (optionally module!name), hexadecimal RVA, or sub_<preferred VA>.
    #[arg(long)]
    entry: String,
    /// Returned register, write:HEX_RVA[:ZERO_BASED_STORE_INDEX], branch:HEX_RVA,
    /// before:HEX_RVA:REGISTER or after:HEX_RVA:REGISTER.
    /// Defaults to EAX for checkout observations and RAX otherwise.
    /// Select cf for the whole-function carry audit and carry.json.
    #[arg(long)]
    focus: Option<String>,
    /// Restrict a register query to one RET instruction (hexadecimal RVA).
    #[arg(long,value_parser=super::address)]
    return_site: Option<u64>,
    /// Optional declared stable, stack-disjoint input fields in JSON.
    #[arg(long)]
    layout: Option<PathBuf>,
    /// Saved checkout.v2 report with sibling build directories. Replay verified IR only.
    #[arg(long)]
    observations: Option<PathBuf>,
    /// Digest-bound register cases for a local branch. Replay verified IR only.
    #[arg(long, conflicts_with = "observations")]
    branch_cases: Option<PathBuf>,
    /// Optional expected image digest.
    #[arg(long)]
    sha256: Option<String>,
    /// Soft LLM token target, enforced as twice this many UTF-8 bytes.
    #[arg(long, default_value_t = 2000)]
    tokens: usize,
    /// New directory for investigation.json, llm.json and context.json.
    #[arg(long)]
    out: PathBuf,
}
pub fn run(o: Options) -> Result<()> {
    let bytes = super::read_checked_image(&o.image, o.sha256.as_deref())?;
    let a = Analyzer::new(&bytes)?;
    let name = if let Some((module, name)) = o.entry.split_once('!') {
        ensure!(
            o.image
                .file_stem()
                .is_some_and(|n| n.to_string_lossy().eq_ignore_ascii_case(module)),
            "module name does not match image"
        );
        name
    } else {
        &o.entry
    };
    let entry = if let Some(va) = name.strip_prefix("sub_")
        && !a.map().exports.values().flatten().any(|n| n == name)
    {
        let va = super::address(va).map_err(anyhow::Error::msg)?;
        let base = a.map().headers.preferred_base;
        a.map()
            .to_rva(va, base)
            .context("preferred address is outside this image")?
    } else {
        super::graph::select(a.map(), name)?
    };
    let mut layout: Option<Layout> = o
        .layout
        .map(|p| -> Result<_> { Ok(serde_json::from_slice(&fs::read(p)?)?) })
        .transpose()?;
    if o.observations.is_some() && layout.is_none() {
        layout = Some(serde_json::from_str(volcanica::checkout::LAYOUT_JSON)?);
    }
    let focus = o.focus.as_deref().unwrap_or(if o.observations.is_some() {
        "eax"
    } else {
        "rax"
    });
    ensure!(
        !(o.observations.is_some() && focus.to_ascii_lowercase().starts_with("branch:")),
        "checkout observations cannot bind branch queries. Use --branch-cases"
    );
    let bundle = investigate(
        &a,
        entry,
        focus,
        o.return_site.map(u32::try_from).transpose()?,
        layout.as_ref(),
        o.tokens,
    )?;
    let observation = o
        .observations
        .map(|path| volcanica::checkout::import_report(&path, &a, &bundle))
        .transpose()?;
    let replay = o
        .branch_cases
        .map(|path| -> Result<_> {
            ensure!(
                fs::metadata(&path)?.len() <= 1_048_576,
                "branch cases exceed 1 MiB"
            );
            bundle.branch_replay(&fs::read(&path)?)
        })
        .transpose()?;
    let mut compact = match &observation {
        Some(layer) => volcanica::checkout::compact_report(&bundle.compact, layer)?,
        None => bundle.compact.clone(),
    };
    if let Some(report) = &replay {
        let cases = report["cases"].as_array().unwrap();
        let matched = cases
            .iter()
            .filter(|row| row["comparison"] == "matched")
            .count();
        let stopped = cases
            .iter()
            .filter(|row| row["comparison"] == "stopped")
            .count();
        let conflicts = cases
            .iter()
            .filter(|row| row["comparison"] == "contradiction")
            .count();
        let events = cases
            .iter()
            .map(|row| row["events"].as_array().unwrap().len())
            .sum::<usize>();
        compact["replay"] = serde_json::json!({"source":"branch.json","cases":cases.len(),
            "matched":matched,"contradictions":conflicts,"stopped":stopped,"events":events});
        // Keep one concrete, scoped answer in the model's packet. Preserve
        // conflicts first, then prefer the run with the most decisions.
        if let Some(row) = cases.iter().max_by_key(|t| {
            (
                t["comparison"] == "contradiction",
                t["events"].as_array().unwrap().len(),
            )
        }) {
            let mut example =
                serde_json::json!({"case":row["name"],"comparison":row["comparison"]});
            if let Some(event) = row["events"].as_array().unwrap().last() {
                example["last_decision"] = serde_json::json!({"iteration":event["iteration"],
                    "visit":event["visit"],"flags":event["flags"],"producers":event["sources"],
                    "taken":event["taken"],"next":event["next"],"first_load":event["loads"][0]});
            }
            if !row["stop"].is_null() {
                example["stop"] = row["stop"].clone();
            }
            if serde_json::to_vec(&example)?.len() <= 960 {
                compact["replay"]["example"] = example;
            }
        }
        let bytes = o.tokens * 2;
        while serde_json::to_vec(&compact)?.len() > bytes {
            if compact["evidence"].as_array_mut().unwrap().pop().is_some() {
                compact["omitted_nodes"] =
                    serde_json::json!(compact["omitted_nodes"].as_u64().unwrap() + 1);
            } else if compact["cases"].as_array().unwrap().len() <= 1
                && compact["replay"]
                    .as_object_mut()
                    .unwrap()
                    .remove("example")
                    .is_some()
            {
                continue;
            } else {
                ensure!(
                    compact["cases"].as_array_mut().unwrap().pop().is_some(),
                    "token budget too small for branch metadata"
                );
                compact["omitted_cases"] =
                    serde_json::json!(compact["omitted_cases"].as_u64().unwrap() + 1);
            }
        }
        println!(
            "{matched} / {} branch cases matched observations, {events} decisions, {stopped} stopped, {conflicts} contradictions",
            cases.len()
        );
    }
    if let Some(parent) = o.out.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::create_dir(&o.out)
        .with_context(|| format!("expected a new output directory at {}", o.out.display()))?;
    for (name, content) in [
        (
            "investigation.json",
            serde_json::to_vec_pretty(&bundle.full)?,
        ),
        ("llm.json", serde_json::to_vec(&compact)?),
        ("context.json", serde_json::to_vec(&bundle.context)?),
    ] {
        fs::write(o.out.join(name), content)?;
    }
    if let Some(view) = bundle.full["cross_block"].get("behavior") {
        let mut view = view.clone();
        view["subject"] = bundle.full["subject"].clone();
        fs::write(o.out.join("behavior.txt"), behavior::text(&view))?;
        fs::write(
            o.out.join("behavior.json"),
            serde_json::to_vec_pretty(&view)?,
        )?;
    }
    if let Some(audit) = &bundle.carry {
        fs::write(o.out.join("carry.json"), serde_json::to_vec_pretty(audit)?)?;
        println!("Carry audit {}", audit["summary"]);
    }
    if let Some(report) = replay {
        fs::write(
            o.out.join("branch.json"),
            serde_json::to_vec_pretty(&report)?,
        )?;
    }
    if let Some(layer) = observation {
        fs::write(
            o.out.join("observations.json"),
            serde_json::to_vec_pretty(&layer)?,
        )?;
        fs::write(
            o.out.join("static-llm.json"),
            serde_json::to_vec(&bundle.compact)?,
        )?;
        println!(
            "{} of {} checkout returns match checked replay",
            layer["matched"],
            layer["events"].as_array().unwrap().len()
        );
    }
    println!(
        "{}  {}  {} paths  {} evidence nodes",
        o.entry,
        focus,
        bundle.full["cases"].as_array().unwrap().len(),
        bundle.full["nodes"].as_array().unwrap().len()
    );
    println!("{}", o.out.join("investigation.json").display());
    Ok(())
}
