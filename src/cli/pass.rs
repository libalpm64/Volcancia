use super::lift_cli;
use anyhow::{Context, Result};
use clap::Args;
use serde_json::json;
use std::{
    fs,
    io::{self, BufWriter, Write},
    path::PathBuf,
};
use volcanica::{
    cfg::Analyzer,
    ir::{self, Location},
    lang,
};

#[derive(Args)]
pub(super) struct Options {
    /// Rule declarations in UTF-8.
    script: PathBuf,
    /// Image to read offline.
    #[arg(required_unless_present = "check")]
    image: Option<PathBuf>,
    /// Hexadecimal RVA or export.
    #[arg(long, required_unless_present = "check")]
    entry: Option<String>,
    /// Prove the rules without opening an image.
    #[arg(long,conflicts_with_all=["image","entry","sha256","query","run"])]
    check: bool,
    /// Expected image digest.
    #[arg(long)]
    sha256: Option<String>,
    /// Run a query on the transformed SSA.
    #[arg(long)]
    query: Option<PathBuf>,
    /// Maximum projected rows.
    #[arg(long, requires = "query")]
    rows: Option<usize>,
    /// Compare both IR executions using the supplied state.
    #[arg(long)]
    run: bool,
    /// Set REGISTER=HEX, repeat for multiple inputs.
    #[arg(long,requires="run",value_parser=lift_cli::assignment)]
    set: Vec<(Location, u64)>,
    /// Map read-only ADDRESS=HEXBYTES.
    #[arg(long,requires="run",value_parser=lift_cli::span)]
    bytes: Vec<(u64, Vec<u8>)>,
    /// Map writable ADDRESS=HEXBYTES.
    #[arg(long,requires="run",value_parser=lift_cli::span)]
    writable: Vec<(u64, Vec<u8>)>,
    /// Reserve uninitialized ADDRESS=DECIMAL_SIZE.
    #[arg(long,requires="run",value_parser=lift_cli::scratch)]
    scratch: Vec<(u64, usize)>,
    /// Maximum interpreter steps per run.
    #[arg(long, requires = "run")]
    limit: Option<u64>,
}

fn print(output: &impl serde::Serialize) -> Result<()> {
    let mut out = BufWriter::new(io::stdout().lock());
    serde_json::to_writer_pretty(&mut out, output)?;
    writeln!(out)?;
    out.flush()?;
    Ok(())
}

pub(super) fn run(o: Options) -> Result<()> {
    let script =
        fs::read_to_string(&o.script).with_context(|| format!("reading {}", o.script.display()))?;
    let pass = lang::compile_pass(script.trim_start_matches('\u{feff}'))
        .map_err(|err| anyhow::anyhow!("{}:{err}", o.script.display()))?;
    let digest = volcanica::sha256(script.as_bytes());
    if o.check {
        return print(
            &json!({"schema":"volcanica.rules.v1","script_sha256":digest,"proofs":pass.proofs().collect::<Vec<_>>()}),
        );
    }
    let query = o
        .query
        .map(|path| -> Result<_> {
            let source =
                fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let q = lang::compile(source.trim_start_matches('\u{feff}'))
                .map_err(|e| anyhow::anyhow!("{}:{e}", path.display()))?;
            Ok((q, volcanica::sha256(source.as_bytes())))
        })
        .transpose()?;
    let bytes = super::read_checked_image(
        o.image.as_deref().context("missing image")?,
        o.sha256.as_deref(),
    )?;
    let analyzer = Analyzer::new(&bytes)?;
    let entry = super::graph::select(analyzer.map(), o.entry.as_deref().context("missing entry")?)?;
    let original = ir::lift_at(&analyzer, entry)?;
    let (after, report) = pass.apply(&original)?;
    let mut output = serde_json::to_value(report)?;
    output["image_sha256"] = json!(analyzer.map().sha256);
    output["script_sha256"] = json!(digest);
    if let Some((q, hash)) = query {
        output["query_sha256"] = json!(hash);
        output["query"] = json!(q.run(&after, o.rows.unwrap_or(1000))?);
    }
    if o.run {
        let (inputs, memory) = lift_cli::state(o.set, o.bytes, o.writable, o.scratch)?;
        let (end, diff) =
            original.run_checked(&after, &inputs, &memory, o.limit.unwrap_or(100_000))?;
        let outcome = if end.return_rva.is_some() {
            "return"
        } else if end.frontier.is_some() {
            "frontier"
        } else {
            "finding"
        };
        output["comparison"] =
            json!({"outcome":outcome,"trace":diff,"execution":end,"written":end.written});
    }
    print(&output)
}
