use anyhow::{Context, Result};
use clap::Args;
use serde::Serialize;
use std::{
    fs,
    io::{self, BufWriter, Write},
    path::PathBuf,
};
use volcanica::{cfg::Analyzer, ir, lang};

#[derive(Args)]
pub(super) struct Options {
    /// Analysis source in UTF-8.
    script: PathBuf,
    /// PE image to read offline.
    #[arg(required_unless_present = "check")]
    image: Option<PathBuf>,
    /// Hexadecimal RVA or exact export name.
    #[arg(long, required_unless_present = "check")]
    entry: Option<String>,
    /// Compile only, without opening an image.
    #[arg(long, conflicts_with_all = ["image", "entry", "optimized", "sha256", "limit"])]
    check: bool,
    /// Query the verified, optimized version of the function.
    #[arg(long)]
    optimized: bool,
    /// Expected SHA-256 of the image.
    #[arg(long)]
    sha256: Option<String>,
    /// Maximum rows in the output. Zero counts matches only.
    #[arg(long, default_value_t = 1000)]
    limit: usize,
}

#[derive(Serialize)]
struct Output {
    image_sha256: String,
    script_sha256: String,
    optimized: bool,
    #[serde(flatten)]
    report: lang::Report,
}

pub(super) fn run(options: Options) -> Result<()> {
    let path = &options.script;
    let source = fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let program = lang::compile(source.trim_start_matches('\u{feff}'))
        .map_err(|e| anyhow::anyhow!("{}:{e}", path.display()))?;
    if options.check {
        println!("{} OK", program.name());
        return Ok(());
    }
    let bytes = super::read_checked_image(
        options.image.as_deref().context("missing image")?,
        options.sha256.as_deref(),
    )?;
    let analyzer = Analyzer::new(&bytes)?;
    let entry = super::graph::select(
        analyzer.map(),
        options.entry.as_deref().context("missing entry")?,
    )?;
    let mut function = ir::lift_at(&analyzer, entry)?;
    if options.optimized {
        function = function.optimize()?.0;
    }
    let output = Output {
        image_sha256: analyzer.map().sha256.clone(),
        script_sha256: volcanica::sha256(source.as_bytes()),
        optimized: options.optimized,
        report: program.run(&function, options.limit)?,
    };
    let mut out = BufWriter::new(io::stdout().lock());
    serde_json::to_writer_pretty(&mut out, &output)?;
    writeln!(out)?;
    out.flush()?;
    Ok(())
}
