use super::{graph, label};
use anyhow::Result;
use clap::Args;
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;
use volcanica::cfg::Analyzer;

#[derive(Args)]
pub(super) struct Options {
    image: PathBuf,
    /// Hexadecimal RVA or exact export name.
    #[arg(long)]
    entry: String,
    /// Accepted for consistency with other commands. Output is always JSON.
    #[arg(long)]
    json: bool,
}

pub(super) fn run(options: Options) -> Result<()> {
    let Options { image, entry, .. } = options;
    let bytes = super::read_image(&image)?;
    let analyzer = Analyzer::new(&bytes)?;
    let map = analyzer.map();
    let rva = graph::select(map, &entry)?;
    let f = volcanica::ir::lift_at(&analyzer, rva)?;
    let mut out = BufWriter::new(io::stdout().lock());
    serde_json::to_writer(
        &mut out,
        &serde_json::json!({
            "schema": "volcanica.backend.x64.v1",
            "sha256": map.sha256, "name": label(map, f.range.begin_rva),
            "budget": volcanica::ir::Budget::WINDOWS_X64,
            "partial": f.is_partial(), "frontiers": f.frontier_counts(),
            "ir_findings": f.finding_counts(), "function": f.backend_contract()?,
        }),
    )?;
    writeln!(out)?;
    out.flush()?;
    Ok(())
}
