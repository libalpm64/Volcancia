use super::graph;
use anyhow::Result;
use clap::Args;
use std::{
    io::{self, BufWriter, Write},
    path::PathBuf,
};
use volcanica::{cfg::Analyzer, codegen::structural::Image};

#[derive(Args)]
pub(super) struct Options {
    image: PathBuf,
    /// Hexadecimal RVA or exact export name.
    #[arg(long)]
    entry: String,
    /// Hexadecimal destination RVA beyond the current image.
    #[arg(long)]
    at: String,
}
pub(super) fn run(options: Options) -> Result<()> {
    let bytes = super::read_image(&options.image)?;
    let analyzer = Analyzer::new(&bytes)?;
    let map = analyzer.map();
    let entry = graph::select(map, &options.entry)?;
    let at = options.at.trim_start_matches("0x");
    let ir = Image::new(&analyzer)?.lift(entry)?;
    let fragment = ir.relocate(u32::from_str_radix(at, 16)?)?;
    let mut out = BufWriter::new(io::stdout().lock());
    serde_json::to_writer(
        &mut out,
        &serde_json::json!({
            "schema":"volcanica.structural.x64.v1","sha256":map.sha256,"ir":ir,
            "fragment":fragment,"fragment_sha256":volcanica::sha256(&fragment.bytes),
        }),
    )?;
    writeln!(out)?;
    out.flush()?;
    Ok(())
}
