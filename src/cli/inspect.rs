use anyhow::{Context, Result, ensure};
use clap::Args;
use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;
use volcanica::ImageMap;

#[derive(Args)]
pub(super) struct Options {
    image: PathBuf,
    /// Write a new JSON identity map, including findings and decoded prologues.
    #[arg(long)]
    map: Option<PathBuf>,
    /// Print the complete JSON map to stdout.
    #[arg(long)]
    json: bool,
    /// Print every finding in the text summary.
    #[arg(long)]
    all_findings: bool,
    /// Exit unsuccessfully on any finding. Coverage gaps alone are informational.
    #[arg(long)]
    strict: bool,
}

pub(super) fn run(options: Options) -> Result<()> {
    let Options {
        image,
        map,
        json,
        all_findings,
        strict,
    } = options;
    let bytes = super::read_image(&image)?;
    let result = ImageMap::analyze(&bytes)?;
    if let Some(path) = map {
        let file = File::create_new(&path)
            .with_context(|| format!("creating new map {}", path.display()))?;
        write_map(file, &result)?;
    }
    if json {
        write_map(io::stdout().lock(), &result)?
    } else {
        summarize(&result, all_findings)
    }
    ensure!(
        !strict || result.findings.is_empty(),
        "strict inspection found {} issues",
        result.findings.len()
    );
    Ok(())
}

fn write_map(writer: impl Write, map: &ImageMap) -> Result<()> {
    let mut out = BufWriter::new(writer);
    serde_json::to_writer(&mut out, map)?;
    writeln!(out)?;
    out.flush()?;
    Ok(())
}

fn summarize(map: &ImageMap, all: bool) {
    let h = &map.headers;
    let kind = if h.subsystem == 1 {
        "native"
    } else if h.dll {
        "DLL"
    } else {
        "EXE"
    };
    let unwind = map.functions.iter().filter_map(|f| f.unwind.as_ref());
    let handlers = unwind.clone().filter(|u| u.handler_rva.is_some()).count();
    let chains = unwind.clone().filter(|u| u.chain.is_some()).count();
    let gap_bytes: u64 = map
        .gaps
        .iter()
        .map(|g| u64::from(g.end_rva - g.begin_rva))
        .sum();
    println!(
        "AMD64 {kind}   preferred base {:#x}   entry RVA {:#x}",
        h.preferred_base, h.entry_rva
    );
    println!("SHA-256 {}", map.sha256);
    println!(
        "{} sections   {} named code RVAs   {} runtime ranges",
        h.sections.len(),
        map.exports.len(),
        map.functions.len()
    );
    println!(
        "{} unwind records decoded   {handlers} with handlers   {chains} chained",
        unwind.count()
    );
    println!(
        "{} uncovered executable spans ({gap_bytes} bytes, may include padding or leaf code)",
        map.gaps.len()
    );
    println!("{} findings", map.findings.len());
    let missing = map
        .functions
        .iter()
        .filter(|f| !f.has_file_bytes(h))
        .count();
    if missing != 0 {
        println!("  {missing} runtime ranges lack complete file-backed code bytes");
    }
    let show = if all {
        map.findings.len()
    } else {
        map.findings.len().min(8)
    };
    for finding in &map.findings[..show] {
        let owner = finding
            .function_rva
            .map_or("image".to_string(), |r| format!("function {r:#x}"));
        println!("  {owner} at {:#x}  {}", finding.at_rva, finding.reason);
    }
    if show < map.findings.len() {
        println!(
            "  {} more. Use --all-findings or --map FILE.",
            map.findings.len() - show
        );
    }
}
