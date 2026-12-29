//! Offline inspection only. Keep these rows out of the compilation ledger.
use anyhow::{Result, ensure};
use clap::Parser;
use serde_json::json;
use std::{
    fs,
    io::{self, BufWriter, Write},
    path::PathBuf,
};
use volcanica::{
    cfg::Analyzer,
    codegen::framed::{MixedRead, RangeCompiler},
    sha256,
};

#[derive(Parser)]
struct Args {
    image: PathBuf,
    #[arg(long)]
    sha256: String,
    /// Optional file for the independent FH3 ownership and write audit.
    #[arg(long)]
    fh3: Option<PathBuf>,
    /// Verify byte-for-byte SSA re-encoding of writable FH3 candidates in place.
    #[arg(long)]
    fh3_identity: bool,
    /// Include complete partial graphs and issues in each JSON line.
    #[arg(long)]
    detail: bool,
    /// Also report mixed-pointer read obligations observed during compilation.
    #[arg(long)]
    mixed: bool,
    /// Hypothetical readable bytes for each external alternative. Diagnostic only.
    #[arg(long, requires = "mixed")]
    readable: Option<u64>,
    /// Restrict the instruction inventory to one hexadecimal entry RVA.
    #[arg(long)]
    entry: Option<String>,
}

fn main() -> Result<()> {
    let args = Args::parse();
    let data = fs::read(&args.image)?;
    ensure!(sha256(&data) == args.sha256, "input digest mismatch");
    let analyzer = Analyzer::large_survey(&data)?;
    let entry = args
        .entry
        .map(|s| u32::from_str_radix(s.trim_start_matches("0x"), 16))
        .transpose()?;
    let ranges = analyzer
        .map()
        .functions
        .iter()
        .map(|f| (f.range.begin_rva, f.range.end_rva))
        .chain(
            analyzer
                .discovery()?
                .candidates
                .values()
                .map(|f| (f.range.begin_rva, f.range.end_rva)),
        )
        .filter(|&(start, _)| entry.is_none_or(|e| e == start))
        .collect::<Vec<_>>();
    ensure!(
        entry.is_none() || ranges.len() == 1,
        "expected one exact entry"
    );
    let mut candidates = std::collections::BTreeSet::new();
    if args.fh3_identity || args.fh3.is_some() {
        let report = analyzer.fh3_metadata_report()?;
        if args.fh3_identity {
            for d in report.descriptors.iter().filter(|d| d.writable) {
                candidates.extend(d.members.iter().map(|m| m.begin_rva));
            }
        }
        if let Some(path) = args.fh3 {
            let mut file = BufWriter::new(fs::File::create_new(path)?);
            serde_json::to_writer(&mut file, &report)?;
            file.flush()?;
        }
    }
    let compiler = (args.mixed || !candidates.is_empty())
        .then(|| RangeCompiler::new(&analyzer))
        .transpose()?;
    let placement = compiler
        .as_ref()
        .filter(|_| !candidates.is_empty())
        .map(|c| c.stable_placement(&data, analyzer.map().headers.preferred_base))
        .transpose()?;
    let mut out = BufWriter::new(io::stdout().lock());
    for (start, end) in ranges {
        let mut row = json!({"start":start,"end":end});
        if candidates.contains(&start)
            && let Some(p) = &placement
        {
            row["fh3_identity"] = match p.compile_fh3_identity(start) {
                Ok(body) => {
                    json!({"source_only":true,"sha256":sha256(body.bytes()),"size":body.bytes().len(),
                    "root":body.root_rva(),"info":body.info_rva(),"blocks":body.ssa().blocks().len(),
                    "instructions":body.instruction_count()})
                }
                Err(error) => json!({"error":format!("{error:#}")}),
            };
        }
        if args.mixed
            && let Some(compiler) = &compiler
        {
            let mut reads = vec![];
            let result = compiler.compile_traced(start, |stage, e| {
                if let Some(read) = e.downcast_ref::<MixedRead>() {
                    let mut item = json!({"stage":stage,"read":read});
                    if let Some(bytes) = args.readable {
                        item["assumed_readable"] = bytes.into();
                        item["required_index"] = json!(read.required_index(bytes));
                        item["bounds_fit"] = read.check_extent(bytes).is_some().into();
                    }
                    reads.push(item);
                }
            });
            if result.is_err() && !reads.is_empty() {
                row["mixed_reads"] = reads.into();
            }
        }
        match analyzer.partial_analysis(start) {
            Ok(p) => {
                ensure!(
                    p.range.begin_rva == start
                        && p.range.end_rva == end
                        && u64::from(p.known_bytes())
                            + u64::from(p.unknown_bytes())
                            + u64::from(p.unvisited_bytes())
                            == u64::from(end - start),
                    "inconsistent analysis inventory at {start:#x}"
                );
                row["decoded"] = p.known_bytes().into();
                row["instructions"] = p.known_count().into();
                row["unknown"] = p.unknown_bytes().into();
                row["barriers"] = json!(p.unknown);
                row["unvisited"] = p.unvisited_bytes().into();
                row["issues"] = p.issues.len().into();
                if args.detail {
                    row["graph"] = serde_json::to_value(&p)?;
                }
            }
            Err(e) => {
                row["error"] = e.to_string().into();
                row["unvisited"] = (end - start).into();
            }
        }
        serde_json::to_writer(&mut out, &row)?;
        writeln!(out)?;
    }
    out.flush()?;
    Ok(())
}
