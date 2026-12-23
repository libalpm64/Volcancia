//! Offline stress survey. Emits coverage and aggregate failure counts only.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use serde::Serialize;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use volcanica::{
    cfg::{Analyzer, CodeRange},
    codegen::structural::Image,
    sha256,
};

#[derive(Parser)]
struct Args {
    /// Local Windows x64 build. Never loaded or executed.
    image: PathBuf,
    /// Include per-range identity and fragment digest for regression comparison.
    #[arg(long)]
    ledger: bool,
    /// Verify the build identity before analysis.
    #[arg(long)]
    sha256: Option<String>,
    /// Increase discovery budgets and report empty and reversed rows separately.
    #[arg(long)]
    large: bool,
}
#[derive(Default, Serialize)]
struct Size {
    entries: u64,
    bytes: u64,
}
impl Size {
    fn add(&mut self, len: u32) {
        self.entries += 1;
        self.bytes += u64::from(len);
    }
}

#[derive(Default, Serialize)]
struct Stats {
    total: Size,
    relocated: Size,
    encoder_only: Size,
    indirect: Size,
    changed: Size,
    references: u64,
    retained_instructions: u64,
    encoded_instructions: u64,
    excluded: BTreeMap<String, Size>,
}
impl Stats {
    fn record(&mut self, len: u32, result: &Result<volcanica::codegen::structural::Fragment>) {
        self.total.add(len);
        match result {
            Ok(f) => {
                self.relocated.add(len);
                if f.retained == 0 {
                    self.encoder_only.add(len);
                }
                if f.indirect > 0 {
                    self.indirect.add(len);
                }
                if f.changed > 0 {
                    self.changed.add(len);
                }
                self.references += f.references.len() as u64;
                self.retained_instructions += f.retained as u64;
                self.encoded_instructions += f.encoded as u64;
            }
            Err(e) => {
                let message = e.to_string();
                let group = message.split(" at 0x").next().unwrap_or(&message);
                self.excluded.entry(group.to_owned()).or_default().add(len);
            }
        }
    }
}

fn survey(bytes: &[u8], large: bool, ledger: bool) -> Result<Value> {
    let a = if large {
        Analyzer::large_survey(bytes)?
    } else {
        Analyzer::new(bytes)?
    };
    let map = a.map();
    let discovery = a.discovery()?;
    let image = Image::new(&a)?;
    let delta = map
        .headers
        .image_size
        .checked_next_multiple_of(65536)
        .context("placement overflow")?;
    let mut entries = Vec::new();
    let mut rejection_reasons = BTreeMap::new();
    let mut unwind_exclusions = BTreeMap::<&str, Size>::new();
    let mut runtime = Stats::default();
    let mut inferred = Stats::default();
    let mut sizes = BTreeMap::<&str, Stats>::new();
    let mut all = Stats::default();
    for range in map
        .functions
        .iter()
        .map(|r| CodeRange::from(r.range))
        .chain(discovery.candidates.values().map(|c| c.range))
    {
        let len = range.end_rva - range.begin_rva;
        let dest = range
            .begin_rva
            .checked_add(delta)
            .context("destination overflow")?;
        let result = image.lift(range.begin_rva).and_then(|ir| ir.relocate(dest));
        if ledger {
            if let Err(error) = &result {
                rejection_reasons.insert(range.begin_rva, error.to_string());
            }
            entries.push((
                range.begin_rva,
                range.end_rva,
                result.as_ref().ok().map(|f| sha256(&f.bytes)),
            ));
        }
        if range.unwind_rva.is_some() {
            if result.is_err()
                && let Some(u) = map.lookup(range.begin_rva).and_then(|f| f.unwind.as_ref())
            {
                // Count these independently of the first error reported by the lifter.
                let reason = if u.chain.is_some() {
                    Some("chained")
                } else if u.handler_rva.is_some() {
                    Some(match (u.exception_handler, u.termination_handler) {
                        (true, true) => "exception and termination handler",
                        (true, false) => "exception handler",
                        (false, true) => "termination handler",
                        _ => "other handler",
                    })
                } else if u.version != 1 {
                    Some("versioned epilogue")
                } else {
                    None
                };
                if let Some(reason) = reason {
                    unwind_exclusions.entry(reason).or_default().add(len);
                }
            }
            runtime.record(len, &result)
        } else {
            inferred.record(len, &result)
        }
        let group = match len {
            0..=63 => "under_64",
            64..=511 => "64_to_511",
            512..=4095 => "512_to_4095",
            _ => "4096_plus",
        };
        sizes.entry(group).or_default().record(len, &result);
        all.record(len, &result);
    }
    ensure!(
        all.total.entries
            == all.relocated.entries + all.excluded.values().map(|s| s.entries).sum::<u64>()
            && all.total.bytes
                == all.relocated.bytes + all.excluded.values().map(|s| s.bytes).sum::<u64>(),
        "inconsistent coverage"
    );
    let reversed = map
        .findings
        .iter()
        .filter(|f| f.reason == "reversed runtime row excluded from survey")
        .count();
    Ok(
        json!({"unwind_exclusions":unwind_exclusions,"ledger":entries,"rejection_reasons":rejection_reasons,"runtime":runtime,"inferred":inferred,"all":all,"sizes":sizes,
        "empty_rows":a.omitted_runtime_rows()? - reversed, "reversed_rows":reversed, "rejected_seeds":discovery.rejected.len(),"caller_cache_limited":discovery.callers_limited(),
        "executable_section_bytes":map.headers.sections.iter().filter(|s|s.executable).map(|s|u64::from(if s.virtual_size==0{s.file_size}else{s.virtual_size})).sum::<u64>()}),
    )
}

fn main() -> Result<()> {
    let args = Args::parse();
    let bytes = fs::read(&args.image)?;
    let hash = sha256(&bytes);
    ensure!(
        args.sha256.is_none_or(|s| s.eq_ignore_ascii_case(&hash)),
        "build digest mismatch"
    );
    let mut report = json!({"schema":"volcanica.structural.scale.x64.v1","image":args.image.file_name().and_then(|s|s.to_str()),"sha256":hash,"large":args.large});
    match survey(&bytes, args.large, args.ledger) {
        Ok(data) => report["coverage"] = data,
        Err(e) => {
            report["error"] = Value::String(format!("{e:#}"));
            println!("{report}");
            return Err(e);
        }
    }
    println!("{report}");
    Ok(())
}
