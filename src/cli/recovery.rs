//! Offline measurement over survey evidence. Never opens a binary or invokes a solver.
use anyhow::{Context, Result, ensure};
use clap::Args;
use serde::Serialize;
use serde_json::Value;
use std::{
    fs,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
};
use volcanica::ir::investigation::survey::recovery::{Scorecard, compare};

#[derive(Args)]
pub struct Options {
    /// Saved survey.json files, one per distinct image.
    #[arg(required = true)]
    surveys: Vec<PathBuf>,
    /// New output directory.
    #[arg(long)]
    out: PathBuf,
    /// Previous recovery.json covering exactly these image digests.
    #[arg(long)]
    baseline: Option<PathBuf>,
    /// Exit unsuccessfully on a downgrade, lost question, lost bit or conflicting bit.
    #[arg(long, requires = "baseline")]
    fail_on_regression: bool,
}

fn write(path: PathBuf, data: &impl Serialize) -> Result<()> {
    let mut w = BufWriter::new(
        fs::File::create(&path).with_context(|| format!("creating {}", path.display()))?,
    );
    serde_json::to_writer_pretty(&mut w, data)?;
    writeln!(w)?;
    w.flush()?;
    Ok(())
}

pub fn save(score: &Scorecard, out: &Path, delta: Option<&Value>) -> Result<()> {
    let mut text = score.text();
    if let Some(d) = delta {
        write(out.join("changes.json"), d)?;
        text.push_str(&format!(
            "\nChanges since baseline\n{}\n",
            serde_json::to_string_pretty(&d["counts"])?
        ));
    }
    write(out.join("recovery.json"), score)?;
    fs::write(out.join("recovery.txt"), text)?;
    Ok(())
}

pub fn run(options: Options) -> Result<()> {
    let Options {
        surveys,
        out,
        baseline,
        fail_on_regression,
    } = options;
    ensure!(
        !out.try_exists()?,
        "recovery output directory already exists"
    );
    let mut score = Scorecard::new();
    for path in surveys {
        let bytes = fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        let doc = serde_json::from_slice(&bytes)
            .with_context(|| format!("parsing {}", path.display()))?;
        drop(bytes);
        score
            .include(&doc)
            .with_context(|| format!("scoring {}", path.display()))?;
    }
    let delta = if let Some(path) = baseline {
        let old = serde_json::from_slice(&fs::read(&path)?).context("reading recovery baseline")?;
        Some(compare(&old, &score)?)
    } else {
        None
    };
    fs::create_dir(&out).with_context(|| format!("creating {}", out.display()))?;
    save(&score, &out, delta.as_ref())?;
    println!(
        "{}\n{}",
        fs::read_to_string(out.join("recovery.txt"))?,
        out.display()
    );
    if fail_on_regression && let Some(d) = &delta {
        ensure!(
            d["removed_entries"] == 0
                && [
                    "removed",
                    "regressed",
                    "lost_answers",
                    "lost_bits",
                    "conflicting_bits"
                ]
                .iter()
                .all(|k| d["counts"][k] == 0),
            "recovery regressions, see {}",
            out.join("changes.json").display()
        );
    }
    Ok(())
}
