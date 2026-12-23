use super::recovery;
use anyhow::{Context, Result, ensure};
use clap::Args;
use std::fs;
use std::path::PathBuf;
use volcanica::cfg::Analyzer;

#[derive(Args)]
pub(super) struct Options {
    image: PathBuf,
    /// New directory for survey, behavior and recovery reports.
    #[arg(long)]
    out: PathBuf,
    /// Optional expected image SHA-256.
    #[arg(long)]
    sha256: Option<String>,
    /// Concurrent static analysis jobs (1 through 8).
    #[arg(long, default_value_t = 2)]
    jobs: usize,
}

pub(super) fn run(options: Options) -> Result<()> {
    let Options {
        image,
        out,
        sha256,
        jobs,
    } = options;
    ensure!(!out.try_exists()?, "survey output directory already exists");
    let bytes = super::read_checked_image(&image, sha256.as_deref())?;
    let analyzer = Analyzer::new(&bytes)?;
    let report = volcanica::ir::investigation::survey::survey(&analyzer, jobs)?;
    let mut score = volcanica::ir::investigation::survey::recovery::Scorecard::new();
    score.include(&report.json)?;
    fs::create_dir(&out).with_context(|| format!("creating {}", out.display()))?;
    fs::write(
        out.join("survey.json"),
        serde_json::to_vec_pretty(&report.json)?,
    )?;
    fs::write(out.join("survey.txt"), report.text)?;
    let brief = serde_json::json!({
        "schema":"volcanica.survey.behavior.x64.v1",
        "sha256":report.json["sha256"],
        "scope":report.json["scope"],
        "summary":report.json["summary"],
        "evidence_document":"survey.json",
        "behavior":report.json["behavior"],
        "caller_predicates":report.json["caller_predicates"]
    });
    fs::write(
        out.join("behavior.json"),
        serde_json::to_vec_pretty(&brief)?,
    )?;
    recovery::save(&score, &out, None)?;
    println!("{}\n{}", report.json["summary"], out.display());
    Ok(())
}
