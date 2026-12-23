use std::path::Path;

use anyhow::{Context, Result, ensure};
use clap::{Parser, Subcommand};
use volcanica::ImageMap;

mod backend_contract;
mod build;
mod compile;
mod eval;
mod graph;
mod inspect;
mod investigate_cli;
mod lift_cli;
mod pass;
mod query;
mod recovery;
mod stack;
mod structural;
mod survey;

fn read_image(path: &Path) -> Result<Vec<u8>> {
    std::fs::read(path).with_context(|| format!("reading {}", path.display()))
}

fn read_checked_image(path: &Path, expected: Option<&str>) -> Result<Vec<u8>> {
    let bytes = read_image(path)?;
    if let Some(expected) = expected {
        ensure!(
            expected.eq_ignore_ascii_case(&volcanica::sha256(&bytes)),
            "image SHA-256 mismatch"
        );
    }
    Ok(bytes)
}

#[derive(Parser)]
#[command(version, about)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Lift x64 code to typed SSA, optimize it and check results offline.
    Ir(lift_cli::Options),
    /// Compile an analysis script and query a lifted function offline.
    Query(query::Options),
    /// Prove custom rules, optimize a copy of lifted SSA and optionally compare two IR runs.
    Pass(pass::Options),
    /// Evaluate a standalone formula with optional symbolic input values.
    Eval(eval::Options),
    /// Compile a scalar formula to an offline x64 listing and verify its return.
    Compile(compile::Options),
    /// Build standalone program files in parallel and reuse verified objects.
    Build(build::Options),
    /// Explain a register or write offline, optionally with saved checkout evidence.
    Investigate(investigate_cli::Options),
    /// Measure behavioral recovery in one or more saved survey.json files.
    Recovery(recovery::Options),
    /// Survey all recorded and inferred entries and their callers offline.
    Survey(survey::Options),
    /// Build machine IR and check fixed-layout relocation offline.
    Structural(structural::Options),
    /// Report static SSA register pressure and call clobbers as JSON.
    BackendContract(backend_contract::Options),
    /// Inspect x64 control flow, inferred entries and exception metadata.
    Cfg(graph::Options),
    /// Summarize an x64 PE without loading or executing it.
    Inspect(inspect::Options),
    /// Resolve an ordered list of captured PCs for one module. Numbers are hexadecimal.
    Stack(stack::Options),
}

fn address(text: &str) -> Result<u64, String> {
    let digits = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .unwrap_or(text);
    u64::from_str_radix(digits, 16)
        .map_err(|_| format!("expected a hexadecimal address, got {text:?}"))
}

fn label(map: &ImageMap, start: u32) -> String {
    if map.names(start).is_empty() {
        format!("sub_{start:08x}")
    } else {
        map.names(start).join(" | ").escape_default().to_string()
    }
}

fn main() -> Result<()> {
    match Cli::parse().command {
        Command::Ir(options) => lift_cli::run(options),
        Command::Query(options) => query::run(options),
        Command::Pass(options) => pass::run(options),
        Command::Eval(options) => eval::run(options),
        Command::Compile(options) => compile::run(options),
        Command::Build(options) => build::run(options),
        Command::Investigate(options) => investigate_cli::run(options),
        Command::Recovery(options) => recovery::run(options),
        Command::Survey(options) => survey::run(options),
        Command::Structural(options) => structural::run(options),
        Command::BackendContract(options) => backend_contract::run(options),
        Command::Cfg(options) => graph::run(options),
        Command::Inspect(options) => inspect::run(options),
        Command::Stack(options) => stack::run(options),
    }
}
