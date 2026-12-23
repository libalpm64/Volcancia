//! Export standalone compiler programs to AMD64 Windows COFF.
//! Checked and speed builds are in-process. Only the optional tuned path invokes GCC.
mod check;
mod coff;
mod speed;
use crate::lang::program::reduce::Reductions;
use crate::{
    lang::program::{Profile, Program, Tuning},
    program::Body,
    sha256,
};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::{fs, io::Write, path::Path, process::Command};

pub enum Backend<'a> {
    Checked,
    Speed {
        inputs: &'a [Vec<u64>],
    },
    Tuned {
        profile: &'a Profile,
        prefetch: bool,
    },
}

#[derive(Serialize, Debug)]
pub struct Report {
    pub backend: &'static str,
    pub symbol: String,
    pub bytes: usize,
    pub sha256: String,
    pub tuning: Option<Tuning>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reductions: Option<Reductions>,
    pub leaf_checks: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fallback: Option<String>,
}

/// Create a new object without overwriting an existing file.
pub fn export(
    program: &Program,
    body: &Body,
    backend: Backend<'_>,
    symbol: &str,
    path: &Path,
) -> Result<Report> {
    ensure!(!path.exists(), "output already exists: {}", path.display());
    let (data, report) = build(program, body, backend, symbol)?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut tmp = tempfile::NamedTempFile::new_in(parent)?;
    tmp.write_all(&data)?;
    tmp.persist_noclobber(path)?;

    Ok(report)
}

fn tuned(source: String) -> Result<Vec<u8>> {
    let dir = tempfile::tempdir()?;
    let filename = "program.cpp";
    let command = "g++";
    fs::write(dir.path().join(filename), source)?;
    let mut tool = Command::new(command);
    tool.current_dir(dir.path());
    tool.args([
        "-std=c++20",
        "-O3",
        "-msse2",
        "-fno-exceptions",
        "-fno-rtti",
        "-fno-strict-aliasing",
        "-ftree-vectorize",
        "-funroll-loops",
        "-freorder-blocks",
        "-c",
    ]);

    let out = tool
        .args([filename, "-o", "program.obj"])
        .output()
        .with_context(|| format!("launching {command}"))?;
    ensure!(
        out.status.success(),
        "{command} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let data = fs::read(dir.path().join("program.obj"))?;

    Ok(data)
}

pub fn validate_symbol(symbol: &str) -> Result<()> {
    ensure!(
        symbol.len() <= 128
            && !symbol.is_empty()
            && symbol
                .bytes()
                .enumerate()
                .all(|(i, b)| b.is_ascii_alphabetic() || b == b'_' || i > 0 && b.is_ascii_digit()),
        "invalid object symbol"
    );

    Ok(())
}

/// Build a verified object in memory for batch compilation or export.
pub fn build(
    program: &Program,
    body: &Body,
    backend: Backend<'_>,
    symbol: &str,
) -> Result<(Vec<u8>, Report)> {
    validate_symbol(symbol)?;
    body.check(program)?;
    let mut leaf = None;
    let mut fallback = None;
    let (data, tuning, kind) = match backend {
        Backend::Speed { inputs } => {
            let attempt = program.return_plan().and_then(|plan| {
                let bytes = speed::object(&plan, symbol)?;
                Ok((plan, bytes))
            });
            match attempt {
                Ok((plan, bytes)) => {
                    leaf = Some((plan, inputs));
                    (bytes, None, "volcanica-speed-x64")
                }
                Err(reason) => {
                    fallback = Some(reason.to_string());
                    (coff::checked(body, symbol)?, None, "volcanica-x64")
                }
            }
        }
        Backend::Checked => (coff::checked(body, symbol)?, None, "volcanica-x64"),
        Backend::Tuned { profile, prefetch } => {
            let (source, stats) = program.tuned_source(symbol, profile, prefetch)?;
            (tuned(source)?, Some(stats), "gcc-x64")
        }
    };
    ensure!(
        data.len() >= 60 && data[..2] == [0x64, 0x86],
        "expected an AMD64 COFF object, check the Windows toolchain"
    );
    let mut leaf_checks = 0;
    if tuning.is_none() {
        let sections = usize::from(u16::from_le_bytes([data[2], data[3]]));
        let table = data
            .get(20..20 + 40 * sections)
            .context("truncated section table")?;
        let text = table
            .as_chunks::<40>()
            .0
            .iter()
            .find(|s| &s[..8] == b".text\0\0\0")
            .context("missing text section")?;
        if let Some((plan, inputs)) = &leaf {
            leaf_checks = check::verify(
                &data,
                table.as_chunks::<40>().0,
                text,
                program,
                plan,
                inputs,
            )?;
        } else {
            let at = u32::from_le_bytes(text[20..24].try_into()?) as usize;
            ensure!(
                data.get(at..at + body.bytes.len()) == Some(body.bytes.as_slice()),
                "object text drift"
            );
        }
    }
    let report = Report {
        backend: kind,
        symbol: symbol.to_owned(),
        bytes: data.len(),
        sha256: sha256(&data),
        tuning,
        reductions: leaf.map(|(plan, _)| plan.stats),
        leaf_checks,
        fallback,
    };
    Ok((data, report))
}
