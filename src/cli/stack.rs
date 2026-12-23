use super::{address, graph, label};
use anyhow::{Context, Result, ensure};
use clap::Args;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader};
use std::path::PathBuf;
use volcanica::{
    Function, ImageMap,
    cfg::{Analyzer, Candidate},
    unwind::Operation,
    x64,
};

#[derive(Args)]
pub(super) struct Options {
    /// Path to an x64 PE, or to a JSON map with --sidecar.
    image: PathBuf,
    /// Read a captured identity map instead of a PE.
    #[arg(long)]
    sidecar: bool,
    /// Actual module base for absolute PCs. Without this, supply RVAs.
    #[arg(long, value_parser = address, default_value = "0")]
    base: u64,
    /// Treat all inputs as saved return addresses. Attribute the preceding byte.
    #[arg(long)]
    returns: bool,
    /// Show unwind data and prologues. A PE adds handler scopes and call checks for --returns.
    #[arg(long)]
    details: bool,
    /// Group equal call paths by function. Each nonempty input line is one sample.
    #[arg(long, requires = "input", conflicts_with = "details")]
    summary: bool,
    /// Read whitespace-separated addresses from a text file.
    #[arg(long, conflicts_with = "addresses")]
    input: Option<PathBuf>,
    #[arg(required_unless_present = "input", value_parser = address)]
    addresses: Vec<u64>,
}

pub(super) fn run(options: Options) -> Result<()> {
    let Options {
        image,
        sidecar,
        base,
        returns,
        details,
        summary,
        input,
        mut addresses,
    } = options;
    let bytes = super::read_image(&image)?;
    let analyzer = (!sidecar).then(|| Analyzer::new(&bytes)).transpose()?;
    let saved;
    let map = if let Some(image) = &analyzer {
        image.map()
    } else {
        saved = ImageMap::from_json(&bytes)?;
        &saved
    };
    if let Some(path) = input {
        if summary {
            return summarize_stacks(
                map,
                analyzer.as_ref(),
                BufReader::new(File::open(path)?),
                base,
                returns,
            );
        }
        for token in fs::read_to_string(path)?.split_whitespace() {
            addresses.push(address(token).map_err(anyhow::Error::msg)?);
        }
    }
    ensure!(!addresses.is_empty(), "no stack addresses supplied");
    stack(map, analyzer.as_ref(), &addresses, base, returns, details)?;
    Ok(())
}

fn print_details(f: &Function, show_local_links: bool) {
    let Some(u) = &f.unwind else { return };
    println!(
        "      unwind v{} RVA {:#x}   prologue {} bytes   static stack change {} bytes",
        u.version, f.range.unwind_rva, u.prologue_size, u.stack_bytes
    );
    for epilogue in &u.epilogues {
        println!(
            "      epilogue RVA {:#x}   encoded span {} bytes",
            epilogue.begin_rva, epilogue.size
        );
    }
    if let Some(reg) = u.frame_register {
        println!(
            "      frame {} = rsp + {:#x}",
            x64::register_name(reg).unwrap_or("?"),
            u.frame_offset
        );
    }
    if show_local_links && let Some(handler) = u.handler_rva {
        println!(
            "      handler {handler:#x}   exception={} termination={}",
            u.exception_handler, u.termination_handler
        );
    }
    if show_local_links && let Some(parent) = u.chain {
        println!(
            "      chains to {:#x}..{:#x} (stack change above is local)",
            parent.begin_rva, parent.end_rva
        );
    }
    let mut at = f.range.begin_rva;
    for instruction in &f.instructions {
        println!("      {at:#010x}  {}", instruction.text.escape_default());
        at += u32::from(instruction.len);
    }
    for code in &u.codes {
        let gpr = |num| x64::register_name(num).unwrap_or("?");
        let op = match code.op {
            Operation::Push { register } => format!("push {}", gpr(register)),
            Operation::Allocate { bytes } => format!("allocate {bytes} bytes"),
            Operation::SetFrame => "set frame pointer".to_owned(),
            Operation::Save { register, offset } => {
                format!("save {} at frame +{offset:#x}", gpr(register))
            }
            Operation::SaveXmm { register, offset } => {
                format!("save xmm{register} at frame +{offset:#x}")
            }
            Operation::MachineFrame { error_code } => {
                format!("machine frame, error code={error_code}")
            }
        };
        println!("      unwind +{:#04x}  {op}", code.end_offset);
    }
}

fn attributed_rva(map: &ImageMap, pc: u64, base: u64, returns: bool) -> Option<u32> {
    map.to_rva(pc.checked_sub(u64::from(returns))?, base)
}

#[derive(PartialOrd, Ord, PartialEq, Eq)]
enum Frame {
    Range(u32),
    Inferred(u32),
    Unresolved(u64),
}

// Return-PC attribution requires a caller. Accepted leaves and thunks contain no calls.
fn inferred_pc<'a>(
    analyzer: Option<&'a Analyzer<'_>>,
    rva: u32,
    returns: bool,
) -> Result<Option<&'a Candidate>> {
    if !returns
        && let Some(image) = analyzer
        && image
            .map()
            .headers
            .section(rva)
            .is_some_and(|s| s.executable)
    {
        return Ok(image.discovery()?.lookup(rva));
    }
    Ok(None)
}

fn summarize_stacks(
    map: &ImageMap,
    analyzer: Option<&Analyzer<'_>>,
    reader: impl BufRead,
    base: u64,
    returns: bool,
) -> Result<()> {
    let mut counts = BTreeMap::new();
    let mut total = 0usize;
    let mut unresolved = 0usize;
    let mut inferred = 0usize;
    for (i, line) in reader.lines().enumerate() {
        let mut frames = Vec::new();
        for token in line?.split_whitespace() {
            let pc = address(token)
                .map_err(anyhow::Error::msg)
                .with_context(|| format!("sample line {}", i + 1))?;
            if let Some(rva) = attributed_rva(map, pc, base, returns) {
                if let Some(f) = map.lookup(rva) {
                    frames.push(Frame::Range(f.range.begin_rva));
                    continue;
                }
                if let Some(c) = inferred_pc(analyzer, rva, returns)? {
                    frames.push(Frame::Inferred(c.range.begin_rva));
                    inferred += 1;
                    continue;
                }
            }
            frames.push(Frame::Unresolved(pc));
            unresolved += 1;
        }
        if !frames.is_empty() {
            *counts.entry(frames).or_insert(0usize) += 1;
            total += 1;
        }
    }
    ensure!(total > 0, "no stack samples supplied");
    let mut paths: Vec<_> = counts.into_iter().collect();
    paths.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    println!(
        "{total} samples   {} paths   {unresolved} unresolved frames   {inferred} inferred frames   {} image findings",
        paths.len(),
        map.findings.len()
    );
    for (frames, n) in paths {
        let labels: Vec<_> = frames
            .into_iter()
            .map(|frame| match frame {
                Frame::Range(rva) => label(map, rva),
                Frame::Inferred(rva) => format!("{} [inferred]", label(map, rva)),
                Frame::Unresolved(pc) => format!("?{pc:#x}"),
            })
            .collect();
        println!(
            "{n:>8}  {:5.1}%  {}",
            100.0 * n as f64 / total as f64,
            labels.join(" -> ")
        );
    }
    Ok(())
}

fn stack(
    map: &ImageMap,
    analyzer: Option<&Analyzer<'_>>,
    addresses: &[u64],
    base: u64,
    returns: bool,
    details: bool,
) -> Result<()> {
    for (index, &pc) in addresses.iter().enumerate() {
        print!("#{index:02}  {pc:#x}  ");
        let Some(rva) = attributed_rva(map, pc, base, returns) else {
            println!("outside image");
            continue;
        };
        print!("RVA {rva:#010x}  ");
        let Some(f) = map.lookup(rva) else {
            if let Some(c) = inferred_pc(analyzer, rva, returns)? {
                let start = c.range.begin_rva;
                println!(
                    "{}+{:#x}  [inferred {:?}]  no recorded unwind",
                    label(map, start),
                    rva - start,
                    c.origin
                );
                if details {
                    println!("      entry {start:#x} from {:?}", c.evidence);
                }
                continue;
            }
            if !map.names(rva).is_empty() {
                print!("{}  ", map.names(rva).join(" | ").escape_default());
            }
            println!(
                "{}",
                match map.headers.section(rva) {
                    Some(s) if s.executable => "no runtime function (possible leaf or padding)",
                    Some(_) => "non-executable section",
                    None => "headers or unmapped space",
                }
            );
            continue;
        };
        let start = f.range.begin_rva;
        println!(
            "{}+{:#x}  [{start:#x}, {:#x})",
            label(map, f.original_rva),
            rva - start,
            f.range.end_rva
        );
        for finding in map
            .findings
            .iter()
            .filter(|item| item.function_rva == Some(start))
        {
            println!("      ! {}", finding.reason.escape_default());
        }
        if details {
            let mut show_local_links = true;
            if let Some(analyzer) = analyzer
                && (returns
                    || f.unwind
                        .as_ref()
                        .is_some_and(|u| u.handler_rva.is_some() || u.chain.is_some()))
            {
                let cfg = analyzer.at(start)?;
                if returns {
                    match cfg.call_ending_at(rva + 1) {
                        Some(edge) => println!(
                            "      call at {:#x} -> {}",
                            edge.from_rva,
                            graph::destination(analyzer, edge)
                        ),
                        None => println!("      ! no reached call ends at this return address"),
                    }
                }
                for issue in &cfg.issues {
                    println!("      ! {:#x}  {}", issue.at_rva, issue.reason);
                }
                show_local_links = cfg.exception.is_none();
                graph::print_exception(&mut io::stdout().lock(), analyzer, &cfg, Some(rva))?;
            }
            print_details(f, show_local_links);
        }
    }
    Ok(())
}
