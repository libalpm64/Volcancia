use std::collections::BTreeMap;
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;

use anyhow::{Context, Result, ensure};
use clap::Args;
use serde::Serialize;
use volcanica::{
    Finding,
    cfg::{Analyzer, Origin},
    ir::{self, Location, Snapshot},
};

#[derive(Args)]
#[command(group(clap::ArgGroup::new("with_state").args(["run", "aliases"]).multiple(true)))]
pub struct Options {
    image: PathBuf,
    /// An export or hexadecimal RVA in a runtime range or inferred entry.
    #[arg(required_unless_present = "all")]
    target: Option<String>,
    /// Report lift coverage and rejection reasons for recorded and inferred entries.
    #[arg(long, conflicts_with = "target")]
    all: bool,
    /// Number of repeated entries allowed on an active call path (0 to 8).
    #[arg(long, default_value_t = 2, value_parser = clap::value_parser!(u8).range(0..=8))]
    recursion_depth: u8,
    /// Optimize a copy of the SSA. With --run, compare both executions.
    #[arg(long)]
    optimize: bool,
    /// Omit per-function optimization statistics from coverage JSON. Still run every pass.
    #[arg(long, requires_all = ["all", "optimize", "json"])]
    omit_optimization_stats: bool,
    /// Report byte ranges and alias classes for one lifted entry.
    #[arg(long, requires = "target")]
    aliases: bool,
    /// Include guarded SSA inputs, loop state and byte origins in the IR JSON.
    #[arg(long, requires = "target")]
    flow: bool,
    /// Interpret verified IR with the supplied entry state.
    #[arg(long, requires = "target")]
    run: bool,
    /// Set a full GPR, flag, imagebase, fsbase or gsbase in hex. Repeat for each input.
    #[arg(long,requires="with_state",value_parser=assignment)]
    set: Vec<(Location, u64)>,
    /// Provide immutable bytes at an address, e.g. --bytes 1000=2a000000 (hex).
    #[arg(long, requires="with_state",value_parser=span)]
    bytes: Vec<(u64, Vec<u8>)>,
    /// Map initialized, writable guest bytes, e.g. --writable 2000=01020304 (hex).
    #[arg(long, requires="with_state", value_parser=span)]
    writable: Vec<(u64, Vec<u8>)>,
    /// Reserve writable unknown bytes at a hex address, e.g. --scratch 3000=64 (decimal size).
    #[arg(long, requires="with_state", value_parser=scratch)]
    scratch: Vec<(u64, usize)>,
    /// Include the final value and known mask of every byte written.
    #[arg(long, requires = "run")]
    show_writes: bool,
    /// Maximum combined parameter, definition and terminator evaluations.
    #[arg(long, requires = "run")]
    limit: Option<u64>,
    /// Emit a structured SSA or coverage report.
    #[arg(long)]
    json: bool,
    /// Fail on any rejected, partial, inferred or flagged entry after reporting results.
    #[arg(long)]
    strict: bool,
}

pub(super) fn state(
    set: Vec<(Location, u64)>,
    bytes: Vec<(u64, Vec<u8>)>,
    writable: Vec<(u64, Vec<u8>)>,
    scratch: Vec<(u64, usize)>,
) -> Result<(BTreeMap<Location, u64>, Snapshot)> {
    let mut inputs = BTreeMap::new();
    for (loc, n) in set {
        ensure!(inputs.insert(loc, n).is_none(), "duplicate input {loc}");
    }
    let mut memory = Snapshot::default();
    for (address, bytes) in bytes {
        memory.insert(address, &bytes)?;
    }
    for (address, bytes) in writable {
        memory.insert_writable(address, &bytes)?;
    }
    for (address, size) in scratch {
        memory.scratch(address, size)?;
    }
    Ok((inputs, memory))
}

pub(super) fn assignment(text: &str) -> Result<(Location, u64), String> {
    let (name, bits) = text.split_once('=').ok_or("expected REGISTER=HEX")?;
    let loc: Location = name.parse()?;
    let n = super::address(bits)?;
    if n > loc.ty().mask() {
        return Err(format!("{loc} is a one-bit flag"));
    }
    Ok((loc, n))
}

pub(super) fn span(text: &str) -> Result<(u64, Vec<u8>), String> {
    let (address, hex) = text.split_once('=').ok_or("expected ADDRESS=HEXBYTES")?;
    if hex.is_empty() || !hex.len().is_multiple_of(2) || !hex.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err("expected pairs of hexadecimal digits".into());
    }
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect();
    Ok((super::address(address)?, bytes))
}

pub(super) fn scratch(text: &str) -> Result<(u64, usize), String> {
    let (address, size) = text.split_once('=').ok_or("expected ADDRESS=SIZE")?;
    let size = size.parse().map_err(|_| "expected decimal scratch size")?;
    Ok((super::address(address)?, size))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Rejection {
    MissingCodeBytes,
    Inspection,
    Graph,
    Lift,
    Locked,
    Optimization,
}

fn lift_at(
    a: &Analyzer<'_>,
    rva: u32,
    max_recursion_depth: usize,
    flagged: &BTreeMap<u32, &Finding>,
) -> Result<ir::Function, (Rejection, anyhow::Error)> {
    if let Some(function) = a.map().lookup(rva) {
        let start = function.range.begin_rva;
        if !function.has_file_bytes(&a.map().headers) {
            return Err((
                Rejection::MissingCodeBytes,
                anyhow::anyhow!(
                    "missing file-backed code bytes for {start:#x}..{:#x}",
                    function.range.end_rva
                ),
            ));
        }
        if let Some(f) = flagged.get(&start) {
            return Err((
                Rejection::Inspection,
                anyhow::anyhow!("inspection finding at {:#x}: {}", f.at_rva, f.reason),
            ));
        }
    }
    let graph = a.at(rva).map_err(|e| (Rejection::Graph, e))?;
    if let Some(issue) = graph.issues.first() {
        return Err((
            Rejection::Graph,
            anyhow::anyhow!("graph issue at {:#x}: {}", issue.at_rva, issue.reason),
        ));
    }
    let result = ir::lift_at_with_options(
        a,
        rva,
        ir::LiftOptions {
            max_recursion_depth,
        },
    );
    result.map_err(|e| {
        let reason = if e.is::<ir::LockedOperation>() {
            Rejection::Locked
        } else {
            Rejection::Lift
        };
        (reason, e)
    })
}

#[derive(Serialize)]
struct Row {
    rva: u32,
    origin: Origin,
    name: String,
    values: Option<usize>,
    frontiers: BTreeMap<ir::FrontierKind, usize>,
    ir_findings: BTreeMap<ir::FindingKind, usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    optimization: Option<ir::Optimization>,
    rejection: Option<Rejection>,
    partial: bool,
    error: Option<String>,
}

fn coverage(
    a: &Analyzer<'_>,
    options: &Options,
    flagged: &BTreeMap<u32, &Finding>,
    out: &mut impl Write,
) -> Result<()> {
    let map = a.map();
    let index = a.discovery()?;
    let entries = map
        .functions
        .iter()
        .map(|f| (f.range.begin_rva, Origin::Runtime))
        .chain(index.candidates.iter().map(|(&r, c)| (r, c.origin)));
    let mut rows = Vec::new();
    let mut recorded = 0;
    let mut inferred = 0;
    for (rva, origin) in entries {
        let mut row = Row {
            rva,
            origin,
            name: super::label(map, rva),
            values: None,
            frontiers: BTreeMap::new(),
            optimization: None,
            rejection: None,
            partial: false,
            ir_findings: BTreeMap::new(),
            error: None,
        };
        let result =
            lift_at(a, rva, options.recursion_depth.into(), flagged).and_then(|function| {
                row.values = Some(function.value_count());
                row.frontiers = function.frontier_counts();
                row.ir_findings = function.finding_counts();
                row.partial = function.is_partial();
                if options.optimize {
                    let (_, stats) = function
                        .optimize()
                        .map_err(|e| (Rejection::Optimization, e))?;
                    if !options.omit_optimization_stats {
                        row.optimization = Some(stats);
                    }
                }
                Ok(())
            });
        match result {
            Ok(()) if origin == Origin::Runtime => recorded += 1,
            Ok(()) => inferred += 1,
            Err((kind, e)) => {
                row.rejection = Some(kind);
                row.error = Some(format!("{e:#}"));
            }
        }
        rows.push(row);
    }
    let missing_code_bytes = rows
        .iter()
        .filter(|r| r.rejection == Some(Rejection::MissingCodeBytes))
        .count();
    let rejected = rows.len() - recorded - inferred;
    let mut frontiers = BTreeMap::new();
    let mut partial = 0;
    let mut ir_findings = BTreeMap::new();
    for row in rows.iter().filter(|r| r.rejection.is_none()) {
        partial += usize::from(row.partial);
        for (&kind, &n) in &row.ir_findings {
            *ir_findings.entry(kind).or_insert(0usize) += n;
        }
        for (&kind, &n) in &row.frontiers {
            *frontiers.entry(kind).or_insert(0usize) += n;
        }
    }
    if options.json {
        #[derive(Serialize)]
        struct Report<'a> {
            schema: &'static str,
            sha256: &'a str,
            findings: &'a [volcanica::Finding],
            lifted_recorded: usize,
            lifted_inferred: usize,
            rejected: usize,
            partial: usize,
            frontiers: BTreeMap<ir::FrontierKind, usize>,
            ir_findings: BTreeMap<ir::FindingKind, usize>,
            missing_code_bytes: usize,
            optimize: bool,
            entries: &'a [Row],
            exports: &'a BTreeMap<u32, Vec<String>>,
            discovery_rejections: &'a BTreeMap<u32, volcanica::cfg::Rejection>,
        }
        serde_json::to_writer(
            &mut *out,
            &Report {
                schema: "volcanica.ir.coverage.x64.v2",
                sha256: &map.sha256,
                findings: &map.findings,
                lifted_recorded: recorded,
                lifted_inferred: inferred,
                rejected,
                partial,
                frontiers,
                ir_findings,
                missing_code_bytes,
                optimize: options.optimize,
                entries: &rows,
                exports: &map.exports,
                discovery_rejections: &index.rejected,
            },
        )?;
        writeln!(out)?;
    } else {
        for f in &map.findings {
            writeln!(out, "! image {:#x}  {}", f.at_rva, f.reason)?;
        }
        for (&rva, r) in &index.rejected {
            writeln!(
                out,
                "! discovery {rva:#010x}  {}  {:?}  {}",
                super::label(map, rva),
                r.evidence,
                r.reason
            )?;
        }
        for r in &rows {
            write!(out, "{:#010x}  {:?}  {}  ", r.rva, r.origin, r.name)?;
            match &r.error {
                Some(error) => writeln!(out, "rejected  {error}")?,
                None => {
                    if r.partial {
                        write!(out, "partial  ")?;
                    }
                    if !r.frontiers.is_empty() {
                        write!(out, "{:?}  ", r.frontiers)?;
                    }
                    if !r.ir_findings.is_empty() {
                        write!(out, "{:?}  ", r.ir_findings)?;
                    }
                    if let Some(stats) = &r.optimization {
                        writeln!(
                            out,
                            "optimized  {} -> {} SSA values",
                            stats.values_before, stats.values_after
                        )?;
                    } else {
                        writeln!(out, "lifted  {} SSA values", r.values.unwrap())?;
                    }
                }
            }
        }
        writeln!(
            out,
            "{partial} partial entries  expanded frontiers {frontiers:?}  IR findings {ir_findings:?}"
        )?;
        writeln!(
            out,
            "{} {recorded}/{} recorded and {inferred}/{} inferred entries   {rejected} rejected   {missing_code_bytes} lack file-backed code bytes   {} seeds rejected at discovery",
            if options.optimize {
                "optimized"
            } else {
                "lifted"
            },
            map.functions.len(),
            index.candidates.len(),
            index.rejected.len()
        )?;
    }
    out.flush()?;
    ensure!(
        !options.strict
            || (rejected == 0
                && partial == 0
                && inferred == 0
                && recorded > 0
                && map.findings.is_empty()
                && index.rejected.is_empty()),
        "strict IR coverage check failed"
    );
    Ok(())
}

pub fn run(options: Options) -> Result<()> {
    let bytes = super::read_image(&options.image)?;
    let a = Analyzer::new(&bytes)?;
    let map = a.map();
    let mut out = BufWriter::new(io::stdout().lock());
    let mut flagged = BTreeMap::new();
    for item in &map.findings {
        if let Some(rva) = item.function_rva {
            flagged.entry(rva).or_insert(item);
        }
    }
    if options.all {
        return coverage(&a, &options, &flagged, &mut out);
    }
    let at = super::graph::select(map, options.target.as_deref().context("missing target")?)?;
    let (original, flags) = if options.flow && !options.optimize {
        let (f, flags) = ir::lift_at_with_flags_and_options(
            &a,
            at,
            ir::LiftOptions {
                max_recursion_depth: options.recursion_depth.into(),
            },
        )?;
        (f, Some(flags))
    } else {
        (
            lift_at(&a, at, options.recursion_depth.into(), &flagged).map_err(|(_, e)| e)?,
            None,
        )
    };
    let optimized = options.optimize.then(|| original.optimize()).transpose()?;
    let (f, optimization) = match &optimized {
        Some((candidate, stats)) => (candidate, Some(stats)),
        None => (&original, None),
    };
    let start = f.range.begin_rva;
    let name = super::label(map, start);
    let findings = map
        .findings
        .iter()
        .filter(|i| i.function_rva.is_none() || i.function_rva == Some(start))
        .collect::<Vec<_>>();
    let (inputs, memory) = state(
        options.set,
        options.bytes,
        options.writable,
        options.scratch,
    )?;
    let limit = options.limit.unwrap_or(100_000);
    let aliases = options
        .aliases
        .then(|| f.alias_report(&inputs, &memory))
        .transpose()?;
    let (execution, differential) = if !options.run {
        (None, None)
    } else if options.optimize {
        let (result, check) = original.run_checked(f, &inputs, &memory, limit)?;
        (Some(result), Some(check))
    } else {
        (Some(f.run_with_memory(&inputs, &memory, limit)?), None)
    };
    if options.json || options.flow {
        #[derive(Serialize)]
        struct Report<'a> {
            schema: &'static str,
            sha256: &'a str,
            name: String,
            #[serde(skip_serializing_if = "Option::is_none")]
            flow: Option<ir::flow::Analysis>,
            #[serde(skip_serializing_if = "Option::is_none")]
            flags: Option<ir::FlagFlow>,
            findings: &'a [&'a Finding],
            function: &'a ir::Function,
            #[serde(skip_serializing_if = "Option::is_none")]
            aliases: Option<ir::AliasReport>,
            frontiers: BTreeMap<ir::FrontierKind, usize>,
            ir_findings: BTreeMap<ir::FindingKind, usize>,
            partial: bool,
            inputs: BTreeMap<Location, u64>,
            execution: Option<&'a ir::Execution>,
            #[serde(skip_serializing_if = "Option::is_none")]
            written: Option<&'a BTreeMap<u64, ir::Bits>>,
            #[serde(skip_serializing_if = "Option::is_none")]
            optimization: Option<&'a ir::Optimization>,
            #[serde(skip_serializing_if = "Option::is_none")]
            differential: Option<ir::Differential>,
        }
        serde_json::to_writer(
            &mut out,
            &Report {
                schema: "volcanica.ir.x64.v2",
                sha256: &map.sha256,
                name,
                findings: &findings,
                function: f,
                flags,
                flow: options.flow.then(|| f.flow()).transpose()?,
                aliases,
                frontiers: original.frontier_counts(),
                ir_findings: original.finding_counts(),
                partial: original.is_partial(),
                optimization,
                differential,
                inputs,
                execution: execution.as_ref(),
                written: execution
                    .as_ref()
                    .filter(|_| options.show_writes)
                    .map(|e| &e.written),
            },
        )?;
        writeln!(out)?;
    } else {
        for i in &findings {
            writeln!(out, "! image {:#x}  {}", i.at_rva, i.reason)?;
        }
        writeln!(
            out,
            "{name}  {start:#x}  {:?}  blocks {}   SSA values {}",
            f.origin,
            f.blocks.len(),
            f.value_count()
        )?;
        if let Some(stats) = optimization {
            writeln!(
                out,
                "optimized in {} rounds   SSA values {} -> {}   blocks {} -> {}",
                stats.rounds,
                stats.values_before,
                stats.values_after,
                stats.blocks_before,
                stats.blocks_after
            )?;
            writeln!(
                out,
                "  folded {} expressions, {} parameters, {} branches   forwarded {} uses ({} from stores)   {} cross-block loads   removed {} dead definitions, {} dead parameters",
                stats.folded_constants,
                stats.constant_parameters,
                stats.folded_branches,
                stats.forwarded_uses,
                stats.forwarded_load_uses,
                stats.cross_block_loads,
                stats.dead_definitions,
                stats.dead_parameters
            )?;
        }
        if let Some(aliases) = aliases {
            writeln!(out, "alias ranges {aliases:#?}")?;
        }
        if let Some(check) = differential {
            writeln!(
                out,
                "matched {} state, path and memory effects for this input   steps {} -> {}",
                if execution.as_ref().is_some_and(|e| e.frontier.is_some()) {
                    "frontier"
                } else if execution.as_ref().is_some_and(|e| e.finding.is_some()) {
                    "finding"
                } else {
                    "return"
                },
                check.original_steps,
                check.optimized_steps
            )?;
        }
        if let Some(e) = execution {
            if let Some(stop) = &e.frontier {
                write!(
                    out,
                    "frontier {:?} at {:#x}  {:?} {:?} (unverified)  callee stack {:#x?}",
                    stop.kind, stop.site_rva, stop.transfer, stop.target, e.callee_stack
                )?;
            } else if let Some(stop) = &e.finding {
                write!(
                    out,
                    "finding {:?} at {:#x} ({})  {}  callee stack {:#x?}",
                    stop.kind,
                    stop.site_rva,
                    stop.mnemonic,
                    stop.kind.description(),
                    e.callee_stack
                )?;
            } else if let Some(ret) = e.return_rva {
                write!(out, "return at {ret:#x}")?;
            }
            writeln!(
                out,
                "   blocks executed {}   steps {}",
                e.blocks_executed, e.steps
            )?;
            write!(
                out,
                "  loads {}   stores {}   bytes written {}   block visits",
                e.loads,
                e.stores,
                e.written.len()
            )?;
            for (at, count) in e.visits {
                write!(out, "  {at:#x} x{count}")?;
            }
            writeln!(out)?;
            for (at, count) in e.calls {
                writeln!(out, "  call at {at:#x} x{count}")?;
            }
            for (loc, bits) in e.outputs {
                write!(out, "  {loc} = ")?;
                match bits.concrete(loc.ty()) {
                    Some(n) => writeln!(out, "{n:#x}")?,
                    None if bits.known == 0 => writeln!(out, "unknown")?,
                    None => writeln!(out, "{:#x}  (known mask {:#x})", bits.value, bits.known)?,
                }
            }
            if options.show_writes {
                for (address, bits) in e.written {
                    writeln!(
                        out,
                        "  [{address:#x}] = {:#04x}  (known mask {:#04x})",
                        bits.value, bits.known
                    )?;
                }
            }
        } else {
            write!(out, "{f}")?;
        }
    }
    out.flush()?;
    ensure!(
        !options.strict
            || (findings.is_empty() && f.origin == Origin::Runtime && !original.is_partial()),
        "strict IR check requires a complete recorded entry without findings"
    );
    Ok(())
}
