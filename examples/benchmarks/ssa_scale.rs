//! Offline binary-only SSA compilation survey on a fixed structural inventory.
use anyhow::{Result, ensure};
use clap::Parser;
use std::{
    fs,
    io::{self, Write},
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
    thread,
};
use volcanica::{
    cfg::Analyzer,
    codegen::framed::{CompiledRange, RangeCompiler},
    sha256,
};

#[derive(Parser)]
struct Args {
    image: PathBuf,
    #[arg(long)]
    sha256: String,
    #[arg(long)]
    large: bool,
    #[arg(long, default_value_t = 8)]
    jobs: usize,
    /// Also survey structural relocation on this same inventory and placement.
    #[arg(long, conflicts_with_all=["skip", "fixed_regions"])]
    structural_ledger: Option<PathBuf>,
    /// Separate identity-at-source results for rejected return-PC observers.
    #[arg(long, requires = "blockers", conflicts_with = "fixed_regions")]
    stable_ledger: Option<PathBuf>,
    /// Separate, source-only diagnostic coverage. Never changes the survey score.
    #[arg(long, requires = "blockers", conflicts_with = "fixed_regions")]
    diagnostic_ledger: Option<PathBuf>,
    /// Source-pinned cleanup handlers, independent of the return-PC ledger.
    #[arg(long, requires = "blockers", conflicts_with = "fixed_regions")]
    handler_ledger: Option<PathBuf>,
    /// Source-pinned block results for whole-range failures, in a separate JSONL file.
    #[arg(long,requires="blockers")]
    partial_ledger: Option<PathBuf>,
    /// Verify source-pinned whole compositions separately from movable code.
    #[arg(long, requires = "blockers", conflicts_with = "fixed_regions")]
    composition_ledger: Option<PathBuf>,
    /// Append failed stage diagnostics to each SSA row for corpus analysis.
    #[arg(long, conflicts_with = "fixed_regions")]
    blockers: bool,
    /// Optional newline-separated decimal entry RVAs previously completed.
    #[arg(long)]
    skip: Option<PathBuf>,
    /// Record separately emitted fragments with unproved incoming bytes.
    #[arg(long)]
    obligations: Option<PathBuf>,
    /// Record jump tables where no runtime index bound was established.
    #[arg(long)]
    dispatches: Option<PathBuf>,
    /// JSONL selection path, rejected alternatives and input proof per entry.
    #[arg(long)]
    diagnostics: Option<PathBuf>,
    /// Per-blocked-range stage trace and independent instruction probes (JSONL).
    #[arg(long, conflicts_with = "fixed_regions")]
    failures: Option<PathBuf>,
    /// JSONL of indirect Win64 argument setup and receiver/table evidence.
    #[arg(long, conflicts_with = "fixed_regions")]
    interfaces: Option<PathBuf>,
    /// Audit a previous region emission at its original survey placement.
    #[arg(long,conflicts_with_all=["dispatches","obligations"])]
    fixed_regions: bool,
}

fn main() -> Result<()> {
    let args = Args::parse();
    ensure!((1..=32).contains(&args.jobs), "invalid worker count");
    let data = fs::read(args.image)?;
    ensure!(sha256(&data) == args.sha256, "input digest mismatch");
    let a = if args.large {
        Analyzer::large_survey(&data)?
    } else {
        Analyzer::new(&data)?
    };
    let mut entries: Vec<_> = a
        .map()
        .functions
        .iter()
        .map(|f| (f.range.begin_rva, f.range.end_rva))
        .chain(
            a.discovery()?
                .candidates
                .values()
                .map(|f| (f.range.begin_rva, f.range.end_rva)),
        )
        .collect();
    if let Some(path) = args.skip {
        let seen = fs::read_to_string(path)?
            .lines()
            .map(str::parse::<u32>)
            .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
        entries.retain(|(r, _)| !seen.contains(r));
    }
    eprintln!("{} pending, building caller index", entries.len());
    let index = RangeCompiler::new(&a)?;
    eprintln!("caller index ready");
    let obligations = args
        .obligations
        .map(fs::File::create)
        .transpose()?
        .map(std::sync::Mutex::new);
    let dispatches = args
        .dispatches
        .map(fs::File::create)
        .transpose()?
        .map(std::sync::Mutex::new);
    let partial=args.partial_ledger.map(fs::File::create).transpose()?.map(std::sync::Mutex::new);
    let failures = args
        .failures
        .map(fs::File::create)
        .transpose()?
        .map(std::sync::Mutex::new);
    let interfaces = args
        .interfaces
        .map(fs::File::create)
        .transpose()?
        .map(std::sync::Mutex::new);
    let diagnostics = args
        .diagnostics
        .map(fs::File::create)
        .transpose()?
        .map(std::sync::Mutex::new);
    let placement = a.map().headers.image_size.checked_next_multiple_of(65536);
    let structural = args
        .structural_ledger
        .map(fs::File::create)
        .transpose()?
        .map(std::sync::Mutex::new);
    let composition = if let Some(path) = args.composition_ledger {
        Some((index.stable_placement(&data, a.map().headers.preferred_base)?,
              std::sync::Mutex::new(fs::File::create(path)?)))
    } else { None };
    let diagnostic = if let Some(file) = args.diagnostic_ledger {
        Some((
            index.stable_placement(&data, a.map().headers.preferred_base)?,
            std::sync::Mutex::new(fs::File::create(file)?),
        ))
    } else {
        None
    };
    let stable = if let Some(file) = args.stable_ledger {
        Some((
            index.stable_placement(&data, a.map().headers.preferred_base)?,
            std::sync::Mutex::new(fs::File::create(file)?),
        ))
    } else {
        None
    };
    let handlers = if let Some(file) = args.handler_ledger {
        Some((
            index.stable_placement(&data, a.map().headers.preferred_base)?,
            std::sync::Mutex::new(fs::File::create(file)?),
        ))
    } else {
        None
    };
    let next = AtomicUsize::new(0);
    thread::scope(|scope| -> Result<()> {
        let mut workers = vec![];
        for _ in 0..args.jobs {
            workers.push(thread::Builder::new().stack_size(32 << 20).spawn_scoped(
                scope,
                || -> Result<()> {
                    let mut output = Vec::with_capacity(65536);
                    let mut relocated = Vec::with_capacity(65536);
                    loop {
                        let n = next.fetch_add(1, Ordering::Relaxed);
                        let Some(&(at, end)) = entries.get(n) else {
                            break;
                        };
                        if let Some(file)=&interfaces {
                            let result=a.at(at).and_then(|g|volcanica::codegen::framed::interfaces::recover(&g));
                            let (calls,error)=match result{
                                Ok(calls)=>(calls,None),
                                Err(e)=>(Vec::new(),Some(e.to_string())),
                            };
                            let row=serde_json::json!({"schema":"volcanica.interfaces.x64.v1","entry":at,"calls":calls,"error":error});
                            writeln!(file.lock().expect("interface ledger poisoned"),"{row}")?;
                        }
                        if let Some(file) = &structural {
                            let dest = placement
                                .and_then(|base| base.checked_add(at))
                                .ok_or_else(|| anyhow::anyhow!("placement overflow"))?;
                            let image = index.structural_image();
                            let result = image.lift(at).and_then(|ir| ir.relocate(dest));
                            let hash = result.as_ref().ok().map(|f| sha256(&f.bytes));
                            let error = result.err().map(|e| e.to_string());
                            serde_json::to_writer(&mut relocated, &(at, end, hash, error))?;
                            relocated.push(b'\n');
                            if relocated.len() >= 65536 {
                                file.lock()
                                    .expect("structural ledger poisoned")
                                    .write_all(&relocated)?;
                                relocated.clear();
                            }
                        }
                        let mut rejected = Vec::new();
                        let result = if args.fixed_regions {
                            let destination = placement
                                .and_then(|base| base.checked_add(at))
                                .ok_or_else(|| anyhow::anyhow!("placement overflow"))?;
                            index.compile_regions(at, destination)
                        } else if args.blockers || diagnostics.is_some() || failures.is_some() {
                            index.compile_traced(at, |stage, err| {
                                if let Some(open) = err
                                    .downcast_ref::<volcanica::codegen::framed::PendingFixedTails>()
                                    && let Ok(contract) = serde_json::to_string(open)
                                {
                                    rejected.push(("pending tails", contract));
                                }
                                rejected.push((stage, format!("{err:#}")))
                            })
                        } else {
                            index.compile(at)
                        };
                        if let Some((placement, ledger)) = &handlers
                            && result.is_err()
                            && let Some(h) = a
                                .map()
                                .lookup(at)
                                .and_then(|f| f.unwind.as_ref())
                                .and_then(|u| u.handler_rva)
                        {
                            let (digest, n, why) = match placement.compile_handler(at) {
                                Ok((bytes, n)) => {
                                    ensure!(
                                        n > 0 && bytes == a.code_bytes(at, end)?,
                                        "invalid EH source emission"
                                    );
                                    (Some(sha256(&bytes)), n, None)
                                }
                                Err(e) => (None, 0, Some(format!("{e:#}"))),
                            };
                            writeln!(
                                ledger.lock().expect("handler ledger poisoned"),
                                "{}",
                                serde_json::to_string(&(at, end, digest, h, n, why))?
                            )?;
                        }
                        if let Some((placement, ledger)) = &diagnostic
                            && result.is_err()
                            && rejected.iter().any(|(_, err)| err.contains("protected return address"))
                        {
                            let (digest, read, encoded, why) = match placement.compile_diagnostic(at) {
                                Ok(body) => {
                                    ensure!(
                                        body.bytes() == a.code_bytes(at, end)?
                                            && body.instruction_count() > 0,
                                        "invalid diagnostic source emission"
                                    );
                                    (
                                        Some(sha256(body.bytes())),
                                        Some(body.return_read()),
                                        body.instruction_count(),
                                        None,
                                    )
                                }
                                Err(e) => (None, None, 0, Some(format!("{e:#}"))),
                            };
                            writeln!(
                                ledger.lock().expect("diagnostic ledger poisoned"),
                                "{}",
                                serde_json::to_string(&(at, end, digest, read, encoded, why))?
                            )?;
                        }
                        // Keep the ordinary result intact even on stable success.
                        if let Some((placement, ledger)) = &stable
                            && result.is_err()
                            && rejected
                                .iter()
                                .any(|(_, err)| err.starts_with("protected return address"))
                        {
                            let (digest, read, encoded, why) = match placement.compile(at) {
                                Ok(body) => {
                                    ensure!(
                                        body.entry() == at
                                            && body.bytes() == a.code_bytes(at, end)?
                                            && body.instruction_count() > 0,
                                        "invalid source emission"
                                    );
                                    (
                                        Some(sha256(body.bytes())),
                                        Some(body.return_read()),
                                        body.instruction_count(),
                                        None,
                                    )
                                }
                                Err(e) => (None, None, 0, Some(format!("{e:#}"))),
                            };
                            writeln!(
                                ledger.lock().expect("source ledger poisoned"),
                                "{}",
                                serde_json::to_string(&(at, end, digest, read, encoded, why))?
                            )?;
                        }
                        if let (Some(file), Err(error)) = (&failures, &result) {
                            let record = failure_record(&a, at, end, &rejected, error);
                            writeln!(file.lock().expect("failure ledger poisoned"), "{record}")?;
                        }
                        if let Some(file) = &diagnostics {
                            let (path, contract) = match &result {
                                Ok(CompiledRange::Joined(_)) => ("joined", None),
                                Ok(CompiledRange::Independent(_, c)) => ("compact", c.as_ref()),
                                Ok(CompiledRange::Fixed(b)) => ("fixed", b.input_contract.as_ref()),
                                Ok(CompiledRange::Exception(b)) => {
                                    ("exception", b.input_contract.as_ref())
                                }
                                Ok(CompiledRange::Regions(b)) => {
                                    ("regions", b.input_contract.as_ref())
                                }
                                Err(e) => {
                                    rejected.push(("final", format!("{e:#}")));
                                    ("blocked", None)
                                }
                            };
                            writeln!(
                                file.lock().expect("diagnostic ledger poisoned"),
                                "{}",
                                serde_json::to_string(&(at, path, &rejected, contract))?
                            )?;
                        }
                        let (digest, len, conditional, reason) = match result {
                            Ok(CompiledRange::Joined(b)) => {
                                let bytes = b.member(at, end)?;
                                ensure!(!bytes.is_empty(), "empty joined member");
                                (Some(sha256(bytes)), bytes.len(), false, None)
                            }
                            Ok(CompiledRange::Independent(b, contract)) => {
                                if let Some(file) = &dispatches {
                                    let sites: Vec<_> =
                                        b.tails.iter().flat_map(|t| &t.open_dispatches).collect();
                                    if !sites.is_empty() {
                                        writeln!(
                                            file.lock().expect("dispatch ledger poisoned"),
                                            "{}",
                                            serde_json::to_string(&(at, sites))?
                                        )?;
                                    }
                                }
                                ensure!(
                                    contract.as_ref().and_then(|c| c.blocker).is_none()
                                        && b.fragment.entry_rva == at
                                        && !b.fragment.bytes.is_empty(),
                                    "invalid fragment {at:#x}"
                                );
                                (
                                    Some(sha256(&b.fragment.bytes)),
                                    b.fragment.bytes.len(),
                                    b.memory_equivalence.is_some(),
                                    None,
                                )
                            }
                            Ok(CompiledRange::Fixed(e)) => (
                                Some(sha256(&e.fragment.bytes)),
                                e.fragment.bytes.len(),
                                !e.paired_reads.is_empty() || !e.paired_call_reads.is_empty(),
                                None,
                            ),
                            Ok(CompiledRange::Regions(e)) => (
                                Some(sha256(&e.fragment.bytes)),
                                e.fragment.bytes.len(),
                                false,
                                None,
                            ),
                            Ok(CompiledRange::Exception(e)) => (
                                Some(sha256(&e.fragment.bytes)),
                                e.fragment.bytes.len(),
                                false,
                                None,
                            ),
                            Err(e) => {
                                let reason = e.to_string();
                                if let Some((place,file))=&composition {
                                    let row=match place.compose(at) {
                                        Ok(body)=>{
                                            ensure!(body.bytes()==a.code_bytes(at,end)?,"composition inventory mismatch");
                                            serde_json::json!({"schema":"volcanica.composition.x64.v1","entry":at,"end":end,"source_pinned":true,"sha256":sha256(body.bytes()),"blocks":body.ssa().blocks.len(),"instructions":body.instruction_count(),"calls":body.call_count()})
                                        }
                                        Err(err)=>serde_json::json!({"schema":"volcanica.composition.x64.v1","entry":at,"end":end,"error":err.to_string()}),
                                    };
                                    writeln!(file.lock().expect("composition ledger poisoned"),"{row}")?;
                                }
                                if let Some(file)=&partial{
                                    let row=match index.compile_partial(at){
                                        Ok(body)=>serde_json::json!({"schema":"volcanica.partial.x64.v1","entry":at,"end":end,"source_pinned":true,"body":body}),
                                        Err(err)=>serde_json::json!({"schema":"volcanica.partial.x64.v1","entry":at,"end":end,"error":err.to_string()}),
                                    };
                                    writeln!(file.lock().expect("partial ledger poisoned"),"{row}")?;
                                }
                                if let Some(file) = &obligations
                                    && matches!(
                                        reason.as_str(),
                                        "no independent direct caller"
                                            | "memory equivalence: no independent direct caller"
                                    )
                                    && let Ok((b, c)) = index.compile_unbound(at)
                                {
                                    ensure!(
                                        b.fragment.entry_rva == at && !b.fragment.bytes.is_empty(),
                                        "empty unbound fragment"
                                    );
                                    let row = serde_json::to_string(&(
                                        at,
                                        end,
                                        sha256(&b.fragment.bytes),
                                        b.fragment.bytes.len(),
                                        b.memory_equivalence.is_some(),
                                        c,
                                    ))?;
                                    writeln!(file.lock().expect("input ledger poisoned"), "{row}")?;
                                }
                                (None, 0, false, Some(reason))
                            }
                        };
                        if args.blockers {
                            if digest.is_some() {
                                rejected.clear();
                            }
                            serde_json::to_writer(
                                &mut output,
                                &(at, end, digest, len, conditional, reason, rejected),
                            )?;
                        } else {
                            serde_json::to_writer(
                                &mut output,
                                &(at, end, digest, len, conditional, reason),
                            )?;
                        }
                        output.push(b'\n');
                        if output.len() >= 65536 {
                            io::stdout().lock().write_all(&output)?;
                            output.clear();
                        }
                    }
                    if let Some(file) = &structural {
                        file.lock()
                            .expect("structural ledger poisoned")
                            .write_all(&relocated)?;
                    }
                    io::stdout().lock().write_all(&output)?;
                    Ok(())
                },
            )?);
        }
        for w in workers {
            w.join().expect("worker panic")?;
        }
        Ok(())
    })
}

// Probe the entire decoded graph even if the first compilation path stopped
// before selection. Probes are diagnostics only and never feed acceptance.
fn failure_record(
    a: &Analyzer<'_>,
    at: u32,
    end: u32,
    stages: &[(&str, String)],
    error: &anyhow::Error,
) -> serde_json::Value {
    use serde_json::json;
    let mut record = json!({"schema":"volcanica.failure.v1","entry":at,"end":end,
        "attempts":stages,"final":format!("{error:#}"),"probes":null});
    match a.survey_graph(at) {
        Err(e) => record["graph_error"] = json!(format!("{e:#}")),
        Ok(g) => {
            let mut failures = Vec::new();
            let mut count = 0;
            for l in g.instructions() {
                count += 1;
                if let Err(e) = volcanica::ir::lowering::pattern(l.rva, &l.instruction, false) {
                    failures
                        .push(json!({"rva":l.rva,"form":l.instruction,"reason":format!("{e:#}")}));
                }
            }
            // Independent probes are never used as compilation evidence.
            let mut blockers = std::collections::BTreeSet::new();
            if !failures.is_empty() {
                blockers.insert("selection");
            }
            if !g.issues.is_empty() {
                blockers.insert("decode");
            }
            if let Err(e) = a.preserved_gap_bytes(&g) {
                blockers.insert("unresolved original gaps");
                record["gap_error"] = json!(format!("{e:#}"));
            }
            if let Some(f) = a.map().lookup(at).filter(|f| f.range.begin_rva == at)
                && f.unwind.as_ref().is_some_and(|u| u.handler_rva.is_some())
                && let Err(e) = a.cookie_handler(f.range)
                && let Err(other) = a.source_eh_graph(f.range)
            {
                blockers.insert("unresolved cookie and FH4 routes");
                record["handler_errors"] = json!([format!("{e:#}"), format!("{other:#}")]);
            }
            let mut transfers = Vec::new();
            for edge in g
                .edges()
                .filter(|e| e.resolution == volcanica::cfg::Resolution::ExecutableGap)
            {
                if let Some(dst) = edge.target_rva.and_then(|t| u32::try_from(t).ok()) {
                    let endpoint = a.forwarding_end(dst);
                    if endpoint.is_err() {
                        blockers.insert("conflicting transfer chain");
                    }
                    transfers.push((edge.from_rva, dst, endpoint.ok()));
                }
            }
            record["transfer_candidates"] = json!(transfers);
            record["probe_blockers"] = json!(blockers);
            record["probes"] = json!({"graph_begin":g.range.begin_rva,"instructions_checked":count,
                "decode":g.issues,"unvisited":g.unvisited,"handler":g.exception,
                "patterns":failures});
        }
    }
    record
}
