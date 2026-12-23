use anyhow::{Context, Result, ensure};
use clap::Args;
use serde::Serialize;
use serde_json::json;
use std::{
    collections::BTreeMap,
    fs,
    io::{self, BufWriter, Write},
    path::{Path, PathBuf},
};
use volcanica::{
    codegen::scalar,
    ir::{Function, Location, Type},
    lang,
};

#[derive(Args)]
pub(super) struct Options {
    /// Scalar formula or a source file of local functions with --program.
    script: PathBuf,
    /// Compile typed local functions ending in main.
    #[arg(long, conflicts_with = "output")]
    program: bool,
    /// Propagate constants, reuse computations and remove redundant frame accesses.
    #[arg(long, requires = "program")]
    optimize: bool,
    /// Inline small scalar calls on statically determined paths. Includes --optimize.
    #[arg(long, requires = "program")]
    inline: bool,
    /// Write a new Windows AMD64 COFF object.
    #[arg(long, requires = "program")]
    object: Option<PathBuf>,
    /// Exported function name (default volcanica_main).
    #[arg(long, requires = "object")]
    symbol: Option<String>,
    /// Specialize bounded return expressions in a native leaf when possible.
    #[arg(long, requires = "object", conflicts_with = "tuned")]
    speed: bool,
    /// Use the optional GCC backend for the object.
    #[arg(long, requires = "object")]
    tuned: bool,
    /// Train branch probabilities on the checked inputs.
    #[arg(long, requires = "tuned")]
    profile: bool,
    /// Request guarded prefetch for larger local arrays.
    #[arg(long, requires = "tuned")]
    prefetch: bool,
    /// Measure dynamic work in the checked x64 listing.
    #[arg(long, requires = "program")]
    cost: bool,
    /// Check one explicit input tuple in declaration order, decimal or 0x hex.
    #[arg(
        long,
        requires = "program",
        conflicts_with = "trials",
        value_delimiter = ',',
        allow_hyphen_values = true
    )]
    args: Vec<String>,
    /// Permit bounded private stack slots if register-only allocation fails.
    #[arg(long)]
    allow_spills: bool,
    /// Select an emitted field when there are multiple outputs.
    #[arg(long)]
    output: Option<String>,
    /// Optional file of proven local optimization rules.
    #[arg(long)]
    pass: Option<PathBuf>,
    /// Number of deterministic return comparisons.
    #[arg(long,default_value_t=64,value_parser=clap::value_parser!(u32).range(1..=4096))]
    trials: u32,
    /// Emit the structured instruction listing and allocation report.
    #[arg(long)]
    json: bool,
}

#[derive(Serialize)]
struct Report<'a> {
    schema: &'static str,
    script_sha256: String,
    pass_sha256: Option<String>,
    output: &'a str,
    ty: lang::Type,
    arguments: &'a [lang::Argument],
    pass: Option<lang::PassReport>,
    return_comparisons: u32,
    body: scalar::Body,
}

fn read(path: &Path) -> Result<String> {
    fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

fn compare(
    formula: &lang::Formula,
    source: &lang::Scalar,
    after: &Function,
    body: &scalar::Body,
    trials: u32,
) -> Result<()> {
    let lifted = body.relift()?;
    let sp = 0x20008u64;
    let stats = &body.allocation.spills;
    let mut memory = volcanica::ir::Snapshot::default();
    if stats.slots != 0 {
        // Leave padding and the caller frame unmapped.
        memory.scratch(sp - u64::from(body.frame_bytes), 8 * stats.slots)?;
    }
    let mut seed = 0x9e3779b97f4a7c15u64;
    for i in 0..trials {
        let mut symbols = BTreeMap::new();
        let mut regs = BTreeMap::new();
        for (j, arg) in source.arguments.iter().enumerate() {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let edge = [
                0,
                1,
                u64::MAX,
                1 << 31,
                1 << 63,
                u32::MAX as u64,
                0x5555555555555555,
                0xaaaaaaaaaaaaaaaa,
            ];
            let raw = match i {
                0 => 0,
                1 => u64::MAX,
                2..=9 => edge[(i as usize - 2 + j) % edge.len()],
                _ => seed,
            };
            regs.insert(arg.register, raw);
            let value = if arg.ty == lang::Type::U32 {
                raw & 0xffff_ffff
            } else {
                raw
            };
            symbols.insert(arg.name.clone(), json!(value));
        }
        let expected = formula
            .evaluate_output(&source.output, &symbols)?
            .as_u64()
            .context("non-integer result")?;
        for (label, f, generated) in [
            ("source", &source.function, false),
            ("transformed", after, false),
            ("re-lifted", &lifted, true),
        ] {
            let end = if generated && stats.slots != 0 {
                regs.insert(Location::Rsp, sp);
                let end = f.run_with_memory(&regs, &memory, 2_000_000)?;
                ensure!(
                    end.outputs
                        .get(&Location::Rsp)
                        .and_then(|v| v.concrete(Type::I64))
                        == Some(sp),
                    "trial {i}: stack pointer not restored"
                );
                ensure!(
                    end.written.len() == 8 * stats.slots,
                    "trial {i}: spill area mismatch"
                );
                end
            } else {
                f.run(&regs, 2_000_000)?
            };
            let actual = end
                .outputs
                .get(&Location::Rax)
                .and_then(|v| v.concrete(Type::I64));
            ensure!(
                end.return_rva.is_some()
                    && end.loads == if generated { stats.reloads as u64 } else { 0 }
                    && end.stores == if generated { stats.stores as u64 } else { 0 }
                    && actual == Some(expected),
                "trial {i}, {label}: expected {expected}, got {actual:?} for {symbols:?}"
            );
        }
    }
    Ok(())
}

impl Options {
    fn policy(&self) -> scalar::SpillPolicy {
        if self.allow_spills {
            scalar::SpillPolicy::Allow
        } else {
            scalar::SpillPolicy::Forbid
        }
    }
}

pub(super) fn run(o: Options) -> Result<()> {
    let script = read(&o.script)?;
    if o.program {
        return compile_program(&o, &script);
    }
    let formula = lang::compile_formula(script.trim_start_matches('\u{feff}'))?;
    let source = formula.lower_scalar(o.output.as_deref())?;
    let policy = o.policy();
    let transformed = if let Some(path) = o.pass {
        let text = read(&path)?;
        let pass = lang::compile_pass(text.trim_start_matches('\u{feff}'))?;
        let (f, report) = pass.apply(&source.function)?;
        Some((f, report, volcanica::sha256(text.as_bytes())))
    } else {
        None
    };
    let function = transformed.as_ref().map_or(&source.function, |t| &t.0);
    let body = scalar::compile_with_policy(function, policy)?;
    compare(&formula, &source, function, &body, o.trials)?;
    let mut out = BufWriter::new(io::stdout().lock());
    if o.json {
        let (pass, pass_sha256) = transformed
            .map(|(_, p, h)| (Some(p), Some(h)))
            .unwrap_or_default();
        let report = Report {
            schema: "volcanica.scalar.x64.v1",
            script_sha256: volcanica::sha256(script.as_bytes()),
            pass_sha256,
            output: &source.output,
            ty: source.ty,
            arguments: &source.arguments,
            pass,
            return_comparisons: o.trials,
            body,
        };
        serde_json::to_writer_pretty(&mut out, &report)?;
        writeln!(out)?;
    } else {
        for arg in &source.arguments {
            writeln!(out, "{} ({}) in {}", arg.name, arg.ty, arg.register)?;
        }
        if o.allow_spills {
            let stats = &body.allocation.spills;
            writeln!(
                out,
                "{} spill slots, {} stores, {} reloads, {} frame bytes",
                stats.slots, stats.stores, stats.reloads, body.frame_bytes
            )?;
        }
        for item in &body.instructions {
            writeln!(out, "  {:04x}  {}", item.offset, item.decoded)?;
        }
        writeln!(
            out,
            "{} ({}) in rax, {} bytes, {} peak GPRs, {} return checks passed",
            source.output,
            source.ty,
            body.bytes.len(),
            body.allocation.peak_gpr,
            o.trials
        )?;
    }
    out.flush()?;
    Ok(())
}

fn argument(s: &str) -> std::result::Result<u64, String> {
    if let Some(hex) = s.strip_prefix("0x") {
        u64::from_str_radix(hex, 16)
    } else {
        s.parse()
    }
    .map_err(|_| format!("invalid unsigned argument {s}"))
}

fn signed(value: u64, ty: lang::Type) -> i64 {
    if ty == lang::Type::I32 {
        value as i32 as i64
    } else {
        value as i64
    }
}
pub(super) fn trial_args(args: &[lang::program::Slot], trial: u32, seed: &mut u64) -> Vec<u64> {
    args.iter()
        .enumerate()
        .map(|(i, slot)| {
            *seed ^= *seed << 13;
            *seed ^= *seed >> 7;
            *seed ^= *seed << 17;
            let raw = match trial {
                0 => 0,
                1 => 1,
                2 => u64::MAX,
                3 => i as u64,
                4 => 1 << 31,
                5 => 1 << 63,
                _ => *seed,
            };
            if slot.ty.word_bits() == lang::Type::U32 {
                raw & 0xffffffff
            } else {
                raw
            }
        })
        .collect()
}

fn compile_program(o: &Options, script: &str) -> Result<()> {
    let program = lang::compile_program(script.trim_start_matches('\u{feff}'))?;
    let rules = o.pass.as_deref().map(read).transpose()?;
    let pass = rules
        .as_ref()
        .map(|r| lang::compile_pass(r.trim_start_matches('\u{feff}')))
        .transpose()?;
    let compile = if o.inline || o.speed {
        volcanica::program::compile_inlined
    } else if o.optimize {
        volcanica::program::compile_optimized
    } else {
        volcanica::program::compile_with_policy
    };
    let body = compile(&program, pass.as_ref(), o.policy())?;
    let checked = body.check(&program)?;
    let main = program.entry();
    let args = &main.slots[..main.parameters];
    let supplied = o
        .args
        .iter()
        .enumerate()
        .map(|(i, s)| -> Result<u64> {
            let ty = args.get(i).context("too many arguments")?.ty;
            if ty.signed_word() && !s.starts_with("0x") {
                let n = s.parse::<i64>()?;
                return Ok(if ty == lang::Type::I32 {
                    i32::try_from(n)? as u32 as u64
                } else {
                    n as u64
                });
            }
            argument(s).map_err(anyhow::Error::msg)
        })
        .collect::<Result<Vec<_>>>()?;
    let mut seed = 0x9e3779b97f4a7c15u64;
    let mut calls = 0;
    let (mut inlined, mut folded, mut unrolled) = (0, 0, 0);
    let mut branches = 0;
    let mut locals = 0;
    let mut bounds = 0;
    let mut elements = 0;
    let mut profile = lang::program::Profile::default();
    let mut speed_inputs = Vec::new();
    let (mut instructions, mut loads, mut stores) = (0u64, 0u64, 0u64);
    let has_arrays = body.functions.iter().any(|f| !f.arrays.is_empty());
    let mut explicit = None;
    let trials = if o.args.is_empty() { o.trials } else { 1 };
    for trial in 0..trials {
        let inputs = if !o.args.is_empty() {
            supplied.clone()
        } else {
            trial_args(args, trial, &mut seed)
        };
        let result = checked
            .compare(&inputs, 16_384)
            .with_context(|| format!("trial {trial} inputs {inputs:?}"))?;
        if o.speed {
            speed_inputs.push(inputs.clone())
        }
        if o.profile {
            profile.record(&program.run(&inputs, 16384)?);
        }
        instructions += result.instructions;
        loads += result.loads;
        stores += result.stores;
        calls += result.calls;
        inlined += result.inlined_calls;
        folded += result.folded_branches;
        unrolled += result.unrolled_iterations;
        branches += result.branches;
        locals += result.local_checks;
        bounds += result.bounds_checks;
        elements += result.array_checks;
        if !o.args.is_empty() {
            explicit = Some(result);
        }
    }
    let export = if let Some(path) = &o.object {
        use volcanica::object::{Backend, export};
        let backend = if o.speed {
            Backend::Speed {
                inputs: &speed_inputs,
            }
        } else if o.tuned {
            Backend::Tuned {
                profile: &profile,
                prefetch: o.prefetch,
            }
        } else {
            Backend::Checked
        };
        Some(export(
            &program,
            &body,
            backend,
            o.symbol.as_deref().unwrap_or("volcanica_main"),
            path,
        )?)
    } else {
        None
    };
    let score = instructions + loads + stores + 3 * calls as u64 + (branches + bounds) as u64;
    let mut out = BufWriter::new(io::stdout().lock());
    if o.json {
        let mut report = json!({"schema":"volcanica.program.x64.v1","script_sha256":volcanica::sha256(script.as_bytes()),
            "pass_sha256":rules.as_ref().map(|s|volcanica::sha256(s.as_bytes())),
            "arguments":args,"return_type":main.result,"trials":trials,"branch_checks":branches,"call_checks":calls,
            "local_checks":locals,"inputs":supplied,"execution":explicit,"body":body});
        if let Some(object) = &export {
            report["object"] = serde_json::to_value(object)?;
        }
        if o.cost {
            report["listing_cost"] = json!({"instructions":instructions,"loads":loads,"stores":stores,"bytes":body.bytes.len(),"weighted_ops":score});
        }
        if main.result.signed_word()
            && let Some(t) = &explicit
        {
            report["execution"]["signed_result"] = signed(t.result, main.result).into();
        }
        if o.inline || o.speed {
            report["inlined_calls"] = inlined.into();
            report["folded_branches"] = folded.into();
            report["unrolled_iterations"] = unrolled.into();
        }
        if has_arrays {
            report["bounds_checks"] = bounds.into();
            report["array_checks"] = elements.into();
        }
        serde_json::to_writer_pretty(&mut out, &report)?;
        writeln!(out)?;
    } else {
        if let Some(object) = &export {
            writeln!(
                out,
                "{} object, {} bytes, exported {}",
                object.backend, object.bytes, object.symbol
            )?;
            if object.leaf_checks > 0 {
                writeln!(
                    out,
                    "{} comparisons against the re-lifted leaf",
                    object.leaf_checks
                )?
            }
            if let Some(reason) = &object.fallback {
                writeln!(out, "Used checked listing because of {reason}")?;
            }
            if let Some(t) = &object.tuning {
                writeln!(
                    out,
                    "{} loops expanded, {} invariant assignments hoisted, {} multiplies reduced, {} hinted branches, {} prefetch sites",
                    t.loops_unrolled,
                    t.invariants_hoisted,
                    t.multiplies_reduced,
                    t.hinted_branches,
                    t.prefetch_sites
                )?;
            }
        }
        if o.cost {
            writeln!(
                out,
                "Checked listing across {trials} trials, {instructions} instructions, {loads} loads, {stores} stores, {score} weighted operations"
            )?;
        }
        let mut code = body.instructions.iter();
        for f in &body.functions {
            writeln!(
                out,
                "{}  frame {} bytes, shadow {} bytes, {} call sites",
                f.name, f.frame_bytes, f.shadow_bytes, f.call_sites
            )?;
            if o.allow_spills {
                writeln!(
                    out,
                    "  {} spill slots, {} stores, {} reloads",
                    f.spills.slots, f.spills.stores, f.spills.reloads
                )?;
            }
            for site in &f.inline_sites {
                use volcanica::program::Decision;
                match &site.decision {
                    Decision::Inlined(trace) => writeln!(
                        out,
                        "  statement {} inlined {} ({} constant arguments, {} folded branches, {} loop iterations)",
                        site.statement,
                        site.callee,
                        trace.constant_arguments,
                        trace.folded_branches,
                        trace.loop_iterations
                    )?,
                    Decision::Kept(reason) => writeln!(
                        out,
                        "  statement {} kept call to {} ({reason:?})",
                        site.statement, site.callee
                    )?,
                }
            }
            for a in &f.arrays {
                writeln!(
                    out,
                    "  {} [{}; {}] at rsp+{}, stride {}",
                    a.array.name, a.array.ty, a.array.length, a.offset, a.stride
                )?;
            }
            if let Some(stats) = &f.optimization {
                writeln!(
                    out,
                    "  {} constants propagated, {} expressions reused, {} loads removed, {} loads replaced by moves, {} stores removed",
                    stats.constant_inputs,
                    stats.expressions_reused,
                    stats.loads_removed,
                    stats.loads_to_moves,
                    stats.stores_removed
                )?;
            }
            for inst in code.by_ref() {
                writeln!(out, "  {:04x}  {}", inst.offset, inst.decoded)?;
                if inst.decoded.flow == volcanica::x64::Flow::Return {
                    break;
                }
            }
        }
        if has_arrays {
            writeln!(
                out,
                "{bounds} bounds checks, {elements} final array elements checked"
            )?;
        }
        if o.inline || o.speed {
            writeln!(
                out,
                "{inlined} inlined calls, {folded} folded branches, {unrolled} unrolled iterations across checked inputs"
            )?;
        }
        if let Some(end) = explicit {
            let displayed = if main.result.signed_word() {
                signed(end.result, main.result).to_string()
            } else {
                end.result.to_string()
            };
            writeln!(out, "main([{}]) returned {}", o.args.join(", "), displayed)?;
        }
        writeln!(
            out,
            "{trials} return comparisons, {branches} branch visits, {calls} calls, {locals} final slots checked"
        )?;
    }
    out.flush()?;
    Ok(())
}
