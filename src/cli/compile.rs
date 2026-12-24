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

#[derive(Args, Default, Clone, Copy, Debug, PartialEq)]
pub(super) struct BudgetOptions {
    /// Distinct external buffer bytes per interpreter per trial (default 1048576).
    #[arg(long, visible_alias = "memory-bytes")]
    memory_budget: Option<u64>,
    /// Source statements per trial (default 1000000 for buffer programs).
    #[arg(long, visible_alias = "model-steps")]
    step_budget: Option<usize>,
    /// Lifted IR work units per execution (default 32000000 for buffer programs).
    #[arg(long, visible_alias = "ir-steps")]
    ir_step_budget: Option<u64>,
}
impl BudgetOptions {
    pub(super) fn resolve(self, p: &lang::program::Program) -> lang::program::VerificationBudget {
        let mut b = lang::program::VerificationBudget::default();
        if !p.entry().arrays.iter().any(|a| a.buffer.is_some()) {
            b.model_steps = 16_384;
            b.ir_steps = 4_000_000;
        }
        b.memory_bytes = self.memory_budget.unwrap_or(b.memory_bytes);
        b.model_steps = self.step_budget.unwrap_or(b.model_steps);
        b.ir_steps = self.ir_step_budget.unwrap_or(b.ir_steps);
        b
    }
}

/// Generated trials sample practical extents. Explicit lengths are never clipped.
/// Place the next guest region after the previous one's actual end.
pub(super) fn place_buffers(
    p: &lang::program::Program,
    inputs: &mut [u64],
    trial: Option<u32>,
) -> Result<()> {
    let mut base = 0x100000u64;
    for b in p.entry().arrays.iter().filter_map(|a| a.buffer) {
        if let Some(t) = trial {
            inputs[b.length] = match t {
                0 => 0,
                1 => 1,
                2 => 4097,
                3 => 17,
                4 => 255,
                5 => 256,
                _ => inputs[b.length] & 127,
            };
        }
        inputs[b.pointer] = base;
        base = base
            .checked_add(inputs[b.length])
            .context("buffer lengths exceed the guest address space")?;
    }
    // Mix in valid offsets while retaining unmodified edge cases for other
    // scalar parameters. This also handles a shared length only once.
    if trial.is_some_and(|t| t >= 6 && t % 2 == 0) {
        let buffers = || p.entry().arrays.iter().filter_map(|a| a.buffer);
        if let Some(n) = buffers().map(|b| inputs[b.length]).filter(|n| *n > 0).min() {
            for (i, x) in inputs.iter_mut().enumerate() {
                if !buffers().any(|b| b.pointer == i || b.length == i) {
                    *x %= n;
                }
            }
        }
    }
    Ok(())
}

#[derive(Args)]
pub(super) struct Options {
    #[command(flatten)]
    budget: BudgetOptions,
    /// Scalar formula or a source file of local functions with --program.
    script: PathBuf,
    /// Compile typed local functions ending in main.
    #[arg(long, conflicts_with = "output")]
    program: bool,
    /// Require a complete lift and compare the original register-only Win64 leaf.
    #[arg(long)]
    strict: bool,
    /// Propagate constants, reuse computations and remove redundant frame accesses.
    #[arg(long)]
    optimize: bool,
    /// Inline small scalar calls on statically determined paths. Includes --optimize.
    #[arg(long)]
    inline: bool,
    /// Write a new Windows AMD64 COFF object.
    #[arg(long, visible_alias = "out")]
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
    #[arg(long)]
    cost: bool,
    /// Check one explicit input tuple in declaration order, decimal or 0x hex.
    #[arg(
        long,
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
    pub(super) json: bool,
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

#[derive(Args)]
pub(super) struct Verify {
    #[command(flatten)]
    budget: BudgetOptions,
    script: PathBuf,
    /// Reject incomplete lifts and compare the original Win64 scalar return.
    #[arg(long)]
    strict: bool,
    #[arg(
        long,
        value_delimiter = ',',
        allow_hyphen_values = true,
        conflicts_with = "trials"
    )]
    args: Vec<String>,
    #[arg(long,default_value_t=64,value_parser=clap::value_parser!(u32).range(1..=4096))]
    trials: u32,
    #[arg(long)]
    optimize: bool,
    #[arg(long)]
    allow_spills: bool,
    #[arg(long)]
    pub(super) json: bool,
}

pub(super) fn verify(v: Verify) -> Result<()> {
    let script = read(&v.script)?;
    if lang::script::kind(&script) == Some(lang::script::Kind::Analysis) {
        ensure!(
            v.args.is_empty() && !v.allow_spills && !v.optimize,
            "configure the transformation inside the script"
        );
        ensure!(
            v.budget.step_budget.is_none() && v.budget.memory_budget.is_none(),
            "SSA comparisons support --ir-step-budget only"
        );
        return super::script::inspect(
            &v.script,
            &script,
            false,
            Some((v.trials, v.budget.ir_step_budget.unwrap_or(100_000))),
        );
    }
    let o = Options {
        budget: v.budget,
        strict: v.strict,
        script: v.script,
        program: true,
        args: v.args,
        trials: v.trials,
        optimize: v.optimize,
        allow_spills: v.allow_spills,
        json: v.json,
        inline: false,
        speed: false,
        tuned: false,
        profile: false,
        prefetch: false,
        object: None,
        symbol: None,
        pass: None,
        output: None,
        cost: false,
    };
    compile_program(&o, &script, true)
}

pub(super) fn run(o: Options) -> Result<()> {
    let script = read(&o.script)?;
    if o.program || lang::script::kind(&script) == Some(lang::script::Kind::Program) {
        ensure!(o.output.is_none(), "--output selects a formula field");
        return compile_program(&o, &script, false);
    }
    ensure!(
        o.budget == BudgetOptions::default(),
        "verification budgets require a program"
    );
    ensure!(!o.strict, "strict mode requires a target");
    ensure!(
        o.args.is_empty() && o.object.is_none() && !o.optimize && !o.inline && !o.cost,
        "program options require an indented def or --program"
    );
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

fn compile_program(o: &Options, script: &str, verify_only: bool) -> Result<()> {
    let input = script.trim_start_matches('\u{feff}');
    let indented = lang::script::kind(input) == Some(lang::script::Kind::Program);
    let (program, mut binding) = if indented {
        let module = lang::script::program(input)?;
        let binding = module
            .target
            .as_ref()
            .map(|t| {
                super::strict::Binding::resolve(
                    &o.script,
                    t,
                    o.strict || module.strict,
                    &module.program,
                )
            })
            .transpose()?;
        (module.program, binding)
    } else {
        (lang::compile_program(input)?, None)
    };
    ensure!(
        !o.strict || binding.is_some(),
        "strict mode requires an image and function entry"
    );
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
    let limits = o.budget.resolve(&program);
    let proof = program.prove_bounds();
    if let Some(b) = &mut binding {
        b.check_bits(&program, &checked, limits)?;
    }
    let target = binding.as_ref().map(|b| &b.evidence);
    let main = program.entry();
    ensure!(
        !(o.tuned && (binding.is_some() || main.arrays.iter().any(|a| a.buffer.is_some()))),
        "use the checked object backend for targets and buffers"
    );
    let args = &main.slots[..main.parameters];
    let buffers = main
        .arrays
        .iter()
        .filter_map(|a| a.buffer.map(|b| (b.pointer, &a.name)))
        .collect::<std::collections::BTreeMap<_, _>>();
    let scalar_args = args
        .iter()
        .enumerate()
        .filter(|(i, _)| !buffers.contains_key(i))
        .map(|(_, s)| s)
        .collect::<Vec<_>>();
    let mut supplied = o
        .args
        .iter()
        .enumerate()
        .map(|(i, s)| -> Result<u64> {
            let ty = scalar_args
                .get(i)
                .context("supply only scalar parameters, buffer data is simulated")?
                .ty;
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
    if !supplied.is_empty() {
        ensure!(
            supplied.len() == scalar_args.len(),
            "wrong number of scalar arguments"
        );
        for &k in buffers.keys() {
            supplied.insert(k, 0);
        }
        place_buffers(&program, &mut supplied, None)?;
    }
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
    let mut attempted = 0;
    let mut passed = 0;
    let mut distinct = std::collections::BTreeSet::new();
    for trial in 0..trials.saturating_mul(8).max(64) {
        if passed == trials {
            break;
        }
        attempted += 1;
        let mut inputs = if !o.args.is_empty() {
            supplied.clone()
        } else {
            trial_args(args, trial, &mut seed)
        };
        if trial >= trials && trial % 2 == 0 {
            // Include small values for bounded domains after trying the original edge set.
            for (i, x) in inputs.iter_mut().enumerate() {
                *x = if trial % 4 == 0 {
                    u64::from((trial - trials) / 4)
                } else {
                    (*x >> (i * 8)) & 15
                };
            }
        }
        if o.args.is_empty() {
            place_buffers(&program, &mut inputs, Some(trial))?;
        }
        let result = match checked.compare_with_budget(&inputs, limits) {
            Err(e) if o.args.is_empty() && e.is::<lang::program::OutsideDomain>() => continue,
            r => r.with_context(|| format!("trial {trial} inputs {inputs:?}"))?,
        };
        if let Some(b) = &binding {
            b.compare(&inputs, result.result, limits.ir_steps)?;
        }
        passed += 1;
        distinct.insert(inputs.clone());
        if o.speed {
            speed_inputs.push(inputs.clone())
        }
        if o.profile {
            profile.record(&program.run_with_budget(&inputs, limits)?);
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
    ensure!(
        passed == trials,
        "only {passed} of {trials} trials satisfied entry preconditions, provide --args"
    );
    if verify_only {
        if o.json {
            println!(
                "{}",
                serde_json::to_string_pretty(
                    &json!({"schema":"volcanica.verify.v1","status":"passed","evidence":"bounded_replay",
                "function":main.name,"target":target,"buffers":buffers,"budget":limits,"symbolic_bounds":proof,"script_sha256":volcanica::sha256(script.as_bytes()),
                "trials":trials,"distinct_inputs":distinct.len(),"outside_domain":attempted-trials,"execution":explicit,
                "branch_checks":branches,"bounds_checks":bounds,"call_checks":calls,"local_checks":locals,"array_checks":elements})
                )?
            );
        } else {
            println!(
                "Verified {} with {} bounded replay checks ({} distinct inputs, {} outside the domain)",
                main.name,
                trials,
                distinct.len(),
                attempted - trials
            );
            if !proof.accesses.is_empty() || !proof.loops.is_empty() {
                println!(
                    "Symbolic bounds proven for {}/{} accesses, loop invariants proven for {}/{} loops",
                    proof.accesses.iter().filter(|a| a.proven).count(),
                    proof.accesses.len(),
                    proof.loops.iter().filter(|l| l.proven).count(),
                    proof.loops.len()
                );
            }
            if let Some(t) = target {
                println!("Target verification {t}");
            }
            if let Some(t) = explicit {
                println!("Result = {}", t.result);
            }
        }
        return Ok(());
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
            o.symbol.as_deref().unwrap_or(if indented {
                &main.name
            } else {
                "volcanica_main"
            }),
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
        report["budget"] = json!(limits);
        report["symbolic_bounds"] = json!(proof);
        if let Some(t) = target {
            report["target"] = t.clone();
        }
        if indented {
            report["outside_domain"] = (attempted - trials).into();
            report["distinct_inputs"] = distinct.len().into();
        }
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
        if let Some(t) = target {
            writeln!(out, "Target verification {t}")?;
        }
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
                if let Some(b) = a.array.buffer {
                    writeln!(
                        out,
                        "  {} buf[u8, {}] in argument {}, maximum {} bytes",
                        a.array.name,
                        f.slots[b.length].name,
                        b.pointer + 1,
                        a.array.length
                    )?;
                    continue;
                }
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
