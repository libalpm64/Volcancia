//! Incremental build driver for independent, closed source modules.
use anyhow::{Context, Result, ensure};
use clap::Args;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fs,
    io::{self, BufRead, Write},
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
    time::Instant,
};
use volcanica::{lang, object, program, sha256};

#[derive(Args)]
pub(super) struct Options {
    #[command(flatten)]
    budget: super::compile::BudgetOptions,
    /// One object and export per source file. Each stem must be a unique identifier.
    #[arg(required = true)]
    files: Vec<PathBuf>,
    /// Directory containing managed objects and the incremental build manifest.
    #[arg(long)]
    out_dir: PathBuf,
    /// Maximum number of concurrent source compilations (default available CPUs).
    #[arg(short='j',long,value_parser=clap::value_parser!(u32).range(1..=64))]
    jobs: Option<u32>,
    /// Request the register-only return optimizer with checked fallback.
    #[arg(long)]
    speed: bool,
    /// Verification tuples per source.
    #[arg(long,default_value_t=64,value_parser=clap::value_parser!(u32).range(1..=4096))]
    trials: u32,
    /// Accept build or quit on stdin, one line at a time, using the same sources.
    #[arg(long)]
    serve: bool,
}

#[derive(Serialize, Deserialize, Clone, PartialEq)]
struct Record {
    key: String,
    sha256: String,
    backend: String,
    leaf_checks: u64,
    fallback: Option<String>,
}
type Manifest = BTreeMap<String, Record>;
struct Artifact {
    data: Vec<u8>,
    record: Record,
}
struct Task {
    symbol: String,
    source: String,
    key: String,
}
struct Unit {
    symbol: String,
    path: PathBuf,
    old_hash: Option<String>,
    state: State,
}
enum State {
    Cached(Record),
    Restored(Arc<Artifact>),
    Compile(usize),
}

fn compile(o: &Options, t: &Task) -> Result<Artifact> {
    let p = lang::compile_program(t.source.trim_start_matches('\u{feff}'))?;
    let body = if o.speed {
        program::compile_inlined(&p, None, Default::default())?
    } else {
        program::compile(&p, None)?
    };
    let checked = body.check(&p)?;
    let mut seed = 0x9e3779b97f4a7c15u64;
    let mut inputs = vec![];
    let mut passed = 0;
    for trial in 0..o.trials.saturating_mul(8).max(64) {
        if passed == o.trials {
            break;
        }
        let mut args =
            super::compile::trial_args(&p.entry().slots[..p.entry().parameters], trial, &mut seed);
        super::compile::place_buffers(&p, &mut args, Some(trial))?;
        match checked.compare_with_budget(&args, o.budget.resolve(&p)) {
            Err(e) if e.is::<lang::program::OutsideDomain>() => continue,
            r => r.with_context(|| format!("trial {trial} inputs {args:?}"))?,
        };
        passed += 1;
        if o.speed {
            inputs.push(args)
        }
    }
    ensure!(
        passed == o.trials,
        "insufficient inputs satisfying the entry preconditions"
    );
    let backend = if o.speed {
        object::Backend::Speed { inputs: &inputs }
    } else {
        object::Backend::Checked
    };
    let (data, r) = object::build(&p, &body, backend, &t.symbol)?;
    Ok(Artifact {
        data,
        record: Record {
            key: t.key.clone(),
            sha256: r.sha256,
            backend: r.backend.to_owned(),
            leaf_checks: r.leaf_checks,
            fallback: r.fallback,
        },
    })
}

fn parallel(o: &Options, tasks: &[Task], workers: usize) -> Result<Vec<Arc<Artifact>>> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut completed = vec![];
        while let Some((i, t)) = {
            let i = next.fetch_add(1, Ordering::Relaxed);
            tasks.get(i).map(|t| (i, t))
        } {
            let result = compile(o, t)
                .with_context(|| format!("building {}", t.symbol))
                .map(Arc::new);
            completed.push((i, result));
        }
        completed
    };
    let mut all = thread::scope(|scope| -> Result<_> {
        let mut threads = vec![];
        for _ in 1..workers {
            threads.push(
                thread::Builder::new()
                    .stack_size(8 * 1024 * 1024)
                    .spawn_scoped(scope, work)?,
            );
        }
        let mut all = work();
        for worker in threads {
            all.extend(
                worker
                    .join()
                    .map_err(|_| anyhow::anyhow!("compiler worker failed"))?,
            )
        }
        Ok(all)
    })?;
    all.sort_by_key(|(i, _)| *i);
    all.into_iter().map(|(_, result)| result).collect()
}

fn read_optional(path: &Path) -> Result<Option<Vec<u8>>> {
    match fs::read(path) {
        Ok(data) => Ok(Some(data)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e).with_context(|| format!("reading {}", path.display())),
    }
}
fn publish(path: &Path, bytes: &[u8], existing: bool) -> Result<()> {
    let mut f = tempfile::NamedTempFile::new_in(path.parent().context("output directory")?)?;
    f.write_all(bytes)?;
    if existing {
        f.persist(path)?;
    } else {
        f.persist_noclobber(path)?;
    }
    Ok(())
}

fn symbol(path: &Path) -> Result<String> {
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .context("expected source file stem")?;
    object::validate_symbol(stem).with_context(|| format!("invalid file stem {stem}"))?;
    Ok(stem.to_owned())
}

#[derive(Default)]
struct Session {
    // Keep recent versions to allow edit/revert without re-verification.
    recent: VecDeque<Arc<Artifact>>,
}
impl Session {
    fn build(&mut self, o: &Options) -> Result<Value> {
        let start = Instant::now();
        let mut seen = BTreeSet::new();
        for path in &o.files {
            let name = symbol(path)?;
            ensure!(
                seen.insert(name.to_ascii_lowercase()),
                "duplicate output stem {name}"
            );
        }
        fs::create_dir_all(&o.out_dir)?;
        let lock = fs::File::options()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(o.out_dir.join(".volcanica.lock"))?;
        lock.try_lock().context("output directory is busy")?;
        let index = o.out_dir.join(".volcanica-cache.json");
        let raw = read_optional(&index)?;
        let mut manifest: Manifest = raw
            .as_deref()
            .map(serde_json::from_slice)
            .transpose()?
            .unwrap_or_default();
        let mut units = vec![];
        let mut tasks = vec![];
        for file in &o.files {
            let name = symbol(file)?;
            let path = o.out_dir.join(format!("{name}.obj"));
            let source =
                fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
            let key = sha256(
                format!(
                    "{}:{}:{}:{}:{:?}:{}",
                    env!("VOLCANICA_BUILD_ID"),
                    name,
                    o.speed,
                    o.trials,
                    o.budget,
                    sha256(source.as_bytes())
                )
                .as_bytes(),
            );
            let old_hash = read_optional(&path)?.map(|b| sha256(&b));
            let record = manifest.get(&name);
            if let Some(ref digest) = old_hash {
                ensure!(
                    record.is_some_and(|r| &r.sha256 == digest),
                    "refusing to overwrite unmanaged or modified object {}",
                    path.display()
                );
            }
            let state = if let Some(r) = record
                && r.key == key
                && old_hash.is_some()
            {
                State::Cached(r.clone())
            } else if let Some(a) = self.recent.iter().find(|a| a.record.key == key) {
                State::Restored(a.clone())
            } else {
                let n = tasks.len();
                tasks.push(Task {
                    symbol: name.clone(),
                    source,
                    key,
                });
                State::Compile(n)
            };
            units.push(Unit {
                symbol: name,
                path,
                old_hash,
                state,
            });
        }
        let jobs = o.jobs.map(|n| n as usize).unwrap_or_else(|| {
            thread::available_parallelism()
                .map_or(1, usize::from)
                .min(64)
        });
        let workers = jobs.min(tasks.len());
        // Complete every source check before replacing any managed object.
        let built = parallel(o, &tasks, workers)?;
        let mut objects = vec![];
        let mut displaced = vec![];
        let mut restored = 0;
        let mut cached = 0;
        for u in units {
            let (status, record, data) = match &u.state {
                State::Cached(r) => {
                    cached += 1;
                    ("cached", r, None)
                }
                State::Restored(a) => {
                    restored += 1;
                    ("restored", &a.record, Some(&a.data))
                }
                State::Compile(i) => ("compiled", &built[*i].record, Some(&built[*i].data)),
            };
            if let Some(bytes) = data {
                if u.old_hash.as_ref() != Some(&record.sha256) {
                    let previous = read_optional(&u.path)?;
                    ensure!(
                        previous.as_ref().map(|b| sha256(b)) == u.old_hash,
                        "output changed during build"
                    );
                    // The disk already holds current versions. Preserve the
                    // displaced bytes so a large batch cannot evict an edit.
                    if o.serve
                        && let (Some(data), Some(old)) = (previous, manifest.get(&u.symbol))
                    {
                        displaced.push(Arc::new(Artifact {
                            data,
                            record: old.clone(),
                        }));
                    }
                    publish(&u.path, bytes, u.old_hash.is_some())?;
                }
                manifest.insert(u.symbol.clone(), record.clone());
            }
            objects.push(json!({"symbol":u.symbol,"path":u.path,"status":status,
                "sha256":record.sha256,"backend":record.backend,"leaf_checks":record.leaf_checks,"fallback":record.fallback}));
        }
        if !built.is_empty() || restored > 0 {
            publish(&index, &serde_json::to_vec(&manifest)?, raw.is_some())?;
        }
        if o.serve {
            for previous in displaced {
                self.recent.retain(|a| a.record.key != previous.record.key);
                self.recent.push_back(previous);
            }
            while self.recent.len() > 64 {
                self.recent.pop_front();
            }
        }
        Ok(
            json!({"schema":"volcanica.build.x64.v1","ok":true,"compiled":tasks.len(),
            "cached":cached,"restored":restored,"workers":workers,"trials":o.trials,
            "elapsed_ms":start.elapsed().as_secs_f64()*1000.0,"objects":objects}),
        )
    }
}

pub(super) fn run(o: Options) -> Result<()> {
    let mut session = Session::default();
    if !o.serve {
        println!("{}", session.build(&o)?);
        return Ok(());
    }
    let mut stdout = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let result = match line?.trim() {
            "quit" => break,
            "build" => session.build(&o),
            _ => Err(anyhow::anyhow!("expected build or quit")),
        };
        let reply = result.unwrap_or_else(|e| {
            if let Some(stop)=e.downcast_ref::<volcanica::ir::BudgetExceeded>() {
                json!({"ok":false,"status":"incomplete","reason":"budget_exceeded","budget":stop,"error":format!("{e:#}")})
            } else { json!({"ok":false,"error":format!("{e:#}")}) }
        });
        writeln!(stdout, "{reply}")?;
        stdout.flush()?;
    }
    Ok(())
}
