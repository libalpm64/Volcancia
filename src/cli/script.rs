//! Read-only script views over a single image. Never map guest code for execution.
use super::strict::entry;
use anyhow::{Context, Result, ensure};
use serde_json::json;
use std::{collections::BTreeMap, path::Path};
use volcanica::{
    cfg::Analyzer,
    ir::{self, Location},
    lang::script::{self, Step},
};

pub(super) fn inspect(
    path: &Path,
    source: &str,
    check: bool,
    trials: Option<(u32, u64)>,
) -> Result<()> {
    let plan = script::inspection(source)?;
    ensure!(
        trials.is_some() == plan.compare,
        "use verify for a comparison, eval for an inspection"
    );
    if check {
        println!("OK (inspection syntax)");
        return Ok(());
    }
    let dir = path.parent().unwrap_or(Path::new("."));
    let bytes = super::read_image(&dir.join(&plan.target.image))?;
    let a = Analyzer::new(&bytes)?;
    let at = entry(&a, &plan.target.entry)?;
    let graph = a.at(at)?;
    ensure!(graph.range.begin_rva == at, "expected a function entry");
    let mut output = json!({"schema":"volcanica.inspection.v1","image_sha256":a.map().sha256,
        "script_sha256":volcanica::sha256(source.as_bytes()),"entry_rva":at,"issues":graph.issues,
        "unvisited_bytes":graph.unvisited_bytes(),"unresolved_edges":graph.unresolved_edges()});
    let mut derived = None;
    if plan.lift {
        ensure!(
            graph.issues.is_empty() && graph.unvisited.is_empty(),
            "incomplete function"
        );
        let original = ir::lift_at(&a, at)?;
        original.verify()?;
        let mut f = original.clone();
        let mut log = vec![];
        for step in &plan.steps {
            let (next, stats) = match step {
                Step::Rules(p) => {
                    let source = std::fs::read_to_string(dir.join(p))?;
                    let pass = volcanica::lang::compile_pass(&source)?;
                    let (g, stats) = pass.apply(&f)?;
                    (
                        g,
                        json!({"rules_sha256":volcanica::sha256(source.as_bytes()),"report":stats}),
                    )
                }
                _ => {
                    let (g, stats) = match step {
                        Step::Optimize => f.optimize()?,
                        Step::LocalMemory => f.optimize_local_memory()?,
                        Step::DeadCode => f.eliminate_dead_code()?,
                        _ => unreachable!(),
                    };
                    (g, json!(stats))
                }
            };
            next.verify()?;
            f = next;
            log.push(stats);
        }
        output["passes"] = json!(log);
        if let Some((count, limit)) = trials {
            let mut seed = 0x9e3779b97f4a7c15u64;
            for i in 0..count {
                let mut state = BTreeMap::from([(Location::Df, 0), (Location::Rsp, 0x20008)]);
                for r in [Location::Rcx, Location::Rdx, Location::R8, Location::R9] {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    state.insert(
                        r,
                        match i {
                            0 => 0,
                            1 => u64::MAX,
                            _ => seed,
                        },
                    );
                }
                let (end, _) = original
                    .run_checked(&f, &state, &ir::Snapshot::default(), limit)
                    .with_context(|| format!("replay {i}"))?;
                ensure!(
                    end.return_rva.is_some()
                        && end
                            .outputs
                            .get(&Location::Rax)
                            .and_then(|b| b.concrete(ir::Type::I64))
                            .is_some(),
                    "incomplete replay or unknown return at trial {i}"
                );
            }
            output["comparison"] =
                json!({"status":"passed","evidence":"bounded_replay","trials":count});
        }
        derived = Some(f);
    }
    output["whole_function_lifted"] = json!(derived.is_some());
    if !plan.compare {
        let mut rows = Vec::new();
        let mut defs = BTreeMap::<u32, Vec<_>>::new();
        if let Some(f) = &derived {
            for d in f.blocks.values().flat_map(|b| &b.definitions) {
                defs.entry(d.rva).or_default().push(d);
            }
        }
        for l in graph
            .instructions()
            .filter(|l| plan.at.is_none_or(|pc| l.rva == pc))
        {
            ensure!(
                rows.len() < 4096,
                "too many rows, select a specific instruction with at(rva)"
            );
            let mut row =
                json!({"rva":l.rva,"decoded":l.instruction.to_string(),"length":l.instruction.len});
            if derived.is_some() {
                row["definitions"] = json!(defs.remove(&l.rva).unwrap_or_default());
            } else {
                row["local_pattern"] = match ir::lowering::pattern(l.rva, &l.instruction, false) {
                    Ok(p) => {
                        json!({"inputs":p.params,"definitions":p.definitions,"outputs":p.results,"predicate":p.predicate})
                    }
                    Err(e) => json!({"unavailable":format!("{e:#}")}),
                };
            }
            rows.push(row);
        }
        ensure!(
            plan.at.is_none() || !rows.is_empty(),
            "requested RVA is not a decoded instruction boundary in the selected function"
        );
        output["instructions"] = json!(rows);
    }
    println!("{}", serde_json::to_string_pretty(&output)?);
    Ok(())
}
