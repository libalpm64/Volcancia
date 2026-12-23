//! Conditional call expressions are a separate namespace. An invocation
//! evaluates return guards with its own post-call state, never with a
//! sibling's state, and cannot supply an unconditional result certificate.
use super::*;

const LEVELS: usize = 6;
const MAX_FRONTIERS: usize = 512;
type FrontierKey = (Vec<u32>, u32, Option<String>);

fn needs(case: &Json, models: &[Json]) -> Option<(BTreeSet<usize>, BTreeSet<FrontierKey>)> {
    let mut children = BTreeSet::new();
    let mut frontier = BTreeSet::new();
    for n in case["proof"]["nodes"].as_object()?.values() {
        match n["kind"].as_str()? {
            "post_register" | "post_memory" => {
                frontier.insert((
                    vec![],
                    n["site"].as_u64()? as u32,
                    n["location"].as_str().map(str::to_owned),
                ));
            }
            "computed_call" => {
                let id = n["use_index"].as_u64()? as usize;
                let child = &models.get(id)?["computed_return"];
                children.insert(id);
                for edge in child["frontier"].as_array()? {
                    let (mut frames, at, loc): FrontierKey =
                        serde_json::from_value(edge.clone()).ok()?;
                    frames.insert(0, n["site"].as_u64()? as u32);
                    frontier.insert((frames, at, loc));
                    if frontier.len() > MAX_FRONTIERS {
                        return None;
                    }
                }
            }
            _ => {}
        }
    }
    Some((children, frontier))
}

impl Cache {
    fn model(
        &mut self,
        a: &Analyzer<'_>,
        req: Request<'_>,
        uses: &[Json],
        sources: &Sources,
        level: usize,
        work: &mut usize,
    ) -> Option<(Json, Source)> {
        let ctx = self.context(a, req)?;
        let mut src = source(&ctx, req, level);
        src.conditional = true;
        let (mut bound, _) = bind(&ctx, req, sources, level, work)?;
        let full = read_full(req.3);
        let q = query(&ctx.caller, &ctx.callee, src.site, &full);
        let cases = bound["cases"].as_array_mut()?;
        let mut children = BTreeSet::new();
        let mut frontier = BTreeSet::new();
        let mut closed_cases = 0usize;
        let mut pushes = 0usize;
        let mut roles = BTreeSet::new();
        let mut input_names = BTreeSet::new();
        for case in cases.iter_mut() {
            let path = ctx.after.iter().find(|p| case["return_path"] == json!(p))?;
            self.refine_nested(a, q, &ctx.before, path, case, work)?;
            let (kids, holes) = needs(case, uses)?;
            let nodes = case["proof"]["nodes"].as_object()?;
            for v in nodes.values() {
                match v["kind"].as_str()? {
                    "input" => {
                        input_names.insert(v["location"].as_str()?.to_owned());
                    }
                    "memory" => src.memory = true,
                    "push" if v["at"] != json!(circuit::SP) => pushes += 1,
                    "computed_call" => {
                        roles.insert((v["site"].as_u64()?, v["location"].as_str()?.to_owned()));
                    }
                    _ => {}
                }
            }
            if holes.is_empty() {
                closed_cases += 1;
            }
            frontier.extend(holes.iter().cloned());
            if frontier.len() > MAX_FRONTIERS {
                return None;
            }
            children.extend(kids.iter().copied());
            case["frontier"] = json!(holes);
            case["children"] = json!(kids);
        }
        for loc in Location::all() {
            if input_names.remove(&loc.to_string()) {
                src.inputs.insert(loc);
            }
        }
        if !input_names.is_empty() || cases.is_empty() {
            return None;
        }
        let report = json!({"method":"ssa_conditional_return_v1","origin":src.origin,
            "level":level,"inputs":src.inputs,"memory_input":src.memory,"cases":cases,
            "children":children,"substitutions":roles,"frontier":frontier,
            "routes_without_frontier":closed_cases,"reconstructed_pushes":pushes});
        Some((report, src))
    }

    pub(super) fn computed_returns(
        &mut self,
        a: &Analyzer<'_>,
        requests: &[Request<'_>],
        uses: &mut [Json],
        body: &mut String,
        mut sources: Sources,
    ) -> Result<Json> {
        let mut index = BTreeMap::new();
        let mut pending = BTreeMap::new();
        for &req @ (i, owner, call, read) in requests {
            if uses[i]["composition"]["all_routes_independent"] == false {
                index.insert((owner, call.site, read.location.to_string()), i);
                pending.insert(i, req);
            }
        }
        let mut edges = BTreeMap::<usize, BTreeSet<usize>>::new();
        let mut selected = BTreeSet::new();
        for (&i, &(_, _, call, _)) in &pending {
            for pair in uses[i]["composition"]["remaining"].as_array().unwrap() {
                if let (Some(site), Some(loc)) = (pair[0].as_u64(), pair[1].as_str())
                    && let Some(&child) =
                        index.get(&(call.entry.unwrap(), site as u32, loc.to_owned()))
                {
                    edges.entry(i).or_default().insert(child);
                    selected.extend([i, child]);
                }
            }
        }
        pending.retain(|i, _| selected.contains(i));
        let mut work = LIMIT;
        let mut linked = 0;
        let mut built = 0;
        let mut pairs = 0;
        let mut routes = 0;
        let mut empty = 0;
        // A cycle never becomes a premise. All siblings in the current
        // wave see exactly the same prior levels.
        for level in 9..9 + LEVELS {
            let ready: Vec<_> = pending
                .keys()
                .copied()
                .filter(|i| {
                    !edges
                        .get(i)
                        .is_some_and(|kids| kids.iter().any(|k| pending.contains_key(k)))
                })
                .collect();
            if ready.is_empty() {
                break;
            }
            let mut next = vec![];
            for i in ready {
                let req = pending.remove(&i).unwrap();
                let Some((report, src)) = self.model(a, req, uses, &sources, level, &mut work)
                else {
                    continue;
                };
                let count = report["children"].as_array().unwrap().len();
                if count > 0 {
                    linked += 1;
                    pairs += count;
                    writeln!(
                        body,
                        "  call {:#x} in {:#x}   {} conditional nested expressions for {}, {} remaining state inputs across modeled paths",
                        src.site,
                        src.owner,
                        count,
                        src.location,
                        report["frontier"].as_array().unwrap().len()
                    )?;
                }
                built += 1;
                routes += report["cases"].as_array().unwrap().len();
                empty += report["routes_without_frontier"].as_u64().unwrap();
                uses[i]["computed_return"] = report;
                next.push(((src.owner, src.site, src.location), src));
            }
            sources.extend(next);
        }
        Ok(json!({"models":built,"linked_reads":linked,"links":pairs,
        "cases":routes,"routes_without_frontier":empty,"skipped":selected.len()-built,"work":LIMIT-work}))
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/cross_call_compose_computed.rs"]
mod tests;
