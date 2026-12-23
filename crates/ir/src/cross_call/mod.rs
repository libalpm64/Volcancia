//! A second, instruction-level check for values consumed across a direct
//! call. Paths are explicit. Only a complete, independently replayed set of
//! caller prefixes and callee returns can close a read.
use super::*;
use scan::{copying, indexed};
use std::sync::Arc;
mod circuit;
mod compose;
mod dependency;
mod diagnostic;
mod effects;
use diagnostic::{Failure, Failures};
mod nested;
mod replay;
mod scan;
#[cfg(test)]
#[path = "../../../../tests/unit/ir/cross_call.rs"]
mod tests;

const PATHS: usize = 16;
const PAIRS: usize = 32;
const STEPS: usize = 4096;
const NODES: usize = 512;

struct Root {
    f: Function,
    calls: flow::calls::Calls,
}
impl Root {
    fn site(&self, site: u32) -> Option<(u32, &Block)> {
        self.blocks
            .iter()
            .find(|(_, b)| b.exit_rva == site)
            .map(|(&at, b)| (at, b))
    }
}

impl std::ops::Deref for Root {
    type Target = Function;
    fn deref(&self) -> &Self::Target {
        &self.f
    }
}

#[derive(Default)]
pub(super) struct Cache {
    functions: BTreeMap<u32, Option<Arc<Root>>>,
    instructions: usize,
    work: usize,
    nested: nested::Summaries,
    dependency_work: usize,
    effect_work: usize,
    replay_prior: bool,
}

impl Cache {
    fn get(&mut self, a: &Analyzer<'_>, entry: u32) -> Option<Arc<Root>> {
        if let Some(f) = self.functions.get(&entry) {
            return f.clone();
        }
        let graph = lift::graph_for_lift(a, entry).ok()?;
        if graph.range.begin_rva != entry {
            return None;
        }
        let n = graph.instructions().count();
        if n > 1536 {
            return None;
        }
        if self.instructions + n > 12_000 {
            self.functions.clear();
            self.instructions = 0;
        }
        self.instructions += n;
        let f = lift::survey_root(a, &graph)
            .ok()
            .filter(|f| f.verify().is_ok())
            .map(|f| {
                Arc::new(Root {
                    calls: flow::calls::summarize(&f),
                    f,
                })
            });
        self.functions.insert(entry, f.clone());
        f
    }
}

#[derive(Debug, Clone, Serialize)]
struct Route {
    // The final block ends at the queried CALL or RET.
    blocks: Vec<u32>,
    arms: Vec<usize>,
}

impl Route {
    fn start(at: u32) -> Self {
        Self {
            blocks: vec![at],
            arms: vec![],
        }
    }
}

#[derive(Default)]
struct Routes {
    paths: Vec<Route>,
    cut: bool,
}

fn covered(f: &Function) -> Option<Routes> {
    let paths = routes(f, None);
    (!paths.cut && replay::covers(f, None, &paths.paths)).then_some(paths)
}

fn routes(f: &Function, end: Option<u32>) -> Routes {
    enumerate(f, end, None)
}

fn enumerate(f: &Function, end: Option<u32>, scan: Option<scan::Scan>) -> Routes {
    enumerate_cut(f, end, scan.map(|s| (s.latch, s.header)))
}

fn ancestors(f: &Function, end: Option<u32>, cut: Option<(u32, u32)>) -> BTreeSet<u32> {
    let mut live = BTreeSet::new();
    let mut preds = BTreeMap::<u32, Vec<u32>>::new();
    let mut pending = vec![];
    for (&at, b) in &f.blocks {
        if end.map_or(matches!(b.exit, Exit::Return { .. }), |site| {
            b.exit_rva == site
        }) {
            pending.push(at);
        }
        for edge in b.exit.edges(None) {
            if cut == Some((at, edge.rva)) {
                continue;
            }
            preds.entry(edge.rva).or_default().push(at);
        }
    }
    while let Some(at) = pending.pop() {
        if live.insert(at)
            && let Some(p) = preds.get(&at)
        {
            pending.extend(p);
        }
    }
    live
}

fn enumerate_cut(f: &Function, end: Option<u32>, cut: Option<(u32, u32)>) -> Routes {
    let mut out = Routes::default();
    let live = ancestors(f, end, cut);
    let mut todo = vec![Route::start(f.range.begin_rva)];
    let mut visits = 0;
    while let Some(route) = todo.pop() {
        visits += 1;
        if visits > 512 || out.paths.len() == PATHS {
            out.cut = true;
            break;
        }
        let at = *route.blocks.last().unwrap();
        if !live.contains(&at) {
            continue;
        }
        let block = &f.blocks[&at];
        if end == Some(block.exit_rva) || matches!(block.exit, Exit::Return { .. }) {
            // A later visit to the call site is another input state.
            if end.is_some() && block.exit.edges(None).any(|t| live.contains(&t.rva)) {
                out.cut = true;
            }
            out.paths.push(route);
            continue;
        }
        for (arm, t) in block.exit.edges(None).enumerate() {
            if cut == Some((at, t.rva)) || !live.contains(&t.rva) {
                continue;
            }
            if route.blocks.contains(&t.rva) || route.blocks.len() >= 64 {
                out.cut = true;
                continue;
            }
            let mut next = route.clone();
            next.blocks.push(t.rva);
            next.arms.push(arm);
            todo.push(next);
        }
    }
    out
}

#[derive(Clone, Copy)]
struct Query<'a> {
    caller: &'a Root,
    callee: &'a Root,
    site: u32,
    read: &'a uses::Read,
    scan: Option<scan::Scan>,
    search: Option<indexed::Search>,
    copy_loop: Option<copying::CopyLoop>,
    prior_scan: Option<scan::Scan>,
    earlier: Option<(&'a DirectCall, &'a Route)>,
    window: Option<nested::Window>,
}

type Segment<'a> = (u32, &'a Function, &'a Route, std::ops::Range<usize>);

fn query<'a>(caller: &'a Root, callee: &'a Root, site: u32, read: &'a uses::Read) -> Query<'a> {
    Query {
        caller,
        callee,
        site,
        read,
        scan: None,
        search: None,
        copy_loop: None,
        prior_scan: None,
        earlier: None,
        window: None,
    }
}

impl<'a> Query<'a> {
    /// Charge every definition and exit on the same composed route.
    fn cost(self, before: &'a Route, after: &'a Route) -> usize {
        self.segments(before, after)
            .into_iter()
            .flat_map(|(_, f, r, steps)| {
                steps.map(move |i| f.blocks[&r.blocks[i]].definitions.len() + 1)
            })
            .sum()
    }

    // Recognizers are mutually exclusive and run in precedence order.
    fn recognize(mut self) -> Self {
        self.scan = scan::find(self.callee);
        if self.scan.is_none() {
            self.search = indexed::find(self.callee);
            if self.search.is_none() {
                self.copy_loop = copying::find(self.callee);
            }
        }
        self
    }

    fn cut(self) -> Option<(u32, u32)> {
        self.scan
            .map(|s| (s.latch, s.header))
            .or_else(|| self.search.map(|s| (s.latch, s.header)))
            .or_else(|| self.copy_loop.map(|s| (s.latch, s.header)))
    }

    // A composed route visits the caller's entry block, one verified leaf,
    // then resumes the same SSA namespace at the decoded continuation.
    fn segments(self, before: &'a Route, after: &'a Route) -> Vec<Segment<'a>> {
        if let Some(w) = self.window {
            return vec![
                (0, &self.caller.f, before, w.start..w.call + 1),
                (1, &self.callee.f, after, 0..after.blocks.len()),
                (0, &self.caller.f, before, w.call + 1..before.blocks.len()),
            ];
        }
        let mut segments = Vec::with_capacity(4);
        let start = if let Some((call, path)) = self.earlier {
            segments.push((0, &self.caller.f, before, 0..1));
            segments.push((2, &call.callee, path, 0..path.blocks.len()));
            1
        } else {
            0
        };
        segments.push((0, &self.caller.f, before, start..before.blocks.len()));
        segments.push((1, &self.callee.f, after, 0..after.blocks.len()));
        segments
    }
}

fn preceding(
    caller: &Function,
    site_rva: u32,
    allow_scan: bool,
) -> Option<(&DirectCall, Vec<Route>, Option<scan::Scan>)> {
    let block = &caller.blocks[&caller.range.begin_rva];
    let Exit::Call { site } = &block.exit else {
        return None;
    };
    if site.preferred_base.is_some()
        || block.exit_rva == site_rva
        || site.target_rva != site.callee.range.begin_rva
        || block.exit_rva.checked_add(site.instruction_len.into())? != site.continuation.rva
        || site.callee.blocks.values().any(|b| {
            !matches!(
                b.exit,
                Exit::Jump { .. } | Exit::Branch { .. } | Exit::Return { .. }
            )
        })
    {
        return None;
    }
    let rule = allow_scan.then(|| scan::find(&site.callee)).flatten();
    let paths = enumerate(&site.callee, None, rule);
    (!paths.cut && replay::covers_with_scan(&site.callee, None, &paths.paths, rule)).then_some((
        site,
        paths.paths,
        rule,
    ))
}

impl Cache {
    pub(super) fn explain(
        &mut self,
        a: &Analyzer<'_>,
        row: &Row,
        call: &uses::Call,
        read: &uses::Read,
        p: &Json,
    ) -> Result<Json, Json> {
        let blocked = |reason| {
            let mut failures = Failures::default();
            failures.add(Failure::new(reason));
            failures.report(0)
        };
        if self.work >= 16_000_000 {
            return Err(blocked("image_work_limit"));
        }
        if p.is_null() || read.mask == 0 {
            return Err(blocked("no_projection"));
        }
        let target = direct(call).ok_or_else(|| blocked("no_direct_target"))?;
        // Keep the verifier independent of the summary projection. Re-lift
        // bounded roots, never reinterpret an indirect call as a direct one.
        let caller = self
            .get(a, row.entry)
            .ok_or_else(|| blocked("caller_unavailable"))?;
        let b = caller
            .blocks
            .values()
            .find(|b| b.exit_rva == call.site)
            .ok_or_else(|| blocked("missing_call_site"))?;
        let complete_call = matches!(&b.exit,Exit::Call{site} if site.preferred_base.is_none() && site.target_rva==target && site.continuation.rva==call.continuation);
        if !complete_call
            && !matches!(&b.exit,Exit::UnknownTarget{site} if site.frontier.transfer==Transfer::DirectCall && matches!(site.frontier.target,TargetExpr::Rva{rva} if rva==target))
        {
            return Err(blocked("call_site_mismatch"));
        }
        let callee = self
            .get(a, target)
            .ok_or_else(|| blocked("callee_unavailable"))?;
        let prefixes = routes(&caller, Some(call.site));
        let eligible = complete_call
            && !caller.is_partial()
            && !callee.is_partial()
            && matches!(call.resolution, cfg::Resolution::OtherRange)
            && !prefixes.cut;
        let mut q = query(&caller, &callee, call.site, read);
        if eligible {
            q = q.recognize();
        }
        let Query {
            scan,
            search,
            copy_loop,
            ..
        } = q;
        let earlier = (search.is_some()
            || copy_loop.is_some()
            || (self.replay_prior && eligible && scan.is_none()))
        .then(|| preceding(&caller, call.site, copy_loop.is_some()))
        .flatten();
        if self.replay_prior
            && (earlier.is_none() || scan.is_some() || search.is_some() || copy_loop.is_some())
        {
            return Err(blocked("no_plain_prior"));
        }
        let prior_scan = earlier.as_ref().and_then(|e| e.2);
        q.prior_scan = prior_scan;
        let exits = enumerate_cut(&callee, None, q.cut());
        let mut combinations = vec![];
        for before in &prefixes.paths {
            if let Some((site, paths, _)) = &earlier {
                combinations.extend(paths.iter().map(|path| (before, Some((*site, path)))));
            } else {
                combinations.push((before, None));
            }
        }
        let total = combinations.len() * exits.paths.len();
        if total == 0 {
            return Err(blocked(if prefixes.paths.is_empty() {
                "no_prefix"
            } else {
                "no_return_path"
            }));
        }
        let mut failures = Failures::default();
        // A checked false prefix can cover all its suffixes. Keep the
        // original limit on actual replay work and count discharges separately.
        let mut exhaustive = eligible && !exits.cut && (total <= PAIRS || copy_loop.is_some());
        let mut impossible = BTreeSet::new();
        let mut discharged = 0usize;
        let mut cases = vec![];
        let mut used = 0;
        let mut attempts = 0;
        let mut agreed: Option<Bits> = None;
        let mut cut = false;
        let mut redundant = 0usize;
        'outer: for after in &exits.paths {
            for (index, &(before, prior_call)) in combinations.iter().enumerate() {
                if impossible.contains(&index) {
                    discharged += 1;
                    continue;
                }
                let q = Query {
                    earlier: prior_call,
                    ..q
                };
                let cost = q.cost(before, after);
                if attempts >= PAIRS || used + cost > 32_768 || self.work + cost > 16_000_000 {
                    failures.add(Failure::new(if attempts >= PAIRS {
                        "route_pair_limit"
                    } else if used + cost > 32_768 {
                        "read_work_limit"
                    } else {
                        "image_work_limit"
                    }));
                    cut = true;
                    break 'outer;
                }
                attempts += 1;
                used += cost;
                self.work += cost;
                if cost > STEPS {
                    failures.add(Failure::new("route_step_limit"));
                    cut = true;
                    continue;
                }
                let proof = match circuit::build(q, before, after) {
                    Ok(proof) => proof,
                    Err(reason) => {
                        failures.add(reason);
                        if reason.prefix_independent() {
                            redundant += combinations.len() - index - 1;
                            continue 'outer;
                        }
                        continue;
                    }
                };
                let Some(checked) = replay::check(q, before, after, &proof) else {
                    failures.add(Failure::new("replay_rejected"));
                    continue;
                };
                let fixed = checked.bits;
                let prior = &p["known_bits"];
                if checked.excluded.is_none()
                    && (fixed.value
                        ^ prior["value"]
                            .as_u64()
                            .ok_or_else(|| blocked("invalid_projection"))?)
                        & fixed.known
                        & prior["known"]
                            .as_u64()
                            .ok_or_else(|| blocked("invalid_projection"))?
                        != 0
                {
                    // A contradictory route cannot certify coverage.
                    failures.add(Failure::new("projection_conflict"));
                    continue;
                }
                exhaustive &= checked.complete;
                let mut case = json!({"prefix":before,"return_path":after,"checked":true,
                    "guards_verified":checked.complete,"stack_reads":checked.stack,"proof":proof});
                if let Some((site, path)) = prior_call {
                    case["preceding_call"] = json!({"target":site.target_rva,"path":path,"continuation":site.continuation.rva});
                }
                if let Some(site) = checked.excluded {
                    // A false guard discharges this structural alternative. Its
                    // result contributes no bits to the normal-return answer.
                    case["excluded_by_guard"] = json!(site);
                    if copy_loop.is_some() && checked.prefix_excluded && checked.complete {
                        impossible.insert(index);
                        case["excluded_prefix"] = json!(true);
                    }
                } else {
                    agreed = Some(agreed.map_or(fixed, |b| b.merge(fixed)));
                    case["known_bits"] = json!(fixed);
                }
                cases.push(case);
                // A partial function cannot close. Keep compact examples.
                if !exhaustive && cases.len() >= 3 && cases.len() < total {
                    cut = true;
                    break 'outer;
                }
            }
        }
        let Some(known) = agreed else {
            if !cases.is_empty() {
                failures.add(Failure::new("excluded_routes_only"));
            }
            let mut diagnostic = failures.report(attempts);
            diagnostic["caller_complete"] = json!(!caller.is_partial());
            diagnostic["callee_complete"] = json!(!callee.is_partial());
            diagnostic["pairs_enumerated"] = json!(total);
            diagnostic["redundant_pairs_skipped"] = json!(redundant);
            if let Some(case) = self.nested_case(a, &callee, read, p, &diagnostic) {
                return Ok(case);
            }
            return Err(diagnostic);
        };
        let closed = exhaustive
            && !cut
            && cases.len() + discharged == total
            && replay::covers(&caller, Some(call.site), &prefixes.paths)
            && if let Some(s) = copy_loop {
                s.valid(&callee)
                    && exits.paths.iter().any(|r| r.blocks.contains(&s.header))
                    && exits.paths.iter().all(|r| !r.blocks.contains(&s.latch))
                    && replay::covers_cut(&callee, None, &exits.paths, Some((s.latch, s.header)))
            } else if let Some(s) = search {
                s.valid(&callee)
                    && exits
                        .paths
                        .iter()
                        .all(|r| r.blocks.contains(&s.header) && !r.blocks.contains(&s.latch))
                    && replay::covers_cut(&callee, None, &exits.paths, Some((s.latch, s.header)))
            } else {
                replay::covers_with_scan(&callee, None, &exits.paths, scan)
            };
        let limit = cut || prefixes.cut || exits.cut;
        let mut unresolved = vec![];
        if limit {
            unresolved.push("route_or_work_limit");
        }
        if !complete_call || !matches!(call.resolution, cfg::Resolution::OtherRange) {
            unresolved.push("unverified_call");
        }
        if caller.is_partial() {
            unresolved.push("partial_caller");
        }
        if callee.is_partial() {
            unresolved.push("partial_callee");
        }
        if cases.len() + discharged < total {
            unresolved.push("unverified_alternatives");
        }
        if cases.iter().any(|c| c["guards_verified"] != true) {
            unresolved.push("incomplete_replay");
        }
        if !closed && unresolved.is_empty() {
            unresolved.push("coverage_unverified");
        }
        let mut evidence = json!({"method":"ssa_replay_v1","closed":closed,"mask":read.mask,
            "paths_checked":cases.len(),"pairs_enumerated":total,"cut":limit,
            "unresolved":unresolved,"verified_known_bits":closed.then_some(known),
            "caller_complete":!caller.is_partial(),"callee_complete":!callee.is_partial(),
            "direct_verified":complete_call,"coverage_verified":closed,"cases":cases});
        if self.replay_prior
            && let Some((prior, paths, _)) = &earlier
        {
            evidence["preservation"] = json!({"target":prior.target_rva,
                "site":caller.blocks[&caller.range.begin_rva].exit_rva,
                "prefixes":prefixes.paths.len(),"prior_paths":paths.len(),"exits":exits.paths.len()});
        }
        if redundant > 0 {
            evidence["redundant_pairs_skipped"] = json!(redundant);
        }
        if let Some(s) = scan {
            evidence["method"] = json!("ssa_scan_replay_v1");
            evidence["loop"] = json!({"rule":s, "memory_node":scan::MEMORY,
                "invariant":"At header i the cursor is P0 + i * element_bytes and the unsigned count is N0 - i. Arithmetic is mod 2^64. Only those two 8-byte slots can change.",
                "exit":"First i with i == N0 or a zero element at the current cursor in memory M_i. The count test precedes the data read.",
                "scope":"Normal returns. All subsequent loads use M_i and later ordered stores, including possible aliases."});
        }
        if let Some(s) = search {
            evidence["method"] = json!("ssa_indexed_search_v1");
            evidence["loop"] = json!({"rule":s,"memory_node":scan::MEMORY,
                "prior_paths":earlier.as_ref().map_or(0,|(_,paths,_)|paths.len()),
                "prefix_paths":prefixes.paths.len(),"exit_paths":exits.paths.len(),
                "invariant":"At header i, index = I0 + i, cursor = P0 + i * stride modulo 2^64. Only the 4-byte index and 8-byte cursor can change.",
                "exit":"First i where index >= current u16 bound, or key is in [start, (start + size) mod 2^32). Unsigned tests read the current memory M_i in order.",
                "scope":"Normal returns. Bound, record and key may alias the updated cells."});
        }
        if let Some(s) = copy_loop {
            evidence["method"] = json!("ssa_forward_copy_v1");
            evidence["loop"] = json!({"rule":s,"memory_node":scan::MEMORY,"prior_scan":prior_scan,
                "prior_memory_node":circuit::PRIOR_MEMORY,
                "prior_paths":earlier.as_ref().map_or(0,|(_,paths,_)|paths.len()),
                "prefix_paths":prefixes.paths.len(),"exit_paths":exits.paths,"discharged":discharged,
                "transition":"While both available counts and the source element are nonzero, advance the two pointer cells, reload through the old source, store through the old destination, then decrement the current counts in order.",
                "scope":"First stopping memory on normal returns. Data may overlap either cursor, either count or another element. No termination claim."});
        }
        Ok(evidence)
    }
}
