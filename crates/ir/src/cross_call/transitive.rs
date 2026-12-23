//! Conditional normal-return summaries. Reuse only the intersection of
//! register identities and the union of possible writes, never ABI defaults.
use super::*;
#[path = "conditioned.rs"]
mod conditioned;

const LIMIT: usize = 8_000_000;
const DEPTH: usize = 8;
const MAX_BYTES: usize = 4096;

#[derive(Clone)]
struct Summary {
    preserved: BTreeSet<Location>,
    writes: Footprint,
    paths: usize,
}

fn intact(out: &Outcome) -> BTreeSet<Location> {
    out.post
        .iter()
        .filter_map(|(&k, &(_, id))| (id == Some(k)).then_some(k))
        .collect()
}

fn merge(all: &mut Option<Summary>, out: &Outcome) {
    let regs = intact(out);
    let s = all.get_or_insert_with(|| Summary {
        preserved: regs.clone(),
        writes: Footprint::default(),
        paths: 0,
    });
    s.preserved.retain(|r| regs.contains(r));
    s.paths += 1;
    s.writes.unknown |= out.writes.unknown;
    if !s.writes.unknown {
        s.writes.bytes.extend(&out.writes.bytes);
        s.writes.unknown = s.writes.bytes.len() > MAX_BYTES;
    }
    if s.writes.unknown {
        s.writes.bytes.clear();
    }
}

// Child writes are measured from its caller's pre-CALL RSP. The implicit
// push belongs to the child footprint, so no additional adjustment here.
fn apply(frame: &mut Frame, mut args: State, child: &Summary) -> State {
    let sp = args.get(&Location::Rsp).and_then(|x| x.0.offset);
    if let Some(base) = sp.filter(|_| !child.writes.unknown) {
        for &byte in &child.writes.bytes {
            let addr = base.wrapping_add(byte);
            frame.machine.bytes.remove(&addr);
            frame.writes.bytes.insert(addr);
        }
        if frame.writes.bytes.len() > MAX_BYTES {
            frame.opaque();
        }
    } else {
        frame.opaque();
    }
    args.retain(|loc, _| child.preserved.contains(loc));
    args
}

#[derive(Default)]
struct Table {
    summaries: BTreeMap<u32, Arc<Summary>>,
    failed: BTreeMap<u32, &'static str>,
    evidence: BTreeMap<u32, Json>,
    active: BTreeSet<u32>,
}

impl Table {
    fn walk(&self, f: &Function, path: Route, args: State) -> Option<(Outcome, Vec<u32>)> {
        self.walk_with_guards(f, path, args, &mut None)
    }

    fn walk_with_guards(
        &self,
        f: &Function,
        path: Route,
        mut args: State,
        conflict: &mut Option<u32>,
    ) -> Option<(Outcome, Vec<u32>)> {
        let mut frame = Frame::default();
        frame.writes.store(Some(-8), 8);
        let mut opaque = Vec::new();
        let mut applied = Vec::new();
        for (i, at) in path.blocks.iter().enumerate() {
            let b = f.blocks.get(at)?;
            frame.block(b, &args)?;
            if let Exit::Return { outputs } = &b.exit {
                let mut post = frame.state(outputs);
                let (sp, id) = post.get_mut(&Location::Rsp)?;
                sp.offset = sp.offset.map(|x| x.wrapping_add(8));
                sp.bits = Bits::default();
                *id = (sp.offset == Some(0)).then_some(Location::Rsp);
                return Some((
                    Outcome {
                        post,
                        path,
                        writes: frame.writes,
                        opaque,
                        push_only: !frame.has_store && applied.is_empty(),
                    },
                    applied,
                ));
            }
            let arm = *path.arms.get(i)?;
            if let Exit::Branch { condition, .. } = b.exit
                && let Some(value) = frame.machine.facts.get(&condition)?.bits.concrete(Type::I1)
                && (value != 0) != (arm == 0)
            {
                conflict.get_or_insert(b.exit_rva);
            }
            let edge = b.exit.edges(None).nth(arm)?;
            if let Some(next) = effects::continuation(b) {
                if next.rva != edge.rva || Some(&next.rva) != path.blocks.get(i + 1) {
                    return None;
                }
                if let Some((target, inputs)) = direct(b)
                    && let Some(child) = self.summaries.get(&target)
                {
                    let incoming = frame.state(inputs);
                    args = apply(&mut frame, incoming, child);
                    applied.push(b.exit_rva);
                } else {
                    frame.opaque();
                    opaque.push(b.exit_rva);
                    args.clear();
                }
            } else {
                args = frame.state(&edge.arguments);
            }
        }
        None
    }

    fn visit(&mut self, cache: &mut Cache, a: &Analyzer<'_>, target: u32, budget: &mut usize) {
        if self.summaries.contains_key(&target)
            || self.failed.contains_key(&target)
            || self.active.len() >= DEPTH
            || !self.active.insert(target)
        {
            return;
        }
        if let Err(reason) = self.build(cache, a, target, budget) {
            self.failed.insert(target, reason);
        }
        self.active.remove(&target);
    }

    fn build(
        &mut self,
        cache: &mut Cache,
        a: &Analyzer<'_>,
        target: u32,
        budget: &mut usize,
    ) -> Result<(), &'static str> {
        if *budget == 0 {
            return Err("work_limit");
        }
        let f = cache.get(a, target).ok_or("unavailable")?;
        if f.origin != cfg::Origin::Runtime {
            return Err("unverified_entry");
        }
        let mut links = BTreeMap::new();
        for b in f.blocks.values() {
            if let Some((dest, _)) = direct(b) {
                links.insert(b.exit_rva, dest);
            }
            if !matches!(
                b.exit,
                Exit::Return { .. } | Exit::Jump { .. } | Exit::Branch { .. }
            ) && effects::continuation(b).is_none()
            {
                return Err("open_control_flow");
            }
        }
        let paths = routes(&f, None);
        if paths.cut || paths.paths.is_empty() || !covers(&f, None, &paths.paths) {
            return Err("incomplete_coverage");
        }
        for path in &paths.paths {
            charge(&f, &path.blocks, budget).ok_or("work_limit")?;
        }
        for &dest in links.values() {
            self.visit(cache, a, dest, budget);
        }
        let mut all = None;
        let mut records = vec![];
        let args: State = Location::GPRS
            .into_iter()
            .map(|loc| {
                let mut fact = Fact::input(loc);
                if loc == Location::Rsp {
                    fact.offset = Some(-8);
                }
                (loc, (fact, Some(loc)))
            })
            .collect();
        for path in paths.paths {
            let (out, used) = self
                .walk(&f, path, args.clone())
                .ok_or("unsupported_effect")?;
            merge(&mut all, &out);
            records.push(
                json!({"path":out.path,"preserved":intact(&out),"applied":used,
                "opaque":out.opaque,"unknown_write":out.writes.unknown,
                "writes":(!out.writes.unknown).then_some(&out.writes.bytes)}),
            );
        }
        let s = all.ok_or("no_routes")?;
        self.evidence.insert(target,json!({"links":links,"cases":records,"preserved":s.preserved,
            "unknown_write":s.writes.unknown,"writes":(!s.writes.unknown).then_some(&s.writes.bytes)}));
        self.summaries.insert(target, Arc::new(s));
        Ok(())
    }

    fn plan(
        &self,
        cache: &mut Cache,
        a: &Analyzer<'_>,
        b: &Block,
        budget: &mut usize,
    ) -> Option<Plan> {
        let (target, inputs) = direct(b)?;
        self.summaries.get(&target)?;
        let f = cache.get(a, target)?;
        let args = arguments(b, inputs)?;
        let mut outcomes = vec![];
        let mut nested = false;
        let paths = covered(&f)?;
        for path in paths.paths {
            charge(&f, &path.blocks, budget)?;
            let (out, used) = self.walk(&f, path, args.clone())?;
            nested |= !used.is_empty();
            outcomes.push(out);
        }
        nested.then(|| Plan {
            target,
            inputs: inputs.clone(),
            outcomes,
        })
    }
}

// Rebuild alternative case patches only where a nested summary was used.
// Keep the original evidence immutable so the old checker remains replayable.
impl Cache {
    pub(in crate::ir::investigation::survey) fn interprocedural(
        &mut self,
        a: &Analyzer<'_>,
        rows: &BTreeMap<u32, Row>,
        uses: &[Json],
        requests: &[compose::Request<'_>],
        body: &mut String,
    ) -> Result<Json> {
        let mut table = Table::default();
        let mut budget = LIMIT;
        let mut sites = BTreeMap::new();
        for row in rows.values() {
            for call in &row.calls {
                if let Some(entry) = call.entry {
                    sites.insert(call.site, entry);
                }
            }
        }
        for &target in sites.values() {
            table.visit(self, a, target, &mut budget);
        }
        let conditions = conditioned::analyze(self, a, &table, rows, uses, body)?;
        let mut plans = BTreeMap::new();
        let mut patches = BTreeMap::new();
        for &(i, entry, call, read) in requests {
            let u = &uses[i];
            let Some(cases) = u["composition"]["cases"].as_array() else {
                continue;
            };
            if !u["preservation"].is_object() {
                continue;
            }
            let Some(f) = call.entry.and_then(|t| self.get(a, t)) else {
                continue;
            };
            let Some((paths, caller, prefix)) = self.preservation_context(a, &f, entry, call.site)
            else {
                continue;
            };
            let full = compose::read_full(read);
            let q = query(&caller, &f, call.site, &full);
            for (j, case) in cases.iter().enumerate() {
                let Some(route) = paths.paths.iter().find(|p| json!(p) == case["return_path"])
                else {
                    continue;
                };
                let mut overlay = Overlay::default();
                let mut checks = vec![];
                for (step, b) in required_blocks(&f, route, case) {
                    let Some(plan) = plans
                        .entry((f.range.begin_rva, b.exit_rva))
                        .or_insert_with(|| table.plan(self, a, b, &mut budget))
                    else {
                        continue;
                    };
                    let pair = Pair {
                        f: &f,
                        route,
                        step,
                        case,
                        plan,
                    };
                    if let Some(check) =
                        pair.check(&mut budget, &mut Counts::default(), &mut overlay)
                    {
                        checks.push(check);
                    }
                }
                if let Some(delta) = overlay.apply(q, &prefix, route, case, &mut budget) {
                    let old = &u["preservation"]["case_patches"][j.to_string()];
                    let before = old["remaining"]
                        .as_array()
                        .or_else(|| case["requires"].as_array())
                        .unwrap();
                    let after = delta["remaining"].as_array().unwrap();
                    if after.len() < before.len() && after.iter().all(|v| before.contains(v)) {
                        patches
                            .entry(i)
                            .or_insert_with(Vec::new)
                            .push(json!({"case":j,"before":before,"patch":delta,"checks":checks}));
                    }
                }
            }
        }

        // Reopen only complete caller/callee pairs. Inline the first call's
        // entire verified SSA (including its stack push and ordered memory).
        // No summary, conditional patch or register convention can close a read.
        let mut exact = Cache {
            replay_prior: true,
            ..Cache::default()
        };
        let mut certificates = BTreeMap::new();
        for (i, u) in uses.iter().enumerate() {
            if u["cross_call"]["closed"] == true || !u["propagation"].is_object() {
                continue;
            }
            let prev = if u["cross_call"].is_object() {
                &u["cross_call"]
            } else {
                &u["replay_blocked"]
            };
            if prev["caller_complete"] != true || prev["callee_complete"] != true {
                continue;
            }
            let Some(row) = u["caller"].as_u64().and_then(|x| rows.get(&(x as u32))) else {
                continue;
            };
            let Some(call) = row.calls.iter().find(|c| u["site"] == c.site) else {
                continue;
            };
            let Some(read) = call.reads.iter().find(|r| u["read"] == json!(r)) else {
                continue;
            };
            let Some(caller) = exact.get(a, row.entry) else {
                continue;
            };
            let Some((prior, _, _)) = preceding(&caller, call.site, false) else {
                continue;
            };
            let Some(s) = table.summaries.get(&prior.target_rva) else {
                continue;
            };
            if !s.preserved.contains(&Location::Rsp) {
                continue;
            }
            let projection = u.get("consumed_bits").unwrap_or(&u["propagation"]);
            if let Ok(proof) = exact.explain(a, row, call, read, projection)
                && proof["closed"] == true
            {
                certificates.insert(i,json!({"caller":row.entry,"site":call.site,"callee":call.entry,"read":read,"proof":proof}));
            }
        }
        writeln!(
            body,
            "  preservation across calls  {} checked targets, {} reads with fewer inputs, {} additional closed reads",
            table.summaries.len(),
            patches.len(),
            certificates.len()
        )?;
        Ok(
            json!({"schema":"volcanica.preservation.x64.v2","work":LIMIT-budget,
            "scope":"Normal returns. Register identities hold across every enumerated route. Writes relative to pre-call RSP include the implicit push. Only full entry replay can close a read.",
            "sites":sites,"targets":table.evidence,"blocked":table.failed,"case_patches":patches,"certificates":certificates,
            "conditions":conditions}),
        )
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/cross_call_transitive.rs"]
mod tests;
