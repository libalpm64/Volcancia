//! Specialize a preservation meet to one caller path. A skipped comparison
//! must never be interpreted as a disproved route.
use super::*;

const WORK: usize = 8_000_000;

fn before_call(mut state: State) -> State {
    let sp = state.get(&Location::Rsp).and_then(|x| x.0.offset);
    for (&loc, (fact, id)) in &mut state {
        *id = Some(loc);
        fact.offset = fact.offset.zip(sp).map(|(x, s)| x.wrapping_sub(s));
        if loc == Location::Rsp {
            *id = None;
            *fact = Fact {
                offset: Some(-8),
                ..unknown(Type::I64)
            };
        }
    }
    state
}

// Only equality in the exact width of the SSA operand. In particular,
// testing EAX cannot constrain the high half of RAX.
fn assume(frame: &mut Frame, b: &Block, arm: usize) -> Option<()> {
    let Exit::Branch { condition, .. } = b.exit else {
        return Some(());
    };
    let facts = &mut frame.machine.facts;
    let mut taken = arm == 0;
    if facts
        .get(&condition)?
        .bits
        .concrete(Type::I1)
        .is_some_and(|v| (v != 0) != taken)
    {
        return None;
    }
    let op = |v| b.definitions.iter().find(|d| d.value == v).map(|d| d.op);
    let mut test = condition;
    if let Some(Op::Not { source }) = op(test) {
        test = source;
        taken = !taken;
    }
    if taken && let Some(binary_op!(Binary::Eq, lhs, rhs)) = op(test) {
        let a = *facts.get(&lhs)?;
        let other = *facts.get(&rhs)?;
        if a.ty != other.ty {
            return None;
        }
        let common = a.bits.refine(other.bits)?;
        facts.get_mut(&lhs)?.bits = common;
        facts.get_mut(&rhs)?.bits = common;
        for v in [lhs, rhs] {
            if let Some(binary_op!(Binary::And, x, y)) = op(v)
                && x == y
            {
                let f = facts.get_mut(&x)?;
                f.bits = f.bits.refine(common)?;
            }
        }
    }
    Some(())
}

fn concrete(s: &State) -> BTreeMap<Location, u64> {
    s.iter()
        .filter_map(|(&k, (v, _))| Some((k, v.bits.concrete(k.ty())?)))
        .collect()
}

// A conditional register value is useful even when an alternative still
// needs a fresh post-state. Attach the checked guard from the real call
// block. It includes the caller's stores and CALL's implicit push.
fn guarded(q: Query<'_>, before: &Route, path: &Route, budget: &mut usize) -> Option<Json> {
    charge(q.caller, &before.blocks, budget)?;
    charge(q.callee, &path.blocks, budget)?;
    let p = circuit::construct(q, before, path, true).ok()?;
    let checked = super::super::super::check_effects(q, before, path, &p)?;
    if !checked.complete
        || checked.excluded.is_some()
        || p.guards.is_empty()
        || p.nodes
            .values()
            .any(|n| matches!(n, Node::PostMemory { .. } | Node::PostRegister { .. }))
    {
        return None;
    }
    Some(json!(p))
}

struct Pass<'a, 'b> {
    cache: &'a mut Cache,
    analyzer: &'a Analyzer<'b>,
    table: &'a Table,
    budget: usize,
    considered: usize,
    skipped: usize,
    guarded: BTreeMap<(u32, Location, usize), Option<Json>>,
}

impl Pass<'_, '_> {
    fn filter(
        &mut self,
        caller: &Root,
        route: &Route,
        step: usize,
        incoming: &State,
        target: u32,
    ) -> Option<(Summary, State, Json)> {
        let origin = route.blocks[step];
        let b = &caller.blocks[&origin];
        let base = self.table.summaries.get(&target)?;
        let child = self.cache.get(self.analyzer, target)?;
        let paths = routes(&child, None);
        if paths.cut || paths.paths.len() != base.paths || !covers(&child, None, &paths.paths) {
            return None;
        }
        let args = before_call(incoming.clone());
        let mut surviving = vec![];
        let mut excluded = vec![];
        let mut common = None;
        let mut outputs: Option<State> = None;
        let mut alternatives = vec![];
        let inputs = concrete(incoming);
        for (i, path) in paths.paths.into_iter().enumerate() {
            charge(&child, &path.blocks, &mut self.budget)?;
            let mut conflict = None;
            let (out, _) =
                self.table
                    .walk_with_guards(&child, path, args.clone(), &mut conflict)?;
            if let Some(at) = conflict {
                excluded.push(json!({"child":i,"side":"callee","guard":at}));
                continue;
            }
            charge(caller, &route.blocks[step + 1..], &mut self.budget)?;
            let (contradiction, _) = resume(caller, route, step, &out, &Json::Null)?;
            if let Some(at) = contradiction {
                excluded.push(json!({"child":i,"side":"caller","guard":at}));
                continue;
            }
            surviving.push(i);
            merge(&mut common, &out);
            let regs = intact(&out);
            alternatives.push((i, out.path, regs));
            if let Some(previous) = &mut outputs {
                previous.retain(|k, (v, _)| {
                    let Some((other, _)) = out.post.get(k) else {
                        return false;
                    };
                    v.bits = v.bits.merge(other.bits);
                    true
                });
            } else {
                outputs = Some(out.post);
            }
        }
        let summary = common?;
        let outputs = outputs?;
        let gained: Vec<_> = summary
            .preserved
            .difference(&base.preserved)
            .copied()
            .collect();
        let mut conditional = vec![];
        for (i, path, regs) in &alternatives {
            for (&loc, &value) in &inputs {
                if !Location::GPRS.contains(&loc)
                    || loc == Location::Rsp
                    || !regs.contains(&loc)
                    || summary.preserved.contains(&loc)
                {
                    continue;
                }
                let key = (b.exit_rva, loc, *i);
                if !self.guarded.contains_key(&key) {
                    let read = uses::Read {
                        location: loc,
                        mask: u64::MAX,
                        at: b.exit_rva,
                        instruction: String::new(),
                        role: "data",
                        branch: None,
                    };
                    let q = query(caller, &child, b.exit_rva, &read);
                    let before = Route::start(origin);
                    let proof = guarded(q, &before, path, &mut self.budget);
                    self.guarded.insert(key, proof);
                }
                if self.guarded[&key].is_some() {
                    conditional.push(json!({"child":i,"location":loc,"value":value,
                        "proof":format!("{:x}/{loc}/{i}",b.exit_rva)}));
                }
            }
        }
        let reduced = !summary.writes.unknown
            && (base.writes.unknown
                || summary.writes.bytes.is_subset(&base.writes.bytes)
                    && summary.writes.bytes != base.writes.bytes);
        let evidence =
            if !excluded.is_empty() || !conditional.is_empty() || !gained.is_empty() || reduced {
                json!({"site":b.exit_rva,"target":target,"step":step,"inputs":inputs,
                "kept":surviving,"excluded":excluded,"preserved":summary.preserved,
                "gained":gained,"constants":concrete(&outputs),"conditional":conditional,
                "writes":(!summary.writes.unknown).then_some(&summary.writes.bytes),
                "smaller_footprint":reduced})
            } else {
                Json::Null
            };
        Some((summary, outputs, evidence))
    }

    fn caller(&mut self, f: &Root, path: &Route) -> Option<Vec<Json>> {
        charge(f, &path.blocks, &mut self.budget)?;
        let mut frame = Frame::default();
        let mut state: State = Location::GPRS
            .into_iter()
            .map(|k| (k, (Fact::input(k), Some(k))))
            .collect();
        let mut checks = vec![];
        for (step, at) in path.blocks.iter().enumerate() {
            let b = &f.blocks[at];
            frame.block(b, &state)?;
            if matches!(b.exit, Exit::Return { .. }) {
                break;
            }
            let arm = *path.arms.get(step)?;
            assume(&mut frame, b, arm)?;
            let edge = b.exit.edges(None).nth(arm)?;
            if let Some(next) = effects::continuation(b) {
                if next.rva != edge.rva {
                    return None;
                }
                if let Some((target, regs)) = direct(b)
                    && let Some(base) = self.table.summaries.get(&target)
                {
                    let incoming = frame.state(regs);
                    self.considered += 1;
                    if let Some((s, out, evidence)) = self.filter(f, path, step, &incoming, target)
                    {
                        state = apply(&mut frame, incoming, &s);
                        // Do not export child-relative offsets or writer IDs.
                        for (loc, (v, _)) in out {
                            if v.bits.known != 0 && Location::GPRS.contains(&loc) {
                                let entry = state.entry(loc).or_insert((unknown(loc.ty()), None));
                                entry.0.bits = entry.0.bits.refine(v.bits)?;
                            }
                        }
                        if !evidence.is_null() {
                            checks.push(evidence);
                        }
                    } else {
                        self.skipped += 1;
                        state = apply(&mut frame, incoming, base);
                    }
                } else {
                    frame.opaque();
                    state.clear();
                }
            } else {
                state = frame.state(&edge.arguments);
            }
        }
        Some(checks)
    }
}

pub(super) fn analyze(
    cache: &mut Cache,
    a: &Analyzer<'_>,
    table: &Table,
    rows: &BTreeMap<u32, Row>,
    uses: &[Json],
    body: &mut String,
) -> Result<Json> {
    let mut pass = Pass {
        cache,
        analyzer: a,
        table,
        budget: WORK,
        considered: 0,
        skipped: 0,
        guarded: BTreeMap::new(),
    };
    let mut routes_out = vec![];
    let mut sites = BTreeSet::new();
    let mut excluded = 0;
    let mut gains = 0;
    let mut consumers = BTreeMap::<u32, Vec<usize>>::new();
    for (i, u) in uses.iter().enumerate() {
        if u["propagation"].is_object()
            && let Some(t) = u["callee"].as_u64()
        {
            consumers.entry(t as u32).or_default().push(i);
        }
    }
    for (&entry, row) in rows {
        if pass.budget == 0 {
            break;
        }
        if !row
            .calls
            .iter()
            .any(|c| c.entry.is_some_and(|t| table.summaries.contains_key(&t)))
        {
            continue;
        }
        let Some(f) = pass.cache.get(pass.analyzer, entry) else {
            continue;
        };
        let paths = routes(&f, None);
        if paths.cut || !covers(&f, None, &paths.paths) {
            continue;
        }
        for path in paths.paths {
            let Some(checks) = pass.caller(&f, &path) else {
                continue;
            };
            if checks.is_empty() {
                continue;
            }
            for check in &checks {
                sites.insert(check["site"].as_u64().unwrap());
                excluded += check["excluded"].as_array().unwrap().len();
                gains += usize::from(!check["gained"].as_array().unwrap().is_empty());
            }
            routes_out.push(json!({"entry":entry,"path":path,"checks":checks}));
        }
    }
    let proofs: BTreeMap<_, _> = pass
        .guarded
        .into_iter()
        .filter_map(|((site, loc, id), p)| Some((format!("{site:x}/{loc}/{id}"), p?)))
        .collect();
    let entries: BTreeSet<_> = routes_out
        .iter()
        .filter_map(|r| r["entry"].as_u64())
        .collect();
    consumers.retain(|k, _| entries.contains(&u64::from(*k)));
    writeln!(
        body,
        "  conditional preservation   {} sites, {} incompatible route pairs, {} stronger register sets",
        sites.len(),
        excluded,
        gains
    )?;
    Ok(
        json!({"schema":"volcanica.conditional_preservation.x64.v1","routes":routes_out,"proofs":proofs,
        "consumers":consumers,"sites":sites.len(),"excluded_pairs":excluded,"stronger_sets":gains,
        "considered":pass.considered,"fallbacks":pass.skipped,"work":WORK-pass.budget,
        "scope":"Conditional on the stated caller path. Unknown guards retain their alternatives. No full-read closure is implied."}),
    )
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/cross_call_conditioned.rs"]
mod tests;
