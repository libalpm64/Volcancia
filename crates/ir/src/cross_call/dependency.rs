//! Prove the value at one direct return. Never credit a narrower theorem
//! to the separate caller-and-callee closure score.
use super::*;
use circuit::Node;

type Check<T> = Result<T, &'static str>;

impl Cache {
    pub(in super::super) fn dependency(
        &mut self,
        a: &Analyzer<'_>,
        row: &Row,
        call: &uses::Call,
        read: &uses::Read,
    ) -> Json {
        match self.slice(a, row, call, read) {
            Ok(proof) => proof,
            Err("unexpanded_call") => self.compose(a, row, call, read).unwrap_or_else(
                |reason| json!({"blocked":reason,"original_blocker":"unexpanded_call"}),
            ),
            Err(reason) => json!({"blocked":reason}),
        }
    }

    fn slice(
        &mut self,
        a: &Analyzer<'_>,
        row: &Row,
        call: &uses::Call,
        read: &uses::Read,
    ) -> Check<Json> {
        let inferred = call.resolution == cfg::Resolution::InferredEntry;
        if (!inferred && call.resolution != cfg::Resolution::OtherRange) || read.mask == 0 {
            return Err("unverified_target");
        }
        let target = call.entry.ok_or("unverified_target")?;
        let caller = self.get(a, row.entry).ok_or("caller_unavailable")?;
        let (at, b) = caller.site(call.site).ok_or("missing_site")?;
        let expected = match &b.exit {
            Exit::Call { site }
                if !inferred
                    && site.target_rva == target
                    && site.preferred_base.is_none()
                    && site.continuation.rva == call.continuation
                    && call.site.checked_add(site.instruction_len.into())
                        == Some(call.continuation) =>
            {
                cfg::Origin::Runtime
            }
            Exit::UnknownTarget { site }
                if inferred
                    && site.frontier.kind == FrontierKind::InferredEntry
                    && site.frontier.transfer == Transfer::DirectCall
                    && matches!(site.frontier.target, TargetExpr::Rva{rva} if rva==target)
                    && site.frontier.continuation_rva == Some(call.continuation) =>
            {
                cfg::Origin::LeafCandidate
            }
            _ => return Err("unexpanded_call"),
        };
        let callee = self.get(a, target).ok_or("callee_unavailable")?;
        if callee.origin != expected
            || callee.blocks.values().any(|b| {
                !matches!(
                    b.exit,
                    Exit::Jump { .. } | Exit::Branch { .. } | Exit::Return { .. }
                )
            })
        {
            return Err("open_callee");
        }
        let q = query(&caller, &callee, call.site, read).recognize();
        let cut = q.cut();
        let exits = enumerate_cut(&callee, None, cut);
        if exits.cut || !replay::covers_cut(&callee, None, &exits.paths, cut) {
            return Err("return_coverage");
        }
        // Every removed edge needs a separately checked loop theorem.
        // The replay checks its shape and permitted header operands again.
        if let Some((latch, header)) = cut
            && (exits.paths.iter().any(|r| r.blocks.contains(&latch))
                || !exits.paths.iter().any(|r| r.blocks.contains(&header)))
        {
            return Err("missing_induction");
        }

        let prefixes = routes(&caller, Some(call.site));
        let entry_error = if inferred {
            "inferred_boundary"
        } else if !prefixes.cut
            && safe_prefix(&caller, call.site)
            && replay::covers(&caller, Some(call.site), &prefixes.paths)
        {
            match prove(
                q,
                &prefixes.paths,
                &exits.paths,
                Scope::Entry,
                &mut self.dependency_work,
            ) {
                Ok(v) => return Ok(v),
                Err(reason) => reason,
            }
        } else {
            "unproved_prefix"
        };
        // The containing basic block has one entry and ends with the exact
        // verified call. Quantify over *all* incoming machine states there,
        // including later loop iterations and states after unknown calls.
        let one = Route::start(at);
        let mut result = prove(
            q,
            &[one],
            &exits.paths,
            Scope::Block,
            &mut self.dependency_work,
        )?;
        result["entry_blocker"] = json!(entry_error);
        Ok(result)
    }
}

// Reject escapes before the first visit, even on side paths omitted by
// reverse reachability. Unknown jumps could otherwise hide a path back.
fn safe_prefix(f: &Function, site: u32) -> bool {
    crate::ir::dataflow::closure(vec![f.range.begin_rva], |at, todo| {
        let b = &f.blocks[&at];
        if b.exit_rva != site {
            if !matches!(
                b.exit,
                Exit::Jump { .. } | Exit::Branch { .. } | Exit::Return { .. }
            ) {
                return None;
            }
            todo.extend(b.exit.edges(None).map(|e| e.rva));
        }
        Some(())
    })
    .is_some()
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Scope {
    Entry,
    Block,
    Effects,
}

pub(super) fn prove(
    q: Query<'_>,
    prefixes: &[Route],
    exits: &[Route],
    scope: Scope,
    work: &mut usize,
) -> Check<Json> {
    let effects = scope == Scope::Effects;
    let pairs = prefixes.len() * exits.len();
    if !effects && (pairs == 0 || pairs > PAIRS) {
        return Err("pair_budget");
    }
    let mut cases = vec![];
    let mut inputs = BTreeSet::new();
    let mut memory = false;
    let mut sites = BTreeSet::new();
    let mut nodes = 0;
    let mut independent = 0;
    let mut unresolved = 0;
    let mut common: Option<Bits> = None;
    let mut local = 0;
    let mut transfers = BTreeSet::new();
    let mut pending = BTreeSet::new();
    for before in prefixes {
        for after in exits {
            let cost = q.cost(before, after);
            if cost > STEPS || local + cost > 32_768 || *work + cost > 16_000_000 {
                return Err(if effects {
                    "effect_budget"
                } else {
                    "slice_budget"
                });
            }
            *work += cost;
            local += cost;
            let proof = circuit::construct(q, before, after, effects).map_err(|e| {
                if effects {
                    e.reason
                } else {
                    "unsupported_dependency"
                }
            })?;
            let checked = match scope {
                Scope::Entry => replay::check(q, before, after, &proof),
                Scope::Block => replay::check_block(q, before, after, &proof),
                Scope::Effects => replay::check_effects(q, before, after, &proof),
            }
            .ok_or(if effects {
                "effect_replay_rejected"
            } else {
                "slice_rejected"
            })?;
            if !checked.complete {
                return Err("unverified_guard_or_effect");
            }
            let mut needs = BTreeSet::new();
            proof.record_inputs(&mut inputs, &mut memory, |n| match *n {
                Node::Compute { site, .. } => {
                    sites.insert(site);
                }
                Node::Transfer { site, location, .. } if effects => {
                    transfers.insert((site, location));
                }
                _ if effects => needs.extend(n.requirement()),
                _ => {}
            });
            if checked.excluded.is_none() {
                common = Some(common.map_or(checked.bits, |prior| prior.merge(checked.bits)));
                if needs.is_empty() {
                    independent += 1;
                } else {
                    unresolved += 1;
                    pending.extend(needs.iter().copied());
                }
            }
            nodes += proof.nodes.len();
            let mut case = json!({"prefix":before,"return_path":after,"excluded":checked.excluded,"bits":checked.bits,"proof":proof});
            if effects {
                let calls: Vec<_> = after
                    .blocks
                    .iter()
                    .filter_map(|at| {
                        let b = &q.callee.blocks[at];
                        effects::continuation(b).map(|_| b.exit_rva)
                    })
                    .collect();
                case["nested_calls"] = json!(calls);
                case["requires"] = json!(needs);
            }
            cases.push(case);
        }
    }
    let before = &prefixes[0];
    if !effects {
        let bits = common.ok_or("no_feasible_result")?;
        let scope = if q.callee.origin == cfg::Origin::LeafCandidate {
            "inferred_leaf_block"
        } else if scope == Scope::Block {
            "call_block"
        } else {
            "caller_entry"
        };
        return Ok(
            json!({"method":"ssa_dependency_v1","scope":scope,"origin":prefixes[0].blocks[0],
        "target_origin":q.callee.origin,
        "assumption":"Assumes the stated callee boundary and input state, and fault-free normal return. No claim about reachability, identity or other effects.",
        "site":q.site,"target":q.callee.range.begin_rva,"location":q.read.location,"mask":q.read.mask,
        "inputs":inputs,"memory_input":memory,"definition_sites":sites,
        "pairs":pairs,"nodes":nodes,"common_bits":bits,"cases":cases}),
        );
    }
    let bits = common.ok_or("all_routes_excluded")?;
    let mut result = json!({"method":"ssa_call_effects_v1","origin":before.blocks[0],
        "original_blocker":"unexpanded_call","entry_blocker":"wrapper_block_scope",
        "assumption":"Given the call-block inputs and normal returns. Each nested call replaces memory and all registers except explicitly proved transfers. Required post-call values remain unknown.",
        "site":q.site,"target":q.callee.range.begin_rva,"target_origin":q.callee.origin,
        "location":q.read.location,"mask":q.read.mask,"inputs":inputs,"memory_input":memory,
        "definition_sites":sites,"pairs":cases.len(),"nodes":nodes,"common_bits":bits,
        "independent_routes":independent,"open_routes":unresolved,"requires":pending,
        "transfers":transfers});
    if unresolved == 0 {
        result["scope"] = json!("composed_call_block");
    } else {
        result["blocked"] = json!(if independent == 0 {
            "live_call_effect"
        } else {
            "partial_call_effect"
        });
    }
    // Do not duplicate large unresolved graphs for opaque pass-throughs.
    if independent > 0 {
        result["cases"] = Json::Array(cases);
    }
    Ok(result)
}
