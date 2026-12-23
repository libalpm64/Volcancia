//! Resolve RAX dependencies even when the first read is beyond a jump.
//! This separate table only holds conditional, caller-independent slices.
//! It cannot supply a strict return certificate.
use super::*;

const MAX_SITES: usize = 256;

fn direct(b: &Block, transfer: Transfer) -> Option<u32> {
    let Exit::UnknownTarget { site } = &b.exit else {
        return None;
    };
    if site.condition.is_some()
        || site.otherwise.is_some()
        || site.frontier.site_rva != b.exit_rva
        || site.frontier.transfer != transfer
    {
        return None;
    }
    match transfer {
        Transfer::DirectCall if site.frontier.kind == FrontierKind::DepthLimit => {
            effects::continuation(b)?;
        }
        Transfer::DirectJump
            if site.frontier.kind == FrontierKind::CrossRange
                && site.continuation.is_none()
                && site.frontier.continuation_rva.is_none() => {}
        _ => return None,
    }
    match site.frontier.target {
        TargetExpr::Rva { rva } => Some(rva),
        _ => None,
    }
}

// The local projection ends *before* a terminal transfer. Expose the jump's
// input bindings as output roots on a private view so ordinary route counting
// and SSA replay can check them. No return, stack push or pop is simulated.
fn endpoints(root: &Root) -> Option<(Root, BTreeMap<u32, u32>)> {
    let mut f = root.f.clone();
    let mut tails = BTreeMap::new();
    for (&at, b) in &mut f.blocks {
        match &b.exit {
            Exit::Return { .. } | Exit::Jump { .. } | Exit::Branch { .. } => {}
            Exit::Call { .. } | Exit::UnknownTarget { .. }
                if effects::continuation(b).is_some() => {}
            Exit::UnknownTarget { site } => {
                tails.insert(at, direct(b, Transfer::DirectJump)?);
                b.exit = Exit::Return {
                    outputs: site.inputs.clone(),
                };
            }
            _ => return None,
        }
    }
    Some((
        Root {
            calls: flow::calls::summarize(&f),
            f,
        },
        tails,
    ))
}

fn slice(
    caller: &Root,
    callee: &Root,
    origin: u32,
    users: &[usize],
    budget: &mut usize,
) -> Option<Json> {
    let site = caller.blocks.get(&origin)?.exit_rva;
    let before = Route::start(origin);
    let (view, tails) = endpoints(callee)?;
    let paths = routes(&view, None);
    if paths.cut || paths.paths.is_empty() || !replay::covers(&view, None, &paths.paths) {
        return None;
    }
    let mut cases = Vec::new();
    let mut dependencies = BTreeSet::new();
    for path in paths.paths {
        let at = *path.blocks.last()?;
        let b = &callee.blocks[&at];
        let tail = tails.get(&at);
        let read = uses::Read {
            location: if tail.is_some() {
                Location::Rcx
            } else {
                Location::Rax
            },
            mask: u64::MAX,
            at: b.exit_rva,
            instruction: String::new(),
            role: "data",
            branch: None,
        };
        let q = query(caller, &view, site, &read);
        *budget = budget.checked_sub(q.cost(&before, &path))?;
        let mut args = Bindings::new();
        if let Some(&target) = tail {
            if direct(b, Transfer::DirectJump)? != target {
                return None;
            }
            let Exit::UnknownTarget { site } = &b.exit else {
                return None;
            };
            for loc in [Location::Rcx, Location::Rdx, Location::Rsp] {
                args.insert(loc, key(1, *site.inputs.get(&loc)?));
            }
        }
        let roots: Vec<_> = args.values().copied().collect();
        let proof = circuit::with_roots(q, &before, &path, true, &roots).ok()?;
        let checked = replay::check_effects(q, &before, &path, &proof)?;
        if !checked.complete {
            return None;
        }
        let mut needs = BTreeSet::new();
        for n in proof.nodes.values() {
            match n {
                // The expressions are shared by target, including tail entry.
                // No assumption that entry registers/stack/memory are the same.
                Node::Memory
                | Node::Input { .. }
                | Node::Argument { .. }
                | Node::Stack { .. }
                | Node::Push { .. } => return None,
                _ => needs.extend(n.requirement()),
            }
        }
        if let Some(&target) = tail {
            dependencies.insert(target);
        }
        cases.push(
            json!({"path":path,"proof":proof,"requires":needs,"exit":b.exit_rva,
            "excluded":checked.excluded,"tail_target":tail,"tail_inputs":args}),
        );
    }
    Some(
        json!({"owner":caller.range.begin_rva,"site":site,"target":callee.range.begin_rva,
        "location":"rax","consumers":users,"strict_closure":false,"cases":cases,"dependencies":dependencies}),
    )
}

impl Cache {
    pub(in crate::ir::investigation::survey) fn return_edges(
        &mut self,
        a: &Analyzer<'_>,
        uses: &[Json],
        body: &mut String,
    ) -> Result<Json> {
        let mut demand = BTreeMap::<(u32, u32), BTreeSet<usize>>::new();
        for (i, u) in uses.iter().enumerate() {
            let Some(frontier) = u["computed_return"]["frontier"].as_array() else {
                continue;
            };
            for req in frontier {
                if req[2] == "rax"
                    && req[0].as_array().is_some_and(Vec::is_empty)
                    && let (Some(owner), Some(site)) = (u["callee"].as_u64(), req[1].as_u64())
                {
                    demand
                        .entry((owner as u32, site as u32))
                        .or_default()
                        .insert(i);
                }
            }
        }
        let mut budget = LIMIT;
        let mut models = Vec::new();
        for (&(owner, site), users) in demand.iter().take(MAX_SITES) {
            let Some(caller) = self.get(a, owner) else {
                continue;
            };
            let Some((origin, b)) = caller.site(site) else {
                continue;
            };
            let Some(target) = direct(b, Transfer::DirectCall) else {
                continue;
            };
            let Some(callee) = self.get(a, target) else {
                continue;
            };
            if let Some(model) = slice(
                &caller,
                &callee,
                origin,
                &users.iter().copied().collect::<Vec<_>>(),
                &mut budget,
            ) {
                models.push(model);
            }
        }
        // Only link to an independently checked target. Reject cycles, missing
        // targets and excessive depth instead of treating a jump as a return.
        let mut ready = BTreeMap::new();
        for level in 0..=6 {
            let mut next = BTreeMap::new();
            for m in &mut models {
                if m.get("level").is_some() {
                    continue;
                }
                let targets = m["dependencies"].as_array().unwrap();
                if targets
                    .iter()
                    .all(|v| ready.contains_key(&v.as_u64().unwrap()))
                {
                    m["level"] = json!(level);
                    next.insert(m["target"].as_u64().unwrap(), level);
                }
            }
            if next.is_empty() {
                break;
            }
            ready.extend(next);
        }
        models.retain(|m| m.get("level").is_some());
        for m in &models {
            writeln!(
                body,
                "  call {:#x}   conditional RAX via {:#x}, {} checked routes, {} dependent reads",
                m["site"].as_u64().unwrap(),
                m["target"].as_u64().unwrap(),
                m["cases"].as_array().unwrap().len(),
                m["consumers"].as_array().unwrap().len()
            )?;
        }
        Ok(
            json!({"schema":"volcanica.return_edges.x64.v1","requested":demand.len(),
            "work":LIMIT-budget,"models":models,
            "scope":"Normal returns conditional on per-invocation post-call states. On a tail edge proof.result is RCX, not RAX. Evaluate the linked target in its own frame without a call push."}),
        )
    }
}
