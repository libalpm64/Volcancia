//! Site-bound expression composition. References point into the same
//! immutable survey, never into an external rule file or another image.
//! A verified_call evaluates the child in a fresh node namespace, binding
//! its inputs to the parent's state at the START of the child's call block.
use super::*;
use circuit::{Node, Proof, key};
use std::sync::Arc;
#[path = "compose_computed.rs"]
mod computed;
#[path = "compose_library.rs"]
mod library;
#[path = "compose_returns.rs"]
mod returns;

pub(super) type Request<'a> = (usize, u32, &'a uses::Call, &'a uses::Read);
type Sources = BTreeMap<(u32, u32, Location), Source>;
const LIMIT: usize = 4_000_000;

#[derive(Clone)]
struct Source {
    index: usize,
    owner: u32,
    site: u32,
    target: u32,
    origin: u32,
    location: Location,
    inputs: BTreeSet<Location>,
    memory: bool,
    level: usize,
    conditional: bool,
}

impl Source {
    fn reference(&self, regs: &Bindings, memory: Value) -> Option<Json> {
        let mut args = Bindings::new();
        for &loc in &self.inputs {
            args.insert(loc, *regs.get(&loc)?);
        }
        Some(
            json!({"kind":"verified_call","use_index":self.index,"owner":self.owner,
            "site":self.site,"target":self.target,"origin":self.origin,"location":self.location,
            "width":self.location.ty().bits(),"arguments":args,
            "memory":self.memory.then_some(memory),"level":self.level}),
        )
    }
}

fn inputs(proof: &Proof, out: &mut Source) {
    proof.record_inputs(&mut out.inputs, &mut out.memory, |_| {});
}

struct Context {
    caller: Arc<Root>,
    callee: Arc<Root>,
    before: Route,
    after: Vec<Route>,
}

impl Cache {
    fn context(&mut self, a: &Analyzer<'_>, (_, owner, call, _): Request<'_>) -> Option<Context> {
        let caller = self.get(a, owner)?;
        let callee = self.get(a, call.entry?)?;
        let (origin, b) = caller.site(call.site)?;
        if effects::continuation(b)?.rva != call.continuation {
            return None;
        }
        let paths = covered(&callee)?;
        Some(Context {
            caller,
            callee,
            before: Route::start(origin),
            after: paths.paths,
        })
    }
}

pub(super) fn read_full(read: &uses::Read) -> uses::Read {
    uses::Read {
        location: read.location,
        mask: read.location.ty().mask(),
        at: read.at,
        role: read.role,
        instruction: read.instruction.clone(),
        branch: None,
    }
}

fn source(ctx: &Context, (index, owner, call, read): Request<'_>, level: usize) -> Source {
    Source {
        index,
        owner,
        origin: ctx.before.blocks[0],
        site: call.site,
        target: ctx.callee.range.begin_rva,
        location: read.location,
        inputs: BTreeSet::new(),
        memory: false,
        level,
        conditional: false,
    }
}

// The earlier mask describes only the first explicit use. Recheck the
// whole SSA result and compare it to the exact graph the link will use.
fn seed(ctx: &Context, req: Request<'_>, saved: &Json) -> Option<Source> {
    let mut out = source(ctx, req, 0);
    let read = read_full(req.3);
    let q = query(&ctx.caller, &ctx.callee, out.site, &read);
    let cases = saved["cases"].as_array()?;
    if cases.len() != ctx.after.len() {
        return None;
    }
    let mut valid = false;
    for (path, case) in ctx.after.iter().zip(cases) {
        let p = circuit::construct(q, &ctx.before, path, true).ok()?;
        let v = replay::check_effects(q, &ctx.before, path, &p)?;
        if !v.complete
            || case["proof"] != json!(p)
            || case["return_path"] != json!(path)
            || case["excluded"] != json!(v.excluded)
        {
            return None;
        }
        if v.excluded.is_some() {
            continue;
        }
        if p.nodes
            .values()
            .any(|n| matches!(n, Node::PostRegister { .. } | Node::PostMemory { .. }))
        {
            return None;
        }
        valid = true;
        inputs(&p, &mut out);
    }
    valid.then_some(out)
}

fn at_start(q: Query<'_>, path: &Route, step: usize, child: &Source) -> Option<(Bindings, Value)> {
    let at = path.blocks[step];
    let b = q.callee.blocks.get(&at)?;
    let Exit::UnknownTarget { site } = &b.exit else {
        return None;
    };
    if child.owner != q.callee.range.begin_rva
        || child.origin != at
        || child.site != b.exit_rva
        || site.frontier.kind != FrontierKind::DepthLimit
        || site.frontier.transfer != Transfer::DirectCall
        || !matches!(site.frontier.target,TargetExpr::Rva{rva} if rva==child.target)
        || effects::continuation(b)?.rva != *path.blocks.get(step + 1)?
    {
        return None;
    }
    let regs = b.params.iter().map(|(&loc, &v)| (loc, key(1, v))).collect();
    let mut memory = circuit::PUSH;
    if child.memory {
        for (i, prev) in path.blocks[..step].iter().enumerate() {
            let block = &q.callee.blocks[prev];
            for d in &block.definitions {
                match d.op {
                    atomic_access!() | Op::LFence => return None,
                    Op::Store { .. } => memory = key(1, d.value),
                    _ => {}
                }
            }
            if effects::continuation(block).is_some() {
                memory = effects::post_memory(i);
            }
        }
    }
    Some((regs, memory))
}

// Keep source graphs shared instead of multiplying the parent's return
// paths by all combinations of child paths. A link is lazy and guarded.
fn bind(
    ctx: &Context,
    req: Request<'_>,
    sources: &Sources,
    level: usize,
    work: &mut usize,
) -> Option<(Json, Option<Source>)> {
    let mut out = source(ctx, req, level);
    let read = read_full(req.3);
    let q = query(&ctx.caller, &ctx.callee, out.site, &read);
    let mut cases = Vec::new();
    let mut remaining = BTreeSet::new();
    let mut linked = BTreeSet::new();
    let mut all = BTreeSet::new();
    let mut free = 0usize;
    for path in &ctx.after {
        let charge = q.cost(&ctx.before, path);
        *work = work.checked_sub(charge)?;
        let mut proof = circuit::construct(q, &ctx.before, path, true).ok()?;
        let checked = replay::check_effects(q, &ctx.before, path, &proof)?;
        if !checked.complete {
            return None;
        }
        if checked.excluded.is_some() {
            continue;
        }
        let mut replaced = BTreeMap::new();
        let mut extra = BTreeSet::new();
        // Earlier call results can be demanded by later bindings. Process
        // them in reverse program order so every new root is checked too.
        for step in (0..path.blocks.len()).rev() {
            let site = q.callee.blocks[&path.blocks[step]].exit_rva;
            let found: Vec<_> = proof
                .nodes
                .iter()
                .filter_map(|(&id, n)| {
                    let Node::PostRegister { site: s, location } = *n else {
                        return None;
                    };
                    if s != site {
                        return None;
                    }
                    Some((id, sources.get(&(out.target, site, location))?))
                })
                .collect();
            for (id, child) in found {
                if child.level >= level || child.index == out.index {
                    return None;
                }
                let (regs, mem) = at_start(q, path, step, child)?;
                let mut link = child.reference(&regs, mem)?;
                if child.conditional {
                    link["kind"] = json!("computed_call");
                    out.conditional = true;
                }
                for loc in &child.inputs {
                    extra.insert(regs[loc]);
                }
                if child.memory {
                    extra.insert(mem);
                }
                *work = work.checked_sub(charge)?;
                proof = circuit::with_roots(
                    q,
                    &ctx.before,
                    path,
                    true,
                    &extra.iter().copied().collect::<Vec<_>>(),
                )
                .ok()?;
                let replayed = replay::check_effects(q, &ctx.before, path, &proof)?;
                if !replayed.complete || replayed.excluded.is_some() {
                    return None;
                }
                replaced.insert(id, link);
                linked.insert((site, child.location));
                all.insert(child.index);
            }
        }
        let needs: BTreeSet<_> = proof
            .nodes
            .iter()
            .filter(|(id, _)| !replaced.contains_key(*id))
            .filter_map(|(_, n)| n.requirement())
            .collect();
        inputs(&proof, &mut out);
        if needs.is_empty() {
            free += 1;
        }
        remaining.extend(needs.iter().copied());
        let mut graph = json!(proof);
        for (v, link) in replaced {
            graph["nodes"][v.0.to_string()] = link;
        }
        cases.push(json!({"return_path":path,"requires":needs,"proof":graph}));
    }
    if linked.is_empty() {
        return None;
    }
    let full = remaining.is_empty() && !out.conditional;
    let report = json!({"method":"ssa_composition_v1","origin":out.origin,"level":level,
        "source_uses":all,"substitutions":linked,"remaining":remaining,
        "independent_routes":free,"all_routes_independent":full,"inputs":out.inputs,
        "memory_input":out.memory,"cases":cases});
    Some((report, full.then_some(out)))
}

// Rebuild just the live continuation. Post-call memory and all other
// registers remain fresh, including ABI nonvolatile registers.
fn consumer(ctx: &Context, src: &Source, req: Request<'_>) -> Option<Json> {
    let block = ctx.caller.blocks.get(&req.2.continuation)?;
    let param = block.params.get(&src.location)?;
    let id = |v| key(1, v);
    let root = id(*param);
    let mut nodes = BTreeMap::new();
    let mut text = BTreeMap::new();
    for (&loc, &v) in &block.params {
        nodes.insert(
            id(v),
            Node::PostRegister {
                site: src.site,
                location: loc,
            },
        );
        text.insert(
            id(v),
            if loc == src.location {
                format!("return({:#x})", src.target)
            } else {
                format!("post.{loc}")
            },
        );
    }
    let mut memory = effects::post_memory(0);
    nodes.insert(memory, Node::PostMemory { site: src.site });
    let mut live = BTreeSet::from([root]);
    let mut fallback = None;
    for d in block.definitions.iter().take(STEPS) {
        let mut op = d.op;
        match &mut op {
            Op::LFence | atomic_access!() => break,
            Op::Load { forwarded_from, .. } => *forwarded_from = None,
            Op::Undefined | Op::KnownPrefix { .. } | Op::Divide { .. } => continue,
            _ => {}
        }
        let v = id(d.value);
        let mut args = Vec::new();
        let mut derived = false;
        op.operands(|a| {
            *a = id(*a);
            derived |= live.contains(a);
            args.push(text.get(a).map(String::as_str).unwrap_or("?"));
        });
        let label = if let Op::Constant { bits } = op {
            format!("{bits:#x}")
        } else {
            outputs::display_op(op, d.ty, d.rva, &args)
                .filter(|s| s.len() <= 320)
                .unwrap_or_else(|| format!("v{}", v.0))
        };
        text.insert(v, label);
        if derived {
            live.insert(v);
            if d.rva == req.3.at && (fallback.is_none() || d.ty != Type::I1) {
                fallback = Some(v);
            }
        }
        nodes.insert(
            v,
            Node::Compute {
                site: d.rva,
                ty: d.ty,
                op,
                memory: op.is_memory_effect().then_some(memory),
            },
        );
        if matches!(op, Op::Store { .. }) {
            memory = v;
        }
    }
    let (result, site, kind, edges) = match &block.exit {
        Exit::Branch {
            condition,
            taken,
            otherwise,
        } if live.contains(&id(*condition)) => (
            id(*condition),
            block.exit_rva,
            "branch",
            json!({"taken":taken.rva,"otherwise":otherwise.rva}),
        ),
        _ => (fallback?, req.3.at, "calculation", Json::Null),
    };
    let mut proof = BTreeMap::new();
    let mut needed = BTreeSet::new();
    crate::ir::dataflow::closure(vec![result], |v, stack| {
        if proof.len() >= NODES {
            return None;
        }
        let n = nodes.get(&v)?;
        n.visit(|x| stack.push(x));
        if v != root
            && let Some((_, location)) = n.requirement()
        {
            needed.insert(location);
        }
        proof.insert(v, json!(n));
        Some(())
    })?;
    if !proof.contains_key(&root) {
        return None;
    }
    let mut regs = Bindings::new();
    for (i, &location) in src.inputs.iter().enumerate() {
        let v = key(0, Value(i as u32));
        proof.insert(v, json!(Node::Input { location }));
        regs.insert(location, v);
    }
    if src.memory {
        proof.insert(circuit::MEM, json!(Node::Memory));
    }
    proof.insert(root, src.reference(&regs, circuit::MEM)?);
    Some(
        json!({"origin":src.origin,"kind":kind,"site":site,"expression":text[&result],
        "edges":edges,"other_post_state":needed,
        "proof":{"nodes":proof,"result":result,"guards":[]}}),
    )
}

impl Cache {
    pub(in super::super) fn compose_callers(
        &mut self,
        a: &Analyzer<'_>,
        requests: &[Request<'_>],
        uses: &mut [Json],
        body: &mut String,
    ) -> Result<(Json, Json)> {
        let mut sources = Sources::new();
        let mut consumers = BTreeMap::<String, usize>::new();
        let mut open = Vec::new();
        let mut checked = 0;
        let mut work = LIMIT;
        for &req in requests {
            let (idx, owner, call, read) = req;
            let saved = &uses[idx]["dependency_check"];
            if saved["scope"] != "composed_call_block" {
                open.push(req);
                continue;
            }
            let Some(ctx) = self.context(a, req) else {
                continue;
            };
            let Some(src) = seed(&ctx, req, saved) else {
                continue;
            };
            checked += 1;
            if let Some(report) = consumer(&ctx, &src, req) {
                *consumers
                    .entry(report["kind"].as_str().unwrap().into())
                    .or_default() += 1;
                writeln!(
                    body,
                    "  call {:#x} in {owner:#x} feeds {} at {:#x}   {}",
                    call.site,
                    report["kind"].as_str().unwrap(),
                    report["site"].as_u64().unwrap(),
                    report["expression"].as_str().unwrap()
                )?;
                uses[idx]["consumer"] = report;
            }
            sources.insert((owner, call.site, read.location), src);
        }
        let mut linked = BTreeSet::new();
        let mut resolved = BTreeSet::new();
        let mut rounds = 0;
        for level in 1..=8 {
            let mut next = vec![];
            for &req in &open {
                let (idx, owner, call, read) = req;
                if resolved.contains(&idx) {
                    continue;
                }
                let target = call.entry.unwrap();
                let needs = uses[idx]["dependency_check"]["requires"]
                    .as_array()
                    .unwrap();
                if !needs.iter().any(|pair| {
                    pair[0].as_u64().is_some_and(|s| {
                        sources.iter().any(|(&(f, at, l), src)| {
                            f == target
                                && u64::from(at) == s
                                && src.level + 1 == level
                                && pair[1] == json!(l)
                        })
                    })
                }) {
                    continue;
                }
                let Some(ctx) = self.context(a, req) else {
                    continue;
                };
                let Some((report, new)) = bind(&ctx, req, &sources, level, &mut work) else {
                    continue;
                };
                linked.insert(idx);
                rounds = level;
                uses[idx]["composition"] = report;
                if let Some(src) = new {
                    resolved.insert(idx);
                    if let Some(report) = consumer(&ctx, &src, req) {
                        uses[idx]["consumer"] = report;
                    }
                    writeln!(
                        body,
                        "  call {:#x} in {owner:#x}   composed {} at depth {level}, independent on all modeled routes",
                        call.site, read.location
                    )?;
                    next.push(((owner, call.site, read.location), src));
                }
            }
            if next.is_empty() {
                break;
            }
            sources.extend(next);
        }
        let computed = self.computed_returns(a, requests, uses, body, sources)?;
        Ok((
            json!({"checked_sources":checked,"source_consumers":consumers,"linked_reads":linked.len(),
            "independent_reads":resolved.len(),"rounds":rounds,"work":LIMIT-work}),
            computed,
        ))
    }
}
