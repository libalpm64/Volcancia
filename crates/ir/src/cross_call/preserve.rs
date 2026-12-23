//! Post-call facts scoped to one composed path. No calling-convention defaults.
//! Offsets use the caller's RSP immediately before the selected CALL.
use super::*;

type State = BTreeMap<Location, (Fact, Option<Location>)>;

#[path = "transitive.rs"]
mod transitive;

#[derive(Default, Clone)]
struct Footprint {
    bytes: BTreeSet<i64>,
    unknown: bool,
}

impl Footprint {
    fn store(&mut self, at: Option<i64>, count: u8) {
        if let Some(at) = at {
            self.bytes
                .extend((0..count).map(|i| at.wrapping_add(i.into())));
        } else {
            self.unknown = true;
        }
    }
    fn untouched(&self, at: i64, count: u8) -> bool {
        !self.unknown && (0..count).all(|i| !self.bytes.contains(&at.wrapping_add(i.into())))
    }
}

#[derive(Default)]
struct Frame {
    machine: Machine,
    has_store: bool,
    // An identity may survive a block parameter or a complete spill/reload.
    origins: HashMap<Value, Location>,
    writes: Footprint,
}

impl Frame {
    fn block(&mut self, b: &Block, args: &State) -> Option<()> {
        self.machine.track_slots = true;
        for (&loc, &v) in &b.params {
            let (fact, origin) = args.get(&loc).copied().unwrap_or((unknown(loc.ty()), None));
            if fact.ty != loc.ty() {
                return None;
            }
            self.machine.facts.insert(v, fact);
            if let Some(src) = origin {
                self.origins.insert(v, src);
            }
        }
        for d in &b.definitions {
            let op = if effects::zero_idiom(b, d) {
                Op::Constant { bits: 0 }
            } else {
                d.op
            };
            let mut origin = None;
            match op {
                Op::LFence | atomic_access!() => return None,
                Op::Store {
                    address, source, ..
                } => {
                    self.has_store = true;
                    self.writes
                        .store(self.machine.facts.get(&address)?.offset, d.ty.bits() / 8);
                    origin = self.origins.get(&source).copied();
                }
                Op::Load { address, .. } => {
                    if let Some(at) = self.machine.facts.get(&address)?.offset
                        && let Some(&(writer, 0, _)) = self.machine.bytes.get(&at)
                        && self.machine.facts.get(&writer)?.ty == d.ty
                        && (1..d.ty.bits() / 8).all(|i| {
                            self.machine
                                .bytes
                                .get(&at.wrapping_add(i.into()))
                                .is_some_and(|&(w, j, _)| w == writer && i == j)
                        })
                    {
                        origin = self.origins.get(&writer).copied();
                    }
                }
                _ => {}
            }
            let fact = match op {
                Op::Undefined | Op::KnownPrefix { .. } | Op::Divide { .. } => unknown(d.ty),
                _ => self.machine.step(d.value, op, d)?,
            };
            self.machine.facts.insert(d.value, fact);
            if let Some(src) = origin {
                self.origins.insert(d.value, src);
            }
        }
        Some(())
    }

    fn state(&self, edge: &Bindings) -> State {
        edge.iter()
            .filter_map(|(&loc, &v)| {
                Some((
                    loc,
                    (*self.machine.facts.get(&v)?, self.origins.get(&v).copied()),
                ))
            })
            .collect()
    }
    fn opaque(&mut self) {
        self.writes.unknown = true;
        self.machine.bytes.clear();
    }
}

fn unknown(ty: Type) -> Fact {
    Fact {
        ty,
        bits: Bits::default(),
        offset: None,
    }
}

fn direct(b: &Block) -> Option<(u32, &Bindings)> {
    effects::continuation(b)?;
    match &b.exit {
        Exit::Call { site } => Some((site.target_rva, &site.inputs)),
        Exit::UnknownTarget { site }
            if site.frontier.transfer == Transfer::DirectCall
                && site.frontier.kind == FrontierKind::DepthLimit =>
        {
            let TargetExpr::Rva { rva } = site.frontier.target else {
                return None;
            };
            Some((rva, &site.inputs))
        }
        _ => None,
    }
}

// Recover stack pointers passed in other registers as well as the actual
// SP. No equality between distinct unknown pointers is assumed.
fn arguments(b: &Block, inputs: &Bindings) -> Option<State> {
    let initial = b
        .params
        .keys()
        .map(|&loc| (loc, (Fact::input(loc), None)))
        .collect();
    let mut frame = Frame::default();
    frame.block(b, &initial)?;
    let mut args = frame.state(inputs);
    let sp = args.get(&Location::Rsp)?.0.offset;
    for (&loc, (fact, id)) in &mut args {
        *id = Some(loc);
        fact.offset = if loc == Location::Rsp {
            // The child's entry SP has already moved by the implicit push.
            fact.bits = Bits::default();
            *id = None;
            Some(-8)
        } else {
            fact.offset
                .zip(sp)
                .map(|(offset, sp)| offset.wrapping_sub(sp))
        };
    }
    Some(args)
}

struct Outcome {
    path: Route,
    post: State,
    writes: Footprint,
    opaque: Vec<u32>,
    push_only: bool,
}

fn interpret(f: &Function, path: Route, mut args: State) -> Option<Outcome> {
    let mut frame = Frame::default();
    frame.writes.store(Some(-8), 8); // implicit return address
    let mut opaque = vec![];
    for (i, at) in path.blocks.iter().enumerate() {
        let b = &f.blocks[at];
        frame.block(b, &args)?;
        if let Exit::Return { outputs } = &b.exit {
            let mut post = frame.state(outputs);
            let (rsp, id) = post.get_mut(&Location::Rsp)?;
            rsp.offset = rsp.offset.map(|x| x.wrapping_add(8));
            rsp.bits = Bits::default();
            *id = (rsp.offset == Some(0)).then_some(Location::Rsp);
            return Some(Outcome {
                path,
                post,
                push_only: !frame.has_store && !frame.writes.unknown,
                writes: frame.writes,
                opaque,
            });
        }
        let edge = b.exit.edges(None).nth(*path.arms.get(i)?)?;
        if effects::continuation(b).is_some() {
            frame.opaque();
            opaque.push(b.exit_rva);
            args.clear();
        } else {
            args = frame.state(&edge.arguments);
        }
    }
    None
}

struct Plan {
    target: u32,
    inputs: Bindings,
    outcomes: Vec<Outcome>,
}

impl Cache {
    fn return_plan(
        &mut self,
        a: &Analyzer<'_>,
        b: &Block,
        budget: &mut usize,
    ) -> Result<Plan, &'static str> {
        let (target, inputs) = direct(b).ok_or("opaque_target")?;
        let f = self.get(a, target).ok_or("unavailable_target")?;
        if f.origin != cfg::Origin::Runtime
            || f.blocks.values().any(|block| {
                !matches!(
                    block.exit,
                    Exit::Return { .. } | Exit::Jump { .. } | Exit::Branch { .. }
                ) && effects::continuation(block).is_none()
            })
        {
            return Err("open_control_flow");
        }
        let paths = routes(&f, None);
        if paths.cut || !covers(&f, None, &paths.paths) {
            return Err("incomplete_coverage");
        }
        let args = arguments(b, inputs).ok_or("unsupported_inputs")?;
        let mut outcomes = vec![];
        for path in paths.paths {
            charge(&f, &path.blocks, budget).ok_or("work_limit")?;
            outcomes.push(interpret(&f, path, args.clone()).ok_or("unsupported_effect")?);
        }
        Ok(Plan {
            target,
            inputs: inputs.clone(),
            outcomes,
        })
    }
}
fn charge(f: &Function, blocks: &[u32], budget: &mut usize) -> Option<()> {
    for at in blocks {
        *budget = budget.checked_sub(1 + f.blocks.get(at)?.definitions.len())?;
    }
    Some(())
}

// A register equality or a non-aliasing load becomes useful only if the
// state *before* this call can be named and replayed. Keep a delta against
// the original proof so readers can check both the old and the new slice.
#[derive(Default)]
struct Overlay {
    registers: BTreeMap<(u32, Location), (u32, Value)>,
    loads: BTreeMap<Value, Value>,
    // Only for nested expressions. Reconstruct the return-address push
    // when every compatible return has no other writes at all.
    pushes: BTreeMap<Value, (Value, Value, Value, u32, Value)>,
}

fn before_memory(f: &Function, path: &Route, step: usize) -> Option<Value> {
    let mut m = PUSH;
    for (i, at) in path.blocks[..=step].iter().enumerate() {
        let b = &f.blocks[at];
        for d in &b.definitions {
            match d.op {
                Op::LFence | atomic_access!() => return None,
                Op::Store { .. } => m = key(1, d.value),
                _ => {}
            }
        }
        if i < step && effects::continuation(b).is_some() {
            m = effects::post_memory(i);
        }
    }
    Some(m)
}

impl Overlay {
    fn apply(
        &self,
        q: Query<'_>,
        prefix: &Route,
        path: &Route,
        case: &Json,
        budget: &mut usize,
    ) -> Option<Json> {
        if self.registers.is_empty() && self.loads.is_empty() && self.pushes.is_empty() {
            return None;
        }
        charge(q.caller, &prefix.blocks, budget)?;
        charge(q.callee, &path.blocks, budget)?;
        let old = case["proof"]["nodes"].as_object()?;
        let mut roots: Vec<_> = old
            .keys()
            .map(|k| k.parse().ok().map(Value))
            .collect::<Option<_>>()?;
        roots.extend(self.registers.values().map(|&(_, v)| key(1, v)));
        roots.extend(self.loads.values().copied());
        for &(memory, sp, base, _, _) in self.pushes.values() {
            roots.extend([memory, sp, base]);
        }
        let mut p = circuit::with_roots(q, prefix, path, true, &roots).ok()?;
        let checked = check_effects(q, prefix, path, &p)?;
        if !checked.complete || checked.excluded.is_some() {
            return None;
        }
        for (&id, &(memory, caller_sp, image_base, continuation, at)) in &self.pushes {
            if !matches!(p.nodes.get(&id), Some(Node::PostMemory { .. }))
                || p.nodes.contains_key(&at)
            {
                return None;
            }
            p.nodes.insert(at, Node::Stack { caller_sp });
            p.nodes.insert(
                id,
                Node::Push {
                    memory,
                    at,
                    image_base,
                    continuation,
                },
            );
        }
        let mut todo = vec![p.result];
        todo.extend(p.guards.iter().map(|&(_, v, _)| v));
        let mut delta = BTreeMap::new();
        let mut remaining = BTreeSet::new();
        let live = crate::ir::dataflow::closure(todo, |id, todo| {
            let node = p.nodes.get_mut(&id)?;
            let saved = old.get(&id.0.to_string());
            if let Some(link) =
                saved.filter(|v| v["kind"] == "verified_call" || v["kind"] == "computed_call")
            {
                // Composition already verified this frame and its sources.
                for arg in link["arguments"].as_object()?.values() {
                    todo.push(Value(arg.as_u64()? as u32));
                }
                if let Some(mem) = link["memory"].as_u64() {
                    todo.push(Value(mem as u32));
                }
                return Some(());
            }
            match *node {
                Node::PostRegister { site, location } => {
                    if let Some(&(target, source)) = self.registers.get(&(site, location)) {
                        *node = Node::Transfer {
                            site,
                            target,
                            location,
                            source: key(1, source),
                        };
                    } else {
                        remaining.insert((site, Some(location)));
                    }
                }
                Node::PostMemory { site } => {
                    remaining.insert((site, None));
                }
                Node::Compute {
                    op: Op::Load { .. },
                    ref mut memory,
                    ..
                } => {
                    if let Some(&m) = self.loads.get(&id) {
                        *memory = Some(m);
                    }
                }
                _ => {}
            }
            node.visit(|v| todo.push(v));
            if saved != Some(&json!(&*node)) {
                delta.insert(id, json!(&*node));
            }
            Some(())
        })?;
        if delta.is_empty() {
            return None;
        }
        let remove: Vec<_> = old
            .keys()
            .filter_map(|s| s.parse().ok().map(Value))
            .filter(|id| !live.contains(id))
            .collect();
        Some(json!({"set":delta,"remove":remove,"remaining":remaining}))
    }
}

#[derive(Default)]
struct Counts {
    cases: usize,
    excluded: usize,
    any: bool,
    register: bool,
    memory: bool,
    common: usize,
}

// Follow this child's output through the actual continuation until the
// next call. Reject pairings only when a concrete guard contradicts the
// selected parent edge. An unknown comparison keeps the pairing live.
fn resume(
    f: &Function,
    parent: &Route,
    step: usize,
    out: &Outcome,
    case: &Json,
) -> Option<(Option<u32>, BTreeMap<Value, Json>)> {
    let mut frame = Frame::default();
    let mut state = out.post.clone();
    let mut loads = BTreeMap::new();
    let memory = effects::post_memory(step);
    for i in step + 1..parent.blocks.len() {
        let b = &f.blocks[&parent.blocks[i]];
        frame.block(b, &state)?;
        for d in &b.definitions {
            let Op::Load { address, .. } = d.op else {
                continue;
            };
            let id = key(1, d.value);
            let node = &case["proof"]["nodes"][id.0.to_string()];
            if node["memory"] != json!(memory) {
                continue;
            }
            let count = d.ty.bits() / 8;
            if let Some(offset) = frame.machine.facts.get(&address)?.offset
                && out.writes.untouched(offset, count)
            {
                loads.insert(id, json!({"load":d.rva,"offset":offset,"bytes":count}));
            }
        }
        if effects::continuation(b).is_some() || matches!(b.exit, Exit::Return { .. }) {
            break;
        }
        let arm = *parent.arms.get(i)?;
        if let Exit::Branch { condition, .. } = b.exit
            && let Some(value) = frame.machine.facts.get(&condition)?.bits.concrete(Type::I1)
            && (value != 0) != (arm == 0)
        {
            return Some((Some(b.exit_rva), BTreeMap::new()));
        }
        state = frame.state(&b.exit.edges(None).nth(arm)?.arguments);
    }
    Some((None, loads))
}

fn intersection<K: Ord + Clone, V: PartialEq + Clone>(
    maps: &mut Option<BTreeMap<K, V>>,
    now: &BTreeMap<K, V>,
) {
    if let Some(m) = maps {
        m.retain(|k, v| now.get(k) == Some(v));
    } else {
        *maps = Some(now.clone());
    }
}

struct Pair<'a> {
    f: &'a Function,
    route: &'a Route,
    step: usize,
    case: &'a Json,
    plan: &'a Plan,
}

impl Pair<'_> {
    fn check(
        &self,
        budget: &mut usize,
        counts: &mut Counts,
        overlay: &mut Overlay,
    ) -> Option<Json> {
        let Self {
            f,
            route,
            step,
            case,
            plan,
        } = *self;
        let site = f.blocks[&route.blocks[step]].exit_rva;
        let needs = case["requires"].as_array()?;
        let mut alternatives = vec![];
        let mut all_regs = None;
        let mut all_loads = None;
        let mut local = Counts::default();
        for out in &plan.outcomes {
            charge(f, &route.blocks[step + 1..], budget)?;
            let (excluded, loads) = resume(f, route, step, out, case)?;
            if let Some(guard) = excluded {
                local.excluded += 1;
                alternatives.push(json!({"path":out.path,"excluded_by":guard}));
                continue;
            }
            let mut preserved = BTreeMap::new();
            for (&loc, &(_, origin)) in &out.post {
                if origin == Some(loc)
                    && let Some(input) = plan.inputs.get(&loc)
                    && needs.contains(&json!([site, loc]))
                {
                    preserved.insert(loc, *input);
                }
            }
            local.register |= !preserved.is_empty();
            local.memory |= !loads.is_empty();
            intersection(&mut all_regs, &preserved);
            intersection(&mut all_loads, &loads);
            alternatives.push(json!({"path":out.path,"opaque_calls":out.opaque,
            "preserved":preserved,"loads_from_before":loads,
            "unknown_write":out.writes.unknown,"written_offsets":out.writes.bytes}));
        }
        let (Some(regs), Some(loads)) = (all_regs, all_loads) else {
            return None;
        };
        for (&loc, &src) in &regs {
            overlay.registers.insert((site, loc), (plan.target, src));
        }
        if !loads.is_empty()
            && let Some(m) = before_memory(f, route, step)
        {
            overlay.loads.extend(loads.keys().map(|&id| (id, m)));
        }
        let common = !regs.is_empty() || !loads.is_empty();
        counts.common += usize::from(common);
        counts.register |= local.register;
        counts.memory |= local.memory;
        counts.any |= local.register || local.memory;
        counts.cases += alternatives.len();
        counts.excluded += local.excluded;
        Some(
            json!({"site":site,"target":plan.target,"routes":alternatives,
        "common_registers":regs,"common_loads":loads}),
        )
    }
}

fn required_blocks<'a>(
    f: &'a Function,
    path: &'a Route,
    case: &'a Json,
) -> impl Iterator<Item = (usize, &'a Block)> {
    let requires = case["requires"].as_array();
    path.blocks
        .iter()
        .enumerate()
        .filter_map(move |(step, at)| {
            let b = &f.blocks[at];
            requires?
                .iter()
                .any(|pair| pair[0] == b.exit_rva)
                .then_some((step, b))
        })
}

impl Cache {
    fn preservation_context(
        &mut self,
        a: &Analyzer<'_>,
        f: &Function,
        entry: u32,
        site: u32,
    ) -> Option<(Routes, Arc<Root>, Route)> {
        let paths = covered(f)?;
        let caller = self.get(a, entry)?;
        let (origin, _) = caller.site(site)?;
        Some((paths, caller, Route::start(origin)))
    }

    pub(in crate::ir::investigation::survey) fn preservation(
        &mut self,
        a: &Analyzer<'_>,
        requests: &[compose::Request<'_>],
        uses: &mut [Json],
        body: &mut String,
    ) -> Result<Json> {
        let mut budget = 6_000_000usize;
        let mut plans = BTreeMap::new();
        let mut totals = BTreeMap::new();
        for &(idx, caller_entry, call, read) in requests {
            let u = &mut uses[idx];
            let Some(cases) = u["composition"]["cases"].as_array() else {
                continue;
            };
            if u["composition"]["all_routes_independent"] == true {
                continue;
            }
            let owner = u["callee"].as_u64().unwrap() as u32;
            let Some(f) = self.get(a, owner) else {
                continue;
            };
            let Some((paths, caller, prefix)) =
                self.preservation_context(a, &f, caller_entry, call.site)
            else {
                continue;
            };
            let full = compose::read_full(read);
            let q = query(&caller, &f, call.site, &full);
            let mut checked = vec![];
            let mut counts = Counts::default();
            let mut patches = BTreeMap::new();
            for (index, case) in cases.iter().enumerate() {
                let Some(path) = paths.paths.iter().find(|p| json!(p) == case["return_path"])
                else {
                    continue;
                };
                let mut overlay = Overlay::default();
                for (step, b) in required_blocks(&f, path, case) {
                    let site = b.exit_rva;
                    let plan = plans
                        .entry((owner, site))
                        .or_insert_with(|| self.return_plan(a, b, &mut budget));
                    let mut item = match plan {
                        Ok(plan) => Pair {
                            f: &f,
                            route: path,
                            step,
                            case,
                            plan,
                        }
                        .check(&mut budget, &mut counts, &mut overlay)
                        .unwrap_or_else(|| json!({"site":site,"blocked":"incomplete_replay"})),
                        Err(reason) => json!({"site":site,"blocked":reason}),
                    };
                    item["case_index"] = json!(index);
                    checked.push(item);
                }
                if let Some(delta) = overlay.apply(q, &prefix, path, case, &mut budget) {
                    patches.insert(index, delta);
                }
            }
            let mut remaining = vec![];
            for (i, case) in cases.iter().enumerate() {
                let req = patches
                    .get(&i)
                    .map_or(&case["requires"], |p| &p["remaining"]);
                for item in req.as_array().unwrap() {
                    if !remaining.contains(item) {
                        remaining.push(item.clone());
                    }
                }
            }
            let independent = !cases.is_empty() && remaining.is_empty();
            for (label, n) in [
                ("rewritten_cases", patches.len()),
                ("rewritten_reads", usize::from(!patches.is_empty())),
                (
                    "fewer_inputs",
                    usize::from(
                        remaining.len() < u["composition"]["remaining"].as_array().unwrap().len(),
                    ),
                ),
                ("independent_reads", usize::from(independent)),
                ("reads", 1),
                ("with_preservation", usize::from(counts.any)),
                ("register_reads", usize::from(counts.register)),
                ("memory_reads", usize::from(counts.memory)),
                ("with_common_fact", usize::from(counts.common > 0)),
                ("route_pairs", counts.cases),
                ("excluded_pairs", counts.excluded),
            ] {
                *totals.entry(label).or_insert(0usize) += n;
            }
            if counts.any {
                writeln!(
                    body,
                    "  call {:#x} in {:#x}   preservation on selected routes, {} call/route pairs with a common fact",
                    u["site"].as_u64().unwrap(),
                    u["caller"].as_u64().unwrap(),
                    counts.common
                )?;
            }
            u["preservation"] = json!({"method":"ssa_preservation_v1","checks":checked,
                "case_patches":patches,"remaining":remaining,"all_routes_independent":independent});
        }
        Ok(json!({"counts":totals,"sites":plans.len(),"work":6_000_000-budget}))
    }
}

// The original composition is intentionally immutable. Recheck its
// enlarged slice with the newly demanded arguments and memory versions.
impl Cache {
    pub(in crate::ir::investigation::survey::cross_call) fn refine_nested(
        &mut self,
        a: &Analyzer<'_>,
        q: Query<'_>,
        prefix: &Route,
        path: &Route,
        case: &mut Json,
        budget: &mut usize,
    ) -> Option<()> {
        let mut overlay = Overlay::default();
        let mut checks = vec![];
        for (step, at) in path.blocks.iter().enumerate() {
            let b = &q.callee.blocks[at];
            if !case["requires"]
                .as_array()?
                .iter()
                .any(|n| n[0] == b.exit_rva)
            {
                continue;
            }
            let Ok(plan) = self.return_plan(a, b, budget) else {
                continue;
            };
            let pair = Pair {
                f: q.callee,
                route: path,
                step,
                case,
                plan: &plan,
            };
            let Some(mut check) = pair.check(budget, &mut Counts::default(), &mut overlay) else {
                continue;
            };
            if case["requires"]
                .as_array()?
                .contains(&json!([b.exit_rva, null]))
                && plan
                    .outcomes
                    .iter()
                    .zip(check["routes"].as_array()?)
                    .all(|(ret, r)| ret.push_only || r.get("excluded_by").is_some())
                && let Some(m) = before_memory(q.callee, path, step)
                && let Some(&sp) = plan.inputs.get(&Location::Rsp)
                && let Some(&base) = plan.inputs.get(&Location::ImageBase)
            {
                let temp = Value(u32::MAX - 256 - step as u32);
                let cont = effects::continuation(b)?.rva;
                overlay.pushes.insert(
                    effects::post_memory(step),
                    (m, key(1, sp), key(1, base), cont, temp),
                );
                check["push_only"] = json!(true);
            }
            checks.push(check);
        }
        if let Some(delta) = overlay.apply(q, prefix, path, case, budget) {
            let nodes = case["proof"]["nodes"].as_object_mut()?;
            for id in delta["remove"].as_array()? {
                nodes.remove(&id.to_string());
            }
            nodes.extend(delta["set"].as_object()?.clone());
            case["requires"] = delta["remaining"].clone();
            case["preservation_checks"] = json!(checks);
        }
        Some(())
    }
}

/// Use only the post-call RSP as an anchor. Require a store-free suffix
/// through the requested load, or through the plain RET including its pop.
pub(in crate::ir::investigation::survey::cross_call) fn stack_suffix(
    f: &Function,
    path: &Route,
    step: usize,
    load: Option<Value>,
) -> Option<i64> {
    let next = effects::continuation(f.blocks.get(path.blocks.get(step)?)?)?;
    if path.blocks.get(step + 1) != Some(&next.rva) {
        return None;
    }
    let mut state = State::from([(Location::Rsp, (Fact::input(Location::Rsp), None))]);
    let mut frame = Frame::default();
    for i in step + 1..path.blocks.len() {
        let b = f.blocks.get(&path.blocks[i])?;
        frame.block(b, &state)?;
        if frame.has_store {
            return None;
        }
        if let Some(id) = load
            && let Some(d) = b.definitions.iter().find(|d| d.value == id)
        {
            let Op::Load {
                address,
                range: RangeTag::ProgramVisible,
                ..
            } = d.op
            else {
                return None;
            };
            return frame.machine.facts.get(&address)?.offset;
        }
        if let Exit::Return { outputs } = &b.exit {
            if load.is_some() {
                return None;
            }
            return frame
                .machine
                .facts
                .get(outputs.get(&Location::Rsp)?)?
                .offset?
                .checked_add(8);
        }
        if !matches!(b.exit, Exit::Jump { .. } | Exit::Branch { .. }) {
            return None;
        }
        state = frame.state(&b.exit.edges(None).nth(*path.arms.get(i)?)?.arguments);
    }
    None
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/cross_call_preserve.rs"]
mod tests;
