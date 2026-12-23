//! Build an explicit, typed backward slice. Keep the two SSA namespaces
//! distinct. Memory is a persistent byte array, including CALL's stack push.
use super::*;
pub(super) const MEM: Value = Value(0);
pub(super) const PRIOR_MEMORY: Value = Value(u32::MAX - 3);
pub(super) const SP: Value = Value(1);
pub(super) const PUSH: Value = Value(2);
pub(super) const STOP: Value = Value(3);
pub(super) fn key(frame: u32, v: Value) -> Value {
    if frame == 2 {
        Value(0x8000_0000 + v.0)
    } else {
        Value(4 + 2 * v.0 + frame)
    }
}
pub(super) const LEAF_SP: Value = Value(u32::MAX - 1);
pub(super) const LEAF_PUSH: Value = Value(u32::MAX - 2);
pub(super) fn local(frame: u32, id: Value) -> Option<Value> {
    if frame == 2 {
        return id.0.checked_sub(0x8000_0000).map(Value);
    }
    (id.0 >= 4 && id.0 < 0x8000_0000 && id.0 % 2 == frame).then(|| Value((id.0 - 4) / 2))
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(super) enum Node {
    Input {
        location: Location,
    },
    Memory,
    /// Fresh state after a normally returning nested call. Never an ABI guess.
    PostRegister {
        site: u32,
        location: Location,
    },
    PostMemory {
        site: u32,
    },
    /// M_k after exactly k successful laps. The two slot updates and
    /// first stopping index are specified by the verified scan rule.
    ScanMemory {
        memory: Value,
        base: Value,
        rule: scan::Scan,
    },
    CopyMemory {
        memory: Value,
        base: Value,
        rule: copying::CopyLoop,
    },
    SearchMemory {
        memory: Value,
        base: Value,
        rule: indexed::Search,
    },
    Bind {
        source: Value,
    },
    Argument {
        location: Location,
        source: Value,
    },
    Transfer {
        site: u32,
        target: u32,
        location: Location,
        source: Value,
    },
    Stack {
        caller_sp: Value,
    },
    Push {
        memory: Value,
        at: Value,
        image_base: Value,
        continuation: u32,
    },
    Compute {
        site: u32,
        ty: Type,
        op: Op,
        #[serde(skip_serializing_if = "Option::is_none")]
        memory: Option<Value>,
    },
}
impl Node {
    pub(super) fn requirement(&self) -> Option<(u32, Option<Location>)> {
        match *self {
            Node::PostRegister { site, location } => Some((site, Some(location))),
            Node::PostMemory { site } => Some((site, None)),
            _ => None,
        }
    }

    pub(super) fn visit(&self, mut f: impl FnMut(Value)) {
        match *self {
            Self::Input { .. }
            | Self::Memory
            | Self::PostRegister { .. }
            | Self::PostMemory { .. } => {}
            Self::CopyMemory { memory, base, .. }
            | Self::SearchMemory { memory, base, .. }
            | Self::ScanMemory { memory, base, .. } => {
                f(memory);
                f(base);
            }
            Self::Bind { source }
            | Self::Argument { source, .. }
            | Self::Transfer { source, .. } => f(source),
            Self::Stack { caller_sp } => f(caller_sp),
            Self::Push {
                memory,
                at,
                image_base,
                ..
            } => {
                f(memory);
                f(at);
                f(image_base);
            }
            Self::Compute { mut op, memory, .. } => {
                if let Some(mem) = memory {
                    f(mem);
                }
                op.operands(|v| f(*v));
            }
        }
    }
}

#[derive(Debug, Serialize)]
pub(super) struct Proof {
    pub result: Value,
    pub guards: Vec<(u32, Value, bool)>,
    pub nodes: BTreeMap<Value, Node>,
}

impl Proof {
    pub(super) fn record_inputs(
        &self,
        inputs: &mut BTreeSet<Location>,
        memory: &mut bool,
        mut other: impl FnMut(&Node),
    ) {
        for n in self.nodes.values() {
            match *n {
                Node::Input { location } => {
                    inputs.insert(location);
                }
                Node::Memory => *memory = true,
                _ => other(n),
            }
        }
    }
}

type Graph = HashMap<Value, Node>;

// Keep only nodes demanded by the result or an independently recoverable
// path condition. Missing conditions stay visible as holes in the guard list.
fn slice(
    graph: &Graph,
    blocked: &HashMap<Value, Failure>,
    root: Value,
    out: &mut BTreeMap<Value, Node>,
) -> Result<(), Failure> {
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if out.contains_key(&id) || !seen.insert(id) {
            continue;
        }
        if seen.len() + out.len() > NODES {
            return Err(Failure::new("slice_limit"));
        }
        if let Some(&failure) = blocked.get(&id) {
            return Err(failure);
        }
        graph
            .get(&id)
            .ok_or(Failure::new("missing_input"))?
            .visit(|v| pending.push(v));
    }
    for id in seen {
        out.insert(id, graph[&id].clone());
    }
    Ok(())
}

pub(super) fn build(q: Query<'_>, before: &Route, after: &Route) -> Result<Proof, Failure> {
    construct(q, before, after, false)
}

pub(super) fn construct(
    q: Query<'_>,
    before: &Route,
    after: &Route,
    effects: bool,
) -> Result<Proof, Failure> {
    with_roots(q, before, after, effects, &[])
}

/// Extra roots are used only to bind the pre-call inputs of a verified
/// child expression. Replay must account for every additional node.
pub(super) fn with_roots(
    q: Query<'_>,
    before: &Route,
    after: &Route,
    effects: bool,
    roots: &[Value],
) -> Result<Proof, Failure> {
    let invalid = Failure::new("invalid_route");
    let mut graph = Graph::new();
    let mut blocked = HashMap::new();
    let mut barrier = None;
    let mut memory = MEM;
    graph.insert(MEM, Node::Memory);
    let mut guards = vec![];
    let mut result = None;
    let mut required = vec![];
    for (frame, f, path, steps) in q.segments(before, after) {
        let id = |v| key(frame, v);
        if frame == 0 && steps.start == q.window.map_or(0, |w| w.start) {
            for (&location, &v) in &f.blocks[&path.blocks[steps.start]].params {
                graph.insert(id(v), Node::Input { location });
            }
        }
        for step in steps {
            let at = &path.blocks[step];
            let b = &f.blocks[at];
            let enter_leaf = frame == 0 && step == 0 && q.earlier.is_some();
            if frame == 1
                && let Some(rule) = q.search.filter(|s| s.header == *at)
            {
                if let Some(failure) = barrier.take() {
                    blocked.insert(scan::MEMORY, failure);
                }
                graph.insert(
                    scan::MEMORY,
                    Node::SearchMemory {
                        memory,
                        base: id(*b.params.get(&rule.base).ok_or(invalid)?),
                        rule,
                    },
                );
                memory = scan::MEMORY;
                required.push(memory);
            }
            if frame == 1
                && let Some(rule) = q.copy_loop.filter(|s| s.header == *at)
            {
                if let Some(failure) = barrier.take() {
                    blocked.insert(scan::MEMORY, failure);
                }
                graph.insert(
                    scan::MEMORY,
                    Node::CopyMemory {
                        memory,
                        base: id(*b.params.get(&rule.base).ok_or(invalid)?),
                        rule,
                    },
                );
                memory = scan::MEMORY;
                required.push(memory);
            }
            let scan_rule = match frame {
                1 => q.scan,
                2 => q.prior_scan,
                _ => None,
            };
            if let Some(rule) = scan_rule.filter(|s| s.header == *at) {
                let slot = if frame == 2 {
                    PRIOR_MEMORY
                } else {
                    scan::MEMORY
                };
                if let Some(failure) = barrier.take() {
                    blocked.insert(slot, failure);
                }
                graph.insert(
                    slot,
                    Node::ScanMemory {
                        memory,
                        base: id(*b.params.get(&rule.base).ok_or(invalid)?),
                        rule,
                    },
                );
                memory = slot;
            }
            for d in &b.definitions {
                let mut op = if effects && effects::zero_idiom(b, d) {
                    Op::Constant { bits: 0 }
                } else {
                    d.op
                };
                let previous = op.is_memory_effect().then_some(memory);
                if previous.is_some()
                    && let Some(failure) = barrier
                {
                    blocked.insert(id(d.value), failure);
                }
                if matches!(op, Op::Store { .. }) {
                    memory = id(d.value);
                    barrier = None;
                }
                match op {
                    Op::Undefined | Op::KnownPrefix { .. } => {
                        let reason = if matches!(op, Op::Undefined) {
                            "undefined_value"
                        } else {
                            "known_prefix"
                        };
                        blocked.insert(id(d.value), Failure::new(reason).at(frame, d.rva, None));
                        continue;
                    }
                    Op::LFence | atomic_access!() => {
                        memory = STOP;
                        let failure = Failure::new("memory_barrier").at(frame, d.rva, None);
                        blocked.insert(id(d.value), failure);
                        barrier = Some(failure);
                        continue;
                    }
                    Op::Load {
                        ref mut forwarded_from,
                        ..
                    } => *forwarded_from = None,
                    _ => {}
                }
                op.operands(|v| *v = id(*v));
                graph.insert(
                    id(d.value),
                    Node::Compute {
                        site: d.rva,
                        ty: d.ty,
                        op,
                        memory: previous,
                    },
                );
            }
            let inner_call = frame == 0 && q.window.is_some_and(|w| w.call == step);
            if let Some(&arm) = path.arms.get(step).filter(|_| !enter_leaf && !inner_call) {
                if effects
                    && frame == 1
                    && matches!(b.exit, Exit::Call { .. } | Exit::UnknownTarget { .. })
                {
                    let edge = effects::continuation(b).ok_or(invalid)?;
                    let site = b.exit_rva;
                    memory = effects::post_memory(step);
                    graph.insert(memory, Node::PostMemory { site });
                    barrier = None;
                    for (&location, &param) in &f.blocks[&edge.rva].params {
                        let node = if let Some((target, src)) =
                            effects::identity(q.callee, *at, location)
                        {
                            Node::Transfer {
                                site,
                                target,
                                location,
                                source: id(src),
                            }
                        } else {
                            Node::PostRegister { site, location }
                        };
                        graph.insert(id(param), node);
                    }
                    continue;
                }
                match &b.exit {
                    Exit::Branch { condition, .. } => {
                        guards.push((b.exit_rva, id(*condition), arm == 0))
                    }
                    Exit::Call { site } if site.preferred_base.is_none() => {
                        memory = STOP;
                        barrier = Some(Failure::new("call_memory").at(frame, b.exit_rva, None));
                        for (&loc, &v) in &site.outputs {
                            blocked.insert(
                                id(v),
                                Failure::new("call_result").at(frame, b.exit_rva, Some(loc)),
                            );
                        }
                        // Only exact input identities from a closed summary.
                        let root = if frame == 0 { q.caller } else { q.callee };
                        if let Some(call) = root.calls.get(at).filter(|s| s.summarized()) {
                            for (&location, output) in &call.results {
                                if let Some(source) = output.from_input {
                                    blocked.remove(&id(output.value));
                                    graph.insert(
                                        id(output.value),
                                        Node::Transfer {
                                            site: b.exit_rva,
                                            target: site.target_rva,
                                            location,
                                            source: id(source),
                                        },
                                    );
                                }
                            }
                        }
                    }
                    Exit::Call { .. } | Exit::UnknownTarget { .. } => {
                        // No register or byte, even a nonvolatile register or
                        // an argument slot, is presumed to survive another call.
                        memory = STOP;
                        barrier = Some(Failure::new("frontier_memory").at(frame, b.exit_rva, None));
                        let edge = b.exit.edges(None).nth(arm).ok_or(invalid)?;
                        for (&loc, &v) in &f.blocks[&edge.rva].params {
                            blocked.insert(
                                id(v),
                                Failure::new("frontier_result").at(frame, b.exit_rva, Some(loc)),
                            );
                        }
                        continue;
                    }
                    _ => {}
                }
                let edge = b.exit.edges(None).nth(arm).ok_or(invalid)?;
                for (loc, &param) in &f.blocks[&edge.rva].params {
                    graph.insert(
                        id(param),
                        Node::Bind {
                            source: id(*edge.arguments.get(loc).ok_or(invalid)?),
                        },
                    );
                }
            } else if frame == 1
                && let Some(w) = q.window
            {
                let Exit::Return { outputs } = &b.exit else {
                    return Err(invalid);
                };
                let Exit::UnknownTarget { site } = &q.caller.blocks[&before.blocks[w.call]].exit
                else {
                    return Err(invalid);
                };
                let cont = site.continuation.as_ref().ok_or(invalid)?;
                required.extend([
                    memory,
                    PUSH,
                    id(*outputs.get(&Location::Rsp).ok_or(invalid)?),
                ]);
                for (&loc, &param) in &q.caller.blocks[&cont.rva].params {
                    let source = if loc == Location::Rsp {
                        key(0, *site.inputs.get(&loc).ok_or(invalid)?)
                    } else if let Some(&out) = outputs.get(&loc) {
                        id(out)
                    } else {
                        continue;
                    };
                    graph.insert(key(0, param), Node::Bind { source });
                }
            } else if frame == 0 && (q.window.is_none() || inner_call) {
                let (inputs, cont) = match &b.exit {
                    Exit::Call { site } => (&site.inputs, site.continuation.rva),
                    Exit::UnknownTarget { site } => {
                        (&site.inputs, site.continuation.as_ref().ok_or(invalid)?.rva)
                    }
                    _ => return Err(invalid),
                };
                let (sp_id, push_id, next, dest) = if enter_leaf {
                    (LEAF_SP, LEAF_PUSH, 2, &q.earlier.ok_or(invalid)?.0.callee)
                } else {
                    (SP, PUSH, 1, &q.callee.f)
                };
                if let Some(&sp) = inputs.get(&Location::Rsp) {
                    graph.insert(sp_id, Node::Stack { caller_sp: id(sp) });
                }
                if let Some(&base) = inputs.get(&Location::ImageBase) {
                    graph.insert(
                        push_id,
                        Node::Push {
                            memory,
                            at: sp_id,
                            image_base: id(base),
                            continuation: cont,
                        },
                    );
                }
                if let Some(failure) = barrier.take() {
                    blocked.insert(push_id, failure);
                }
                memory = push_id;
                for (&location, &v) in &dest.blocks[&dest.range.begin_rva].params {
                    if let Some(&arg) = inputs.get(&location) {
                        graph.insert(
                            key(next, v),
                            Node::Argument {
                                location,
                                source: if location == Location::Rsp {
                                    sp_id
                                } else {
                                    id(arg)
                                },
                            },
                        );
                    }
                }
            } else if frame == 2 {
                let Exit::Return { outputs } = &b.exit else {
                    return Err(invalid);
                };
                let (site, _) = q.earlier.ok_or(invalid)?;
                // A compact leaf omits registers that it never defines.
                // Keep the actual entry SP and the implicit push in the proof
                // even for a leaf with no explicit RSP output.
                let sp = match outputs.get(&Location::Rsp) {
                    Some(&v) => id(v),
                    None if !site.outputs.contains_key(&Location::Rsp) => LEAF_SP,
                    None => return Err(invalid),
                };
                required.extend([memory, LEAF_PUSH, sp]);
                for (&loc, &v) in &site.outputs {
                    let source = if loc == Location::Rsp {
                        key(0, *site.inputs.get(&loc).ok_or(invalid)?)
                    } else {
                        id(*outputs.get(&loc).ok_or(invalid)?)
                    };
                    graph.insert(key(0, v), Node::Bind { source });
                }
                for (&loc, &v) in &q.caller.blocks[&site.continuation.rva].params {
                    graph.insert(
                        key(0, v),
                        Node::Bind {
                            source: key(0, *site.continuation.arguments.get(&loc).ok_or(invalid)?),
                        },
                    );
                }
            } else if let Exit::Return { outputs } = &b.exit {
                result = Some(id(*outputs.get(&q.read.location).ok_or_else(|| {
                    Failure::new("missing_output").at(frame, b.exit_rva, Some(q.read.location))
                })?));
            }
        }
    }
    let result = result.ok_or(invalid)?;
    let mut nodes = BTreeMap::new();
    slice(&graph, &blocked, result, &mut nodes)?;
    for id in required.into_iter().chain(roots.iter().copied()) {
        slice(&graph, &blocked, id, &mut nodes)?;
    }
    for (_, g, _) in &guards {
        let _ = slice(&graph, &blocked, *g, &mut nodes);
    }
    Ok(Proof {
        result,
        nodes,
        guards,
    })
}
