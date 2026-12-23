//! Conditional, path-specific summaries for recorded direct calls.
//! The post-call origin is an independent machine state. In particular no
//! register, stack byte or preserved ABI location crosses the opaque call.
use super::*;
use circuit::{Node, Proof, key};

#[derive(Clone, Copy)]
pub(super) struct Window {
    pub start: usize,
    pub call: usize,
}

type SummaryKey = (u32, u32, Location, u64);
#[derive(Default)]
pub(super) struct Summaries {
    cases: BTreeMap<SummaryKey, Option<Json>>,
}

fn ordinary(b: &Block) -> bool {
    matches!(
        b.exit,
        Exit::Jump { .. } | Exit::Branch { .. } | Exit::Return { .. }
    )
}

fn site_of(b: &Block) -> Option<(&UnknownTarget, u32)> {
    let Exit::UnknownTarget { site } = &b.exit else {
        return None;
    };
    let TargetExpr::Rva { rva } = site.frontier.target else {
        return None;
    };
    (site.frontier.transfer == Transfer::DirectCall
        && site.frontier.kind == FrontierKind::DepthLimit
        && site.call_continuation(b.exit_rva).is_some())
    .then_some((site, rva))
}

impl Window {
    /// Verify the structural prefix separately. It locates the initial
    /// state but provides no boundary values or path feasibility guarantee.
    pub fn validate(self, q: Query<'_>, outer: &Route, child: &Route) -> Option<()> {
        if self.start > self.call
            || self.call >= outer.arms.len()
            || outer.blocks.len() != outer.arms.len() + 1
            || q.earlier.is_some()
            || q.prior_scan.is_some()
            || q.scan.is_some()
            || q.copy_loop.is_some()
            || q.search.is_some()
            || outer.blocks.first() != Some(&q.caller.range.begin_rva)
        {
            return None;
        }
        let mut seen = BTreeSet::new();
        for (index, at) in outer.blocks.iter().enumerate() {
            let block = q.caller.blocks.get(at)?;
            if !seen.insert(at) {
                return None;
            }
            if let Some(&arm) = outer.arms.get(index) {
                let edge = block.exit.edges(None).nth(arm)?;
                if edge.rva != outer.blocks[index + 1] {
                    return None;
                }
            } else if !matches!(block.exit, Exit::Return { .. }) {
                return None;
            }
            if index + 1 == self.start {
                let Exit::UnknownTarget { site } = &block.exit else {
                    return None;
                };
                if site.call_continuation(block.exit_rva)?.rva != outer.blocks[self.start] {
                    return None;
                }
            }
            if index == self.call {
                let (site, target) = site_of(block)?;
                if block.exit_rva != q.site
                    || target != q.callee.range.begin_rva
                    || outer.arms[index] != 0
                    || site.continuation.as_ref()?.rva != outer.blocks[index + 1]
                {
                    return None;
                }
            } else if index >= self.start && !ordinary(block) {
                return None;
            }
        }
        for at in &child.blocks {
            if !ordinary(q.callee.blocks.get(at)?) {
                return None;
            }
        }
        Some(())
    }
}

fn source(proof: &Proof, mut value: Value) -> Option<Location> {
    for _ in 0..NODES {
        match *proof.nodes.get(&value)? {
            Node::Input { location } => return Some(location),
            Node::Bind { source }
            | Node::Argument { source, .. }
            | Node::Compute {
                op: Op::Extract { source, offset: 0 } | Op::Extend { source, .. },
                ..
            } => value = source,
            _ => return None,
        }
    }
    None
}

// Follow value operands, not the memory-order edges. Merely executing
// the nested call, or returning an opaque register unchanged, earns nothing.
fn computed_by_child(proof: &Proof, root: Value) -> bool {
    any_dependency(proof, root, |v| {
        matches!(proof.nodes.get(&v), Some(Node::Compute { .. })) && circuit::local(1, v).is_some()
    })
}

// A guarded value can originate in the very register it is returned in.
// Require the candidate to travel through a different register across
// the call and the decision to consume the replacement of the original.
fn depends(proof: &Proof, root: Value, wanted: Value) -> bool {
    any_dependency(proof, root, |v| v == wanted)
}

fn any_dependency(proof: &Proof, root: Value, matches: impl Fn(Value) -> bool) -> bool {
    crate::ir::dataflow::closure(vec![root], |v, work| {
        if matches(v) {
            return None;
        }
        match proof.nodes.get(&v) {
            Some(Node::Compute { op, .. }) => {
                let mut op = *op;
                op.operands(|a| work.push(*a));
            }
            Some(Node::Bind { source } | Node::Argument { source, .. }) => work.push(*source),
            _ => {}
        }
        Some(())
    })
    .is_none()
}

fn witness(q: Query<'_>, outer: &Route, child: &Route, proof: &Proof) -> Option<Json> {
    let w = q.window?;
    let result = proof.result;
    let returned = computed_by_child(proof, result);
    let consumer = proof
        .guards
        .iter()
        .find(|(_, v, _)| circuit::local(0, *v).is_some() && computed_by_child(proof, *v));
    let input = source(proof, result);
    if !returned && (consumer.is_none() || input.is_none()) {
        return None;
    }
    let origin = if w.start == 0 {
        json!({"kind":"entry","rva":outer.blocks[0]})
    } else {
        json!({"kind":"after_call","site":q.caller.blocks[&outer.blocks[w.start-1]].exit_rva,
            "rva":outer.blocks[w.start]})
    };
    let ret = child.blocks.last()?;
    let Exit::Return { outputs } = &q.callee.blocks[ret].exit else {
        return None;
    };
    let cont = &q.caller.blocks[&outer.blocks[w.call + 1]];
    let mut transfers = vec![];
    let mut carrier = None;
    let mut decision = None;
    for (&loc, &param) in &cont.params {
        let id = key(0, param);
        if let Some(Node::Bind { source }) = proof.nodes.get(&id) {
            let output = outputs.get(&loc).copied().map(|v| key(1, v));
            if output == Some(*source) && loc != q.read.location && depends(proof, result, id) {
                carrier = Some(loc);
            }
            if output == Some(*source)
                && computed_by_child(proof, *source)
                && consumer.is_some_and(|&(_, guard, _)| depends(proof, guard, id))
            {
                decision = Some(loc);
            }
            transfers
                .push(json!({"location":loc,"parameter":id,"source":source,"child_output":output}));
        }
    }
    if !returned
        && (carrier.is_none()
            || decision.is_none()
            || (input == Some(q.read.location) && decision != input))
    {
        return None;
    }
    Some(
        json!({"origin":origin,"start_index":w.start,"call_index":w.call,
        "candidate_register":carrier,"decision_register":decision,
        "outer_entry":q.caller.range.begin_rva,"site":q.site,"target":q.callee.range.begin_rva,
        "continuation":outer.blocks[w.call+1],"output":q.read.location,"input_lineage":input,
        "consuming_guard":consumer,"result_uses_child":returned,"transfers":transfers,
        "return_slot_verified":true,"rsp_restored":true}),
    )
}

impl Cache {
    pub(super) fn nested_case(
        &mut self,
        a: &Analyzer<'_>,
        parent: &Root,
        read: &uses::Read,
        p: &Json,
        diagnostic: &Json,
    ) -> Option<Json> {
        let reason = &diagnostic["reasons"][0];
        if reason["frame"] != "callee" || reason["reason"] != "frontier_result" {
            return None;
        }
        let site = u32::try_from(reason["site"].as_u64()?).ok()?;
        let cache_key = (parent.range.begin_rva, site, read.location, read.mask);
        if !self.nested.cases.contains_key(&cache_key) {
            if self.nested.cases.len() >= 2048 {
                return None;
            }
            let value = self.nested_witness(a, parent, read, site);
            self.nested.cases.insert(cache_key, value);
        }
        let case = self.nested.cases.get(&cache_key)?.as_ref()?;
        let bits = &case["known_bits"];
        let prior = &p["known_bits"];
        if (bits["value"].as_u64()? ^ prior["value"].as_u64()?)
            & bits["known"].as_u64()?
            & prior["known"].as_u64()?
            != 0
        {
            return None;
        }
        Some(
            json!({"method":"ssa_nested_path_v1","closed":false,"coverage_verified":false,
            "mask":read.mask,"paths_checked":1,"cut":true,"unresolved":["conditional_call_path","unverified_alternatives"],
            "cases":[case],"original_blocker":diagnostic,
            "scope":"One checked route from the named state on normal returns. No assertion that the route occurs or that other calls preserve state."}),
        )
    }

    fn nested_witness(
        &mut self,
        a: &Analyzer<'_>,
        parent: &Root,
        read: &uses::Read,
        site: u32,
    ) -> Option<Json> {
        let block = parent.blocks.values().find(|b| b.exit_rva == site)?;
        let (_, target) = site_of(block)?;
        if target == parent.range.begin_rva {
            return None;
        }
        let inner = self.get(a, target)?;
        if inner.origin != cfg::Origin::Runtime {
            return None;
        }
        let children = routes(&inner, None);
        let mut attempts = 0;
        let mut used = 0;
        for outer in routes(parent, None).paths {
            let Some(call) = outer
                .blocks
                .iter()
                .position(|at| parent.blocks[at].exit_rva == site)
            else {
                continue;
            };
            let start = outer.blocks[..call]
                .iter()
                .rposition(|at| !ordinary(&parent.blocks[at]))
                .map_or(0, |i| i + 1);
            let window = Window { start, call };
            let q = Query {
                window: Some(window),
                ..query(parent, &inner, site, read)
            };
            for child in &children.paths {
                if window.validate(q, &outer, child).is_none() {
                    continue;
                }
                let cost = q.cost(&outer, child);
                if attempts >= PAIRS || used + cost > 32_768 || self.work + cost > 16_000_000 {
                    return None;
                }
                attempts += 1;
                used += cost;
                self.work += cost;
                if cost > STEPS {
                    continue;
                }
                let Ok(proof) = circuit::build(q, &outer, child) else {
                    continue;
                };
                let Some(checked) = replay::check(q, &outer, child, &proof) else {
                    continue;
                };
                if !checked.complete || checked.excluded.is_some() {
                    continue;
                }
                let Some(summary) = witness(q, &outer, child, &proof) else {
                    continue;
                };
                return Some(
                    json!({"checked":true,"guards_verified":true,"outer_path":outer,
                    "child_path":child,"summary":summary,"proof":proof,"known_bits":checked.bits,
                    "stack_reads":checked.stack}),
                );
            }
        }
        None
    }
}
