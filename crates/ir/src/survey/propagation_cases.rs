//! Caller-visible values, conditional on a particular RET and its incoming
//! edge. Every case is retained, including arms with no known bits.
use super::*;

// Count each read once. Never union different partitions to claim that
// they cover all possible paths.
pub(in super::super) fn conditional(p: &Json) -> Option<&Json> {
    if p["status"] != "open" {
        return None;
    }
    [&p["value_cases"], &p["path_cases"]]
        .into_iter()
        .filter(|c| {
            c["mask"] == p["mask"] && matches!(c["coverage"].as_str(), Some("all" | "some"))
        })
        .max_by_key(|c| c["coverage"] == "all")
}

pub(super) fn values(
    summary: &Summary,
    loc: Location,
    mask: u64,
    global: Bits,
    by_return: &BTreeMap<u32, Bits>,
) -> Option<Json> {
    let mut cases = vec![];
    let mut complete = 0;
    let mut total = 0;
    let mut distinct = BTreeSet::new();
    for ret in &summary.returns {
        let local = by_return.get(&ret.site).copied().unwrap_or(global);
        let mut edges = vec![];
        let mut values = BTreeMap::new();
        let split = ret.incoming_cases.iter().any(|a| a.bits.contains_key(&loc));
        let count = if split { ret.incoming_cases.len() } else { 1 };
        total += count;
        if total > MAX_RETURNS {
            return None;
        }
        let arms = ret
            .incoming_cases
            .iter()
            .map(Some)
            .take(if split { count } else { 0 });
        for arm in arms.chain((!split).then_some(None)) {
            let incoming = arm
                .and_then(|a| a.bits.get(&loc))
                .copied()
                .unwrap_or_default();
            let bits = masked(local, mask).refine(masked(incoming, mask))?;
            let value = (bits.known == mask).then_some(bits.value);
            if let Some(v) = value {
                complete += 1;
                distinct.insert(v);
            }
            if let Some(a) = arm {
                values.insert(a.edge, value);
            }
            edges.push(json!({"edge":arm.map(|a|a.edge),"known_bits":bits,"value":value}));
        }
        let mut case = json!({"site":ret.site,"cases":edges});
        if split && let Some(routes) = &ret.routes {
            let mut rules = vec![];
            for value in values.values().copied().flatten().collect::<BTreeSet<_>>() {
                let matches = values
                    .iter()
                    .map(|(&edge, &v)| (edge, v == Some(value)))
                    .collect();
                if let Some(rule) = routes.rule(&matches) {
                    // This guard is sufficient, not necessary if a different
                    // unresolved arm can supply the same value.
                    rules.push(json!({"value":value,"when":rule["taken_if"]}));
                }
            }
            if !rules.is_empty() {
                case["sufficient_conditions"] = json!(rules);
            }
        }
        cases.push(case);
    }
    if complete == 0 || total < 2 {
        return None;
    }
    Some(
        json!({"mask":mask, "known_cases":complete, "total_cases":total,
        "coverage":if complete==total {"all"} else {"some"},
        "case_constants":distinct,"by_return":cases}),
    )
}

// Re-evaluate a demanded value under a small number of explicit hypotheses.
// A path is a sufficient condition on the modeled execution, never evidence
// that such an execution exists. Do not apply these assumptions to predicates.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(super) struct Scope {
    pub root: &'static str,
    pub entry: u32,
    pub via: Vec<u32>,
}

impl Scope {
    pub fn descend(&self, site: u32, entry: u32) -> Option<Self> {
        if self.via.len() >= 3 {
            return None;
        }
        let mut via = self.via.clone();
        via.push(site);
        Some(Self {
            root: self.root,
            entry,
            via,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Decision {
    Branch {
        scope: Scope,
        site: u32,
        condition: Value,
        last_visit: Option<u32>,
        taken: bool,
    },
    Edge {
        scope: Scope,
        block: u32,
        ssa: Value,
        edge: usize,
    },
}

#[derive(Default, Clone)]
pub(super) struct Path {
    given: Vec<Decision>,
    next: Vec<Decision>,
}

impl Path {
    // Split on the nearest invocation first. A broad guard in the caller
    // commonly makes several deeper call sites irrelevant.
    fn prefer(&self, scope: &Scope, is_edge: bool) -> bool {
        let current = match self.next.first() {
            None => return true,
            Some(Decision::Branch { scope, .. }) => (scope.via.len(), false),
            Some(Decision::Edge { scope, .. }) => (scope.via.len(), true),
        };
        (scope.via.len(), is_edge) < current
    }

    pub(super) fn branch(&self, scope: &Scope, site: u32, g: outputs::JoinGuard) -> Option<bool> {
        self.given.iter().find_map(|d| match *d {
            Decision::Branch {
                scope: ref s,
                site: at,
                condition,
                last_visit,
                taken,
            } if s == scope
                && site == at
                && condition == g.condition
                && last_visit == g.last_visit =>
            {
                Some(taken)
            }
            _ => None,
        })
    }

    pub(super) fn offer_branch(&mut self, scope: &Scope, site: u32, g: outputs::JoinGuard) {
        if self.prefer(scope, false) {
            self.next = [true, false]
                .into_iter()
                .map(|taken| Decision::Branch {
                    scope: scope.clone(),
                    site,
                    condition: g.condition,
                    last_visit: g.last_visit,
                    taken,
                })
                .collect();
        }
    }

    pub(super) fn edge(
        &mut self,
        scope: &Scope,
        block: u32,
        ssa: Value,
        arms: &BTreeMap<usize, Option<Form>>,
    ) -> Option<usize> {
        for d in &self.given {
            if let Decision::Edge {
                scope: ref s,
                block: b,
                edge,
                ..
            } = *d
                && s == scope
                && b == block
            {
                return Some(edge);
            }
        }
        if self.prefer(scope, true) {
            self.next = arms
                .keys()
                .map(|&edge| Decision::Edge {
                    scope: scope.clone(),
                    block,
                    ssa,
                    edge,
                })
                .collect();
        }
        None
    }
}

pub(super) fn probe(
    rows: &BTreeMap<u32, Row>,
    root: &Frame<'_>,
    call: &uses::Call,
    loc: Location,
    mask: u64,
    global: Bits,
) -> Option<Json> {
    // Breadth first. Reserve one evaluation for every sibling before
    // splitting a case. An unexplored leaf always counts against coverage.
    const LIMIT: usize = 17;
    let mut queue = std::collections::VecDeque::from([Vec::new()]);
    let mut work = LIMIT;
    let mut leaves = vec![];
    let mut known = 0;
    let mut symbolic = 0;
    let mut values = BTreeSet::new();
    let mut limited = false;
    while let Some(given) = queue.pop_front() {
        work -= 1;
        let mut r = Resolver::new(rows, true);
        r.path = Some(Path {
            given,
            next: vec![],
        });
        let term = r.call(root, call, loc, 0, mask);
        let Path { given, next } = r.path?;
        let bits = masked(term.bits, mask).refine(global)?;
        let value = (bits.known == mask).then_some(bits.value);
        let mut leaf = json!({"value":value,"known_bits":bits});
        if let Some(v) = value {
            known += 1;
            values.insert(v);
        } else if r.blockers.is_empty() && !term.text.contains("unused") && term.text.len() <= 2048
        {
            // A memory read is symbolic and names its own invocation. Frame
            // numbering is local to this leaf, independent of the main proof.
            symbolic += 1;
            leaf["expression"] = json!(if mask == loc.ty().mask() {
                term.text
            } else {
                format!("({} & {mask:#x})", term.text)
            });
            leaf["frames"] = json!(r.frames);
            leaf["partial"] = json!(
                r.partial
                    || !r.limits.is_empty()
                    || root.row.summary.as_ref().is_none_or(|s| s.partial)
            );
        } else if !next.is_empty() {
            if given.len() < 5 && queue.len() + next.len() <= work {
                for d in next {
                    let mut branch = given.clone();
                    branch.push(d);
                    queue.push_back(branch);
                }
                continue;
            }
            limited = true;
        }
        if value.is_none() && leaf["expression"].is_null() {
            let reasons: BTreeSet<_> = r
                .blockers
                .iter()
                .filter_map(|b| b["reason"].as_str())
                .collect();
            leaf["blocked_by"] = json!(reasons);
        }
        leaf["when"] = json!(given);
        leaves.push(leaf);
    }
    if known + symbolic == 0 || leaves.len() < 2 {
        return None;
    }
    Some(
        json!({"mask":mask,"known_cases":known,"total_cases":leaves.len(),
        "coverage":if known==leaves.len() {"all"} else if known==0 {"none"} else {"some"},
        "symbolic_cases":symbolic,
        "case_constants":values,"cases":leaves,"limited":limited}),
    )
}

// Publish one copy per referenced entry and SSA ID. Avoid dumping unused
// register state from every block into each caller.
pub(in super::super) fn annotate(rows: &BTreeMap<u32, Row>, uses: &[Json]) -> Json {
    let mut index = BTreeMap::<u32, BTreeMap<u32, &Json>>::new();
    for usage in uses {
        for p in [&usage["propagation"], &usage["consumed_bits"]] {
            let mut add = |entry: &Json, ssa: &Json| {
                let (Some(entry), Some(id)) = (entry.as_u64(), ssa.as_u64()) else {
                    return;
                };
                let (entry, id) = (entry as u32, id as u32);
                let Some(summary) = rows.get(&entry).and_then(|r| r.summary.as_ref()) else {
                    return;
                };
                let table = index.entry(entry).or_default();
                let mut pending = vec![Value(id)];
                while let Some(v) = pending.pop() {
                    if !table.contains_key(&v.0)
                        && let Some(s) = summary.sources.get(&v)
                    {
                        table.insert(v.0, &s.evidence);
                        pending.extend(s.dependencies.iter().copied());
                    }
                }
            };
            for b in p["blockers"].as_array().into_iter().flatten() {
                add(&b["source"]["entry"], &b["source"]["ssa"]);
            }
            for leaf in p["path_cases"]["cases"].as_array().into_iter().flatten() {
                for d in leaf["when"].as_array().into_iter().flatten() {
                    add(&d["scope"]["entry"], &d["ssa"]);
                }
            }
            for pair in p["expanded_sources"].as_array().into_iter().flatten() {
                let frame = pair[0].as_u64().unwrap() as usize;
                let entry = if frame == 0 {
                    &p["caller"]
                } else {
                    &p["frames"][frame - 1]["entry"]
                };
                add(entry, &pair[1]);
            }
        }
    }
    json!(index)
}
