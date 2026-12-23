//! Project changing registers and stack words through a single natural
//! loop. All formulas refer to the same invocation and completed back-edge
//! count. A value at the exiting test is never a global header fact.
use super::*;
use crate::ir::flow::{CountedExit, Update, recurrence};
#[path = "evolution_joins.rs"]
mod joins;

const WORK: usize = 1_000_000;
const MAX_STATES: usize = 64;

#[derive(Default, Serialize)]
pub(in crate::ir) struct Report {
    pub(in crate::ir) loops: Vec<Projection>,
    pub(super) limited: bool,
    work: usize,
    join_work: usize,
    #[serde(skip)]
    pub(in crate::ir) exit_facts: BTreeMap<Value, Bits>,
}

#[derive(Serialize)]
pub(in crate::ir) struct Projection {
    header: u32,
    initial_edge: usize,
    back_edge: usize,
    exit_edge: usize,
    count_rule: &'static str,
    back_edges: Term,
    state: Vec<State>,
    continuation: Vec<usize>,
    reloads: BTreeMap<Value, Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    return_site: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    return_rax: Option<Term>,
    #[serde(skip_serializing_if = "Option::is_none")]
    branch: Option<Branch>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reconvergence: Option<joins::Report>,
    expressions: Vec<Expression>,
    omitted_expressions: usize,
}

#[derive(Serialize)]
struct Branch {
    site: u32,
    condition: Term,
    #[serde(skip_serializing_if = "Option::is_none")]
    selected_edge: Option<usize>,
}

#[derive(Serialize)]
struct State {
    parameter: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    register: Option<Location>,
    #[serde(skip_serializing_if = "Option::is_none")]
    entry_rsp_offset: Option<i64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    versions: Vec<usize>,
    writer: Value,
    width: Type,
    first: Term,
    delta: i64,
    #[serde(skip_serializing_if = "Option::is_none")]
    driver: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    driver_step: Option<i64>,
    at_exit: Term,
}

struct Change {
    parameter: Value,
    register: Option<Location>,
    versions: Vec<usize>,
    writer: Value,
    ty: Type,
    update: Update,
}

fn unchanged(v: Value, ty: Type) -> Update {
    Update::Affine {
        parameter: v,
        width: ty,
        delta: 0,
    }
}

// Translate each lane to this particular header occurrence, stopping at
// the first local write. A store ID alone is not an iteration identity.
fn lanes(versions: &[usize]) -> Vec<ByteDef> {
    versions
        .iter()
        .map(|&version| ByteDef::Phi { version })
        .collect()
}

fn barrier(op: Op) -> bool {
    matches!(op, Op::LFence | atomic_access!())
}

fn changes(ix: &Index<'_>, path: &[usize], budget: &mut usize) -> Option<Vec<Change>> {
    let header = ix.graph.edges[*path.first()?].from;
    let mut values = HashMap::new();
    let mut words = BTreeMap::new();
    for (i, &id) in path.iter().enumerate() {
        let edge = ix.graph.edges[id];
        if edge.boundary.is_some() {
            return None;
        }
        let block = &ix.f.blocks[&edge.from];
        charge(budget, block.definitions.len() + block.params.len() + 1)?;
        for (&loc, &v) in &block.params {
            let update = if i == 0 {
                unchanged(v, loc.ty())
            } else {
                *values.get(ix.graph.edges[path[i - 1]].arguments(ix.f).get(&loc)?)?
            };
            values.insert(v, update);
        }
        for d in &block.definitions {
            if barrier(d.op) {
                return None;
            }
            let u = if let Some(bytes) = ix.memory.loads.get(&d.value) {
                let bytes = translate(ix, &path[..i], bytes.clone(), budget)?;
                if let Some(store) = writer(&bytes)
                    && ix.defs.definition(store)?.ty == d.ty
                {
                    *values.get(&store)?
                } else if let Some(ids) = bytes
                    .iter()
                    .map(|b| match *b {
                        ByteDef::Phi { version } if ix.memory.phis[version].block == header => {
                            Some(version)
                        }
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()
                    && ix.stack_offset(&ids).is_some()
                {
                    let &mut first = words.entry(ids).or_insert(d.value);
                    unchanged(first, d.ty)
                } else {
                    Update::Opaque
                }
            } else {
                recurrence::evaluate(d, &values)
            };
            values.insert(d.value, u);
        }
    }
    let mut out = Vec::new();
    let args = ix.graph.edges[*path.last()?].arguments(ix.f);
    for (&loc, &v) in &ix.f.blocks[&header].params {
        if !Location::GPRS.contains(&loc) {
            continue;
        }
        let writer = *args.get(&loc)?;
        out.push(Change {
            parameter: v,
            register: Some(loc),
            versions: vec![],
            writer,
            ty: loc.ty(),
            update: *values.get(&writer)?,
        });
    }
    for (versions, parameter) in words {
        let ty = ix.defs.definition(parameter)?.ty;
        let incoming = lanes(&versions);
        let bytes = translate(ix, path, incoming.clone(), budget)?;
        let store = if bytes == incoming {
            parameter
        } else if let Some(v) = writer(&bytes)
            && ix.defs.definition(v)?.ty == ty
        {
            v
        } else {
            continue;
        };
        out.push(Change {
            parameter,
            register: None,
            versions,
            writer: store,
            ty,
            update: *values.get(&store)?,
        });
    }
    Some(out)
}

impl Model<'_> {
    fn literal(&mut self, ty: Type, bits: u64) -> Value {
        self.calc(
            ty,
            Op::Constant {
                bits: bits & ty.mask(),
            },
        )
    }

    fn resize(&mut self, v: Value, ty: Type) -> Value {
        match self.slots[v.0 as usize].0.bits().cmp(&ty.bits()) {
            std::cmp::Ordering::Equal => v,
            std::cmp::Ordering::Less => self.calc(
                ty,
                Op::Extend {
                    source: v,
                    signed: false,
                },
            ),
            std::cmp::Ordering::Greater => self.calc(ty, Op::extract(v, 0)),
        }
    }

    fn bin(&mut self, kind: Binary, lhs: Value, rhs: Value) -> Value {
        let ty = self.slots[lhs.0 as usize].0;
        debug_assert_eq!(ty, self.slots[rhs.0 as usize].0);
        self.calc(ty, Op::Binary { kind, lhs, rhs })
    }

    // Divide one even factor before the multiplication, so the bit
    // shifted away by division is never lost to a wrapping product.
    fn pairs(&mut self, n: Value) -> Value {
        let one = self.literal(Type::I64, 1);
        let half = self.bin(Binary::LShr, n, one);
        let odd = self.bin(Binary::And, n, one);
        let prev = self.bin(Binary::Sub, n, one);
        let factor = self.bin(Binary::Add, prev, odd);
        self.bin(Binary::Mul, half, factor)
    }
}

fn count(
    model: &mut Model<'_>,
    test: Option<&CountedExit>,
    first: &BTreeMap<Location, Value>,
) -> Option<(Value, &'static str)> {
    if let Some(c) = test
        && let Some(&start) = first.get(&c.counter)
    {
        let x = model.resize(start, c.width);
        if let Some(k) = model.slots[x.0 as usize].1.concrete(c.width) {
            let trips = u64::try_from(c.first_exit_visit(k)? - 1).ok()?;
            return Some((model.literal(Type::I64, trips), "constant"));
        }
        if c.equal
            && let Some((shift, inverse)) = c.step_inverse()
        {
            // The first solution of step*n = target - start modulo
            // 2^width. For even steps this is conditional on reaching
            // the exit, which implies divisibility by 2^trailing_zeros.
            let target = model.literal(c.width, c.target);
            let distance = model.bin(Binary::Sub, target, x);
            let amount = model.literal(c.width, shift.into());
            let d = model.bin(Binary::LShr, distance, amount);
            let inv = model.literal(c.width, inverse);
            let product = model.bin(Binary::Mul, d, inv);
            let mask = model.literal(c.width, c.width.mask() >> shift);
            let n = model.bin(Binary::And, product, mask);
            return Some((model.resize(n, Type::I64), "modular_first_exit"));
        }
    }
    Some((model.fresh(Type::I64, "n".into()), "symbolic"))
}

// Keep the prefix, header-at-exit and downstream definitions in the
// same local model. A loop-body store is never replayed as a prefix.
fn replay(
    ix: &Index<'_>,
    model: &mut Model<'_>,
    at: u32,
    path: &[usize],
    budget: &mut usize,
) -> Option<()> {
    let block = &ix.f.blocks[&at];
    charge(budget, block.definitions.len() + block.params.len() + 1)?;
    for d in &block.definitions {
        if barrier(d.op) {
            return None;
        }
        match d.op {
            Op::Load { .. } => {
                let bytes = translate(ix, path, ix.memory.loads[&d.value].clone(), budget)?;
                model.load(d, &bytes, ix.memory);
            }
            Op::Store { source, .. } => model.alias(d.value, source),
            _ => model.apply(d, ix.facts),
        }
    }
    Some(())
}

fn first_values(
    ix: &Index<'_>,
    model: &mut Model<'_>,
    edge: usize,
    changes: &[Change],
    budget: &mut usize,
) -> Option<BTreeMap<Value, Value>> {
    let initial = ix.graph.edges[edge];
    let at = initial.from;
    if initial.boundary.is_some() || ix.graph.innermost(at).is_some() {
        return None;
    }
    for (&loc, &v) in &ix.f.blocks[&at].params {
        let name = if at == ix.graph.entry && ix.graph.incoming[&at].is_empty() {
            format!("entry.{loc}")
        } else {
            format!("pre({at:#x}).{loc}")
        };
        model.input(v, loc.ty(), name);
    }
    replay(ix, model, at, &[], budget)?;
    let mut values = BTreeMap::new();
    for c in changes {
        let seed = if let Some(loc) = c.register {
            model.resolve(initial.arguments(ix.f)[&loc])
        } else {
            let bytes = translate(ix, &[edge], lanes(&c.versions), budget)?;
            if let Some(v) = writer(&bytes)
                && ix.defs.definition(v)?.ty == c.ty
            {
                model.resolve(v)
            } else {
                model.fresh(c.ty, format!("first.word({})", c.versions[0]))
            }
        };
        values.insert(c.parameter, seed);
    }
    // Equal numeric addresses before and after the loop do not establish
    // identity. The exit model binds only proved header versions below.
    model.words.clear();
    Some(values)
}

fn linear(c: &Change) -> Option<(Type, i64)> {
    match c.update {
        Update::Affine {
            parameter,
            width,
            delta,
        } if parameter == c.parameter => Some((width, delta)),
        _ => None,
    }
}

struct Formula {
    width: Type,
    delta: i64,
    driver: Option<(Value, i64)>,
}

fn formula(c: &Change, steps: &BTreeMap<Value, (Type, i64)>) -> Option<Formula> {
    if let Some((width, delta)) = linear(c) {
        return Some(Formula {
            width,
            delta,
            driver: None,
        });
    }
    let Update::Sum {
        left,
        right,
        width,
        delta,
    } = c.update
    else {
        return None;
    };
    let v = if left == c.parameter {
        right
    } else if right == c.parameter {
        left
    } else {
        return None;
    };
    let &(w, step) = steps.get(&v)?;
    (w.bits() >= width.bits()).then_some(Formula {
        width,
        delta,
        driver: Some((v, step)),
    })
}

struct Trips {
    n: Value,
    pairs: Value,
    zero: Value,
}

impl Trips {
    fn new(m: &mut Model<'_>, n: Value, rule: &str) -> Self {
        let (pairs, zero) = if rule == "symbolic" {
            // A general loop may run for more than 2^64 trips. Neither
            // this predicate nor the triangular number follows from the
            // low word of an unknown-length count.
            (
                m.fresh(Type::I64, "pairs(n)".into()),
                m.fresh(Type::I1, "zero_trips".into()),
            )
        } else {
            let zero = m.literal(Type::I64, 0);
            let condition = m.calc(Type::I1, Op::binary(Binary::Eq, n, zero));
            (m.pairs(n), condition)
        };
        Self { n, pairs, zero }
    }

    fn project(
        &self,
        m: &mut Model<'_>,
        c: &Change,
        f: &Formula,
        first: &BTreeMap<Value, Value>,
    ) -> Value {
        let w = f.width;
        let start = first[&c.parameter];
        let mut result = m.resize(start, w);
        let n = m.resize(self.n, w);
        let increment = m.literal(w, f.delta as u64);
        if let Some((driver, step)) = f.driver {
            let initial = m.resize(first[&driver], w);
            // Keep n*initial shared between sums even when one uses
            // the post-increment driver and another uses the old one.
            let base = m.bin(Binary::Mul, n, initial);
            result = m.bin(Binary::Add, result, base);
            let pairs = m.resize(self.pairs, w);
            let step = m.literal(w, step as u64);
            let extra = m.bin(Binary::Mul, pairs, step);
            result = m.bin(Binary::Add, result, extra);
        }
        let total = m.bin(Binary::Mul, n, increment);
        result = m.bin(Binary::Add, result, total);
        if c.ty != w {
            // A narrow write clears upper bits only on a trip that
            // actually happens. Preserve the full seed on a bypass.
            let extended = m.resize(result, c.ty);
            return m.calc(c.ty, Op::select(self.zero, start, extended));
        }
        result
    }
}

fn selected_edge(ix: &Index<'_>, at: u32, condition: &Term) -> Option<usize> {
    let bit = condition.known.concrete(Type::I1)?;
    ix.graph.outgoing[&at].iter().copied().find(|&id| {
        ix.graph.edges[id]
            .guard
            .is_some_and(|g| g.when == (bit != 0))
    })
}

fn project(
    ix: &Index<'_>,
    region: &Loop,
    slots: &mut Vec<(Type, Bits)>,
    budget: &mut usize,
    limited: &mut bool,
    joins: &mut joins::Analysis,
) -> Option<Projection> {
    let header = region.header?;
    let [initial_edge] = *region.incoming.as_slice() else {
        return None;
    };
    if header == ix.graph.entry || region.parent.is_some() || region.state_limited {
        return None;
    }
    let path = ix.route(region)?;
    let back_edge = *path.last()?;
    let exit_edge = region.exits[0];
    if ix.graph.incoming[&header].len() != 2 || ix.graph.edges[initial_edge].to != header {
        return None;
    }
    let candidates = changes(ix, &path, budget)?;
    if candidates.len() > MAX_STATES {
        *limited = true;
        return None;
    }
    let steps: BTreeMap<_, _> = candidates
        .iter()
        .filter_map(|c| Some((c.parameter, linear(c)?)))
        .collect();
    let changing = |c: &Change, f: &Formula| f.driver.is_some() || f.delta != 0 || f.width != c.ty;
    if !candidates
        .iter()
        .any(|c| formula(c, &steps).is_some_and(|f| changing(c, &f)))
    {
        return None;
    }
    let mut m = Model::new(slots);
    let first = first_values(ix, &mut m, initial_edge, &candidates, budget)?;
    let registers = candidates
        .iter()
        .filter_map(|c| Some((c.register?, first[&c.parameter])))
        .collect();
    let (n, count_rule) = count(&mut m, region.counted_exit.as_ref(), &registers)?;
    let trips = Trips::new(&mut m, n, count_rule);
    let mut state = Vec::new();
    let mut roots = vec![n];
    let mut bound = BTreeSet::new();
    let mut changed_words = BTreeMap::new();
    for c in &candidates {
        let Some(f) = formula(c, &steps) else {
            continue;
        };
        let seed = first[&c.parameter];
        let v = if changing(c, &f) {
            trips.project(&mut m, c, &f, &first)
        } else {
            seed
        };
        if c.register.is_some() {
            m.alias(c.parameter, v);
            bound.insert(c.parameter);
        } else {
            m.words.insert(c.versions.clone(), v);
        }
        if changing(c, &f) {
            roots.extend([seed, v]);
            if !c.versions.is_empty() {
                changed_words.insert(c.versions.clone(), c.parameter);
            }
            state.push((c, f, v));
        }
    }
    for (&loc, &p) in &ix.f.blocks[&header].params {
        if !bound.contains(&p) {
            m.input(p, loc.ty(), format!("exit.{loc}"));
        }
    }
    replay(ix, &mut m, header, &[], budget)?;
    let mut continuation = Vec::new();
    let mut reloads = BTreeMap::new();
    let mut returned = None;
    let mut branch = None;
    let mut edge = exit_edge;
    for _ in 0..64 {
        let e = ix.graph.edges[edge];
        if e.boundary.is_some()
            || e.back_edge
            || e.to == ix.graph.entry
            || ix.graph.incoming[&e.to] != [edge]
            || ix.graph.innermost(e.to).is_some()
        {
            break;
        }
        continuation.push(edge);
        let block = &ix.f.blocks[&e.to];
        for (&loc, &p) in &block.params {
            m.alias(p, e.arguments(ix.f)[&loc]);
        }
        replay(ix, &mut m, e.to, &continuation, budget)?;
        for d in &block.definitions {
            let Some(bytes) = ix.memory.loads.get(&d.value) else {
                continue;
            };
            let bytes = translate(ix, &continuation, bytes.clone(), budget)?;
            if let Some(ids) = bytes
                .iter()
                .map(|b| match b {
                    ByteDef::Phi { version } => Some(*version),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
                && let Some(&v) = changed_words.get(&ids)
            {
                reloads.insert(d.value, v);
            }
        }
        if let Exit::Return { outputs } = &block.exit {
            if let Some(&rax) = outputs.get(&Location::Rax) {
                let value = m.resolve(rax);
                roots.push(value);
                returned = Some((block.exit_rva, value));
            }
            break;
        }
        if let Exit::Branch { condition, .. } = &block.exit {
            let value = m.resolve(*condition);
            roots.push(value);
            branch = Some((e.to, block.exit_rva, value));
            break;
        }
        let [next] = ix.graph.outgoing[&e.to].as_slice() else {
            break;
        };
        edge = *next;
    }
    let reconvergence = branch.and_then(|(at, _, _)| joins.follow(ix, &m, &continuation, at));
    let (stats, _) = m.simplify(&roots, (*budget).min(120_000));
    charge(budget, stats.work)?;
    if stats.budget_cut {
        *limited = true;
        return None;
    }
    let (expressions, omitted_expressions) = m.expressions(&roots, ix);
    let state = state
        .into_iter()
        .map(|(c, f, v)| State {
            parameter: c.parameter,
            register: c.register,
            entry_rsp_offset: if c.versions.is_empty() {
                None
            } else {
                ix.stack_offset(&c.versions)
            },
            versions: c.versions.clone(),
            writer: c.writer,
            width: f.width,
            first: m.term(first[&c.parameter], ix),
            delta: f.delta,
            driver: f.driver.map(|d| d.0),
            driver_step: f.driver.map(|d| d.1),
            at_exit: m.term(v, ix),
        })
        .collect();
    Some(Projection {
        header,
        initial_edge,
        back_edge,
        exit_edge,
        count_rule,
        back_edges: m.term(n, ix),
        state,
        continuation,
        reloads,
        reconvergence,
        return_site: returned.map(|(site, _)| site),
        return_rax: returned.map(|(_, v)| m.term(v, ix)),
        branch: branch.map(|(at, site, v)| {
            let condition = m.term(v, ix);
            let selected_edge = selected_edge(ix, at, &condition);
            Branch {
                site,
                condition,
                selected_edge,
            }
        }),
        expressions,
        omitted_expressions,
    })
}

pub(super) fn analyze(ix: &Index<'_>, slots: &mut Vec<(Type, Bits)>) -> Report {
    let mut out = Report::default();
    let mut budget = WORK;
    let mut joins = joins::Analysis::new();
    for region in &ix.graph.loops {
        slots.truncate(ix.f.value_count());
        if let Some(row) = project(ix, region, slots, &mut budget, &mut out.limited, &mut joins) {
            if let Some(r) = &row.reconvergence {
                r.publish(&mut out.exit_facts);
            }
            if let Some(&last) = row.continuation.last() {
                // Key by the actual continuation SSA, never the projected
                // representative, which might belong to a previous visit.
                let block = &ix.f.blocks[&ix.graph.edges[last].to];
                let fact = match &block.exit {
                    Exit::Return { outputs } => {
                        outputs.get(&Location::Rax).zip(row.return_rax.as_ref())
                    }
                    Exit::Branch { condition, .. } => {
                        row.branch.as_ref().map(|b| (condition, &b.condition))
                    }
                    _ => None,
                };
                if let Some((&v, term)) = fact
                    && term.known.known != 0
                {
                    out.exit_facts.insert(v, term.known);
                }
            }
            out.loops.push(row);
        }
        if budget == 0 {
            out.limited = true;
            break;
        }
    }
    out.work = WORK - budget;
    out.join_work = WORK - joins.budget;
    out.limited |= joins.limited || joins.budget == 0;
    out
}
