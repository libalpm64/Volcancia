//! Recover the value of a block parameter on paths that reach its join.
//! Work backwards from *every* incoming edge. A fork contributes a select
//! only when both successors can reach the join with different edge IDs.
//! This is a value summary, never a change to the execution CFG.
use super::*;
use std::sync::Arc;

#[derive(Debug)]
pub(in super::super) enum Choice {
    Edge(usize),
    Branch {
        site: u32,
        guard: JoinGuard,
        yes: Arc<Choice>,
        no: Arc<Choice>,
    },
}

type Plan = Result<Arc<Choice>, &'static str>;

impl Choice {
    // Reuse the exact edge partition for a predicate after this RET.
    // An unknown leaf or an over-budget tree invalidates the whole rule.
    pub(in super::super) fn rule(&self, outcomes: &BTreeMap<usize, bool>) -> Option<Json> {
        fn map(
            node: &Choice,
            outcomes: &BTreeMap<usize, bool>,
            budget: &mut usize,
            depth: u8,
        ) -> Option<(Json, String)> {
            *budget = budget.checked_sub(1)?;
            let depth = depth.checked_sub(1)?;
            match node {
                Choice::Edge(id) => {
                    let taken = outcomes.get(id)?;
                    Some((json!({"edge":id,"taken":taken}), taken.to_string()))
                }
                Choice::Branch {
                    site,
                    guard,
                    yes,
                    no,
                } => {
                    let (y, a) = map(yes, outcomes, budget, depth)?;
                    let (n, b) = map(no, outcomes, budget, depth)?;
                    let test = format!("branch({site:#x})");
                    let text = match (a.as_str(), b.as_str()) {
                        ("true", "false") => test,
                        ("false", "true") => format!("!{test}"),
                        ("false", _) => format!("(!{test} && {b})"),
                        (_, "false") => format!("({test} && {a})"),
                        ("true", _) => format!("({test} || {b})"),
                        (_, "true") => format!("(!{test} || {a})"),
                        _ => format!("select({test}, {a}, {b})"),
                    };
                    Some((
                        json!({"site":site,"condition":guard.condition,
                        "last_visit":guard.last_visit,"when_true":y,"when_false":n}),
                        text,
                    ))
                }
            }
        }
        let (tree, taken_if) = map(self, outcomes, &mut 63, 12)?;
        Some(json!({"tree":tree, "taken_if":taken_if}))
    }
}

pub(super) struct Plans {
    order: HashMap<u32, usize>,
    plans: HashMap<u32, Plan>,
    edges: usize,
    nodes: usize,
}

impl Default for Plans {
    fn default() -> Self {
        Self {
            order: HashMap::new(),
            plans: HashMap::new(),
            edges: 65_536,
            nodes: 65_536,
        }
    }
}

impl Plans {
    pub(super) fn get(&mut self, f: &Function, control: &flow::Control, at: u32) -> Plan {
        if let Some(plan) = self.plans.get(&at) {
            return plan.clone();
        }
        if self.order.is_empty() {
            self.order = memory_flow::order(f)
                .into_iter()
                .enumerate()
                .map(|(i, at)| (at, i))
                .collect();
        }
        let plan = self.build(control, at);
        self.plans.insert(at, plan.clone());
        plan
    }

    fn build(&mut self, c: &flow::Control, at: u32) -> Plan {
        // Only queried for joins *outside* loops. For a route through a
        // natural loop, its last visit to the header suffices to select
        // the exit. This cuts control history only. Never replace a loop
        // parameter with its initial value or infer that the loop exits.
        let mut pending = BTreeMap::<usize, Vec<(usize, Arc<Choice>)>>::new();
        let mut head = at;
        let mut next = None::<Arc<Choice>>;
        let mut work = 256usize;
        loop {
            let ids = &c.incoming[&head];
            if head == c.entry || ids.is_empty() {
                return Err("external_entry");
            }
            work = work.checked_sub(ids.len()).ok_or("join_edge_limit")?;
            self.edges = self.edges.checked_sub(ids.len()).ok_or("join_work_limit")?;
            for &id in ids {
                let edge = c.edges[id];
                let rank = *self.order.get(&edge.from).ok_or("missing_predecessor")?;
                if edge.back_edge {
                    continue;
                }
                if rank >= self.order[&head] {
                    return Err("cyclic_predecessor");
                }
                if let Some(region) = c.innermost(edge.from)
                    && (c.nesting_limited || region.header.is_none() || region.parent.is_some())
                {
                    return Err("complex_loop");
                }
                let value = next.clone().unwrap_or_else(|| Arc::new(Choice::Edge(id)));
                pending.entry(rank).or_default().push((id, value));
            }
            let (_, arms) = pending.pop_last().ok_or("missing_predecessor")?;
            let first = c.edges[arms[0].0];
            head = first.from;
            let value = match &arms[..] {
                [(_, v)] => v.clone(),
                [(_, a), (id, b)] => {
                    let second = c.edges[*id];
                    let (Some(g), Some(h)) = (first.guard, second.guard) else {
                        return Err("unmatched_branch");
                    };
                    if head != second.from || g.condition != h.condition || g.when == h.when {
                        return Err("unmatched_branch");
                    }
                    if Arc::ptr_eq(a, b) {
                        a.clone()
                    } else {
                        let (yes, no) = if g.when { (a, b) } else { (b, a) };
                        Arc::new(Choice::Branch {
                            site: first.site,
                            guard: JoinGuard {
                                condition: g.condition,
                                last_visit: c.innermost(head).and_then(|l| l.header),
                            },
                            yes: yes.clone(),
                            no: no.clone(),
                        })
                    }
                }
                _ => return Err("unmatched_branch"),
            };
            if pending.is_empty() {
                return Ok(value);
            }
            next = Some(value);
        }
    }
}

impl Project<'_> {
    pub(super) fn unresolved(&self, ssa: Value, ty: Type) -> Form {
        let Some((block, location)) = self.copies.parameter(ssa) else {
            return Form::open(ssa, ty, "unknown_source");
        };
        let reason = if self.control.innermost(block).is_some() {
            "loop_state"
        } else if block == self.control.entry {
            "entry_parameter"
        } else if self.control.incoming[&block].len() >= 2 {
            "join"
        } else {
            "unresolved_parameter"
        };
        Form::new(
            format!("unknown({ssa})"),
            "open",
            ty,
            Expr::Unknown {
                ssa,
                block,
                location,
                reason,
            },
        )
    }

    pub(super) fn expand_joins(&mut self, original: Form) -> Form {
        if self.joins.nodes == 0 {
            return original;
        }
        let mut budget = self.joins.nodes.min(128);
        let start = budget;
        let candidate = self.expand(&original, &mut budget, 20);
        self.joins.nodes -= start - budget;
        candidate.unwrap_or(original)
    }

    fn expand(&mut self, form: &Form, work: &mut usize, depth: u8) -> Option<Form> {
        if form.status != "open" || depth == 0 || *work == 0 {
            return None;
        }
        match &form.expr {
            Expr::Unknown {
                ssa,
                block,
                location,
                reason: "join",
            } => {
                *work -= 1;
                match self.joins.get(self.f, self.control, *block) {
                    Ok(choice) => self.choice(&choice, *location, work, depth - 1),
                    Err(reason) => {
                        let mut out = form.clone();
                        out.expr = Expr::Unknown {
                            ssa: *ssa,
                            block: *block,
                            location: *location,
                            reason,
                        };
                        Some(out)
                    }
                }
            }
            Expr::Apply { op, args, site, .. } => {
                let mut changed = false;
                let args = args
                    .iter()
                    .map(|a| {
                        if let Some(next) = self.expand(a, work, depth - 1) {
                            changed = true;
                            next
                        } else {
                            a.clone()
                        }
                    })
                    .collect();
                if !changed {
                    return None;
                }
                let out = Form::op(
                    &Definition {
                        value: Value(0),
                        ty: form.ty,
                        rva: *site,
                        op: *op,
                    },
                    args,
                );
                (out.text.len() <= 2048).then_some(out)
            }
            _ => None,
        }
    }

    fn operand(&mut self, v: Value, work: &mut usize, depth: u8) -> Option<Form> {
        if *work == 0 || depth == 0 {
            return None;
        }
        let form = self.form(v, work, depth.min(12));
        Some(self.expand(&form, work, depth - 1).unwrap_or(form))
    }

    fn choice(
        &mut self,
        choice: &Choice,
        loc: Location,
        work: &mut usize,
        depth: u8,
    ) -> Option<Form> {
        if depth == 0 || *work == 0 {
            return None;
        }
        *work -= 1;
        match choice {
            Choice::Edge(id) => {
                let e = self.control.edges[*id];
                if e.boundary == Some(flow::Boundary::UnknownCall) {
                    if self.control.innermost(e.from).is_some() {
                        return None;
                    }
                    // The continuation arguments of an opaque call are
                    // placeholders. Never read them as post-call values.
                    return Some(Form::new(
                        format!("after_call({:#x}).{loc}", e.site),
                        "post_call",
                        loc.ty(),
                        Expr::Source(
                            Origin::AfterCall {
                                site: e.site,
                                location: loc,
                            },
                            0,
                        ),
                    ));
                }
                let v = self.control.joins[&e.to].arguments[id].as_ref()?[&loc];
                self.operand(v, work, depth - 1)
            }
            Choice::Branch {
                site,
                guard: evidence,
                yes,
                no,
            } => {
                // Keep space for the other route when an operand expands
                // into a large SSA tree. Unspent work stays available.
                let reserve = (*work / 3).min(12) * 2;
                *work -= reserve;
                let guard = self.operand(evidence.condition, work, depth - 1);
                *work += reserve;
                let guard = guard?;
                let reserve = (*work / 2).min(12);
                *work -= reserve;
                let yes = self.choice(yes, loc, work, depth - 1);
                *work += reserve;
                let yes = yes?;
                let no = self.choice(no, loc, work, depth - 1)?;
                Form::select(*site, *evidence, guard, yes, no)
            }
        }
    }
}

impl Form {
    pub(super) fn select(
        site: u32,
        evidence: JoinGuard,
        guard: Self,
        yes: Self,
        no: Self,
    ) -> Option<Self> {
        if guard.ty != Type::I1 || yes.ty != no.ty {
            return None;
        }
        // Do not identify reads or calls by their rendered text.
        if yes == no
            && matches!(
                yes.expr,
                Expr::Constant(_) | Expr::Source(Origin::Entry { .. }, _)
            )
        {
            return Some(yes);
        }
        if guard.text.len() + yes.text.len() + no.text.len() + 12 > 2048 {
            return None;
        }
        let d = Definition {
            value: Value(0),
            ty: yes.ty,
            rva: site,
            op: Op::select(Value(0), Value(1), Value(2)),
        };
        let mut form = Form::op(&d, vec![guard, yes, no]);
        if let Expr::Apply {
            site: at, guard, ..
        } = &mut form.expr
        {
            *at = site;
            *guard = Some(evidence);
        }
        Some(form)
    }
}
