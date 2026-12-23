//! Recover a conditional branch computed by the caller after a call. The
//! projection names memory reads at their sites and keeps frame identities
//! separate. It neither supplies missing memory nor predicts reachability.
use super::*;
use crate::x64::{Decoded, Flow};

/// Keep only the pure one-bit condition, never the potentially faulting
/// operand of a conditional move. A selected arm describes a value on
/// successful completion and says nothing about skipped memory effects.
#[derive(Debug)]
pub(super) struct Selection {
    site: u32,
    instruction: String,
    width: u8,
    test: Condition,
}

impl Selection {
    pub(super) fn capture(
        at: u32,
        ins: &Decoded,
        p: &lift::Pattern,
        live: &BTreeMap<Location, u64>,
    ) -> Option<Self> {
        let (root, width) = p.definitions.iter().find_map(|d| match d.op {
            Op::Select { condition, .. } => Some((condition, d.ty.bits())),
            _ => None,
        })?;
        let mut needed = BTreeSet::from([root]);
        let mut ops = Vec::new();
        for d in p.definitions.iter().rev() {
            if !needed.remove(&d.value) {
                continue;
            }
            if d.ty != Type::I1 || !matches!(d.op, Op::Binary { .. } | Op::Not { .. }) {
                return None;
            }
            let mut op = d.op;
            op.operands(|v| {
                needed.insert(*v);
            });
            ops.push(d.clone());
        }
        ops.reverse();
        let mut flags = Bindings::new();
        for (&loc, &v) in &p.params {
            if !needed.remove(&v) {
                continue;
            }
            if !Location::FLAGS.contains(&loc) || live.get(&loc) == Some(&0) {
                return None;
            }
            flags.insert(loc, v);
        }
        if flags.is_empty() || !needed.is_empty() {
            return None;
        }
        Some(Self {
            site: at,
            instruction: ins.to_string(),
            width,
            test: Condition {
                inputs: flags,
                ops,
                root,
                slot_count: root.0 as usize + 1,
                incomplete: false,
            },
        })
    }

    pub(super) fn describe(
        &self,
        start: usize,
        uses: &[Json],
        text: &mut String,
        summary: Option<&Summary>,
        projections: &BTreeMap<Location, propagation::Projection>,
    ) -> Option<Json> {
        let mut evidence = BTreeMap::new();
        for &loc in self.test.inputs.keys() {
            let i = uses
                .iter()
                .position(|u| u["read"]["location"] == json!(loc))?;
            evidence.insert(loc, format!("#/uses/{}", start + i));
        }
        let outcome = self.test.outcome(summary, projections);
        let arm = outcome["taken"]
            .as_bool()
            .map(|yes| if yes { "source" } else { "destination" });
        let status = outcome["status"].as_str()?;
        let u = uses.first()?;
        writeln!(
            text,
            "  {:#x} call   {:#x} {} selects {} [{}]",
            u["site"].as_u64()?,
            self.site,
            self.instruction,
            arm.unwrap_or("?"),
            status
        )
        .ok()?;
        Some(
            json!({"caller":u["caller"],"site":u["site"],"callee":u["callee"],
            "read_at":self.site,"instruction":self.instruction,"width":self.width,
            "selected_operand":arm,"status":status,"flag_evidence":evidence,"outcome":outcome}),
        )
    }
}

#[derive(Debug)]
pub(super) struct Predicate {
    pub branch: u32,
    target: i64,
    fallthrough: u32,
    condition: String,
    test: Condition,
    producers: BTreeSet<u32>,
    via: Option<(u32, u32)>,
}

#[derive(Debug)]
struct Condition {
    inputs: Bindings,
    ops: Vec<Definition>,
    root: Value,
    slot_count: usize,
    incomplete: bool,
}

impl Condition {
    // Evaluate the reduced one-bit SSA slice with each RET's own outputs.
    // No branch guards or unobserved memory contents are assumed here.
    fn outcome(
        &self,
        summary: Option<&Summary>,
        projections: &BTreeMap<Location, propagation::Projection>,
    ) -> Json {
        let open = |reason| json!({"status":"open","taken":null,"reason":reason});
        if self.incomplete {
            return open("undefined_operand");
        }
        let Some(summary) = summary else {
            return open("no_direct_summary");
        };
        if summary.returns.is_empty() {
            return open("no_modeled_return");
        }
        if summary.returns.len() > propagation::MAX_RETURNS {
            return open("return_limit");
        }
        if projections.is_empty() {
            return open("missing_projection");
        }
        let mut slots = vec![(Type::I1, Bits::default()); self.slot_count];
        let mut cases = Vec::new();
        let mut agreed: Option<Bits> = None;
        let mut unknown = false;
        let mut work = 0;
        let mut guards = Vec::new();
        for ret in &summary.returns {
            // A caller can specialize a join before this predicate is evaluated.
            // The unspecialized epilogue cases can then include incompatible
            // states. Use the whole specialized result in that case, without
            // inferring which specific predecessor executed.
            let specialized = ret.incoming_cases.iter().any(|arm| {
                arm.bits.iter().any(|(loc, b)| {
                    projections.get(loc).is_some_and(|p| {
                        p.specialized
                            && p.by_return
                                .get(&ret.site)
                                .copied()
                                .unwrap_or(p.bits)
                                .refine(*b)
                                .is_none()
                    })
                })
            });
            let split = !specialized
                && ret
                    .incoming_cases
                    .iter()
                    .any(|a| a.bits.keys().any(|loc| self.inputs.contains_key(loc)));
            let mut arms = Vec::new();
            let mut directions = BTreeMap::new();
            let mut common: Option<Bits> = None;
            let count = if split { ret.incoming_cases.len() } else { 1 };
            work += count;
            if work > propagation::MAX_RETURNS {
                return open("return_limit");
            }
            for i in 0..count {
                let edge = split.then(|| &ret.incoming_cases[i]);
                for (&loc, &id) in &self.inputs {
                    let mut bits = projections.get(&loc).map_or_else(Bits::default, |p| {
                        p.by_return.get(&ret.site).copied().unwrap_or(p.bits)
                    });
                    if let Some(b) = edge.and_then(|a| a.bits.get(&loc)) {
                        let Some(combined) = bits.refine(*b) else {
                            return open("conflicting_bit_facts");
                        };
                        bits = combined;
                    }
                    slots[id.0 as usize] = (loc.ty(), bits);
                }
                for d in &self.ops {
                    slots[d.value.0 as usize] = (d.ty, eval::eval(d, &slots));
                }
                let bit = slots[self.root.0 as usize].1;
                let taken = bit.concrete(Type::I1).map(|v| v != 0);
                unknown |= taken.is_none();
                let guard = if let Some(a) = edge {
                    ret.required_guards.get(&a.edge)
                } else if ret.incoming_cases.is_empty() {
                    ret.required_guards.values().next()
                } else {
                    None
                };
                if let (Some(g), Some(taken)) = (guard, taken) {
                    guards.push((g, taken == g.when));
                }
                if let Some(a) = edge {
                    if let Some(v) = taken {
                        directions.insert(a.edge, v);
                    }
                    arms.push(
                        json!({"edge":a.edge, "from":a.from, "site":a.site, "arm":a.arm,
                        "taken":taken,"required_guard":guard}),
                    );
                }
                common = Some(common.map_or(bit, |prior| prior.merge(bit)));
            }
            let bit = common.expect("at least one arm per return");
            let mut case = json!({"site":ret.site,"taken":bit.concrete(Type::I1).map(|n|n!=0)});
            if specialized {
                case["caller_specialized"] = json!(true);
            } else if split {
                case["by_edge"] = Json::Array(arms);
                if bit.known == 0
                    && directions.len() == count
                    && let Some(rule) = ret
                        .routes
                        .as_ref()
                        .and_then(|routes| routes.rule(&directions))
                {
                    case["decision_rule"] = rule;
                }
            } else if ret.incoming_cases.is_empty()
                && let Some(g) = ret.required_guards.values().next()
            {
                case["required_guard"] = json!(g);
            }
            cases.push(case);
            agreed = Some(agreed.map_or(bit, |prior| prior.merge(bit)));
        }
        let partial = self
            .inputs
            .keys()
            .any(|loc| projections.get(loc).is_none_or(|p| p.partial));
        let mut result = match agreed.and_then(|b| b.concrete(Type::I1)) {
            Some(v) => {
                json!({"status":if partial {"partial"} else {"constant"},
                    "taken":v != 0,"reason":"all_modeled_returns"})
            }
            None if unknown => open("unknown_operand"),
            None => open("different_outcomes"),
        };
        // Require every modeled case, both polarities and the very same
        // SSA guard. Rendered text alone cannot establish this relation.
        if guards.len() == work
            && let Some(&(first, same)) = guards.first()
            && guards.iter().all(|(g, direct)| {
                g.site == first.site && g.condition == first.condition && *direct == same
            })
            && guards.iter().any(|(g, _)| g.when != first.when)
        {
            result["callee_branch"] = json!({"site":first.site,"condition":first.condition,
                "relation":if same {"same"} else {"inverted"},"form":first.form});
        }
        result["partial"] = json!(partial);
        result["by_return"] = Json::Array(cases);
        result
    }
}

impl Predicate {
    pub(super) fn describe(
        &self,
        rows: &BTreeMap<u32, Row>,
        caller: u32,
        call: &uses::Call,
    ) -> Json {
        let mut bindings = BTreeMap::new();
        let mut projections = BTreeMap::new();
        for &loc in self.test.inputs.keys() {
            let (status, frames) = trace(rows, call, loc);
            // The first frame's expression is in callee coordinates. A
            // projected input, if present, is explicitly in the caller.
            let mut view = json!({"status":status,"callee_output":frames.first()});
            if let Some(mut p) = propagation::project(rows, caller, call, loc, loc.ty().mask()) {
                view["caller_binding"] = p.report.take();
                projections.insert(loc, p);
            }
            bindings.insert(loc, view);
        }
        let summary = direct(call)
            .and_then(|entry| rows.get(&entry))
            .and_then(|r| r.summary.as_ref());
        let mut outcome = self.test.outcome(summary, &projections);
        if let Some(taken) = outcome["taken"].as_bool() {
            outcome["next_rva"] = json!(if taken {
                self.target
            } else {
                i64::from(self.fallthrough)
            });
        }
        json!({"caller":caller,"site":call.site,"callee":direct(call),"outcome":outcome,
            "branch":self.branch,"target":self.target,"fallthrough":self.fallthrough,
            "taken_if":self.condition,"bindings":bindings,"producer_sites":self.producers,
            "bare_return":self.via.map(|(at,target)|json!({"site":at,"callee":target})),
            "incomplete":self.test.incomplete,
            "scope":"Conditional on normal continuation. post.* names the state after the selected call. Reads are site-local."})
    }
}

/// Only the decoded one-byte near RET at a known entry qualifies. We can
/// carry an already-computed flag to the immediately following branch.
/// No caller load is forwarded across the return-address write.
pub(super) fn bare_return(a: &Analyzer<'_>, call: &Decoded) -> Option<u32> {
    let entry = u32::try_from(call.direct_target()?).ok()?;
    let range = a
        .map()
        .lookup(entry)
        .map(|f| cfg::CodeRange::from(f.range))
        .or_else(|| a.discovery().ok()?.lookup(entry).map(|c| c.range))?;
    if range.begin_rva != entry || range.end_rva.checked_sub(entry)? != 1 {
        return None;
    }
    let g = a.at(entry).ok()?;
    let ins = &g.instructions().next()?.instruction;
    (g.issues.is_empty()
        && ins.flow == Flow::Return
        && ins.mnemonic == "ret"
        && ins.len == 1
        && ins.modifier.is_none()
        && ins.operands.is_empty())
    .then_some(entry)
}

#[derive(Default)]
struct Slice {
    registers: Bindings,
    inputs: BTreeMap<Value, Location>,
    slots: Vec<(Type, Bits)>,
    ops: HashMap<Value, Op>,
    sites: HashMap<Value, u32>,
}

impl Slice {
    fn fresh(&mut self, ty: Type) -> Value {
        let id = Value(self.slots.len() as u32);
        self.slots.push((ty, Bits::default()));
        id
    }

    fn append(&mut self, at: u32, ins: &Decoded) -> Option<Option<Value>> {
        let p = lift::pattern(at, ins, false).ok()?;
        if self.slots.len() + p.params.len() + p.definitions.len() > 4096 {
            return None;
        }
        let mut ids = HashMap::new();
        for (loc, v) in p.params {
            let id = if let Some(&id) = self.registers.get(&loc) {
                id
            } else {
                let id = self.fresh(loc.ty());
                self.inputs.insert(id, loc);
                self.registers.insert(loc, id);
                id
            };
            ids.insert(v, id);
        }
        for d in p.definitions {
            let mut op = d.op;
            op.operands(|v| *v = ids[v]);
            let id = self.fresh(d.ty);
            self.sites.insert(id, at);
            self.ops.insert(id, op);
            ids.insert(d.value, id);
        }
        for (loc, v) in p.results {
            self.registers.insert(loc, ids[&v]);
        }
        Some(p.predicate.map(|v| ids[&v]))
    }
}

pub(super) fn build(
    seq: &[(u32, Decoded)],
    branch: u32,
    ins: &Decoded,
    via: Option<(u32, u32)>,
) -> Option<Predicate> {
    let mut s = Slice::default();
    for (at, i) in seq {
        s.append(*at, i)?;
    }
    let root = s.append(branch, ins)??;
    // Direct flag reads are already covered by the original decisions.
    if s.inputs.contains_key(&root)
        || matches!(s.ops.get(&root),Some(Op::Not{source}) if s.inputs.contains_key(source))
    {
        return None;
    }
    let mut aliases = HashMap::new();
    let (stats, _) = symbolic::reduce(&[root], &mut s.ops, &mut s.slots, &mut aliases, 80_000);
    if stats.budget_cut {
        return None;
    }
    let root = aliases.get(&root).copied().unwrap_or(root);
    let mut terms = HashMap::new();
    let mut inputs = Bindings::new();
    let mut ops = Vec::new();
    let mut producers = BTreeSet::new();
    let mut incomplete = false;
    let evidence = Evidence::default();
    for (&id, &loc) in &s.inputs {
        let mut term = Term::plain(format!("post.{loc}"));
        term.width = loc.ty().bits();
        terms.insert(id, term);
    }
    if let Some(&loc) = s.inputs.get(&root) {
        inputs.insert(loc, root);
    }
    for id in symbolic::order(&[root], &s.ops) {
        let ty = s.slots[id.0 as usize].0;
        let mut op = s.ops[&id];
        op.operands(|v| {
            if let Some(&loc) = s.inputs.get(v) {
                inputs.insert(loc, *v);
            }
        });
        let site = s.sites.get(&id).copied();
        producers.extend(site);
        ops.push(Definition {
            value: id,
            ty,
            rva: site.unwrap_or(branch),
            op,
        });
        let mut term = match op {
            Op::Load { address, .. } => Term::plain(format!(
                "read{}({})@{:#x}",
                ty.bits(),
                terms.get(&address)?.text,
                site?
            )),
            Op::Undefined => {
                incomplete = true;
                Term::plain(format!("undefined({id})"))
            }
            _ => project::render_definition(
                ops.last()?,
                None,
                &terms,
                &mut project::Annotation::default(),
                None,
                &evidence,
            ),
        };
        if term.text.len() > 384 {
            return None;
        }
        term.width = ty.bits();
        terms.insert(id, term);
    }
    // Without a post-state GPR or flag dependency this would describe an
    // unrelated local check and should not be attributed to the callee.
    if !inputs
        .keys()
        .any(|l| *l != Location::Rsp && (Location::GPRS.contains(l) || Location::FLAGS.contains(l)))
    {
        return None;
    }
    Some(Predicate {
        branch,
        target: ins.direct_target()?,
        fallthrough: branch.checked_add(ins.len.into())?,
        condition: terms.remove(&root)?.text,
        test: Condition {
            inputs,
            ops,
            root,
            slot_count: s.slots.len(),
            incomplete,
        },
        producers,
        via,
    })
}
