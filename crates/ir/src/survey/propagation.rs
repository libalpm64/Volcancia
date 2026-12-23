//! Instantiate a shared return expression at one direct call. A callee
//! entry symbol reads the matching pre-CALL binding in its parent frame.
//! A post-call symbol opens a new frame, even when used inside arithmetic.
use super::*;
use flow::copies::Origin;
use outputs::{Expr, Form};
#[path = "propagation_cases.rs"]
mod cases;
pub(super) use cases::{annotate, conditional};

#[derive(Default, Serialize)]
pub(super) struct Inputs {
    sites: BTreeMap<u32, Site>,
    limited: bool,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub(super) stack_reads: BTreeMap<u32, Json>,
}

impl Inputs {
    pub(super) fn forms(&self) -> impl Iterator<Item = &Form> {
        self.sites
            .values()
            .flat_map(|s| s.values.values().map(|b| &b.form))
    }
}

#[derive(Serialize)]
struct Site {
    target: u32,
    values: BTreeMap<Location, Binding>,
}

#[derive(Serialize)]
struct Binding {
    ssa: Value,
    form: Form,
    #[serde(skip_serializing_if = "Option::is_none")]
    known_bits: Option<Bits>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stack_site: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    bit_proof: Option<Json>,
}

fn tracked(loc: Location) -> bool {
    loc != Location::Rsp && (Location::GPRS.contains(&loc) || Location::FLAGS.contains(&loc))
}

pub(super) fn inputs(ix: &Index<'_>, facts: &Facts) -> Inputs {
    let mut out = Inputs::default();
    let mut projection = None;
    for b in ix.f.blocks.values() {
        let (target, inputs) = match &b.exit {
            Exit::Call { site } if site.preferred_base.is_none() => (site.target_rva, &site.inputs),
            Exit::UnknownTarget { site } if site.frontier.transfer == Transfer::DirectCall => {
                let TargetExpr::Rva { rva } = site.frontier.target else {
                    continue;
                };
                (rva, &site.inputs)
            }
            _ => continue,
        };
        let p = projection.get_or_insert_with(|| outputs::Project::new(ix, facts));
        let mut values = BTreeMap::new();
        for (&loc, &ssa) in inputs {
            if tracked(loc) {
                values.insert(
                    loc,
                    Binding {
                        ssa,
                        form: p.value(ssa),
                        known_bits: outputs::partial_bits(facts, ssa, loc),
                        stack_site: p.stack_site(ssa),
                        bit_proof: p.bit_proofs.get(&ssa).cloned(),
                    },
                );
            }
        }
        out.sites.insert(b.exit_rva, Site { target, values });
    }
    if let Some(p) = projection {
        out.limited = p.limited();
        out.stack_reads = p.stack_reads;
    }
    out
}

const MAX_FRAMES: usize = 16;
const MAX_DEPTH: usize = 32;
const MAX_NODES: usize = 192;
pub(super) const MAX_RETURNS: usize = 32;

/// Keep the alternatives typed until the caller has evaluated its predicate.
/// Different registers share a return site, never a Cartesian product of paths.
pub(super) struct Projection {
    pub report: Json,
    pub bits: Bits,
    pub by_return: BTreeMap<u32, Bits>,
    pub specialized: bool,
    pub partial: bool,
}

fn masked(b: Bits, mask: u64) -> Bits {
    Bits {
        known: b.known & mask,
        value: b.value & b.known & mask,
    }
}

struct Frame<'a> {
    id: usize,
    row: &'a Row,
    parent: Option<(&'a Frame<'a>, u32)>,
    // The same load may have different evidence in the independent
    // return and pre-call projections. Refer to the one used here.
    pre_call: bool,
    // Frame IDs can change between probes. Identify a nested invocation
    // by its static call chain, keeping pre-call and exit scopes separate.
    scope: Option<cases::Scope>,
}

struct Term {
    ty: Type,
    bits: Bits,
    text: String,
}

impl Term {
    fn symbolic(ty: Type, text: String) -> Self {
        Self {
            ty,
            text,
            bits: Bits::default(),
        }
    }

    fn constant(ty: Type, value: u64) -> Self {
        Self {
            ty,
            bits: Bits {
                known: ty.mask(),
                value,
            },
            text: format!("{value:#x}"),
        }
    }

    fn slice(self, ty: Type, offset: u8) -> Self {
        if self.ty == ty && offset == 0 {
            return self;
        }
        let bits = Bits {
            value: (self.bits.value >> offset) & ty.mask(),
            known: (self.bits.known >> offset) & ty.mask(),
        };
        if let Some(n) = bits.concrete(ty) {
            return Self::constant(ty, n);
        }
        Self {
            ty,
            bits,
            text: format!("bits({}, {offset}, {})", self.text, ty.bits()),
        }
    }
}

#[derive(Serialize)]
struct ChoiceEvidence {
    frame: usize,
    site: u32,
    condition: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    last_visit: Option<u32>,
    test: String,
    taken: Option<bool>,
}

struct Resolver<'a> {
    path: Option<cases::Path>,
    rows: &'a BTreeMap<u32, Row>,
    frames: Vec<Json>,
    bindings: Vec<Json>,
    blockers: Vec<Json>,
    choices: Vec<ChoiceEvidence>,
    limits: BTreeSet<&'static str>,
    partial: bool,
    remaining: usize,
    retry: bool,
    active: BTreeSet<(usize, Value)>,
    expanded: Vec<(usize, Value)>,
    root_returns: BTreeMap<u32, Bits>,
}

impl<'a> Resolver<'a> {
    fn new(rows: &'a BTreeMap<u32, Row>, retry: bool) -> Self {
        Self {
            path: None,
            rows,
            frames: vec![],
            bindings: vec![],
            blockers: vec![],
            choices: vec![],
            limits: BTreeSet::new(),
            partial: false,
            remaining: MAX_NODES,
            retry,
            active: BTreeSet::new(),
            expanded: vec![],
            root_returns: BTreeMap::new(),
        }
    }

    fn observe(&mut self, summary: &Summary) {
        self.partial |= summary.partial;
        self.limits.extend(&summary.limits);
        if summary.inputs.limited {
            self.limits.insert("input copy work");
        }
    }

    fn stop(&mut self, frame: &Frame<'_>, ty: Type, reason: &'static str, detail: String) -> Term {
        self.blockers
            .push(json!({"frame":frame.id,"reason":reason,"detail":detail}));
        Term::symbolic(ty, format!("open(f{}, {detail})", frame.id))
    }

    fn call(
        &mut self,
        parent: &Frame<'_>,
        call: &uses::Call,
        loc: Location,
        depth: usize,
        mask: u64,
    ) -> Term {
        let site = call.site;
        let mut stop = |reason| {
            self.stop(
                parent,
                loc.ty(),
                reason,
                format!("after_call({site:#x}).{loc}"),
            )
        };
        let Some(entry) = direct(call) else {
            return stop("external_or_unknown");
        };
        let Some(inputs) = parent
            .row
            .summary
            .as_ref()
            .and_then(|s| s.inputs.sites.get(&site))
        else {
            return stop("missing_call_site");
        };
        if inputs.target != entry {
            return stop("target_mismatch");
        }
        let mut cursor = Some(parent);
        while let Some(frame) = cursor {
            if frame.row.entry == entry {
                return stop("cycle");
            }
            cursor = frame.parent.map(|(p, _)| p);
        }
        if self.frames.len() >= MAX_FRAMES {
            self.limits.insert("frame_limit");
            return self.stop(
                parent,
                loc.ty(),
                "frame_limit",
                format!("after_call({site:#x}).{loc}"),
            );
        }
        let Some(row) = self.rows.get(&entry) else {
            return self.stop(parent, loc.ty(), "missing_entry", addr(entry));
        };
        let Some(summary) = &row.summary else {
            return self.stop(parent, loc.ty(), "failed_lift", addr(entry));
        };
        self.observe(summary);
        let frame = Frame {
            id: self.frames.len() + 1,
            row,
            parent: Some((parent, site)),
            pre_call: false,
            scope: if self.path.is_none() {
                None
            } else if self.frames.is_empty() {
                Some(cases::Scope {
                    root: "callee",
                    entry,
                    via: vec![],
                })
            } else {
                parent.scope.as_ref().and_then(|s| s.descend(site, entry))
            },
        };
        self.frames.push(
            json!({"id":frame.id,"parent":parent.id,"caller":parent.row.entry,
            "site":site,"entry":entry,"location":loc,"mask":mask,"partial":summary.partial,
            "return_sites":summary.returns.iter().map(|r|r.site).collect::<Vec<_>>()}),
        );
        let returns = &summary.returns;
        let Some(first) = returns.first().and_then(|r| r.outputs.get(&loc)) else {
            return self.stop(&frame, loc.ty(), "no_return_output", loc.to_string());
        };
        if returns.iter().any(|r| !r.outputs.contains_key(&loc)) {
            return self.stop(&frame, loc.ty(), "no_return_output", loc.to_string());
        }
        if returns.iter().any(|r| r.outputs[&loc].ty != loc.ty()) {
            return self.stop(&frame, loc.ty(), "output_width", loc.to_string());
        }
        let local = |r: &outputs::Return| r.known_bits.get(&loc).copied();
        if returns
            .iter()
            .all(|r| &r.outputs[&loc] == first && local(r) == local(&returns[0]))
        {
            return self.bound(&frame, first, local(&returns[0]), depth, mask);
        }
        if returns.len() > MAX_RETURNS {
            self.limits.insert("return_limit");
            return self.stop(&frame, loc.ty(), "return_limit", loc.to_string());
        }

        // Reuse this invocation's pre-call state, but specialize each RET
        // independently. Never drop an open arm, even on budget exhaustion.
        let prior = self.blockers.len();
        let mut alternatives = BTreeMap::new();
        let mut agreement: Option<Bits> = None;
        for (i, ret) in returns.iter().enumerate() {
            let term = self.with_siblings(returns.len() - i - 1, |r| {
                r.bound(&frame, &ret.outputs[&loc], local(ret), depth, mask)
            });
            let bits = masked(term.bits, mask);
            agreement = Some(agreement.map_or(bits, |a| a.merge(bits)));
            alternatives.insert(ret.site, bits);
        }
        let bits = agreement.expect("nonempty returns");
        self.frames[frame.id - 1]["return_bits"] = json!(alternatives);
        if frame.id == 1 {
            self.root_returns = alternatives;
        }
        if bits.known == mask {
            // Other bits may vary, even if the selected bits are constant.
            return Term {
                ty: loc.ty(),
                bits,
                text: format!("{:#x}", bits.value),
            };
        }
        self.blockers.insert(
            prior,
            json!({"frame":frame.id,"reason":"varies_by_return",
            "detail":loc.to_string(),"unresolved_mask":mask & !bits.known}),
        );
        Term {
            ty: loc.ty(),
            bits,
            text: format!("open(f{}, {loc})", frame.id),
        }
    }

    // Keep some of the existing work budget available for independent
    // returns and operands. One expensive guard must not starve a later
    // literal or prevent the projection from recording a sibling input.
    fn with_siblings(&mut self, later: usize, query: impl FnOnce(&mut Self) -> Term) -> Term {
        let reserve = (self.remaining / (later + 1)).min(8) * later;
        self.remaining -= reserve;
        let term = query(self);
        self.remaining += reserve;
        term
    }

    // A whole-expression cut does not invalidate independent fixed-point
    // facts. Only combine complementary proofs of the same typed value.
    fn bound(
        &mut self,
        frame: &Frame<'_>,
        form: &Form,
        local: Option<Bits>,
        depth: usize,
        mask: u64,
    ) -> Term {
        let Some(b) = local else {
            return self.form(frame, form, depth, mask);
        };
        if b.known & mask == mask {
            return Term {
                ty: form.ty,
                bits: masked(b, mask),
                text: format!("{:#x}", b.value & mask),
            };
        }
        let mut term = self.form(frame, form, depth, mask);
        let Some(bits) = masked(term.bits, mask).refine(masked(b, mask)) else {
            return self.stop(frame, form.ty, "conflicting_bit_facts", form.text.clone());
        };
        term.bits = bits;
        term
    }

    fn input(&mut self, frame: &Frame<'_>, loc: Location, depth: usize, mask: u64) -> Term {
        let name = format!("entry.{loc}");
        let Some((parent, site)) = frame.parent else {
            return Term::symbolic(loc.ty(), name);
        };
        let binding = parent
            .row
            .summary
            .as_ref()
            .and_then(|s| s.inputs.sites.get(&site))
            .and_then(|s| s.values.get(&loc));
        let Some(binding) = binding else {
            return self.stop(frame, loc.ty(), "missing_input", name);
        };
        if binding.form.ty != loc.ty() {
            return self.stop(frame, loc.ty(), "input_width", name);
        }
        let mut record = json!({"frame":frame.id,"parent":parent.id,"site":site,
            "location":loc,"mask":mask,"ssa":binding.ssa,"form":binding.form});
        if let Some(read) = binding.stack_site {
            record["stack_source"] =
                json!({"entry":parent.row.entry,"site":read,"table":"inputs/stack_reads"});
        }
        self.bindings.push(record);
        let pre_call = Frame {
            pre_call: true,
            scope: (self.path.is_some() && frame.id == 1).then(|| cases::Scope {
                root: "caller_input",
                entry: parent.row.entry,
                via: vec![],
            }),
            ..*parent
        };
        self.bound(&pre_call, &binding.form, binding.known_bits, depth, mask)
    }

    // A constant mask can arrive through either call input. When the
    // first choice is open, try the other side first. Drop the abandoned
    // evidence (including its frame IDs), but still charge all work.
    fn mask_operand(
        &mut self,
        frame: &Frame<'_>,
        args: &[Form],
        depth: usize,
        mask: u64,
    ) -> (usize, Term) {
        if let Some(i) = args
            .iter()
            .position(|a| matches!(a.expr, Expr::Constant(_)))
        {
            return (i, self.form(frame, &args[i], depth, mask));
        }
        let frames = self.frames.len();
        let bindings = self.bindings.len();
        let blockers = self.blockers.len();
        let choices = self.choices.len();
        let path = self.path.clone();
        let expanded = self.expanded.len();
        let partial = self.partial;
        let limits = self.limits.clone();
        let a = self.form(frame, &args[0], depth, mask);
        if blockers == self.blockers.len() || self.remaining == 0 {
            return (0, a);
        }
        self.frames.truncate(frames);
        self.bindings.truncate(bindings);
        self.blockers.truncate(blockers);
        self.choices.truncate(choices);
        self.path = path;
        self.expanded.truncate(expanded);
        self.partial = partial;
        self.limits = limits;
        (1, self.form(frame, &args[1], depth, mask))
    }

    // Project only value dependencies. Loads and other effects are still
    // recorded in the original local summaries, including unselected arms.
    fn form(&mut self, frame: &Frame<'_>, form: &Form, depth: usize, mask: u64) -> Term {
        let ty = form.ty;
        debug_assert!(mask != 0 && mask & !ty.mask() == 0);
        if depth >= MAX_DEPTH || self.remaining == 0 {
            let reason = if depth >= MAX_DEPTH {
                "depth_limit"
            } else {
                "work_limit"
            };
            self.limits.insert(reason);
            return self.stop(frame, ty, reason, reason.into());
        }
        self.remaining -= 1;
        match &form.expr {
            Expr::Constant(n) => Term::constant(ty, *n),
            Expr::Source(origin, offset) => {
                let location = match *origin {
                    Origin::Entry { location } | Origin::AfterCall { location, .. } => location,
                };
                if u16::from(*offset) + u16::from(ty.bits()) > u16::from(location.ty().bits()) {
                    return self.stop(frame, ty, "untracked_source", form.text.clone());
                }
                // Same-image direct callees share the image coordinate system.
                // Keep the base symbolic. Never infer addresses or file data.
                // Frame-local RSP and segment bases only name root inputs.
                if matches!(origin, Origin::Entry { .. })
                    && (location == Location::ImageBase
                        || (frame.parent.is_none()
                            && matches!(
                                location,
                                Location::Rsp | Location::FsBase | Location::GsBase
                            )))
                {
                    return Term::symbolic(location.ty(), format!("entry.{location}"))
                        .slice(ty, *offset);
                }
                if !tracked(location) {
                    return self.stop(frame, ty, "untracked_source", form.text.clone());
                }
                let source_mask = mask << offset;
                let value = match *origin {
                    Origin::Entry { location } => {
                        self.input(frame, location, depth + 1, source_mask)
                    }
                    Origin::AfterCall { site, location } => {
                        let Some(call) = frame.row.calls.iter().find(|c| c.site == site) else {
                            return self.stop(frame, ty, "missing_call_site", form.text.clone());
                        };
                        self.call(frame, call, location, depth + 1, source_mask)
                    }
                };
                value.slice(ty, *offset)
            }
            Expr::Apply {
                op,
                args,
                site,
                guard,
            } => {
                // Unknown operands stay unknown in eval. An unaffected bit
                // can still be proved without discarding the original blocker.
                // Keep an undemanded operand completely unknown to the
                // evaluator. Its bits cannot affect the requested result.
                let mut terms: Vec<_> = args
                    .iter()
                    .map(|a| Term::symbolic(a.ty, "unused".into()))
                    .collect();
                let resolved = match op {
                    Op::Select { .. } => {
                        if let (Some(path), Some(scope), Some(g)) =
                            (&self.path, &frame.scope, guard)
                            && let Some(taken) = path.branch(scope, *site, *g)
                        {
                            return self.form(
                                frame,
                                &args[if taken { 1 } else { 2 }],
                                depth + 1,
                                mask,
                            );
                        }
                        let c = self.with_siblings(2, |r| r.form(frame, &args[0], depth + 1, 1));
                        if let Some(condition) = guard {
                            self.choices.push(ChoiceEvidence {
                                frame: frame.id,
                                site: *site,
                                condition: condition.condition,
                                last_visit: condition.last_visit,
                                test: c.text.clone(),
                                taken: c.bits.concrete(Type::I1).map(|v| v != 0),
                            });
                        }
                        if let Some(bit) = c.bits.concrete(Type::I1) {
                            let selected = if bit == 0 { 2 } else { 1 };
                            return self.form(frame, &args[selected], depth + 1, mask);
                        }
                        if let (Some(path), Some(scope), Some(g)) =
                            (&mut self.path, &frame.scope, guard)
                        {
                            path.offer_branch(scope, *site, *g);
                        }
                        terms[0] = c;
                        Some(0)
                    }
                    Op::Binary {
                        kind: Binary::And | Binary::Or,
                        ..
                    } => {
                        let (i, term) = self.mask_operand(frame, args, depth + 1, mask);
                        terms[i] = term;
                        Some(i)
                    }
                    Op::Binary {
                        kind: Binary::Shl | Binary::LShr | Binary::AShr,
                        ..
                    } => {
                        terms[1] = self.form(frame, &args[1], depth + 1, args[1].ty.mask());
                        Some(1)
                    }
                    _ => None,
                };
                let mut needed = vec![0; args.len()];
                flow::demand::inputs(
                    *op,
                    mask,
                    |id| {
                        let t = &terms[id.0 as usize];
                        (t.ty, t.bits)
                    },
                    |id, m| needed[id.0 as usize] |= m,
                );
                let mut pending = needed
                    .into_iter()
                    .enumerate()
                    .filter(|(i, m)| *m != 0 && resolved != Some(*i))
                    .peekable();
                while let Some((i, m)) = pending.next() {
                    let later = usize::from(pending.peek().is_some());
                    terms[i] = self.with_siblings(later, |r| r.form(frame, &args[i], depth + 1, m));
                }
                let args = terms;
                let names: Vec<_> = args.iter().map(|a| a.text.as_str()).collect();
                let Some(mut text) = outputs::display_op(*op, ty, *site, &names) else {
                    return self.stop(frame, ty, "unsupported_operation", form.text.clone());
                };
                if matches!(op, Op::Load { .. }) {
                    // A memory version belongs to this particular invocation.
                    text.push_str(&format!("#f{}", frame.id));
                    return Term::symbolic(ty, text);
                }
                let slots: Vec<_> = args.iter().map(|a| (a.ty, a.bits)).collect();
                let d = Definition {
                    value: Value(args.len() as u32),
                    ty,
                    rva: *site,
                    op: *op,
                };
                let bits = eval::eval(&d, &slots);
                if let Some(value) = bits.concrete(ty) {
                    return Term::constant(ty, value);
                }
                Term { ty, bits, text }
            }
            Expr::StackRead {
                conditional: false, ..
            } if frame.parent.is_none() && form.status == "expression" => {
                Term::symbolic(ty, format!("{}#f{}", form.text, frame.id))
            }
            Expr::StackRead { site, .. } => {
                let term = self.stop(frame, ty, "frame_stack_read", form.text.clone());
                let stop = self.blockers.last_mut().expect("recorded stack blocker");
                stop["entry"] = json!(frame.row.entry);
                stop["site"] = json!(site);
                if let Some(summary) = &frame.row.summary {
                    let (table, reads) = if frame.pre_call {
                        ("inputs/stack_reads", &summary.inputs.stack_reads)
                    } else {
                        ("stack_reads", &summary.stack_reads)
                    };
                    stop["table"] = json!(table);
                    if let Some(read) = reads.get(site) {
                        let proof = &read["value_proof"];
                        if let Some(reason) = proof["reason"].as_str() {
                            stop["reason_detail"] = json!(reason);
                        } else if read["all_lanes_from_entry"] == true && frame.parent.is_some() {
                            stop["reason_detail"] = json!("callee_entry_memory");
                        }
                        if proof["cuts"].is_object() {
                            stop["cuts"] = proof["cuts"].clone();
                        }
                    }
                }
                term
            }
            Expr::Sum(_, Some((location, offset)))
                if ty == Type::I64 && location.ty() == ty && tracked(*location) =>
            {
                // Lower input bits may carry into a requested lane.
                let source_mask = if *offset == 0 {
                    mask
                } else {
                    u64::MAX >> mask.leading_zeros()
                };
                let base = self.input(frame, *location, depth + 1, source_mask);
                if *offset == 0 {
                    return base;
                }
                if let Some(n) = base.bits.concrete(ty) {
                    return Term::constant(ty, n.wrapping_add(*offset));
                }
                Term::symbolic(ty, format!("({} + {offset:#x})", base.text))
            }
            Expr::Sum(..) => self.stop(frame, ty, "frame_loop_sum", form.text.clone()),
            Expr::Unknown {
                ssa,
                block,
                location,
                reason,
            } => {
                if let (Some(path), Some(scope)) = (&mut self.path, &frame.scope)
                    && let Some(src) = frame.row.summary.as_ref().and_then(|s| s.sources.get(ssa))
                    && src.replacement.is_none()
                    && !src.alternatives.is_empty()
                    && let Some(id) = path.edge(scope, *block, *ssa, &src.alternatives)
                {
                    if let Some(Some(arm)) = src.alternatives.get(&id)
                        && arm.ty == ty
                        && self.active.insert((frame.id, *ssa))
                    {
                        let term = self.form(frame, arm, depth + 1, mask);
                        self.active.remove(&(frame.id, *ssa));
                        return term;
                    }
                    return self.stop(frame, ty, "unresolved_edge", form.text.clone());
                }
                if self.retry
                    && self.active.len() < 8
                    && let Some(src) = frame.row.summary.as_ref().and_then(|s| s.sources.get(ssa))
                    && (!src.exit_only || !frame.pre_call)
                    && let Some(replacement) = &src.replacement
                    && replacement.ty == ty
                    && self.active.insert((frame.id, *ssa))
                {
                    self.expanded.push((frame.id, *ssa));
                    let term = self.form(frame, replacement, depth + 1, mask);
                    self.active.remove(&(frame.id, *ssa));
                    return term;
                }
                let term = self.stop(frame, ty, "unknown_source", form.text.clone());
                let stop = self.blockers.last_mut().expect("recorded missing source");
                stop["source"] = json!({"ssa":ssa,"entry":frame.row.entry,"block":block,
                    "location":location,"reason":reason});
                term
            }
            Expr::Opaque(reason) => {
                if *reason == "projection_limit" {
                    self.limits.insert(reason);
                }
                self.stop(frame, ty, reason, form.text.clone())
            }
        }
    }
}

#[cfg(test)]
include!("../../../../tests/unit/ir/survey_propagation_support.rs");

/// Resolve only the requested bits, keeping their architectural positions.
/// The result describes (location & mask), without claiming any other bits.
pub(super) fn resolve_mask(
    rows: &BTreeMap<u32, Row>,
    caller: u32,
    call: &uses::Call,
    loc: Location,
    mask: u64,
) -> Option<Json> {
    Some(project(rows, caller, call, loc, mask)?.report)
}

pub(super) fn project(
    rows: &BTreeMap<u32, Row>,
    caller: u32,
    call: &uses::Call,
    loc: Location,
    mask: u64,
) -> Option<Projection> {
    direct(call)?;
    if !tracked(loc) || mask == 0 || mask & !loc.ty().mask() != 0 {
        return None;
    }
    let root = Frame {
        id: 0,
        row: rows.get(&caller)?,
        parent: None,
        pre_call: true,
        scope: None,
    };
    let mut result = evaluate(rows, &root, call, loc, mask, false);
    let unresolved = result.report["blockers"]
        .as_array()?
        .iter()
        .any(|b| matches!(b["source"]["reason"].as_str(), Some("join" | "loop_state")));
    if unresolved {
        // Keep the original projection and its evidence unless the second
        // pass actually recovers the expression or supplies more fixed bits.
        let next = evaluate(rows, &root, call, loc, mask, true);
        if next.report["expanded_sources"].is_array()
            && (next.report["status"] != "open" || next.bits.known != result.bits.known)
            && next.bits.refine(result.bits) == Some(next.bits)
            && result.by_return.iter().all(|(site, b)| {
                let n = next.by_return.get(site).copied().unwrap_or(next.bits);
                n.refine(*b) == Some(n)
            })
        {
            result = next;
        }
    }
    if unresolved
        && result.report["status"] == "open"
        && result.report["value_cases"]["coverage"] != "all"
        && let Some(paths) = cases::probe(rows, &root, call, loc, mask, result.bits)
    {
        result.report["path_cases"] = paths;
    }
    Some(result)
}

fn evaluate(
    rows: &BTreeMap<u32, Row>,
    root: &Frame<'_>,
    call: &uses::Call,
    loc: Location,
    mask: u64,
    retry: bool,
) -> Projection {
    let caller = root.row.entry;
    let mut r = Resolver::new(rows, retry);
    if let Some(summary) = &root.row.summary {
        r.observe(summary);
    }
    let term = r.call(root, call, loc, 0, mask);
    let value_status = if !r.blockers.is_empty() {
        "open"
    } else if term.bits.known & mask == mask {
        "constant"
    } else {
        "expression"
    };
    let form = if value_status == "constant" {
        format!("{:#x}", term.bits.value & mask)
    } else if mask != loc.ty().mask() {
        format!("({} & {mask:#x})", term.text)
    } else {
        term.text
    };
    let partial = r.partial || !r.limits.is_empty();
    let flag = if term.ty == Type::I1 && value_status == "constant" {
        term.bits.concrete(Type::I1).map(|v| v != 0)
    } else {
        None
    };
    let status = if partial && value_status != "open" {
        "partial"
    } else {
        value_status
    };
    let bits = masked(term.bits, mask);
    let mut report = json!({"form":form,"bits":term.ty.bits(),"mask":mask,"caller":caller,"status":status,
        "known_bits":bits,"value_status":value_status,"flag":flag,"partial":partial,
        "bindings":r.bindings,"frames":r.frames,"blockers":r.blockers,"limits":r.limits,
        "choices":r.choices});
    if status == "open"
        && !r.frames.is_empty()
        && let Some(summary) = direct(call)
            .and_then(|e| rows.get(&e))
            .and_then(|row| row.summary.as_ref())
        && let Some(cases) = cases::values(summary, loc, mask, bits, &r.root_returns)
    {
        report["value_cases"] = cases;
    }
    if !r.expanded.is_empty() {
        report["expanded_sources"] = json!(r.expanded.into_iter().collect::<BTreeSet<_>>());
    }
    Projection {
        report,
        bits,
        by_return: r.root_returns,
        specialized: r.choices.iter().any(|g| g.frame == 1 && g.taken.is_some()),
        partial,
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/survey_propagation.rs"]
pub(super) mod tests;
