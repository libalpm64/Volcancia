//! Reconstruct a stack load in a private value graph. The only edges
//! from a load to a writer come from the byte-level memory SSA. The
//! entry-RSP labels are for display only, including after opaque calls.
use super::*;
use spill::Piece;

type Proof<T> = std::result::Result<T, &'static str>;

pub(super) struct Cache {
    resolved: HashMap<Value, Option<Form>>,
    plans: HashMap<Value, Proof<Vec<Piece>>>,
    repeated: Option<BTreeSet<Value>>,
    invariant: BTreeSet<Value>,
    reads: HashMap<Value, Form>,
    diagnostics: usize,
    lanes: usize,
    nodes: usize,
    reduction: usize,
}

impl Default for Cache {
    fn default() -> Self {
        Self {
            resolved: HashMap::new(),
            plans: HashMap::new(),
            repeated: None,
            invariant: BTreeSet::new(),
            reads: HashMap::new(),
            diagnostics: 200_000,
            lanes: 1_000_000,
            nodes: 160_000,
            reduction: 24_000_000,
        }
    }
}

impl Project<'_> {
    fn pieces(&mut self, v: Value) -> Proof<Vec<Piece>> {
        let cache = &mut self.recovery;
        if let Some(plan) = cache.plans.get(&v) {
            return plan.clone();
        }
        let mut plan = spill::plan(self.memory, self.control, v, &mut cache.lanes);
        // An unchanged value may pass around a loop. Require every
        // incoming lane to name one writer outside *all* cyclic regions.
        if matches!(plan, Err("back_edge" | "memory_cycle")) && !self.control.nesting_limited {
            let repeated = cache.repeated.get_or_insert_with(|| {
                self.control
                    .loops
                    .iter()
                    .filter(|l| l.parent.is_none())
                    .flat_map(|l| l.effects.iter().copied())
                    .collect()
            });
            plan = spill::invariant(self.memory, self.control, v, &mut cache.lanes, |store| {
                !repeated.contains(&store)
            });
            if plan.is_ok() {
                cache.invariant.insert(v);
            }
        }
        cache.plans.insert(v, plan.clone());
        plan
    }

    // Try a bounded, shared SSA slice if the inexpensive expression
    // tree ran out of depth. Never weaken a successful projection.
    pub(in super::super) fn value(&mut self, v: Value) -> Form {
        let original = self.form(v, &mut 32, 9);
        fn truncated(f: &Form) -> bool {
            match &f.expr {
                Expr::Opaque(_) | Expr::Unknown { .. } => true,
                Expr::Apply { args, .. } => args.iter().any(truncated),
                _ => false,
            }
        }
        if original.status != "open" || !truncated(&original) {
            return original;
        }
        let mut graph = Graph::default();
        let candidate = graph
            .visit(self, v, 0)
            .and_then(|id| graph.finish(id, &mut self.recovery.reduction));
        match candidate {
            Ok(form) if matches!(form.status, "constant" | "input" | "expression") => form,
            _ => self.expand_joins(original),
        }
    }

    fn blocked_read(&mut self, d: &Definition, reason: &'static str) -> Form {
        if let Some(read) = self.recovery.reads.get(&d.value) {
            return read.clone();
        }
        let read = self.stack_read(d, self.evidence.slots[&d.value]);
        let mut detail = if read.status == "expression" {
            json!({"load":d.value,"status":"expression","form":read.text})
        } else {
            json!({"load":d.value,"status":"open","reason":reason})
        };
        if matches!(
            reason,
            "back_edge" | "memory_cycle" | "ambiguous_writer" | "repeating_store"
        ) && let Some(s) = loop_sources::describe(
            self.memory,
            self.control,
            &self.copies,
            d.value,
            &mut self.recovery.diagnostics,
        ) {
            detail["loop_sources"] = s;
        }
        if let Some(r) = self.stack_reads.get_mut(&d.rva) {
            r["value_proof"] = detail;
        }
        self.recovery.reads.insert(d.value, read.clone());
        read
    }

    pub(super) fn recover(&mut self, d: &Definition, original: Form) -> Form {
        if let Some(prior) = self.recovery.resolved.get(&d.value) {
            return prior.clone().unwrap_or(original);
        }
        let mut graph = Graph::default();
        let mut proof = json!({"load": d.value, "pieces": []});
        let parts = match self.pieces(d.value) {
            Ok(parts) => parts,
            Err(reason) => return self.blocked_read(d, reason),
        };
        proof["invariant_writer"] = json!(self.recovery.invariant.contains(&d.value));
        proof["pieces"] = json!(
            parts
                .iter()
                .map(|p| json!({
                    "store":p.store, "site":self.copies.definition(p.store).map(|d|d.rva),
                    "byte":p.byte, "len":p.len
                }))
                .collect::<Vec<_>>()
        );
        let result = graph
            .assemble(self, d.ty, &parts, 0)
            .and_then(|id| graph.finish(id, &mut self.recovery.reduction));
        proof["slice_nodes"] = json!(graph.slots.len());
        if !graph.sites.is_empty() {
            proof["writer_sites"] = json!(graph.sites);
        }
        if !graph.cuts.is_empty() {
            proof["cuts"] = json!(graph.cuts);
        }
        let recovered = match result {
            Ok(form) => {
                proof["status"] = json!(form.status);
                proof["form"] = json!(form.text);
                if form.status == "open" {
                    proof["reason"] = json!("unresolved_source");
                    None
                } else {
                    Some(form)
                }
            }
            Err(reason) => {
                proof["status"] = json!("open");
                proof["reason"] = json!(reason);
                None
            }
        };
        self.stack_reads.get_mut(&d.rva).expect("recorded load")["value_proof"] = proof;
        self.recovery.resolved.insert(d.value, recovered.clone());
        recovered.unwrap_or(original)
    }
}

#[derive(Default)]
struct Graph {
    slots: Vec<(Type, Bits)>,
    ops: HashMap<Value, Op>,
    leaves: HashMap<Value, Form>,
    ids: HashMap<Value, Value>,
    active: BTreeSet<Value>,
    sites: BTreeSet<u32>,
    cuts: BTreeMap<&'static str, usize>,
}

// Bound the private slice independently of the original function size.
// IDs below are dense graph indices, never indices into the source SSA.
impl Graph {
    fn fresh(&mut self, ty: Type, bits: Bits) -> Proof<Value> {
        if self.slots.len() >= 512 {
            return Err("slice_limit");
        }
        let id = Value(self.slots.len() as u32);
        self.slots.push((ty, bits));
        Ok(id)
    }

    fn op(&mut self, ty: Type, op: Op) -> Proof<Value> {
        let id = self.fresh(ty, Bits::default())?;
        self.ops.insert(id, op);
        Ok(id)
    }

    fn input(&mut self, form: Form, bits: Bits) -> Proof<Value> {
        let id = self.fresh(form.ty, bits)?;
        self.leaves.insert(id, form);
        Ok(id)
    }

    fn cut(&mut self, v: Value, ty: Type, bits: Bits, reason: &'static str) -> Proof<Value> {
        *self.cuts.entry(reason).or_default() += 1;
        self.input(Form::open(v, ty, reason), bits)
    }

    fn visit(&mut self, p: &mut Project<'_>, v: Value, depth: usize) -> Proof<Value> {
        if let Some(&id) = self.ids.get(&v) {
            return Ok(id);
        }
        if !self.active.insert(v) {
            return Err("value_cycle");
        }
        p.recovery.nodes = p.recovery.nodes.checked_sub(1).ok_or("work_limit")?;
        let id = self.project(p, v, depth)?;
        self.active.remove(&v);
        self.ids.insert(v, id);
        Ok(id)
    }

    fn project(&mut self, p: &mut Project<'_>, v: Value, depth: usize) -> Proof<Value> {
        let (ty, bits) = p.facts.get(v);
        if let Some(value) = bits.concrete(ty) {
            return self.op(ty, Op::Constant { bits: value });
        }
        if depth >= 80 {
            return self.cut(v, ty, bits, "depth_limit");
        }
        if let Some(name) = p.sums.get(&v) {
            return self.input(
                Form::new(
                    name.text.to_owned(),
                    "loop_sum",
                    ty,
                    Expr::Sum(v, name.offset),
                ),
                bits,
            );
        }
        let Some(d) = p.copies.definition(v) else {
            if let Some(&src) = p.incoming.get(&v) {
                return self.visit(p, src, depth + 1);
            }
            let mut work = 1;
            let form = p.form(v, &mut work, 1);
            if form.status == "open" {
                return self.cut(v, ty, bits, "unresolved_input");
            }
            return self.input(form, bits);
        };
        if d.ty != ty {
            return Err("incomplete_types");
        }
        let mut op = d.op;
        match op {
            Op::Load { .. } => {
                match p.pieces(v) {
                    Ok(parts) => return self.assemble(p, ty, &parts, depth + 1),
                    Err(reason) => {
                        // No reinterpretation of a frame-local read in
                        // another frame. Allow its bits to cancel locally.
                        if p.evidence.slots.contains_key(&v) {
                            let read = p.blocked_read(d, reason);
                            if read.status == "open" {
                                *self.cuts.entry(reason).or_default() += 1;
                            }
                            return self.input(read, bits);
                        }
                        return self.cut(v, ty, bits, reason);
                    }
                }
            }
            Op::Store { .. } | Op::LFence | Op::Undefined | Op::Divide { .. } => {
                return self.cut(v, ty, bits, "opaque_operand");
            }
            _ => {}
        }
        let mut outcome = Ok(());
        op.operands(|arg| {
            if outcome.is_ok() {
                match self.visit(p, *arg, depth + 1) {
                    Ok(id) => *arg = id,
                    Err(e) => outcome = Err(e),
                }
            }
        });
        outcome?;
        let id = self.fresh(ty, bits)?;
        self.ops.insert(id, op);
        Ok(id)
    }

    fn assemble(
        &mut self,
        p: &mut Project<'_>,
        ty: Type,
        parts: &[Piece],
        depth: usize,
    ) -> Proof<Value> {
        let mut base = None;
        let mut offset = 0u8;
        for piece in parts {
            let d = p.copies.definition(piece.store).ok_or("missing_writer")?;
            let Op::Store { source, range, .. } = d.op else {
                return Err("invalid_writer");
            };
            if matches!(range, RangeTag::Atomic(_)) {
                return Err("atomic");
            }
            if p.facts.get(source).0 != d.ty
                || piece.len == 0
                || piece.byte + piece.len > d.ty.bits() / 8
                || offset / 8 + piece.len > ty.bits() / 8
            {
                return Err("invalid_lanes");
            }
            self.sites.insert(d.rva);
            let src = self.visit(p, source, depth + 1)?;
            let mut first = piece.byte * 8;
            let mut left = piece.len;
            // An odd-length run (e.g. three untouched bytes) becomes
            // legal power-of-two extracts in little-endian order.
            while left > 0 {
                let part_ty = match left {
                    8 => Type::I64,
                    4..=7 => Type::I32,
                    2..=3 => Type::I16,
                    _ => Type::I8,
                };
                let part = if part_ty == d.ty && first == 0 {
                    src
                } else {
                    self.op(part_ty, Op::extract(src, first))?
                };
                base = Some(if ty == part_ty {
                    part
                } else {
                    let prior = match base {
                        Some(v) => v,
                        None => self.op(ty, Op::Constant { bits: 0 })?,
                    };
                    self.op(ty, Op::insert(prior, part, offset))?
                });
                offset += part_ty.bits();
                first += part_ty.bits();
                left -= part_ty.bits() / 8;
            }
        }
        if offset != ty.bits() {
            return Err("incomplete_lanes");
        }
        base.ok_or("empty_load")
    }

    fn finish(&mut self, root: Value, budget: &mut usize) -> Proof<Form> {
        if *budget < self.ops.len() * 112 {
            return Err("work_limit");
        }
        let mut aliases = HashMap::new();
        let (stats, _) = symbolic::reduce(
            &[root],
            &mut self.ops,
            &mut self.slots,
            &mut aliases,
            (*budget).min(160_000),
        );
        *budget = budget.saturating_sub(stats.work);
        if stats.budget_cut {
            return Err("reduction_limit");
        }
        let root = aliases.get(&root).copied().unwrap_or(root);
        let mut terms = std::mem::take(&mut self.leaves);
        for id in symbolic::order(&[root], &self.ops) {
            let (ty, bits) = self.slots[id.0 as usize];
            let mut op = self.ops[&id];
            let form = if let Some(n) = bits.concrete(ty).or(match op {
                Op::Constant { bits } => Some(bits),
                _ => None,
            }) {
                Form::new(format!("{n:#x}"), "constant", ty, Expr::Constant(n))
            } else {
                let mut args = vec![];
                op.operands(|a| args.push(terms.get(a).cloned()));
                let args = args
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                    .ok_or("incomplete_expression")?;
                Form::op(
                    &Definition {
                        value: id,
                        rva: 0,
                        ty,
                        op,
                    },
                    args,
                )
            };
            if form.text.len() > 512 {
                return Err("expression_limit");
            }
            terms.insert(id, form);
        }
        terms.remove(&root).ok_or("unresolved_expression")
    }
}
