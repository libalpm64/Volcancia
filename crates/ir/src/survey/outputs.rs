//! Exit expressions are conditional on reaching this exact RET. Loads are
//! named by site: they are reads of that memory version, never file values.
use super::*;
#[path = "outputs_joins.rs"]
mod joins;
#[path = "outputs_recovery.rs"]
mod recovery;
#[path = "outputs_sources.rs"]
pub(super) mod sources;
use flow::{
    copies::{Copies, Origin},
    incoming::Facts,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct JoinGuard {
    pub condition: Value,
    pub last_visit: Option<u32>,
}

/// Keep a typed tree beside the existing display. Operation operands refer
/// to positions in args, never to SSA IDs from another function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Expr {
    Constant(u64),
    Source(Origin, u8),
    Apply {
        op: Op,
        args: Vec<Form>,
        site: u32,
        // Present only for a reconstructed control-flow choice.
        guard: Option<JoinGuard>,
    },
    Unknown {
        ssa: Value,
        block: u32,
        location: Location,
        reason: &'static str,
    },
    StackRead {
        site: u32,
        offset: i64,
        conditional: bool,
    },
    Sum(Value, Option<(Location, u64)>),
    Opaque(&'static str),
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub(super) struct Form {
    pub text: String,
    pub status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub forwarded: Option<(u32, Location)>,
    #[serde(skip)]
    pub ty: Type,
    #[serde(skip)]
    pub expr: Expr,
}
impl Form {
    pub(super) fn stable(&self, allow_loop_sums: bool) -> bool {
        match &self.expr {
            Expr::Sum(..) => allow_loop_sums,
            Expr::Constant(_) | Expr::Source(Origin::Entry { .. }, _) => true,
            Expr::Apply { op, args, .. } => {
                !op.is_memory_effect() && args.iter().all(|a| a.stable(allow_loop_sums))
            }
            _ => false,
        }
    }

    fn new(text: String, status: &'static str, ty: Type, expr: Expr) -> Self {
        Self {
            text,
            status,
            forwarded: None,
            ty,
            expr,
        }
    }
    fn op(d: &Definition, args: Vec<Form>) -> Self {
        let mut op = d.op;
        let mut index = 0;
        op.operands(|v| {
            *v = Value(index);
            index += 1;
        });
        let site = if let Op::Load { forwarded_from, .. } = &mut op {
            *forwarded_from = None;
            d.rva
        } else {
            0
        };
        let names: Vec<_> = args.iter().map(|a| a.text.as_str()).collect();
        let Some(text) = display_op(op, d.ty, site, &names) else {
            return Self::open(d.value, d.ty, "unsupported_operation");
        };
        let status = if args.iter().any(|f| f.status == "open") {
            "open"
        } else if args.iter().any(|f| f.status == "post_call") {
            "post_call"
        } else {
            "expression"
        };
        Self::new(
            text,
            status,
            d.ty,
            Expr::Apply {
                op,
                args,
                site,
                guard: None,
            },
        )
    }
    fn open(v: Value, ty: Type, reason: &'static str) -> Self {
        Self::new(format!("unknown({v})"), "open", ty, Expr::Opaque(reason))
    }
}

pub(super) fn display_op(op: Op, ty: Type, site: u32, args: &[&str]) -> Option<String> {
    let bits = ty.bits();
    let a = *args.first()?;
    Some(match op {
        Op::Load { .. } => format!("read{bits}({a})@{site:#x}"),
        Op::Binary { kind, .. } => {
            use Binary::*;
            let name = match kind {
                Add => "+",
                Sub => "-",
                Eq => "==",
                Ult => "<u",
                Mul => "*",
                UMulHigh => return Some(format!("umul_high{bits}({a}, {})", args[1])),
                SMulHigh => return Some(format!("smul_high{bits}({a}, {})", args[1])),
                And => "&",
                Or => "|",
                Xor => "^",
                Shl => "<<",
                LShr => ">>",
                AShr => ">>s",
                _ => return None,
            };
            format!("({a} {name} {})", args[1])
        }
        Op::Extract { offset, .. } => format!("bits({a}, {offset}, {bits})"),
        Op::Extend { signed, .. } => format!("{}ext{bits}({a})", if signed { "s" } else { "z" }),
        Op::Not { .. } => format!("not({a})"),
        Op::Parity { .. } => format!("parity({a})"),
        Op::ByteSwap { .. } => format!("bswap({a})"),
        Op::Select { .. } => format!("select({a}, {}, {})", args[1], args[2]),
        Op::Insert { offset, .. } => format!("insert({a}, {}, {offset})", args[1]),
        _ => return None,
    })
}

#[derive(Serialize)]
pub(super) struct RequiredGuard {
    pub site: u32,
    pub condition: Value,
    pub when: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub form: Option<Form>,
}

#[derive(Serialize)]
pub(super) struct Return {
    pub site: u32,
    pub outputs: BTreeMap<Location, Form>,
    /// Global SSA facts can survive even when a join has no single expression.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub known_bits: BTreeMap<Location, Bits>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub incoming_cases: Vec<flow::incoming::ReturnArm>,
    #[serde(skip)]
    pub routes: Option<std::sync::Arc<joins::Choice>>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub required_guards: BTreeMap<usize, RequiredGuard>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub bit_proofs: BTreeMap<Location, Json>,
}

pub(super) struct Project<'a> {
    f: &'a Function,
    joins: joins::Plans,
    copies: Copies<'a>,
    facts: &'a Facts,
    sums: BTreeMap<Value, flow::iteration::ExitSum<'a>>,
    evidence: &'a Evidence,
    memory: &'a flow::MemorySsa,
    control: &'a flow::Control,
    pub(super) stack_reads: BTreeMap<u32, Json>,
    recovery: recovery::Cache,
    pub(super) bit_proofs: BTreeMap<Value, Json>,
    // Follow unambiguous continuations in both pre-call and return expressions.
    incoming: BTreeMap<Value, Value>,
    results: BTreeMap<Value, Origin>,
}
impl<'a> Project<'a> {
    pub(super) fn new(ix: &'a Index<'_>, facts: &'a Facts) -> Self {
        let mut p = Self {
            f: ix.f,
            joins: joins::Plans::default(),
            copies: ix.copies.fork(),
            facts,
            sums: facts.iterations.exit_sums(ix.f, ix.control),
            evidence: &ix.ev,
            memory: ix.memory,
            control: ix.control,
            recovery: recovery::Cache::default(),
            stack_reads: BTreeMap::new(),
            bit_proofs: BTreeMap::new(),
            incoming: BTreeMap::new(),
            results: BTreeMap::new(),
        };
        for (&at, b) in &ix.f.blocks {
            if let Exit::Call { site } = &b.exit
                && site.preferred_base.is_none()
                && ix.control.innermost(at).is_none()
            {
                for (&location, &v) in &site.outputs {
                    p.results.insert(
                        v,
                        Origin::AfterCall {
                            site: b.exit_rva,
                            location,
                        },
                    );
                }
            }
            if let [id] = ix.control.incoming[&at][..]
                && at != ix.control.entry
            {
                let edge = ix.control.edges[id];
                if !edge.back_edge && edge.boundary != Some(flow::Boundary::UnknownCall) {
                    let args = edge.arguments(ix.f);
                    for (&loc, &param) in &b.params {
                        p.incoming.insert(param, args[&loc]);
                    }
                }
            }
        }
        p
    }

    pub(super) fn limited(&self) -> bool {
        self.copies.limited()
    }

    pub(super) fn stack_site(&self, value: Value) -> Option<u32> {
        let site = self.copies.definition(value)?.rva;
        (self.stack_reads.get(&site)?["load"] == value.0).then_some(site)
    }

    // This is provenance, never store forwarding. An offset can survive
    // an opaque call under the explicit normal-stack-restoration condition.
    fn stack_read(&mut self, d: &Definition, offset: i64) -> Form {
        let conditional = self.evidence.conditional.contains(&d.value);
        if let Some(read) = self.stack_reads.get(&d.rva)
            && read["load"] == d.value.0
        {
            return Self::read_form(d, offset, conditional, read["all_lanes_from_entry"] == true);
        }
        let mut stores = BTreeSet::new();
        let mut stops = Vec::new();
        let mut complete = true;
        let mut from_entry = true;
        let mut lanes = 0;
        if let Some(bytes) = self.memory.loads.get(&d.value) {
            for &byte in bytes {
                let Some(w) = self.copies.writers(byte) else {
                    complete = false;
                    break;
                };
                lanes += 1;
                from_entry &= w.stores.is_empty() && w.stops == [flow::ByteDef::Entry];
                complete &= w.complete();
                for (store, _) in w.stores {
                    if let Some(writer) = self.copies.definition(store) {
                        stores.insert(addr(writer.rva));
                    }
                }
                for stop in w.stops {
                    if stops.len() < 8 && !stops.contains(&stop) {
                        stops.push(stop);
                    }
                }
            }
        }
        let full = lanes == usize::from(d.ty.bits() / 8);
        let input = from_entry && full && !conditional;
        self.stack_reads.entry(d.rva).or_insert_with(|| {
            json!({"entry_rsp_offset":offset,"bits":d.ty.bits(),"load":d.value,
            "requires_stack_restoration":conditional,"all_lanes_from_entry":input,
            "all_lanes_have_writers":complete&&full,"possible_writer_sites":stores,
            "stop_examples":stops,"lanes_checked":lanes})
        });
        Self::read_form(d, offset, conditional, input)
    }

    fn read_form(d: &Definition, offset: i64, conditional: bool, input: bool) -> Form {
        let base = if conditional {
            "restored_rsp"
        } else {
            "entry.rsp"
        };
        let sign = if offset < 0 { "-" } else { "+" };
        Form::new(
            format!(
                "read{}({base} {sign} {:#x})@{:#x}",
                d.ty.bits(),
                offset.unsigned_abs(),
                d.rva
            ),
            if input { "expression" } else { "open" },
            d.ty,
            Expr::StackRead {
                site: d.rva,
                offset,
                conditional,
            },
        )
    }

    pub(super) fn form(&mut self, v: Value, work: &mut usize, depth: u8) -> Form {
        let (ty, bits) = self.facts.get(v);
        if *work == 0 || depth == 0 {
            return Form::open(v, ty, "projection_limit");
        }
        *work -= 1;
        if let Some(n) = bits.concrete(ty) {
            return Form::new(format!("{n:#x}"), "constant", ty, Expr::Constant(n));
        }
        if let Some(s) = self.sums.get(&v) {
            return Form::new(s.text.to_owned(), "loop_sum", ty, Expr::Sum(v, s.offset));
        }
        if let Some(copy) = self.copies.prove_with_facts(v, 0, ty.bits(), self.facts) {
            // Keep the memory evidence even when the selected bit can
            // bypass an otherwise unresolved packed word.
            if ty == Type::I1 && !copy.loads.is_empty() {
                self.bit_proofs.insert(v, json!(&copy));
            }
            let text = links::expression(&copy);
            let expr = Expr::Source(copy.origin, copy.offset);
            return match copy.origin {
                Origin::Entry { .. } => Form::new(text, "input", ty, expr),
                Origin::AfterCall { site, location } => Form {
                    text,
                    status: "post_call",
                    forwarded: (copy.bits == location.ty().bits() && copy.offset == 0)
                        .then_some((site, location)),
                    ty,
                    expr,
                },
            };
        }
        let Some(d) = self.copies.definition(v) else {
            if let Some(&id) = self.incoming.get(&v) {
                return self.form(id, work, depth - 1);
            }
            if let Some(&origin @ Origin::AfterCall { site, location }) = self.results.get(&v) {
                return Form::new(
                    format!("after_call({site:#x}).{location}"),
                    "post_call",
                    ty,
                    Expr::Source(origin, 0),
                );
            }
            return self.unresolved(v, ty);
        };
        if matches!(d.op, Op::Load { .. })
            && let Some(&offset) = self.evidence.slots.get(&v)
        {
            let read = self.stack_read(d, offset);
            return self.recover(d, read);
        }
        let mut arg = |id| self.form(id, work, depth - 1);
        match d.op {
            Op::Store { source, .. } => arg(source),
            Op::Binary { kind, lhs, rhs } => {
                use Binary::*;
                if lhs == rhs && matches!(kind, And | Or) {
                    return arg(lhs);
                }
                let a = arg(lhs);
                let b = arg(rhs);
                if matches!(kind, Add | Sub | Or | Xor) && b.expr == Expr::Constant(0) {
                    return a;
                }
                if matches!(kind, Add | Or | Xor) && a.expr == Expr::Constant(0) {
                    return b;
                }
                Form::op(d, vec![a, b])
            }
            Op::Load {
                address: source, ..
            }
            | Op::Extract { source, .. }
            | Op::Extend { source, .. }
            | Op::Not { source }
            | Op::Parity { source }
            | Op::ByteSwap { source } => Form::op(d, vec![arg(source)]),
            Op::Insert { base, part, .. } => Form::op(d, vec![arg(base), arg(part)]),
            Op::Select { condition, yes, no } => {
                Form::op(d, vec![arg(condition), arg(yes), arg(no)])
            }
            _ => Form::open(v, ty, "unsupported_operation"),
        }
    }
}

pub(super) fn partial_bits(facts: &Facts, id: Value, loc: Location) -> Option<Bits> {
    let (ty, bits) = facts.get(id);
    (ty == loc.ty() && bits.known != 0 && bits.known != ty.mask()).then_some(bits)
}

pub(super) fn analyze(ix: &Index<'_>, facts: &Facts) -> (Vec<Return>, BTreeMap<u32, Json>, bool) {
    let mut p = Project::new(ix, facts);
    let mut returns = Vec::new();
    let mut cases = facts.return_arms(ix.f, ix.control, ix.memory);
    for (&at, b) in &ix.f.blocks {
        let Exit::Return { outputs } = &b.exit else {
            continue;
        };
        let mut forms = BTreeMap::new();
        let mut known_bits = BTreeMap::new();
        for loc in Location::GPRS.into_iter().chain(Location::FLAGS) {
            if loc == Location::Rsp {
                continue;
            }
            if let Some(&id) = outputs.get(&loc) {
                forms.insert(loc, p.value(id));
                if let Some(bits) = partial_bits(facts, id, loc) {
                    known_bits.insert(loc, bits);
                }
            }
        }
        returns.push(Return {
            site: b.exit_rva,
            routes: if cases.contains_key(&at) {
                p.joins.get(ix.f, ix.control, at).ok()
            } else {
                None
            },
            incoming_cases: cases.remove(&at).unwrap_or_default(),
            required_guards: BTreeMap::new(),
            known_bits,
            bit_proofs: outputs
                .iter()
                .filter_map(|(&loc, id)| Some((loc, p.bit_proofs.get(id)?.clone())))
                .collect(),
            outputs: forms,
        });
    }
    // This is evidence about a path, never permission to drop a path.
    // Project labels last so they cannot consume the return-value budget.
    let mut work = 512usize;
    for ((&at, _), ret) in
        ix.f.blocks
            .iter()
            .filter(|(_, b)| matches!(b.exit, Exit::Return { .. }))
            .zip(&mut returns)
    {
        let incoming = &ix.control.incoming[&at];
        if at == ix.control.entry || (incoming.len() != 1 && ret.incoming_cases.is_empty()) {
            continue;
        }
        for &id in incoming {
            let Some(parent) = ix.control.edges[id].guarded_by else {
                continue;
            };
            let edge = ix.control.edges[parent];
            let Some(guard) = edge.guard else { continue };
            if edge.back_edge || ix.control.innermost(edge.from).is_some() {
                continue;
            }
            let form = (work > 0)
                .then(|| p.form(guard.condition, &mut work, 9))
                .filter(|f| f.status != "open");
            ret.required_guards.insert(
                id,
                RequiredGuard {
                    site: edge.site,
                    condition: guard.condition,
                    when: guard.when,
                    form,
                },
            );
        }
    }
    (returns, p.stack_reads, p.copies.limited())
}
