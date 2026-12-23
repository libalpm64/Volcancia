//! Second, independent slice for block parameters left open by the inline
//! projector. Keep the incoming operands separate until a caller needs them.
use super::*;
use joins::Choice;
use std::collections::VecDeque;

pub(in super::super) type Table = BTreeMap<Value, Source>;

pub(in super::super) struct Source {
    pub evidence: Json,
    pub replacement: Option<Form>,
    pub dependencies: BTreeSet<Value>,
    // A hypothetical edge is scoped to this parameter's last visit.
    // None is an unresolved alternative, never a reason to drop the edge.
    pub alternatives: BTreeMap<usize, Option<Form>>,
    // A counted exit is valid after the loop only. An input to a call in
    // the same region can be from any iteration.
    pub exit_only: bool,
}

fn enqueue(f: &Form, q: &mut VecDeque<Value>) {
    match &f.expr {
        Expr::Unknown {
            ssa,
            reason: "join" | "loop_state",
            ..
        } => q.push_back(*ssa),
        Expr::Apply { args, .. } => {
            for a in args {
                enqueue(a, q);
            }
        }
        _ => {}
    }
}

pub(in super::super) fn collect(
    ix: &Index<'_>,
    facts: &Facts,
    returns: &[Return],
    inputs: &propagation::Inputs,
) -> Table {
    let mut pending = VecDeque::new();
    for f in returns
        .iter()
        .flat_map(|r| r.outputs.values())
        .chain(inputs.forms())
    {
        enqueue(f, &mut pending);
    }
    let mut result = Table::new();
    if pending.is_empty() {
        return result;
    }
    let mut p = Project::new(ix, facts);
    let mut work = 32_768usize;
    let mut seen = BTreeSet::new();
    while let Some(v) = pending.pop_front() {
        if seen.len() >= 512 || work == 0 {
            break;
        }
        if !seen.insert(v) {
            continue;
        }
        if let Some(s) = p.describe_source(v, &mut work) {
            pending.extend(s.dependencies.iter().copied());
            result.insert(v, s);
        }
    }
    result
}

fn entry(loc: Location) -> Form {
    Form::new(
        format!("entry.{loc}"),
        "input",
        loc.ty(),
        Expr::Source(Origin::Entry { location: loc }, 0),
    )
}

impl Project<'_> {
    fn slice_operand(&mut self, id: Value, work: &mut usize) -> Form {
        let mut budget = (*work).min(64);
        *work -= budget;
        let f = self.form(id, &mut budget, 16);
        *work += budget;
        f
    }

    fn describe_source(&mut self, v: Value, work: &mut usize) -> Option<Source> {
        let (at, loc) = self.copies.parameter(v)?;
        let c = self.control;
        let ids = &c.incoming[&at];
        *work = work.checked_sub(1 + ids.len())?;
        if ids.is_empty() || ids.len() > 32 {
            return None;
        }
        let region = c.innermost(at);
        let header = region.is_some_and(|l| l.header == Some(at));
        let mut arms = BTreeMap::new();
        let mut values = BTreeMap::new();
        let mut seeds = Vec::new();
        let mut dependencies = BTreeSet::new();
        if at == c.entry {
            seeds.push(entry(loc));
        }
        for &id in ids {
            let e = c.edges[id];
            let role = if e.back_edge {
                "back_edge"
            } else if header {
                "initial"
            } else {
                "incoming"
            };
            let mut arm = json!({"site":e.site,"from":e.from,"role":role});
            let value = if e.boundary == Some(flow::Boundary::UnknownCall) {
                // A repeated call has a different dynamic result on each
                // traversal. Neither the placeholders nor the first visit
                // identify that value.
                arm["call"] = json!(e.site);
                if c.innermost(e.from).is_some() {
                    Form::new(
                        format!("visit_call({:#x}).{loc}", e.site),
                        "open",
                        loc.ty(),
                        Expr::Opaque("repeated_call"),
                    )
                } else {
                    Form::new(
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
                    )
                }
            } else {
                let arg = e.arguments(self.f)[&loc];
                arm["ssa"] = json!(arg);
                arm["known_bits"] = json!(self.facts.get(arg).1);
                self.slice_operand(arg, work)
            };
            if value.ty != loc.ty() {
                return None;
            }
            let mut nested = VecDeque::new();
            enqueue(&value, &mut nested);
            if !nested.is_empty() {
                arm["dependencies"] = json!(nested);
                dependencies.extend(nested);
            }
            arm["value"] = json!(&value);
            if header && !e.back_edge {
                seeds.push(value.clone());
            }
            arms.insert(id, arm);
            values.insert(id, value);
        }
        let mut detail = json!({"block":at,"location":loc,"incoming":arms});
        if at == c.entry {
            detail["external"] = json!(entry(loc));
        }
        let mut replacement = None;
        let mut exit_only = false;
        if let Some(l) = region.filter(|_| header) {
            detail["kind"] = json!("loop_header");
            detail["header"] = json!(at);
            if let Some(rec) = l.state.iter().find(|r| r.parameter == v) {
                detail["recurrence"] = json!(rec);
                if let Some(exit) = &l.counted_exit {
                    detail["counted_exit"] = json!(exit);
                }
                if !l.state_limited
                    && !c.nesting_limited
                    && l.parent.is_none()
                    && seeds.len() == 1
                    && !l.back_edges.is_empty()
                    && rec.updates.len() == l.back_edges.len()
                {
                    let seed = seeds.pop()?;
                    if rec.invariant {
                        replacement = Some(seed);
                    } else if let Some(exit) = &l.counted_exit {
                        let counter = if at == c.entry {
                            Some(entry(exit.counter))
                        } else if let [id] = &l.incoming[..] {
                            let edge = c.edges[*id];
                            (edge.boundary != Some(flow::Boundary::UnknownCall)).then(|| {
                                self.slice_operand(edge.arguments(self.f)[&exit.counter], work)
                            })
                        } else {
                            None
                        };
                        replacement = counter.and_then(|start| counted(rec, seed, exit, start));
                        exit_only = replacement.is_some();
                    }
                }
            }
        } else if let [id] = ids.as_slice() {
            let edge = c.edges[*id];
            detail["kind"] = json!(if edge.boundary == Some(flow::Boundary::UnknownCall) {
                "call_continuation"
            } else {
                "single_input"
            });
        } else if at != c.entry && !ids.iter().any(|&i| c.edges[i].back_edge) {
            detail["kind"] = json!("merge");
            // Compare only typed, immutable forms, never memory read text.
            let first = values.values().next()?;
            if first.stable(false) && values.values().all(|v| v == first) {
                replacement = Some(first.clone());
            } else if region.is_none_or(|l| l.header.is_some() && l.parent.is_none())
                && let Ok(plan) = self.joins.get(self.f, c, at)
            {
                let mut guards = BTreeMap::new();
                replacement = self.render_plan(&plan, &values, &mut guards, work, &mut 96, 24);
                detail["tests"] = json!(guards);
            }
        } else {
            detail["kind"] = json!("cyclic_merge");
        }
        if let Some(l) = region {
            detail["loop_header"] = json!(l.header);
        }
        if let Some(form) = &replacement {
            detail["derived"] = json!(form);
            detail["exit_only"] = json!(exit_only);
        }
        if let Some(f) = &replacement {
            let mut nested = VecDeque::new();
            enqueue(f, &mut nested);
            dependencies.extend(nested);
        }
        // Within a loop, only the entry edge has a stable interpretation.
        // A latch may refer to a previous, different dynamic occurrence.
        let alternatives = if at != c.entry
            && ids.len() >= 2
            && ids.len() <= 8
            && (region.is_none() || header && region?.parent.is_none())
            && !c.nesting_limited
        {
            values
                .into_iter()
                .map(|(id, v)| {
                    let stable = !c.edges[id].back_edge || matches!(v.expr, Expr::Constant(_));
                    (id, stable.then_some(v))
                })
                .collect()
        } else {
            BTreeMap::new()
        };
        Some(Source {
            dependencies,
            alternatives,
            evidence: detail,
            replacement,
            exit_only,
        })
    }

    fn render_plan(
        &mut self,
        node: &Choice,
        values: &BTreeMap<usize, Form>,
        guards: &mut BTreeMap<u32, Form>,
        work: &mut usize,
        nodes: &mut usize,
        depth: u8,
    ) -> Option<Form> {
        *nodes = nodes.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        match node {
            Choice::Edge(id) => values.get(id).cloned(),
            Choice::Branch {
                site,
                guard,
                yes,
                no,
            } => {
                let test = guards
                    .entry(*site)
                    .or_insert_with(|| self.slice_operand(guard.condition, work))
                    .clone();
                let a = self.render_plan(yes, values, guards, work, nodes, depth)?;
                let b = self.render_plan(no, values, guards, work, nodes, depth)?;
                if a == b && a.stable(false) {
                    return Some(a);
                }
                Form::select(*site, *guard, test, a, b)
            }
        }
    }
}

fn op(ty: Type, op: Op, args: Vec<Form>) -> Form {
    Form::op(
        &Definition {
            value: Value(0),
            rva: 0,
            ty,
            op,
        },
        args,
    )
}

fn constant(n: u64) -> Form {
    Form::new(format!("{n:#x}"), "constant", Type::I64, Expr::Constant(n))
}

fn binary(kind: Binary, a: Form, b: Form) -> Form {
    let ty = if kind == Binary::Eq {
        Type::I1
    } else {
        Type::I64
    };
    op(ty, Op::binary(kind, Value(0), Value(1)), vec![a, b])
}

fn low(x: Form, mask: u64) -> Form {
    if mask == u64::MAX {
        x
    } else {
        binary(Binary::And, x, constant(mask))
    }
}

// On a normal counted exit, solve k*step = target - start modulo
// 2^width. A non-unit step can leave the target unreachable. Preserve
// that condition, and never turn k=0 into a narrow register write.
fn counted(
    rec: &flow::Recurrence,
    seed: Form,
    exit: &flow::CountedExit,
    start: Form,
) -> Option<Form> {
    if seed.ty != Type::I64 || start.ty != Type::I64 || !exit.equal {
        return None;
    }
    let (shift, inverse) = exit.step_inverse()?;
    let distance = low(
        binary(Binary::Sub, constant(exit.target), start),
        exit.width.mask(),
    );
    let reachable = (shift != 0).then(|| {
        binary(
            Binary::Eq,
            low(distance.clone(), (1u64 << shift) - 1),
            constant(0),
        )
    });
    let scaled = if shift == 0 {
        distance
    } else {
        binary(Binary::LShr, distance, constant(u64::from(shift)))
    };
    let mask = exit.width.mask() >> shift;
    let count = if inverse & mask == 1 {
        scaled
    } else {
        low(binary(Binary::Mul, scaled, constant(inverse & mask)), mask)
    };
    let value = match rec.evolution? {
        flow::Evolution::Constant { bits } => constant(bits),
        flow::Evolution::Linear { width, step } => {
            let add = binary(Binary::Mul, count.clone(), constant(step as u64));
            low(binary(Binary::Add, seed.clone(), add), width.mask())
        }
        flow::Evolution::Accumulator { .. } => return None,
    };
    let zero = binary(Binary::Eq, count, constant(0));
    let answer = op(
        Type::I64,
        Op::select(Value(0), Value(1), Value(2)),
        vec![zero, seed, value],
    );
    let answer = if let Some(test) = reachable {
        op(
            Type::I64,
            Op::select(Value(0), Value(1), Value(2)),
            vec![
                test,
                answer,
                Form::new(
                    "no_counted_exit".into(),
                    "open",
                    Type::I64,
                    Expr::Opaque("unreachable_counted_exit"),
                ),
            ],
        )
    } else {
        answer
    };
    (answer.text.len() <= 2048).then_some(answer)
}
