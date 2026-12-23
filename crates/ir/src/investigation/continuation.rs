//! Caller-side uses after an opaque call, conditional on its normal return.
//! Never bind the continuation from call inputs. Even RSP and nonvolatile
//! registers start as fresh symbols. Each acyclic path owns a local DAG.
use super::*;
use flow::ByteDef;

const PATHS: usize = 12;
const BLOCKS: usize = 32;
const DEFINITIONS: usize = 768;
const EFFECTS: usize = 96;

// Keep path alternatives separate. A straight-line summary is safe to
// display without guards only when there are no other arms or stops.
pub(super) fn compact(report: &Json) -> Option<Json> {
    let paths = report["paths"].as_array()?;
    let stops = report["stops"].as_array()?.len();
    let counts = || json!({"paths":paths.len(),"stops":stops,"limited":report["limited"]});
    let [path] = paths.as_slice() else {
        return Some(counts());
    };
    if stops != 0 || report["limited"] == true || !path["guards"].as_array()?.is_empty() {
        return Some(counts());
    }
    let accesses = path["accesses"].as_array()?;
    let outputs = &path["outputs"];
    let count = |kind: &str| accesses.iter().filter(|a| a["kind"] == kind).count();
    let mut out = json!({"reads":count("read"),"writes":count("write"),"guards":0});
    if let Some(text) = outputs["rax"]["form"].as_str()
        && text.len() <= 64
        && !text.contains('%')
    {
        out["rax"] = json!(text);
    }
    if outputs["rsp"]["relative_to"] == "post.rsp" {
        out["rsp_delta"] = outputs["rsp"]["offset"].clone();
    }
    if let Some(first) = accesses.iter().find(|a| a["kind"] == "read")
        && let Some(uses) = first["output_bits_from_read"].as_object()
        && uses.len() <= 6
    {
        out["first_read"] = json!({"site":first["site"],"outputs":uses.keys().collect::<Vec<_>>()});
    }
    let cleared = Location::FLAGS
        .into_iter()
        .filter(|loc| outputs[loc.to_string()]["constant"] == 0)
        .collect::<Vec<_>>();
    if !cleared.is_empty() {
        out["cleared"] = json!(cleared);
    }
    Some(out)
}

#[derive(Default)]
struct Slice {
    ids: HashMap<Value, Value>,
    source: Vec<(Value, Option<u32>)>,
    slots: Vec<(Type, Bits)>,
    ops: HashMap<Value, Op>,
    names: BTreeMap<Value, String>,
    aliases: HashMap<Value, Value>,
    effects: Vec<Effect>,
    guards: Vec<(usize, Value, bool)>,
}

struct Effect {
    definition: Definition,
    address: Option<Value>,
    data: Option<Value>,
    writer: Option<Value>,
}

// Only an intact, same-width write in this suffix can supply a load.
// Selecting an arm at each join keeps alternate writers separate. A
// remaining phi at the first block describes memory across the call.
fn writer(index: &Index<'_>, load: Value, edges: &[usize]) -> Option<Value> {
    let mut bytes = index.memory.loads.get(&load)?.clone();
    for &edge in edges.iter().rev() {
        index.memory.cross(index.control, &mut bytes, edge)?;
    }
    ByteDef::writer(&bytes)
}

impl Slice {
    fn fresh(&mut self, ssa: Value, ty: Type, site: Option<u32>) -> Value {
        let local = Value(self.slots.len() as u32);
        self.source.push((ssa, site));
        self.ids.insert(ssa, local);
        self.slots.push((ty, Bits::default()));
        local
    }

    fn block(&mut self, index: &Index<'_>, at: u32, edges: &[usize]) -> Option<()> {
        let block = &index.f.blocks[&at];
        for (&loc, &ssa) in &block.params {
            if let Some(&edge) = edges.last() {
                let arg = index.control.edges[edge].arguments(index.f)[&loc];
                self.ids.insert(ssa, self.ids[&arg]);
            } else {
                let local = self.fresh(ssa, loc.ty(), None);
                self.names.insert(local, format!("post.{loc}"));
            }
        }
        for d in &block.definitions {
            let mut op = d.op;
            op.operands(|id| *id = self.ids[id]);
            let mut effect = Effect {
                definition: d.clone(),
                address: None,
                data: None,
                writer: None,
            };
            match op {
                Op::Store {
                    address, source, ..
                } => {
                    self.ids.insert(d.value, source);
                    effect.address = Some(address);
                    effect.data = Some(source);
                }
                Op::Load { address, range, .. } => {
                    effect.address = Some(address);
                    let from = if matches!(range, RangeTag::Atomic(_)) {
                        None
                    } else {
                        writer(index, d.value, edges).filter(|id| {
                            self.ids
                                .get(id)
                                .is_some_and(|v| self.slots[v.0 as usize].0 == d.ty)
                        })
                    };
                    let value = if let Some(store) = from {
                        effect.writer = Some(store);
                        let v = self.ids[&store];
                        self.ids.insert(d.value, v);
                        v
                    } else {
                        let v = self.fresh(d.value, d.ty, Some(d.rva));
                        // SSA suffix disambiguates multiple lanes at one RVA.
                        self.names
                            .insert(v, format!("read@{:#x}.{}", d.rva, d.value.0));
                        v
                    };
                    effect.data = Some(value);
                }
                Op::LFence => {
                    let v = self.fresh(d.value, d.ty, Some(d.rva));
                    self.names.insert(v, format!("fence.{}", d.value.0));
                }
                _ => {
                    let id = self.fresh(d.value, d.ty, Some(d.rva));
                    if op == Op::Undefined {
                        self.names.insert(id, format!("undefined.{}", d.value.0));
                    } else {
                        self.ops.insert(id, op);
                    }
                    continue;
                }
            }
            if self.effects.len() == EFFECTS {
                return None;
            }
            self.effects.push(effect);
        }
        Some(())
    }

    fn resolve(&self, id: Value) -> Value {
        self.aliases.get(&id).copied().unwrap_or(id)
    }

    // A load value is its own leaf. Its address is a separate root and
    // the read itself survives even if all of its data uses disappear.
    fn inputs(&self, root: Value, budget: &mut usize) -> Option<BTreeMap<&str, String>> {
        let order = symbolic::order(&[root], &self.ops);
        *budget = budget.checked_sub(1 + order.len())?;
        let info = |v: Value| self.slots[v.0 as usize];
        let mut wanted = HashMap::from([(root, info(root).0.mask())]);
        for id in order.into_iter().rev() {
            let mask = wanted.remove(&id).unwrap_or(0) & !info(id).1.known;
            flow::demand::inputs(self.ops[&id], mask, info, |v, bits| {
                *wanted.entry(v).or_default() |= bits;
            });
        }
        Some(
            wanted
                .into_iter()
                .filter(|(_, mask)| *mask != 0)
                .map(|(v, mask)| (self.names[&v].as_str(), format!("{mask:#x}")))
                .collect(),
        )
    }

    fn finish(
        mut self,
        index: &Index<'_>,
        edges: &[usize],
        block: &Block,
        outputs: &Bindings,
        budget: &mut usize,
    ) -> Option<Json> {
        let mut roots = outputs.values().map(|v| self.ids[v]).collect::<Vec<_>>();
        for effect in &self.effects {
            roots.extend(effect.address);
            roots.extend(effect.data);
        }
        roots.extend(self.guards.iter().map(|g| g.1));
        let (stats, relations) = symbolic::reduce(
            &roots,
            &mut self.ops,
            &mut self.slots,
            &mut self.aliases,
            (*budget).min(240_000),
        );
        *budget -= stats.work;
        if stats.budget_cut {
            return None;
        }
        let mut terms = HashMap::new();
        let mut expressions = BTreeMap::new();
        let live = roots.iter().map(|&v| self.resolve(v)).collect::<Vec<_>>();
        for id in self
            .names
            .keys()
            .copied()
            .chain(symbolic::order(&live, &self.ops))
        {
            let ty = self.slots[id.0 as usize].0;
            let source = self.source.get(id.0 as usize);
            let ssa = source.map(|s| s.0);
            let site = source.and_then(|s| s.1).map(addr);
            let mut text = if let Some(name) = self.names.get(&id) {
                expressions.insert(id, json!({"ty":ty,"ssa":ssa,"site":site,"input":name}));
                Term::plain(name.clone())
            } else {
                let op = self.ops[&id];
                expressions.insert(id, json!({"ty":ty,"ssa":ssa,"site":site,"op":op}));
                let def = Definition {
                    value: id,
                    ty,
                    rva: 0,
                    op,
                };
                project::render_definition(
                    &def,
                    None,
                    &terms,
                    &mut project::Annotation::default(),
                    None,
                    &index.ev,
                )
            };
            if ty == Type::I64
                && let Some((base, delta)) = relations.offset(id)
                && let Some(name) = self.names.get(&base)
                && delta != 0
            {
                let off = delta as i64;
                text = Term::plain(format!(
                    "u64({name} {} {:#x})",
                    if off < 0 { "-" } else { "+" },
                    off.unsigned_abs()
                ));
            }
            if text.text.len() > 180 {
                text = Term::plain(id.to_string());
            }
            text.width = ty.bits();
            terms.insert(id, text);
        }
        let mut term = |id| -> Option<Json> {
            let v = self.resolve(id);
            let mut out =
                json!({"local":v,"form":terms[&v].text,"bits_from":self.inputs(v,budget)?});
            let (ty, bits) = self.slots[v.0 as usize];
            if let Some(k) = bits.concrete(ty) {
                out["constant"] = json!(k);
            } else if ty == Type::I64
                && let Some((base, delta)) = relations.offset(v)
                && let Some(name) = self.names.get(&base)
            {
                out["relative_to"] = json!(name);
                out["offset"] = json!(delta as i64);
            }
            Some(out)
        };
        let mut guards = Vec::new();
        let mut contradicted = false;
        let mut expected = BTreeMap::new();
        for &(edge, id, when) in &self.guards {
            let condition = term(id)?;
            contradicted |= condition["constant"]
                .as_u64()
                .is_some_and(|k| (k != 0) != when);
            contradicted |= expected
                .insert(self.resolve(id), when)
                .is_some_and(|prior| prior != when);
            guards.push(json!({"edge":edge,"when":when,"condition":condition}));
        }
        let mut results = BTreeMap::new();
        for (&loc, &id) in outputs {
            let mut output = term(self.ids[&id])?;
            output["ssa"] = json!(id);
            // Keep the full-width operand of an actual equality with
            // zero. A bit-dependence mask alone cannot prove the test.
            if loc == Location::Zf
                && let Some(&binary_op!(Binary::Eq, lhs, rhs)) =
                    self.ops.get(&self.resolve(self.ids[&id]))
            {
                for (x, k) in [(lhs, rhs), (rhs, lhs)] {
                    let (ty, bits) = self.slots[self.resolve(k).0 as usize];
                    if bits.concrete(ty) == Some(0) {
                        output["zero_test"] = json!({"local":self.resolve(x),"bits":ty.bits()});
                        break;
                    }
                }
            }
            results.insert(loc, output);
        }
        let mut accesses = Vec::new();
        let mut reads = HashMap::new();
        for e in &self.effects {
            let d = &e.definition;
            let mut row = json!({"ssa":d.value,"site":addr(d.rva),"instruction":index.instructions.get(&d.rva)});
            match d.op {
                Op::Load {
                    alignment, range, ..
                }
                | Op::Store {
                    alignment, range, ..
                } => {
                    let read = matches!(d.op, Op::Load { .. });
                    row["kind"] = json!(if read { "read" } else { "write" });
                    row["bits"] = json!(d.ty.bits());
                    row["range"] = json!(range);
                    row["alignment"] = json!(alignment);
                    row["address"] = term(e.address?)?;
                    let data = term(e.data?)?;
                    if let Some(store) = e.writer {
                        row["forwarded_from"] = json!(store);
                    } else if read {
                        let name = self.names.get(&e.data?)?;
                        reads.insert(name.as_str(), accesses.len());
                        let mut consumers = BTreeMap::new();
                        for (loc, output) in &results {
                            if let Some(mask) = output["bits_from"].get(name) {
                                consumers.insert(*loc, mask);
                            }
                        }
                        row["output_bits_from_read"] = json!(consumers);
                        row["later_uses"] = json!([]);
                        row["guard_edges"] = json!(
                            guards
                                .iter()
                                .filter(|g| g["condition"]["bits_from"].get(name).is_some())
                                .map(|g| &g["edge"])
                                .collect::<Vec<_>>()
                        );
                    }
                    row["value"] = data;
                }
                Op::LFence => row["kind"] = json!("fence"),
                _ => unreachable!(),
            }
            accesses.push(row);
        }
        // A result absent from the return registers can still determine
        // which address gets touched, or which bytes a store writes.
        for i in 0..accesses.len() {
            let (prior, rest) = accesses.split_at_mut(i);
            let access = &rest[0];
            for key in ["address", "value"] {
                if key == "value" && access["kind"] != "write" {
                    continue;
                }
                if let Some(sources) = access[key]["bits_from"].as_object() {
                    for (name, mask) in sources {
                        if let Some(&n) = reads.get(name.as_str())
                            && n < i
                        {
                            prior[n]["later_uses"].as_array_mut()?.push(
                                json!({"ssa":access["ssa"],"site":access["site"],"as":key,"mask":mask}));
                        }
                    }
                }
            }
        }
        Some(
            json!({"edges":edges,"return_site":addr(block.exit_rva),"guards":guards,
            "contradicted":contradicted,"accesses":accesses,"outputs":results,
            "expressions":expressions,"simplification":stats}),
        )
    }
}

// A branch arm owns its path, including the incoming arguments at a
// later join. No path crosses another call, follows an unresolved target,
// or reuses one SSA ID for multiple visits to a loop.
pub(super) fn analyze(index: &Index<'_>, start: u32, budget: &mut usize) -> Json {
    let before = *budget;
    let mut pending = vec![(start, Vec::<usize>::new(), 0usize)];
    let mut paths = Vec::new();
    let mut stops = Vec::new();
    let mut limited = false;
    while let Some((at, edges, count)) = pending.pop() {
        let b = &index.f.blocks[&at];
        let total = count + b.definitions.len() + b.params.len();
        let mut stop = |reason: &str| {
            stops.push(
                json!({"block":addr(at),"site":addr(b.exit_rva),"edges":&edges,"reason":reason}),
            );
        };
        if *budget == 0 || edges.len() >= BLOCKS || total > DEFINITIONS {
            stop("work_limit");
            limited = true;
            continue;
        }
        *budget -= 1;
        if edges.iter().any(|&id| index.control.edges[id].from == at) {
            stop("cycle");
            continue;
        }
        match &b.exit {
            Exit::Return { outputs } => {
                let result = (|| {
                    *budget = budget.checked_sub(total)?;
                    let mut state = Slice::default();
                    for (n, &id) in edges.iter().enumerate() {
                        let e = index.control.edges[id];
                        state.block(index, e.from, &edges[..n])?;
                        if let Some(guard) = e.guard {
                            state
                                .guards
                                .push((id, state.ids[&guard.condition], guard.when));
                        }
                    }
                    state.block(index, at, &edges)?;
                    state.finish(index, &edges, b, outputs, budget)
                })();
                if let Some(path) = result {
                    paths.push(path);
                } else {
                    stop("projection_limit");
                    limited = true;
                }
            }
            Exit::Branch { .. } | Exit::Jump { .. } => {
                let next = &index.control.outgoing[&at];
                if paths.len() + stops.len() + pending.len() + next.len() > PATHS {
                    stops.push(json!({"block":addr(at),"site":addr(b.exit_rva),"edges":edges,"reason":"path_limit"}));
                    limited = true;
                    continue;
                }
                for &id in next.iter().rev() {
                    let mut route = edges.clone();
                    route.push(id);
                    pending.push((index.control.edges[id].to, route, total));
                }
            }
            Exit::Call { .. } => stop("next_call"),
            Exit::UnknownTarget { .. } => stop("unknown_transfer"),
            Exit::DirectJump { .. } => stop("layout_dependent_jump"),
            Exit::Finding { .. } => stop("finding"),
        }
    }
    json!({"start":addr(start),"paths":paths,"stops":stops,"limited":limited,"work":before-*budget,
        "scope":"Conditional on normal return and fault-free execution along the indicated edges. post.* denotes fresh call outputs. The access list is ordered. Bit masks trace value uses separately from address and guard uses. Paths are structural and may be infeasible."})
}
