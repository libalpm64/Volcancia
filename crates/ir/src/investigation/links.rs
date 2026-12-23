//! Evidence that remains valid when a particular path stops at a loop.
//! The graph is closed over all structural predecessors. No native target
//! lookup or assumed ABI preservation is involved.
use super::*;
use flow::copies::{Copies, CopyProof, Origin, relations};
use flow::incoming::Facts;

pub(super) fn expression(proof: &CopyProof) -> String {
    let (name, loc) = match proof.origin {
        Origin::Entry { location } => (format!("entry.{location}"), location),
        Origin::AfterCall { site, location } => {
            (format!("after_call({site:#x}).{location}"), location)
        }
    };
    if proof.bits == loc.ty().bits() {
        name
    } else {
        format!("extract({name}, {}, {})", proof.offset, proof.bits)
    }
}

fn describe(p: &CopyProof) -> Json {
    let sites = |set: &BTreeSet<u32>| set.iter().copied().map(addr).collect::<Vec<_>>();
    json!({"form":expression(p),"source":p.origin,"bits":p.bits,"offset":p.offset,
        "stores":sites(&p.stores),"loads":sites(&p.loads),"copied_by_calls":sites(&p.calls),
        "back_edges":p.back_edges})
}

// Walk a single full-width copy chain. Require all eight lanes to agree
// on the source word and byte indices. Retain every excluded edge pair.
fn word_chain(index: &Index<'_>, c: &mut Copies<'_>, facts: &Facts, mut v: Value) -> Json {
    let mut chain = Vec::new();
    let mut seen = BTreeSet::new();
    let mut stop = "step_limit";
    for _ in 0..64 {
        if !seen.insert(v) {
            stop = "recurrence";
            break;
        }
        let Some(d) = c.definition(v) else {
            stop = "block_input_or_call";
            break;
        };
        let mut step = json!({"ssa":v,"rva":addr(d.rva),"instruction":index.instructions[&d.rva]});
        let fixed = |id: Value| facts.get(id).1.concrete(Type::I64);
        let next = match d.op {
            Op::Store { source, .. } => Some(source),
            Op::Load { .. } => {
                let mut writer = None;
                let mut excluded = BTreeSet::new();
                let mut valid = true;
                for (i, &lane) in index.memory.loads[&v].iter().enumerate() {
                    let Some(w) = c.reaching(lane, Some(facts)) else {
                        valid = false;
                        break;
                    };
                    if !w.complete() || w.stores.len() != 1 {
                        valid = false;
                        break;
                    }
                    let &(store, offset) = w.stores.first().unwrap();
                    if offset as usize != i
                        || writer.is_some_and(|id| id != store)
                        || c.definition(store).is_none_or(|s| s.ty != Type::I64)
                    {
                        valid = false;
                        break;
                    }
                    excluded.extend(w.excluded);
                    writer = Some(store);
                }
                if !excluded.is_empty() {
                    step["excluded_edge_pairs"] = json!(excluded);
                }
                if valid { writer } else { None }
            }
            binary_op!(Binary::Or | Binary::Xor | Binary::Add, lhs, rhs)
                if fixed(lhs) == Some(0) =>
            {
                Some(rhs)
            }
            binary_op!(
                Binary::Or | Binary::Xor | Binary::Add | Binary::Sub,
                lhs,
                rhs
            ) if fixed(rhs) == Some(0) => Some(lhs),
            binary_op!(Binary::Mul, lhs, rhs) if fixed(lhs) == Some(1) => Some(rhs),
            binary_op!(Binary::Mul, lhs, rhs) if fixed(rhs) == Some(1) => Some(lhs),
            Op::Select { condition, yes, no } => facts
                .get(condition)
                .1
                .concrete(Type::I1)
                .map(|b| if b == 0 { no } else { yes }),
            _ => None,
        };
        if let Some(slot) = index.ev.slots.get(&v) {
            step["entry_rsp_offset"] = json!(slot);
        }
        if let Some(next) = next {
            step["copy_of"] = json!(next);
            chain.push(step);
            v = next;
        } else {
            step["expression"] = json!(d.op);
            chain.push(step);
            stop = "expression";
            break;
        }
    }
    json!({"chain":chain,"stop":stop,"remaining_ssa":v})
}

fn dependencies(
    index: &Index<'_>,
    c: &mut Copies<'_>,
    facts: &Facts,
    roots: &BTreeMap<Value, u64>,
) -> Option<Json> {
    if facts.limited || roots.is_empty() {
        return None;
    }
    let data = c.sources(facts, roots, false)?;
    let inputs = data
        .inputs
        .into_iter()
        .map(|(loc, bits)| (loc, format!("{bits:#x}")))
        .collect::<BTreeMap<_, _>>();
    let mut reads = Vec::new();
    for (id, mask) in data.open_reads {
        let d = c.definition(id)?;
        let Op::Load { address, .. } = d.op else {
            return None;
        };
        let path = (reads.len() < 8).then(|| word_chain(index, c, facts, address));
        reads.push(
            json!({"rva":addr(d.rva),"instruction":index.instructions[&d.rva],
            "ssa":id,"address":address,"address_trace":path,"bits":format!("{mask:#x}")}),
        );
    }
    Some(
        json!({"entry_bits":inputs,"open_reads":reads,"opaque_calls":data.opaque_calls,
        "undefined_sites":data.undefined.into_iter().map(addr).collect::<Vec<_>>(),"back_edges":data.back_edges,"values":data.definitions}),
    )
}

// Render only small, single-width expressions grounded entirely in
// entry values. In particular a local load has no printable input name.
fn word_form(index: &Index<'_>, facts: &Facts, id: Value, remaining: &mut usize) -> Option<String> {
    use flow::incoming::ReducedTerm;
    *remaining = remaining.checked_sub(1)?;
    let (_, _, term) = facts.feedback.reduced_term(id)?;
    let mut child = |v| word_form(index, facts, v, remaining);
    Some(match term {
        ReducedTerm::Input(origin) => {
            let (&loc, _) = index.f.blocks[&index.control.entry]
                .params
                .iter()
                .find(|(_, x)| **x == origin)?;
            format!("entry.{loc}")
        }
        ReducedTerm::Expr(Op::Constant { bits }) => format!("{bits:#x}"),
        ReducedTerm::Expr(Op::ByteSwap { source }) => format!("bswap({})", child(source)?),
        ReducedTerm::Expr(Op::Not { source }) => format!("~{}", child(source)?),
        ReducedTerm::Expr(Op::Binary { kind, lhs, rhs }) => {
            let symbol = match kind {
                Binary::Add => "+",
                Binary::Sub => "-",
                Binary::Mul => "*",
                Binary::Xor => "^",
                Binary::Or => "|",
                Binary::And => "&",
                _ => return None,
            };
            format!("({} {symbol} {})", child(lhs)?, child(rhs)?)
        }
        _ => return None,
    })
}

// A class ID is meaningful only within this investigation. Keep the
// actual SSA ID at every opaque leaf. A truncated table explicitly lists
// all referenced classes that did not fit.
fn reduced_expression(index: &Index<'_>, facts: &Facts, v: Value) -> Option<Json> {
    use flow::incoming::ReducedTerm;
    let root = facts.feedback.reduced_root(v)?;
    let mut nodes = BTreeMap::new();
    let mut queue = std::collections::VecDeque::from([root]);
    let mut boundary = BTreeSet::new();
    while let Some(id) = queue.pop_front() {
        if nodes.contains_key(&id) {
            continue;
        }
        if nodes.len() == 48 {
            boundary.insert(id);
            continue;
        }
        let (ty, bits, term) = facts.feedback.reduced_term(id)?;
        let mut row = json!({"ty":ty});
        if bits.known != 0 {
            row["bits"] = json!(bits);
        }
        match term {
            ReducedTerm::Input(origin) => {
                row["ssa"] = json!(origin);
                if let Some((&loc, _)) = index.f.blocks[&index.control.entry]
                    .params
                    .iter()
                    .find(|(_, x)| **x == origin)
                {
                    row["entry"] = json!(loc);
                }
            }
            ReducedTerm::Expr(mut op) => {
                op.operands(|x| queue.push_back(*x));
                row["op"] = json!(op);
            }
        }
        nodes.insert(id, row);
    }
    let mut view = json!({"value":v,"root":root,"classes":nodes,"unexpanded":boundary});
    if let Some(form) = word_form(index, facts, root, &mut 18) {
        view["form"] = json!(format!("u{}({form})", facts.get(v).0.bits()));
    }
    Some(view)
}

fn slot(index: &Index<'_>, c: &mut Copies<'_>, at: u32, facts: &Facts) -> Option<Json> {
    let bytes = index.memory.target_slots.get(&at)?;
    let mut lanes = Vec::new();
    let mut sites = BTreeSet::new();
    let mut retained = BTreeSet::new();
    let mut demanded = BTreeMap::<Value, u64>::new();
    let mut excluded = BTreeSet::new();
    let mut joins = BTreeMap::<u32, BTreeMap<usize, BTreeSet<String>>>::new();
    let mut complete = true;
    for &lane in bytes {
        let w = c.writers(lane)?;
        let filtered = c.reaching(lane, Some(facts))?;
        excluded.extend(filtered.excluded);
        for (store, byte) in filtered.stores {
            retained.insert(addr(c.definition(store)?.rva));
            *demanded.entry(store).or_default() |= 255u64 << (8 * byte);
        }
        for &version in &w.joins {
            let p = &index.memory.phis[version];
            let arms = joins.entry(p.block).or_default();
            for arm in &p.inputs {
                let writers = c.writers(arm.source)?;
                let sites = arms.entry(arm.edge).or_default();
                for (v, _) in writers.stores {
                    sites.insert(addr(c.definition(v)?.rva));
                }
            }
        }
        complete &= w.complete();
        let mut stores = Vec::new();
        for (value, offset) in w.stores {
            let d = c.definition(value)?;
            let Op::Store { source, .. } = d.op else {
                return None;
            };
            sites.insert(d.rva);
            stores.push(json!({"rva":addr(d.rva),"ssa":value,"source":source,"byte":offset,
                "entry_rsp_offset":index.ev.slots.get(&value),"conditional":index.ev.conditional.contains(&value)}));
        }
        lanes.push(json!({"stores":stores,"stops":w.stops,"back_edges":w.back_edges}));
    }
    let writers = sites.into_iter().map(addr).collect::<Vec<_>>();
    let mut changes = Vec::new();
    for (block, arms) in joins {
        if arms.values().all(|v| Some(v) == arms.values().next()) {
            continue;
        }
        let rows = arms
            .into_iter()
            .map(|(edge, sites)| {
                let e = index.control.edges[edge];
                json!({"edge":edge,"from":addr(e.from),"back_edge":e.back_edge,"sites":sites,
                "known_branch_taken":facts.decisions.get(&edge)})
            })
            .collect::<Vec<_>>();
        changes.push(json!({"block":addr(block),"arms":rows}));
    }
    let mut sources = BTreeMap::new();
    if demanded.len() <= 16 {
        // Keep independent budgets. A reduced walk cannot suppress any
        // of the structural writer evidence or its memory history.
        let mut reduced = index.copies.fork();
        for (&v, &mask) in &demanded {
            let site = addr(c.definition(v)?.rva);
            if let Some(mut detail) = dependencies(index, c, facts, &BTreeMap::from([(v, mask)])) {
                detail["store"] = json!(v);
                if facts.feedback.has_plan()
                    && let Some(d) = reduced.sources(facts, &BTreeMap::from([(v, mask)]), true)
                {
                    detail["simplified"] = json!({
                        "ssa_values":d.definitions,"expression_nodes":d.expressions,
                        "total":d.definitions+d.expressions,"entry_bits":d.inputs,
                        "open_reads":d.open_reads,"opaque_calls":d.opaque_calls,
                        "undefined_sites":d.undefined,"back_edges":d.back_edges
                    });
                    if let Some(expr) = reduced_expression(index, facts, v) {
                        detail["simplified"]["expression"] = expr;
                    }
                }
                if c.definition(v)?.ty == Type::I64 {
                    detail["word_trace"] = word_chain(index, c, facts, v);
                }
                sources.insert(format!("{site}.{}", v.0), detail);
            }
        }
    }
    Some(
        json!({"all_bytes_accounted_for":complete,"possible_store_sites":writers,"bytes":lanes,
        "writer_changes":changes,"after_branch_checks":retained,"excluded_edge_pairs":excluded,
        "writer_dependencies":sources,"omitted_dependencies":demanded.len()-sources.len()}),
    )
}

fn transfer(index: &Index<'_>, c: &mut Copies<'_>, site: &UnknownTarget, facts: &Facts) -> Json {
    let at = site.frontier.site_rva;
    let mut inputs = BTreeMap::new();
    let mut open = Vec::new();
    for loc in Location::GPRS {
        if let Some(&v) = site.inputs.get(&loc)
            && let Some(p) = c.prove(v, 0, 64)
        {
            inputs.insert(loc, describe(&p));
        } else {
            open.push(loc);
        }
    }
    let mut result = json!({"site":addr(at),"kind":site.frontier.transfer,
        "instruction":index.instructions[&at],"operand":site.frontier.target,
        "continuation":site.frontier.continuation_rva.map(addr),"register_copies":inputs,
        "other_gprs":open,"target_verified":false});
    if let Some(report) = slot(index, c, at, facts) {
        result["slot"] = report;
    }
    if let TargetExpr::Register { value } = site.frontier.target
        && let Some(p) = c.prove(value, 0, 64)
    {
        result["operand_copy"] = describe(&p);
    }
    // Record dereferences even if they have no data dependency on the
    // selected return. They can still fault before reaching the RET.
    if let Some(next) = &site.continuation
        && site.frontier.transfer == Transfer::IndirectCall
        && index.control.incoming[&next.rva].len() == 1
        && next.rva != index.control.entry
    {
        let b = &index.f.blocks[&next.rva];
        let mut accesses = Vec::new();
        for d in &b.definitions {
            let (address, kind) = match d.op {
                Op::Load { address, .. } => (address, "load"),
                Op::Store { address, .. } => (address, "store"),
                _ => continue,
            };
            if let Some(proof) = c.prove(address, 0, 64)
                && let Origin::AfterCall {
                    site,
                    location: loc,
                } = proof.origin
                && site == at
            {
                accesses.push(json!({"site":addr(d.rva),"kind":kind,"bits":d.ty.bits(),
                    "address_register":loc,"instruction":index.instructions[&d.rva]}));
            }
        }
        result["continuation_direct_accesses"] = json!(accesses);
        if let Exit::Return { outputs } = &b.exit {
            let mut returned = BTreeMap::new();
            for loc in Location::GPRS {
                if let Some(&value) = outputs.get(&loc)
                    && let Some(src) = c.prove(value, 0, 64)
                    && matches!(src.origin,Origin::AfterCall{site,..} if site==at)
                {
                    returned.insert(loc, expression(&src));
                }
            }
            result["return_site"] = json!(addr(b.exit_rva));
            result["returned_copies"] = json!(returned);
        }
    }
    result
}

pub(super) fn analyze(index: &Index<'_>, roots: &[Root], facts: &Facts) -> Json {
    let mut c = index.copies.fork();
    let mut selected = BTreeMap::new();
    let mut known_bits = BTreeMap::new();
    let mut word_traces = BTreeMap::new();
    let mut expressions = BTreeMap::new();
    let mut excluded_sites = BTreeSet::new();
    for r in roots {
        if r.block != index.control.entry
            && index.control.incoming[&r.block]
                .iter()
                .all(|id| facts.unreachable.contains(id))
        {
            excluded_sites.insert(addr(r.at));
            continue;
        }
        let (ty, b) = facts.get(r.value);
        if expressions.len() < 16
            && r.offset == 0
            && r.bits == ty.bits()
            && let Some(expr) = reduced_expression(index, facts, r.value)
        {
            expressions.insert(addr(r.at), expr);
        }
        let mask = u64::MAX >> (64 - r.bits);
        let known = (b.known >> r.offset) & mask;
        if known != 0 {
            known_bits.insert(
                addr(r.at),
                Bits {
                    known,
                    value: (b.value >> r.offset) & known,
                },
            );
        }
        if let Some(p) = c.prove(r.value, r.offset, r.bits) {
            selected.insert(addr(r.at), describe(&p));
        } else if r.bits == 64 && (r.point.is_some() || r.write) && !facts.limited {
            word_traces.insert(addr(r.at), word_chain(index, &mut c, facts, r.value));
        }
    }
    let transfers = transfers(index, &mut c, facts);
    let mut flag_copies = Vec::new();
    for s in index.control.calls.values().filter(|s| s.summarized()) {
        for (&to, r) in &s.results {
            if to.ty() != Type::I1 {
                continue;
            }
            if let Some(input) = r.from_input
                && s.inputs.get(&to) != Some(&input)
                && let Some((&from, _)) = s.inputs.iter().find(|(_, v)| **v == input)
            {
                flag_copies.push(json!({"site":addr(s.site),"callee":addr(s.target),
                    "from":from,"to":to,"input":input,"output":r.value,"term":r.term}));
            }
        }
    }
    let iterations = &facts.iterations;
    let mut report = json!({"selected":selected,"known_bits":known_bits,"word_traces":word_traces,
        "iterations":iterations, "feedback":facts.feedback, "excluded_sites":excluded_sites,
        "indirect":transfers,"flag_copies":flag_copies,
        "limited":c.limited()||facts.limited,"incoming_decisions":facts.decisions,
        "unreachable_edges":facts.unreachable,
        "scope":"Copies and fixed bits apply if reached. Post-call registers are symbolic. Writer sets are structural alternatives in low-byte order. Dependencies are possible data sources and exclude path selection. Neither reachability nor the callee is inferred."});
    let stack = relations::stack(&c);
    if !expressions.is_empty() {
        report["reduced_expressions"] = json!(expressions);
    }
    if !facts.relations.proofs.is_empty()
        || facts.relations.budget.incomplete()
        || facts.relations.arithmetic.incomplete()
        || !facts.relations.arithmetic.expressions.is_empty()
        || !facts.relations.arithmetic.propagation.values.is_empty()
        || !facts.relations.arithmetic.propagation.loop_slots.is_empty()
        || !facts
            .relations
            .arithmetic
            .propagation
            .loop_inputs
            .is_empty()
        || !stack.pairs.is_empty()
        || stack.budget.incomplete()
    {
        report["relations"] = json!(facts.relations);
        report["relations"]["stack"] = json!(stack);
    }
    if !index.control.joins.is_empty()
        || !facts.relations.proofs.is_empty()
        || roots
            .iter()
            .any(|r| facts.feedback.known(r.value).is_some())
    {
        use flow::incoming::states;
        let mut queries = BTreeMap::new();
        for r in roots {
            queries
                .entry(r.block)
                .or_insert_with(Vec::new)
                .push(states::Query {
                    site: r.at,
                    value: r.value,
                    offset: r.offset,
                    width: r.bits,
                });
        }
        let states = states::analyze(
            index.f,
            index.control,
            index.memory,
            facts,
            &queries,
            iterations,
        );
        report["visit_states"] = json!(states);
    }
    report
}

pub(super) fn transfers(index: &Index<'_>, c: &mut Copies<'_>, facts: &Facts) -> Vec<Json> {
    let mut transfers = Vec::new();
    let mut continuation_work = 1_000_000;
    for b in index.f.blocks.values() {
        if let Exit::UnknownTarget { site } = &b.exit
            && matches!(
                site.frontier.transfer,
                Transfer::IndirectCall | Transfer::IndirectJump
            )
        {
            let mut row = transfer(index, c, site, facts);
            if site.frontier.transfer == Transfer::IndirectCall
                && let Some(next) = &site.continuation
            {
                row["post_call"] = continuation::analyze(index, next.rva, &mut continuation_work);
            }
            transfers.push(row);
        }
    }
    transfers
}

pub(super) fn compact_relations(report: &Json) -> Option<Json> {
    let proofs = report["proofs"].as_object()?;
    let pairs = report["stack"]["pairs"].as_array()?;
    let propagation = &report["arithmetic"]["propagation"];
    let limited = propagation["limited"] == true
        || [report, &report["stack"], &report["arithmetic"]]
            .iter()
            .any(|r| r["limited"] == true || r["query_limits"] != 0);
    let mut summary = json!({"operations":proofs.len(), "register_slot_pairs":pairs.len(),
        "limited":limited});
    if let Some(values) = propagation["values"].as_object()
        && !values.is_empty()
    {
        summary["propagation"] = json!({"values":values.len(),
            "loads":propagation["loads"],"complete_loads":propagation["complete_loads"],
            "loop_slots":propagation["loop_slots"].as_array()?.len(),
            "loop_inputs":propagation["loop_inputs"].as_array()?.len()});
    }
    if let Some(expressions) = report["arithmetic"]["expressions"].as_object()
        && let Some((id, expr)) = expressions.iter().min_by_key(|(_, x)| {
            (
                !x["arithmetic"]["substitutions"].is_array(),
                x["form"].as_str().map(str::len),
            )
        })
    {
        summary["expressions"] = json!(expressions.len());
        summary["expression"] = json!({"ssa":id,"rva":addr(expr["rva"].as_u64()? as u32),
            "form":expr["form"]});
        if let Some(inputs) = expr["arithmetic"]["substitutions"].as_array() {
            summary["expression"]["substitutions"] = json!(inputs);
        }
    }
    if let Some((id, p)) = proofs.iter().min_by_key(|(_, p)| {
        (
            !p["arithmetic"]["transfers"].is_array(),
            !p["arithmetic"]["substitutions"].is_array(),
            p["rva"].as_u64(),
        )
    }) {
        summary["example"] = json!({"ssa":id,"rva":addr(p["rva"].as_u64()? as u32),
            "operation":p["operation"],"result":p["result"],"sources":p["shared_parameters"],
            "back_edges":p["back_edges"]});
        if let Some(inputs) = p["arithmetic"]["substitutions"].as_array() {
            summary["example"]["substitutions"] = json!(inputs);
        }
        if let Some(inputs) = p["arithmetic"]["transfers"].as_array() {
            summary["example"]["transfers"] = json!(inputs);
        }
        if let Some(w) = p["arithmetic"]["witnesses"]
            .as_array()
            .and_then(|rows| rows.first())
        {
            summary["example"]["witness"] = w.clone();
        }
    }
    if let Some(p) = pairs.first() {
        summary["pair"] = json!({"block":addr(p["block"].as_u64()? as u32),
            "entry_rsp_offset":p["entry_rsp_offset"],"slot_form":p["slot_form"]});
    }
    Some(summary)
}

pub(super) fn compact_visits(graph: &Json) -> Option<Json> {
    let visits = graph["visits"].as_array()?;
    let split = graph["split_branches"].as_array()?;
    let mut item = json!({"states":visits.len(),"stops":graph["stops"],
        "limit":graph["limit"],"refined_decisions":graph["refined_decisions"],
        "split_branches":split.iter().take(6).map(|site|addr(site.as_u64().unwrap() as u32)).collect::<Vec<_>>(),
        "more_branches":split.len().saturating_sub(6)});
    if let Some(early) = graph.get("early_pruning") {
        item["early_pruning"] = json!({
            "initial_limit":early["initial_limit"],
            "initial_states":early["initial_states"],
            "excluded_edges":early["cuts"].as_array()?.len(),
        });
    }
    if graph["return_rax"]["known"]
        .as_u64()
        .is_some_and(|n| n != 0)
    {
        item["return_rax"] = graph["return_rax"].clone();
    }
    if let Some(case) = graph["refinements"]["cases"]
        .as_array()
        .and_then(|rows| rows.first())
        && case["zero_low_image_bits"] == 0
    {
        item["excluded_states"] = json!(case["excluded_states"].as_array()?.len());
        if case["return_rax"].is_object() && case["return_rax"] != graph["return_rax"] {
            item["refined_return_rax"] = case["return_rax"].clone();
        }
        if case["return_rax_candidates"].is_array() {
            item["return_rax_candidates"] = case["return_rax_candidates"].clone();
        }
        if let Some(rows) = case["nested_exits"].as_object()
            && rows.len() <= 4
            && case["nested_exits"].to_string().len() <= 320
        {
            item["nested_exits"] = case["nested_exits"].clone();
            if case["return_rax_candidates"].is_array()
                && let Some(ends) = case["terminals"].as_array()
                && ends.len() <= 6
                && ends.iter().all(|t| t["nested_exits"].is_object())
            {
                let paths = Json::Array(
                    ends.iter()
                        .map(|t| {
                            let state = t["state"].as_u64().unwrap() as usize;
                            json!({"state":state, "rax":visits[state]["return_rax"]["value"],
                        "nested_exits":t["nested_exits"]})
                        })
                        .collect(),
                );
                if paths.to_string().len() <= 512 {
                    item["return_paths"] = paths;
                }
            }
        }
    }
    Some(item)
}

// Keep the guard on the same object as its surviving and excluded
// state IDs. Never present filtering for one site as a global fact.
fn state_ids(states: &Json, site: &Json, bits: &Json) -> Option<(Vec<usize>, Vec<usize>)> {
    let case = states["refinements"]["cases"]
        .as_array()?
        .iter()
        .find(|c| c["zero_low_image_bits"] == *bits)?;
    let excluded = case["excluded_states"].as_array()?;
    let (cut, live): (Vec<_>, Vec<_>) = states["visits"]
        .as_array()?
        .iter()
        .enumerate()
        .filter(|(_, v)| v["site"] == *site && v["stop"] == "unknown_transfer")
        .map(|(i, _)| i)
        .partition(|&i| excluded.contains(&json!(i)));
    (!cut.is_empty() && !live.is_empty() && cut.len() + live.len() <= 6).then_some((cut, live))
}

// Keep exact copies distinct from operands still mentioned by reductions.
fn compact_composition(report: &Json, states: &Json) -> Option<Json> {
    let sums = report["sums"].as_array()?;
    let stops = report["stops"].as_array()?.len();
    if sums.is_empty() && stops == 0 {
        return None;
    }
    let mut links = json!({});
    let mut reads = json!({});
    let rva = |v: &Json| v.as_u64().map(|n| addr(n as u32));
    for sum in sums.iter().take(8) {
        let mut node = json!({});
        for key in ["register", "memory"] {
            let arg = &sum[key];
            let ids = arg["sum_inputs"].as_array()?;
            if let Some(id) = rva(&arg["exact_sum"]) {
                node[format!("{key}_equals")] = json!(id);
            } else if !ids.is_empty() {
                node[format!("{key}_references")] =
                    json!(ids.iter().filter_map(rva).collect::<Vec<_>>());
            }
        }
        // A partial rendering can refer to graph-local SSA IDs. Keep
        // those in the full report alongside their definitions.
        for (key, term) in [
            ("linked_result", &sum["linked"]["masked_delta"]),
            ("linked_result", &sum["linked"]["result"]),
            ("result", &sum["result"]["value"]),
        ] {
            if let Some(text) = term["expression"].as_str()
                && text.len() <= 192
                && !text.contains('%')
            {
                node[key] = json!(text);
                break;
            }
        }
        if let (Some(lo), Some(hi)) = (
            sum["back_edges"]["min"].as_u64(),
            sum["back_edges"]["max"].as_u64(),
        ) {
            node["back_edges"] = json!([lo, hi]);
        }
        let result = &sum["result"];
        if let (Some(before), Some(after)) = (
            result["before_reduction"].as_array(),
            result["sum_inputs"].as_array(),
        ) {
            let removed: Vec<_> = before
                .iter()
                .filter(|id| !after.contains(id))
                .filter_map(rva)
                .take(8)
                .collect();
            if !removed.is_empty() {
                node["eliminated_terms"] = json!(removed);
            }
        }
        let relative = &sum["linked"]["image_relative"];
        if let (Some(n), Some(offset)) = (
            relative["required_zero_low_bits"].as_u64(),
            relative["offset"].as_u64(),
        ) {
            node["image_relative"] = json!({
                "required_zero_low_bits":n,
                "expression":format!("u64(entry.imagebase + {offset:#x})")
            });
        }
        for case in sum["influence"].as_array().into_iter().flatten() {
            let proof = &case["proof"];
            let skip = &proof["skip"];
            if case["zero_low_image_bits"] == 0 && skip["kind"] == "masked_equality" {
                let text = format!(
                    "({} & {}) == {}",
                    skip["input"].as_str()?,
                    skip["mask"].as_str()?,
                    skip["value"].as_str()?
                );
                if text.len() <= 96 {
                    node["skip_if"] = json!(text);
                }
            }
            if node["image_relative"].is_object()
                && case["zero_low_image_bits"] == relative["required_zero_low_bits"]
                && proof["back_edges"].is_array()
            {
                let guarded = &mut node["image_relative"];
                guarded["back_edges"] = proof["back_edges"].clone();
                if let Some([read]) = proof["reads"].as_array().map(Vec::as_slice)
                    && read["trip_count"].is_string()
                    && read["ssa"] == sum["linked"]["masked_delta"]["input_ssa"]
                {
                    guarded["read_trip_mask"] = read["trip_count"].clone();
                }
            }
        }
        for read in sum["reads"].as_array()?.iter().take(4) {
            if let Some(header) = rva(&read["address_sum"]) {
                let site = rva(&read["site"])?;
                reads[&site] = json!({"address_sum":header,"entry_rsp_offset":read["entry_rsp_offset"],
                    "bytes":read["bytes"],"value":"unknown"});
                if node["reads"].is_null() {
                    node["reads"] = json!([]);
                }
                node["reads"].as_array_mut()?.push(json!(site));
            }
        }
        if !node.as_object()?.is_empty() {
            links[rva(&sum["header"])?] = node;
        }
    }
    let mut out =
        json!({"links":links,"reads":reads,"stops":stops,"more_sums":sums.len().saturating_sub(8)});
    if let Some(boundaries) = report["consumers"]["boundaries"].as_array() {
        let uses: Vec<_> = boundaries
            .iter()
            .filter_map(|b| {
                let h = rva(&b["exact_sum"])?;
                links.get(&h)?;
                let mut row = json!({"site": rva(&b["site"])?, "kind":b["kind"],"equals":h});
                if let Some(site) = rva(&b["last_writer"]["site"]) {
                    row["last_writer"] = json!({"site":site,
                        "zero_low_image_bits":b["last_writer"]["zero_low_image_bits"]});
                    if let Some((cut, live)) =
                        state_ids(states, &b["site"], &b["last_writer"]["zero_low_image_bits"])
                    {
                        row["last_writer"]["excluded_states"] = json!(cut);
                        row["last_writer"]["remaining_states"] = json!(live);
                    }
                }
                Some(row)
            })
            .take(4)
            .collect();
        if !uses.is_empty() {
            out["consumers"] = json!(uses);
        }
    }
    Some(out)
}

pub(super) fn iteration_summary(cross: &Json) -> Option<Json> {
    let report = &cross["iterations"];
    let visits = report["visits"].as_array()?;
    let evolutions = report["evolution"]["loops"].as_array()?;
    if visits.is_empty() && evolutions.is_empty() {
        return None;
    }
    let mut examples = Vec::new();
    let mut sums = 0;
    let mut carry_adds = Vec::new();
    for v in visits {
        if v["words"]
            .as_array()?
            .iter()
            .any(|w| w["carry_add"] == true)
        {
            carry_adds.push(addr(v["header"].as_u64()? as u32));
        }
        for word in v["words"].as_array()? {
            if word["sum_check"] != "proved" {
                continue;
            }
            sums += 1;
            if examples.len() < 2 {
                examples.push(json!({"header":addr(v["header"].as_u64()? as u32),
                    "exit_value":word["exit_value"],"max_steps":v["shift_bound"],
                    "entry_rsp_offset":word["entry_rsp_offset"],"exit_when":v["exit_when"],
                    "word":word["versions"][0],"returned_by_rax_at":word["returned_by_rax_at"]}));
            }
        }
    }
    let total = |key: &str| {
        visits
            .iter()
            .filter_map(|v| v["simplification"][key].as_u64())
            .sum::<u64>()
    };
    let mut summary = json!({"zero_exit_loops":visits.len(),
        "slice_ops":total("slice_ops"),"reduced_ops":total("reduced_ops"),
        "verified_stack_mirrors":visits.iter().filter(|v| v["words"].as_array().is_some_and(|ws|
            ws.iter().any(|w| w["is_mirror"]==true && w["entry_rsp_offset"].is_number()))).count(),
        "low_bit_cleared":visits.iter().filter(|v| v["low_zero_bits"].as_u64().is_some_and(|n| n>0)).count(),
        "proved_bounds":visits.iter().filter(|v| v["shift_bound"].is_number()).count(),
        "carry_add_headers":&carry_adds[..carry_adds.len().min(8)],
        "more_carry_adds":carry_adds.len().saturating_sub(8),
        "proved_sums":sums,"examples":examples,"limited":report["limited"],"skipped":report["skipped"],
        "source":"investigation.json#/cross_block/iterations"});
    if let Some(links) = compact_composition(&report["composition"], &cross["visit_states"]) {
        summary["composition"] = links;
    }
    if !evolutions.is_empty() {
        summary["evolution"]=json!(evolutions.iter().take(4).map(|row|json!({
            "header":row["header"], "count_rule":row["count_rule"], "back_edges":row["back_edges"]["expression"],
            "changing_values":row["state"].as_array().map(Vec::len),
            "return_rax":row["return_rax"]["expression"],
            "branch_site":row["branch"]["site"], "selected_edge":row["branch"]["selected_edge"]
        })).collect::<Vec<_>>());
    }
    Some(summary)
}

pub(super) fn compact(report: &Json) -> Json {
    let mut short = json!({});
    let shared = &report["feedback"];
    let equal = shared["equal_exit_words"].as_object();
    let excluded = shared["new_unreachable_edges"].as_array();
    if equal.is_some_and(|m| !m.is_empty()) || excluded.is_some_and(|v| !v.is_empty()) {
        let pairs = equal
            .into_iter()
            .flat_map(|m| m.iter())
            .take(4)
            .filter_map(|(a, b)| Some([addr(a.parse().ok()?), addr(b.as_u64()? as u32)]))
            .collect::<Vec<_>>();
        short["feedback"] = json!({
            "equal_exit_words":pairs,
            "new_constants":shared["new_constants"],
            "excluded_edges":excluded.map(Vec::len),
            "converged":shared["converged"],
            "source":"investigation.json#/cross_block/feedback"
        });
    }
    if let Some(loops) = report["iterations"]["evolution"]["loops"].as_array() {
        let mut count = 0;
        let mut unresolved = 0;
        let mut branches = BTreeMap::new();
        for region in loops {
            let Some(joined) = region.get("reconvergence") else {
                continue;
            };
            count += joined["joins"].as_array().unwrap().len();
            unresolved += joined["unresolved_loads"].as_array().unwrap().len();
            for o in joined["outcomes"].as_array().unwrap() {
                let when = &o["when"]["known"];
                if let Some(edge) = o["selected_edge"].as_u64()
                    && !(when["known"] == 1 && when["value"] == 0)
                {
                    branches.insert(addr(o["site"].as_u64().unwrap() as u32), edge);
                }
            }
        }
        if count != 0 {
            // Only the visit graph combines all returns and suppresses
            // the result on a stop or an exploration limit.
            short["reconvergence"] = json!({
                "joins":count,
                "unresolved_loads":unresolved,
                "selected_edges_if_reached":branches.iter().take(4).collect::<BTreeMap<_,_>>(),
                "more_branches":branches.len().saturating_sub(4),
                "return_rax":report["visit_states"]["return_rax"],
                "source":"investigation.json#/cross_block/iterations/evolution/loops"
            });
        }
    }
    let selected = report["selected"].as_object().unwrap();
    if let Some((site, trace)) = report["word_traces"].as_object().unwrap().iter().next()
        && let Some(end) = trace["chain"].as_array().unwrap().last()
        && trace["stop"] == "expression"
    {
        short["word_trace"] = json!({"site":site,"remaining_ssa":trace["remaining_ssa"],
            "rva":end["rva"],"instruction":end["instruction"]});
    }
    if let Some(bits) = report["known_bits"]
        .as_object()
        .filter(|b| !b.is_empty() && b.len() <= 3)
    {
        short["known_bits"] = json!(bits);
    }
    if !selected.is_empty() {
        let values: BTreeMap<_, _> = selected
            .iter()
            .take(3)
            .map(|(k, v)| (k, &v["form"]))
            .collect();
        short["selected"] = json!(values);
        short["more_selected"] = json!(selected.len().saturating_sub(3));
    }
    let sites = report["indirect"].as_array().unwrap();
    if let Some(s) = sites.first() {
        let copies: BTreeMap<_, _> = s["register_copies"]
            .as_object()
            .unwrap()
            .iter()
            .map(|(k, v)| (k, &v["form"]))
            .collect();
        let mut first = json!({"site":s["site"],"instruction":s["instruction"],
            "target_verified":false,"register_copies":copies});
        if let Some(slot) = s.get("slot") {
            let stores = slot["possible_store_sites"].as_array().unwrap();
            first["possible_store_sites"] = json!(stores.iter().take(8).collect::<Vec<_>>());
            first["more_stores"] = json!(stores.len().saturating_sub(8));
            first["all_bytes_accounted_for"] = slot["all_bytes_accounted_for"].clone();
            let reads = slot["writer_dependencies"]
                .as_object()
                .unwrap()
                .values()
                .flat_map(|w| w["open_reads"].as_array().unwrap())
                .filter_map(|r| r["rva"].as_str())
                .collect::<BTreeSet<_>>();
            if !reads.is_empty() {
                first["possible_read_dependencies"] =
                    json!(reads.iter().take(4).collect::<Vec<_>>());
                first["more_reads"] = json!(reads.len().saturating_sub(4));
            }
        }
        if let Some(accesses) = s["continuation_direct_accesses"].as_array() {
            first["first_direct_access"] = json!(accesses.first());
        }
        short["indirect"] = first;
        short["more_indirect"] = json!(sites.len() - 1);
    }
    let flags = report["flag_copies"].as_array().unwrap();
    if !flags.is_empty() {
        short["flag_copies"] = json!(
            flags
                .iter()
                .take(4)
                .map(|f| json!({"site":f["site"],"from":f["from"],"to":f["to"]}))
                .collect::<Vec<_>>()
        );
        short["more_flag_copies"] = json!(flags.len().saturating_sub(4));
    }
    if report["limited"] == true {
        short["limited"] = json!(true);
    }
    short
}
