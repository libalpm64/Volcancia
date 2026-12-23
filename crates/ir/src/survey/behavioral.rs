//! Explain observable outputs in the frame that proved them. The caller
//! window establishes a use, never that the use determines the final result.
use super::*;
use flow::{calls::AccessKind, copies::Origin};
use outputs::{Expr, Form};

#[derive(Default, Serialize)]
struct Writes {
    below_entry_rsp: usize,
    reaches_entry_rsp_or_higher: usize,
    unlocated: usize,
    examples: Vec<Json>,
}

impl Writes {
    fn record(&mut self, offset: Option<i64>, bytes: u8, example: impl FnOnce() -> Json) {
        match offset.and_then(|x| x.checked_add(i64::from(bytes))) {
            Some(end) if end <= 0 => {
                self.below_entry_rsp += 1;
                return;
            }
            Some(_) => self.reaches_entry_rsp_or_higher += 1,
            None => self.unlocated += 1,
        }
        // Include writes straddling the entry stack pointer. An unknown
        // address can still alias stack storage, in either direction.
        if self.examples.len() < 8 {
            let mut e = example();
            e["bytes"] = json!(bytes);
            e["entry_rsp_offset"] = json!(offset);
            self.examples.push(e);
        }
    }
}

// Collect possible effects once per lifted definition or call access.
// Keep the same frame for offsets even in expanded direct callees.
pub(super) fn effects(ix: &Index<'_>) -> Json {
    let mut writes = Writes::default();
    let mut atomics = BTreeSet::new();
    let mut fences = BTreeSet::new();
    let mut opaque_calls = BTreeSet::new();
    for (&at, block) in &ix.f.blocks {
        for d in &block.definitions {
            if let Op::Store { .. } = d.op {
                writes.record(ix.ev.slots.get(&d.value).copied(), d.ty.bits() / 8, || {
                    json!({"site":d.rva,"instruction":ix.instructions.get(&d.rva),
                        "requires_stack_restoration":ix.ev.conditional.contains(&d.value)})
                });
            }
            match d.op {
                atomic_access!() => {
                    atomics.insert(d.rva);
                }
                Op::LFence => {
                    fences.insert(d.rva);
                }
                _ => {}
            }
        }
        match &block.exit {
            Exit::UnknownTarget { site } if site.frontier.transfer.is_call() => {
                opaque_calls.insert(block.exit_rva);
            }
            Exit::Call { .. } => {
                let Some(call) = ix.control.calls.get(&at).filter(|s| s.summarized()) else {
                    opaque_calls.insert(block.exit_rva);
                    continue;
                };
                for (i, a) in call.accesses.iter().enumerate() {
                    use AccessKind::*;
                    if matches!(a.kind, Write | AtomicWrite | PushReturn) {
                        writes.record(
                            ix.ev.call_slots.get(&(at, i)).copied(),
                            a.bytes,
                            || json!({"site":a.site,"via":call.site,"kind":a.kind}),
                        );
                    }
                    match a.kind {
                        AtomicRead | AtomicWrite => {
                            atomics.insert(a.site);
                        }
                        Fence => {
                            fences.insert(a.site);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    json!({"writes":writes, "atomics":atomics, "fences":fences, "opaque_calls":opaque_calls})
}

fn common(returns: &[outputs::Return], loc: Location) -> Option<&Form> {
    let (first, rest) = returns.split_first()?;
    let f = first.outputs.get(&loc)?;
    rest.iter()
        .all(|r| r.outputs.get(&loc) == Some(f))
        .then_some(f)
}

fn preserved(loc: Location, f: &Form) -> bool {
    matches!(f.expr, Expr::Source(Origin::Entry {location}, 0) if location == loc && f.ty == loc.ty())
}

// Identical descriptions of memory reads do not identify dynamic values.
// Accept only pure addresses in the same frame or the same proved exit sum.
fn base_offset(f: &Form) -> Option<(Location, u64)> {
    if f.ty != Type::I64 {
        return None;
    }
    match &f.expr {
        Expr::Sum(_, affine) => *affine,
        Expr::Source(Origin::Entry { location }, 0) => Some((*location, 0)),
        Expr::Apply {
            op: Op::Binary { kind, .. },
            args,
            ..
        } => {
            let [a, b] = args.as_slice() else { return None };
            let (source, delta) = match (kind, &a.expr, &b.expr) {
                (Binary::Add, _, Expr::Constant(n)) => (a, *n),
                (Binary::Add, Expr::Constant(n), _) => (b, *n),
                (Binary::Sub, _, Expr::Constant(n)) => (a, n.wrapping_neg()),
                _ => return None,
            };
            let (base, offset) = base_offset(source)?;
            Some((base, offset.wrapping_add(delta)))
        }
        _ => None,
    }
}

fn memory_test(
    guard: &Form,
    set: bool,
    returns: &[outputs::Return],
    adjacent: bool,
) -> Option<(Json, String, String)> {
    let Expr::Apply {
        op: Op::Binary {
            kind: Binary::Eq, ..
        },
        args,
        ..
    } = &guard.expr
    else {
        return None;
    };
    let [a, b] = args.as_slice() else { return None };
    let (read, n) = match (&a.expr, &b.expr) {
        (_, Expr::Constant(n)) => (a, n),
        (Expr::Constant(n), _) => (b, n),
        _ => return None,
    };
    let Expr::Apply {
        op: Op::Load { .. },
        args,
        site,
        ..
    } = &read.expr
    else {
        return None;
    };
    let [address] = args.as_slice() else {
        return None;
    };
    let base = base_offset(address);
    let mut regs = Vec::new();
    if address.stable(true) {
        for reg in Location::GPRS {
            if reg != Location::Rsp
                && common(returns, reg)
                    .is_some_and(|v| v == address || (base.is_some() && base == base_offset(v)))
            {
                regs.push(reg);
            }
        }
    }
    let relation = if set { "==" } else { "!=" };
    let bits = read.ty.bits();
    let mut test = json!({"site":site,"bits":bits,"address":address.text,"relation":relation,
        "constant":n,"address_returned_in":regs,"next_call_inputs":if adjacent {&regs[..]} else {&[]}});
    let mut line = format!("reads {bits} bits from {} at {site:#x}", address.text);
    if adjacent
        && let Some((reg, delta)) = base
        && regs.contains(&reg)
    {
        test["recurrence"] = json!({"register":reg,"stride_bytes":delta as i64,"width":64});
        let step = delta as i64;
        let unit = if step.unsigned_abs() == 1 {
            "byte"
        } else {
            "bytes"
        };
        line.push_str(&format!(
            ", returns this address in {reg} (step {step:+} {unit} on repeat, modulo 2^64)"
        ));
    } else if let Some(reg) = regs.first() {
        line.push_str(&format!(", address returned in {reg}"));
    }
    let condition = match (set, *n) {
        (false, 0) => "the read value is nonzero".to_owned(),
        (true, 0) => "the read value is zero".to_owned(),
        _ => format!("the read value {relation} {n:#x}"),
    };
    Some((test, line, condition))
}

fn entry(row: &Row, index: usize, text: &mut String) -> Json {
    let mut view = json!({"entry":row.entry, "evidence":format!("#/entries/{index}")});
    let Some(s) = row.summary.as_ref() else {
        view["error"] = json!(row.error);
        writeln!(
            text,
            "  {:#x}  {}",
            row.entry,
            row.error.as_deref().unwrap_or("no lift")
        )
        .unwrap();
        return view;
    };
    let mut copies = Vec::new();
    let mut outputs = BTreeMap::new();
    let mut open = Vec::new();
    let mut varying = Vec::new();
    let mut after = Vec::new();
    let mut details = Vec::new();
    if s.returns.is_empty() {
        details.push("no modeled RET".to_string());
    } else {
        for loc in Location::GPRS
            .into_iter()
            .chain(Location::FLAGS)
            .filter(|l| *l != Location::Rsp)
        {
            match common(&s.returns, loc) {
                None => varying.push(loc),
                Some(f) if preserved(loc, f) => copies.push(loc),
                Some(f) if f.status == "open" => open.push(loc),
                Some(f) => {
                    if f.status == "post_call" {
                        after.push(loc);
                    } else {
                        details.push(format!("{loc} = {}", f.text));
                    }
                    outputs.insert(loc, f);
                }
            }
        }
        if copies.len() == Location::GPRS.len() - 1 + Location::FLAGS.len() {
            details.push("preserves every surveyed GPR and flag".into());
        }
        for (label, group) in [
            ("depends on calls", &after),
            ("open", &open),
            ("varies or missing", &varying),
        ] {
            if !group.is_empty() {
                details.push(format!(
                    "{label} {}",
                    group
                        .iter()
                        .map(Location::to_string)
                        .collect::<Vec<_>>()
                        .join(",")
                ));
            }
        }
    }
    let w = &s.effects["writes"];
    let mut unresolved = s.limits.clone();
    if s.partial {
        unresolved.push("partial lift");
    }
    if !s.findings.is_empty() {
        unresolved.push("instruction findings");
    }
    if !s.frontiers.is_empty() {
        unresolved.push("control frontiers");
    }
    if row.unvisited_bytes != 0 {
        unresolved.push("unvisited bytes");
    }
    if s.effects["opaque_calls"]
        .as_array()
        .is_some_and(|v| !v.is_empty())
    {
        unresolved.push("opaque calls");
    }
    let writes = if w["unlocated"] != 0 {
        unresolved.push("unlocated writes");
        "unlocated"
    } else if w["reaches_entry_rsp_or_higher"] != 0 {
        "reaches_entry_rsp_or_higher"
    } else if w["below_entry_rsp"] != 0 {
        "below_entry_rsp"
    } else {
        "none_modeled"
    };
    if let Some(example) = w["examples"].as_array().and_then(|v| v.first())
        && let Some(site) = example["site"].as_u64()
    {
        details.push(format!(
            "may write at {site:#x} {}",
            example["instruction"].as_str().unwrap_or("through call")
        ));
    } else if writes == "below_entry_rsp" {
        details.push("modeled writes below entry RSP".into());
    }
    for kind in ["atomics", "fences"] {
        if s.effects[kind].as_array().is_some_and(|v| !v.is_empty()) {
            details.push(kind.into());
        }
    }
    if !unresolved.is_empty() {
        details.push(unresolved.join(", "));
    }
    writeln!(text, "  {:#x}  {}", row.entry, details.join(" | ")).unwrap();
    view["return_sites"] = json!(s.returns.iter().map(|r| r.site).collect::<Vec<_>>());
    view["preserved"] = json!(copies);
    view["outputs"] = json!(outputs);
    view["open"] = json!(open);
    view["varying"] = json!(varying);
    view["writes"] = json!(writes);
    view["unresolved"] = json!(unresolved);
    view
}

fn dependencies(f: &Form, calls: &mut BTreeSet<u32>, slots: &mut BTreeSet<u32>) {
    match &f.expr {
        Expr::Apply { args, .. } => {
            for arg in args {
                dependencies(arg, calls, slots);
            }
        }
        Expr::Source(Origin::AfterCall { site, .. }, _) => {
            calls.insert(*site);
        }
        Expr::StackRead { site, .. } => {
            slots.insert(*site);
        }
        _ => {}
    }
}

fn event(
    rows: &BTreeMap<u32, Row>,
    u: &Json,
    index: usize,
    decision: Option<&Json>,
    text: &mut String,
) -> Option<Json> {
    let number = |x: &Json| u32::try_from(x.as_u64()?).ok();
    let caller = number(&u["caller"])?;
    let site = number(&u["site"])?;
    let read = &u["read"];
    let at = number(&read["at"])?;
    let loc = read["location"].as_str()?.parse::<Location>().ok()?;
    let callee = number(&u["callee"]);
    let summary = callee
        .and_then(|k| rows.get(&k))
        .and_then(|r| r.summary.as_ref());
    let f = summary.and_then(|s| common(&s.returns, loc));
    let kind = match (decision, read["role"].as_str()?) {
        (Some(d), _) if d["repeats_call"] == true => "repeat",
        (Some(_), _) => "branch",
        (_, "transfer_target" | "transfer_address") => "transfer",
        _ if f.is_some_and(|v| {
            !preserved(loc, v)
                && (!matches!(v.status, "post_call" | "open")
                    || matches!(
                        u["propagation"]["value_status"].as_str(),
                        Some("constant" | "expression")
                    ))
        }) =>
        {
            "output"
        }
        _ => return None,
    };
    let status = match f {
        Some(v) => v.status,
        None => u["status"].as_str().unwrap_or("open"),
    };
    let mut record = json!({"kind":kind,"caller":caller,"site":site,"callee":callee,
        "read_at":at,"location":loc,"mask":read["mask"],"role":read["role"],
        "status":status,"form":f.map(|v|&v.text),"evidence":format!("#/uses/{index}")});
    let mut details = Vec::new();
    if let Some(d) = decision {
        let taken = d["taken_if"].as_str()?;
        let fall = number(&d["fallthrough"])?;
        let target = d["target"].as_i64()?;
        record["taken_if"] = json!(taken);
        record["target"] = json!(target);
        record["fallthrough"] = json!(fall);
        let action = if kind == "repeat" {
            "repeat call at"
        } else {
            "branch to"
        };
        let adjacent = kind == "repeat"
            && rows
                .get(&caller)?
                .calls
                .iter()
                .any(|c| c.site == site && c.continuation == at);
        let condition = if let (Some(guard), Some(s)) = (f, summary)
            && let Some((test, line, condition)) = memory_test(
                guard,
                read["branch"]["taken_if_set"].as_bool()?,
                &s.returns,
                adjacent,
            ) {
            record["memory_test"] = test;
            details.push(line);
            condition
        } else {
            if f.is_some_and(|v| preserved(loc, v)) {
                details.push(format!("preserves {loc}"));
            }
            taken.to_owned()
        };
        details.push(format!(
            "{at:#x} {action} {target:#x} if {condition}, else {fall:#x}"
        ));
    } else {
        let instruction = read["instruction"].as_str()?;
        let value = f.map_or("?", |v| &v.text);
        let mask = read["mask"].as_u64()?;
        let part = if mask == loc.ty().mask() {
            String::new()
        } else {
            format!(" (mask {mask:#x})")
        };
        details.push(format!(
            "returns {loc} = {value}, {at:#x} {instruction} reads {loc}{part}"
        ));
        if kind == "transfer" {
            record["target_verified"] = json!(false);
            details.push("target unverified".into());
        }
    }
    if let (Some(form), Some(s)) = (f, summary) {
        let mut calls = BTreeSet::new();
        let mut slots = BTreeSet::new();
        dependencies(form, &mut calls, &mut slots);
        if !calls.is_empty() {
            record["depends_on_calls"] = json!(calls);
        }
        for site in slots {
            let Some(slot) = s.stack_reads.get(&site) else {
                continue;
            };
            record["stack_reads"][site.to_string()] = slot.clone();
            if slot["all_lanes_from_entry"] != true {
                let writers = slot["possible_writer_sites"]
                    .as_array()?
                    .iter()
                    .filter_map(Json::as_str)
                    .take(4)
                    .collect::<Vec<_>>();
                if !writers.is_empty() {
                    details.push(format!("possible writes {}", writers.join(", ")));
                }
                if slot["all_lanes_have_writers"] != true {
                    details.push("incomplete writer evidence".into());
                }
            }
        }
        if s.partial {
            details.push("partial callee".into());
        }
    }
    let p = &u["propagation"];
    if let (Some(form), Some(status)) = (p["form"].as_str(), p["status"].as_str()) {
        record["propagation"] = json!({"form":form,"status":status});
        if status != "open" {
            details.push(format!("in caller frame {loc} = {form} [{status}]"));
        }
    }
    let target = callee.map(addr).unwrap_or_else(|| "unknown".to_owned());
    writeln!(
        text,
        "  {site:#x} call {target}  {}  [{status}]  #/uses/{index}",
        details.join(" | ")
    )
    .unwrap();
    Some(record)
}

pub(super) fn summarize(
    rows: &BTreeMap<u32, Row>,
    uses: &[Json],
    decisions: &[Json],
) -> (Json, String) {
    let mut text = String::from("Behavior at selected calls\n");
    let by_site = decisions
        .iter()
        .map(|d| ((d["caller"].as_u64(), d["site"].as_u64()), d))
        .collect::<BTreeMap<_, _>>();
    let events = uses
        .iter()
        .enumerate()
        .filter_map(|(index, u)| {
            let decision = by_site
                .get(&(u["caller"].as_u64(), u["site"].as_u64()))
                .copied()
                .filter(|d| d["branch"] == u["read"]["at"] && u["read"]["branch"].is_object());
            event(rows, u, index, decision, &mut text)
        })
        .collect::<Vec<_>>();
    text.push_str("\nEntry behavior across modeled returns\n");
    text.push_str("Possible effects include closed call summaries. Open transfers may have additional effects.\n");
    let entries = rows
        .values()
        .enumerate()
        .map(|(i, r)| entry(r, i, &mut text))
        .collect::<Vec<_>>();
    (
        json!({"scope":"Static. Outputs agree at all modeled returns of an entry, assuming normal calls and successful accesses. Events select single-flag branches, transfer operands and non-preserved closed results. Forms are in the direct callee frame. Read masks apply only at the caller. Effects are the union of modeled sites including closed call summaries, with up to eight write examples outside proven below-stack storage. Conditional offsets assume stack restoration. Open transfers can have additional effects. No claim of reachability, termination or a runtime target.",
        "events":events,"entries":entries}),
        text,
    )
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/survey_behavioral.rs"]
mod tests;
