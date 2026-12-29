//! Static characterization of root-frame SSA.

use super::*;
use crate::cfg::Analyzer;
use anyhow::Result;
use serde_json::{Value as Json, json};
use std::collections::{BTreeSet, HashMap};
pub const SCHEMA: &str = "volcanica.characterization.x64.v1";

use optimize::memory_flow::{self, Evidence};

#[derive(Serialize)]
struct Symbol {
    form: String,
    confidence: &'static str,
}
#[derive(Default, Serialize)]
struct Slot {
    offset: i64,
    bytes: u8,
    reads: usize,
    writes: usize,
    forwarded_reads: usize,
    subrange_reads: usize,
    abi_conditional_accesses: usize,
    first_rva: u32,
    // Each origin carries its own evidence site. A reused slot need not have
    // a single meaning for the lifetime of the function.
    stores: BTreeMap<String, u32>,
    loads: BTreeMap<String, u32>,
}

struct Symbols<'a> {
    defs: HashMap<Value, &'a Definition>,
    entry: HashMap<Value, Location>,
    params: HashMap<Value, (u32, Location)>,
    ev: Evidence,
}

impl<'a> Symbols<'a> {
    fn new(f: &'a Function) -> Self {
        let at = f.range.begin_rva;
        let loop_entry = f
            .blocks
            .values()
            .any(|b| b.exit.edges(None).any(|t| t.rva == at));
        let mut entry = HashMap::new();
        if !loop_entry {
            entry.extend(f.blocks[&at].params.iter().map(|(&l, &v)| (v, l)));
        }
        let defs = f
            .blocks
            .values()
            .flat_map(|b| &b.definitions)
            .map(|d| (d.value, d))
            .collect();
        Self {
            defs,
            entry,
            params: f
                .blocks
                .iter()
                .flat_map(|(&rva, b)| b.params.iter().map(move |(&loc, &v)| (v, (rva, loc))))
                .collect(),
            ev: memory_flow::evidence(f),
        }
    }
    fn symbol(&self, id: Value, limit: usize) -> Symbol {
        let mut exact = true;
        let mut budget = limit;
        let form = self.render(id, &mut budget, &mut exact);
        Symbol {
            form,
            confidence: if exact { "symbolic" } else { "partial" },
        }
    }
    fn render(&self, id: Value, left: &mut usize, exact: &mut bool) -> String {
        if *left == 0 {
            *exact = false;
            return id.to_string();
        }
        *left -= 1;
        if let Some(loc) = self.entry.get(&id) {
            return format!("entry.{loc}");
        }
        if let Some(arg) = self.ev.arguments.get(&id) {
            return format!("arg{arg}:{}", self.defs[&id].ty.bits());
        }
        if self.ev.conditional.contains(&id) {
            *exact = false;
        }
        if let Some(&(source, offset)) = self.ev.slices.get(&id) {
            return format!(
                "bits{}({},{offset})",
                self.defs[&id].ty.bits(),
                self.render(source, left, exact)
            );
        }
        if let Some(&source) = self.ev.sources.get(&id) {
            return self.render(source, left, exact);
        }
        if let Some((rva, loc)) = self.params.get(&id) {
            *exact = false;
            return format!("param({rva:#x},{loc})");
        }
        let Some(d) = self.defs.get(&id) else {
            *exact = false;
            return id.to_string();
        };
        let w = d.ty.bits();
        let mut sym = |v| self.render(v, left, exact);
        match d.op {
            Op::Constant { bits } => format!("{bits:#x}"),
            Op::Undefined => {
                *exact = false;
                "undefined".into()
            }
            Op::Store { source, .. } => sym(source),
            Op::Load { address, .. } => {
                *exact = false;
                if let Some(off) = self.ev.slots.get(&id) {
                    format!(
                        "load{w}(entry.rsp{}{:#x})@{:#x}",
                        if *off < 0 { "-" } else { "+" },
                        off.unsigned_abs(),
                        d.rva
                    )
                } else {
                    format!(
                        "load{w}({})@{:#x}",
                        self.render(address, left, exact),
                        d.rva
                    )
                }
            }
            Op::Binary { kind, lhs, rhs } => format!("{kind:?}{w}({},{})", sym(lhs), sym(rhs)),
            Op::Extract { source, offset } => format!("bits{w}({},{offset})", sym(source)),
            Op::Extend { source, signed } => {
                format!("{}ext{w}({})", if signed { "s" } else { "z" }, sym(source))
            }
            Op::Insert { base, part, offset } => {
                format!("insert{w}({},{},{offset})", sym(base), sym(part))
            }
            Op::Select { condition, yes, no } => {
                format!("select({},{},{})", sym(condition), sym(yes), sym(no))
            }
            Op::Count { kind, source } => format!("{kind:?}{w}({})", sym(source)),
            Op::ByteSwap { source } => format!("bswap{w}({})", sym(source)),
            Op::KnownPrefix { source } => format!("known_prefix({})", sym(source)),
            Op::Not { source } => format!("not{w}({})", sym(source)),
            Op::FlagBundle {
                kind,
                lhs,
                rhs,
                first,
                result,
                ..
            } => format!(
                "flags.{kind:?}({},{},{},{})",
                sym(lhs),
                sym(rhs),
                sym(first),
                sym(result)
            ),
            Op::Parity { source } => format!("parity({})", sym(source)),
            Op::FlagPreserve {
                input,
                prior,
                saved,
                overflow,
                mask,
                rotate,
                ..
            } => {
                let flags = if let Some(mixed) = prior {
                    sym(mixed)
                } else {
                    format!("({}&{mask:#x})", sym(input))
                };
                format!(
                    "flags(ror8({flags}|{},{rotate}),of={})",
                    sym(saved),
                    sym(overflow)
                )
            }
            Op::Divide {
                signed,
                remainder,
                high,
                low,
                divisor,
            } => {
                *exact = false;
                format!(
                    "{}{}{w}({},{},{})",
                    if signed { "i" } else { "u" },
                    if remainder { "rem" } else { "div" },
                    self.render(high, left, exact),
                    self.render(low, left, exact),
                    self.render(divisor, left, exact)
                )
            }
            Op::MaskedBytes { .. }
            | Op::SimdLane { .. }
            | Op::ScalarFloat { .. }
            | Op::ScanString { .. }
            | Op::ScanLast { .. }
            | Op::RepeatString { .. }
            | Op::Prefetch { .. }
            | Op::SystemBarrier { .. }
            | Op::ProcessorRead { .. }
            | Op::WriteCr8 { .. }
            | Op::WriteMxcsr { .. }
            | Op::ProcessorWrite { .. }
            | Op::PortIo { .. }
            | Op::ProcessorQuery { .. }
            | Op::LFence => {
                *exact = false;
                id.to_string()
            }
        }
    }
    fn slots(&self) -> Vec<Slot> {
        let mut slots = BTreeMap::new();
        for (&v, &offset) in &self.ev.slots {
            let d = self.defs[&v];
            let bytes = d.ty.bits() / 8;
            let s = slots.entry((offset, bytes)).or_insert_with(|| Slot {
                offset,
                bytes,
                first_rva: d.rva,
                ..Slot::default()
            });
            s.first_rva = s.first_rva.min(d.rva);
            s.abi_conditional_accesses += usize::from(self.ev.conditional.contains(&v));
            s.subrange_reads += usize::from(self.ev.slices.contains_key(&v));
            let (origins, form) = match d.op {
                Op::Store { source, .. } => {
                    s.writes += 1;
                    (&mut s.stores, self.symbol(source, 14).form)
                }
                Op::Load { .. } => {
                    s.reads += 1;
                    s.forwarded_reads += usize::from(self.ev.sources.contains_key(&v));
                    let form = if self.ev.sources.contains_key(&v)
                        || self.ev.arguments.contains_key(&v)
                        || self.ev.slices.contains_key(&v)
                    {
                        self.symbol(v, 15).form
                    } else {
                        "unresolved".into()
                    };
                    (&mut s.loads, form)
                }
                _ => unreachable!(),
            };
            let site = origins.entry(form).or_insert(d.rva);
            *site = (*site).min(d.rva);
        }
        slots.into_values().collect()
    }
    fn evidence_sites(&self, g: &crate::cfg::Graph) -> (BTreeSet<u32>, BTreeSet<u32>) {
        // Require a def-use edge between source instructions. Ignore flag
        // bookkeeping and address generation synthesized inside a single lift.
        let ops: HashMap<_, _> = g
            .instructions()
            .map(|i| (i.rva, i.instruction.mnemonic))
            .collect();
        let mut mba = BTreeSet::new();
        let mut pop = BTreeSet::new();
        for d in self.defs.values().filter(|d| d.ty != Type::I1) {
            let Some(&m) = ops.get(&d.rva) else { continue };
            let mut op = d.op;
            op.operands(|mut_id| {
                let mut id = *mut_id;
                for _ in 0..5 {
                    let Some(src) = self.defs.get(&id) else { break };
                    if let Some(&n) = ops.get(&src.rva)
                        && src.rva != d.rva
                    {
                        let arith = |s: &str| matches!(s, "add" | "sub" | "imul" | "mul" | "neg");
                        let boolean = |s: &str| matches!(s, "and" | "or" | "xor" | "not");
                        let mix = |s: &str| {
                            arith(s) || boolean(s) || matches!(s, "bswap" | "ror" | "rol")
                        };
                        if (arith(m) && boolean(n)) || (arith(n) && boolean(m)) {
                            mba.insert(d.rva);
                        }
                        if m == "popcnt" && mix(n) {
                            pop.insert(d.rva);
                        }
                        if n == "popcnt" && mix(m) {
                            pop.insert(src.rva);
                        }
                    }
                    match src.op {
                        Op::Extract { source, offset: 0 } | Op::Extend { source, .. } => {
                            id = source
                        }
                        _ => break,
                    }
                }
            });
        }
        (mba, pop)
    }
}

fn exits(
    f: &Function,
    syms: &Symbols<'_>,
    path: &mut Vec<u32>,
    frontiers: &mut Vec<Json>,
    returns: &mut Vec<Json>,
) {
    for b in f.blocks.values() {
        match &b.exit {
            Exit::Return { outputs } if path.is_empty() => {
                if let Some(&v) = outputs.get(&Location::Rax) {
                    returns.push(json!({"rva":b.exit_rva,"rax":syms.symbol(v,48)}));
                }
            }
            Exit::UnknownTarget { site } => {
                let mut inputs = BTreeMap::new();
                for loc in [
                    Location::Rax,
                    Location::Rcx,
                    Location::Rdx,
                    Location::R8,
                    Location::R9,
                    Location::Rsp,
                ] {
                    if let Some(&v) = site.inputs.get(&loc) {
                        inputs.insert(loc, syms.symbol(v, 18));
                    }
                }
                for fr in std::iter::once(&site.frontier).chain(site.otherwise.iter()) {
                    let operand = match &fr.target {
                        TargetExpr::Rva { rva } => Some(Symbol {
                            form: format!("rva({rva:#x})"),
                            confidence: "symbolic",
                        }),
                        TargetExpr::Absolute { address } => Some(Symbol {
                            form: format!("absolute({address:#x})"),
                            confidence: "symbolic",
                        }),
                        other => other.operand().map(|&v| syms.symbol(v, 40)),
                    };
                    frontiers.push(
                        json!({"call_sites":path,"frame_rva":f.range.begin_rva,"frontier":fr,
                        "operand":operand,"when":site.condition.map(|v|syms.symbol(v,24)),
                        "false_arm":!std::ptr::eq(fr,&site.frontier),"inputs":inputs}),
                    );
                }
            }
            Exit::Call { site } if site.callee.is_partial() => {
                path.push(b.exit_rva);
                exits(
                    &site.callee,
                    &Symbols::new(&site.callee),
                    path,
                    frontiers,
                    returns,
                );
                path.pop();
            }
            _ => {}
        }
    }
}

pub fn characterize(a: &Analyzer<'_>, entry: u32) -> Result<Json> {
    let g = lift::graph_for_lift(a, entry)?;
    let f = lift::analysis_root(a, &g);
    describe(&g, f.as_ref())
}

pub(super) fn describe(
    g: &crate::cfg::Graph,
    lifted: Result<&Function, &anyhow::Error>,
) -> Result<Json> {
    let entry = g.range.begin_rva;
    let gadgets = flag_gadgets(g);
    let mut counts = BTreeMap::new();
    for item in g.instructions() {
        let m = item.instruction.mnemonic;
        let key = if m.starts_with("cmov") { "cmov" } else { m };
        if matches!(key, "cmov" | "popcnt" | "bswap" | "lahf" | "sahf" | "imul") {
            *counts.entry(key).or_insert(0usize) += 1;
        }
    }
    let mut classes = Vec::new();
    if !gadgets.is_empty() {
        classes.push("flag-preserve");
    }
    let mut row = json!({"entry_rva":entry,"instructions":g.instructions().count(),"counts":counts,
        "gadgets":gadgets,"classes":classes,"status":"unlifted"});
    let f = match lifted {
        Ok(f) => f,
        Err(e) => {
            row["reason"] = json!(format!("{e:#}"));
            return Ok(row);
        }
    };
    row["status"] = json!(if f.is_partial() {
        "partial"
    } else {
        "complete"
    });
    row["pressure"] = json!(f.register_pressure()?.summary);
    row["findings"] = json!(f.finding_counts());
    let (folded, summary) = f.optimize_rewrites(g)?;
    let original = Symbols::new(f);
    let slots = original.slots();
    let (mba, pop) = original.evidence_sites(g);
    if !mba.is_empty() {
        classes.push("MBA");
    }
    if !pop.is_empty() {
        classes.push("popcnt-mixer");
    }
    if !summary.select_pairs.is_empty() {
        classes.push("cmov-flattening");
    }
    if slots.iter().filter(|s| s.writes > 0).count() >= 16 {
        classes.push("spill-heavy");
    }
    row["classes"] = json!(classes);
    row["mba_sites"] = json!(mba);
    row["popcnt_mixer_sites"] = json!(pop);
    row["slots"] = json!(slots);
    let mut frontiers = Vec::new();
    let mut returns = Vec::new();
    let symbols = Symbols::new(&folded);
    exits(
        &folded,
        &symbols,
        &mut Vec::new(),
        &mut frontiers,
        &mut returns,
    );
    let pair_sites: BTreeSet<_> = summary.select_pairs.iter().map(|p| p[1]).collect();
    let recovered: Vec<_> = folded
        .blocks
        .values()
        .flat_map(|b| &b.definitions)
        .filter(|d| pair_sites.contains(&d.rva) && matches!(d.op, Op::Select { .. }))
        .map(|d| json!({"site_rva":d.rva,"value":d.value,"expression":symbols.symbol(d.value,32)}))
        .collect();
    row["recovered_selects"] = Json::Array(recovered);
    row["frontiers"] = Json::Array(frontiers);
    row["folded_returns"] = Json::Array(returns);
    row["rewrites"] = json!(summary);
    row["flag_transitions"] = json!({
        "input":["cf","pf","af","zf","sf","of"],
        "output":["cf","pf","af","zf","sf","of"],
        "lifted":f.blocks.values().flat_map(|b|&b.definitions).filter(|d|matches!(d.op,Op::FlagPreserve{..})).count(),
        "live":folded.blocks.values().flat_map(|b|&b.definitions).filter(|d|matches!(d.op,Op::FlagPreserve{..})).count()
    });
    Ok(row)
}
