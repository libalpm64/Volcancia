//! Root-frame carry diagnostics. Follow one bit of verified SSA, without
//! running the function or assuming that every saved byte is a Boolean.
use super::optimize::memory_flow::Evidence;
use super::{Binary, Definition, FlagFlow, FlagOrigin, Function, Location, Op, Type, Value};
use crate::{
    cfg::Graph,
    x64::{Decoded, Operand},
};
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, HashMap};

struct Index<'a> {
    defs: HashMap<Value, &'a Definition>,
    params: HashMap<Value, (u32, Type)>,
    ins: BTreeMap<u32, &'a Decoded>,
    flags: &'a FlagFlow,
    ev: &'a Evidence,
}

// A disjunction of bit origins. Empty means zero. Unsupported operations
// and unavailable producers become explicit terms and never disappear as 0.
type Terms = Vec<Json>;
fn one() -> Terms {
    vec![json!({"kind":"one","form":"1"})]
}
fn open(reason: &str) -> Terms {
    vec![json!({"kind":"open","form":reason})]
}
fn union(mut a: Terms, b: Terms) -> Terms {
    if a.first().is_some_and(|t| t["kind"] == "one") {
        return a;
    }
    if b.first().is_some_and(|t| t["kind"] == "one") {
        return b;
    }
    for term in b {
        if !a.contains(&term) {
            a.push(term)
        }
    }
    a
}
fn label(terms: &Terms) -> &'static str {
    if terms.iter().any(|t| t["kind"] == "open") {
        return "unresolved";
    }
    match terms.as_slice() {
        [] => "constant",
        [t] => match t["kind"].as_str() {
            Some("one") => "constant",
            Some("snapshot") if t["flag"] == "CF" => "saved_cf",
            Some("snapshot") => "other_flag",
            Some("condition") if t["condition"] == "setb" => "stored_cf",
            Some("condition") => "stored_condition",
            _ => "unresolved",
        },
        _ => "combined",
    }
}
fn form(terms: &Terms) -> String {
    if terms.is_empty() {
        return "0".into();
    }
    terms
        .iter()
        .map(|t| t["form"].as_str().unwrap())
        .collect::<Vec<_>>()
        .join(" | ")
}
fn bump(m: &mut BTreeMap<String, usize>, k: &str) {
    *m.entry(k.into()).or_default() += 1
}

impl Index<'_> {
    fn width(&self, v: Value) -> Option<u8> {
        self.defs
            .get(&v)
            .map(|d| d.ty.bits())
            .or_else(|| self.params.get(&v).map(|p| p.1.bits()))
    }

    fn reaching(&self, v: Value) -> Value {
        match self.flags.origins.get(&v) {
            Some(&FlagOrigin::Definition(source)) => source,
            _ => v,
        }
    }

    fn producer(&self, input: Value) -> Json {
        let v = self.reaching(input);
        if let Some(d) = self.defs.get(&v) {
            let i = self.ins[&d.rva];
            let kind = match d.op {
                Op::Undefined => "undefined",
                Op::Constant { bits: 0 } => "clear",
                Op::Constant { .. } => "set",
                Op::Select { .. } => "count_dependent",
                _ => "definition",
            };
            json!({"rva":d.rva,"instruction":i.to_string(),"op":i.mnemonic,"kind":kind,"ssa":v})
        } else {
            json!({"kind":"block_input","block":self.params.get(&v).map(|p|p.0),"ssa":v,"origin":self.flags.origins.get(&v)})
        }
    }

    // Bounded constant arithmetic for lane indices emitted by the lifter.
    fn constant(&self, v: Value, depth: u8) -> Option<u64> {
        if depth == 0 {
            return None;
        }
        let d = self.defs.get(&v)?;
        match d.op {
            Op::Constant { bits } => Some(bits),
            Op::Binary { kind, lhs, rhs } => {
                let (a, b) = (
                    self.constant(lhs, depth - 1)?,
                    self.constant(rhs, depth - 1)?,
                );
                Some(match kind {
                    Binary::And => a & b,
                    Binary::Sub => a.wrapping_sub(b) & d.ty.mask(),
                    _ => return None,
                })
            }
            _ => None,
        }
    }

    fn bit(&self, v: Value, bit: u8, depth: u8, proof: &mut Proof) -> Terms {
        if depth > 96 || proof.work >= 2048 {
            return open("projection limit");
        }
        proof.work += 1;
        let v = self.reaching(v);
        let Some(d) = self.defs.get(&v) else {
            return open("block input");
        };
        if bit >= d.ty.bits() {
            return open("invalid bit width");
        }
        let name = self.ins[&d.rva].mnemonic;
        if name == "lahf"
            && d.ty == Type::I16
            && matches!(d.op, Op::Insert { offset: 7, .. })
            && bit < 8
        {
            let Some(&(loc, _)) = super::lift::STATUS_BYTE
                .iter()
                .find(|&&(_, offset)| offset == bit)
            else {
                return if bit == 1 { one() } else { vec![] };
            };
            let flag = loc.to_string().to_ascii_uppercase();
            return vec![json!({"kind":"snapshot","flag":flag,"rva":d.rva,
                "producer":self.flags.read(d.rva, loc).map(|id|self.producer(id)),
                "form":format!("{flag} at LAHF {:#x}",d.rva)})];
        }
        let next = depth + 1;
        let go = |v, b, p: &mut Proof| self.bit(v, b, next, p);
        match d.op {
            Op::Constant { bits } => {
                if bits >> bit & 1 != 0 {
                    one()
                } else {
                    vec![]
                }
            }
            Op::Extract { source, offset } => go(source, offset + bit, proof),
            Op::Insert { base, part, offset } => {
                let Some(width) = self.width(part) else {
                    return open("unavailable part width");
                };
                if bit >= offset && bit - offset < width {
                    go(part, bit - offset, proof)
                } else {
                    go(base, bit, proof)
                }
            }
            Op::Extend { source, signed } => {
                let Some(w) = self.width(source) else {
                    return open("unavailable source width");
                };
                if bit < w {
                    go(source, bit, proof)
                } else if signed {
                    go(source, w - 1, proof)
                } else {
                    vec![]
                }
            }
            binary_op!(Binary::Or, lhs, rhs) => union(go(lhs, bit, proof), go(rhs, bit, proof)),
            binary_op!(Binary::And, lhs, rhs) => {
                let Some((k, x)) = self
                    .constant(rhs, 6)
                    .map(|n| (n, lhs))
                    .or_else(|| self.constant(lhs, 6).map(|n| (n, rhs)))
                else {
                    return open("variable mask");
                };
                if k >> bit & 1 == 0 {
                    vec![]
                } else {
                    go(x, bit, proof)
                }
            }
            binary_op!(kind @ (Binary::LShr | Binary::Shl), lhs, rhs) => {
                let Some(n) = self.constant(rhs, 6) else {
                    return open("variable position");
                };
                if n >= u64::from(d.ty.bits()) {
                    return vec![];
                }
                let index = if kind == Binary::Shl {
                    bit.checked_sub(n as u8)
                } else {
                    Some(bit + n as u8)
                };
                if let Some(k) = index.filter(|&k| k < d.ty.bits()) {
                    go(lhs, k, proof)
                } else {
                    vec![]
                }
            }
            Op::FlagPreserve {
                input,
                prior,
                saved,
                mask,
                rotate,
                ..
            } if bit == 0 => {
                let lane = rotate % 8;
                let high = if let Some(p) = prior {
                    go(p, lane, proof)
                } else if mask >> lane & 1 == 1 {
                    go(input, lane, proof)
                } else {
                    vec![]
                };
                union(high, go(saved, lane, proof))
            }
            Op::Load { .. } => {
                let writer = self
                    .ev
                    .bytes
                    .get(&v)
                    .and_then(|lanes| lanes[usize::from(bit / 8)])
                    .and_then(|(store, _)| self.defs.get(&store));
                let op = writer.map(|w| self.ins[&w.rva].mnemonic);
                let slot = self.ev.slots.get(&v);
                let mut load = json!({"load_rva":d.rva,"bit":bit,"entry_rsp_offset":slot,
                    "conditional_frame":self.ev.conditional.contains(&v),"store_rva":writer.map(|w|w.rva),"store_op":op});
                if let Some(w) = writer
                    && let Some(cc) = op.filter(|op| op.starts_with("set"))
                    && w.ty == Type::I8
                {
                    load["effect"] = json!(if bit.is_multiple_of(8) {
                        "predicate"
                    } else {
                        "zero above bit 0"
                    });
                    proof.loads.push(load);
                    if !bit.is_multiple_of(8) {
                        return vec![];
                    }
                    return vec![
                        json!({"kind":"condition","condition":cc,"store_rva":w.rva,"load_rva":d.rva,
                        "producer":self.flags.read(w.rva, Location::Cf).map(|id|self.producer(id)),
                        "form":format!("{} at {:#x}",cc.to_ascii_uppercase(),w.rva)}),
                    ];
                }
                load["effect"] = json!("unproven byte");
                load["reason"] = json!(if writer.is_none() {
                    "No unique writer survives the alias and call checks for this byte."
                } else {
                    "Writer is not a proven SETcc byte. Its high bits may contribute."
                });
                proof.loads.push(load);
                vec![
                    json!({"kind":"open","load_rva":d.rva,"bit":bit,"form":format!("load {:#x} bit {bit}",d.rva)}),
                ]
            }
            _ => open("unmodeled bit source"),
        }
    }
}

#[derive(Default)]
struct Proof {
    work: usize,
    loads: Vec<Json>,
}

fn role(i: &Decoded) -> Option<&'static str> {
    Some(match i.mnemonic {
        "adc" | "adcx" => "add_with_carry",
        "cmc" => "complement",
        "sbb" if matches!(i.operands.as_slice(),[a @ Operand::Register{..},b] if a==b) => {
            "borrow_mask"
        }
        "sbb" => "subtract_with_borrow",
        "rcl" | "rcr" => "through_carry",
        "lahf" => "snapshot",
        "setb" | "setae" | "seta" | "setbe" => "materialize",
        "cmovb" | "cmovae" | "cmova" | "cmovbe" => "select",
        "jb" | "jae" | "ja" | "jbe" => "branch",
        _ => return None,
    })
}

pub(super) fn report(
    g: &Graph,
    f: &Function,
    flags: &FlagFlow,
    ev: &Evidence,
    incoming: &super::flow::incoming::Facts,
) -> Json {
    let index = Index {
        defs: f
            .blocks
            .values()
            .flat_map(|b| b.definitions.iter().map(|d| (d.value, d)))
            .collect(),
        params: f
            .blocks
            .iter()
            .flat_map(|(&at, b)| b.params.iter().map(move |(&loc, &v)| (v, (at, loc.ty()))))
            .collect(),
        ins: g.instructions().map(|i| (i.rva, &i.instruction)).collect(),
        flags,
        ev,
    };
    let mut consumers = Vec::new();
    let mut users = BTreeMap::<u32, Vec<u32>>::new();
    let mut roles = BTreeMap::new();
    let mut mnemonics = BTreeMap::new();
    let mut restored_users = BTreeMap::new();
    let mut variable_rotations = 0usize;
    let mut providers = BTreeMap::new();
    let mut kinds = BTreeMap::new();
    let mut temporary = Vec::new();
    let mut restores = Vec::new();
    let mut packed = 0;
    for (&at, effect) in &flags.sites {
        let Some(&input) = effect.reads.get(&Location::Cf) else {
            continue;
        };
        let i = index.ins[&at];
        let Some(role) = role(i) else { continue };
        let producer = index.producer(input);
        bump(&mut roles, role);
        bump(&mut mnemonics, i.mnemonic);
        if producer["op"] == "sahf" {
            bump(&mut restored_users, i.mnemonic);
        }
        bump(
            &mut providers,
            producer["op"].as_str().unwrap_or("block_input"),
        );
        users.entry(index.reaching(input).0).or_default().push(at);
        if producer["op"] == "bt" {
            let mut proof = Proof::default();
            let terms = index.bit(input, 0, 0, &mut proof);
            temporary.push(json!({"consumer":at,"instruction":i.to_string(),"producer":producer,"form":form(&terms),"terms":terms}));
        }
        let mut row = json!({"rva":at,"instruction":i.to_string(),"op":i.mnemonic,"role":role,"producer":producer});
        row["known_input"] = json!(incoming.get(input).1.concrete(Type::I1));
        if role == "through_carry" {
            let width = match i.operands[0] {
                Operand::Register { bits, .. } | Operand::Memory { bits, .. } => u64::from(bits),
                _ => unreachable!("verified rotate destination"),
            };
            let raw = match i.operands[1] {
                Operand::Immediate { raw, .. } => Some(raw),
                Operand::Constant { value } => Some(u64::from(value)),
                _ => None,
            };
            variable_rotations += usize::from(raw.is_none());
            let masked = raw.map(|n| n & if width == 64 { 63 } else { 31 });
            row["rotation"] = json!({"bits":width,"raw":raw,"masked":masked,"positions":masked.map(|n|n%(width+1))});
        }
        consumers.push(row);
    }
    for (&block, b) in &f.blocks {
        for d in &b.definitions {
            if d.ty != Type::I1 || index.ins[&d.rva].mnemonic != "sahf" {
                continue;
            }
            let Op::Extract { source, offset: 0 } = d.op else {
                continue;
            };
            let is_packed = index
                .defs
                .get(&source)
                .is_some_and(|n| matches!(n.op, Op::FlagPreserve { .. }));
            packed += usize::from(is_packed);
            let mut proof = Proof::default();
            let terms = index.bit(d.value, 0, 0, &mut proof);
            let kind = label(&terms);
            bump(&mut kinds, kind);
            let sites = users.get(&d.value.0).cloned().unwrap_or_default();
            restores.push(json!({"rva":d.rva,"ssa":d.value,"block":block,
                "known_cf":incoming.get(d.value).1.concrete(Type::I1),
                "packed":is_packed,"kind":kind,"form":form(&terms),"terms":terms,"loads":proof.loads,"consumers":sites}));
        }
    }
    let count = |m: &str| index.ins.values().filter(|i| i.mnemonic == m).count();
    let forced_zero = restores
        .iter()
        .filter(|r| r["kind"] == "stored_cf" && r["terms"][0]["producer"]["kind"] == "clear")
        .count();
    let af_tests = temporary
        .iter()
        .filter(|t| {
            t["terms"]
                .as_array()
                .is_some_and(|s| s.len() == 1 && s[0]["flag"] == "AF")
        })
        .count();
    let fixed = |value: u64| restores.iter().filter(|r| r["known_cf"] == value).count();
    let summary = json!({"instructions":index.ins.len(),"roles":roles,"direct_producers":providers,
        "fixed_restores":{"zero":fixed(0),"one":fixed(1),"unknown":restores.len()-fixed(0)-fixed(1)},
        "reads":consumers.len(),"lahf":count("lahf"),"sahf":count("sahf"),"projected":restores.len(),
        "packed":packed,"carry_sources":kinds,"bt_reads":temporary.len(),"af_via_bt":af_tests,
        "stored_cf_known_zero":forced_zero,"operations":mnemonics,"sahf_users":restored_users,
        "rotates_using_cl":variable_rotations});
    json!({"schema":"volcanica.carry.x64.v1","summary":summary,"consumers":consumers,
        "restores":restores,"bit_tests":temporary,
        "scope":"Static root-frame SSA. Direct reads include LAHF snapshots and through-carry operations. A count or predicate may suppress an effect. Tracing follows unique producers and unchanged flags across summarized calls. Conflicting inputs, opaque calls and newly computed callee flags end the trace. Projected CF sources describe bit flow only."})
}
