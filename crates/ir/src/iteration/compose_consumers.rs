//! Uses of proved loop exit words on the same first-entry paths as
//! composition. Memory operands are version queries, never target reads.
use super::*;
use crate::ir::{
    TargetExpr,
    flow::path::{
        ProofLimit,
        bdd::{FALSE, TRUE},
    },
};

#[derive(Serialize)]
pub(super) struct Bounds {
    pub min: u8,
    pub max: u8,
    linked: bool,
    work: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) limit: Option<ProofLimit>,
}

impl Bounds {
    // Once x is zero the proved update is the identity on both words.
    // Thus a proof at depth n also covers paths that exited earlier.
    pub(super) fn prove(
        sum: &Sum,
        slots: &mut Vec<(Type, Bits)>,
        budget: &mut usize,
    ) -> Option<Self> {
        let equation = sum.equation()?;
        let [x, y] = equation.operands;
        let rows = equation.rows;
        if *budget <= rows.len() {
            return None;
        }
        let mut circuit = equation.circuit(slots);
        if slots[x.0 as usize].0 != Type::I64 || slots[y.0 as usize].0 != Type::I64 {
            return None;
        }
        let mut bounds = Self {
            min: 0,
            max: 64,
            linked: equation.linked,
            work: 0,
            limit: None,
        };
        let start = MAX_WORK - (*budget - rows.len()).min(120_000);
        circuit.mgr.work = start;
        let mut proof = || -> Checked<()> {
            let x = circuit.word(x, slots)?;
            let y = circuit.word(y, slots)?;
            let m = &mut circuit.mgr;
            // A carry reaching bit i after n >= 1 steps was generated at
            // i-n, then propagated by the original XOR at each higher
            // position. Two different distances cannot reach i: a bit
            // cannot both generate and propagate. Consequently earlier
            // carries XORed into y cannot alter the test for a later one.
            let mut longest = u8::from(x.iter().any(|&b| b != FALSE));
            bounds.min = u8::from(x.contains(&TRUE));
            // Bit i can contribute at most 64-i trips, including the
            // initial test that passes. Stop when no higher generator
            // can beat a chain we have already retained.
            for i in 0..63 {
                bounds.max = longest.max(64 - i as u8);
                if bounds.max == longest {
                    break;
                }
                let mut live = m.and(x[i], y[i])?;
                if live == FALSE {
                    continue;
                }
                let mut length = 2;
                if live == TRUE {
                    bounds.min = bounds.min.max(length);
                }
                for j in i + 1..63 {
                    let propagate = m.xor(x[j], y[j])?;
                    live = m.and(live, propagate)?;
                    if live == FALSE {
                        break;
                    }
                    length += 1;
                    if live == TRUE {
                        bounds.min = bounds.min.max(length);
                    }
                }
                longest = longest.max(length);
            }
            bounds.max = longest;
            Ok(())
        };
        bounds.limit = proof().err();
        bounds.work = rows.len() + circuit.mgr.work - start;
        *budget -= bounds.work;
        Some(bounds)
    }
}

pub(super) fn references(model: &Model<'_>, id: Value, earlier: &BTreeMap<Value, u32>) -> Vec<u32> {
    model
        .leaves(id)
        .iter()
        .filter_map(|v| earlier.get(v).copied())
        .collect()
}

#[derive(Default, Serialize)]
pub(super) struct Report {
    words: BTreeMap<u32, UsesOfWord>,
    boundaries: Vec<BoundaryUse>,
    stops: BTreeMap<u32, &'static str>,
    limited: bool,
}

#[derive(Default, Serialize)]
struct UsesOfWord {
    // SSA ID to RVA. Replay of a shared prefix must not count twice.
    direct_loads: BTreeMap<Value, u32>,
    narrow_loads: BTreeMap<Value, NarrowLoad>,
    copied_loads: BTreeMap<Value, u32>,
    copied_stores: BTreeMap<Value, u32>,
    load_addresses: BTreeMap<Value, u32>,
    uses: Vec<Use>,
}

#[derive(Serialize)]
struct NarrowLoad {
    site: u32,
    byte_offset: usize,
    bytes: usize,
}

#[derive(Serialize)]
struct Use {
    header: u32,
    operand: &'static str,
    relation: &'static str,
}

pub(super) struct Uses {
    words: BTreeMap<u32, UsesOfWord>,
    lanes: BTreeMap<usize, (u32, usize)>,
}

impl Uses {
    pub(super) fn new(exits: &Exits<'_>) -> Self {
        let mut lanes = BTreeMap::new();
        for (&h, state) in exits {
            for (i, &version) in state.word.versions.iter().enumerate() {
                lanes.insert(version, (h, i));
            }
        }
        Self {
            words: BTreeMap::new(),
            lanes,
        }
    }

    pub(super) fn narrow(
        &mut self,
        d: &Definition,
        bytes: &[ByteDef],
        earlier: &BTreeMap<Value, u32>,
        exits: &Exits<'_>,
    ) {
        let Some(ByteDef::Phi { version }) = bytes.first() else {
            return;
        };
        let Some(&(h, start)) = self.lanes.get(version) else {
            return;
        };
        let word = exits[&h].word;
        if earlier.get(&word.load) == Some(&h) && bytes.iter().enumerate().all(|(i, b)| {
            matches!(b, ByteDef::Phi { version } if word.versions.get(start+i)==Some(version))
        }) {
            self.words.entry(h).or_default().narrow_loads.insert(d.value, NarrowLoad {
                site: d.rva, byte_offset: start, bytes: bytes.len(),
            });
        }
    }

    pub(super) fn load(&mut self, h: u32, d: &Definition, bytes: &[ByteDef], exits: &Exits<'_>) {
        let word = self.words.entry(h).or_default();
        if same_word(bytes, exits[&h].word) {
            word.direct_loads.insert(d.value, d.rva);
        } else {
            word.copied_loads.insert(d.value, d.rva);
        }
    }

    pub(super) fn address(&mut self, h: u32, d: &Definition) {
        self.words
            .entry(h)
            .or_default()
            .load_addresses
            .insert(d.value, d.rva);
    }

    pub(super) fn store(&mut self, h: u32, d: &Definition) {
        self.words
            .entry(h)
            .or_default()
            .copied_stores
            .insert(d.value, d.rva);
    }

    fn inputs(&mut self, sum: &Sum) {
        self.words.entry(sum.header).or_default();
        for (name, arg) in [
            ("register", &sum.register),
            ("memory", &sum.memory),
            ("result", &sum.result),
        ] {
            for &h in arg
                .before_reduction
                .iter()
                .chain(&arg.sum_inputs)
                .collect::<BTreeSet<_>>()
            {
                let relation = if arg.exact_sum == Some(h) {
                    "equal"
                } else if arg.sum_inputs.contains(&h) {
                    "referenced"
                } else {
                    "eliminated"
                };
                self.words.entry(h).or_default().uses.push(Use {
                    header: sum.header,
                    operand: name,
                    relation,
                });
            }
        }
    }
}

pub(super) fn same_word(bytes: &[ByteDef], word: &Word) -> bool {
    bytes.len() == 8
        && word.versions.len() == 8
        && bytes
            .iter()
            .zip(&word.versions)
            .all(|(byte, &version)| *byte == ByteDef::Phi { version })
}

#[derive(Serialize)]
struct BoundaryUse {
    site: u32,
    kind: &'static str,
    path: Vec<usize>,
    exact_sum: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    exact_slot: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    last_writer: Option<LastWriter>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    projected_bytes: Vec<ByteDef>,
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<Term>,
    sum_inputs: Vec<u32>,
    before_reduction: Vec<u32>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    expressions: Vec<Expression>,
    omitted_expressions: usize,
}

#[derive(Serialize)]
struct LastWriter {
    zero_low_image_bits: u8,
    store: Value,
    site: u32,
}

impl Report {
    pub(super) fn transfer_word(&self, site: u32) -> Option<u32> {
        let mut uses = self
            .boundaries
            .iter()
            .filter(|b| b.site == site && b.kind != "return_rax");
        let first = uses.next()?;
        if uses.next().is_some() {
            return None;
        }
        first.exact_sum
    }

    pub(super) fn full_loads(&self, header: u32) -> impl Iterator<Item = Value> + '_ {
        self.words.get(&header).into_iter().flat_map(|word| {
            word.direct_loads
                .keys()
                .chain(word.copied_loads.keys())
                .copied()
        })
    }

    pub(super) fn record_writers(&mut self, exits: &Exits<'_>, sums: &[Sum]) {
        for use_site in &mut self.boundaries {
            let Some(header) = use_site.exact_sum else {
                continue;
            };
            let Some(sum) = sums.iter().find(|s| s.header == header) else {
                continue;
            };
            let state = &exits[&header];
            // An equal value in a different slot is insufficient. Require
            // the actual exit versions and the very same first-entry path.
            if !same_word(&use_site.projected_bytes, state.word)
                || !use_site.path.starts_with(&sum.path)
                || use_site.path.get(sum.path.len()) != Some(&state.visit.exit_edge)
            {
                continue;
            }
            use_site.exact_slot = Some(header);
            use_site.last_writer = sum
                .influence
                .iter()
                .filter_map(|case| case.proof.as_ref()?.runs_if_zero_low_image_bits)
                .chain(sum.back_edges.as_ref().filter(|b| b.min != 0).map(|_| 0))
                .min()
                .map(|zero_low_image_bits| LastWriter {
                    zero_low_image_bits,
                    store: state.word.store,
                    site: state.word.store_rva,
                });
        }
    }
}

enum Sink {
    Slot,
    Register(Value),
    Return(Value),
}

fn boundary(
    ix: &Index<'_>,
    exits: &Exits<'_>,
    at: u32,
    sink: Sink,
    slots: &mut Vec<(Type, Bits)>,
    uses: &mut Uses,
    budget: &mut usize,
) -> Result<BoundaryUse, &'static str> {
    let path = path(ix, at, exits)?;
    let site = ix.f.blocks[&at].exit_rva;
    slots.truncate(ix.f.value_count());
    let mut model = Model::new(slots);
    let trace = replay(ix, exits, &path, Some(at), &mut model, uses, budget)
        .ok_or("incomplete_projection")?;
    let mut out = BoundaryUse {
        site,
        kind: match sink {
            Sink::Slot => "indirect_memory_operand",
            Sink::Register(_) => "indirect_register_operand",
            Sink::Return(_) => "return_rax",
        },
        path,
        exact_sum: None,
        last_writer: None,
        projected_bytes: Vec::new(),
        exact_slot: None,
        value: None,
        sum_inputs: Vec::new(),
        before_reduction: Vec::new(),
        expressions: Vec::new(),
        omitted_expressions: 0,
    };
    match sink {
        Sink::Slot => {
            let bytes = ix
                .memory
                .target_slots
                .get(&site)
                .ok_or("no_memory_versions")?;
            out.projected_bytes = project(ix, exits, &out.path, bytes.clone(), budget)
                .ok_or("incomplete_slot_projection")?;
            // A matching displacement alone is insufficient. Require
            // all eight ordered versions, or one intact copy store.
            out.exact_sum = trace
                .earlier
                .values()
                .copied()
                .find(|h| same_word(&out.projected_bytes, exits[h].word))
                .or_else(|| {
                    let store = writer(&out.projected_bytes)?;
                    (out.projected_bytes.len() == 8 && ix.defs.definition(store)?.ty == Type::I64)
                        .then(|| trace.earlier.get(&model.resolve(store)).copied())
                        .flatten()
                });
            out.sum_inputs.extend(out.exact_sum);
            out.before_reduction.clone_from(&out.sum_inputs);
        }
        Sink::Return(id) | Sink::Register(id) => {
            model.link_views();
            let root = model.resolve(id);
            out.before_reduction = references(&model, root, &trace.earlier);
            let (stats, _) = model.simplify(&[root], (*budget).min(MAX_WORK));
            charge(budget, stats.work).ok_or("work_limit")?;
            if stats.budget_cut {
                return Err("incomplete_reduction");
            }
            let term = model.term(root, ix);
            out.exact_sum = trace.earlier.get(&term.ssa).copied();
            out.sum_inputs = references(&model, root, &trace.earlier);
            (out.expressions, out.omitted_expressions) = model.expressions(&[root], ix);
            out.value = Some(term);
        }
    }
    Ok(out)
}

pub(super) fn analyze(
    ix: &Index<'_>,
    exits: &Exits<'_>,
    sums: &[Sum],
    slots: &mut Vec<(Type, Bits)>,
    mut uses: Uses,
    budget: &mut usize,
) -> Report {
    let mut report = Report::default();
    for s in sums {
        uses.inputs(s);
    }
    for (&at, block) in &ix.f.blocks {
        let sink = match &block.exit {
            Exit::Return { outputs } if outputs.contains_key(&Location::Rax) => {
                Sink::Return(outputs[&Location::Rax])
            }
            Exit::UnknownTarget { site } => match site.frontier.target {
                TargetExpr::Register { value } => Sink::Register(value),
                TargetExpr::Memory { .. } | TargetExpr::ImportTarget { .. } => Sink::Slot,
                _ => continue,
            },
            _ => continue,
        };
        if *budget < 256 || report.stops.len() + report.boundaries.len() >= 32 {
            report.limited = true;
            break;
        }
        match boundary(ix, exits, at, sink, slots, &mut uses, budget) {
            Ok(row) => report.boundaries.push(row),
            Err(reason) => {
                report.stops.insert(block.exit_rva, reason);
            }
        }
    }
    report.limited |= *budget == 0;
    report.words = uses.words;
    report
}
