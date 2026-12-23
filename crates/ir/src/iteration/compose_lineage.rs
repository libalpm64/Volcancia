//! Relate the *last dynamic write* to the value at a loop exit.
//! Each complete carry loop either skips (the old bytes survive), or
//! updates the same eight bytes and leaves its proved sum in memory.
//! Form a partition using the actual first-test predicates. Only the
//! value under the corresponding guard is attributed to a writer.
use super::*;
use crate::ir::flow::path::{
    ProofLimit,
    bdd::{Bit, FALSE, Manager, TRUE},
};

const MAX_ROWS: usize = 256;
const MAX_CHAIN: usize = 32;

#[derive(Default, Serialize)]
pub(super) struct Report {
    words: BTreeMap<u32, Projection>,
    stops: BTreeMap<u32, &'static str>,
    work: usize,
}

#[derive(Serialize)]
struct Projection {
    expression: String,
    value_inputs: BTreeMap<String, String>,
    first_test: String,
    test_inputs: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    same_test_as: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    same_value_as: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    partition: Option<Vec<Arm>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    partition_stop: Option<&'static str>,
}

#[derive(Serialize)]
struct Arm {
    store: Value,
    site: u32,
    // None is the seed store before the first loop.
    ran: Option<u32>,
    skipped: Vec<u32>,
    excluded: bool,
    selection_inputs: BTreeMap<String, String>,
    value_if_last: String,
}

struct WordProof {
    ran: Bit,
    old: word::Word,
    result: word::Word,
    expression: String,
    seed: String,
    test: String,
}

// Local row IDs, including synthetic ones, are reused by different
// projections. Share only immutable entry inputs and the very same
// non-repeating load. Never equate inputs by name or address.
#[derive(Default)]
struct Shared {
    logic: Circuit,
    slots: Vec<(Type, Bits)>,
    inputs: BTreeMap<Value, Value>,
    names: BTreeMap<u32, String>,
    proved: BTreeMap<u32, WordProof>,
    aliases: BTreeMap<Value, Value>,
    literals: BTreeMap<Value, u64>,
}

fn reason(limit: ProofLimit) -> &'static str {
    match limit {
        ProofLimit::Work => "work",
        ProofLimit::Nodes => "nodes",
        ProofLimit::Expressions => "expressions",
        ProofLimit::Depth => "depth",
    }
}

fn any(m: &mut Manager, v: &[Bit]) -> Checked<Bit> {
    v.iter().try_fold(FALSE, |p, &b| m.or(p, b))
}

impl Shared {
    fn masks(&mut self, bits: &[Bit]) -> Result<BTreeMap<String, String>, &'static str> {
        self.logic
            .mgr
            .input_bits(bits)
            .map_err(reason)?
            .into_iter()
            .map(|(v, mask)| {
                Ok((
                    self.names.get(&v).ok_or("unidentified_input")?.clone(),
                    format!("{mask:#x}"),
                ))
            })
            .collect()
    }

    fn import(
        &mut self,
        s: &Sum,
        leaves: &BTreeMap<Value, (Type, String)>,
    ) -> Result<WordProof, &'static str> {
        let eq = s.equation().ok_or("missing_equation")?;
        if eq.rows.len() > MAX_ROWS || s.simplification.budget_cut {
            return Err("incomplete_equation");
        }
        self.logic.mgr.charge(eq.rows.len()).map_err(reason)?;
        let mut ids = BTreeMap::new();
        for r in eq.rows {
            let mut id = Value(self.slots.len() as u32);
            if r.op.is_none() {
                let (ty, name) = leaves.get(&r.ssa).ok_or("local_input")?;
                if *ty != r.ty || r.input.as_ref() != Some(name) {
                    return Err("unverified_input");
                }
                let key = self.aliases.get(&r.ssa).copied().unwrap_or(r.ssa);
                let (_, label) = leaves.get(&key).ok_or("missing_parameter")?;
                id = *self.inputs.entry(key).or_insert(id);
                if let Some(&bits) = self.literals.get(&key) {
                    if id.0 as usize == self.slots.len() {
                        self.logic
                            .record(id, Expr::Operation(Op::Constant { bits }));
                    }
                } else {
                    self.names.insert(id.0, label.clone());
                }
            }
            if id.0 as usize == self.slots.len() {
                self.slots.push((r.ty, Bits::default()));
            }
            if ids.insert(r.ssa, id).is_some() {
                return Err("duplicate_row");
            }
        }
        for r in eq.rows {
            if let Some(mut op) = r.op {
                let mut complete = true;
                op.operands(|x| match ids.get(x) {
                    Some(&id) => *x = id,
                    None => complete = false,
                });
                if !complete {
                    return Err("missing_operand");
                }
                self.logic.record(ids[&r.ssa], Expr::Operation(op));
            }
        }
        let prior = self.logic.opaque;
        let mut get = |v| {
            self.logic
                .word(*ids.get(&v).ok_or("missing_root")?, &self.slots)
                .map_err(reason)
        };
        let start = get(eq.operands[0])?;
        let old = get(eq.operands[1])?;
        let result = get(eq.result)?;
        if self.logic.opaque != prior || [start.len(), old.len(), result.len()] != [64; 3] {
            return Err("opaque_term");
        }
        let ran = any(&mut self.logic.mgr, &start).map_err(reason)?;
        // A complete equation is required for each operand, even when the
        // result alone simplified down to one input.
        let expression = s
            .linked
            .as_ref()
            .filter(|_| eq.linked)
            .map_or(&s.result.value.expression, |l| l.form())
            .to_owned();
        Ok(WordProof {
            ran,
            old,
            result,
            expression,
            seed: s.memory.value.expression.clone(),
            test: format!(
                "{} != 0",
                s.linked
                    .as_ref()
                    .filter(|_| eq.linked)
                    .and_then(|l| l.test.as_ref())
                    .unwrap_or(&s.register.value.expression)
            ),
        })
    }

    fn partition<'a>(
        &mut self,
        ix: &Index<'_>,
        exits: &Exits<'_>,
        sums: &'a [Sum],
        mut sum: &'a Sum,
    ) -> Result<Vec<Arm>, &'static str> {
        let mut rows = Vec::new();
        let mut skipped = Vec::new();
        let mut remaining = TRUE;
        let mut covered = FALSE;
        let final_word = self.proved[&sum.header].result.clone();
        let mut reconstructed = [FALSE; 64];
        loop {
            if skipped.len() >= MAX_CHAIN {
                return Err("chain_limit");
            }
            let current = &self.proved[&sum.header];
            let state = &exits[&sum.header];
            let taken = self.logic.mgr.and(remaining, current.ran).map_err(reason)?;
            let after_skip = self
                .logic
                .mgr
                .and(remaining, current.ran ^ TRUE)
                .map_err(reason)?;
            let result = current.result.clone();
            let seed = current.old.clone();
            let expression = current.expression.clone();
            let initial = current.seed.clone();
            let m = &mut self.logic.mgr;
            if m.and(covered, taken).map_err(reason)? != FALSE {
                return Err("overlap");
            }
            covered = m.or(covered, taken).map_err(reason)?;
            for (dst, &bit) in reconstructed.iter_mut().zip(result.iter()) {
                *dst = m.ite(taken, bit, *dst).map_err(reason)?;
            }
            rows.push(Arm {
                store: state.word.store,
                site: state.word.store_rva,
                ran: Some(sum.header),
                skipped: skipped.clone(),
                excluded: taken == FALSE,
                selection_inputs: self.masks(&[taken])?,
                value_if_last: expression,
            });
            skipped.push(sum.header);
            remaining = after_skip;
            if let Some(store) = writer(&sum.initial_bytes) {
                let d = ix.defs.definition(store).ok_or("missing_store")?;
                if d.ty != Type::I64
                    || !matches!(
                        d.op,
                        Op::Store {
                            range: crate::ir::RangeTag::ProgramVisible,
                            ..
                        }
                    )
                    || sum.initial_bytes.len() != 8
                {
                    return Err("partial_or_atomic_seed");
                }
                let m = &mut self.logic.mgr;
                if m.and(covered, remaining).map_err(reason)? != FALSE
                    || m.or(covered, remaining).map_err(reason)? != TRUE
                {
                    return Err("incomplete_partition");
                }
                for ((&result, &partial), &old) in
                    final_word.iter().zip(reconstructed.iter()).zip(seed.iter())
                {
                    if m.ite(remaining, old, partial).map_err(reason)? != result {
                        return Err("unproved_reconstruction");
                    }
                }
                rows.push(Arm {
                    store,
                    site: d.rva,
                    ran: None,
                    skipped,
                    excluded: remaining == FALSE,
                    selection_inputs: self.masks(&[remaining])?,
                    value_if_last: initial,
                });
                return Ok(rows);
            }
            let prev = sums
                .iter()
                .find(|earlier| {
                    let state = &exits[&earlier.header];
                    earlier.path.len() < sum.path.len()
                        && sum.path.starts_with(&earlier.path)
                        && sum.path.get(earlier.path.len()) == Some(&state.visit.exit_edge)
                        && consumers::same_word(&sum.initial_bytes, state.word)
                })
                .ok_or("no_intact_prior_word")?;
            if self
                .proved
                .get(&prev.header)
                .is_none_or(|w| w.result != seed)
            {
                return Err("unverified_prior_equation");
            }
            sum = prev;
        }
    }
}

pub(super) fn analyze(
    ix: &Index<'_>,
    sums: &[Sum],
    exits: &Exits<'_>,
    origins: &stack::Origins,
) -> Report {
    let mut report = Report::default();
    if sums.is_empty() {
        return report;
    }
    let mut leaves = BTreeMap::new();
    if ix.graph.incoming[&ix.graph.entry].is_empty() {
        for (&loc, &v) in &ix.f.blocks[&ix.graph.entry].params {
            leaves.insert(v, (loc.ty(), format!("entry.{loc}")));
        }
    }
    let reads = sums
        .iter()
        .flat_map(|s| s.reads.iter().map(|r| r.ssa))
        .collect::<BTreeSet<_>>();
    for (&at, b) in &ix.f.blocks {
        if ix.graph.innermost(at).is_some() {
            continue;
        }
        for d in &b.definitions {
            if reads.contains(&d.value)
                && matches!(
                    d.op,
                    Op::Load {
                        range: crate::ir::RangeTag::ProgramVisible,
                        ..
                    }
                )
            {
                leaves.insert(d.value, (d.ty, format!("read@{:#x}", d.rva)));
            }
        }
    }
    // One printed read label must never denote two different SSA values.
    let mut sites = BTreeMap::new();
    for (_, name) in leaves.values() {
        *sites.entry(name.clone()).or_insert(0) += 1;
    }
    leaves.retain(|_, (_, name)| sites[name] == 1);
    let mut shared = Shared::default();
    shared.logic.mgr = Manager::high_first();
    let mut entry_words = BTreeMap::new();
    for (&v, &(ty, source)) in &origins.bindings {
        if !leaves.contains_key(&v) {
            continue;
        }
        match source {
            Source::Parameter { ssa, .. } => {
                shared.aliases.insert(v, ssa);
            }
            Source::Constant { bits } => {
                shared.literals.insert(v, bits);
            }
            Source::EntryStack { offset } => {
                shared
                    .aliases
                    .insert(v, *entry_words.entry((offset, ty.bits())).or_insert(v));
            }
        }
    }
    for s in sums {
        let mut project = || {
            let proof = shared.import(s, &leaves)?;
            let mut row = Projection {
                expression: proof.expression.clone(),
                value_inputs: shared.masks(&proof.result)?,
                first_test: proof.test.clone(),
                test_inputs: shared.masks(&[proof.ran])?,
                same_test_as: None,
                same_value_as: None,
                partition: None,
                partition_stop: None,
            };
            for (&h, prior) in &shared.proved {
                if prior.ran == proof.ran {
                    row.same_test_as.get_or_insert(h);
                }
                if prior.result == proof.result {
                    row.same_value_as.get_or_insert(h);
                }
            }
            shared.proved.insert(s.header, proof);
            Ok(row)
        };
        match project() {
            Ok(row) => {
                report.words.insert(s.header, row);
            }
            Err(reason) => {
                report.stops.insert(s.header, reason);
            }
        }
    }
    for s in sums {
        if let Some(row) = report.words.get_mut(&s.header) {
            match shared.partition(ix, exits, sums, s) {
                Ok(arms) => row.partition = Some(arms),
                Err(stop) => row.partition_stop = Some(stop),
            }
        }
    }
    report.work = shared.logic.mgr.work;
    report
}
