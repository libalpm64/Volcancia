//! Substitute earlier results only along the same occurrence of a path.
//! Preserve the local equations as separate evidence. Two equal numeric
//! IDs in different local graphs do not identify the same calculation.
use super::*;
use crate::ir::flow::path::ProofLimit;

#[derive(Serialize)]
pub(super) struct Linked {
    via: BTreeSet<u32>,
    pub(super) result: Term,
    pub(super) expressions: Vec<Expression>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) operands: Option<[Value; 2]>,
    #[serde(skip)]
    pub(super) test: Option<String>,
    simplification: crate::ir::symbolic::Stats,
    #[serde(skip_serializing_if = "Option::is_none")]
    image_relative: Option<ImageRelative>,
    #[serde(skip_serializing_if = "Option::is_none")]
    masked_delta: Option<Correction>,
    offset_work: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    offset_limit: Option<ProofLimit>,
}

impl Linked {
    pub(super) fn relative_to(&self, base: Value) -> Option<(u8, u64)> {
        self.image_relative
            .as_ref()
            .filter(|r| r.base_ssa == base)
            .map(|r| (r.required_zero_low_bits, r.offset))
    }

    pub(super) fn form(&self) -> &String {
        self.masked_delta
            .as_ref()
            .map_or(&self.result.expression, |c| &c.expression)
    }
    pub(super) fn alignment(&self) -> Option<u8> {
        self.image_relative
            .as_ref()
            .map(|r| r.required_zero_low_bits)
    }
}

#[derive(Serialize)]
struct Correction {
    input_ssa: Value,
    input_site: u32,
    offset: u64,
    #[serde(flatten)]
    delta: word::MaskedDelta,
    expression: String,
}

impl Correction {
    fn prove(
        model: &mut Model<'_>,
        expression: &Term,
        relative: &ImageRelative,
        rows: &[Expression],
        relations: &crate::ir::symbolic::Relations,
        ix: &Index<'_>,
    ) -> Checked<Option<Self>> {
        let base = relative.base_ssa;
        let mut others = model.leaves(expression.ssa);
        others.remove(&base);
        let Some(&input) = others.first() else {
            return Ok(None);
        };
        let Some(d) = ix.defs.definition(input) else {
            return Ok(None);
        };
        if others.len() != 1 || !matches!(d.op, Op::Load { .. }) {
            return Ok(None);
        }
        let mut displacements = BTreeSet::from([0]);
        for row in rows {
            if row.ty == Type::I64
                && let Some((id, k)) = relations.offset(row.ssa)
                && id == base
            {
                displacements.insert(k);
            }
        }
        let offset = relative.offset;
        let Some(delta) = model.logic.masked_delta(
            expression.ssa,
            base,
            input,
            offset,
            &displacements.into_iter().collect::<Vec<_>>(),
            model.slots,
        )?
        else {
            return Ok(None);
        };
        let mut gate = if delta.displacement == 0 {
            "entry.imagebase".to_string()
        } else {
            format!("(entry.imagebase + {:#x})", delta.displacement)
        };
        if delta.shift != 0 {
            gate = format!("({gate} << {})", delta.shift);
        }
        if delta.inverted {
            gate.insert(0, '~');
        }
        let expression = format!(
            "u64(entry.imagebase + {offset:#x} + (read@{:#x} & {:#x} & {gate}))",
            d.rva, delta.mask
        );
        Ok(Some(Self {
            input_ssa: input,
            input_site: d.rva,
            offset,
            delta,
            expression,
        }))
    }
}

#[derive(Serialize)]
struct ImageRelative {
    base_ssa: Value,
    required_zero_low_bits: u8,
    offset: u64,
}

struct Import<'a> {
    sources: BTreeMap<u32, &'a Sum>,
    markers: BTreeMap<Value, u32>,
    entry: BTreeSet<Value>,
    memo: BTreeMap<(u32, Value), Value>,
    via: BTreeSet<u32>,
    remaining: usize,
}

impl Import<'_> {
    fn copy(
        &mut self,
        source: &Sum,
        id: Value,
        model: &mut Model<'_>,
        depth: usize,
    ) -> Option<Value> {
        if let Some(&v) = self.memo.get(&(source.header, id)) {
            return Some(v);
        }
        if depth >= 48 || source.expressions.len() > 128 {
            return None;
        }
        self.remaining = self.remaining.checked_sub(1)?;
        let row = source.expressions.iter().find(|r| r.ssa == id)?;
        let mapped = if let Some(mut op) = row.op {
            let mut valid = true;
            op.operands(|v| {
                if valid {
                    if let Some(next) = self.copy(source, *v, model, depth + 1) {
                        *v = next;
                    } else {
                        valid = false;
                    }
                }
            });
            if !valid {
                return None;
            }
            model.local(row.ty, op)
        } else if self.entry.contains(&id) || source.reads.iter().any(|r| r.ssa == id) {
            // Entry parameters and an actual load on the common straight
            // path are the only leaves shared across local graphs.
            model.input(id, row.ty, row.input.clone()?);
            id
        } else {
            let header = self.markers.get(&id).copied()?;
            let parent = *self.sources.get(&header)?;
            if !source.result.sum_inputs.contains(&header)
                || parent.path.len() >= source.path.len()
                || !source.path.starts_with(&parent.path)
            {
                return None;
            }
            self.via.insert(header);
            self.copy(parent, parent.result.value.ssa, model, depth + 1)?
        };
        self.memo.insert((source.header, id), mapped);
        Some(mapped)
    }
}

pub(super) fn attach(
    ix: &Index<'_>,
    sums: &mut [Sum],
    exits: &Exits<'_>,
    slots: &mut Vec<(Type, Bits)>,
    budget: &mut usize,
) {
    let mut import = Import {
        sources: sums.iter().map(|s| (s.header, s)).collect(),
        markers: exits.iter().map(|(&h, s)| (s.word.load, h)).collect(),
        entry: ix.f.blocks[&ix.graph.entry]
            .params
            .values()
            .copied()
            .collect(),
        memo: BTreeMap::new(),
        via: BTreeSet::new(),
        remaining: 0,
    };
    let mut linked = BTreeMap::new();
    for source in sums.iter().filter(|s| !s.result.sum_inputs.is_empty()) {
        if *budget < 256 {
            break;
        }
        import.memo.clear();
        import.via.clear();
        import.remaining = 128;
        slots.truncate(ix.f.value_count());
        let mut model = Model::new(slots);
        let root = import.copy(source, source.result.value.ssa, &mut model, 0);
        *budget -= 128 - import.remaining;
        let Some(root) = root else { continue };
        let (simplification, relations) = model.simplify(&[root], (*budget).min(MAX_WORK));
        *budget -= simplification.work;
        let (expressions, omitted) = model.expressions(&[root], ix);
        if omitted == 0 && !simplification.budget_cut {
            let mut image_relative = None;
            let mut masked_delta = None;
            // An input may have disappeared entirely. Never reuse a
            // local ID unless its imported representative is still live.
            let mapped = |id| {
                let v = model.resolve(*import.memo.get(&(source.header, id))?);
                expressions.iter().any(|row| row.ssa == v).then_some(v)
            };
            let operands = mapped(source.register.value.ssa)
                .zip(mapped(source.memory.value.ssa))
                .map(|(x, y)| [x, y]);
            let mut offset_limit = None;
            let mut offset_work = 0;
            let result = model.term(root, ix);
            if let Some(&base) = ix.f.blocks[&ix.graph.entry]
                .params
                .get(&Location::ImageBase)
                && model.leaves(root).contains(&base)
            {
                let start = MAX_WORK.saturating_sub(*budget);
                model.logic.mgr.work = start;
                match model
                    .logic
                    .aligned_offset(result.ssa, base, model.slots, 16)
                {
                    Ok(Some((bits, offset))) => {
                        image_relative = Some(ImageRelative {
                            base_ssa: base,
                            required_zero_low_bits: bits,
                            offset,
                        });
                    }
                    Ok(None) => {}
                    Err(limit) => offset_limit = Some(limit),
                }
                if let Some(rel) = &image_relative
                    && rel.required_zero_low_bits != 0
                {
                    match Correction::prove(&mut model, &result, rel, &expressions, &relations, ix)
                    {
                        Ok(correction) => masked_delta = correction,
                        Err(limit) => offset_limit = Some(limit),
                    }
                }
                offset_work = model.logic.mgr.work - start;
                *budget -= offset_work;
            }
            linked.insert(
                source.header,
                Linked {
                    via: std::mem::take(&mut import.via),
                    result,
                    expressions,
                    operands,
                    test: operands.map(|[v, _]| model.term(v, ix).expression),
                    simplification,
                    image_relative,
                    masked_delta,
                    offset_work,
                    offset_limit,
                },
            );
        }
    }
    for s in sums {
        s.linked = linked.remove(&s.header);
    }
}
