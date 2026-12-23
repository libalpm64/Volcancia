use super::{
    Field, Program, Report, Source,
    expr::{self, Expr},
};
use anyhow::Result;
use serde::Serialize;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use volcanica_ir::{
    AliasClass, ByteSources, Definition, Exit, Function, Op, Snapshot, TargetExpr, Value,
};

#[derive(Serialize, PartialEq)]
struct Consumer {
    rva: u32,
    // An exit can use a value without defining another.
    definition: Option<Value>,
}

type Uses = BTreeMap<Value, Vec<Consumer>>;

fn consumers(f: &Function) -> Uses {
    let mut uses = Uses::new();
    for block in f.blocks.values() {
        for d in &block.definitions {
            let mut op = d.op;
            op.operands(|v| {
                let list = uses.entry(*v).or_default();
                if list.last().is_none_or(|c| c.definition != Some(d.value)) {
                    list.push(Consumer {
                        rva: d.rva,
                        definition: Some(d.value),
                    });
                }
            });
        }
        let mut record = |v: &Value| {
            let list = uses.entry(*v).or_default();
            let exit = Consumer {
                rva: block.exit_rva,
                definition: None,
            };
            if list.last() != Some(&exit) {
                list.push(exit);
            }
        };
        for target in block.exit.edges(None) {
            target.arguments.values().for_each(&mut record);
        }
        match &block.exit {
            Exit::Return { outputs } => outputs.values().for_each(record),
            Exit::Branch { condition, .. } => record(condition),
            Exit::DirectJump { image_base, .. } => record(image_base),
            Exit::Jump { .. } => {}
            Exit::Call { site } => site.inputs.values().for_each(record),
            Exit::Finding { site } => {
                site.inputs.values().for_each(&mut record);
                site.finding.count.iter().for_each(record);
            }
            Exit::UnknownTarget { site } => {
                site.inputs.values().for_each(&mut record);
                site.condition.iter().for_each(&mut record);
                for frontier in std::iter::once(&site.frontier).chain(&site.otherwise) {
                    match &frontier.target {
                        TargetExpr::Register { value } => record(value),
                        TargetExpr::Memory { address }
                        | TargetExpr::ImportTarget { address, .. } => record(address),
                        TargetExpr::Rva { .. } | TargetExpr::Absolute { .. } => {}
                    }
                }
            }
        }
    }
    uses
}

#[derive(Default)]
struct Index<'a> {
    expressions: Option<super::lifted::Expressions<'a>>,
    uses: Uses,
    offsets: BTreeMap<Value, i64>,
    bytes: BTreeMap<Value, ByteSources>,
    stores: BTreeMap<Value, u32>,
}

impl<'a> Index<'a> {
    fn build(program: &Program, f: &'a Function) -> Result<Self> {
        let mut index = Self::default();
        let mut needs_aliases = false;
        let mut needs_bytes = false;
        let mut needs_uses = false;
        // Walk only dependencies of the filter and projected columns. An
        // unused binding should never request a memory or consumer index.
        let mut needed = vec![false; program.nodes.len()];
        for id in program.columns.values().copied().chain(program.filter) {
            needed[id] = true;
        }
        for (id, node) in program.nodes.iter().enumerate().rev() {
            if !needed[id] {
                continue;
            }
            let field = match node.expr {
                Expr::Simplify(a) | Expr::Cast(a) | Expr::Unary(_, a) => {
                    needed[a] = true;
                    continue;
                }
                Expr::Binary(_, a, b) => {
                    needed[a] = true;
                    needed[b] = true;
                    continue;
                }
                Expr::Literal(_) | Expr::Param(_) | Expr::Symbol(_) => continue,
                Expr::Read(field) => field,
            };
            match field {
                Field::Expression => {
                    index
                        .expressions
                        .get_or_insert_with(|| super::lifted::Expressions::verified(f));
                }
                Field::Stack | Field::StackOffset => needs_aliases = true,
                Field::Confidence | Field::Provenance | Field::ProvenBytes => needs_bytes = true,
                Field::Uses | Field::UseCount => needs_uses = true,
                _ => {}
            }
        }
        if needs_uses {
            index.uses = consumers(f);
        }
        if needs_aliases {
            let aliases = f.alias_report(&BTreeMap::new(), &Snapshot::default())?;
            for range in aliases.ranges {
                if let AliasClass::StackFrame { offset } = range.location {
                    index.offsets.insert(range.value, offset);
                }
            }
        }
        if needs_bytes {
            index.bytes = f.load_byte_sources()?;
            for d in f.blocks.values().flat_map(|b| &b.definitions) {
                if matches!(d.op, Op::Store { .. }) {
                    index.stores.insert(d.value, d.rva);
                }
            }
        }
        Ok(index)
    }

    fn read(&self, d: &Definition, block: u32, field: Field) -> Json {
        let id = d.value;
        match field {
            Field::Id => json!(id),
            Field::Block => json!(block),
            Field::Rva => json!(d.rva),
            Field::Bits => json!(d.ty.bits()),
            // Reuse the IR's serialized discriminator, including future variants.
            Field::Op => json!(d.op)["op"].take(),
            Field::Kind => super::lifted::kind(d.op),
            Field::Expression => json!(
                self.expressions
                    .as_ref()
                    .expect("requested index")
                    .slice(id, 256)
            ),
            Field::Stack => json!(self.offsets.contains_key(&id)),
            Field::StackOffset => json!(self.offsets.get(&id)),
            Field::UseCount => json!(self.uses.get(&id).map_or(0, Vec::len)),
            Field::Uses => json!(self.uses.get(&id).map(Vec::as_slice).unwrap_or_default()),
            Field::Confidence | Field::ProvenBytes | Field::Provenance => {
                let lanes = self.bytes.get(&id);
                let width = usize::from(d.ty.bits() / 8);
                let lane = |i| lanes.and_then(|bytes| bytes.get(i)).copied().flatten();
                let proven = (0..width).filter(|&i| lane(i).is_some()).count();
                let confidence = if proven == 0 {
                    "unresolved"
                } else if proven == width {
                    "complete"
                } else {
                    "partial"
                };
                if field == Field::Confidence {
                    return json!(confidence);
                }
                if field == Field::ProvenBytes {
                    return json!(proven);
                }
                let bytes = (0..width)
                    .map(|i| {
                        lane(i).map(|(store, offset)| {
                            json!({"store": store, "rva": self.stores.get(&store), "offset": offset})
                        })
                    })
                    .collect::<Vec<_>>();
                json!({"confidence":confidence, "proven_bytes":proven,"bytes":bytes})
            }
        }
    }
}

impl Source {
    fn includes(self, op: Op) -> bool {
        match self {
            Self::Definitions => true,
            Self::Loads => matches!(op, Op::Load { .. }),
            Self::Stores => matches!(op, Op::Store { .. }),
            Self::Accesses => matches!(op, Op::Load { .. } | Op::Store { .. }),
        }
    }
}

impl Program {
    /// Return at most `limit` rows. Count all matches, including omitted rows.
    pub fn run(&self, f: &Function, limit: usize) -> Result<Report> {
        f.verify()?;
        let index = Index::build(self, f)?;
        let mut rows = Vec::new();
        let mut cache = vec![None; self.nodes.len()];
        let (mut scanned, mut matched) = (0, 0);
        for (&block, b) in &f.blocks {
            for d in &b.definitions {
                if !self.source.includes(d.op) {
                    continue;
                }
                scanned += 1;
                cache.fill(None);
                let mut evaluate = |id| {
                    expr::eval(id, &self.nodes, &mut cache, &|field| {
                        index.read(d, block, field)
                    })
                    .map_err(|e| {
                        anyhow::anyhow!("{} at RVA {:#x}, {}: {e}", self.name, d.rva, d.value)
                    })
                };
                if let Some(id) = self.filter
                    && evaluate(id)?.as_bool() != Some(true)
                {
                    continue;
                }
                matched += 1;
                if rows.len() < limit {
                    let mut row = BTreeMap::new();
                    for (name, &id) in &self.columns {
                        row.insert(name.clone(), evaluate(id)?);
                    }
                    rows.push(row);
                }
            }
        }
        Ok(Report {
            schema: "volcanica.query.x64.v1",
            analysis: self.name.clone(),
            entry_rva: f.range.begin_rva,
            partial_lift: f.is_partial(),
            scanned,
            matched,
            truncated: matched > rows.len(),
            rows,
        })
    }
}
