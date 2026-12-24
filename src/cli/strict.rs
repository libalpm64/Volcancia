//! Offline, complete-lift verification for register-only Win64 scalar leaves.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};
use volcanica::{
    cfg::Analyzer,
    codegen::scalar,
    ir::{self, Location, Type},
    lang,
    program::Checked,
};

pub struct Binding {
    pub evidence: Value,
    original: Option<ir::Function>,
}

pub fn entry(a: &Analyzer<'_>, key: &lang::script::Entry) -> Result<u32> {
    use lang::script::Entry;
    let map = a.map();
    let rva = match key {
        Entry::Rva(rva) => *rva,
        Entry::Export(name) => {
            let mut matches = map.exports.iter().filter(|(_, names)| names.contains(name));
            let (&entry, _) = matches.next().context("unknown target export")?;
            ensure!(matches.next().is_none(), "ambiguous target export");
            entry
        }
    };
    a.code_bytes(rva, rva.checked_add(1).context("RVA overflow")?)?;
    ensure!(
        map.exports.contains_key(&rva)
            || map.lookup(rva).is_some_and(|f| f.range.begin_rva == rva)
            || a.at(rva).is_ok_and(|g| g.range.begin_rva == rva),
        "target is not a known function entry"
    );
    Ok(rva)
}

const ARGS: [Location; 4] = [Location::Rcx, Location::Rdx, Location::R8, Location::R9];

impl Binding {
    pub fn resolve(
        path: &Path,
        target: &lang::script::Target,
        strict: bool,
        p: &lang::program::Program,
    ) -> Result<Self> {
        let file = path.parent().unwrap_or(Path::new(".")).join(&target.image);
        let bytes = super::read_image(&file)?;
        let a = Analyzer::new(&bytes)?;
        let at = entry(&a, &target.entry)?;
        let mut evidence = json!({"image":file,"sha256":a.map().sha256,"rva":at,"abi":"win64","original_equivalence":"not_checked","mode":"model"});
        let original = if strict {
            let graph = ir::lowering::graph_for_lift(&a, at)?;
            ensure!(
                graph.range.begin_rva == at
                    && graph.issues.is_empty()
                    && graph.unvisited.is_empty(),
                "strict mode requires a completely decoded function"
            );
            let f = ir::lift(&graph).context("strict mode requires a complete lift")?;
            f.verify()?;
            let main = p.entry();
            ensure!(
                main.result == lang::Type::U64
                    && main.slots[..main.parameters]
                        .iter()
                        .all(|s| s.ty == lang::Type::U64)
                    && main.arrays.iter().all(|b| b.buffer.is_none()),
                "strict comparison requires u64 arguments and result without external memory"
            );
            // Also enforce the complete scalar-leaf gate, including allowed registers,
            // memory effects, exits, and the absence of external transfers.
            scalar::recompile_leaf(&graph, main.parameters)
                .context("outside the strict Win64 leaf contract")?;
            evidence["mode"] = json!("strict");
            evidence["instructions"] = json!(graph.instructions().count());
            evidence["original_equivalence"] = json!("bounded_return_replay");
            Some(f)
        } else {
            None
        };
        Ok(Self { evidence, original })
    }

    pub fn compare(&self, args: &[u64], expected: u64, limit: u64) -> Result<()> {
        if let Some(f) = &self.original {
            let regs = BTreeMap::from_iter(ARGS.into_iter().zip(args.iter().copied()));
            let end = f.run(&regs, limit)?;
            ensure!(
                end.return_rva.is_some() && end.loads == 0 && end.stores == 0,
                "incomplete original return"
            );
            let got = end
                .outputs
                .get(&Location::Rax)
                .and_then(|v| v.concrete(Type::I64))
                .context("unknown original return")?;
            ensure!(
                got == expected,
                "original return mismatch for {args:?}: original {got}, model {expected}"
            );
        }
        Ok(())
    }
    pub fn check_bits(
        &mut self,
        p: &lang::program::Program,
        checked: &Checked<'_>,
        limits: lang::program::VerificationBudget,
    ) -> Result<()> {
        let Some(f) = &self.original else {
            return Ok(());
        };
        let count = p.entry().parameters;
        if !p.is_bitwise_return() || !pointwise(f, count) {
            return Ok(());
        }
        // Each output bit depends only on the corresponding input bits.
        // One all-zero/all-one tuple exercises a truth-table row at all 64 positions,
        // including when constants have different bits at each position.
        for row in 0..1usize << count {
            let args = (0..count)
                .map(|i| if row & (1 << i) == 0 { 0 } else { u64::MAX })
                .collect::<Vec<_>>();
            self.compare(
                &args,
                checked.compare_with_budget(&args, limits)?.result,
                limits.ir_steps,
            )?;
        }
        self.evidence["original_equivalence"] = json!("all_inputs_bitwise_u64_return");
        self.evidence["truth_table_rows"] = json!(1usize << count);
        Ok(())
    }
}

fn pointwise(f: &ir::Function, n: usize) -> bool {
    use ir::{Binary, Op};
    if f.blocks.len() != 1 {
        return false;
    }
    let b = &f.blocks[&f.range.begin_rva];
    let ir::Exit::Return { outputs } = &b.exit else {
        return false;
    };
    let mut known: BTreeSet<_> = ARGS[..n]
        .iter()
        .filter_map(|r| b.params.get(r).copied())
        .collect();
    for d in &b.definitions {
        if d.ty == Type::I64
            && match d.op {
                Op::Constant { .. } => true,
                Op::Not { source } => known.contains(&source),
                Op::Binary {
                    kind: Binary::And | Binary::Or | Binary::Xor,
                    lhs,
                    rhs,
                } => known.contains(&lhs) && known.contains(&rhs),
                _ => false,
            }
        {
            known.insert(d.value);
        }
    }
    outputs
        .get(&Location::Rax)
        .is_some_and(|v| known.contains(v))
}
