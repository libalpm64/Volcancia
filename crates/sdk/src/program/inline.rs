//! Inline bounded scalar paths before the ordinary statement optimizer.
//! One replacement per original statement preserves branch target indices.
use super::*;
use lang::program::{Expansion, InlineSkip};

#[derive(Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Decision {
    Inlined(Expansion),
    Kept(InlineSkip),
}

#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct InlineSite {
    pub statement: usize,
    pub callee: String,
    #[serde(flatten)]
    pub decision: Decision,
}

pub(super) fn expand(program: &Program, index: usize) -> Result<(Procedure, Vec<InlineSite>)> {
    let mut caller = program.functions()[index].clone();
    let mut sites = BTreeMap::new();
    // A newly constant return can settle a later branch. Stop after a
    // bounded number of rounds. Unresolved calls retain their ABI.
    for _ in 0..4 {
        let mut changed = false;
        let plans = optimize::analyze(&caller)?;
        for (i, (statement, plan)) in caller.statements.iter_mut().zip(plans).enumerate() {
            let rhs = match statement {
                Statement::Set { value, .. } | Statement::Return(value) => value,
                _ => continue,
            };
            let Rhs::Call { function, .. } = rhs else {
                continue;
            };
            let callee = program.functions()[*function].name.clone();
            let decision = match program.specialize_call(index, i, &plan.known) {
                Ok((value, trace)) => {
                    *rhs = value;
                    changed = true;
                    Decision::Inlined(trace)
                }
                Err(reason) => Decision::Kept(reason),
            };
            sites.insert(
                i,
                InlineSite {
                    statement: i,
                    callee,
                    decision,
                },
            );
        }
        if !changed {
            break;
        }
    }
    Ok((caller, sites.into_values().collect()))
}

fn decline(sites: &mut [InlineSite]) {
    for site in sites {
        if matches!(site.decision, Decision::Inlined(_)) {
            site.decision = Decision::Kept(InlineSkip::RegisterPressure);
        }
    }
}

pub(super) fn verify(program: &Program, index: usize, actual: &[InlineSite]) -> Result<()> {
    if actual.is_empty() {
        return Ok(());
    }
    let (_, mut expected) = expand(program, index)?;
    if actual
        .iter()
        .any(|s| s.decision == Decision::Kept(InlineSkip::RegisterPressure))
    {
        decline(&mut expected);
    }
    ensure!(actual == expected, "incorrect inline source map");
    Ok(())
}

impl Builder {
    pub(super) fn inline_procedure(
        &mut self,
        program: &Program,
        index: usize,
        pass: Option<&lang::Pass>,
    ) -> Result<()> {
        let (p, mut sites) = expand(program, index)?;
        let main = index + 1 == program.functions().len();
        if let Err(e) = self.procedure(&p, pass, main) {
            // Allocation runs before the prologue emits any instructions.
            if !e.is::<scalar::SpillRequired>()
                || !sites
                    .iter()
                    .any(|s| matches!(s.decision, Decision::Inlined(_)))
            {
                return Err(e);
            }
            decline(&mut sites);
            self.procedure(&program.functions()[index], pass, main)?;
        }
        self.functions
            .last_mut()
            .context("missing inline layout")?
            .inline_sites = sites;
        Ok(())
    }
}
