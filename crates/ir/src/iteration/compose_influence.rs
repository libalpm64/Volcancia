//! Which bits of an unresolved load affect the sum, the initial test or
//! the number of trips? Each case uses fresh independent expression inputs.
//! A conditional case never feeds facts back into unconditional analysis.
use super::*;
use crate::ir::flow::path::{
    ProofLimit,
    bdd::{Bit, FALSE, Manager, TRUE},
};

#[derive(Serialize)]
pub(super) struct Case {
    pub(super) zero_low_image_bits: u8,
    linked: bool,
    work: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) limit: Option<ProofLimit>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) proof: Option<Proof>,
}

#[derive(Serialize)]
pub(super) struct Proof {
    skip: Skip,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) runs_if_zero_low_image_bits: Option<u8>,
    reads: Vec<ReadUse>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) back_edges: Option<[u8; 2]>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(super) excluded_counts: Vec<u8>,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Skip {
    Always,
    Never,
    MaskedEquality {
        ssa: Value,
        input: String,
        mask: String,
        value: String,
    },
    Conditional,
}

#[derive(Serialize)]
struct ReadUse {
    ssa: Value,
    site: u32,
    register: String,
    memory: String,
    result: String,
    skip: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    trip_count: Option<String>,
}

fn any(m: &mut Manager, bits: &[Bit]) -> Checked<Bit> {
    bits.iter().rev().try_fold(FALSE, |v, &b| m.or(v, b))
}

// Whether at least n updates occur completely describes the count. As
// in Bounds::prove, generate once and propagate with the original XOR.
// At a given position a carry of a different age would require the same
// bit to both generate and propagate, so it cannot change this test.
fn thresholds(m: &mut Manager, x: &[Bit], y: &[Bit], first: Bit) -> Checked<Vec<Bit>> {
    let mut tests = Vec::with_capacity(x.len());
    if first == FALSE {
        return Ok(tests);
    }
    tests.push(first);
    let mut active = vec![FALSE; x.len()];
    let mut propagate = vec![FALSE; x.len()];
    for i in 0..x.len() - 1 {
        active[i + 1] = m.and(x[i], y[i])?;
        propagate[i] = m.xor(x[i], y[i])?;
    }
    for n in 1..x.len() {
        let live = any(m, &active[n..])?;
        if live == FALSE {
            break;
        }
        tests.push(live);
        for i in (n..x.len() - 1).rev() {
            active[i + 1] = m.and(active[i], propagate[i])?;
        }
    }
    Ok(tests)
}

fn skip_test(m: &mut Manager, skip: Bit, rows: &[Expression]) -> Checked<Skip> {
    Ok(match skip {
        TRUE => Skip::Always,
        FALSE => Skip::Never,
        _ => {
            if let Some((word, mask, value)) = m.masked_equality(skip)?
                && let Some(input) = rows
                    .iter()
                    .find(|r| r.ssa.0 == word && r.op.is_none())
                    .and_then(|r| r.input.clone())
            {
                Skip::MaskedEquality {
                    ssa: Value(word),
                    input,
                    mask: format!("{mask:#x}"),
                    value: format!("{value:#x}"),
                }
            } else {
                Skip::Conditional
            }
        }
    })
}

type Masks = BTreeMap<u32, u64>;

// A decision between zero trips and at least one is also a witness
// for count sensitivity. No bit outside the two operands can matter.
fn count_from_skip(
    register: &Masks,
    memory: &Masks,
    decision: &Masks,
    id: Value,
) -> Option<String> {
    let possible =
        register.get(&id.0).copied().unwrap_or(0) | memory.get(&id.0).copied().unwrap_or(0);
    (possible == decision.get(&id.0).copied().unwrap_or(0)).then(|| format!("{possible:#x}"))
}

// The guard that forces a body visit can be weaker than the one that
// removes the load from its result. Keep these proofs independent.
fn runs(m: &mut Manager, first: Bit, base: Option<&[Bit]>) -> Checked<Option<u8>> {
    if first == TRUE {
        return Ok(Some(0));
    }
    let mut skip = first ^ TRUE;
    for (i, &bit) in base.unwrap_or_default().iter().take(16).enumerate() {
        skip = m.and(skip, bit ^ TRUE)?;
        if skip == FALSE {
            return Ok(Some((i + 1) as u8));
        }
    }
    Ok(None)
}

fn mask(bits: &Masks, id: Value) -> String {
    format!("{:#x}", bits.get(&id.0).copied().unwrap_or(0))
}

impl Case {
    fn prove(
        &mut self,
        equation: &Equation<'_>,
        loads: &[(Value, u32)],
        circuit: &mut Circuit,
        slots: &[(Type, Bits)],
        image: Option<Value>,
        bounds: Option<[u8; 2]>,
    ) -> Checked<()> {
        let [a, b] = equation.operands;
        let x = circuit.word(a, slots)?;
        let y = circuit.word(b, slots)?;
        let base = image.map(|v| circuit.word(v, slots)).transpose()?;
        // Opaque operations can hide dependencies behind fresh variables.
        // A missing proof must never look like a zero input mask.
        if circuit.opaque != 0 || x.len() != 64 || y.len() != 64 {
            return Ok(());
        }
        let register = circuit.mgr.input_bits(&x)?;
        let memory = circuit.mgr.input_bits(&y)?;
        // For a bit affecting only one addend, fixing all the other
        // inputs leaves a bijective wrapping translation. Only common
        // bits can cancel. Avoid building a wide three-input sum when
        // the two input masks already decide every bit of interest.
        let mut output = Masks::new();
        for &(id, _) in loads {
            let left = register.get(&id.0).copied().unwrap_or(0);
            let right = memory.get(&id.0).copied().unwrap_or(0);
            if left & right != 0 {
                let result = circuit.word(equation.result, slots)?;
                if circuit.opaque != 0 || result.len() != 64 {
                    return Ok(());
                }
                output = circuit.mgr.input_bits(&result)?;
                break;
            }
            output.insert(id.0, left | right);
        }
        let m = &mut circuit.mgr;
        let first = any(m, &x)?;
        let skip = skip_test(m, first ^ TRUE, equation.rows)?;
        let decision = m.input_bits(&[first])?;
        let reads = loads
            .iter()
            .map(|&(ssa, site)| ReadUse {
                ssa,
                site,
                register: mask(&register, ssa),
                memory: mask(&memory, ssa),
                result: mask(&output, ssa),
                skip: mask(&decision, ssa),
                trip_count: count_from_skip(&register, &memory, &decision, ssa),
            })
            .collect();
        // Retain completed proofs if a later count query exceeds its cap.
        let proof = self.proof.insert(Proof {
            skip,
            reads,
            runs_if_zero_low_image_bits: None,
            back_edges: bounds,
            excluded_counts: Vec::new(),
        });
        proof.runs_if_zero_low_image_bits = if self.zero_low_image_bits == 0 {
            runs(m, first, base.as_deref())?
        } else {
            (first == TRUE).then_some(self.zero_low_image_bits)
        };
        if bounds.is_some_and(|[lo, hi]| hi > 16 || hi <= lo + 1)
            && proof.reads.iter().all(|r| r.trip_count.is_some())
        {
            return Ok(());
        }
        let tests = thresholds(m, &x, &y, first)?;
        let min = tests.iter().take_while(|&&v| v == TRUE).count();
        proof.back_edges = Some([min as u8, tests.len() as u8]);
        // Exact n trips requires "at least n" and not "at least n+1".
        // Equal canonical predicates make this impossible. This excludes
        // only the exit at that count, never the continuation through it.
        proof.excluded_counts = (min.max(1)..tests.len())
            .filter(|&n| tests[n - 1] == tests[n])
            .map(|n| n as u8)
            .collect();
        let count = m.input_bits(&tests)?;
        for read in &mut proof.reads {
            read.trip_count = Some(mask(&count, read.ssa));
        }
        Ok(())
    }
}

pub(super) fn attach(
    ix: &Index<'_>,
    sums: &mut [Sum],
    slots: &mut Vec<(Type, Bits)>,
    budget: &mut usize,
) {
    // Reuse the alignment hypothesis discovered by linked offset proofs,
    // including on earlier loops. It is never inferred from the file's
    // preferred address and never assumed to hold for an actual mapping.
    let guard = sums
        .iter()
        .filter_map(|s| s.linked.as_ref()?.alignment())
        .max()
        .unwrap_or(0);
    let base = ix.f.blocks[&ix.graph.entry]
        .params
        .get(&Location::ImageBase)
        .copied();
    let catalog: BTreeMap<_, _> = sums
        .iter()
        .flat_map(|s| &s.reads)
        .map(|r| (r.ssa, r.site))
        .collect();
    for sum in sums {
        let Some(equation) = sum.equation() else {
            continue;
        };
        let loads: Vec<_> = equation
            .rows
            .iter()
            .filter(|r| r.op.is_none())
            .filter_map(|r| Some((r.ssa, *catalog.get(&r.ssa)?)))
            .collect();
        let image = base.filter(|&v| {
            equation
                .rows
                .iter()
                .any(|r| r.ssa == v && r.op.is_none() && r.ty == Type::I64)
        });
        let short = sum
            .back_edges
            .as_ref()
            .is_some_and(|b| b.limit.is_none() && b.max <= 16 && b.max > b.min + 1);
        if loads.is_empty() && image.is_none() && !short {
            continue;
        }
        let mut cases = Vec::new();
        for assumption in [None]
            .into_iter()
            .chain(image.filter(|_| guard != 0).map(Some))
        {
            if *budget <= equation.rows.len() {
                break;
            }
            let mut circuit = equation.circuit(slots);
            let bits = if let Some(v) = assumption {
                slots[v.0 as usize].1.known = (1u64 << guard) - 1;
                guard
            } else {
                0
            };
            let start = MAX_WORK - (*budget - equation.rows.len()).min(180_000);
            circuit.mgr.work = start;
            let mut case = Case {
                zero_low_image_bits: bits,
                linked: equation.linked,
                work: 0,
                limit: None,
                proof: None,
            };
            let bounds = sum
                .back_edges
                .as_ref()
                .filter(|_| bits == 0)
                .map(|b| [b.min, b.max]);
            case.limit = case
                .prove(&equation, &loads, &mut circuit, slots, image, bounds)
                .err();
            case.work = equation.rows.len() + circuit.mgr.work - start;
            *budget -= case.work;
            cases.push(case);
        }
        sum.influence = cases;
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/iteration_compose_influence.rs"]
mod tests;
