//! State after at most n updates of a proved carry addition. At x=0
//! both updates are identities, so a shorter traversal retains its exit
//! state. These are not assertions that every value of n is reachable.
use super::*;
use crate::ir::flow::path::{
    ProofLimit,
    bdd::{Bit, FALSE, Manager, TRUE},
};

#[derive(Serialize)]
pub(super) struct Progress {
    linked: bool,
    states: Vec<Snapshot>,
    work: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<ProofLimit>,
}

#[derive(Serialize)]
struct Snapshot {
    after: u8,
    register: Bits,
    memory: Bits,
    // Equality with the final sum at this snapshot, not the numeric
    // value of the sum. Higher bits can still change on later steps.
    equals_exit: u64,
    stable_low_bits: u8,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    mask_only: bool,
}

fn known(bits: &[Bit]) -> Bits {
    let mut result = Bits::default();
    for (i, &b) in bits.iter().enumerate() {
        if b == FALSE || b == TRUE {
            result.known |= 1 << i;
            if b == TRUE {
                result.value |= 1 << i;
            }
        }
    }
    result
}

fn follow(
    m: &mut Manager,
    mut x: Vec<Bit>,
    mut y: Vec<Bit>,
    sum: &[Bit],
    out: &mut Vec<Snapshot>,
) -> Checked<()> {
    let width = x.len();
    for n in 0..=width {
        m.charge(width)?;
        let mut equals = 0u64;
        for (i, (&a, &b)) in y.iter().zip(sum).enumerate() {
            if a == b {
                equals |= 1 << i;
            }
        }
        // At least n low bits of x are zero. Since x+y is invariant
        // modulo the width, those n low bits of y are final.
        let low = x.iter().take_while(|&&b| b == FALSE).count();
        debug_assert!(low >= n);
        let mask = u64::MAX.checked_shr((64 - low) as u32).unwrap_or(0);
        out.push(Snapshot {
            after: n as u8,
            register: known(&x),
            memory: known(&y),
            equals_exit: equals | mask,
            stable_low_bits: low as u8,
            mask_only: false,
        });
        if low == width {
            break;
        }
        // Descend so both operations use the old operands. The carry
        // out of the most significant bit is discarded.
        for i in (low..width).rev() {
            y[i] = m.xor(x[i], y[i])?;
            x[i] = if i == low {
                FALSE
            } else {
                m.and(x[i - 1], y[i - 1])?
            };
        }
    }
    Ok(())
}

// A node limit need not lose the rest of the trace. Forget correlations
// and propagate only guaranteed bits from the last complete snapshot.
// Each update shifts the lowest possible carry left at least one place.
fn finish(states: &mut Vec<Snapshot>, result: Bits, upper: u8, budget: &mut usize) {
    while let Some(last) = states.last() {
        if last.stable_low_bits == 64 || *budget < 64 {
            break;
        }
        *budget -= 64;
        let after = last.after + 1;
        let (x, y) = (last.register, last.memory);
        let zero = (x.known & !x.value) | (y.known & !y.value);
        let one = x.value & y.value;
        let register = if after >= upper {
            Bits {
                known: u64::MAX,
                value: 0,
            }
        } else {
            Bits {
                known: ((zero | one) << 1) | 1,
                value: one << 1,
            }
        };
        let low = (register.known & !register.value).trailing_ones();
        let final_bits = u64::MAX.checked_shr(64 - low).unwrap_or(0);
        let both = x.known & y.known;
        let memory = Bits {
            known: both | (final_bits & result.known),
            value: ((x.value ^ y.value) & both) | (final_bits & result.value),
        };
        states.push(Snapshot {
            after,
            register,
            memory,
            equals_exit: final_bits
                | (last.equals_exit & x.known & !x.value)
                | (memory.known & result.known & !(memory.value ^ result.value)),
            stable_low_bits: low as u8,
            mask_only: true,
        });
    }
}

pub(super) fn analyze(
    sum: &Sum,
    slots: &mut Vec<(Type, Bits)>,
    budget: &mut usize,
) -> Option<Progress> {
    let equation = sum.equation()?;
    if *budget <= equation.rows.len() {
        return None;
    }
    let mut circuit = equation.circuit(slots);
    let start = MAX_WORK - (*budget - equation.rows.len()).min(180_000);
    circuit.mgr.work = start;
    let mut states = Vec::new();
    let mut exit = Bits::default();
    let mut check = || -> Checked<()> {
        let [a, b] = equation.operands;
        let x = circuit.word(a, slots)?;
        let y = circuit.word(b, slots)?;
        let result = circuit.word(equation.result, slots)?;
        if circuit.opaque == 0 && x.len() == 64 && y.len() == 64 && result.len() == 64 {
            exit = known(&result);
            follow(
                &mut circuit.mgr,
                x.to_vec(),
                y.to_vec(),
                &result,
                &mut states,
            )?;
        }
        Ok(())
    };
    let limit = check().err();
    let before = *budget;
    let work = equation.rows.len() + circuit.mgr.work - start;
    *budget -= work;
    if limit.is_some() {
        let upper = sum
            .back_edges
            .as_ref()
            .filter(|b| b.limit.is_none())
            .map_or(64, |b| b.max);
        finish(&mut states, exit, upper, budget);
    }
    if states.is_empty() && limit.is_none() {
        return None;
    }
    Some(Progress {
        linked: equation.linked,
        states,
        work: before - *budget,
        limit,
    })
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/iteration_compose_progress.rs"]
mod tests;
