//! Size-reducing instruction selection for straight-line integer leaves.
//! Returns standalone, relocation-free bodies. No image is changed here.
use super::{Analyzer, Decoded, Flow, Location, Operand, instruction};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::collections::BTreeMap;
use volcanica_ir::{
    self as ir, Binary, Bindings, Definition, Op, Phase, StatePoint, Type, Value, lowering,
};
use volcanica_x64::{decode_typed, encode, register_name};

#[derive(Debug, Eq, PartialEq, Serialize)]
pub struct Body {
    pub entry: u32,
    pub source_bytes: u32,
    pub source_instructions: usize,
    /// RVAs contributing to each selected instruction, in emission order.
    pub sources: [Vec<u32>; 3],
    pub bytes: Vec<u8>,
}

#[derive(Debug, Eq, PartialEq, Serialize)]
pub enum Decision {
    Reduced(Body),
    Skip(&'static str),
}

// Coefficients in Z/(2^64). Dropping zero coefficients also canonicalizes
// cancellations. Never infer an identity from sampled concrete values.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Affine {
    terms: BTreeMap<Location, u64>,
    bias: u64,
}

impl Affine {
    fn plus(mut self, rhs: &Self, scale: u64) -> Self {
        self.bias = self.bias.wrapping_add(rhs.bias.wrapping_mul(scale));
        for (&reg, &coeff) in &rhs.terms {
            let x = self.terms.entry(reg).or_default();
            *x = x.wrapping_add(coeff.wrapping_mul(scale));
        }
        self.terms.retain(|_, v| *v != 0);
        self
    }

    fn form(params: &Bindings, defs: &[Definition], result: Value) -> Option<Self> {
        let mut values = BTreeMap::new();
        for (&reg, &id) in params {
            if Location::GPRS.contains(&reg) {
                values.insert(
                    id,
                    Self {
                        terms: BTreeMap::from([(reg, 1)]),
                        bias: 0,
                    },
                );
            }
        }
        for d in defs {
            if d.ty != Type::I64 {
                continue;
            }
            let form = match d.op {
                Op::Constant { bits } => Self {
                    bias: bits,
                    ..Self::default()
                },
                Op::Binary { kind, lhs, rhs } => {
                    let (Some(a), Some(b)) = (values.get(&lhs), values.get(&rhs)) else {
                        continue;
                    };
                    match kind {
                        Binary::Add => a.clone().plus(b, 1),
                        Binary::Sub => a.clone().plus(b, u64::MAX),
                        Binary::Mul if b.terms.is_empty() => Self::default().plus(a, b.bias),
                        Binary::Mul if a.terms.is_empty() => Self::default().plus(b, a.bias),
                        _ => continue,
                    }
                }
                _ => continue,
            };
            values.insert(d.value, form);
        }
        values.remove(&result)
    }

    fn select(&self) -> Option<Decoded> {
        let displacement = i32::try_from(self.bias as i64).ok()?;
        let name =
            |reg: Location| register_name(Location::GPRS.iter().position(|r| *r == reg)? as u8);
        let terms = self
            .terms
            .iter()
            .map(|(&reg, &k)| (reg, k))
            .collect::<Vec<_>>();
        // Prefer a base when either operand can occupy that field.
        let (base, index, scale) = match terms.as_slice() {
            [(r, 1)] => (Some(name(*r)?), None, 1),
            [(r, k @ (3 | 5 | 9))] => (Some(name(*r)?), Some(name(*r)?), *k - 1),
            [(r, k @ (2 | 4 | 8))] => (None, Some(name(*r)?), *k),
            [(a, 1), (b, k @ (1 | 2 | 4 | 8))] | [(b, k @ (2 | 4 | 8)), (a, 1)] => {
                (Some(name(*a)?), Some(name(*b)?), *k)
            }
            _ => return None,
        };
        if index == Some("rsp") {
            return None;
        }
        Some(instruction(
            "lea",
            Flow::Next,
            vec![
                Operand::Register {
                    name: "rax",
                    bits: 64,
                },
                Operand::Memory {
                    address_bits: 64,
                    segment: None,
                    base,
                    index,
                    scale: scale as u8,
                    displacement,
                    bits: 0,
                },
            ],
        ))
    }
}

fn pure(i: &Decoded, last: bool) -> bool {
    use Operand::*;
    if i.modifier.is_some() || i.flow != Flow::Next {
        return false;
    }
    let [
        Register {
            name: "rax",
            bits: 64,
        },
        rest @ ..,
    ] = i.operands.as_slice()
    else {
        return false;
    };
    if !rest
        .iter()
        .all(|o| matches!(o, Register { bits: 64, .. } | Immediate { .. }))
    {
        return false;
    }
    if last {
        // All six arithmetic flags are freshly produced (or undefined)
        // without consulting prior flags. DF passes through unchanged.
        rest.len() == 1
            && matches!(
                i.mnemonic,
                "add" | "sub" | "xor" | "or" | "and" | "cmp" | "test"
            )
    } else {
        match i.mnemonic {
            "mov" | "add" | "sub" => rest.len() == 1,
            "imul" => matches!(rest, [Register { .. }, Immediate { .. }]),
            _ => false,
        }
    }
}

fn append_checked(bytes: &mut Vec<u8>, at: u32, mut i: Decoded) -> Result<Decoded> {
    let pc = at
        .checked_add(u32::try_from(bytes.len())?)
        .context("RVA overflow")?;
    let encoded = encode::encode(&i)?;
    ensure!(
        encoded.field.is_none(),
        "unexpected relocatable instruction"
    );
    i.len = u8::try_from(encoded.bytes.len())?;
    let actual = decode_typed(&encoded.bytes, pc)?;
    ensure!(i == actual, "round trip failed at {pc:#x}: {i} vs {actual}");
    bytes.extend(encoded.bytes);
    Ok(actual)
}

/// Reduce one affine prefix and retain the flag-producing suffix and RET.
/// This does not move prologues, change a return address or allocate scratch registers.
pub fn plan(a: &Analyzer<'_>, entry: u32) -> Result<Decision> {
    use Decision::Skip;
    let Some(frame) = a.map().lookup(entry).filter(|f| f.range.begin_rva == entry) else {
        return Ok(Skip("missing_range"));
    };
    if !frame.unwind.as_ref().is_some_and(|u| {
        u.version == 1
            && u.prologue_size == 0
            && u.codes.is_empty()
            && u.chain.is_none()
            && u.handler_rva.is_none()
            && u.frame_offset == 0
    }) {
        return Ok(Skip("frame"));
    }
    let graph = a.at(entry)?;
    let [b] = graph.blocks.as_slice() else {
        return Ok(Skip("control_flow"));
    };
    if !graph.issues.is_empty()
        || !graph.unvisited.is_empty()
        || !b.edges.is_empty()
        || b.begin_rva != entry
        || b.end_rva != graph.range.end_rva
    {
        return Ok(Skip("incomplete"));
    }
    let [prefix @ .., last, ret] = b.instructions.as_slice() else {
        return Ok(Skip("short"));
    };
    if prefix.len() < 2 {
        return Ok(Skip("short"));
    }
    if ret.instruction.mnemonic != "ret"
        || ret.instruction.modifier.is_some()
        || !ret.instruction.operands.is_empty()
        || !pure(&last.instruction, true)
        || !prefix.iter().all(|p| pure(&p.instruction, false))
    {
        return Ok(Skip("effects_or_flags"));
    }
    let (f, point) = ir::lift_at_point(
        a,
        entry,
        StatePoint {
            rva: last.rva,
            phase: Phase::Before,
            location: Location::Rax,
        },
    )?;
    f.verify()?;
    if f.register_pressure()?.summary.would_require_spill {
        return Ok(Skip("spill_risk"));
    }
    let block = &f.blocks[&point.block];
    let Some(form) = Affine::form(
        &block.params,
        &block.definitions[..point.definitions],
        point.value,
    ) else {
        return Ok(Skip("non_affine"));
    };
    let Some(first) = form.select() else {
        return Ok(Skip("address_shape"));
    };
    let mut bytes = Vec::new();
    let selected = append_checked(&mut bytes, entry, first)?;
    let p = lowering::pattern(entry, &selected, false)?;
    ensure!(
        p.results.len() == 1
            && p.results.contains_key(&Location::Rax)
            && Affine::form(&p.params, &p.definitions, p.results[&Location::Rax]).as_ref()
                == Some(&form),
        "different re-lifted affine expression at {entry:#x}"
    );
    append_checked(&mut bytes, entry, last.instruction.clone())?;
    append_checked(&mut bytes, entry, ret.instruction.clone())?;
    let source_bytes = graph.range.end_rva - entry;
    if bytes.len() >= source_bytes as usize {
        return Ok(Skip("no_savings"));
    }
    Ok(Decision::Reduced(Body {
        entry,
        source_bytes,
        source_instructions: b.instructions.len(),
        sources: [
            prefix.iter().map(|l| l.rva).collect(),
            vec![last.rva],
            vec![ret.rva],
        ],
        bytes,
    }))
}

/// Plan independently with bounded parallelism. Keep source ordering and
/// propagate any verification failure instead of reporting it as a skip.
pub fn batch(a: &Analyzer<'_>, entries: &[u32], workers: usize) -> Result<Vec<Decision>> {
    ensure!((1..=64).contains(&workers), "workers must be in 1..=64");
    let chunk = entries.len().div_ceil(workers).max(1);
    std::thread::scope(|s| {
        let jobs = entries
            .chunks(chunk)
            .map(|group| {
                s.spawn(move || {
                    group
                        .iter()
                        .map(|&rva| plan(a, rva).with_context(|| format!("at {rva:#x}")))
                        .collect::<Result<Vec<_>>>()
                })
            })
            .collect::<Vec<_>>();
        let mut out = Vec::with_capacity(entries.len());
        for job in jobs {
            out.extend(
                job.join()
                    .map_err(|_| anyhow::anyhow!("batch worker panicked"))??,
            );
        }
        Ok(out)
    })
}

#[cfg(test)]
#[path = "../../../tests/unit/codegen/compact.rs"]
mod tests;
