//! Dynamic observations select questions only. Recompute static output sets
//! from unconstrained inputs without callbacks or earlier review results.
use super::*;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::framed) struct Evidence<'a> {
    pub demand: bool,
    pub paired_reads: Option<&'a BTreeSet<u32>>,
    pub probe: Option<(u32, &'a CallbackContract)>,
    pub callbacks: &'a [CallbackContract],
    pub verified: Option<&'a BTreeMap<u32, WriteReview>>,
}

/// Disjoint byte sets. Argument numbers are one-based in the public report.
#[derive(Debug, Default, Serialize, PartialEq, Eq)]
pub struct WriteReview {
    pub always: Bytes,
    pub eax_zero: Bytes,
    pub eax_nonzero: Bytes,
    pub unverified: Bytes,
    pub visits: usize,
    pub opaque_helpers: usize,
    pub stop: Option<String>,
}

fn intersection(paths: &[&Bytes], byte: Pointer) -> bool {
    !paths.is_empty() && paths.iter().all(|p| p.contains(&byte))
}

type Alternative = (Option<u64>, bool, Bytes, Option<(Predicate, bool)>);

impl WriteReview {
    fn classify(&mut self, summary: &Summary, candidates: &Bytes) {
        let mut zeros = Vec::new();
        let mut errors = Vec::new();
        for (key, writes) in &summary.cases {
            if key.is_none_or(|v| v as u32 == 0) {
                zeros.push(writes);
            }
            if key.is_none_or(|v| v as u32 != 0) {
                errors.push(writes);
            }
        }
        zeros.extend(summary.zero_eax.as_ref());
        errors.extend(summary.nonzero.as_ref());
        for &(arg, offset) in candidates {
            let byte = (arg - 1, offset);
            let z = intersection(&zeros, byte);
            let e = intersection(&errors, byte);
            let group = if (z || e) && (zeros.is_empty() || z) && (errors.is_empty() || e) {
                &mut self.always
            } else if z {
                &mut self.eax_zero
            } else if e {
                &mut self.eax_nonzero
            } else {
                &mut self.unverified
            };
            group.insert((arg, offset));
        }
    }

    pub(super) fn apply(&self, cases: &mut Vec<Alternative>, stack: &[Option<i32>; 16]) -> bool {
        let mut changed = false;
        let mut split = Vec::new();
        for (value, nonzero, writes, fact) in cases.iter_mut() {
            let extend = |b: &mut Bytes, extra: &Bytes| {
                let n = b.len();
                b.extend(
                    extra
                        .iter()
                        .filter(|&&(arg, _)| stack[usize::from(arg - 1)].is_some())
                        .map(|&(arg, off)| (arg - 1, off)),
                );
                b.len() != n
            };
            changed |= extend(writes, &self.always);
            if let Some(v) = value {
                changed |= extend(
                    writes,
                    if *v as u32 == 0 {
                        &self.eax_zero
                    } else {
                        &self.eax_nonzero
                    },
                );
            } else if *nonzero {
                changed |= extend(writes, &self.eax_nonzero);
            } else if *fact == Some((Predicate::eax_zero(), true)) {
                changed |= extend(writes, &self.eax_zero);
            } else if fact.is_none() && !(self.eax_zero.is_empty() && self.eax_nonzero.is_empty()) {
                // Keep both possible outcomes. EAX==0 says nothing about high RAX.
                let mut nz = writes.clone();
                let added = extend(&mut nz, &self.eax_nonzero) | extend(writes, &self.eax_zero);
                if added {
                    *fact = Some((Predicate::eax_zero(), true));
                    split.push((None, true, nz, None));
                    changed = true;
                }
            }
        }
        cases.extend(split);
        changed
    }
}

pub(in crate::framed) fn review(
    image: &Analyzer<'_>,
    entry: u32,
    candidates: &Bytes,
) -> WriteReview {
    let mut report = ReadProof::default();
    let mut solver = Solver {
        bodies: None,
        image,
        report: &mut report,
        refine: true,
        origins: true,
        focused: true,
        projected: true,
        sources: true,
        conditional: true,
        effects: true,
        partitioned: true,
        reviewing: true,
        relational: false,
        focus: None,
        targeted: false,
        verified: None,
        probe: None,
        recursive: BTreeMap::new(),
        callbacks: &[],
        cache: BTreeMap::new(),
        terminating: BTreeMap::new(),
        active: BTreeSet::new(),
        budget: 180000,
    };
    let summary = solver.summary(entry, Inputs::default());
    let mut review = WriteReview {
        visits: report.visits,
        opaque_helpers: report.opaque_helpers.len(),
        ..Default::default()
    };
    if let Some((_, reason)) = report.opaque_helpers.iter().find(|(at, _)| *at == entry) {
        review.stop = Some(reason.clone());
    } else if summary.cases.is_empty() && summary.nonzero.is_none() && summary.zero_eax.is_none() {
        review.stop = Some("no modeled return".into());
    }
    if review.stop.is_some() {
        review.unverified = candidates.clone();
    } else {
        review.classify(&summary, candidates);
    }
    review
}

/// Forward REP STOSQ under the Windows ABI (DF clear). Only credit a
/// contiguous write, never a value. No branch may skip the tail or middle.
pub(super) fn aligned_fill(path: &Path, body: &[cfg::Located]) -> Option<(Pointer, i32)> {
    let ops = body.get(..15)?;
    let (arg, off) = path.data.regs[1]?;
    if arg != STACK && arg >= 16 {
        return None;
    }
    let len = path.data.status.constant(0)? as u32;
    if !(16..=1024).contains(&len) {
        return None;
    }
    let r = |name, bits| Register { name, bits };
    let mem = |base, displacement, bits| Memory {
        base: Some(base),
        index: None,
        segment: None,
        address_bits: 64,
        scale: 1,
        displacement,
        bits,
    };
    let op = |n: usize| &ops[n].instruction;
    let [_, pattern @ Register { bits: 64, .. }] = op(0).operands.as_slice() else {
        return None;
    };
    let [tmp @ Register { bits: 32, .. }, _] = op(1).operands.as_slice() else {
        return None;
    };
    let [wide @ Register { name, bits: 64 }, _] = op(2).operands.as_slice() else {
        return None;
    };
    if reg_num(*tmp)? != reg_num(*wide)? || matches!(reg_num(*tmp)?, 0 | 1 | 4 | 7) {
        return None;
    }
    let binary = |n, m, a, b| op(n).mnemonic == m && op(n).operands == [a, b];
    let imm = |n, m, a, value: u64| matches!(op(n).operands.as_slice(),[dst,src @ Immediate{..}] if *dst==a && op(n).mnemonic==m && path.operand(*src)==Some(value));
    let eax = r("eax", 32);
    let ecx = r("ecx", 32);
    let rcx = r("rcx", 64);
    if !ops.iter().all(|l| l.instruction.flow == Flow::Next)
        || ops[..14].iter().any(|l| l.instruction.modifier.is_some())
        || !binary(0, "mov", mem("rcx", 0, 64), *pattern)
        || !binary(1, "mov", *tmp, eax)
        || !binary(2, "add", *wide, rcx)
        || !imm(3, "add", *wide, 8)
        || !binary(4, "mov", mem(name, -16, 64), *pattern)
        || !binary(5, "lea", *wide, mem("rcx", 8, 0))
        || !imm(6, "and", *wide, !7)
        || !binary(7, "sub", rcx, *wide)
        || !binary(8, "add", eax, ecx)
        || !(imm(9, "and", eax, !7) || imm(9, "and", eax, u64::from(!7u32)))
        || !imm(10, "shr", eax, 3)
        || !binary(11, "mov", ecx, eax)
        || !binary(12, "mov", r("rdi", 64), *wide)
        || !binary(13, "mov", r("rax", 64), *pattern)
        || op(14).mnemonic != "stosq"
        || op(14).modifier != Some("rep")
        || op(14).len != 3
        || !op(14).operands.is_empty()
    {
        return None;
    }
    // The first and last qwords bracket the aligned middle. ECX holds
    // -delta modulo 2^32 before the add. Check all possible pointer residues.
    for residue in 0..8 {
        let delta = 8 - residue;
        let count = ((len - delta) & !7) >> 3;
        let end = delta + 8 * count;
        if delta > 8 || end < len - 8 || end > len {
            return None;
        }
    }
    Some(((arg, off), len as i32))
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/outputs_paths_reviewed.rs"]
mod tests;
