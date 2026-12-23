use std::collections::BTreeMap;

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};

use crate::pe::{Headers, Pe};
use crate::unwind::{self, Operation, RuntimeFunction, UnwindInfo};
use crate::x64::{self, Instruction};

const SCHEMA: &str = "volcanica.identity.x64.v1";

#[derive(Debug, Serialize, Deserialize)]
pub struct ImageMap {
    pub schema: String,
    pub sha256: String,
    pub headers: Headers,
    pub exports: BTreeMap<u32, Vec<String>>,
    pub functions: Vec<Function>,
    pub gaps: Vec<Gap>,
    pub findings: Vec<Finding>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Function {
    pub range: RuntimeFunction,
    pub original_rva: u32,
    pub unwind: Option<UnwindInfo>,
    pub instructions: Vec<Instruction>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Gap {
    pub begin_rva: u32,
    pub end_rva: u32,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Finding {
    pub function_rva: Option<u32>,
    pub at_rva: u32,
    pub reason: String,
}

impl ImageMap {
    /// Keep recoverable failures on individual functions. Reject ambiguous lookup tables.
    pub fn analyze(bytes: &[u8]) -> Result<Self> {
        Self::analyze_inner(bytes, false)
    }

    pub(crate) fn analyze_inner(bytes: &[u8], survey: bool) -> Result<Self> {
        let pe = Pe::parse(bytes)?;
        let mut findings = Vec::new();
        let exports = match pe.exports() {
            Ok(names) => names,
            Err(e) => {
                findings.push(Finding {
                    function_rva: None,
                    at_rva: 0,
                    reason: format!("exports unavailable: {e:#}"),
                });
                BTreeMap::new()
            }
        };
        let mut functions = Vec::new();
        let entry = pe.headers.entry_rva;
        if entry != 0 && !pe.headers.section(entry).is_some_and(|s| s.executable) {
            findings.push(Finding {
                function_rva: None,
                at_rva: entry,
                reason: "entry point outside executable sections".into(),
            });
        }
        if let Some((rva, size)) = pe.directory(3)? {
            ensure!(
                rva.is_multiple_of(4) && size.is_multiple_of(12),
                "unaligned or partial RUNTIME_FUNCTION table at {rva:#x}, size {size}"
            );
            ensure!(
                size / 12 <= if survey { 1_000_000 } else { 500_000 },
                "exception directory exceeds analysis limit"
            );
            let table = pe.read(rva, size as usize).context(
                "reading exception directory: runtime ranges unavailable from file bytes",
            )?;
            let mut previous_end = 0;
            let mut previous_start = 0;
            // Bound expansion even for pathological files that share a large unwind record.
            let mut budget: usize = if survey { 12_000_000 } else { 4_000_000 };
            for (index, row) in table.as_chunks::<12>().0.iter().enumerate() {
                let range = RuntimeFunction::read(row);
                let start = range.begin_rva;
                // A reversed interval supplies no usable extent or unwind
                // evidence. Only the offline inventory can omit it. Never
                // advance or reset the live overlap check on such a row.
                if survey {
                    ensure!(start >= previous_start, "unsorted runtime row #{index}");
                    previous_start = start;
                    if start > range.end_rva
                        && [start, range.end_rva]
                            .iter()
                            .all(|&at| pe.headers.section(at).is_some_and(|s| s.executable))
                    {
                        findings.push(Finding {
                            function_rva: None,
                            at_rva: rva + 12 * index as u32,
                            reason: "reversed runtime row excluded from survey".into(),
                        });
                        continue;
                    }
                }
                // Some linkers emit zero-length records beside real functions.
                // No byte belongs to such a row. Preserve the previous nonempty
                // end so a placeholder cannot conceal overlapping live ranges.
                if survey && start == range.end_rva && start <= pe.headers.image_size {
                    findings.push(Finding {
                        function_rva: None,
                        at_rva: rva + 12 * index as u32,
                        reason: "empty runtime row excluded from survey".into(),
                    });
                    continue;
                }
                ensure!(
                    start >= previous_end
                        && start < range.end_rva
                        && range.end_rva <= pe.headers.image_size,
                    "invalid, unsorted or overlapping runtime function #{index} at {start:#x}..{:#x}",
                    range.end_rva
                );
                previous_end = range.end_rva;
                let mut function = Function {
                    range,
                    original_rva: start,
                    unwind: None,
                    instructions: Vec::new(),
                };
                if let Err((at_rva, reason)) = function.inspect(&pe) {
                    findings.push(Finding {
                        function_rva: Some(start),
                        at_rva,
                        reason,
                    });
                }
                let cost = function.instructions.len()
                    + function
                        .unwind
                        .as_ref()
                        .map_or(0, |u| u.codes.len() + u.epilogues.len());
                budget = budget
                    .checked_sub(cost)
                    .context("instruction/unwind analysis limit exceeded")?;
                functions.push(function);
            }
        } else {
            findings.push(Finding {
                function_rva: None,
                at_rva: entry,
                reason: "no exception directory, runtime function boundaries unknown".into(),
            });
        }
        let gaps = executable_gaps(&pe.headers, &functions);
        Ok(Self {
            schema: SCHEMA.into(),
            sha256: crate::sha256(bytes),
            headers: pe.headers,
            exports,
            functions,
            gaps,
            findings,
        })
    }

    /// Read a previously captured identity map without needing the original executable.
    pub fn from_json(bytes: &[u8]) -> Result<Self> {
        let mut map: Self = serde_json::from_slice(bytes)?;
        // The project rename changed the prefix only. Keep version checks strict.
        if map.schema == "volcanca.identity.x64.v1" {
            map.schema = SCHEMA.into();
        }
        ensure!(map.schema == SCHEMA, "unsupported sidecar schema");
        ensure!(
            map.sha256.len() == 64 && map.sha256.bytes().all(|b| b.is_ascii_hexdigit()),
            "invalid image digest"
        );
        let mut end = 0;
        for f in &map.functions {
            let r = f.range;
            ensure!(
                r.begin_rva >= end
                    && r.begin_rva < r.end_rva
                    && r.end_rva <= map.headers.image_size
                    && f.original_rva == r.begin_rva,
                "invalid identity range at {:#x}",
                r.begin_rva
            );
            end = r.end_rva;
            let mut instruction_end = r.begin_rva;
            for inst in &f.instructions {
                ensure!((1..=15).contains(&inst.len), "invalid instruction length");
                instruction_end = instruction_end
                    .checked_add(inst.len.into())
                    .context("instruction RVA wraps")?;
                ensure!(
                    instruction_end <= end,
                    "instruction extends beyond function"
                );
            }
        }
        Ok(map)
    }

    pub fn lookup(&self, rva: u32) -> Option<&Function> {
        let i = self.functions.partition_point(|f| f.range.begin_rva <= rva);
        let function = self.functions.get(i.checked_sub(1)?)?;
        (rva < function.range.end_rva).then_some(function)
    }

    pub fn names(&self, rva: u32) -> &[String] {
        self.exports.get(&rva).map_or(&[], Vec::as_slice)
    }

    pub fn to_rva(&self, address: u64, base: u64) -> Option<u32> {
        let rva = u32::try_from(address.checked_sub(base)?).ok()?;
        (rva < self.headers.image_size).then_some(rva)
    }
}

impl Function {
    /// Does the entire recorded range have a contiguous representation in
    /// one section on disk? This is independent of ISA and unwind support.
    pub fn has_file_bytes(&self, headers: &Headers) -> bool {
        let r = self.range;
        headers.section(r.begin_rva).is_some_and(|s| {
            r.end_rva > r.begin_rva && r.end_rva - s.rva <= s.size().min(s.file_size)
        })
    }

    fn inspect(&mut self, pe: &Pe<'_>) -> Result<(), (u32, String)> {
        let r = self.range;
        let bytes = pe
            .code(r.begin_rva, r.end_rva)
            .map_err(|e| (r.begin_rva, format!("{e:#}")))?;
        let info = unwind::decode(pe, r).map_err(|e| (r.unwind_rva, format!("{e:#}")))?;
        let prologue = &bytes[..usize::from(info.prologue_size)];
        let info = self.unwind.insert(info);
        if let Some(parent) = info.chain {
            unwind_parents(pe, r, parent)
                .map_err(|e| (r.unwind_rva, format!("unwind chain: {e:#}")))?;
        }
        let mut offset = 0;
        let mut boundaries = [false; 256];
        // Fragments may describe saves already in effect at entry.
        boundaries[0] = info.prologue_size == 0 || info.chain.is_some();
        while offset < prologue.len() {
            let at = r.begin_rva + offset as u32;
            let inst = x64::decode(&prologue[offset..], at)
                .map_err(|e| (at, format!("prologue +{offset:#x}: {e}")))?;
            offset += usize::from(inst.len);
            boundaries[offset] = true;
            self.instructions.push(inst);
        }
        for code in &info.codes {
            if !matches!(code.op, Operation::MachineFrame { .. })
                && !boundaries[code.end_offset as usize]
            {
                return Err((
                    r.begin_rva + u32::from(code.end_offset),
                    format!(
                        "unwind offset {:#x} does not end an instruction",
                        code.end_offset
                    ),
                ));
            }
        }
        Ok(())
    }
}

pub(crate) fn unwind_parents(
    pe: &Pe<'_>,
    root: RuntimeFunction,
    mut parent: RuntimeFunction,
) -> Result<Vec<(RuntimeFunction, UnwindInfo)>> {
    let mut visited = vec![root.unwind_rva];
    let mut parents = Vec::new();
    loop {
        ensure!(visited.len() < 32, "more than 32 records");
        ensure!(
            !visited.contains(&parent.unwind_rva),
            "cycle at {:#x}",
            parent.unwind_rva
        );
        visited.push(parent.unwind_rva);
        pe.code(parent.begin_rva, parent.end_rva)?;
        let info = unwind::decode(pe, parent)?;
        let next = info.chain;
        parents.push((parent, info));
        match next {
            Some(next) => parent = next,
            None => return Ok(parents),
        }
    }
}

// A gap can contain alignment padding, data, or leaf code. Never invent a function.
fn executable_gaps(headers: &Headers, functions: &[Function]) -> Vec<Gap> {
    let mut gaps = Vec::new();
    for s in headers.sections.iter().filter(|s| s.executable) {
        let end = s.rva + s.size().min(s.file_size);
        let mut cursor = s.rva;
        // Even malformed cross-section ranges claim their intersection with this section.
        let first = functions.partition_point(|f| f.range.end_rva <= s.rva);
        for f in &functions[first..] {
            if f.range.begin_rva >= end {
                break;
            }
            if cursor < f.range.begin_rva {
                gaps.push(Gap {
                    begin_rva: cursor,
                    end_rva: f.range.begin_rva,
                });
            }
            cursor = f.range.end_rva.min(end);
        }
        if cursor < end {
            gaps.push(Gap {
                begin_rva: cursor,
                end_rva: end,
            });
        }
    }
    gaps
}
