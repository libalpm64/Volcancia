//! Instruction inventory for static inspection only. Never supply partial
//! instructions or opaque boundaries to SSA, discovery or relocation.
use super::*;
use anyhow::ensure;

/// A length-proven instruction with no assumed semantics. Terminates the
/// current path: no successor, register, flag or memory fact flows through it.
#[derive(Debug, Serialize)]
pub struct UnknownEffect {
    pub rva: u32,
    pub len: u8,
    pub kind: &'static str,
}

/// Disjoint file-byte classifications. A decoded instruction is not a
/// lifting or relocation proof. Unknown effects are deliberately absent
/// from all blocks, and a transfer to one remains unresolved.
#[derive(Debug, Serialize)]
pub struct PartialAnalysis {
    pub range: CodeRange,
    pub blocks: Vec<Block>,
    pub unknown: Vec<UnknownEffect>,
    pub issues: Vec<Issue>,
    pub unvisited: Vec<Span>,
}

impl PartialAnalysis {
    pub fn known_bytes(&self) -> u32 {
        self.blocks.iter().map(|b| b.end_rva - b.begin_rva).sum()
    }

    pub fn known_count(&self) -> usize {
        self.blocks.iter().map(|b| b.instructions.len()).sum()
    }

    pub fn unknown_bytes(&self) -> u32 {
        self.unknown.iter().map(|i| u32::from(i.len)).sum()
    }

    pub fn unknown_count(&self) -> usize {
        self.unknown.len()
    }

    pub fn unvisited_bytes(&self) -> u32 {
        self.unvisited.iter().map(|s| s.end_rva - s.begin_rva).sum()
    }
}

// Only exact, complete encodings. No prefix stripping, resynchronization,
// or generic inference from the opcode map. This is a length classifier,
// not an extension of the typed decoder.
fn boundary(bytes: &[u8], rva: u32) -> Option<UnknownEffect> {
    let (len, kind) = match bytes {
        [0xf3, 0x6c..=0x6f, ..] => (2, "repeat_port_io"),
        [0x66, 0xf3, 0x6d | 0x6f, ..] | [0xf3, 0x66, 0x6d | 0x6f, ..] => (3, "repeat_port_io"),
        [0x0f, op @ (0x20..=0x23), m @ 0xc0..=0xff, ..]
        | [0x40..=0x4f, 0x0f, op @ (0x20..=0x23), m @ 0xc0..=0xff, ..] => {
            let rex = if bytes[0] == 0x0f { 0 } else { bytes[0] };
            let reg = ((m >> 3) & 7) | ((rex & 4) << 1);
            let kind = match op {
                0x20 | 0x22 if matches!(reg, 0 | 2 | 3 | 4 | 8) => "control_register",
                0x21 | 0x23 if matches!(reg, 0..=3 | 6 | 7) => "debug_register",
                _ => return None,
            };
            (3 + u8::from(rex != 0), kind)
        }
        _ => {
            let i = x64::decode_slot(bytes, rva).ok()?;
            if !i.is_system_effect() {
                return None;
            }
            (i.len, i.mnemonic)
        }
    };
    Some(UnknownEffect { rva, len, kind })
}

impl Analyzer<'_> {
    /// Keep each inventoried range separate, including chained rows.
    /// Only a valid entry, directly witnessed targets, and independently
    /// discovered table roots can start a fragment. No linear gap sweep.
    pub fn partial_analysis(&self, entry: u32) -> Result<PartialAnalysis> {
        let index = self.discovery()?;
        let (range, origin, mut roots) = if let Some(f) = self.map.lookup(entry) {
            (CodeRange::from(f.range), Origin::Runtime, BTreeSet::new())
        } else {
            let c = index.lookup(entry).context("missing partial entry")?;
            (c.range, c.origin, c.table_roots.clone())
        };
        ensure!(
            entry == range.begin_rva,
            "partial analysis needs exact entry"
        );
        let bytes = self.pe.code(entry, range.end_rva)?;
        for &pc in index.incoming.range(entry..range.end_rva) {
            ensure!(roots.len() < SURVEY_INSTRUCTIONS, "partial root budget");
            roots.insert(pc);
        }
        let graph = self.walk_from(range, origin, Some(index), &roots, SURVEY_INSTRUCTIONS);
        Self::classify_partial(graph, bytes)
    }

    fn classify_partial(mut graph: Graph, bytes: &[u8]) -> Result<PartialAnalysis> {
        let range = graph.range;
        ensure!(
            graph.instructions().count() + graph.issues.len() <= SURVEY_INSTRUCTIONS,
            "partial instruction budget"
        );
        let mut unknown = Vec::new();
        let mut issues = Vec::new();
        let mut unvisited = Vec::new();
        graph.issues.sort_by_key(|i| i.at_rva);
        let mut stops = graph.issues.into_iter().peekable();
        for gap in graph.unvisited {
            let mut at = gap.begin_rva;
            while stops.peek().is_some_and(|i| i.at_rva < gap.end_rva) {
                let issue = stops.next().unwrap();
                let pc = issue.at_rva;
                // A competing decode or branch inside an instruction is
                // ambiguous even when its own first bytes look familiar.
                ensure!(at <= pc, "conflicting partial instruction boundary");
                let start = (pc - range.begin_rva) as usize;
                // A later backwards edge may decode successfully but
                // overlap an instruction already reached from entry.
                ensure!(
                    x64::decode_typed(&bytes[start..], pc).is_err(),
                    "conflicting partial decode"
                );
                let Some(effect) = boundary(&bytes[start..], pc) else {
                    issues.push(issue);
                    continue;
                };
                let end = pc
                    .checked_add(effect.len.into())
                    .context("partial RVA overflow")?;
                ensure!(end <= gap.end_rva, "overlapping partial instruction");
                if at < pc {
                    unvisited.push(Span {
                        begin_rva: at,
                        end_rva: pc,
                    });
                }
                at = end;
                unknown.push(effect);
            }
            if at < gap.end_rva {
                unvisited.push(Span {
                    begin_rva: at,
                    end_rva: gap.end_rva,
                });
            }
        }
        ensure!(stops.next().is_none(), "conflicting partial target");
        Ok(PartialAnalysis {
            range,
            blocks: graph.blocks,
            unknown,
            issues,
            unvisited,
        })
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_partial.rs"]
mod tests;
