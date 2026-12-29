//! Entry-reachable CFGs for split runtime chains. A discontinuous code
//! layout is *not* an executable interval. Decode each member separately.
use super::*;
use anyhow::ensure;

/// Maximum number of parent links from any member to its primary.
pub const MAX_CHAIN_DEPTH: usize = 16;
/// Bound the complete split inventory separately, including the primary.
/// Siblings do not deepen the unwind chain. All rows share one walk budget.
pub const MAX_SPLIT_ROWS: usize = 64;

// The split placement verifier can replay these exact register effects.
// Leave ordinary chain discovery and every other slot-only form unchanged.
fn split_slot(bytes: &[u8], pc: u32) -> Result<Decoded> {
    x64::decode_typed(bytes, pc).or_else(|error| {
        if let Ok(i) = x64::decode_slot(bytes, pc)
            && matches!(i.mnemonic, "read_cr8" | "write_cr8")
        {
            return Ok(i);
        }
        Err(error)
    })
}

fn member(rows: &[RuntimeFunction], pc: u32) -> Option<usize> {
    let i = rows.partition_point(|r| r.begin_rva <= pc).checked_sub(1)?;
    (pc < rows[i].end_rva).then_some(i)
}

impl Analyzer<'_> {
    fn split_depths(&self, rows: &[RuntimeFunction]) -> Result<()> {
        ensure!(
            (2..=MAX_SPLIT_ROWS).contains(&rows.len()),
            "invalid split chain size"
        );
        let mut depths = [0usize; MAX_SPLIT_ROWS];
        for (i, row) in rows.iter().enumerate() {
            let u = self
                .map
                .lookup(row.begin_rva)
                .filter(|f| f.range == *row)
                .and_then(|f| f.unwind.as_ref())
                .context("missing split owner")?;
            if i == 0 {
                ensure!(u.chain.is_none(), "expected split primary");
                continue;
            }
            let parent = u.chain.context("missing split parent")?;
            let idx = rows[..i]
                .iter()
                .position(|&r| r == parent)
                .context("invalid split parent")?;
            depths[i] = depths[idx] + 1;
            ensure!(depths[i] <= MAX_CHAIN_DEPTH, "split chain too deep");
        }
        Ok(())
    }

    /// Exclusive end of a read-only unwind record, including slot padding
    /// and either a child link or a verified GS handler and stack slot.
    /// Placement must additionally exclude loader changes to this span.
    pub fn split_unwind_end(&self, row: RuntimeFunction) -> Result<u32> {
        let u = self
            .map
            .lookup(row.begin_rva)
            .filter(|f| f.range == row)
            .and_then(|f| f.unwind.as_ref())
            .context("missing split unwind")?;
        // The GS descriptor is frame-relative and has no code ranges.
        // A scope table, even with a GS wrapper, needs separate rebinding.
        let trailer = if u.handler_rva.is_some() {
            ensure!(
                matches!(u.version, 1 | 2) && u.chain.is_none(),
                "split handler"
            );
            self.split_cookie_descriptor(row)?;
            8
        } else if u.chain.is_some() {
            12
        } else {
            0
        };
        let start = row.unwind_rva;
        let count = self.pe.read(start, 4)?[2];
        let len = crate::unwind::trailer_offset(count) + trailer;
        self.pe
            .readonly_data(start, len)
            .context("mutable split unwind")?;
        start
            .checked_add(u32::try_from(len)?)
            .context("split unwind overflow")
    }

    /// Recover a physical fallthrough which ordinary single-row discovery
    /// stopped at the end of the predecessor. This is only evidence inside
    /// a complete entry-reachable split graph. It never adds a caller.
    pub fn split_fallthrough(
        &self,
        g: &Graph,
        left: RuntimeFunction,
        right: RuntimeFunction,
    ) -> bool {
        let pc = right.begin_rva;
        if left.end_rva != pc
            || right.end_rva <= pc
            || !self
                .map
                .lookup(left.begin_rva)
                .is_some_and(|f| f.range == left)
            || !self.map.lookup(pc).is_some_and(|f| {
                f.range == right && f.unwind.as_ref().is_some_and(|u| u.chain.is_some())
            })
            || self
                .indirect_targets()
                .entries
                .range(pc..right.end_rva)
                .next()
                .is_some()
            || self.referenced_span(pc, right.end_rva).unwrap_or(true)
        {
            return false;
        }
        let n = g.blocks.partition_point(|b| b.end_rva < pc);
        let Some([block, next]) = g.blocks.get(n..n + 2) else {
            return false;
        };
        let Some(last) = block.instructions.last() else {
            return false;
        };
        block.begin_rva >= left.begin_rva
            && block.end_rva == pc
            && next.begin_rva == pc
            && last.rva.checked_add(u32::from(last.instruction.len)) == Some(pc)
            && matches!(last.instruction.flow, Flow::Next | Flow::Conditional)
            && block.edges.iter().any(|e| {
                e.from_rva == last.rva
                    && e.kind == EdgeKind::Fallthrough
                    && e.resolution == Resolution::Block
                    && e.target_rva == Some(i64::from(pc))
            })
    }

    /// A jump into an unindexed child can be reachable only after the
    /// primary walk visits an interior block of a different member. Use
    /// this evidence only on the complete, validated split graph. It
    /// cannot seed discovery or discharge alternate incoming transfers.
    pub fn split_direct_entry(&self, g: &Graph, child: RuntimeFunction) -> bool {
        let target = child.begin_rva;
        let owned = |mut row: RuntimeFunction| {
            for _ in 0..=MAX_CHAIN_DEPTH {
                let Some(member) = self.map.lookup(row.begin_rva).filter(|f| f.range == row) else {
                    return false;
                };
                let Some(u) = &member.unwind else {
                    return false;
                };
                match u.chain {
                    None => {
                        return row.begin_rva == g.range.begin_rva
                            && Some(row.unwind_rva) == g.range.unwind_rva;
                    }
                    Some(parent) if parent.end_rva <= row.begin_rva => row = parent,
                    _ => return false,
                }
            }
            false
        };
        if target <= g.range.begin_rva
            || target >= child.end_rva
            || child.end_rva > g.range.end_rva
            || !owned(child)
            || self
                .indirect_targets()
                .entries
                .range(target..child.end_rva)
                .next()
                .is_some()
            || self.referenced_span(target, child.end_rva).unwrap_or(true)
            || !g.blocks.iter().any(|b| b.begin_rva == target)
        {
            return false;
        }
        g.blocks.iter().any(|b| {
            let Some(loc) = b.instructions.last() else {
                return false;
            };
            let kind = match loc.instruction.flow {
                Flow::Jump => EdgeKind::Jump,
                Flow::Conditional => EdgeKind::Taken,
                _ => return false,
            };
            loc.instruction.direct_target() == Some(i64::from(target))
                && b.edges.iter().any(|e| {
                    e.from_rva == loc.rva
                        && e.kind == kind
                        && e.resolution == Resolution::Block
                        && e.target_rva == Some(i64::from(target))
                })
                && loc.rva.checked_add(loc.instruction.len.into()) == Some(b.end_rva)
                && self.map.lookup(b.begin_rva).is_some_and(|f| {
                    f.range != child && b.end_rva <= f.range.end_rva && owned(f.range)
                })
                && self
                    .pe
                    .rx_bytes(loc.rva, b.end_rva)
                    .and_then(|bytes| x64::decode_typed(bytes, loc.rva).ok())
                    .as_ref()
                    == Some(&loc.instruction)
        })
    }

    /// Validate retained bytes against each member's own boundaries. A gap
    /// at a row end is a suffix even when a later row has live blocks.
    /// No split-chain table or additional entry is inferred here.
    pub fn preserved_split_bytes(&self, g: &Graph, rows: &[RuntimeFunction]) -> Result<u32> {
        self.split_depths(rows)?;
        ensure!(
            g.range.begin_rva == rows[0].begin_rva
                && g.range.end_rva == rows[rows.len() - 1].end_rva
                && g.issues.is_empty()
                && g.origin == Origin::Runtime,
            "invalid split envelope"
        );
        let mut blocks = g.blocks.as_slice();
        let mut spans = g.unvisited.as_slice();
        let mut total = 0u32;
        let mut prior_end = g.range.begin_rva;
        for &row in rows {
            ensure!(
                row.begin_rva >= prior_end
                    && row.begin_rva < row.end_rva
                    && self
                        .map
                        .lookup(row.begin_rva)
                        .is_some_and(|f| f.range == row),
                "invalid split padding owner"
            );
            let (owned, rest) =
                blocks.split_at(blocks.partition_point(|b| b.begin_rva < row.end_rva));
            let (gaps, remaining) =
                spans.split_at(spans.partition_point(|s| s.begin_rva < row.end_rva));
            ensure!(
                owned.first().is_some_and(|b| b.begin_rva == row.begin_rva)
                    && owned.last().is_some_and(|b| b.end_rva <= row.end_rva),
                "split block outside padding owner"
            );
            let bytes = self.check_span_window(
                (row.into(), owned, gaps),
                true,
                true,
                &BTreeMap::new(),
                None,
            )?;
            for span in gaps {
                ensure!(
                    self.indirect_targets()
                        .entries
                        .range(span.begin_rva..span.end_rva)
                        .next()
                        .is_none(),
                    "address-taken split padding"
                );
            }
            total = total.checked_add(bytes).context("split padding overflow")?;
            prior_end = row.end_rva;
            blocks = rest;
            spans = remaining;
        }
        ensure!(
            blocks.is_empty() && spans.is_empty(),
            "unowned split padding"
        );
        Ok(total)
    }

    /// Joint direct-flow traversal of a primary followed by its split
    /// children, in increasing RVA order. Each parent must occur earlier.
    /// The range is an envelope only: blocks and unvisited spans belong
    /// exclusively to the supplied rows. No intervening bytes are decoded
    /// or classified as padding. The caller must prove complete membership,
    /// validate gaps and external transfers and verify frame operations.
    pub fn split_chain_graph(&self, rows: &[RuntimeFunction]) -> Result<Graph> {
        self.walk_split(rows, &BTreeSet::new(), x64::decode_typed)
    }

    /// As for contiguous chains, keep a breakpoint resume PC as a separate
    /// root, never a normal flow edge. The trap and entire continuation must
    /// belong to one row and rejoin an independently decoded instruction.
    pub fn split_chain_with_resumes(
        &self,
        rows: &[RuntimeFunction],
    ) -> Result<(Graph, BTreeSet<u32>)> {
        self.split_resumes(rows, x64::decode_typed)
    }

    /// A placement-only walk. Both passes must agree on all instruction
    /// boundaries and the caller must replay each ordered slot effect.
    pub fn split_chain_slots(&self, rows: &[RuntimeFunction]) -> Result<(Graph, BTreeSet<u32>)> {
        self.split_resumes(rows, split_slot)
    }

    fn split_resumes(
        &self,
        rows: &[RuntimeFunction],
        decode: fn(&[u8], u32) -> Result<Decoded>,
    ) -> Result<(Graph, BTreeSet<u32>)> {
        let graph = self.walk_split(rows, &BTreeSet::new(), decode)?;
        let mut resumes = BTreeSet::new();
        for gap in &graph.unvisited {
            let (lo, hi) = (gap.begin_rva, gap.end_rva);
            if !(1..=255).contains(&hi.saturating_sub(lo))
                || !rows.iter().any(|r| r.begin_rva < lo && hi <= r.end_rva)
            {
                continue;
            }
            let Ok(n) = graph.blocks.binary_search_by_key(&lo, |b| b.end_rva) else {
                continue;
            };
            if graph.blocks[n].instructions.last().is_some_and(|l| {
                l.instruction.flow == Flow::Trap
                    && l.instruction.mnemonic == "int3"
                    && l.instruction.len == 1
            }) && !self.referenced_span(lo, hi)?
                && self
                    .indirect_targets()
                    .entries
                    .range(lo..hi)
                    .next()
                    .is_none()
                && rejoins_decoded_block(&graph, self.pe.code(lo, hi)?, lo)
            {
                resumes.insert(lo);
                ensure!(resumes.len() <= 256, "split resume budget");
            }
        }
        if resumes.is_empty() {
            return Ok((graph, resumes));
        }
        // Repeat the full walk under the same joint instruction budget.
        // A resume cannot supply a missing child entry or shift a boundary.
        let next = self.walk_split(rows, &resumes, decode)?;
        {
            let mut replay = next.instructions();
            for original in graph.instructions() {
                ensure!(
                    replay
                        .find(|loc| loc.rva >= original.rva)
                        .is_some_and(|loc| loc.rva == original.rva
                            && loc.instruction == original.instruction),
                    "changed split resume decode"
                );
            }
        }
        Ok((next, resumes))
    }

    fn walk_split(
        &self,
        rows: &[RuntimeFunction],
        resumes: &BTreeSet<u32>,
        decode: fn(&[u8], u32) -> Result<Decoded>,
    ) -> Result<Graph> {
        self.split_depths(rows)?;
        let first = rows[0];
        let mut end = first.begin_rva;
        let mut version = None;
        let mut code = Vec::with_capacity(rows.len());
        for &row in rows {
            ensure!(
                end <= row.begin_rva && row.begin_rva < row.end_rva,
                "unordered split chain"
            );
            self.split_unwind_end(row)?;
            let u = self
                .map
                .lookup(row.begin_rva)
                .and_then(|f| f.unwind.as_ref())
                .context("missing split owner")?;
            ensure!(
                matches!(u.version, 1 | 2) && *version.get_or_insert(u.version) == u.version,
                "inconsistent split ownership"
            );
            code.push(
                self.pe
                    .rx_bytes(row.begin_rva, row.end_rva)
                    .context("missing immutable split code")?,
            );
            end = row.end_rva;
        }
        ensure!(
            !self
                .map
                .findings
                .iter()
                .any(|f| f.function_rva.is_some_and(|pc| member(rows, pc).is_some())),
            "split metadata finding"
        );

        // Derive cross-row roots from primary reachability only. Child
        // metadata grants ownership, never independent entry authority.
        let mut pending = BTreeSet::from([(0usize, first.begin_rva)]);
        for &pc in resumes {
            pending.insert((member(rows, pc).context("unowned split resume")?, pc));
        }
        let mut seen = BTreeSet::new();
        let mut roots = resumes.clone();
        let mut counts = vec![0usize; rows.len()];
        while let Some((i, pc)) = pending.pop_first() {
            if !seen.insert(pc) {
                continue;
            }
            ensure!(
                seen.len() <= SURVEY_INSTRUCTIONS,
                "split instruction budget"
            );
            counts[i] += 1;
            let offset = (pc - rows[i].begin_rva) as usize;
            let inst = decode(&code[i][offset..], pc)?;
            for (kind, dest) in successors(pc, &inst) {
                let Some(target) = dest else { continue };
                let target = u32::try_from(target)?;
                let Some(j) = member(rows, target) else {
                    ensure!(
                        !matches!(kind, EdgeKind::Fallthrough | EdgeKind::Continuation),
                        "split fallthrough outside members"
                    );
                    continue;
                };
                ensure!(
                    kind != EdgeKind::Call || target == first.begin_rva,
                    "call into split interior"
                );
                if i != j {
                    roots.insert(target);
                }
                pending.insert((j, target));
            }
        }
        ensure!(
            rows.iter().all(|r| seen.contains(&r.begin_rva)),
            "unreachable split member"
        );

        // Replay with the ordinary overlap and leader checks, limiting
        // each row to its share of the joint instruction budget. Splitting
        // per row also forces a leader on a physically adjacent transition.
        let index = self.discovery()?;
        let mut graph = Graph {
            range: CodeRange {
                end_rva: end,
                ..first.into()
            },
            origin: Origin::Runtime,
            exception: None,
            blocks: vec![],
            issues: vec![],
            unvisited: vec![],
        };
        for (i, &row) in rows.iter().enumerate() {
            let mut part = Graph {
                range: row.into(),
                origin: Origin::Runtime,
                exception: None,
                blocks: vec![],
                issues: vec![],
                unvisited: vec![],
            };
            part.walk(code[i], &self.map, Some(index), &roots, counts[i], decode);
            ensure!(
                part.issues.is_empty() && part.instructions().all(|l| seen.remove(&l.rva)),
                "conflicting split decode"
            );
            graph.blocks.extend(part.blocks);
            graph.unvisited.extend(part.unvisited);
        }
        ensure!(seen.is_empty(), "incomplete split decode");
        self.classify_edges(&mut graph, index);
        let starts: BTreeSet<_> = graph.blocks.iter().map(|b| b.begin_rva).collect();
        for edge in graph.blocks.iter_mut().flat_map(|b| &mut b.edges) {
            if let Some(target) = edge.target_rva.and_then(|t| u32::try_from(t).ok())
                && member(rows, target).is_some()
            {
                ensure!(starts.contains(&target), "missing split leader");
                edge.resolution = Resolution::Block;
                edge.target_owner_rva = None;
            } else {
                ensure!(
                    !matches!(
                        edge.resolution,
                        Resolution::Block
                            | Resolution::Undecoded
                            | Resolution::Invalid
                            | Resolution::InsideInstruction
                            | Resolution::RangeEnd
                    ),
                    "invalid split exit"
                );
            }
        }
        Ok(graph)
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_split_chain.rs"]
mod tests;
