//! Placement of a C scope table and its returning finally actions. Each
//! moved action retains its own unwind codes, independent entry and padding.
use super::*;
use crate::structural;

impl RangeCompiler<'_, '_> {
    pub(super) fn c_unwind_group(&self, entry: u32, u: &UnwindInfo) -> Result<CompiledRange> {
        let a = self.image_analyzer();
        let (layout, group) = self.structural_image().c_unwind_layout(entry)?;
        let dst = entry
            .checked_add(self.placement_delta()?)
            .context("C group overflow")?;
        // A transfer from a filter landing only moves the owner. The
        // checked filter and cleanup funclets retain their original RVAs.
        if group.actions.is_empty() {
            let body = self.emit_exception_layout(layout, u, dst)?;
            ensure!(
                body.fragment
                    .references
                    .iter()
                    .filter(|r| r.kind == "local_unwind")
                    .count()
                    == group.resumes.len(),
                "missing landing relocation"
            );
            return Ok(CompiledRange::Exception(Box::new(body)));
        }
        let ssa = layout.lift_exception_ssa()?;
        let (mut frag, allocation, frame) = self.emit_regions(
            &layout,
            ssa.blocks(),
            u,
            (Some(ssa.table().handler_rva), None, None, None),
            dst,
            None,
        )?;
        let (ssa, table) = ssa.into_regions();
        ssa.verify()?;
        let owner = a.map().lookup(entry).context("missing C owner")?.range;
        let mut sources = vec![owner];
        let mut runtime = vec![volcanica_core::unwind::RuntimeFunction {
            begin_rva: dst,
            end_rva: frag.end_rva,
            unwind_rva: 0,
        }];
        let mut funclets = BTreeMap::new();
        let mut xdata = frag.pending_unwind.take().context("missing C record")?;
        ensure!(
            frag.runtime.is_none()
                && frag.end_rva - dst == owner.end_rva - entry
                && table.relocated_unwind(dst)?.as_ref() == Some(&xdata)
                && frag
                    .references
                    .iter()
                    .filter(|r| r.kind == "local_unwind")
                    .count()
                    == group.resumes.len(),
            "invalid owner placement"
        );
        let first = usize::try_from(
            table
                .data_rva
                .checked_sub(owner.unwind_rva)
                .context("invalid C table")?,
        )? + 4;

        for (&pc, &(site, resume)) in &group.actions {
            let row = a.map().lookup(pc).context("missing action")?.range;
            ensure!(
                sources.last().is_some_and(|s| s.end_rva <= pc),
                "overlapping actions"
            );
            let mut graph = a.at(pc)?;
            graph.exception = None;
            let code = ir::lift_regions(&graph, BTreeSet::from([pc]))?;
            code.verify()?;
            let body = self.select_rethrow(&graph, code.blocks())?;
            let pad = pc.wrapping_sub(frag.end_rva) % 16;
            let start = frag
                .end_rva
                .checked_add(pad)
                .context("action alignment overflow")?;
            let end = start
                .checked_add(row.end_rva - pc)
                .context("action overflow")?;
            frag.bytes.extend(std::iter::repeat_n(0xcc, pad as usize));
            let base = frag.bytes.len();
            for b in body.blocks {
                ensure!(
                    b.begin_rva - pc == (frag.bytes.len() - base) as u32,
                    "gap in C action"
                );
                frag.bytes.extend(b.bytes());
            }
            ensure!(
                frag.bytes.len() - base + 1 == (end - start) as usize
                    && a.code_bytes(row.end_rva - 1, row.end_rva)? == [0xcc],
                "invalid action padding"
            );
            frag.bytes.push(0xcc);
            let mut fixed = 0;
            for loc in graph.instructions() {
                let old = loc.rva;
                let at = base + (old - pc) as usize;
                let new = start + (old - pc);
                let i = &loc.instruction;
                let bytes = &mut frag.bytes[at..at + usize::from(i.len)];
                let mut expected = i.clone();
                if old == site || i.flow == Flow::Call {
                    let (target, kind) = if old == site {
                        ensure!(
                            bytes.len() == 7 && bytes.starts_with(&[0x48, 0x8d, 0x15]),
                            "invalid unwind LEA"
                        );
                        (dst + (resume - entry), "local_unwind")
                    } else {
                        ensure!(bytes.len() == 5 && bytes[0] == 0xe8, "invalid unwind call");
                        (
                            u32::try_from(i.direct_target().context("invalid action call")?)?,
                            "external",
                        )
                    };
                    let delta =
                        i32::try_from(i64::from(target) - i64::from(new) - i64::from(i.len))?;
                    let off = bytes.len() - 4;
                    bytes[off..].copy_from_slice(&delta.to_le_bytes());
                    if old == site {
                        let Operand::Memory { displacement, .. } = &mut expected.operands[1] else {
                            bail!("lost unwind LEA")
                        };
                        *displacement = delta;
                    } else {
                        let v = volcanica_x64::decode_typed(bytes, new)?;
                        ensure!(
                            v.direct_target() == Some(i64::from(target)) && v.flow == Flow::Call,
                            "changed action call"
                        );
                        expected = v;
                    }
                    frag.references.push(structural::Reference {
                        source_rva: old,
                        relocated_rva: new,
                        target_rva: target,
                        kind,
                    });
                    frag.changed += 1;
                    fixed += 1;
                } else if i.flow == Flow::Conditional {
                    let v = volcanica_x64::decode_typed(bytes, new)?;
                    ensure!(
                        i.mnemonic == v.mnemonic
                            && i.direct_target() == Some(i64::from(row.end_rva - 7))
                            && v.direct_target() == Some(i64::from(end - 7)),
                        "changed action branch"
                    );
                    expected = v;
                }
                ensure!(
                    volcanica_x64::decode_typed(bytes, new)? == expected,
                    "changed action encoding"
                );
                frag.encoded += 1;
            }
            ensure!(fixed == 2, "incomplete C action");
            let mut named = false;
            for (n, s) in table
                .ranges
                .iter()
                .enumerate()
                .filter(|(_, s)| s.action == pc)
            {
                let pos = first + 16 * n + 8;
                ensure!(
                    s.landing_offset.is_none()
                        && xdata.get(pos..pos + 4) == Some(pc.to_le_bytes().as_slice()),
                    "invalid finally reference"
                );
                xdata[pos..pos + 4].copy_from_slice(&start.to_le_bytes());
                named = true;
            }
            ensure!(named, "unreferenced action");
            sources.push(row);
            runtime.push(volcanica_core::unwind::RuntimeFunction {
                begin_rva: start,
                end_rva: end,
                unwind_rva: 0,
            });

            frag.end_rva = end;
            funclets.insert(pc, code);
        }
        let xdata_rva = frag
            .end_rva
            .checked_next_multiple_of(4)
            .context("C record overflow")?;
        runtime[0].unwind_rva = xdata_rva;
        for r in &mut runtime[1..] {
            r.unwind_rva = xdata_rva
                .checked_add(u32::try_from(xdata.len())?)
                .context("action record overflow")?;
            xdata.extend(cfg::CUnwindGroup::ACTION_UNWIND);
        }
        ensure!(
            xdata_rva.checked_add(u32::try_from(xdata.len())?).is_some()
                && frag.bytes.len() == (frag.end_rva - dst) as usize,
            "invalid group extent"
        );
        let body = FixedBody {
            ssa,
            fragment: frag,
            allocation,
            frame,
            open_tables: layout.open_tables,
            declared_calls: layout.declared_calls,
            declared_jumps: layout.declared_jumps,
            landing_evidence: layout.landing_evidence,
            input_contract: None,
            paired_reads: vec![],
            paired_call_reads: vec![],
            aligned_contract: None,
            pinned_return: None,
            tails: vec![],
            stack_writes: vec![],
        };
        Ok(CompiledRange::Joined(Box::new(Joined {
            body,
            funclets,
            sources,
            runtime,
            xdata_rva,
            xdata,
        })))
    }
}
