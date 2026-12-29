//! Recover conditional Win64 call evidence for switch arms and chained
//! rows absent from the entry walk. These sites never enter the direct
//! caller index or grant initialization credit to the callee.
use super::*;

#[derive(Clone, Copy, Default)]
pub(super) struct Evidence {
    capacity: u32,
    written: Mask,
}

impl Evidence {
    fn meet(&mut self, other: Self) {
        self.capacity = self.capacity.min(other.capacity);
        self.written &= other.written;
    }

    fn covers(self, mask: Mask) -> bool {
        let slots = 4 + (Mask::BITS - mask.leading_zeros()).div_ceil(8);
        mask >> 96 == 0 && self.capacity >= slots * 8 && mask & !self.written == 0
    }
}

fn direct_call(pc: u32, code: &[u8], target: u32) -> bool {
    let [0xe8, a, b, c, d] = code else {
        return false;
    };
    pc.checked_add(5)
        .and_then(|next| next.checked_add_signed(i32::from_le_bytes([*a, *b, *c, *d])))
        == Some(target)
}

impl RangeCompiler<'_, '_> {
    pub(in crate::framed) fn recovered_call(&self, entry: u32, mask: Mask) -> bool {
        let calls = self.callers.home_calls.get_or_init(|| {
            let mut calls = BTreeMap::new();
            for &owner in &self.callers.home_candidates {
                // Unsupported layouts contribute no witnesses.
                let _ = self.collect_home_calls(owner, &mut calls);
            }
            calls
        });
        calls.get(&entry).is_some_and(|site| site.covers(mask))
    }

    fn collect_home_calls(&self, owner: u32, targets: &mut BTreeMap<u32, Evidence>) -> Result<()> {
        let a = self.image_analyzer();
        let image = self.structural_image();
        let rec = a.map().lookup(owner).context("missing caller record")?;
        let u = rec.unwind.as_ref().context("missing caller unwind")?;
        let mut checked_cookie = None;
        let (layout, limit) = if u.chain.is_some() {
            self.chained_caller(rec.range)?
        } else if u.handler_rva.is_none() {
            // Replay a dispatch that needs the full fixed-layout analysis.
            // A disconnected region is not a predecessor of the entry.
            let layout = image.fixed_layout(owner).or_else(|_| {
                let (layout, resumes) = image.chained_layout(&[rec.range])?;
                ensure!(resumes.is_empty(), "alternate switch entry");
                Ok::<_, anyhow::Error>(layout)
            })?;
            ensure!(
                layout
                    .inherited_roots(&[rec.range], &BTreeSet::new())
                    .is_empty()
                    && layout.open_tables.is_empty()
                    && layout.terminal_site().is_none(),
                "open caller dispatch"
            );
            (layout, u32::MAX)
        } else if a.region_cookie_handler(rec.range).is_ok() {
            let (body, resumes) = image.chained_layout(&[rec.range])?;
            ensure!(
                resumes.is_empty() && !body.has_region_roots(),
                "alternate cookie entry"
            );
            (body, u32::MAX)
        } else {
            // Use the same validated handler and GS setup as placement.
            // Do not seed catch continuations with a fabricated call state.
            let (layout, resumes, proof) = image.eh_layout(rec.range, true)?;
            ensure!(
                resumes.is_empty()
                    && proof.scopes.continuations.is_empty()
                    && proof.fh3.is_none()
                    && u.handler_rva == Some(proof.handler_rva)
                    && layout.inherited_roots(&[rec.range], &resumes).is_empty()
                    && layout.open_tables.is_empty()
                    && layout.terminal_site().is_none(),
                "alternate EH caller entry"
            );
            let c = proof.cookie.context("missing EH caller cookie")?;
            checked_cookie = Some(c);
            (layout, c.slot)
        };
        let g = layout.graph();
        let start = g.range.begin_rva;
        let primary = a.map().lookup(start).context("missing primary caller")?;
        let u = primary.unwind.as_ref().context("missing primary unwind")?;
        let body = start
            .checked_add(u.prologue_size.into())
            .context("caller prefix overflow")?;
        ensure!(
            body <= primary.range.end_rva
                && g.issues.is_empty()
                && !g.edges().any(|e| e.kind != EdgeKind::Call
                    && (e.resolution == Resolution::Indirect
                        || (e.resolution == Resolution::Block
                            && e.target_rva.is_none_or(|pc| pc < i64::from(body))))),
            "alternate stack setup"
        );
        let (frame, limit) = if let Some(c) = checked_cookie {
            (
                joined::checked_cookie_frame(a, g, u, None, primary.range, c)?,
                limit,
            )
        } else if u.handler_rva.is_some() {
            let cookie = a.region_cookie_handler(primary.range)?;
            (joined::cookie_frame(a, g, u, None)?, limit.min(cookie.slot))
        } else {
            (homes::linear(g, u, None)?, limit)
        };
        let (capacity, sites) = outgoing_in_frame(g, None, frame, body)?;
        let capacity = capacity.min(limit);
        for e in g
            .edges()
            .filter(|e| e.kind == EdgeKind::Call && e.from_rva >= body)
        {
            let Some(direct) = e.target_rva.and_then(|t| u32::try_from(t).ok()) else {
                continue;
            };
            let Some(code) = e
                .from_rva
                .checked_add(5)
                .and_then(|end| a.rx_code_bytes(e.from_rva, end))
            else {
                continue;
            };
            if !direct_call(e.from_rva, code, direct) {
                continue;
            }
            let entry = if let Some(end) = image.forwarded_entry(direct) {
                let Some(stub) = direct
                    .checked_add(5)
                    .and_then(|next| a.rx_code_bytes(direct, next))
                else {
                    continue;
                };
                if !binding::single_relay(direct, stub, end) {
                    continue;
                }
                end
            } else {
                direct
            };
            if (start..g.range.end_rva).contains(&entry)
                || !a
                    .map()
                    .lookup(entry)
                    .is_some_and(|r| r.range.begin_rva == entry)
                || [direct, entry].iter().any(|pc| {
                    a.map().exports.contains_key(pc)
                        || a.map().headers.entry_rva == *pc
                        || self.callers.alternate.contains(pc)
                })
            {
                continue;
            }
            // An unknown stack state invalidates all recovered evidence
            // for this destination, including a previously seen good site.
            let site = match sites.get(&e.from_rva) {
                Some(&Some(written)) => Evidence { capacity, written },
                _ => Evidence::default(),
            };
            targets
                .entry(entry)
                .and_modify(|old| old.meet(site))
                .or_insert(site);
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/arguments_home_calls.rs"]
mod tests;
