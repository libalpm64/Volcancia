//! A later proof can locate a load that looked like an unknown pointer
//! when memory SSA was built. Query each newly located byte at the read,
//! without moving the load or changing optimizer-visible memory facts.
use super::*;
use crate::ir::{RangeTag, flow::copies::Origin, optimize::memory_flow::Address};
use serde_json::{Value as Json, json};

fn addr(rva: u32) -> String {
    format!("{rva:#x}")
}

#[derive(Default)]
pub(in crate::ir) struct Origins {
    pub(in crate::ir) report: Json,
    pub(in crate::ir::flow) bindings: BTreeMap<Value, (Type, Source)>,
}

#[derive(Clone, Copy, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(in crate::ir::flow) enum Source {
    EntryStack { offset: i64 },
    Parameter { location: Location, ssa: Value },
    Constant { bits: u64 },
}

const MAX_READS: usize = 32;
const WORK: usize = 1_000_000;

#[derive(Default)]
struct Lane {
    entry: bool,
    stores: BTreeSet<(u32, Value, u8)>,
    stops: BTreeSet<(u32, &'static str)>,
}

impl Lane {
    fn original(&self) -> bool {
        self.entry && self.stores.is_empty() && self.stops.is_empty()
    }
}

struct Read<'a> {
    at: u32,
    position: usize,
    d: &'a Definition,
    offset: i64,
    header: u32,
}

fn lanes(bits: u8) -> impl Iterator<Item = usize> {
    (0..8).filter(move |&i| bits & (1 << i) != 0)
}

fn stop(bytes: &mut [Lane], mask: u8, site: u32, why: &'static str) {
    for i in lanes(mask) {
        bytes[i].stops.insert((site, why));
    }
}

fn charge(remaining: &mut usize) -> Option<()> {
    *remaining = remaining.checked_sub(1)?;
    Some(())
}

impl Read<'_> {
    fn binding(&self, ix: &Index<'_>, bytes: &[Lane], copies: &mut Copies<'_>) -> Option<Source> {
        if bytes.iter().all(Lane::original) {
            return Some(Source::EntryStack {
                offset: self.offset,
            });
        }
        let &(_, store, _) = bytes.first()?.stores.first()?;
        if bytes.iter().enumerate().any(|(i, b)| {
            b.entry
                || !b.stops.is_empty()
                || b.stores.len() != 1
                || !b
                    .stores
                    .iter()
                    .all(|&(_, v, k)| v == store && k as usize == i)
        }) {
            return None;
        }
        let (ty, bits) = ix.facts.get(store);
        if ty != self.d.ty {
            return None;
        }
        if let Some(bits) = bits.concrete(ty) {
            return Some(Source::Constant { bits });
        }
        let copy = copies.prove(store, 0, ty.bits())?;
        let Origin::Entry { location } = copy.origin else {
            return None;
        };
        if copy.offset != 0 || location.ty() != ty {
            return None;
        }
        Some(Source::Parameter {
            location,
            ssa: ix.f.blocks[&ix.graph.entry].params[&location],
        })
    }
    fn origins(
        &self,
        ix: &Index<'_>,
        offsets: &HashMap<Value, i64>,
        copies: &mut Copies<'_>,
        budget: &mut usize,
    ) -> Option<(Json, Option<Source>)> {
        let g = ix.graph;
        let base = *ix.f.blocks[&g.entry].params.get(&Location::Rsp)?;
        if !g.incoming[&g.entry].is_empty() || g.innermost(self.at).is_some() || g.nesting_limited {
            return None;
        }
        let width = self.d.ty.bits() / 8;
        if !(1..=8).contains(&width) {
            return None;
        }
        let mut bytes: Vec<Lane> = (0..width).map(|_| Lane::default()).collect();
        let mut calls = BTreeSet::new();
        let mut stores = BTreeSet::new();
        let mut seen = BTreeMap::<u32, u8>::new();
        let mut todo = vec![(self.at, u8::MAX >> (8 - width))];
        while let Some((at, mut needed)) = todo.pop() {
            charge(budget)?;
            let done = seen.entry(at).or_default();
            needed &= !*done;
            if needed == 0 {
                continue;
            }
            *done |= needed;
            let block = &ix.f.blocks[&at];
            let end = if at == self.at {
                self.position
            } else {
                block.definitions.len()
            };
            for d in block.definitions[..end].iter().rev() {
                charge(budget)?;
                match d.op {
                    Op::LFence | atomic_access!() => {
                        stop(&mut bytes, needed, d.rva, "barrier");
                        needed = 0;
                    }
                    Op::Store { .. } => {
                        stores.insert(d.value);
                        let Some(&offset) = offsets.get(&d.value) else {
                            stop(&mut bytes, needed, d.rva, "possible_alias");
                            needed = 0;
                            break;
                        };
                        for i in lanes(needed) {
                            let delta =
                                self.offset.wrapping_add(i as i64).wrapping_sub(offset) as u64;
                            if delta < u64::from(d.ty.bits() / 8) {
                                bytes[i].stores.insert((d.rva, d.value, delta as u8));
                                needed &= !(1 << i);
                            }
                        }
                    }
                    _ => {}
                }
                if needed == 0 {
                    break;
                }
            }
            if needed == 0 {
                continue;
            }
            if at == g.entry {
                for i in lanes(needed) {
                    bytes[i].entry = true;
                }
                continue;
            }
            if g.incoming[&at].is_empty() {
                return None;
            }
            for &id in &g.incoming[&at] {
                charge(budget)?;
                let edge = g.edges[id];
                let mut live = needed;
                if edge.boundary == Some(Boundary::UnknownCall) {
                    stop(&mut bytes, live, edge.site, "unknown_call");
                    continue;
                }
                if let Some(summary) = g.calls.get(&edge.from) {
                    calls.insert(summary.site);
                    for i in lanes(live) {
                        let byte = Address {
                            base: Some(base),
                            offset: self.offset.wrapping_add(i as i64) as u64,
                        };
                        if !summary.summarized()
                            || !summary.cycles.is_empty()
                            || summary.cuts(byte).is_some()
                        {
                            bytes[i].stops.insert((summary.site, "call_effect"));
                            live &= !(1 << i);
                        }
                    }
                } else if edge.boundary.is_some() {
                    stop(&mut bytes, live, edge.site, "missing_summary");
                    continue;
                }
                if live != 0 {
                    todo.push((edge.from, live))
                }
            }
        }
        let mut original = 0u64;
        let mut other = BTreeMap::new();
        for (i, lane) in bytes.iter().enumerate() {
            if lane.original() {
                original |= 255u64 << (8 * i);
            } else {
                other.insert(i,json!({"entry_possible":lane.entry,"stores":lane.stores.iter().map(|&(site,id,byte)|json!({"site":addr(site),"ssa":id,"byte":byte})).collect::<Vec<_>>(),
                    "stops":lane.stops.iter().map(|&(site,reason)|json!({"site":addr(site),"reason":reason})).collect::<Vec<_>>() }));
            }
        }
        let binding = self.binding(ix, &bytes, copies);
        Some((
            json!({"source":binding,"site":addr(self.d.rva),"ssa":self.d.value,"address_sum":addr(self.header),
            "entry_rsp_offset":self.offset,"bytes":width,"entry_mask":format!("{original:#x}"),
            "all_from_entry":original==self.d.ty.mask(),"other_bytes":other,"stores_checked":stores.len(),
            "call_sites_checked":calls.into_iter().map(addr).collect::<Vec<_>>(),"blocks_checked":seen.len()}),
            binding,
        ))
    }
}

pub(super) fn analyze(
    ix: &Index<'_>,
    report: &compose::Composition,
    offsets: &HashMap<Value, i64>,
) -> Origins {
    let mut locations = BTreeMap::new();
    for (v, site, offset, header) in report.stack_reads() {
        let proof = Some((site, offset, header));
        let existing = locations.entry(v).or_insert(proof);
        if *existing != proof {
            *existing = None
        }
    }
    if locations.is_empty() {
        return Origins::default();
    }
    let mut copies = ix.defs.fork();
    let mut bindings = BTreeMap::new();
    let mut budget = WORK;
    let mut results = BTreeMap::new();
    let mut skipped = BTreeSet::new();
    for (&at, b) in &ix.f.blocks {
        for (position, d) in b.definitions.iter().enumerate() {
            let Some(&proof) = locations.get(&d.value) else {
                continue;
            };
            let mut query = || {
                let (site, offset, header) = proof?;
                if results.len() >= MAX_READS
                    || site != d.rva
                    || !matches!(
                        d.op,
                        Op::Load {
                            range: RangeTag::ProgramVisible,
                            ..
                        }
                    )
                {
                    return None;
                }
                Read {
                    at,
                    position,
                    d,
                    offset,
                    header,
                }
                .origins(ix, offsets, &mut copies, &mut budget)
            };
            if let Some((row, source)) = query() {
                if let Some(source) = source {
                    bindings.insert(d.value, (d.ty, source));
                }
                results.insert(d.value, row);
            } else {
                skipped.insert(d.value);
            }
        }
    }
    let report = json!({"reads":results,"unproved":skipped,"work":WORK-budget,
        "scope":"At this load, conditional on reaching it, modeled normal calls and stack restoration. Masks use little-endian load coordinates. Entry contents are symbolic."});
    Origins { report, bindings }
}
