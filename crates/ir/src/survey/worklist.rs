//! Interprocedural feedback for recorded direct calls. Start at bottom
//! (no facts), publish only bits shared by all normal returns and re-run
//! local analysis on changed inputs. No conditional replay enters this pass.
use super::*;

type Registers = BTreeMap<Location, Bits>;
const MAX_REVISITS: usize = 8192;
const MAX_INSTRUCTIONS: usize = 2_000_000;

#[cfg(test)]
#[path = "../../../../tests/unit/ir/survey_worklist.rs"]
mod tests;

#[derive(Default)]
pub(super) struct State {
    links: BTreeMap<u32, u32>,
    common: Registers,
    branches: BTreeMap<u32, bool>,
    returns: CallReturns,
}

fn meet(mut common: Registers, other: &Registers) -> Registers {
    common.retain(|loc, bits| {
        *bits = bits.merge(other.get(loc).copied().unwrap_or_default());
        bits.known != 0
    });
    common
}

pub(super) fn snapshot(f: &Function, facts: &Facts) -> State {
    let mut out = State::default();
    let mut publish = f.origin == cfg::Origin::Runtime && !facts.limited;
    for b in f.blocks.values() {
        match &b.exit {
            Exit::UnknownTarget { site } => {
                // Only calls with a real fallthrough have a modeled next
                // state. Any other escape could hide an additional RET.
                if !site
                    .call_continuation(site.frontier.site_rva)
                    .is_some_and(|next| site.frontier.continuation_rva == Some(next.rva))
                {
                    publish = false;
                } else if site.frontier.transfer == Transfer::DirectCall
                    && site.frontier.kind == FrontierKind::DepthLimit
                    && let TargetExpr::Rva { rva } = site.frontier.target
                {
                    out.links.insert(b.exit_rva, rva);
                }
            }
            Exit::Finding { .. } => publish = false,
            Exit::Call { site } => publish &= !site.callee.is_partial(),
            Exit::Branch { condition, .. } => {
                if let Some(bit) = facts.get(*condition).1.concrete(Type::I1) {
                    out.branches.insert(b.exit_rva, bit != 0);
                }
            }
            Exit::Return { outputs } => {
                let mut values = Registers::new();
                for loc in Location::GPRS.into_iter().chain(Location::FLAGS) {
                    if loc == Location::Rsp {
                        continue;
                    }
                    if let Some(&id) = outputs.get(&loc) {
                        let (ty, bits) = facts.get(id);
                        if ty == loc.ty() && bits.known != 0 {
                            values.insert(loc, bits);
                        }
                    }
                }
                out.returns.insert(b.exit_rva, values);
            }
            Exit::Jump { .. } | Exit::DirectJump { .. } => {}
        }
    }
    if publish {
        out.common = out
            .returns
            .values()
            .cloned()
            .reduce(|a, b| meet(a, &b))
            .unwrap_or_default();
    }
    out
}

#[derive(Default, Serialize)]
pub(super) struct Audit {
    pub rounds: usize,
    pub sites: usize,
    pub decisions: usize,
    pub pending: BTreeSet<u32>,
    revisits: usize,
    instructions: usize,
    strengthened_exports: usize,
    added_return_bits: usize,
    events: Vec<Json>,
}

fn delta(before: &Registers, after: &Registers) -> Result<Registers> {
    for (loc, old) in before {
        let next = after.get(loc).copied().unwrap_or_default();
        ensure!(
            old.merge(next) == *old,
            "return fact lost or contradicted for {loc}"
        );
    }
    Ok(after
        .iter()
        .filter_map(|(&loc, &new)| {
            let known = new.known & !before.get(&loc).copied().unwrap_or_default().known;
            (known != 0).then_some((
                loc,
                Bits {
                    known,
                    value: new.value & known,
                },
            ))
        })
        .collect())
}

fn state(row: &Row) -> Option<&State> {
    Some(&row.summary.as_ref()?.exchange)
}

pub(super) fn solve(a: &Analyzer<'_>, rows: &mut BTreeMap<u32, Row>) -> Result<Audit> {
    run(rows, |entry, inputs| analyze(a, entry, inputs))
}

fn run(
    rows: &mut BTreeMap<u32, Row>,
    mut revisit: impl FnMut(u32, &CallReturns) -> Row,
) -> Result<Audit> {
    let mut audit = Audit::default();
    // Record verified sites with their caller. Reanalysis checks that the
    // call links cannot change before it publishes a new wave.
    let mut reverse = BTreeMap::<u32, Vec<(u32, u32)>>::new();
    let mut inputs = BTreeMap::<u32, CallReturns>::new();
    for (&entry, row) in rows.iter() {
        let Some(s) = state(row) else { continue };
        for call in &row.calls {
            if call.resolution == cfg::Resolution::OtherRange
                && let Some(&target) = s.links.get(&call.site)
                && call.entry == Some(target)
                && rows.contains_key(&target)
            {
                reverse.entry(target).or_default().push((entry, call.site));
            }
        }
    }
    let mut changed: BTreeSet<_> = reverse
        .keys()
        .copied()
        .filter(|k| state(&rows[k]).is_some_and(|s| !s.common.is_empty()))
        .collect();
    while !changed.is_empty() {
        let mut dirty = BTreeSet::new();
        // Freeze all inputs for the wave before any caller is reanalyzed.
        for target in std::mem::take(&mut changed) {
            let values = &state(&rows[&target]).unwrap().common;
            for &(caller, site) in &reverse[&target] {
                if inputs
                    .entry(caller)
                    .or_default()
                    .insert(site, values.clone())
                    .is_none()
                {
                    audit.sites += 1;
                }
                dirty.insert(caller);
            }
        }
        audit.rounds += 1;
        for entry in dirty {
            let cost = rows[&entry].instructions;
            if audit.revisits >= MAX_REVISITS || cost > MAX_INSTRUCTIONS - audit.instructions {
                audit.pending.insert(entry);
                continue;
            }
            let args = &inputs[&entry];
            let next = revisit(entry, args);
            audit.revisits += 1;
            audit.instructions += cost;
            let old = state(&rows[&entry]).unwrap();
            let new = state(&next)
                .with_context(|| format!("revisiting {entry:#x} failed: {:?}", next.error))?;
            ensure!(
                old.links == new.links && old.returns.keys().eq(new.returns.keys()),
                "changed CFG for {entry:#x}"
            );
            ensure!(
                old.branches
                    .iter()
                    .all(|(k, v)| new.branches.get(k) == Some(v)),
                "lost branch decision for {entry:#x}"
            );
            let decisions: BTreeMap<_, _> = new
                .branches
                .iter()
                .filter(|(at, _)| !old.branches.contains_key(at))
                .collect();
            audit.decisions += decisions.len();
            let mut gained = BTreeMap::new();
            for (site, values) in &new.returns {
                let more = delta(&old.returns[site], values)
                    .with_context(|| format!("RET {site:#x} in {entry:#x}"))?;
                if !more.is_empty() {
                    audit.added_return_bits += more
                        .values()
                        .map(|b| b.known.count_ones() as usize)
                        .sum::<usize>();
                    gained.insert(site, more);
                }
            }
            let published = delta(&old.common, &new.common)?;
            if !published.is_empty() {
                audit.strengthened_exports += 1;
                if reverse.contains_key(&entry) {
                    changed.insert(entry);
                }
            }
            let sources: Vec<_> = args
                .iter()
                .map(|(site, bits)| json!({"site":site,"target":old.links[site],"bits":bits}))
                .collect();
            audit
                .events
                .push(json!({"round":audit.rounds,"entry":entry,"inputs":sources,
                "new_decisions":decisions,"new_return_bits":gained,"new_common_bits":published}));
            rows.insert(entry, next);
        }
    }
    Ok(audit)
}
