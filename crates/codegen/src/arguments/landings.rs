//! Additional entry points for a caller with a recognized SEH personality.
//! An exceptional transfer restores the active frame, but provides no
//! initialized outgoing bytes or register aliases from the throwing path.
use super::*;

pub(super) struct Entries {
    pub handler: u32,
    pub pads: BTreeSet<u32>,
}

pub(super) fn recover(
    a: &Analyzer<'_>,
    handlers: &cfg::HandlerIndex<'_, '_>,
    g: &cfg::Graph,
) -> Result<(cfg::Graph, Entries)> {
    let root = g.range.begin_rva;
    ensure!(
        g.origin == cfg::Origin::Runtime && g.issues.is_empty(),
        "invalid caller"
    );
    let table = handlers.table(g)?;
    let eh = table.as_ref().context("missing caller table")?;
    let u = a
        .map()
        .lookup(root)
        .and_then(|f| f.unwind.as_ref())
        .context("caller unwind")?;
    let start = root
        .checked_add(u.prologue_size.into())
        .context("caller prologue overflow")?;
    let pads: BTreeSet<_> = eh
        .ranges
        .iter()
        .filter_map(|r| r.landing_offset)
        .map(|off| root.checked_add(off).context("caller landing overflow"))
        .collect::<Result<_>>()?;
    ensure!(
        pads.len() <= 4096
            && pads
                .iter()
                .all(|&at| at >= start && at > root && at < g.range.end_rva),
        "invalid caller landing"
    );
    let expanded = a.at_with_local_targets(root, &pads)?;
    ensure!(expanded.issues.is_empty(), "invalid landing decode");
    let expanded = switches::extend_from(a, expanded, &pads);
    crate::structural::Image::verify_intervals(&expanded, &table)?;
    // Keep all established sites. A fresh walk can lack earlier switch
    // edges. Do not silently omit those arms or import a bypassed guard.
    let reached: BTreeSet<_> = expanded.instructions().map(|l| l.rva).collect();
    ensure!(
        g.instructions().all(|l| reached.contains(&l.rva)),
        "missing caller arm"
    );
    let local_edges = |graph: &cfg::Graph| {
        graph
            .edges()
            .filter(|e| e.resolution == Resolution::Block && e.kind == EdgeKind::Jump)
            .map(|e| (e.from_rva, e.target_rva))
            .collect::<BTreeSet<_>>()
    };
    ensure!(
        local_edges(g).is_subset(&local_edges(&expanded)),
        "lost caller jump"
    );
    // A guard proved on the ordinary path says nothing about a jump
    // reached from a handler. Refuse to use such dispatches as evidence.
    let mut seen = BTreeSet::new();
    let mut pending: Vec<_> = pads.iter().copied().collect();
    while let Some(pc) = pending.pop() {
        if !seen.insert(pc) {
            continue;
        }
        let n = expanded
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .ok()
            .context("missing landing successor")?;
        let block = &expanded.blocks[n];
        for edge in &block.edges {
            if edge.kind == EdgeKind::Call || edge.resolution != Resolution::Block {
                continue;
            }
            if edge.kind == EdgeKind::Jump {
                ensure!(
                    block
                        .instructions
                        .last()
                        .and_then(|i| i.instruction.direct_target())
                        .is_some(),
                    "landing can bypass switch proof"
                );
            }
            pending.push(u32::try_from(
                edge.target_rva.context("unknown landing successor")?,
            )?);
        }
    }
    Ok((
        expanded,
        Entries {
            handler: eh.handler_rva,
            pads,
        },
    ))
}
