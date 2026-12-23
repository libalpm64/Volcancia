//! Some recorded ranges end with one NOP immediately following a call.
//! Preserve its exact next address and live frame without assuming noreturn.
use super::*;
use cfg::{EdgeKind, Resolution};

#[derive(Debug, Serialize)]
pub struct RangeContinuation {
    pub site_rva: u32,
    pub resume_rva: u32,
    pub offset: u32,
    pub rsp_delta: i64,
    /// Set for a direct JMP into an inherited range with no fallthrough.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub unconditional: bool,
}

// The unwind record describes the body. An interior branch must not
// enter after an adjustment or pop has already started an epilogue.
fn active_interior(a: &Analyzer<'_>, owner: u32, target: u32, frame: &Frame) -> Result<()> {
    let g = a.at(owner)?;
    ensure!(g.issues.is_empty(), "invalid split owner");
    let Some(block) = g
        .blocks
        .iter()
        .find(|b| b.instructions.iter().any(|l| l.rva == target))
    else {
        return crate::structural::trap_sibling(a, owner, target)
            .context("unconfirmed interior target");
    };
    let mut predecessors = BTreeMap::<u32, Vec<u32>>::new();
    for b in &g.blocks {
        for edge in &b.edges {
            if edge.resolution == Resolution::Block && edge.kind != EdgeKind::Call {
                let pc = u32::try_from(edge.target_rva.context("missing split edge")?)?;
                predecessors.entry(pc).or_default().push(b.begin_rva);
            }
        }
    }
    let mut seen = BTreeSet::new();
    let mut work = vec![(block.begin_rva, target)];
    while let Some((start, end)) = work.pop() {
        if !seen.insert((start, end)) {
            continue;
        }
        let i = g
            .blocks
            .binary_search_by_key(&start, |b| b.begin_rva)
            .map_err(|_| anyhow::anyhow!("lost split block"))?;
        for loc in g.blocks[i].instructions.iter().take_while(|l| l.rva < end) {
            let op = &loc.instruction;
            ensure!(
                matches!(op.flow, Flow::Conditional | Flow::Jump | Flow::Call)
                    || (op.flow == Flow::Next
                        && (cfg::preserves_frame(op)
                            || arguments::outgoing_transfer(frame, op, 0).is_some())),
                "partial split epilogue"
            );
        }
        work.extend(
            predecessors
                .get(&start)
                .into_iter()
                .flatten()
                .map(|&pc| (pc, u32::MAX)),
        );
    }
    ensure!(seen.iter().any(|&(pc, _)| pc == owner), "unreachable split");
    Ok(())
}

/// A cold range can describe the same active frame using PUSH operations
/// or an allocation with explicit saves. Compare physical save locations.
pub(super) fn inherits(a: &Analyzer<'_>, target: u32, frame: &Frame) -> Result<()> {
    matching_frame(a, target, frame, None)
}

pub(super) fn matching_frame(
    a: &Analyzer<'_>,
    target: u32,
    frame: &Frame,
    handler: Option<u32>,
) -> Result<()> {
    let record = a.map().lookup(target).context("missing split range")?;
    let owner = record.range.begin_rva;
    let u = record.unwind.as_ref().context("missing split unwind")?;
    ensure!(
        frame.size() > 0
            && frame.frame_pointer.is_none()
            && u.frame_register.is_none()
            && u.frame_offset == 0
            && u.version == 1
            && u.prologue_size == 0
            && u.chain.is_none()
            && u.handler_rva == handler
            && u.termination_handler == handler.is_some()
            && u.exception_handler == handler.is_some()
            && u.stack_bytes == frame.size() as u64
            && u.codes.iter().all(|c| c.end_offset == 0)
            && !a
                .map()
                .findings
                .iter()
                .any(|x| x.function_rva == Some(owner)),
        "incompatible split frame"
    );
    if owner != target {
        active_interior(a, owner, target, frame)?;
    }
    let mut restored = 0u32;
    let mut saves = BTreeMap::new();
    let mut vectors = BTreeMap::new();
    for code in &u.codes {
        let (reg, slot) = match code.op {
            Operation::Allocate { bytes } => {
                restored = restored
                    .checked_add(bytes)
                    .context("split frame overflow")?;
                continue;
            }
            Operation::Push { register } => {
                let offset = restored;
                restored = restored.checked_add(8).context("split push overflow")?;
                (register, offset)
            }
            Operation::Save { register, offset } => (
                register,
                restored
                    .checked_add(offset)
                    .context("split save overflow")?,
            ),
            Operation::SaveXmm { register, offset } => {
                let slot = restored
                    .checked_add(offset)
                    .context("split vector save overflow")?;
                ensure!(
                    vectors.insert(register, slot).is_none(),
                    "duplicate split vector save"
                );
                continue;
            }
            _ => bail!("unsupported split unwind"),
        };
        ensure!(saves.insert(reg, slot).is_none(), "duplicate split save");
    }
    ensure!(
        restored == frame.size() as u32
            && vectors.len() == frame.xmm_saves().count()
            && frame
                .xmm_saves()
                .all(|(reg, slot)| vectors.get(&reg) == Some(&slot))
            && saves.len() == frame.saved.len()
            && frame
                .saved
                .iter()
                .rev()
                .enumerate()
                .all(|(i, reg)| saves.get(reg) == Some(&(frame.allocation + 8 * i as u32))),
        "incompatible split saves"
    );
    Ok(())
}

pub(super) fn is_end(e: &cfg::Edge) -> bool {
    e.kind == EdgeKind::Fallthrough && e.resolution == Resolution::RangeEnd
}

pub(super) fn eligible(a: &Analyzer<'_>, g: &cfg::Graph, b: &cfg::Block) -> bool {
    let end = g.range.end_rva;
    b.end_rva == end
        && matches!(b.edges.as_slice(),[e] if is_end(e) && e.target_rva==Some(i64::from(end)))
        && matches!(b.instructions.as_slice(),[loc] if loc.instruction.mnemonic=="nop" && loc.instruction.len==1 && loc.instruction.operands.is_empty())
        && g.edges().any(|e| {
            e.kind == EdgeKind::Continuation
                && e.resolution == Resolution::Block
                && e.target_rva == Some(i64::from(b.begin_rva))
        })
        && a.map()
            .headers
            .section(end)
            .is_some_and(|s| s.executable && end - s.rva < s.file_size)
}

pub(super) fn validate(
    a: &Analyzer<'_>,
    old: &cfg::Graph,
    new: &mut cfg::Graph,
    body: &Body,
) -> Result<Option<RangeContinuation>> {
    let Some(src) = old.blocks.iter().find(|b| b.edges.iter().any(is_end)) else {
        return Ok(None);
    };
    ensure!(eligible(a, old, src), "unverified continuation");
    let f = &body.fragment;
    let dst = new.blocks.last_mut().context("missing terminal block")?;
    let resume = old.range.end_rva;
    let offset = f.blocks[&src.begin_rva];
    let rsp = f.rsp_deltas[&src.begin_rva];
    ensure!(
        rsp == -i64::from(body.frame.size())
            && dst.begin_rva == f.entry_rva + offset
            && matches!(dst.instructions.as_slice(),[loc] if loc.instruction.flow==Flow::Jump && loc.instruction.mnemonic=="jmp" && loc.instruction.len==5 && loc.instruction.direct_target()==Some(i64::from(resume)))
            && matches!(dst.edges.as_slice(),[edge] if edge.kind==EdgeKind::Jump && edge.target_rva==Some(i64::from(resume))),
        "changed range continuation"
    );
    let mut fixes = f.fixups.iter().filter(|x| x.relative_to_end == offset + 5);
    let fix = fixes.next().context("missing continuation relocation")?;
    ensure!(
        fixes.next().is_none()
            && fix.bits == 32
            && fix.offset == offset + 1
            && matches!(fix.target,Reference::Image{rva} if rva==i64::from(resume)),
        "wrong continuation relocation"
    );
    dst.edges[0].resolution = Resolution::ExecutableGap;
    Ok(Some(RangeContinuation {
        site_rva: src.begin_rva,
        resume_rva: resume,
        offset,
        rsp_delta: rsp,
        unconditional: false,
    }))
}
