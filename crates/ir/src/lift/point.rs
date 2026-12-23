//! A demand for one architectural location at one instruction in the root.
//! The marker lives beside the IR. It creates no load, flag use or synthetic
//! instruction, and a callee cannot satisfy its caller's request.
use super::{
    Builder, Function, Graph, LiftOptions, Linker, Location, Value, cfg, flags, graph_for_lift,
    lift_inner,
};
use anyhow::{Context, Result, ensure};
use serde::Serialize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Phase {
    Before,
    After,
}

#[derive(Debug, Clone, Copy, Serialize)]
pub struct StatePoint {
    pub rva: u32,
    pub phase: Phase,
    pub location: Location,
}

/// The selected version in this particular, unoptimized root. The prefix
/// excludes the exit, including any call outputs or branch decision.
#[derive(Debug, Clone, Copy, Serialize)]
pub struct PointValue {
    pub point: StatePoint,
    pub block: u32,
    pub value: Value,
    pub definitions: usize,
}

pub(super) struct Capture {
    request: StatePoint,
    result: Option<PointValue>,
}

impl Builder {
    pub(super) fn capture(&mut self, block: u32, phase: Phase) {
        let Some(query) = &self.point else { return };
        let point = query.request;
        if point.rva != self.rva || point.phase != phase {
            return;
        }
        // Requesting a live-in must participate in the ordinary backward
        // block parameter pass even if the machine code overwrites it next.
        let value = self.version(point.location);
        self.point.as_mut().unwrap().result = Some(PointValue {
            block,
            point,
            value,
            definitions: self.definitions.len(),
        });
    }
}

/// Select the SSA value of a register, lane or flag at an instruction.
/// For a transfer, select Before or the start of a specific successor.
/// Include the returned function when keeping the SSA ID for another query.
pub fn lift_at_point(
    a: &cfg::Analyzer<'_>,
    entry: u32,
    point: StatePoint,
) -> Result<(Function, PointValue)> {
    let graph = graph_for_lift(a, entry)?;
    ensure!(entry == graph.range.begin_rva, "select a function entry");
    let (f, _, value) = root(a, &graph, LiftOptions::default(), Some(point))?;
    Ok((f, value.context("missing requested state")?))
}

pub(in crate::ir) fn root(
    a: &cfg::Analyzer<'_>,
    graph: &Graph,
    options: LiftOptions,
    request: Option<StatePoint>,
) -> Result<(Function, super::FlagFlow, Option<PointValue>)> {
    let mut linker = Linker {
        analyzer: Some(a),
        large_root: true,
        flags: Some(flags::Recorder::default()),
        options,
        point: request.map(|request| Capture {
            request,
            result: None,
        }),
        ..Linker::default()
    };
    let f = lift_inner(graph, &mut linker)?;
    let captured=linker.point.map(|trace|{
        trace.result.with_context(||{
            let q=trace.request;
            if q.phase==Phase::After && graph.instructions().any(|i|i.rva==q.rva){
                format!("no modeled post-state at {:#x}. For a transfer select before it or at the start of a successor",q.rva)
            }else{format!("{:#x} is not an instruction boundary reached by the root lift",q.rva)}
        })
    }).transpose()?;
    let mut flow = linker.flags.unwrap().flow;
    flow.leaf_limits = linker
        .leaves
        .into_iter()
        .filter_map(|(rva, result)| result.err().map(|why| (rva, why)))
        .collect();
    flow.link(&f);
    Ok((f, flow, captured))
}
