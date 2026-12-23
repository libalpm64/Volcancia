//! Static liveness over a verified SSA frame. No placement or scheduling.
//! See docs/backend-contract.md for the assumptions behind the two budgets.
use super::{Bindings, Block, Exit, Function, Location, Op, Value};
use anyhow::Result;
use serde::Serialize;
use std::collections::{BTreeMap, HashSet};

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Budget {
    pub gpr: usize,
    pub xmm: usize,
    pub preserved_gpr: usize,
    pub preserved_xmm: usize,
}

impl Budget {
    pub const WINDOWS_X64: Self = Self {
        gpr: 14,
        xmm: 16,
        preserved_gpr: 7,
        preserved_xmm: 10,
    };
}

/// Independent high-water marks, each measured at an actual boundary.
#[derive(Default, Clone, Copy, Debug, Serialize)]
pub struct Peak {
    pub peak_live_values: usize,
    pub peak_gpr: usize,
    pub peak_xmm: usize,
}

impl Peak {
    fn include(&mut self, p: Peak) {
        self.peak_live_values = self.peak_live_values.max(p.peak_live_values);
        self.peak_gpr = self.peak_gpr.max(p.peak_gpr);
        self.peak_xmm = self.peak_xmm.max(p.peak_xmm);
    }
}

#[derive(Debug, Serialize)]
pub struct CallPressure {
    pub site_rva: u32,
    pub target_rva: u32,
    pub has_return: bool,
    pub live_through: usize,
    pub gpr_through: usize,
    pub xmm_through: usize,
    pub excess_gpr: usize,
    pub excess_xmm: usize,
    /// Incoming homes exposed to clobbers. Computed temporaries have no home.
    pub volatile_homes: Vec<Location>,
}

#[derive(Debug, Serialize)]
pub struct BlockPressure {
    pub block_rva: u32,
    #[serde(flatten)]
    pub peak: Peak,
}

#[derive(Debug, Serialize)]
pub struct PressureSummary {
    pub entry_rva: u32,
    #[serde(flatten)]
    pub peak: Peak,
    pub would_spill_14_gpr: bool,
    pub would_spill_xmm: bool,
    pub no_spill_candidate: bool,
    pub would_require_spill: bool,
}

#[derive(Debug, Serialize)]
pub struct FramePressure {
    #[serde(flatten)]
    pub summary: PressureSummary,
    pub blocks: Vec<BlockPressure>,
    pub calls: Vec<CallPressure>,
    /// Each call site has its own SSA namespace and peak.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub callees: BTreeMap<u32, FramePressure>,
}

#[derive(Clone, Copy)]
enum Class {
    Free,
    Scalar,
    Home(Location),
}

fn classify(bindings: &Bindings, classes: &mut [Class]) {
    for (&loc, &id) in bindings {
        classes[id.0 as usize] = Class::Home(loc);
    }
}

fn pressure(live: &HashSet<Value>, classes: &[Class], through: bool) -> Peak {
    use Location::*;
    let mut gpr = 0;
    let mut vector = 0u64;
    for v in live {
        match classes[v.0 as usize] {
            Class::Free | Class::Home(Rsp | Rbp | ImageBase | FsBase | GsBase) => {}
            Class::Home(Vector { reg, lane }) => {
                // At a call only the low 128 bits of a preserved register survive.
                let slot = reg + if through && lane >= 2 { 32 } else { 0 };
                vector |= 1 << slot;
            }
            Class::Home(loc) if Location::FLAGS.contains(&loc) => gpr += usize::from(through),
            Class::Scalar | Class::Home(_) => gpr += 1,
        }
    }
    Peak {
        peak_live_values: live.len(),
        peak_gpr: gpr,
        peak_xmm: vector.count_ones() as usize,
    }
}

fn volatile(loc: Location) -> bool {
    use Location::*;
    match loc {
        Rax | Rcx | Rdx | R8 | R9 | R10 | R11 => true,
        Vector { reg, lane } => !(6..16).contains(&reg) || lane >= 2,
        _ => Location::FLAGS.contains(&loc),
    }
}

impl Function {
    /// Measure this entry once for a corpus inventory, without double counting callees.
    pub fn register_pressure(&self) -> Result<FramePressure> {
        self.verify()?;
        Ok(self.measure_frame(false))
    }

    /// Include separate, site-keyed reports for the entire bounded call tree.
    pub fn backend_contract(&self) -> Result<FramePressure> {
        self.verify()?;
        Ok(self.measure_frame(true))
    }

    fn measure_frame(&self, nested: bool) -> FramePressure {
        let count = self.value_count();
        let demanded = self.live_values(count);
        let mut classes = vec![Class::Scalar; count];
        let mut calls = Vec::new();
        let mut callees = BTreeMap::new();
        let mut blocks = Vec::new();
        let mut peak = Peak::default();
        for (&at, b) in &self.blocks {
            classify(&b.params, &mut classes);
            for d in &b.definitions {
                if matches!(
                    d.op,
                    Op::Undefined | Op::Constant { .. } | Op::Prefetch { .. } | Op::LFence
                ) {
                    classes[d.value.0 as usize] = Class::Free;
                }
            }
            if let Exit::Call { site } = &b.exit {
                classify(&site.outputs, &mut classes);
                if nested {
                    callees.insert(b.exit_rva, site.callee.measure_frame(true));
                }
            }
            let block_peak = self.measure_block(b, &classes, &demanded, &mut calls);
            peak.include(block_peak);
            blocks.push(BlockPressure {
                block_rva: at,
                peak: block_peak,
            });
        }
        let budget = Budget::WINDOWS_X64;
        let would_spill_14_gpr =
            peak.peak_gpr > budget.gpr || calls.iter().any(|c| c.excess_gpr > 0);
        let would_spill_xmm = peak.peak_xmm > budget.xmm || calls.iter().any(|c| c.excess_xmm > 0);
        let would_require_spill = would_spill_14_gpr || would_spill_xmm;
        let summary = PressureSummary {
            entry_rva: self.range.begin_rva,
            peak,
            would_spill_14_gpr,
            would_spill_xmm,
            no_spill_candidate: !would_require_spill,
            would_require_spill,
        };
        FramePressure {
            summary,
            blocks,
            calls,
            callees,
        }
    }

    fn measure_block(
        &self,
        block: &Block,
        classes: &[Class],
        demanded: &[bool],
        calls: &mut Vec<CallPressure>,
    ) -> Peak {
        let mut live = HashSet::new();
        let mut peak = Peak::default();
        // Phi uses belong on predecessor edges. Follow the demand fixed point
        // through loops, retaining the union of possible branch arguments.
        for edge in block.exit.edges(None) {
            for (loc, param) in &self.blocks[&edge.rva].params {
                if demanded[param.0 as usize] {
                    live.insert(edge.arguments[loc]);
                }
            }
        }
        match &block.exit {
            Exit::Return { outputs } => live.extend(outputs.values().copied()),
            Exit::Jump { .. } => {}
            Exit::DirectJump { image_base, .. } => {
                live.insert(*image_base);
            }
            Exit::Branch { condition, .. } => {
                live.insert(*condition);
            }
            Exit::Finding { site } => live.extend(site.inputs.values().copied()),
            Exit::UnknownTarget { site } => {
                live.extend(site.inputs.values().copied());
                live.extend(site.condition);
                live.extend(site.frontier.target.operand().copied());
            }
            Exit::Call { site } => {
                let has_return = site.callee.return_state().is_some();
                if has_return {
                    peak.include(pressure(&live, classes, false));
                    for id in site.outputs.values() {
                        live.remove(id);
                    }
                } else {
                    live.clear();
                }
                let across = pressure(&live, classes, true);
                let volatile_homes = block
                    .params
                    .iter()
                    .filter_map(|(&loc, id)| (volatile(loc) && live.contains(id)).then_some(loc))
                    .collect();
                let budget = Budget::WINDOWS_X64;
                calls.push(CallPressure {
                    site_rva: block.exit_rva,
                    target_rva: site.target_rva,
                    has_return,
                    live_through: live.len(),
                    gpr_through: across.peak_gpr,
                    xmm_through: across.peak_xmm,
                    excess_gpr: across.peak_gpr.saturating_sub(budget.preserved_gpr),
                    excess_xmm: across.peak_xmm.saturating_sub(budget.preserved_xmm),
                    volatile_homes,
                });
                peak.include(across);
                live.extend(site.inputs.values().copied());
            }
        }
        peak.include(pressure(&live, classes, false));
        for d in block.definitions.iter().rev() {
            if !demanded[d.value.0 as usize] {
                continue;
            }
            live.remove(&d.value);
            let mut op = d.op;
            op.operands(|v| {
                live.insert(*v);
            });
            peak.include(pressure(&live, classes, false));
        }
        peak
    }
}
