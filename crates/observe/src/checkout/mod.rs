//! Offline validation shared by the checkout recorder and the investigation importer.
//! The trace contains no thread ID. Allocation and frame ordinals belong only to
//! this serial fixture and are scoped by the trace digest.
mod import;
pub use import::{compact_report, import_report};

use volcanica_core::cfg::{Analyzer, EdgeKind};

/// Shared Cart layout for validating a report and preparing a query.
pub const LAYOUT_JSON: &str = include_str!("../../../../examples/checkout-layout.json");
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};

#[derive(Deserialize)]
#[serde(tag = "event", rename_all = "lowercase", deny_unknown_fields)]
enum Event {
    Modules {
        exe: u64,
        dll: u64,
    },
    Alloc {
        ptr: u64,
        size: usize,
    },
    Sample {
        ptr: u64,
        bytes: [u8; 12],
        result: u32,
        pcs: Vec<u64>,
    },
    Free {
        ptr: u64,
    },
}

#[derive(Serialize, Debug)]
pub struct Frame {
    pub module: &'static str,
    pub function: String,
    pub entry_rva: u32,
    pub return_rva: u32,
    pub call_rva: u32,
    pub local_stack_bytes: u64,
    pub target: Target,
}

#[derive(Serialize, Debug)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Target {
    Direct { rva: u32 },
    Import { label: String },
    Indirect,
}

#[derive(Serialize, Debug, PartialEq, Eq)]
pub struct State {
    pub subtotal: u32,
    pub fee: u32,
    pub discount: u32,
    pub result: u32,
}

struct Modules<'a, 'b> {
    exe: &'a Analyzer<'b>,
    dll: &'a Analyzer<'b>,
    exe_base: u64,
    dll_base: u64,
}

impl Modules<'_, '_> {
    fn stack(&self, pcs: &[u64]) -> Result<Vec<Frame>> {
        ensure!((3..=6).contains(&pcs.len()), "invalid stack depth");
        let mut frames = Vec::<Frame>::new();
        for &pc in pcs {
            let addr = pc.checked_sub(1).context("null return PC")?;
            let (module, image, at) = match (
                self.exe.map().to_rva(addr, self.exe_base),
                self.dll.map().to_rva(addr, self.dll_base),
            ) {
                (Some(at), None) => ("checkout.exe", self.exe, at),
                (None, Some(at)) => ("pricing.dll", self.dll, at),
                _ => bail!("unknown or ambiguous module before run_cart"),
            };
            let map = image.map();
            let f = map
                .lookup(at)
                .with_context(|| format!("unmapped frame {module}+{at:#x}"))?;
            let entry_rva = f.range.begin_rva;
            let names = map.names(entry_rva);
            ensure!(
                names.len() == 1,
                "expected one exported frame at {module}+{entry_rva:#x}"
            );
            let function = names[0].clone();
            let g = image.at(at)?;
            ensure!(g.issues.is_empty(), "graph issue in {function}");
            let return_rva = at.checked_add(1).context("return RVA wraps")?;
            let edge = g
                .call_ending_at(return_rva)
                .with_context(|| format!("no reached call before {module}+{return_rva:#x}"))?;
            let target = if let Some(t) = edge.target_rva {
                let rva = u32::try_from(t)?;
                if let Some(inner) = frames.last() {
                    ensure!(
                        inner.module == module && inner.entry_rva == rva,
                        "wrong direct callee in {function}"
                    );
                }
                Target::Direct { rva }
            } else if let Some(label) = edge.slot_rva.and_then(|slot| image.imports().get(&slot)) {
                if let Some(inner) = frames.last() {
                    ensure!(
                        label.eq_ignore_ascii_case(&format!("{}!{}", inner.module, inner.function)),
                        "unexpected declared import in {function}"
                    );
                }
                Target::Import {
                    label: label.clone(),
                }
            } else {
                // A captured stack establishes frame order, not an indirect pointer's value.
                Target::Indirect
            };
            let outer = module == "checkout.exe" && function == "run_cart";
            ensure!(outer || module == "pricing.dll", "unexpected EXE frame");
            frames.push(Frame {
                module,
                function,
                entry_rva,
                return_rva,
                call_rva: edge.from_rva,
                local_stack_bytes: f.unwind.as_ref().context("missing unwind")?.stack_bytes,
                target,
            });
            if outer {
                frames.reverse();
                let path = frames
                    .iter()
                    .map(|f| f.function.as_str())
                    .collect::<Vec<_>>();
                ensure!(
                    matches!(
                        path.as_slice(),
                        ["run_cart", "price_cart", "checkpoint"]
                            | ["run_cart", "price_cart", "apply_discount", "checkpoint"]
                    ),
                    "unexpected frame sequence {path:?}"
                );
                return Ok(frames);
            }
        }
        bail!("stack ended before run_cart")
    }
}

pub fn export(image: &Analyzer<'_>, name: &str) -> Result<u32> {
    let mut matches = image
        .map()
        .exports
        .iter()
        .filter(|(_, names)| names.iter().any(|s| s == name));
    let (&rva, _) = matches.next().with_context(|| format!("missing {name}"))?;
    ensure!(matches.next().is_none(), "ambiguous export {name}");
    Ok(rva)
}

fn state(bytes: [u8; 12], result: u32) -> State {
    let [subtotal, fee, discount] = std::array::from_fn(|i| {
        let offset = i * 4;
        u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap())
    });
    State {
        subtotal,
        fee,
        discount,
        result,
    }
}

pub struct Record {
    pub event: usize,
    pub allocated: usize,
    pub released: usize,
    pub ptr: u64,
    pub object: usize,
    pub bytes: [u8; 12],
    pub state: State,
    pub frames: Vec<Frame>,
}

pub struct Capture {
    pub total: u32,
    pub call_rva: u32,
    pub records: Vec<Record>,
}

pub fn capture(exe: &Analyzer<'_>, dll: &Analyzer<'_>, trace: &str) -> Result<Capture> {
    ensure!(trace.len() <= 65536, "trace exceeds 64 KiB");
    let mut lines = trace.lines();
    let Event::Modules {
        exe: exe_base,
        dll: dll_base,
    } = serde_json::from_str(lines.next().context("empty trace")?)?
    else {
        bail!("missing module bases");
    };
    let modules = Modules {
        exe,
        dll,
        exe_base,
        dll_base,
    };
    for image in [exe, dll] {
        ensure!(
            image.map().findings.is_empty(),
            "image findings: {:?}",
            image.map().findings
        );
    }
    let total = export(dll, "total")?;
    let checkpoint = modules.dll.at(export(dll, "checkpoint")?)?;
    let mut calls = checkpoint
        .edges()
        .filter(|e| e.kind == EdgeKind::Call && e.target_rva == Some(i64::from(total)));
    let call_rva = calls
        .next()
        .context("no direct total call in checkpoint")?
        .from_rva;
    ensure!(
        calls.next().is_none(),
        "ambiguous total calls in checkpoint"
    );
    let mut records = Vec::<Record>::new();
    let mut allocated = 0;
    let mut allocations = 0;
    let mut releases = 0;
    // The fixture serializes two lifetimes. Identity is the allocation ordinal,
    // so even immediate allocator address reuse creates a new object.
    let mut live = None;
    let mut stage = 0;
    for (i, line) in lines.enumerate() {
        let line_no = i + 2;
        let event: Event =
            serde_json::from_str(line).with_context(|| format!("event line {line_no}"))?;
        match event {
            Event::Modules { .. } => bail!("duplicate module bases"),
            Event::Alloc { ptr, size } => {
                ensure!(
                    live.is_none()
                        && allocations < 2
                        && size == 12
                        && ptr != 0
                        && ptr.checked_add(11).is_some(),
                    "unexpected allocation on line {line_no}"
                );
                allocations += 1;
                allocated = line_no;
                live = Some(ptr);
                stage = 0;
            }
            Event::Free { ptr } => {
                ensure!(
                    live == Some(ptr) && stage == 3,
                    "unmatched or premature release on line {line_no}"
                );
                live = None;
                releases += 1;
                for r in records.iter_mut().rev().take(stage) {
                    r.released = line_no;
                }
            }
            Event::Sample {
                ptr,
                bytes,
                result,
                pcs,
            } => {
                ensure!(
                    live == Some(ptr) && stage < 3,
                    "sample outside expected lifetime on line {line_no}"
                );
                let state = state(bytes, result);
                let frames = modules
                    .stack(&pcs)
                    .with_context(|| format!("stack on line {line_no}"))?;

                records.push(Record {
                    event: line_no,
                    allocated,
                    released: 0,
                    ptr,
                    object: allocations,
                    bytes,
                    state,
                    frames,
                });
                stage += 1;
            }
        }
    }
    ensure!(
        live.is_none() && releases == 2 && records.len() == 6,
        "missing samples or unreleased allocation"
    );
    Ok(Capture {
        total,
        call_rva,
        records,
    })
}
