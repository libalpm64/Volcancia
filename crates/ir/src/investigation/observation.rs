//! A run-scoped overlay. The observed answer is only used after checked replay.
//! V1 describes one frame with one read-only, entry-RCX-relative object.
use super::*;
use crate::ir::eval::RootTrace;

pub struct Sample<'a> {
    pub image_sha256: &'a str,
    pub entry_rva: u32,
    pub trace_sha256: &'a str,
    pub event: usize,
    pub object: usize,
    pub allocated: usize,
    pub released: usize,
    pub ptr: u64,
    pub bytes: &'a [u8],
    pub known: &'a [u8],
    pub observed_eax: u32,
}

/// Only the object bytes are captured. The harness supplies the stack and
/// frame pointer for both the original fixture checker and this exporter.
pub fn snapshot(
    ptr: u64,
    bytes: &[u8],
    known: &[u8],
) -> Result<(BTreeMap<Location, u64>, Snapshot)> {
    let mut memory = Snapshot::default();
    memory.insert_masked(ptr, bytes, known)?;
    let rsp = if ptr < 0x10000 { 0x20008 } else { 0x8008 };
    memory.scratch(rsp - 256, 256)?;
    memory.scratch(rsp + 8, 32)?;
    Ok((
        BTreeMap::from([
            (Location::Rcx, ptr),
            (Location::Rsp, rsp),
            (Location::Rbp, rsp + 128),
        ]),
        memory,
    ))
}

/// Keep wide values exact even in JSON readers with binary64 numbers.
fn fact(bits: Bits, width: u8) -> Json {
    let mask = u64::MAX >> (64 - width);
    let known = bits.known & mask;
    let v = bits.value & known;
    let value = if width <= 32 {
        json!(v)
    } else {
        json!(format!("{v:#x}"))
    };
    json!({"value":value,"known_mask":format!("{known:#x}"),"complete":known==mask})
}

pub struct Replay<'a> {
    graph: &'a Investigation,
    optimized: Function,
    layout: Layout,
}

impl<'a> Replay<'a> {
    pub fn new(graph: &'a Investigation) -> Result<Self> {
        ensure!(
            graph.full["subject"].get("point").is_none(),
            "saved observations do not identify an instruction occurrence"
        );
        let layout: Layout = serde_json::from_value(graph.full["layout"].clone())
            .context("observation replay requires an input layout")?;
        ensure!(layout.register == "rcx", "expected an entry RCX layout");
        let (optimized, _) = graph.function.optimize()?;
        Ok(Self {
            graph,
            optimized,
            layout,
        })
    }

    pub fn apply(&self, sample: &Sample<'_>) -> Result<Json> {
        let graph = &self.graph.full;
        let subject = &graph["subject"];
        ensure!(
            subject["image_sha256"] == sample.image_sha256
                && self.graph.function.range.begin_rva == sample.entry_rva,
            "observation belongs to a different image or entry"
        );
        ensure!(
            sample.trace_sha256.len() == 64
                && sample.trace_sha256.bytes().all(|b| b.is_ascii_hexdigit()),
            "missing or invalid trace identity"
        );
        ensure!(
            sample.object > 0
                && sample.allocated > 0
                && sample.allocated < sample.event
                && sample.event < sample.released,
            "observation outside object lifetime"
        );
        let (inputs, memory) = snapshot(sample.ptr, sample.bytes, sample.known)?;
        let mut trace = RootTrace::default();
        let (run, check) = self.graph.function.checked_with_trace(
            &self.optimized,
            &inputs,
            &memory,
            10000,
            Some(&mut trace),
        )?;
        let ret = run.return_rva.context("replay stopped before returning")?;
        for loc in [Location::Rsp, Location::Rbp] {
            if let Some(v) = run.outputs.get(&loc) {
                ensure!(
                    v.concrete(loc.ty()) == Some(inputs[&loc]),
                    "replay did not restore {loc}"
                );
            }
        }
        let eax = run
            .outputs
            .get(&Location::Rax)
            .context("missing return value")?;
        let prediction = fact(*eax, 32);
        let comparison = if (eax.value as u32 ^ sample.observed_eax) & eax.known as u32 != 0 {
            "contradiction"
        } else if eax.known as u32 == u32::MAX {
            "matched"
        } else {
            "partial"
        };
        let duplicate = trace.blocks.iter().collect::<BTreeSet<_>>().len() != trace.blocks.len();
        let blocks: Vec<_> = trace.blocks.iter().map(|&r| addr(r)).collect();
        let cases = graph["cases"].as_array().unwrap();
        let read = |id: &Json| {
            trace
                .values
                .get(&self.graph.bindings[id.as_str().unwrap()])
                .copied()
        };
        let write = subject["focus"].as_str().unwrap().starts_with("write:");
        let mut candidates = Vec::new();
        let mut excluded = Vec::new();
        for c in cases {
            if duplicate || c.get("requires").is_some() {
                continue;
            }
            let prefix = c["blocks"].as_array().unwrap();
            let common = prefix
                .iter()
                .zip(&blocks)
                .take_while(|(a, b)| a.as_str() == Some(b.as_str()))
                .count();
            let mut passes = common == prefix.len() && (write || c["site"] == addr(ret));
            for guard in c["guards"].as_array().unwrap() {
                let id = guard["id"].as_str().unwrap();
                if !trace.blocks[..common]
                    .iter()
                    .any(|at| addr(self.graph.function.blocks[at].exit_rva) == guard["rva"])
                {
                    passes = false;
                    break;
                }
                let Some(bit) = read(&guard["id"]).and_then(|v| v.concrete(Type::I1)) else {
                    passes = false;
                    break;
                };
                if guard["taken"] != (bit != 0) {
                    excluded.push(json!({"id":id,"rva":guard["rva"],"condition":guard["condition"],"actual":bit!=0}));
                    passes = false;
                    break;
                }
            }
            if passes && read(&c["output"]).is_some() {
                candidates.push(c);
            }
        }
        let uncertain = duplicate || graph["status"] == "bounded" || candidates.len() > 1;
        let active = (!uncertain).then(|| candidates.first().copied()).flatten();
        let skipped = !uncertain
            && active.is_none()
            && !cases.is_empty()
            && cases.iter().all(|c| read(&c["output"]).is_none());
        let selection = if active.is_some() {
            "reached"
        } else if skipped {
            "not_reached"
        } else {
            "ambiguous"
        };
        let path = active.map(|c| c["path"].as_str().unwrap());
        let output = active.map(|c| &c["output"]);
        let selected = output.map(|id| {
            fact(
                read(id).unwrap(),
                subject["width_bits"].as_u64().unwrap() as u8,
            )
        });
        // Never assign a value to another version of a block or an untaken arm.
        let nodes = graph["nodes"].as_array().unwrap();
        // A skipped store can still have decisive, executed guard operands.
        // Only their dependency closure is eligible on an excluded path.
        let mut decisive = BTreeSet::new();
        if skipped {
            for guard in &excluded {
                decisive.insert(guard["id"].as_str().unwrap());
            }
            for n in nodes.iter().rev() {
                if decisive.contains(n["id"].as_str().unwrap()) {
                    for input in n["inputs"].as_array().into_iter().flatten() {
                        decisive.insert(input.as_str().unwrap());
                    }
                }
            }
        }
        let mut values = BTreeMap::new();
        let mut fields = BTreeMap::new();
        let mut blockers = BTreeSet::new();
        let mut applicable = BTreeSet::new();
        let mut resolved = BTreeSet::new();
        let mut global_inputs = BTreeSet::new();
        let mut open = Vec::new();
        for n in nodes {
            let id = n["id"].as_str().unwrap();
            let (arm, origin) = id.split_once('.').unwrap();
            if n.get("unknown").is_some() {
                blockers.insert(origin);
            }
            if let Some(name) = n["field"].as_str() {
                global_inputs.insert(name);
            }
            if path != Some(arm) && !decisive.contains(id) {
                continue;
            }
            if n.get("unknown").is_some() {
                applicable.insert(origin);
            }
            let Some(bits) = read(&n["id"]) else { continue };
            let width = n["bits"].as_u64().unwrap() as u8;
            let mut value = fact(bits, width);
            value["source"] = json!(if n.get("field").is_some() {
                "input"
            } else if matches!(n["op"].as_str(), Some("entry rsp" | "entry rbp")) {
                "synthetic"
            } else {
                "prediction"
            });
            if let Some(field) = n["field"].as_str() {
                fields.entry(field).or_insert_with(Vec::new).push(id);
            }
            if n.get("unknown").is_some() && value["complete"] == true {
                resolved.insert(origin);
            }
            if value["complete"] != true {
                open.push(json!({"id":id,"reason":"one or more operand bits were unavailable"}));
            }
            values.insert(id, value);
        }

        let mut facts = Vec::new();
        let mut known_count = 0;
        let mut relevant = 0;
        let mut relevant_known = 0;
        for field in &self.layout.fields {
            let start = usize::try_from(field.offset)?;
            let size = usize::from(field.bits / 8);
            let end = start.checked_add(size).context("field offset wraps")?;
            ensure!(end <= sample.bytes.len(), "field exceeds captured object");
            let read_le = |bytes: &[u8]| {
                bytes[start..end]
                    .iter()
                    .rev()
                    .fold(0u64, |v, &b| (v << 8) | u64::from(b))
            };
            let bits = Bits {
                known: read_le(sample.known),
                value: read_le(sample.bytes),
            };
            let mut f = fact(bits, field.bits);
            let complete = f["complete"] == true;
            known_count += usize::from(complete);
            let uses = fields.get(field.name.as_str()).cloned().unwrap_or_default();
            if !uses.is_empty() {
                relevant += 1;
                relevant_known += usize::from(complete);
                for id in &uses {
                    ensure!(
                        values[id]["value"] == f["value"]
                            && values[id]["known_mask"] == f["known_mask"],
                        "field binding differs from checked load at {id}"
                    );
                }
            }
            f["name"] = json!(field.name);
            f["range"] = json!([start, end]);
            f["nodes"] = json!(uses);
            facts.push(f);
        }
        let mut versions = BTreeMap::new();
        let mut stores = Vec::new();
        for (i, &(rva, ssa, address, ty, bits)) in trace.stores.iter().enumerate() {
            let offset = address.wrapping_sub(inputs[&Location::Rsp]) as i64;
            let version = versions.entry((offset, ty.bits())).or_insert(0usize);
            *version += 1;
            let node = values
                .keys()
                .find(|id| self.graph.bindings[**id] == ssa && !id.contains(".out"))
                .copied();
            stores.push(
                json!({"order":i+1,"site":addr(rva),"slot":offset,"bits":ty.bits(),
                "version":*version,"id":node,"prediction":fact(bits,ty.bits())}),
            );
        }
        let mut reasons = vec![
            "Each input value belongs to one event. Other invocations can have different inputs.",
            "The stack and home space are synthetic. Stack writes and branch decisions are IR predictions.",
        ];
        if selection == "ambiguous" {
            reasons.push(
                "No unique static path and occurrence could be bound. No values were attached.",
            )
        }
        if skipped {
            reasons.push(
                "This replay did not reach the selected site. It supplies no value for that site.",
            )
        }
        if comparison == "contradiction" {
            reasons.push("The recorded native return conflicts with replay on known bits. Both are retained.")
        }
        if comparison == "partial" {
            reasons.push(
                "Some return bits remain unknown. Agreement on the known bits is insufficient.",
            )
        }
        let id = format!("{}:event-{}", sample.trace_sha256, sample.event);
        let unresolved = applicable.len() - resolved.len();
        Ok(json!({
            "id":id,"event":sample.event,"object":sample.object,"lifetime":[sample.allocated,sample.released],
            "inputs":facts,"comparison":comparison,"native_eax":sample.observed_eax,
            "prediction_eax":prediction,"differential":check,"blocks":blocks,"return_site":addr(ret),
            "selection":selection,"path":path,"output":output,"selected":selected,
            "values":values,"stores":stores,"excluded_by":excluded,
            "delta":{"input_fields":facts.len(),"fields_known":known_count,"used_fields":relevant,
              "used_fields_known":relevant_known,"global_open_inputs":global_inputs.len(),"open_input_names":global_inputs,"sample_unknowns_before":relevant+applicable.len(),"sample_unknowns_after":relevant-relevant_known+unresolved,
              "global_blockers":blockers.len(),"resolved_blockers":resolved.len(),
              "remaining_blockers":unresolved,"incomplete_nodes":open},
            "reasons":reasons
        }))
    }
}
