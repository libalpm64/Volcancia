//! Branch decisions in the static root graph and in bounded, checked IR replay.
//! A block visit identifies a particular version of every local SSA definition.
use super::*;
use crate::ir::eval::RootTrace;
use std::collections::HashSet;

// The same edges and loop regions drive slicing, memory phis and replay.
// For nested loops, count visits to the innermost containing header.
pub(super) fn describe(
    f: &Function,
    control: &flow::Control,
    at: u32,
    flags: &lift::BranchFlags,
) -> Json {
    let Exit::Branch {
        taken, otherwise, ..
    } = &f.blocks[&at].exit
    else {
        unreachable!()
    };
    let cyclic = control.innermost(at).map(|region| {
        let header=region.header;
        let incoming: Vec<_>=header.into_iter().flat_map(|h| &control.incoming[&h]).map(|&id| {
            let edge=control.edges[id];
            json!({"edge":id,"from":addr(edge.from),"site":addr(edge.site),
                "back_edge":edge.back_edge,"arguments":(edge.boundary!=Some(flow::Boundary::UnknownCall)).then(||edge.arguments(f))})
        }).collect();
        let exits: Vec<_>=region.exits.iter().map(|&id| {
            let edge=control.edges[id];
            json!({"edge":id,"site":addr(edge.site),"to":addr(edge.to)})
        }).collect();
        json!({
            "header":header.map(addr),"entries":region.entries.iter().copied().map(addr).collect::<Vec<_>>(),
            "parameters":header.map(|h|&f.blocks[&h].params),"incoming":incoming,
            "includes_function_entry":region.blocks.contains(&f.range.begin_rva),
            "blocks":region.blocks.iter().copied().map(addr).collect::<Vec<_>>(),"exits":exits,
            "scope":"Innermost cyclic region. Iterations count header visits. Call continuations are structural."
        })
    });
    json!({"block":addr(at),"rva":addr(flags.site),"flags":flags.reads.keys().collect::<Vec<_>>(),
        "taken":addr(taken.rva),"fallthrough":addr(otherwise.rva),"loop":cyclic})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inputs {
    image_sha256: String,
    entry_rva: u32,
    branch_rva: u32,
    cases: Vec<Trial>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Trial {
    name: String,
    registers: BTreeMap<String, u64>,
    observed: Option<Vec<Observation>>,
}

// Signedness and flag layout stay out of the interchange format. Each
// observed load is identified by its instruction RVA and unsigned value.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Observation {
    taken: bool,
    flags: BTreeMap<String, u8>,
    loads: BTreeMap<u32, u64>,
}

#[derive(Clone, Copy)]
struct Writer {
    rva: u32,
    visit: usize,
    offset: u8,
}

#[derive(Clone, Serialize)]
struct Load {
    rva: String,
    visit: usize,
    entry_rsp_offset: Option<i64>,
    bits: u8,
    value: Option<String>,
    bytes: Vec<Json>,
}

#[derive(Serialize)]
struct Event {
    visit: usize,
    iteration: Option<usize>,
    taken: bool,
    next: String,
    flags: BTreeMap<Location, Option<u64>>,
    sources: BTreeMap<Location, Json>,
    loads: Vec<Load>,
}

// Keep pointers to versions rather than copying a dependency tree per visit.
type Version = (usize, Value);

#[derive(Debug)]
struct TraceBound(&'static str);

impl std::fmt::Display for TraceBound {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}
impl std::error::Error for TraceBound {}

struct History<'a> {
    defs: HashMap<Value, &'a Definition>,
    parents: HashMap<Version, Version>,
    loads: HashMap<Version, Load>,
}

impl History<'_> {
    fn origin(&self, mut id: Version) -> Version {
        while let Some(&p) = self.parents.get(&id) {
            id = p;
        }
        id
    }

    // Stop at each value-producing load. Address computation and the writer's
    // inputs remain in the static graph. Never guess which earlier visit won.
    fn dependencies(&self, start: Version, budget: &mut usize) -> Result<Vec<&Load>> {
        let mut work = vec![start];
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        while let Some((v, id)) = work.pop() {
            ensure!(
                *budget > 0,
                TraceBound("branch dependency budget exhausted")
            );
            *budget -= 1;
            if !seen.insert((v, id)) {
                continue;
            }
            if let Some(load) = self.loads.get(&(v, id)) {
                out.push(load);
            } else if let Some(&p) = self.parents.get(&(v, id)) {
                work.push(p);
            } else if let Some(d) = self.defs.get(&id) {
                let mut op = d.op;
                op.operands(|arg| work.push((v, *arg)));
            }
        }
        out.sort_by(|a, b| (a.visit, &a.rva).cmp(&(b.visit, &b.rva)));
        Ok(out)
    }
}

fn decisions(
    f: &Function,
    watch: &lift::BranchFlags,
    trace: &RootTrace,
    header: Option<u32>,
) -> Result<Vec<Event>> {
    let mut graph = History {
        defs: f
            .blocks
            .values()
            .flat_map(|b| b.definitions.iter().map(|d| (d.value, d)))
            .collect(),
        parents: HashMap::new(),
        loads: HashMap::new(),
    };
    let mut writers = HashMap::<u64, Writer>::new();
    let mut iteration = 0;
    let mut budget = 100_000;
    let mut events = vec![];
    let mut incoming: Option<&Bindings> = None;
    let history = trace
        .history
        .as_ref()
        .context("branch history unavailable")?;
    for (i, (&at, values)) in trace.blocks.iter().zip(history).enumerate() {
        let visit = i + 1;
        let b = &f.blocks[&at];
        if Some(at) == header {
            iteration += 1;
        }
        if let Some(args) = incoming {
            for (&k, &id) in &b.params {
                graph.parents.insert((visit, id), (i, args[&k]));
            }
        }
        for d in &b.definitions {
            let (address, range, write) = match d.op {
                Op::Load { address, range, .. } => (address, range, false),
                Op::Store { address, range, .. } => (address, range, true),
                Op::LFence => {
                    writers.clear();
                    continue;
                }
                _ => continue,
            };
            let start = values[&address]
                .concrete(Type::I64)
                .context("missing address in checked replay")?;
            let atomic = matches!(range, RangeTag::Atomic(_));
            if atomic {
                writers.clear();
            }
            let mut bytes = Vec::new();
            let value = values[&d.value];
            for offset in 0..d.ty.bits() / 8 {
                let a = start + u64::from(offset);
                if write {
                    if !atomic {
                        writers.insert(
                            a,
                            Writer {
                                rva: d.rva,
                                visit,
                                offset,
                            },
                        );
                    }
                } else {
                    let byte = value.byte(offset).concrete(crate::ir::Type::I8);
                    bytes.push(json!({"value":byte,"writer":writers.get(&a).map(|w|
                        json!({"rva":addr(w.rva),"visit":w.visit,"offset":w.offset}))}));
                }
            }
            if !write {
                graph.loads.insert(
                    (visit, d.value),
                    Load {
                        rva: addr(d.rva),
                        visit,
                        entry_rsp_offset: (STACK_START..STACK_END)
                            .contains(&start)
                            .then(|| start as i64 - RSP as i64),
                        bits: d.ty.bits(),
                        value: value.concrete(d.ty).map(|n| format!("{n:#x}")),
                        bytes,
                    },
                );
            }
        }
        let mut arm = None;
        if let Exit::Branch {
            condition,
            taken,
            otherwise,
        } = &b.exit
        {
            let bit = values[condition]
                .concrete(Type::I1)
                .context("unknown checked branch")?;
            arm = Some(bit);
            if b.exit_rva == watch.site {
                ensure!(events.len() < 64, TraceBound("64 branch visits exceeded"));
                let mut sources = BTreeMap::new();
                for (&flag, &v) in &watch.reads {
                    let (n, source) = graph.origin((visit, v));
                    let producer = graph.defs.get(&source);
                    sources.insert(
                        flag,
                        json!({"visit":n,"rva":producer.map(|d|addr(d.rva)),
                        "kind":match producer {
                            None=>"entry",
                            Some(d) if matches!(d.op,Op::Undefined)=>"undefined",
                            _=>"definition",
                        }}),
                    );
                }
                let loaded = graph.dependencies((visit, *condition), &mut budget)?;
                ensure!(
                    loaded.len() <= 64,
                    TraceBound("more than 64 loads feed one branch")
                );
                events.push(Event {
                    visit,
                    iteration: header.map(|_| iteration),
                    taken: bit != 0,
                    next: addr(if bit != 0 { taken.rva } else { otherwise.rva }),
                    flags: watch
                        .available
                        .iter()
                        .map(|(&loc, id)| (loc, values[id].concrete(Type::I1)))
                        .collect(),
                    sources,
                    loads: loaded.into_iter().cloned().collect(),
                });
            }
        }
        incoming = None;
        if let Some(&next) = trace.blocks.get(visit) {
            let target = b
                .exit
                .edges(arm)
                .find(|t| t.rva == next)
                .context("no edge for checked visit")?;
            if matches!(b.exit, Exit::Call { .. } | Exit::UnknownTarget { .. }) {
                writers.clear();
            } else {
                incoming = Some(&target.arguments);
            }
        }
    }
    Ok(events)
}

const RSP: u64 = 0x10008;
const STACK_START: u64 = RSP - 4096;
const STACK_END: u64 = RSP + 40;

// Supplied answers never seed replay. Compare a load only when its site is
// unambiguous for this occurrence. Unknown bits cannot count as a match.
fn compare(observed: &[Observation], events: &[Event]) -> Result<&'static str> {
    if observed.len() != events.len() {
        return Ok("contradiction");
    }
    let mut partial = false;
    for (o, e) in observed.iter().zip(events) {
        if o.taken != e.taken {
            return Ok("contradiction");
        }
        for (k, &v) in &o.flags {
            let loc = k.parse::<Location>().map_err(anyhow::Error::msg)?;
            ensure!(
                Location::FLAGS.contains(&loc) && v <= 1,
                "invalid flag observation"
            );
            match e.flags.get(&loc).copied().flatten() {
                None => partial = true,
                Some(n) if n != u64::from(v) => return Ok("contradiction"),
                _ => {}
            }
        }
        for (&rva, &v) in &o.loads {
            let site = addr(rva);
            let mut reads = e.loads.iter().filter(|l| l.rva == site);
            match (reads.next(), reads.next()) {
                (Some(l), None) if l.value.is_some() => {
                    if l.value.as_deref() != Some(&format!("{v:#x}")) {
                        return Ok("contradiction");
                    }
                }
                _ => partial = true,
            }
        }
    }
    Ok(if partial { "partial" } else { "matched" })
}

impl Investigation {
    /// Evaluate a small, image-bound register matrix on original and optimized
    /// IR. Only synthetic writable regions exist. Never load a PE or follow a
    /// runtime target. Direct calls are outside this root-only trace contract.
    pub fn branch_replay(&self, bytes: &[u8]) -> Result<Json> {
        let watch = self
            .branch
            .as_ref()
            .context("branch cases require --focus branch:HEX_RVA")?;
        ensure!(bytes.len() <= 1_048_576, "branch cases exceed 1 MiB");
        let inputs: Inputs = serde_json::from_slice(bytes)?;
        let f = &self.function;
        let subject = &self.full["subject"];
        ensure!(
            subject["image_sha256"] == inputs.image_sha256
                && inputs.entry_rva == f.range.begin_rva
                && inputs.branch_rva == watch.site,
            "branch cases belong to a different image, entry or branch"
        );
        ensure!(
            (1..=16).contains(&inputs.cases.len()),
            "expected 1 to 16 cases"
        );
        ensure!(
            !f.blocks
                .values()
                .any(|b| matches!(b.exit, Exit::Call { .. })),
            "branch replay does not enter direct callees"
        );
        let (optimized, _) = f.optimize()?;
        let mut memory = Snapshot::default();
        memory.scratch(STACK_START, 4096)?;
        memory.scratch(RSP + 8, 32)?;
        memory.scratch(0x20000, 512)?;
        let header = self.full["branch"]["loop"]["header"]
            .as_str()
            .map(|s| u32::from_str_radix(&s[2..], 16))
            .transpose()?;
        let mut rows = vec![];
        let mut names = BTreeSet::new();
        for case in &inputs.cases {
            ensure!(
                (1..=64).contains(&case.name.len()) && names.insert(&case.name),
                "empty, long or duplicate case name"
            );
            let mut regs = BTreeMap::from([(Location::Rsp, RSP)]);
            for (k, &v) in &case.registers {
                let loc = k.parse::<Location>().map_err(anyhow::Error::msg)?;
                ensure!(
                    Location::GPRS.contains(&loc) && regs.insert(loc, v).is_none(),
                    "expected distinct GPRs excluding RSP"
                );
            }
            let mut trace = RootTrace {
                history: Some(Vec::new()),
                ..Default::default()
            };
            let result = f.checked_with_trace(&optimized, &regs, &memory, 20_000, Some(&mut trace));
            let stopped = |rva, kind: &str, reason: String| {
                json!({"name":case.name,"registers":case.registers,
                "observed":case.observed,"comparison":"stopped","events":[],
                "stop":{"rva":addr(rva),"kind":kind,"reason":reason},"check":null,"return_rva":null})
            };
            if let Some((at, kind)) = trace.incomplete {
                rows.push(stopped(at, kind, format!("{:#}", result.unwrap_err())));
                continue;
            }
            let (run, check) = result.with_context(|| format!("branch case {}", case.name))?;
            let events = match decisions(f, watch, &trace, header) {
                Ok(events) => events,
                Err(err) if err.is::<TraceBound>() => {
                    rows.push(stopped(watch.site, "trace_limit", err.to_string()));
                    continue;
                }
                Err(err) => return Err(err),
            };
            let comparison = if run.return_rva.is_none() {
                "stopped"
            } else if let Some(obs) = &case.observed {
                compare(obs, &events)?
            } else {
                "unobserved"
            };
            let stop = run
                .frontier
                .as_ref()
                .map(|x| json!({"kind":x.kind,"rva":addr(x.site_rva)}))
                .or_else(|| {
                    run.finding
                        .as_ref()
                        .map(|x| json!({"kind":x.kind,"rva":addr(x.site_rva)}))
                });
            rows.push(
                json!({"name":case.name,"registers":case.registers,"events":events,
                "observed":case.observed,"comparison":comparison,"stop":stop,
                "return_rva":run.return_rva.map(addr),"check":check}),
            );
        }
        Ok(
            json!({"schema":"volcanica.branch-replay.x64.v1","subject":subject,
            "input_sha256":crate::sha256(bytes),"cases":rows,
            "scope":"Checked IR predictions for supplied inputs. Visits count root blocks. Byte writers use concrete replay addresses. Only supplied observations are compared. A match covers one run."}),
        )
    }
}
