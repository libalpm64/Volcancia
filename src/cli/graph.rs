use std::io::{self, BufWriter, Write};
use std::path::PathBuf;

use anyhow::{Context, Result, bail, ensure};
use clap::Args;
use volcanica::{
    ImageMap,
    cfg::{Analyzer, Edge, Graph, Origin, Resolution, ScopeAction},
};

#[derive(Args)]
pub struct Options {
    image: PathBuf,
    /// Hexadecimal RVA in a recorded range or reached candidate, or an exact export.
    #[arg(required_unless_present_any = ["all", "candidates"])]
    target: Option<String>,
    /// Walk every runtime range, including ranges with analysis findings.
    #[arg(long, conflicts_with = "target")]
    all: bool,
    /// List the source and destination of each unresolved ordinary transfer with --all.
    #[arg(long, requires = "all", conflicts_with = "json")]
    unresolved: bool,
    /// List gap candidates with evidence and rejection reasons.
    #[arg(long, conflicts_with_all = ["target", "all", "dot", "strict"])]
    candidates: bool,
    /// Emit a JSON document containing typed operands, blocks, edges and unvisited spans.
    #[arg(long)]
    json: bool,
    /// Emit a Graphviz DOT diagram of one range.
    #[arg(long, conflicts_with_all = ["json", "all"])]
    dot: bool,
    /// Fail on findings, graph issues, unresolved transfers or an inferred selection.
    #[arg(long)]
    strict: bool,
}

pub(super) fn select(map: &ImageMap, text: &str) -> Result<u32> {
    let mut names = map
        .exports
        .iter()
        .filter(|(_, names)| names.iter().any(|n| n == text));
    if let Some((&rva, _)) = names.next() {
        ensure!(
            names.next().is_none(),
            "ambiguous export name, supply an RVA"
        );
        return Ok(rva);
    }
    let Ok(rva) = super::address(text) else {
        bail!("unknown export or invalid RVA {text:?}")
    };
    u32::try_from(rva).context("RVA exceeds 32 bits")
}

pub(super) fn destination(analyzer: &Analyzer<'_>, edge: &Edge) -> String {
    let map = analyzer.map();
    let Some(at) = edge.target_rva else {
        return match edge.slot_rva {
            Some(slot) => match analyzer.imports().get(&slot) {
                Some(name) => format!("indirect via {slot:#x}  {name}"),
                None => format!("indirect via {slot:#x}"),
            },
            None => "indirect".to_string(),
        };
    };
    if at < 0 {
        return format!("-{:#x} (invalid)", at.unsigned_abs());
    }
    let mut result = format!("{at:#x}");
    if edge.resolution != Resolution::Block {
        result.push_str(&format!(" ({:?})", edge.resolution));
        if let Some(owner) = edge.target_owner_rva
            && i64::from(owner) != at
        {
            result.push_str(&format!(
                " {}+{:#x}",
                super::label(map, owner),
                at - i64::from(owner)
            ));
        }
        if let Ok(rva) = u32::try_from(at)
            && !map.names(rva).is_empty()
        {
            result.push_str(&format!(" {}", super::label(map, rva)));
        }
    }
    result
}

fn print_graph(out: &mut impl Write, analyzer: &Analyzer<'_>, graph: &Graph) -> Result<()> {
    let map = analyzer.map();
    let range = graph.range;
    writeln!(
        out,
        "{}  [{:#x}, {:#x})  {:?}  {}",
        super::label(map, range.begin_rva),
        range.begin_rva,
        range.end_rva,
        graph.origin,
        range.unwind_rva.map_or_else(
            || "no recorded unwind".to_owned(),
            |r| format!("unwind {r:#x}")
        )
    )?;
    if let Some(c) = analyzer.discovery()?.candidates.get(&range.begin_rva) {
        writeln!(out, "  inferred from {:?}", c.evidence)?;
    }
    print_exception(out, analyzer, graph, None)?;
    writeln!(
        out,
        "{} blocks   {} instructions   {} edges   {} unresolved   {} unvisited bytes",
        graph.blocks.len(),
        graph.instructions().count(),
        graph.edges().count(),
        graph.unresolved_edges(),
        graph.unvisited_bytes()
    )?;
    for block in &graph.blocks {
        writeln!(out, "\nblock {:#x}", block.begin_rva)?;
        for loc in &block.instructions {
            writeln!(out, "  {:#010x}  {}", loc.rva, loc.instruction)?;
        }
        for edge in &block.edges {
            writeln!(out, "  -> {:?}  {}", edge.kind, destination(analyzer, edge))?;
        }
    }
    for span in &graph.unvisited {
        writeln!(
            out,
            "unvisited [{:#x}, {:#x})",
            span.begin_rva, span.end_rva
        )?;
    }
    for issue in &graph.issues {
        writeln!(out, "! {:#x}  {}", issue.at_rva, issue.reason)?;
    }
    Ok(())
}

pub(super) fn print_exception(
    out: &mut impl Write,
    analyzer: &Analyzer<'_>,
    graph: &Graph,
    frame_rva: Option<u32>,
) -> Result<()> {
    let Some(info) = &graph.exception else {
        return Ok(());
    };
    for parent in &info.parents {
        writeln!(
            out,
            "  chained parent [{:#x}, {:#x})  unwind {:#x}",
            parent.begin_rva, parent.end_rva, parent.unwind_rva
        )?;
    }
    if let Some(h) = &info.handler {
        let name = h
            .import_slot
            .and_then(|slot| analyzer.imports().get(&slot))
            .map_or("", String::as_str);
        writeln!(
            out,
            "  handler {:#x} ({:?}) {name}  owner {:#x}  dispatch={} unwind={}",
            h.target_rva, h.resolution, h.owner_rva, h.dispatch, h.unwind
        )?;
        if let Some(scopes) = &h.scopes {
            writeln!(out, "  C scope records  {}", scopes.len())?;
            for scope in scopes {
                write!(out, "    [{:#x}, {:#x})  ", scope.begin_rva, scope.end_rva)?;
                if frame_rva.is_some_and(|rva| (scope.begin_rva..scope.end_rva).contains(&rva)) {
                    write!(out, "[contains PC]  ")?;
                }
                match scope.action {
                    ScopeAction::Finally { routine_rva } => {
                        writeln!(out, "finally {routine_rva:#x}")?
                    }
                    ScopeAction::Except {
                        filter_rva,
                        landing_rva,
                    } => {
                        let filter =
                            filter_rva.map_or_else(|| "always".into(), |v| format!("{v:#x}"));
                        writeln!(out, "filter {filter}  except {landing_rva:#x}")?;
                    }
                }
            }
        } else {
            writeln!(out, "  opaque language data")?;
        }
    }
    Ok(())
}

fn dot_escape(text: &str) -> String {
    text.replace('\\', "\\\\").replace('"', "\\\"")
}

fn dot(out: &mut impl Write, analyzer: &Analyzer<'_>, graph: &Graph) -> Result<()> {
    let map = analyzer.map();
    let title = dot_escape(&super::label(map, graph.range.begin_rva));
    writeln!(
        out,
        "digraph function {{\n  graph [labelloc=t, label=\"{title}   |   {} unvisited bytes\"];",
        graph.unvisited_bytes()
    )?;
    writeln!(out, "  node [shape=box, fontname=\"Consolas\"];")?;
    for block in &graph.blocks {
        write!(out, "  n{:x} [label=\"", block.begin_rva)?;
        for loc in &block.instructions {
            write!(out, "{:#x}  {}\\l", loc.rva, loc.instruction)?;
        }
        writeln!(out, "\"];")?;
        for (i, edge) in block.edges.iter().enumerate() {
            let target = if let (Resolution::Block, Some(rva)) = (edge.resolution, edge.target_rva)
            {
                format!("n{rva:x}")
            } else {
                let id = format!("exit{:x}_{i}", block.begin_rva);
                writeln!(
                    out,
                    "  {id} [style=dashed, label=\"{}\"];",
                    dot_escape(&destination(analyzer, edge))
                )?;
                id
            };
            writeln!(
                out,
                "  n{:x} -> {target} [label=\"{:?}\"];",
                block.begin_rva, edge.kind
            )?;
        }
    }
    if graph.exception.is_some() {
        let mut text = Vec::new();
        print_exception(&mut text, analyzer, graph, None)?;
        let label = dot_escape(std::str::from_utf8(&text)?).replace('\n', "\\l");
        writeln!(out, "  metadata [shape=note, label=\"{label}\"];")?;
        if !graph.blocks.is_empty() {
            writeln!(
                out,
                "  n{:x} -> metadata [style=dotted, arrowhead=none, label=\"unwind metadata\"];",
                graph.range.begin_rva
            )?;
        }
    }
    for issue in &graph.issues {
        writeln!(
            out,
            "  issue{:x} [color=red, label=\"{:#x}  {}\"];",
            issue.at_rva,
            issue.at_rva,
            dot_escape(&issue.reason)
        )?;
    }
    writeln!(out, "}}")?;
    Ok(())
}

#[derive(Default)]
struct Counts {
    ranges: usize,
    blocks: usize,
    instructions: usize,
    edges: usize,
    bytes: u64,
    unvisited: u64,
    issues: usize,
    unresolved: usize,
    stopped: usize,
    confirmed: usize,
    interior: usize,
    inferred: usize,
    unvisited_targets: usize,
    inside: usize,
    handlers: usize,
    scopes: usize,
    chains: usize,
    indirect: usize,
    named: usize,
    gaps: usize,
    boundary: usize,
}

impl Counts {
    fn include(&mut self, graph: &Graph, analyzer: &Analyzer<'_>) {
        self.ranges += 1;
        if let Some(info) = &graph.exception {
            self.chains += usize::from(!info.parents.is_empty());
            if let Some(handler) = &info.handler {
                self.handlers += 1;
                self.scopes += handler.scopes.as_ref().map_or(0, Vec::len);
            }
        }
        self.blocks += graph.blocks.len();
        self.instructions += graph.instructions().count();
        self.edges += graph.edges().count();
        self.bytes += u64::from(graph.range.end_rva - graph.range.begin_rva);
        self.unvisited += u64::from(graph.unvisited_bytes());
        self.issues += graph.issues.len();
        self.unresolved += graph.unresolved_edges();
        for edge in graph.edges() {
            match edge.resolution {
                Resolution::Indirect => {
                    self.indirect += 1;
                    self.named += usize::from(
                        edge.slot_rva
                            .is_some_and(|r| analyzer.imports().contains_key(&r)),
                    );
                }
                Resolution::OtherRange => self.confirmed += 1,
                Resolution::OtherInstruction => self.interior += 1,
                Resolution::UnvisitedTarget => self.unvisited_targets += 1,
                Resolution::InsideInstruction => self.inside += 1,
                Resolution::InferredEntry => self.inferred += 1,
                Resolution::ExecutableGap => self.gaps += 1,
                Resolution::RangeEnd => self.boundary += 1,
                _ => {}
            }
        }
        self.stopped += usize::from(!graph.issues.is_empty());
    }
}

pub fn run(options: Options) -> Result<()> {
    let bytes = super::read_image(&options.image)?;
    let analyzer = Analyzer::new(&bytes)?;
    let map = analyzer.map();
    let index = analyzer.discovery()?;
    let mut out = BufWriter::new(io::stdout().lock());
    if options.candidates {
        if options.json {
            write!(
                out,
                "{{\"schema\":\"volcanica.discovery.x64.v1\",\"sha256\":\"{}\",\"exports\":",
                map.sha256
            )?;
            serde_json::to_writer(&mut out, &map.exports)?;
            write!(out, ",\"candidates\":")?;
            serde_json::to_writer(&mut out, &index.candidates)?;
            write!(out, ",\"rejected\":")?;
            serde_json::to_writer(&mut out, &index.rejected)?;
            write!(out, ",\"findings\":")?;
            serde_json::to_writer(&mut out, &map.findings)?;
            writeln!(out, "}}")?;
        } else {
            for issue in &map.findings {
                writeln!(out, "! {:#x}  {}", issue.at_rva, issue.reason)?;
            }
            for (&rva, c) in &index.candidates {
                writeln!(
                    out,
                    "{rva:#010x}..{:#010x}  {:?}  {}  {:?}",
                    c.range.end_rva,
                    c.origin,
                    super::label(map, rva),
                    c.evidence
                )?;
            }
            for (&rva, r) in &index.rejected {
                writeln!(out, "! {rva:#010x}  {:?}  {}", r.evidence, r.reason)?;
            }
        }
        out.flush()?;
        return Ok(());
    }
    let mut selected = options
        .target
        .as_deref()
        .map(|target| analyzer.at(select(map, target)?))
        .transpose()?;
    let inferred_selection = selected
        .as_ref()
        .is_some_and(|g| g.origin != Origin::Runtime);
    let ranges: Vec<_> = if let Some(graph) = &selected {
        vec![graph.range.begin_rva]
    } else {
        map.functions.iter().map(|f| f.range.begin_rva).collect()
    };
    let findings: Vec<_> = map
        .findings
        .iter()
        .filter(|issue| {
            options.all
                || issue.function_rva.is_none()
                || issue.function_rva == ranges.first().copied()
        })
        .collect();
    if options.json {
        write!(
            out,
            "{{\"schema\":\"volcanica.cfg.x64.v2\",\"sha256\":\"{}\",\"findings\":",
            map.sha256
        )?;
        serde_json::to_writer(&mut out, &findings)?;
        write!(out, ",\"import_slots\":")?;
        serde_json::to_writer(&mut out, analyzer.imports())?;
        write!(out, ",\"candidates\":")?;
        if options.all {
            serde_json::to_writer(&mut out, &index.candidates)?;
        } else {
            let mut related = std::collections::BTreeMap::new();
            if let Some(graph) = &selected {
                let entries = std::iter::once(graph.range.begin_rva)
                    .chain(graph.edges().filter_map(|e| e.target_owner_rva))
                    .chain(
                        graph
                            .exception
                            .as_ref()
                            .and_then(|info| info.handler.as_ref())
                            .map(|h| h.target_rva),
                    );
                for entry in entries {
                    if let Some(c) = index.candidates.get(&entry) {
                        related.insert(entry, c);
                    }
                }
            }
            serde_json::to_writer(&mut out, &related)?;
        }
        write!(out, ",\"graphs\":[")?;
    } else {
        for issue in &findings {
            eprintln!("! image {:#x}  {}", issue.at_rva, issue.reason);
        }
    }

    let mut total = Counts::default();
    for (i, start) in ranges.into_iter().enumerate() {
        let graph = match selected.take() {
            Some(g) => g,
            None => analyzer.at(start)?,
        };
        total.include(&graph, &analyzer);
        if options.json {
            if i != 0 {
                write!(out, ",")?
            }
            serde_json::to_writer(&mut out, &graph)?;
        } else if options.dot {
            dot(&mut out, &analyzer, &graph)?;
        } else if options.all {
            if options.unresolved {
                for edge in graph.edges().filter(|edge| !edge.resolution.is_resolved()) {
                    writeln!(
                        out,
                        "  range {start:#x}  {:#x}  {:?} -> {}",
                        edge.from_rva,
                        edge.kind,
                        destination(&analyzer, edge)
                    )?;
                }
            }
            for issue in &graph.issues {
                writeln!(
                    out,
                    "! range {start:#x} at {:#x}  {}",
                    issue.at_rva, issue.reason
                )?;
            }
        } else {
            print_graph(&mut out, &analyzer, &graph)?;
        }
    }
    if options.json {
        writeln!(out, "]}}")?
    } else if options.all {
        writeln!(
            out,
            "{} runtime ranges   {} with stops   {} graph issues",
            total.ranges, total.stopped, total.issues
        )?;
        writeln!(
            out,
            "{} blocks   {} instructions   {} edges   {} unresolved",
            total.blocks, total.instructions, total.edges, total.unresolved
        )?;
        writeln!(
            out,
            "{} indirect ({} named imports)   {} inferred   {} executable gaps   {} range ends   {} unvisited targets   {} inside instructions   {} invalid or undecoded",
            total.indirect,
            total.named,
            total.inferred,
            total.gaps,
            total.boundary,
            total.unvisited_targets,
            total.inside,
            total.unresolved
                - total.indirect
                - total.inferred
                - total.gaps
                - total.boundary
                - total.unvisited_targets
                - total.inside
        )?;
        writeln!(
            out,
            "{} verified range entries   {} verified interior targets",
            total.confirmed, total.interior
        )?;
        writeln!(
            out,
            "{} candidate entries ({} leaves)   {} rejected   use --candidates for evidence",
            index.candidates.len(),
            index
                .candidates
                .values()
                .filter(|c| c.origin == Origin::LeafCandidate)
                .count(),
            index.rejected.len()
        )?;
        writeln!(
            out,
            "{} ranges with handlers   {} chained ranges   {} C scope records across ranges",
            total.handlers, total.chains, total.scopes
        )?;
        writeln!(
            out,
            "{} of {} range bytes decoded   {} unvisited",
            total.bytes - total.unvisited,
            total.bytes,
            total.unvisited
        )?;
    }
    out.flush()?;
    ensure!(
        !options.strict
            || (findings.is_empty()
                && total.issues == 0
                && total.unresolved == 0
                && !inferred_selection
                && total.ranges > 0),
        "strict CFG check failed ({} image findings, {} graph issues, {} unresolved edges, {} ranges, inferred selection={})",
        findings.len(),
        total.issues,
        total.unresolved,
        total.ranges,
        inferred_selection
    );
    Ok(())
}
