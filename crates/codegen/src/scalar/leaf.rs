//! Recompile an entire register-only Win64 leaf from a decoded graph.
//! The caller supplies the integer signature. This does not infer an ABI,
//! install code in an image or grant permission to move a particular RVA.
use super::*;
use Location::*;
use ir::Exit;

const ARGUMENTS: [Location; 4] = [Rcx, Rdx, R8, R9];

/// Compile a complete, independently callable leaf returning one u64.
/// Arguments are u64 in Win64 order. The caller must establish the signature,
/// that constants are position independent and that only ABI outputs matter.
/// Neither original instruction bytes nor source register homes reach selection.
pub fn recompile_leaf(graph: &cfg::Graph, arguments: usize) -> Result<Body> {
    let allowed = ARGUMENTS
        .get(..arguments)
        .context("too many integer arguments")?;
    ensure!(
        graph.issues.is_empty()
            && graph.unvisited.is_empty()
            && graph
                .exception
                .as_ref()
                .is_none_or(|info| info.parents.is_empty() && info.handler.is_none()),
        "incomplete or exception-bearing graph"
    );
    let mut pc = graph.range.begin_rva;
    for block in &graph.blocks {
        ensure!(
            block.begin_rva == pc && block.end_rva > pc,
            "non-contiguous blocks"
        );
        for item in &block.instructions {
            let i = &item.instruction;
            ensure!(
                item.rva == pc && (1..=15).contains(&i.len),
                "non-contiguous leaf"
            );
            pc = pc.checked_add(u32::from(i.len)).context("range overflow")?;
            ensure!(i.modifier.is_none(), "modified instruction");
            let supported = match i.flow {
                Flow::Next => {
                    matches!(
                        i.mnemonic,
                        "nop"
                            | "mov"
                            | "movzx"
                            | "lea"
                            | "not"
                            | "neg"
                            | "add"
                            | "sub"
                            | "and"
                            | "andn"
                            | "or"
                            | "xor"
                            | "shl"
                            | "shr"
                            | "sar"
                            | "imul"
                            | "bswap"
                            | "inc"
                            | "dec"
                            | "test"
                            | "cmp"
                    ) || i.mnemonic.starts_with("cmov")
                        || i.mnemonic.starts_with("set")
                }
                Flow::Return => pc == block.end_rva && i.mnemonic == "ret" && i.operands.is_empty(),
                Flow::Conditional | Flow::Jump => {
                    pc == block.end_rva && i.direct_target().is_some()
                }
                _ => false,
            };
            ensure!(supported, "unsupported leaf operation {}", i.mnemonic);
        }
        ensure!(pc == block.end_rva, "incomplete block");
    }
    ensure!(
        pc == graph.range.end_rva && pc > graph.range.begin_rva,
        "incomplete leaf"
    );
    let original = ir::lift(graph)?;
    ensure!(
        original.blocks.len() == graph.blocks.len(),
        "unreachable blocks"
    );
    for b in original.blocks.values() {
        ensure!(
            b.definitions.iter().all(|d| !d.op.is_memory_effect()),
            "memory effect"
        );
        match &b.exit {
            Exit::Return { outputs } => {
                ensure!(
                    outputs.keys().all(|k| Location::FLAGS.contains(k)
                        || matches!(k, Rax | Rcx | Rdx | R8 | R9 | R10 | R11)),
                    "write outside volatile registers"
                );
                ensure!(
                    outputs.get(&Df) == b.params.get(&Df),
                    "direction flag changed"
                );
            }
            Exit::Jump { .. } | Exit::Branch { .. } => {}
            _ => anyhow::bail!("requires local transfers and plain returns"),
        }
    }
    let (optimized, _) = original.optimize()?;
    let body = paths::compile(&optimized, allowed)?;
    body.relift()?;
    Ok(body)
}

#[path = "leaf_paths.rs"]
mod paths;

// Cover base + index * scale + displacement directly from the selected
// value graph. LEA uses 64-bit address inputs even for a 32-bit result,
// where the low 32 bits agree modulo 2^32. Arithmetic flags are scratch.
fn combine(mut plan: select::Plan) -> select::Plan {
    use select::Step;
    let mut uses = BTreeMap::<Value, usize>::new();
    for s in &plan.steps {
        for input in s.lhs.into_iter().chain(s.rhs) {
            *uses.entry(input).or_default() += 1;
        }
    }
    let defs: BTreeMap<_, _> = plan
        .steps
        .iter()
        .filter(|s| uses.get(&s.value) == Some(&1))
        .map(|s| (s.value, *s))
        .collect();
    let scaled = |v| {
        let Step {
            lhs: Some(x),
            action:
                Action::Binary(
                    "imul",
                    Some(Operand::Immediate {
                        raw: k @ (1 | 2 | 4 | 8),
                        ..
                    }),
                ),
            ..
        } = *defs.get(&v)?
        else {
            return None;
        };
        Some((x, k as u8))
    };
    let base = |v| {
        if let Some(Step {
            lhs: Some(x),
            action:
                Action::Binary(
                    "add",
                    Some(Operand::Immediate {
                        raw, encoded_bits, ..
                    }),
                ),
            ..
        }) = defs.get(&v)
        {
            let disp = if *encoded_bits == 8 {
                *raw as i8 as i32
            } else {
                *raw as i32
            };
            (*x, disp)
        } else {
            (v, 0)
        }
    };
    let mut live = std::collections::BTreeSet::from([plan.result]);
    for step in plan.steps.iter_mut().rev() {
        if !live.contains(&step.value) {
            continue;
        }
        if matches!(step.action, Action::Literal(0)) {
            step.action = Action::Zero;
        }
        if let (Action::Binary("add", None), Some(x), Some(y)) = (step.action, step.lhs, step.rhs) {
            let (a, b, scale) = if let Some((index, k)) = scaled(y) {
                (x, index, k)
            } else if let Some((index, k)) = scaled(x) {
                (y, index, k)
            } else {
                (x, y, 1)
            };
            let (a, displacement) = base(a);
            if scale != 1 || displacement != 0 || step.value == plan.result || b != y {
                step.action = Action::Address {
                    scale,
                    displacement,
                };
                step.lhs = Some(a);
                step.rhs = Some(b);
            }
        }
        live.extend(step.lhs);
        live.extend(step.rhs);
    }
    plan.steps.retain(|s| live.contains(&s.value));
    plan
}

// The emitted layout consists of a comparison followed by a forward branch,
// or a scalar return. Decode and reconstruct every successor independently.
pub(super) fn relift(code: Vec<cfg::Located>, end: u32) -> Result<Function> {
    use cfg::{EdgeKind, Resolution};
    let mut blocks = vec![];
    let mut start = 0;
    let mut instructions = vec![];
    let mut targets = std::collections::BTreeSet::new();
    for item in code {
        let at = item.rva;
        let next = at + u32::from(item.instruction.len);
        let target = item.instruction.direct_target();
        let flow = item.instruction.flow;
        instructions.push(item);
        let edge = |kind, dest| cfg::Edge {
            from_rva: at,
            kind,
            target_rva: Some(i64::from(dest)),
            resolution: Resolution::Block,
            target_owner_rva: None,
            slot_rva: None,
        };
        let edges = match flow {
            Flow::Next => continue,
            Flow::Conditional => {
                let dest = u32::try_from(target.context("missing local destination")?)?;
                ensure!(next < dest && dest < end, "invalid forward transfer");
                targets.insert(dest);
                vec![
                    edge(EdgeKind::Taken, dest),
                    edge(EdgeKind::Fallthrough, next),
                ]
            }
            Flow::Return => vec![],
            _ => anyhow::bail!("unexpected transfer in scalar body"),
        };
        blocks.push(cfg::Block {
            begin_rva: start,
            end_rva: next,
            instructions: std::mem::take(&mut instructions),
            edges,
        });
        start = next;
    }
    ensure!(
        start == end
            && targets
                .iter()
                .all(|at| blocks.binary_search_by_key(at, |b| b.begin_rva).is_ok()),
        "invalid generated block boundary"
    );
    ir::lift(&cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: end,
            unwind_rva: None,
        },
        origin: cfg::Origin::LeafCandidate,
        blocks,
        exception: None,
        issues: vec![],
        unvisited: vec![],
    })
}
