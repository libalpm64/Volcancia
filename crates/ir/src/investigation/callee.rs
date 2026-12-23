//! A proved, possibly alignment-dependent RVA can supply a decoding
//! hypothesis. It never supplies a verified edge to the lifter or a
//! concrete register value to the unconditional feedback engine.
use super::*;
use crate::{cfg, x64::Flow};
use anyhow::{Context, bail};

fn label(a: &Analyzer<'_>, rva: u32) -> Result<Json> {
    let s = a
        .map()
        .headers
        .section(rva)
        .context("return outside image sections")?;
    let offset = rva - s.rva;
    let storage = if offset < s.file_size {
        "file_backed"
    } else {
        "zero_fill"
    };
    Ok(
        json!({"rva":addr(rva),"expression":format!("u64(entry.imagebase + {rva:#x})"),
        "section":s.name,"section_offset":format!("{offset:#x}"),"storage":storage}),
    )
}

// Require a verified straight-line IR function and an exact affine
// address with coefficient one on its own image-base input. In particular
// MOV reg,[RIP+disp] cannot be mistaken for LEA reg,[RIP+disp].
fn returned_address(graph: &cfg::Graph) -> Result<(u32, Value)> {
    let f = lift(graph)?;
    f.verify()?;
    let b = &f.blocks[&graph.range.begin_rva];
    let Exit::Return { outputs } = &b.exit else {
        bail!("no ordinary return")
    };
    let &root = outputs.get(&Location::Rax).context("no return register")?;
    let &image = b
        .params
        .get(&Location::ImageBase)
        .context("no image base input")?;
    let mut slots = vec![(Type::I1, Bits::default()); f.value_count()];
    for (&loc, &v) in &b.params {
        slots[v.0 as usize].0 = loc.ty();
    }
    let mut ops = HashMap::new();
    for d in &b.definitions {
        ensure!(
            !d.op.is_memory_effect()
                && !matches!(
                    d.op,
                    Op::Divide { .. } | Op::Undefined | Op::KnownPrefix { .. }
                ),
            "leaf has effects or partial values"
        );
        slots[d.value.0 as usize].0 = d.ty;
        ops.insert(d.value, d.op);
    }
    let mut aliases = HashMap::new();
    let (stats, rel) = symbolic::reduce(&[root], &mut ops, &mut slots, &mut aliases, 32_000);
    ensure!(!stats.budget_cut, "return proof limit");
    let (base, offset) = rel
        .offset(aliases.get(&root).copied().unwrap_or(root))
        .context("non-affine return")?;
    ensure!(base == image, "return depends on another input");
    Ok((u32::try_from(offset).context("return is not an RVA")?, root))
}

fn follow(a: &Analyzer<'_>, mut at: u32, steps: &mut Vec<Json>) -> Result<(u32, u32, Value)> {
    let mut seen = BTreeSet::new();
    let mut intervals = Vec::new();
    for _ in 0..8 {
        ensure!(seen.insert(at), "direct jump cycle");
        let g = a.fragment(at)?;
        let end = g.range.end_rva;
        ensure!(
            intervals.iter().all(|&(lo, hi)| end <= lo || at >= hi),
            "overlapping fragments"
        );
        intervals.push((at, end));
        let (last, prefix) = g.blocks[0]
            .instructions
            .split_last()
            .context("empty fragment")?;
        for loc in g.instructions() {
            steps.push(json!({"site":addr(loc.rva),"instruction":loc.instruction.to_string()}));
        }
        let i = &last.instruction;
        ensure!(i.modifier.is_none(), "modified exit");
        if i.flow == Flow::Jump {
            ensure!(
                prefix
                    .iter()
                    .all(|l| matches!(l.instruction.mnemonic, "nop" | "endbr64")),
                "jump changes state"
            );
            at = u32::try_from(i.direct_target().context("open jump")?)
                .context("jump outside image")?;
            continue;
        }
        ensure!(
            i.flow == Flow::Return && i.mnemonic == "ret" && i.operands.is_empty(),
            "nonstandard return"
        );
        ensure!(
            prefix
                .iter()
                .all(|l| crate::cfg::preserves_frame(&l.instruction)),
            "unmodeled frame"
        );
        let (rva, ssa) = returned_address(&g)?;
        return Ok((at, rva, ssa));
    }
    bail!("direct jump limit")
}

fn compose(a: &Analyzer<'_>, ptr: u32, call: &Json, post: &Json) -> Option<Json> {
    let [path] = call["post_call"]["paths"].as_array()?.as_slice() else {
        return None;
    };
    if post["guards"] != 0 || post["return_site"] != path["return_site"] {
        return None;
    }
    let mut composed = json!({"site":post["return_site"],"registers":post["copies_of_call_rax"],"address":addr(ptr)});
    let test = &path["outputs"]["zf"]["zero_test"];
    let mut reads = vec![];
    for access in path["accesses"].as_array()? {
        let address = &access["address"];
        if access["kind"] != "read" || address["relative_to"] != "post.rax" {
            continue;
        }
        let offset = address["offset"].as_i64()?;
        let at = u32::try_from(i64::from(ptr).checked_add(offset)?).ok()?;
        let bits = access["bits"].as_u64()?;
        let Some(section) = a.map().headers.section(at) else {
            continue;
        };
        if bits == 0 || bits % 8 != 0 || !section.contains(at.checked_add((bits / 8 - 1) as u32)?) {
            continue;
        }
        let info = json!({"site":access["site"],"rva":addr(at),"bits":bits,"contents":"unknown","may_fault":true});
        if test["local"].is_number()
            && test["local"] == access["value"]["local"]
            && test["bits"] == bits
            && access.get("forwarded_from").is_none()
        {
            composed["zero_test"] = info.clone();
        }
        reads.push(info);
    }
    composed["reads"] = Json::Array(reads);
    Some(composed)
}

pub(super) fn inspect(a: &Analyzer<'_>, at: u32, bits: u8, call: &Json, post: &Json) -> Json {
    let mut row = json!({"entry":addr(at),"if_low_image_base_bits_zero":bits,
        "preferred_base_satisfies_guard":a.map().headers.preferred_base.trailing_zeros()>=u32::from(bits),
        "target_verified":false,"status":"stopped",
        "scope":"Conditional on the image-base guard, unchanged code bytes and a normal return. Neither the load address nor the pointed-to contents were observed."});
    let mut steps = vec![];
    match follow(a, at, &mut steps).and_then(|(leaf, ptr, v)| Ok((leaf, ptr, v, label(a, ptr)?))) {
        Ok((leaf, ptr, ssa, object)) => {
            row["status"] = json!("conditional_address_return");
            row["leaf"] = json!(addr(leaf));
            row["leaf_rax"] = object;
            row["leaf_rax"]["ssa"] = json!(ssa);
            row["on_return"] = json!(compose(a, ptr, call, post));
        }
        Err(e) => row["reason"] = json!(e.to_string()),
    }
    row["instructions"] = Json::Array(steps);
    row
}
