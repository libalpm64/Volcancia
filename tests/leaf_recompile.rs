use volcanica::{cfg, codegen::scalar::recompile_leaf, x64::decode_typed};

fn graph(bytes: &[u8]) -> cfg::Graph {
    let mut instructions = vec![];
    let mut rva = 0;
    while (rva as usize) < bytes.len() {
        let instruction = decode_typed(&bytes[rva as usize..], rva).unwrap();
        let len = instruction.len;
        instructions.push(cfg::Located { rva, instruction });
        rva += u32::from(len);
    }
    cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: rva,
            unwind_rva: None,
        },
        origin: cfg::Origin::LeafCandidate,
        blocks: vec![cfg::Block {
            begin_rva: 0,
            end_rva: rva,
            instructions,
            edges: vec![],
        }],
        exception: None,
        issues: vec![],
        unvisited: vec![],
    }
}

// Split test-owned streams at declared block boundaries. The lifter also
// checks the edges against their decoded instruction targets.
fn blocks(bytes: &[u8], ends: &[u32]) -> cfg::Graph {
    use volcanica::x64::Flow;
    let mut g = graph(bytes);
    let mut code = g.blocks.pop().unwrap().instructions.into_iter().peekable();
    let mut begin = 0;
    for &end in ends {
        let mut instructions = vec![];
        while code.peek().is_some_and(|i| i.rva < end) {
            instructions.push(code.next().unwrap());
        }
        let last = instructions.last().unwrap();
        let edge = |kind, target_rva| cfg::Edge {
            kind,
            from_rva: last.rva,
            target_rva,
            resolution: cfg::Resolution::Block,
            target_owner_rva: None,
            slot_rva: None,
        };
        let dest = last.instruction.direct_target();
        let edges = match last.instruction.flow {
            Flow::Conditional => vec![
                edge(cfg::EdgeKind::Taken, dest),
                edge(cfg::EdgeKind::Fallthrough, Some(end.into())),
            ],
            Flow::Jump => vec![edge(cfg::EdgeKind::Jump, dest)],
            Flow::Next => vec![edge(cfg::EdgeKind::Fallthrough, Some(end.into()))],
            Flow::Return => vec![],
            _ => panic!("expected a test terminator"),
        };
        g.blocks.push(cfg::Block {
            begin_rva: begin,
            end_rva: end,
            instructions,
            edges,
        });
        begin = end;
    }
    assert_eq!(begin, bytes.len() as u32);
    g
}

#[test]
fn branch_join_carries_distinct_incoming_values() {
    use volcanica::ir::{Location::*, Type};
    // Unsigned comparison, two definitions of RAX and a common addition.
    let g = blocks(
        &[
            0x48, 0x39, 0xd1, 0x72, 5, 0x4c, 0x89, 0xc0, 0xeb, 3, 0x4c, 0x89, 0xc8, 0x48, 0x83,
            0xc0, 7, 0xc3,
        ],
        &[5, 10, 13, 18],
    );
    let body = recompile_leaf(&g, 4).unwrap();
    let f = body.relift().unwrap();
    assert_eq!(f.blocks.len(), 3);
    for (x, y) in [(0, 1), (1, 0), (0, 0), (u64::MAX, 1)] {
        let end = f
            .run(&[(Rcx, x), (Rdx, y), (R8, 20), (R9, 40)].into(), 1000)
            .unwrap();
        assert_eq!(
            end.outputs[&Rax].concrete(Type::I64),
            Some(if x < y { 47 } else { 27 })
        );
    }
    assert!(recompile_leaf(&g, 3).is_err());
    // No declared argument for the predicate even if both results are literals.
    let g = blocks(
        &[
            0x48, 0x85, 0xd2, 0x74, 3, 0x31, 0xc0, 0xc3, 0xb8, 1, 0, 0, 0, 0xc3,
        ],
        &[5, 8, 14],
    );
    assert!(recompile_leaf(&g, 1).is_err());
    let cycle = blocks(&[0x48, 0x85, 0xc9, 0x75, 0xfb, 0x31, 0xc0, 0xc3], &[5, 8]);
    assert!(recompile_leaf(&cycle, 1).is_err());
    // A SETcc write to AL does not clear the high bytes of RAX.
    assert!(
        recompile_leaf(
            &graph(&[0x48, 0x89, 0xc8, 0x48, 0x85, 0xd2, 0x0f, 0x94, 0xc0, 0xc3]),
            2
        )
        .is_err()
    );
}

#[test]
fn branches_expand_to_rel32_and_validate_the_complete_stream() {
    use volcanica::{
        ir::{Location::*, Type},
        x64::Operand,
    };
    // TEST RCX, RCX with a long nonzero arm.
    let mut code = vec![0x48, 0x85, 0xc9, 0x0f, 0x84, 164, 0, 0, 0, 0x48, 0x89, 0xd0];
    for _ in 0..40 {
        code.extend([0x48, 0x6b, 0xc0, 3]);
    }
    code.extend([0xc3, 0x4c, 0x89, 0xc0, 0xc3]);
    let g = blocks(&code, &[9, 173, 177]);
    let mut body = recompile_leaf(&g, 3).unwrap();
    let f = body.relift().unwrap();
    assert!(matches!(
        body.instructions[1].decoded.operands[0],
        Operand::Relative {
            encoded_bits: 32,
            ..
        }
    ));
    for x in [0, 1] {
        let end = f
            .run(&[(Rcx, x), (Rdx, 7), (R8, 42)].into(), 10000)
            .unwrap();
        let expected = if x == 0 {
            42
        } else {
            7u64.wrapping_mul(3u64.wrapping_pow(40))
        };
        assert_eq!(end.outputs[&Rax].concrete(Type::I64), Some(expected));
    }
    body.bytes[body.instructions[1].offset as usize + 2] ^= 1;
    assert!(body.relift().is_err());
}

#[test]
fn address_selection_preserves_negative_offsets_and_wrapping() {
    use volcanica::ir::{Location::*, Type};
    for scale in 0..4 {
        for displacement in [-129i32, -128, -1, 0, 127, 128, i32::MIN, i32::MAX] {
            let mut bytes = vec![0x48, 0x8d, 0x84, 0x11 | (scale << 6)];
            bytes.extend(displacement.to_le_bytes());
            bytes.push(0xc3);
            let body = recompile_leaf(&graph(&bytes), 2).unwrap();
            assert_eq!(body.instructions.len(), 2);
            assert_eq!(body.instructions[0].decoded.mnemonic, "lea");
            let f = body.relift().unwrap();
            for (x, y) in [
                (0, 0),
                (1, u64::MAX),
                (u64::MAX, 1),
                (1 << 63, 1 << 63),
                (49, 97),
            ] {
                let end = f.run(&[(Rcx, x), (Rdx, y)].into(), 10000).unwrap();
                let expected = x
                    .wrapping_add(y << scale)
                    .wrapping_add_signed(displacement as i64);
                assert_eq!(end.outputs[&Rax].concrete(Type::I64), Some(expected));
            }
        }
    }
    let zero = recompile_leaf(&graph(&[0x31, 0xc0, 0xc3]), 0).unwrap();
    assert_eq!(zero.bytes.len(), 3);
}

#[test]
fn strict_leaf_boundary_is_checked_before_optimization() {
    let mut add = graph(&[0x48, 0x89, 0xc8, 0x48, 0x01, 0xd0, 0xc3]);
    assert!(recompile_leaf(&add, 2).is_ok());
    assert!(recompile_leaf(&add, 1).is_err());
    assert!(recompile_leaf(&add, 5).is_err());
    assert!(volcanica::codegen::scalar::compile(&volcanica::ir::lift(&add).unwrap()).is_err());
    add.blocks[0].instructions[1].rva += 1;
    assert!(recompile_leaf(&add, 2).is_err());
    for bytes in [
        &[0x48, 0x8b, 0x01, 0x48, 0x89, 0xd0, 0xc3][..], // overwritten load
        &[0x48, 0x89, 0x11, 0x48, 0x89, 0xd0, 0xc3],     // store
        &[0x48, 0x89, 0xcb, 0x48, 0x89, 0xd0, 0xc3],     // clobber RBX
        &[0x48, 0x89, 0xe0, 0xc3],                       // return RSP
        &[0x48, 0xf7, 0xf1, 0x48, 0x89, 0xc8, 0xc3],     // dead division can fault
        &[0xfd, 0x48, 0x89, 0xc8, 0xc3],                 // STD
        &[0x48, 0x89, 0xc8, 0xc2, 0x08, 0x00],           // callee stack cleanup
        &[0x48, 0x89, 0xc8],                             // missing RET
        &[0x48, 0x89, 0xc8, 0xc3, 0x90],                 // bytes after RET
        &[0x48, 0x89, 0xc8, 0x75, 0x00, 0xc3],           // branch
    ] {
        assert!(recompile_leaf(&graph(bytes), 4).is_err(), "{bytes:x?}");
    }
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn replace_all_exports_in_freshly_linked_dll() {
    use cfg::Analyzer;
    use std::{fmt::Write, fs, path::Path, process::Command};
    const NAMES: [&str; 24] = [
        "price",
        "distance",
        "scaled",
        "blend",
        "shifted",
        "reverse_bytes",
        "low_word",
        "constant_value",
        "invert",
        "discount",
        "scale_word",
        "combine",
        "choose",
        "equal_price",
        "signed_choice",
        "nested",
        "narrow_choice",
        "mask_choice",
        "joined",
        "absolute_gap",
        "greater",
        "in_range",
        "issame",
        "has_mask",
    ];
    fn run(dir: &Path, program: &Path, args: &[&str]) {
        let out = Command::new(program)
            .current_dir(dir)
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{program:?} {args:?} {} {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
    fn export(a: &Analyzer<'_>, name: &str) -> u32 {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let gcc = Path::new("gcc");
    fs::write(dir.join("leaf.c"), include_str!("native/leaf.c")).unwrap();
    run(
        dir,
        gcc,
        &[
            "-O2",
            "-shared",
            "-fno-ipa-icf",
            "-fno-align-jumps",
            "-fno-align-labels",
            "leaf.c",
            "-Wl,--out-implib,leaf.a",
            "-o",
            "leaf.dll",
        ],
    );
    run(
        dir,
        gcc,
        &["-O2", "-DCALLER", "leaf.c", "leaf.a", "-o", "caller.exe"],
    );
    let caller = dir.join("caller.exe");
    run(dir, &caller, &[]);
    let expected = fs::read(dir.join("returns.bin")).unwrap();
    assert_eq!(expected.len(), 65536 * 8 * NAMES.len());
    fs::remove_file(dir.join("returns.bin")).unwrap();
    let original = fs::read(dir.join("leaf.dll")).unwrap();
    let a = Analyzer::new(&original).unwrap();
    let mut asm = String::from(".text\n");
    let mut exports = String::from("EXPORTS\n");
    let mut plans = vec![];
    // Deliberately reorder the functions. Only the names cross the link boundary.
    for name in NAMES.into_iter().rev() {
        let entry = export(&a, name);
        let g = a.at(entry).unwrap();
        let body = recompile_leaf(&g, 4).unwrap_or_else(|e| panic!("{name}: {e:#}"));
        assert_eq!(body.frame_bytes, 0);
        writeln!(exports, "{name}").unwrap();
        writeln!(
            asm,
            ".globl {name}\n.seh_proc {name}\n{name}:\n.seh_endprologue"
        )
        .unwrap();
        for byte in &body.bytes {
            writeln!(asm, ".byte {byte}").unwrap();
        }
        writeln!(asm, ".seh_endproc").unwrap();
        plans.push((name, entry, g.range.end_rva - entry, body));
    }
    fs::write(dir.join("generated.s"), asm).unwrap();
    fs::write(dir.join("generated.def"), exports).unwrap();
    fs::rename(dir.join("leaf.dll"), dir.join("original.dll")).unwrap();
    run(
        dir,
        gcc,
        &["-shared", "generated.s", "generated.def", "-o", "leaf.dll"],
    );
    let image = fs::read(dir.join("leaf.dll")).unwrap();
    let b = Analyzer::new(&image).unwrap();
    assert_eq!(b.map().exports.len(), NAMES.len());
    let mut moved = 0;
    let mut resized = 0;
    for (name, old, size, body) in plans {
        let new = export(&b, name);
        let graph = b.at(new).unwrap();
        let section = b.map().headers.section(new).unwrap();
        let start = (new - section.rva + section.file_offset) as usize;
        assert_eq!(graph.range.end_rva - new, body.bytes.len() as u32);
        assert_eq!(image[start..start + body.bytes.len()], body.bytes);
        assert!(graph.issues.is_empty() && graph.unvisited.is_empty());
        volcanica::ir::lift(&graph).unwrap();
        moved += usize::from(old != new);
        resized += usize::from(size as usize != body.bytes.len());
        println!(
            "{name}: {old:#x} -> {new:#x}, {size} -> {} bytes",
            body.bytes.len()
        );
    }
    assert!(moved > 0 && resized > 0);
    run(dir, &caller, &[]);
    let actual = fs::read(dir.join("returns.bin")).unwrap();
    assert_eq!(actual.len(), expected.len());
    for (i, (x, y)) in expected
        .as_chunks::<8>()
        .0
        .iter()
        .zip(actual.as_chunks::<8>().0)
        .enumerate()
    {
        assert_eq!(x, y, "{} input {}", NAMES[i % NAMES.len()], i / NAMES.len());
    }
    println!(
        "{} rebuilt exports, {moved} moved, {resized} resized, {} native comparisons",
        NAMES.len(),
        expected.len() / 8
    );
}

#[test]
fn andn_alias_width_and_flags() {
    use std::collections::BTreeMap;
    use volcanica::ir::{self, Location::*, Type};
    for (vex, mask, sign) in [(0xf0, u64::MAX, 63), (0x70, u32::MAX as u64, 31)] {
        // andn rcx, rcx, rdx (or its 32-bit form), mov rax, rcx, ret
        let g = graph(&[0xc4, 0xe2, vex, 0xf2, 0xca, 0x48, 0x89, 0xc8, 0xc3]);
        let f = ir::lift(&g).unwrap();
        for (a, b) in [(0, u64::MAX), (u64::MAX, 1), (10, 15), (0, 1u64 << 63)] {
            let state = BTreeMap::from([(Rcx, a), (Rdx, b), (Cf, 1), (Of, 1), (Pf, 1), (Af, 1)]);
            let run = f.run(&state, 100).unwrap();
            let result = !a & b & mask;
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(result));
            for (flag, value) in [
                (Sf, Some(result >> sign)),
                (Zf, Some(u64::from(result == 0))),
                (Cf, Some(0)),
                (Of, Some(0)),
                (Af, None),
                (Pf, None),
            ] {
                assert_eq!(run.outputs[&flag].concrete(Type::I1), value, "{flag:?}");
            }
        }
    }
}
