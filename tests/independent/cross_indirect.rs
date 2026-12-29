//! Source-only Win64 experiment. A and B alternate by register call.
//! The linker exposes both exact entry addresses to the owned harness.
use super::*;
use serde_json::json;
use volcanica::{codegen::structural::Image, sha256};

const ORIGINAL: [&str; 2] = ["cross_a", "cross_b"];
const MIXED: [&str; 2] = ["mixed_a", "mixed_b"];
const SOURCE: &str = include_str!("../native/cross_indirect.s");

fn link(dir: &Path, extra: &str, dest: Option<u32>) -> Vec<u8> {
    fs::write(dir.join("pair.s"), format!("{SOURCE}\n{extra}")).unwrap();
    let mut args = vec![
        "-shared",
        "pair.s",
        "-Wl,--export-all-symbols,--out-implib,pair.a,--image-base,0x180000000,--no-insert-timestamp",
    ];
    let section;
    if let Some(rva) = dest {
        section = format!(
            "-Wl,--section-start,.verify={:#x}",
            0x180000000u64 + u64::from(rva)
        );
        args.push(&section);
    }
    args.extend(["-o", "pair.dll"]);
    gcc(dir, &args);
    let mode = if dest.is_some() {
        "-DMIXED"
    } else {
        "-DORIGINAL"
    };
    gcc(
        dir,
        &["-O2", mode, "harness.c", "pair.a", "-o", "check.exe"],
    );
    fs::read(dir.join("pair.dll")).unwrap()
}

// Four deterministic sweeps, including the two no-recursion base cases
// in each partition. Depth 16 fills the entire trace array.
fn cases() -> Vec<[u64; 2]> {
    let mut seed = 0x5eed_u64;
    (0..4)
        .flat_map(|_| 0..=16)
        .map(|depth| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            [depth, seed]
        })
        .collect()
}

fn bytes(words: impl IntoIterator<Item = u64>) -> Vec<u8> {
    words.into_iter().flat_map(u64::to_le_bytes).collect()
}

fn oracle([depth, mut value]: [u64; 2]) -> [u64; 18] {
    let mut row = [0; 18];
    let mut adjustment = 0;
    for level in 0..=depth {
        let tag = if level % 2 == 0 { 3 } else { 5 };
        value = value.wrapping_mul(3).wrapping_add(tag);
        row[1] = (row[1] << 3) | tag;
        if level < depth {
            adjustment += if level % 2 == 0 { 17 } else { 29 };
            // Normalize only after checking each physical target.
            row[2 + (depth - level - 1) as usize] = 2 - level % 2;
        }
    }
    row[0] = value.wrapping_add(adjustment);
    row
}

fn normalize(raw: &[u64], entries: [u32; 2], inputs: &[[u64; 2]]) -> Result<Vec<u64>, usize> {
    assert_eq!(raw.len(), 2 + inputs.len() * 18);
    assert_eq!(raw[..2], entries.map(u64::from));
    let mut result = raw[2..].to_vec();
    for (i, (row, &[depth, _])) in result.chunks_exact_mut(18).zip(inputs).enumerate() {
        for level in 0..depth as usize {
            let target = 1 - level % 2;
            let at = &mut row[2 + depth as usize - 1 - level];
            if *at != u64::from(entries[target]) {
                return Err(i);
            }
            *at = target as u64 + 1;
        }
    }
    Ok(result)
}

// Before execution, connect the table load and the recorded target to
// the sole register call, with no intervening instruction.
fn site(a: &Analyzer<'_>, at: u32, slot: i32) -> u32 {
    use volcanica::x64::Operand::{Memory, Register};
    let g = a.at(at).unwrap();
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    let mut calls = g
        .instructions()
        .filter(|l| l.instruction.mnemonic == "call");
    let call = calls.next().unwrap();
    assert!(calls.next().is_none());
    assert!(matches!(
        call.instruction.operands.as_slice(),
        [Register {
            name: "r11",
            bits: 64
        }]
    ));
    let [load, record, _] = g
        .blocks
        .iter()
        .flat_map(|b| b.instructions.windows(3))
        .find(|w| w[2].rva == call.rva)
        .unwrap()
    else {
        unreachable!()
    };
    assert_eq!(
        (load.instruction.mnemonic, record.instruction.mnemonic),
        ("mov", "mov")
    );
    assert!(matches!(load.instruction.operands.as_slice(),
        [Register{name:"r11",bits:64}, Memory{base:Some("r9"),index:None,displacement,bits:64,..}]
        if *displacement==slot));
    assert!(matches!(
        record.instruction.operands.as_slice(),
        [
            Memory {
                base: Some("r8"),
                index: Some("rcx"),
                scale: 8,
                displacement: 8,
                bits: 64,
                ..
            },
            Register {
                name: "r11",
                bits: 64
            }
        ]
    ));
    call.rva
}

#[test]
fn execution_pilot_indirect_mutual_recursion() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("harness.c"),
        include_bytes!("../native/cross_indirect.c"),
    )
    .unwrap();
    let inputs = cases();
    let held = inputs.len() / 2;
    let stream = bytes(inputs.iter().flatten().copied());
    fs::write(dir.join("inputs.bin"), &stream).unwrap();
    let original = link(dir, "", None);
    let a = Analyzer::new(&original).unwrap();
    let source = ORIGINAL.map(|s| entry(&a, s));
    functions::inventory(
        &original,
        &[
            ("cross_indirect.a", source[0]),
            ("cross_indirect.b", source[1]),
        ],
    );
    let base = a.map().headers.image_size;
    let layout = Image::new(&a).unwrap();

    let observe = |route: &str,
                   backends: [&str; 2],
                   image: &[u8],
                   entries: [u32; 2],
                   expected: Option<&[u64]>| {
        let linked = Analyzer::new(image).unwrap();
        assert_ne!(entries[0], entries[1]);
        let edges = [0,1].map(|i| {
            let call = site(&linked,entries[i],if i==0 {8} else {0});
            let count: u64 = inputs.iter().map(|p| (p[0]+1-i as u64)/2).sum();
            json!({"from":backends[i],"to":backends[1-i],"caller_rva":entries[i],
                "callee_rva":entries[1-i],"call_rva":call,"kind":"indirect","register":"r11","observations":count})
        });
        run(dir, &dir.join("check.exe"), &[]);
        let path = dir.join("observed.bin");
        let raw_bytes = fs::read(&path).unwrap();
        fs::remove_file(&path).unwrap();
        let (words, tail) = raw_bytes.as_chunks::<8>();
        assert!(tail.is_empty());
        let raw: Vec<_> = words.iter().copied().map(u64::from_le_bytes).collect();
        let observed = normalize(&raw, entries, &inputs).unwrap();
        let generated = expected.is_some();
        let reference: Vec<_> = inputs.iter().copied().flat_map(oracle).collect();
        let expected = expected.unwrap_or(&reference);
        let difference = |candidate: &[u64]| {
            expected
                .chunks_exact(18)
                .zip(candidate.chunks_exact(18))
                .position(|(x, y)| x != y)
        };
        if let Some(i) = difference(&observed) {
            panic!(
                "{route} at case {i}, {:?}: expected {:?}, observed {:?}",
                inputs[i],
                &expected[i * 18..i * 18 + 18],
                &observed[i * 18..i * 18 + 18]
            );
        }

        // Corrupt observations only. No uncontrolled target is ever executed.
        let mut wrong = raw;
        let i = held + 1; // first single-call holdout
        wrong[2 + i * 18 + 2] = u64::from(entries[0]);
        assert_eq!(normalize(&wrong, entries, &inputs), Err(i));
        for field in [0, 1] {
            let mut wrong = observed.clone();
            wrong[held * 18 + field] ^= 1;
            assert_eq!(difference(&wrong), Some(held));
        }
        let row = json!({"case":"cross_indirect","route":route,"image_sha256":sha256(&original),
            "output_sha256":sha256(image),"discovered":true,"emitted":generated.then_some(true),
            "linked":generated.then_some(true),"executed":true,"matched":generated.then_some(inputs.len()),
            "total":inputs.len(),"held_out":held,"paths":["base","single call","mutual recursion"],
            "conditional":generated.then_some(true),
            "detail":{"input_sha256":sha256(&stream),"observation_sha256":sha256(&bytes(observed.iter().copied())),
            "raw_observation_sha256":sha256(&raw_bytes),"edges":edges,"depths":"0..=16",
            "held_out_per_depth":2,"scope":"fixed pair bound by the native harness, four Win64 register arguments",
            "checked":"RAX, ordered path, guard words, each R11 target RVA normalized to A or B",
            "negative_controls":["wrong target","wrong result","wrong path"]}});
        println!("VOLCANICA_PILOT {row}");
        observed
    };
    let expected = observe("native", ["native"; 2], &original, source, None);
    for (route, compact, backends) in [
        ("ssa_to_structural", 0, ["ssa", "structural"]),
        ("structural_to_ssa", 1, ["structural", "ssa"]),
    ] {
        let structural = 1 - compact;
        let src = source[structural];
        let dest = base + (src & 15);
        let f = layout.lift(src).unwrap().relocate(dest).unwrap();
        assert_eq!(f.references.len(), 2);
        assert!(
            f.references
                .iter()
                .all(|r| r.kind == "local" && (dest..f.end_rva).contains(&r.target_rva))
        );
        assert_eq!(f.indirect, 1);
        fs::write(dir.join("body.bin"), &f.bytes).unwrap();
        fs::write(dir.join("row.bin"), f.pdata().unwrap()).unwrap();
        let mut asm = format!(
            ".section .verify,\"xr\"\n.space {}\n.globl {name}\n{name}:\n.incbin \"body.bin\"\n.p2align 4\n",
            src & 15,
            name = MIXED[structural]
        );
        let body = compile_independent(&a, source[compact], 4).unwrap();
        body.source.verify().unwrap();
        body.generated.verify().unwrap();
        assert_eq!(body.calls.len(), 1);
        assert!(matches!(
            body.calls[0].target,
            ExternalTarget::Register { name: "r11" }
        ));
        assert!(
            body.fragment
                .fixups
                .iter()
                .all(|f| matches!(f.target, Reference::Local { .. }))
        );
        emit(MIXED[compact], &body, 0, &mut asm);
        asm.push_str(".section .pdata,\"dr\"\n.incbin \"row.bin\"\n");
        let image = link(dir, &asm, Some(base));
        let linked = Analyzer::new(&image).unwrap();
        assert_eq!(ORIGINAL.map(|s| entry(&linked, s)), source);
        let entries = MIXED.map(|s| entry(&linked, s));
        assert_eq!(entries[structural], dest);
        assert!(entries[compact] >= f.end_rva);
        let row = linked.map().lookup(dest).unwrap();
        assert_eq!(Some(row.range), f.runtime);
        assert_eq!(
            json!(row.unwind),
            json!(a.map().lookup(src).unwrap().unwind)
        );
        assert_eq!(linked.code_bytes(dest, f.end_rva).unwrap(), f.bytes);
        let pc = entries[compact];
        let row = linked.map().lookup(pc).unwrap();
        assert_eq!(row.range.begin_rva, pc);
        body.frame
            .check_unwind(row.unwind.as_ref().unwrap())
            .unwrap();
        assert_eq!(
            linked.code_bytes(pc, row.range.end_rva).unwrap(),
            body.fragment.bytes
        );
        observe(route, backends, &image, entries, Some(&expected));
    }
}
