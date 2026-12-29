//! Relink three source-owned functions. Rebind only their two explicit
//! E8 calls and verify the resulting edges, byte streams and unwind records
//! before running the program. Original destinations remain mapped.
use super::*;
use serde_json::json;
use volcanica::{
    cfg::EdgeKind,
    codegen::{framed::CallerIndex, structural::Image},
    sha256,
};

const LABELS: [&str; 3] = ["copy_outer", "copy_middle", "copy_leaf"];
const HELD: usize = 64;
type Input = [u64; 4];

fn inputs() -> Vec<Input> {
    let mut cases = vec![];
    for n in [
        0u64,
        1,
        2,
        7,
        8,
        0x7f,
        0x80,
        0xff,
        0x100,
        0xffff,
        0x80000000,
        0xffffffff,
        1 << 63,
        (1 << 63) - 1,
        u64::MAX - 1,
        u64::MAX,
    ] {
        cases.push([n, n.rotate_left(17), !n, n.wrapping_mul(3)]);
    }
    // The last 64 inputs are held out, fixed before the first link.
    let mut seed = 0xbe9a_5b1d_c39e_f107u64;
    cases.extend((0..HELD).map(|_| {
        std::array::from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        })
    }));
    assert_eq!(
        cases
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        cases.len()
    );
    cases
}

fn oracle([a, b, c, d]: Input) -> [u64; 5] {
    let first = a.wrapping_add(b);
    let second = first ^ d;
    let third = second.wrapping_add(d.wrapping_add(c));
    [
        (third ^ b).wrapping_add(0x35) ^ 0x5a,
        first,
        second,
        third,
        d,
    ]
}

fn link(dir: &Path, fixture: &str, copies: Option<(u32, &str)>) -> Vec<u8> {
    let mut args = vec![
        "-O2",
        "-Wall",
        "-Werror",
        "check.c",
        "chain.s",
        "-Wl,--image-base,0x140000000,--no-insert-timestamp",
    ];
    let mut source = String::new();
    let place;
    if let Some((start, text)) = copies {
        source.push_str(".set rebuilt,1\n");
        fs::write(dir.join("copies.s"), text).unwrap();
        place = format!(
            "-Wl,--section-start,.verify={:#x}",
            0x140000000u64 + u64::from(start)
        );
        args.extend(["copies.s", &place]);
    }
    source.push_str(fixture);
    fs::write(dir.join("chain.s"), source).unwrap();
    args.extend(["-o", "chain.exe"]);
    gcc(dir, &args);
    fs::read(dir.join("chain.exe")).unwrap()
}

// Require a unique, decoded direct call at each non-leaf entry.
fn direct(a: &Analyzer<'_>, pc: u32) -> Option<(u32, u32)> {
    let g = a.at(pc).unwrap();
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    let mut calls = g.edges().filter(|e| e.kind == EdgeKind::Call);
    let site = calls.next()?;
    assert!(calls.next().is_none());
    let to = u32::try_from(site.target_rva.unwrap()).unwrap();
    let code = a.code_bytes(site.from_rva, site.from_rva + 5).unwrap();
    assert_eq!(code[0], 0xe8);
    assert_eq!(
        (site.from_rva + 5).checked_add_signed(i32::from_le_bytes(code[1..].try_into().unwrap())),
        Some(to)
    );
    Some((site.from_rva, to))
}

fn chain(a: &Analyzer<'_>, pcs: [u32; 3]) -> Option<[u32; 2]> {
    let driver = entry(a, "cross_driver");
    let (_, start) = direct(a, driver)?;
    let (first, mid) = direct(a, pcs[0])?;
    let (second, end) = direct(a, pcs[1])?;
    ([start, mid, end] == pcs && direct(a, end).is_none()).then_some([first, second])
}

fn expected_bytes(bytes: &[u8], at: u32, call: Option<u32>, dest: Option<u32>) -> Vec<u8> {
    let mut result = bytes.to_vec();
    assert_eq!(call.is_some(), dest.is_some());
    if let (Some(offset), Some(to)) = (call, dest) {
        let i = offset as usize;
        assert_eq!(result[i], 0xe8);
        let delta = i32::try_from(i64::from(to) - i64::from(at + offset + 5)).unwrap();
        result[i + 1..i + 5].copy_from_slice(&delta.to_le_bytes());
    }
    result
}

struct Copy {
    bytes: Vec<u8>,
    call: Option<u32>,
    original_unwind: Option<u32>,
}

fn copies(
    a: &Analyzer<'_>,
    src: [u32; 3],
    bodies: &[Independent],
    kinds: [&str; 3],
) -> (String, [u32; 3], Vec<Copy>) {
    let image = Image::new(a).unwrap();
    let mut start = a.map().headers.image_size;
    let mut asm = String::new();
    let mut fragments = vec![];
    let mut placed = [0; 3];
    for i in 0..3 {
        // Distinct padding prevents either edge from retaining the old
        // relative displacement just because an entire chain moved.
        let padding = i as u32 * 16;
        let at = start + padding;
        placed[i] = at;
        let label = LABELS[i];
        let callee = src.get(i + 1).copied();
        writeln!(asm, ".section .verify,\"xr\"\n.p2align 4").unwrap();
        if padding != 0 {
            writeln!(asm, ".space {padding},0xcc").unwrap();
        }
        let piece = if kinds[i] == "ssa" {
            let body = &bodies[i];
            let symbols: Vec<_> = callee.map(|pc| (pc, LABELS[i + 1])).into_iter().collect();
            assert_eq!(body.fragment.fixups.len(), symbols.len());
            let call = callee.map(|target| {
                let fix = &body.fragment.fixups[0];
                assert_eq!(fix.bits, 32);
                assert_eq!(fix.offset + 4, fix.relative_to_end);
                assert!(matches!(fix.target,Reference::Image{rva} if rva==i64::from(target)));
                fix.offset - 1
            });
            emit_with_symbols(label, body, &symbols, &mut asm);
            Copy {
                bytes: body.fragment.bytes.clone(),
                call,
                original_unwind: None,
            }
        } else {
            assert_eq!(kinds[i], "structural");
            let f = image.lift(src[i]).unwrap().relocate(at).unwrap();
            assert_eq!(f.retained, 0);
            assert_eq!(f.references.len(), usize::from(callee.is_some()));
            let call = callee.map(|target| {
                let r = &f.references[0];
                assert_eq!((r.kind, r.target_rva), ("external", target));
                assert_eq!(direct(a, src[i]), Some((r.source_rva, target)));
                let offset = r.relocated_rva - at;
                assert_eq!(offset, r.source_rva - src[i]);
                assert_eq!(
                    expected_bytes(&f.bytes, at, Some(offset), Some(target)),
                    f.bytes
                );
                offset
            });
            writeln!(asm, ".globl {label}\n{label}:").unwrap();
            for (n, b) in f.bytes.iter().enumerate() {
                if let Some(offset) = call {
                    let i0 = offset as usize + 1;
                    if n == i0 {
                        writeln!(asm, ".long {} - . - 4", LABELS[i + 1]).unwrap();
                    }
                    if (i0..i0 + 4).contains(&n) {
                        continue;
                    }
                }
                writeln!(asm, ".byte {b}").unwrap();
            }
            writeln!(asm, ".section .pdata,\"dr\"").unwrap();
            for byte in f.pdata().unwrap() {
                writeln!(asm, ".byte {byte}").unwrap();
            }
            Copy {
                bytes: f.bytes,
                call,
                original_unwind: Some(f.runtime.unwrap().unwind_rva),
            }
        };
        start = (at + piece.bytes.len() as u32).next_multiple_of(16);
        fragments.push(piece);
    }
    (asm, placed, fragments)
}

fn compare(expected: &[u8], actual: &[u8]) -> Option<usize> {
    assert_eq!(expected.len(), actual.len());
    expected.iter().zip(actual).position(|(a, b)| a != b)
}

#[test]
fn execution_pilot_cross_calls() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let samples = inputs();
    let input: Vec<_> = samples
        .iter()
        .flatten()
        .copied()
        .flat_map(u64::to_le_bytes)
        .collect();
    fs::write(dir.join("inputs.bin"), &input).unwrap();
    fs::write(dir.join("check.c"), include_str!("../native/cross_calls.c")).unwrap();
    let fixture = include_str!("../native/cross_calls.s");
    // This shortened width is a static negative control. Never run it.
    let short = fixture.replace("movq %rax,32(%rsp)", "movl %eax,32(%rsp)");
    let invalid = link(dir, &short, None);
    let bad = Analyzer::new(&invalid).unwrap();
    let mut owner = entry(&bad, "cross_outer");
    let bad_index = CallerIndex::build(&bad).unwrap();
    for _ in 0..2 {
        let (site, callee) = direct(&bad, owner).unwrap();
        let (body, proof) = bad_index.compile(callee).unwrap();
        assert!(body.is_none());
        let contract = proof.unwrap();
        assert_eq!(contract.blocker, Some("missing outgoing bytes"));
        assert_eq!(contract.callers.len(), 1);
        assert_eq!(contract.callers[0].site_rva, site);
        assert_eq!(contract.callers[0].missing, [44..48]);
        owner = callee;
    }
    let native = link(dir, fixture, None);
    let a = Analyzer::new(&native).unwrap();
    let outer = entry(&a, "cross_outer");
    let middle = direct(&a, outer).unwrap().1;
    let leaf = direct(&a, middle).unwrap().1;
    let src = [outer, middle, leaf];
    functions::inventory(
        &native,
        &[
            ("cross_calls.outer", outer),
            ("cross_calls.middle", middle),
            ("cross_calls.leaf", leaf),
        ],
    );
    let index = CallerIndex::build(&a).unwrap();
    let mut bodies = vec![compile_independent(&a, outer, 4).unwrap()];
    for (parent, callee) in [(outer, middle), (middle, leaf)] {
        let (result, proof) = index.compile(callee).unwrap();
        let c = proof.unwrap();
        assert_eq!(c.blocker, None, "{c:?}");
        assert_eq!(c.minimum_slots, 5);
        assert_eq!(c.required, [40..48]);
        assert_eq!(c.callers.len(), 1);
        assert_eq!(c.callers[0].caller_rva, parent);
        assert!(c.callers[0].missing.is_empty());
        bodies.push(result.unwrap());
    }
    for body in &bodies {
        body.source.verify().unwrap();
        body.generated.verify().unwrap();
        assert!(body.memory_equivalence.is_none());
    }
    let mut reference = vec![];
    for (route, kinds) in [
        ("native", ["native"; 3]),
        ("ssa_to_structural", ["ssa", "structural", "ssa"]),
        ("structural_to_ssa", ["structural", "ssa", "structural"]),
    ] {
        let generated = route != "native";
        let (binary, pcs, parts) = if generated {
            let (asm, pcs, parts) = copies(&a, src, &bodies, kinds);
            (
                link(dir, fixture, Some((a.map().headers.image_size, &asm))),
                pcs,
                parts,
            )
        } else {
            (native.clone(), src, vec![])
        };
        let linked = Analyzer::new(&binary).unwrap();
        let sites = chain(&linked, pcs).expect("wrong linked destination");
        if generated {
            let linked_index = CallerIndex::build(&linked).unwrap();
            for i in 0..2 {
                let (previous, original_target) = direct(&a, src[i]).unwrap();
                assert_ne!(original_target - previous, pcs[i + 1] - sites[i]);
                let (body, proof) = linked_index.compile(pcs[i + 1]).unwrap();
                let c = proof.unwrap();
                assert_eq!(c.blocker, None, "{c:?}");
                assert_eq!(c.minimum_slots, 5);
                assert_eq!(c.required, [40..48]);
                assert_eq!(c.callers.len(), 1);
                assert_eq!(c.callers[0].caller_rva, pcs[i]);
                assert_eq!(c.callers[0].site_rva, sites[i]);
                assert!(c.callers[0].missing.is_empty());
                assert!(body.unwrap().memory_equivalence.is_none());
            }
        }
        let invalid = [pcs[0], pcs[1], if generated { src[2] } else { pcs[0] }];
        assert!(chain(&linked, invalid).is_none());
        for (i, &pc) in pcs.iter().enumerate() {
            let row = linked.map().lookup(pc).unwrap();
            assert_eq!(row.range.begin_rva, pc);
            bodies[i]
                .frame
                .check_unwind(row.unwind.as_ref().unwrap())
                .unwrap();
            if generated {
                assert!(!src.contains(&pc));
                let piece = &parts[i];
                if let Some(original) = piece.original_unwind {
                    assert_eq!(row.range.unwind_rva, original);
                }
                let expected =
                    expected_bytes(&piece.bytes, pc, piece.call, pcs.get(i + 1).copied());
                assert_eq!(linked.code_bytes(pc, row.range.end_rva).unwrap(), expected);
            }
        }
        run(dir, &dir.join("chain.exe"), &[]);
        let path = dir.join("observed.bin");
        let observed = fs::read(&path).unwrap();
        fs::remove_file(path).unwrap();
        if !generated {
            let predicted: Vec<_> = samples
                .iter()
                .copied()
                .flat_map(oracle)
                .flat_map(u64::to_le_bytes)
                .collect();
            assert_eq!(compare(&predicted, &observed), None);
            for offset in [0, 8, 16, 24, 32] {
                let mut wrong = observed.clone();
                wrong[offset] ^= 1;
                assert_eq!(compare(&observed, &wrong), Some(offset));
            }
            reference = observed.clone();
        } else if let Some(at) = compare(&reference, &observed) {
            panic!(
                "{route} input {:?}, byte {}, expected {}, observed {}",
                samples[at / 40],
                at % 40,
                reference[at],
                observed[at]
            );
        }
        let edges: Vec<_> = (0..2)
            .map(|i| {
                json!({
                    "from":kinds[i],"to":kinds[i+1],"caller_rva":pcs[i],
                    "callee_rva":pcs[i+1],"call_rva":sites[i],"argument_5_bytes":8
                })
            })
            .collect();
        let report = json!({
            "case":"cross_calls","route":route,"image_sha256":sha256(&native),
            "output_sha256":sha256(&binary),"discovered":true,"emitted":generated.then_some(true),
            "linked":generated.then_some(true),"executed":true,"matched":generated.then_some(samples.len()),
            "total":samples.len(),"held_out":HELD,"paths":["outer -> middle -> leaf"],
            "conditional":generated.then_some(false),
            "detail":{"edges":edges,"input_sha256":sha256(&input),"observation_sha256":sha256(&observed),
            "functions":["outer","middle","leaf"],"entry_rva":pcs[0],"memory_words":4,
            "unwind_records":3,"held_out_matched":generated.then_some(HELD),
            "negative_controls":["short fifth argument at both edges (offline)","wrong callee","wrong return","one wrong byte per shared word"],
            "scope":"Win64 direct calls using a live four-word buffer and initialized fifth arguments. Original code remains mapped. No exceptional or indirect paths."}
        });
        println!("VOLCANICA_PILOT {report}");
    }
}
