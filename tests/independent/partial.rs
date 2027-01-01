//! Source-owned Win64 fixture. Only the selected leaf is rebuilt. Check
//! both native call destinations before accepting the observation stream.
use super::*;
use std::collections::BTreeMap;
use volcanica::{
    codegen::{framed::CallerIndex, structural::Image},
    sha256,
};

const CALLERS: [&str; 2] = ["seeded_full", "seeded_split"];
const WRAPPERS: &str = r#".text
.macro begin name
.globl \name
.seh_proc \name
\name:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movq %r8,32(%rsp)
.endm
.macro finish
call TARGET
# Copy the actual home bytes out independently of the register result.
movq 32(%rsp),%r11
movq (%rsp),%r10
movq %r10,(%r11)
addq $40,%rsp
ret
.seh_endproc
.endm
begin seeded_full
movq %rdx,(%rsp)
finish
begin seeded_split
notq %rdx
movl %edx,(%rsp)
shrq $32,%rdx
movl %edx,4(%rsp)
finish
"#;
const HARNESS: &str = r#"
#include <stdint.h>
#include <stdio.h>
typedef uint64_t u64;
__declspec(dllimport) u64 seeded_full(u64,u64,u64*);
__declspec(dllimport) u64 seeded_split(u64,u64,u64*);
int main(void) {
    FILE *in=fopen("inputs.bin","rb"), *out=fopen("observed.bin","wb");
    if (!in || !out) return 1;
    u64 args[2];
    while (fread(args, sizeof args, 1, in)==1) {
        for (int i=0; i<2; ++i) {
            u64 cells[3]={0x12345678,0,0xabcdef01};
            u64 result=i ? seeded_split(args[0],args[1],&cells[1])
                         : seeded_full(args[0],args[1],&cells[1]);
            if (cells[0]!=0x12345678 || cells[2]!=0xabcdef01) return 2;
            u64 pair[2]={result,cells[1]};
            if (fwrite(pair,sizeof pair,1,out)!=1) return 3;
        }
    }
    return ferror(in) || fclose(in) || fclose(out);
}
"#;

#[derive(Debug)]
struct Case {
    caller: usize,
    held_out: bool,
    byte: u64,
    home: u64,
}

// Fixed before comparing any routes. Each partition exercises all 256
// replacement bytes through each caller. Neither partition is sampled.
fn inputs() -> (Vec<Case>, Vec<u8>) {
    let mut cases = vec![];
    let mut stream = vec![];
    for (held_out, mut seed) in [(false, 1u64), (true, 0x4c3b_a291_175e_620d)] {
        for byte in 0..=255u64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            stream.extend(byte.to_le_bytes());
            stream.extend(seed.to_le_bytes());
            for (caller, home) in [seed, !seed].into_iter().enumerate() {
                cases.push(Case {
                    caller,
                    held_out,
                    byte,
                    home,
                });
            }
        }
    }
    (cases, stream)
}

type Observation = (u64, u64);

fn observe(dir: &Path, image: &[u8], target: u32) -> Vec<Observation> {
    let a = Analyzer::new(image).unwrap();
    for name in CALLERS {
        let g = a.at(entry(&a, name)).unwrap();
        let calls: Vec<_> = g
            .edges()
            .filter(|e| e.kind == volcanica::cfg::EdgeKind::Call)
            .map(|e| e.target_rva)
            .collect();
        assert_eq!(calls, [Some(i64::from(target))], "{name}");
    }
    run(dir, &dir.join("check.exe"), &[]);
    let path = dir.join("observed.bin");
    let bytes = fs::read(&path).unwrap();
    fs::remove_file(path).unwrap();
    let (records, tail) = bytes.as_chunks::<16>();
    assert!(tail.is_empty());
    records
        .iter()
        .map(|r| {
            (
                u64::from_le_bytes(r[..8].try_into().unwrap()),
                u64::from_le_bytes(r[8..].try_into().unwrap()),
            )
        })
        .collect()
}

fn interpret(body: &Independent, case: &Case) -> Observation {
    use ir::Location::{Rax, Rcx, Rsp};
    let mut bytes = case.home.to_le_bytes();
    let mut memory = ir::Snapshot::default();
    memory.insert_writable(0x7010, &bytes).unwrap();
    let inputs = BTreeMap::from([(Rsp, 0x7008), (Rcx, case.byte)]);
    let (state, _) = body
        .source
        .run_checked(&body.generated, &inputs, &memory, 1000)
        .unwrap_or_else(|e| panic!("IR {case:?} {e:#}"));
    assert!(state.return_rva.is_some() && state.frontier.is_none() && state.finding.is_none());
    assert_eq!((state.loads, state.stores, state.written.len()), (1, 1, 1));
    bytes[2] = state.written[&0x7012].concrete(ir::Type::I8).unwrap() as u8;
    (
        state.outputs[&Rax].concrete(ir::Type::I64).unwrap(),
        u64::from_le_bytes(bytes),
    )
}

fn first_difference(a: &[Observation], b: &[Observation]) -> Option<usize> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).position(|(x, y)| x != y)
}

#[test]
fn execution_pilot_two_callers() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let (cases, stream) = inputs();
    assert_eq!(cases.len(), 1024);
    let held = cases.iter().filter(|c| c.held_out).count();
    assert_eq!(held, 512);
    fs::write(dir.join("inputs.bin"), &stream).unwrap();
    fs::write(dir.join("harness.c"), HARNESS).unwrap();
    let link = |target: &str, extra: &str, section: Option<u32>| {
        let asm = format!(
            "{}\n{}\n{}",
            WRAPPERS.replace("TARGET", target),
            HOME_READER,
            extra
        );
        write_assembly(dir.join("seed.s"), asm).unwrap();
        let mut args = vec![
            "-shared",
            "seed.s",
            "-Wl,--export-all-symbols,--image-base,0x180000000,--no-insert-timestamp",
        ];
        let place;
        if let Some(start) = section {
            place = format!(
                "-Wl,--section-start,.verify={:#x}",
                0x180000000u64 + u64::from(start)
            );
            args.push(&place);
        } else {
            args.push("-Wl,--out-implib,seed.a");
        }
        args.extend(["-o", "seed.dll"]);
        gcc(dir, &args);
        fs::read(dir.join("seed.dll")).unwrap()
    };
    let original = link("read_home", "", None);
    gcc(dir, &["-O2", "harness.c", "seed.a", "-o", "check.exe"]);
    let a = Analyzer::new(&original).unwrap();
    let src = entry(&a, "read_home");
    functions::inventory(&original, &[("partial", src)]);
    let section = a.map().headers.image_size;
    let dest = section + (src & 15);
    let expected = observe(dir, &original, src);
    let oracle: Vec<_> = cases
        .iter()
        .map(|c| {
            let changed = (c.home & !(255 << 16)) | (c.byte << 16);
            (changed, changed)
        })
        .collect();
    assert_eq!(first_difference(&oracle, &expected), None);
    for memory in [true, false] {
        let mut wrong = expected.clone();
        if memory {
            wrong[held].1 ^= 1;
        } else {
            wrong[held].0 ^= 1;
        }
        assert_eq!(first_difference(&expected, &wrong), Some(held));
    }

    let report = |route: &str,
                  image: Option<&[u8]>,
                  conditional: Option<bool>,
                  observations: &[Observation],
                  at: u32| {
        if let Some(i) = first_difference(&expected, observations) {
            panic!(
                "{route} first disagreement at {i} {:?} expected {:?} observed {:?}",
                cases[i], expected[i], observations[i]
            );
        }
        let generated = matches!(route, "structural" | "ssa");
        let row = serde_json::json!({
            "case":"partial","route":route,"image_sha256":sha256(&original),
            "output_sha256":image.map(sha256),"discovered":true,
            "emitted":generated.then_some(true),"linked":generated.then_some(true),
            "executed":true,"matched":(route!="native").then_some(cases.len()),
            "total":cases.len(),"held_out":held,"paths":CALLERS,"conditional":conditional,
            "detail":{
                "leaf":"read_home","rva":at,"input_sha256":sha256(&stream),
                "per_caller":[cases.iter().filter(|c|c.caller==0).count(),cases.iter().filter(|c|c.caller==1).count()],
                "held_out_per_caller":256,"checked":"RAX and post-call home bytes",
                "negative_controls":["wrong result","wrong home byte"],
                "scope":if route=="ir" {"leaf only, modeled entry from each caller, checked source and generated IR"} else {"both native callers"},
                "memory_equivalence":conditional==Some(true)
            }
        });
        println!("VOLCANICA_PILOT {row}");
    };
    report("native", Some(&original), None, &expected, src);

    // Append a structural copy with its exact .pdata row. Keep the source
    // body and its unwind data mapped. Both wrappers must call the copy.
    let structure = Image::new(&a).unwrap().lift(src).unwrap();
    assert_eq!(structure.graph().blocks.len(), 1);
    let fragment = structure.relocate(dest).unwrap();
    assert!(fragment.references.is_empty());
    let prefix = format!(".section .verify,\"xr\"\n.space {}\n", src & 15);
    fs::write(dir.join("body.bin"), &fragment.bytes).unwrap();
    fs::write(dir.join("row.bin"), fragment.pdata().unwrap()).unwrap();
    let extra = format!(
        "{prefix}copied:\n.incbin \"body.bin\"\n.section .pdata,\"dr\"\n.incbin \"row.bin\"\n"
    );
    let structural = link("copied", &extra, Some(section));
    let b = Analyzer::new(&structural).unwrap();
    assert_eq!(
        b.map().lookup(dest).unwrap().range,
        fragment.runtime.unwrap()
    );
    assert_eq!(
        b.code_bytes(dest, fragment.end_rva).unwrap(),
        fragment.bytes
    );
    assert_eq!(entry(&b, "read_home"), src);
    let observed = observe(dir, &structural, dest);
    report(
        "structural",
        Some(&structural),
        Some(false),
        &observed,
        dest,
    );

    // Independently select instructions from SSA and emit fresh unwind
    // directives. No structural fragment is an input to this link.
    let index = CallerIndex::build(&a).unwrap();
    let (result, _) = index.compile_with_boundaries(src).unwrap();
    let body = result.expect("read_home SSA emission");
    body.source.verify().unwrap();
    body.generated.verify().unwrap();
    assert_eq!(body.memory_equivalence.as_ref().unwrap().reads.len(), 1);
    assert!(body.fragment.fixups.is_empty());
    let mut assembly = prefix;
    emit("copied", &body, 0, &mut assembly);
    let ssa = link("copied", &assembly, Some(section));
    let c = Analyzer::new(&ssa).unwrap();
    let row = c.map().lookup(dest).unwrap();
    assert_eq!(row.range.begin_rva, dest);
    body.frame
        .check_unwind(row.unwind.as_ref().unwrap())
        .unwrap();
    assert_eq!(
        c.code_bytes(dest, row.range.end_rva).unwrap(),
        body.fragment.bytes
    );
    let observations = observe(dir, &ssa, dest);
    report("ssa", Some(&ssa), Some(true), &observations, dest);
    let execution: Vec<_> = cases.iter().map(|case| interpret(&body, case)).collect();
    report("ir", None, Some(true), &execution, src);
}
