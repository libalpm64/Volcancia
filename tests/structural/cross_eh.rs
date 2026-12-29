//! Link two generated GNU C++ frames. Only the relocation of the direct
//! outer -> inner call belongs to this fixture's linker. Original code,
//! including the observers, throw site and SEH personality, stays mapped.
use super::*;
use std::{io::Write, path::Path, process::Stdio};
use volcanica::{
    codegen::{framed::RangeCompiler, structural::Fragment},
    sha256,
};

const SOURCE: &[u8] = include_bytes!("../native/cross_eh.cpp");
const INPUT: &[u8] = b"0\n1\n2\n3\n4\n5\n6\n7\n";
const FLAGS: &[&str] = &[
    "-O0",
    "-fno-reorder-blocks-and-partition",
    "-Wl,--image-base,0x140000000,--no-insert-timestamp",
];

fn link(dir: &Path, section: u32, asm: &str) -> Vec<u8> {
    fs::write(dir.join("copy.s"), asm).unwrap();
    let out = Command::new("g++")
        .current_dir(dir)
        .args(FLAGS)
        .arg(format!(
            "-Wl,--section-start,.verify={:#x}",
            0x140000000u64 + u64::from(section)
        ))
        .args(["frames.cpp", "copy.s", "-o", "pair.exe"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    fs::read(dir.join("pair.exe")).unwrap()
}

fn seed(dir: &Path, section: u32) -> Vec<u8> {
    // Both rows are reserved before measuring the original xdata layout.
    link(
        dir,
        section,
        &format!(
            r#"
.section .verify,"xr"
.globl copied_outer
copied_outer:
.byte 0xcc,0xcc
.section .pdata,"dr"
.long {section},{section}+1,0
.long {section}+1,{section}+2,0
"#
        ),
    )
}

fn export(a: &Analyzer<'_>, name: &str) -> u32 {
    *a.map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|s| s == name))
        .unwrap()
        .0
}

fn direct_call(a: &Analyzer<'_>, entry: u32, callee: u32) -> u32 {
    let graph = a.at(entry).unwrap();
    let sites: Vec<_> = graph
        .instructions()
        .filter(|l| {
            l.instruction.mnemonic == "call" && l.instruction.direct_target() == Some(callee.into())
        })
        .map(|l| {
            assert_eq!(l.instruction.len, 5);
            l.rva
        })
        .collect();
    let [pc] = sites.as_slice() else {
        panic!("expected a unique direct call from {entry:#x} to {callee:#x}: {sites:x?}")
    };
    *pc
}

fn emit(
    a: &Analyzer<'_>,
    compiler: &RangeCompiler<'_, '_>,
    entry: u32,
    dest: u32,
    route: &str,
) -> Fragment {
    let f = match route {
        "structural" => Image::new(a)
            .unwrap()
            .lift(entry)
            .unwrap()
            .relocate(dest)
            .unwrap(),
        "ssa" => {
            let body = compiler.compile_exception(entry, dest).unwrap();
            body.ssa.verify().unwrap();
            assert!(!body.ssa.entries().is_empty());
            assert!(body.paired_reads.is_empty() && body.paired_call_reads.is_empty());
            assert!(body.input_contract.is_none() && body.pinned_return.is_none());
            body.fragment
        }
        _ => unreachable!(),
    };
    assert_eq!(f.begin_rva, dest);
    assert_eq!(f.retained, 0);
    assert_eq!(
        f.runtime.unwrap().unwind_rva,
        a.map().lookup(entry).unwrap().range.unwind_rva
    );
    let table = f.exception_table.as_ref().unwrap();
    assert_eq!(table.personality, "__gxx_personality_seh0");
    assert!(
        table
            .ranges
            .iter()
            .any(|r| r.action != 0 && r.landing_offset.is_some())
    );
    f
}

fn bind(
    dir: &Path,
    section: u32,
    outer: &Fragment,
    inner: &Fragment,
    source_inner: u32,
    site: u32,
) -> Vec<u8> {
    let edge = outer
        .references
        .iter()
        .find(|r| r.source_rva == site)
        .unwrap();
    assert_eq!((edge.kind, edge.target_rva), ("external", source_inner));
    let offset = (edge.relocated_rva - outer.begin_rva) as usize;
    let call = decode_typed(&outer.bytes[offset..], edge.relocated_rva).unwrap();
    assert_eq!(
        (call.mnemonic, call.len, call.direct_target()),
        ("call", 5, Some(source_inner.into()))
    );
    assert_eq!(outer.bytes[offset], 0xe8);
    // The emitted (unbound) form still calls the original function and
    // would pass an output-only check. Require the new edge independently.
    let binds_inner = |bytes: &[u8]| {
        decode_typed(&bytes[offset..], edge.relocated_rva).is_ok_and(|i| {
            i.mnemonic == "call" && i.len == 5 && i.direct_target() == Some(inner.begin_rva.into())
        })
    };
    assert!(!binds_inner(&outer.bytes));
    let table = outer.exception_table.as_ref().unwrap();
    assert!(table.ranges.iter().any(|r| r.landing_offset.is_some()
        && r.start_offset <= offset as u32
        && offset as u32 + 5 <= r.end_offset));
    fs::write(dir.join("outer.bin"), &outer.bytes).unwrap();
    fs::write(dir.join("inner.bin"), &inner.bytes).unwrap();
    fs::write(
        dir.join("pair.bin"),
        [outer.pdata().unwrap(), inner.pdata().unwrap()].concat(),
    )
    .unwrap();
    // Carry over the CALL opcode. The assembler resolves its displacement
    // to the other generated function at the original instruction width.
    let asm = format!(
        r#"
.section .verify,"xr"
.space {pad}
.globl copied_outer
copied_outer:
.incbin "outer.bin",0,{prefix}
.long copied_inner - . - 4
.incbin "outer.bin",{suffix}
.space {gap}
copied_inner:
.incbin "inner.bin"
.section .pdata,"dr"
.incbin "pair.bin"
"#,
        pad = outer.begin_rva - section,
        prefix = offset + 1,
        suffix = offset + 5,
        gap = inner.begin_rva - outer.end_rva
    );
    let bytes = link(dir, section, &asm);
    let b = Analyzer::new(&bytes).unwrap();
    for f in [outer, inner] {
        assert_eq!(
            b.map().lookup(f.begin_rva).unwrap().range,
            f.runtime.unwrap()
        );
        let rebound = Image::new(&b)
            .unwrap()
            .lift(f.begin_rva)
            .unwrap()
            .relocate(f.begin_rva + 0x100000)
            .unwrap();
        assert_eq!(
            serde_json::to_value(&rebound.exception_table).unwrap(),
            serde_json::to_value(&f.exception_table).unwrap()
        );
    }
    let linked = b.code_bytes(outer.begin_rva, outer.end_rva).unwrap();
    assert!(binds_inner(linked));
    assert_eq!(&linked[..offset + 1], &outer.bytes[..offset + 1]);
    assert_eq!(&linked[offset + 5..], &outer.bytes[offset + 5..]);
    assert_eq!(
        b.code_bytes(inner.begin_rva, inner.end_rva).unwrap(),
        inner.bytes
    );
    assert_eq!(
        direct_call(&b, outer.begin_rva, inner.begin_rva),
        edge.relocated_rva
    );
    bytes
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
struct Seen {
    mode: i32,
    held_out: bool,
    value: i32,
    escaped: bool,
    inner_cleanups: i32,
    outer_cleanups: i32,
    cleanup_order: i32,
}

fn observe(dir: &Path, native: bool, base: u32, pcs: [u32; 2]) -> Vec<Seen> {
    let mut cmd = Command::new(dir.join("pair.exe"));
    if !native {
        cmd.arg("copy");
    }
    let mut child = cmd
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(INPUT).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{:?} {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    let mut observed = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let v: Vec<i64> = line
            .split_whitespace()
            .map(|w| w.parse().unwrap())
            .collect();
        assert_eq!(v.len(), 8);
        assert_eq!(v[0], i as i64);
        assert_eq!(
            [v[6], v[7]].map(|d| u32::try_from(i64::from(base) + d).unwrap()),
            pcs,
            "actual executing frames for mode {i}"
        );
        let mode = i as i32;
        assert!(matches!(v[2], 0 | 1));
        observed.push(Seen {
            mode,
            held_out: mode >= 4,
            value: v[1].try_into().unwrap(),
            escaped: v[2] == 1,
            inner_cleanups: v[3].try_into().unwrap(),
            outer_cleanups: v[4].try_into().unwrap(),
            cleanup_order: v[5].try_into().unwrap(),
        });
    }
    assert_eq!(observed.len(), 8);
    observed
}

#[test]
fn cross_eh_execution_pilot() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("frames.cpp"), SOURCE).unwrap();
    let probe = seed(dir, 0x4000000);
    let section = Analyzer::new(&probe)
        .unwrap()
        .map()
        .headers
        .sections
        .iter()
        .filter(|s| s.name != ".verify")
        .map(|s| s.rva + s.virtual_size.max(s.file_size))
        .max()
        .unwrap()
        .next_multiple_of(4096);
    let original = seed(dir, section);
    let a = Analyzer::new(&original).unwrap();
    let outer = export(&a, "outer_frame");
    let inner = export(&a, "inner_frame");
    functions::inventory(
        &original,
        &[("cross_eh.outer", outer), ("cross_eh.inner", inner)],
    );
    let site = direct_call(&a, outer, inner);
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut oracle: Vec<_> = (0..8)
        .map(|mode| Seen {
            mode,
            held_out: mode >= 4,
            value: 10 + mode + 100 * (mode % 4),
            escaped: mode % 4 == 3,
            inner_cleanups: 1,
            outer_cleanups: 1,
            cleanup_order: 12,
        })
        .collect();
    let version = Command::new("g++").arg("--version").output().unwrap();
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap();
    for (route, from, to, pad) in [
        ("native", "native", "native", 0),
        ("ssa_to_structural", "ssa", "structural", 0),
        ("structural_to_ssa", "structural", "ssa", 256),
    ] {
        let native = route == "native";
        let (bytes, caller, callee) = if native {
            (original.clone(), outer, inner)
        } else {
            let dest = a.map().headers.image_size + pad + (outer & 15);
            let caller = emit(&a, &compiler, outer, dest, from);
            let next = caller.end_rva.next_multiple_of(16) + (inner & 15);
            let callee = emit(&a, &compiler, inner, next, to);
            (
                bind(dir, section, &caller, &callee, inner, site),
                caller.begin_rva,
                callee.begin_rva,
            )
        };
        let b = Analyzer::new(&bytes).unwrap();
        assert_eq!(export(&b, "outer_frame"), outer);
        let call = direct_call(&b, caller, callee);
        let pcs = [(caller, "mark_outer"), (callee, "mark_inner")]
            .map(|(entry, symbol)| direct_call(&b, entry, export(&b, symbol)) + 5);
        let image_hash = sha256(&bytes);
        assert_eq!(sha256(&fs::read(dir.join("pair.exe")).unwrap()), image_hash);
        let seen = observe(dir, native, outer, pcs);
        let difference = |expected: &[Seen]| seen.iter().zip(expected).position(|(l, r)| l != r);
        assert_eq!(seen.len(), oracle.len());
        if let Some(i) = difference(&oracle) {
            panic!(
                "{route} mode {i}: expected {:?}, observed {:?}",
                oracle[i], seen[i]
            );
        }
        if native {
            oracle = seen.clone();
            let mut wrong = seen.clone();
            wrong[6].cleanup_order = 21;
            assert_eq!(difference(&wrong), Some(6));
            wrong[6] = seen[6].clone();
            wrong[7].escaped = false;
            assert_eq!(difference(&wrong), Some(7));
        }
        let mut controls = vec!["reversed cleanup order", "missed propagation"];
        if !native {
            controls.push("unbound edge to original callee");
        }
        let report = serde_json::json!({
            "case":"cross_eh","route":route,"image_sha256":sha256(&original),
            "output_sha256":image_hash,"discovered":true,"emitted":(!native).then_some(true),
            "linked":(!native).then_some(true),"executed":true,"matched":(!native).then_some(seen.len()),
            "total":seen.len(),"held_out":seen.iter().filter(|s|s.held_out).count(),
            "conditional":(!native).then_some(false),
            "paths":["normal_return","inner_catch","outer_catch","outward_propagation"],
            "detail":{
                "input_sha256":sha256(INPUT),"observation_sha256":sha256(&serde_json::to_vec(&seen).unwrap()),
                "observations":seen,"fixture_sha256":sha256(SOURCE),
                "compiler":version.lines().next().unwrap(),"flags":FLAGS,"section_rva":section,
                "interpreter":"not run","negative_controls":controls,
                "scope":"Two GNU C++ frames in one image. The test linker binds one direct call. Original helpers, exception runtime and xdata stay mapped.",
                "edges":[{"from":from,"to":to,"caller_rva":caller,"callee_rva":callee,
                    "caller_unwind_rva":b.map().lookup(caller).unwrap().range.unwind_rva,
                    "callee_unwind_rva":b.map().lookup(callee).unwrap().range.unwind_rva,
                    "call_rva":call,"caller_witness_rva":pcs[0],"callee_witness_rva":pcs[1],"executions":seen.len()}]
            }
        });
        println!("VOLCANICA_PILOT {report}");
    }
}
