//! Source-owned callers only. Relink their generated fragments against the
//! original separately compiled object and import library.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use std::{fmt::Write, fs, path::Path, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::{
        Reference,
        framed::{ExternalTarget, Independent, compile_independent},
    },
    ir,
    unwind::Operation,
    x64::register_name,
};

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
fn gcc(dir: &Path, args: &[&str]) {
    run(dir, Path::new("gcc"), args);
}

/// Link source-owned assembly fixtures with the same export policy.
fn link_assembly(dir: &Path, sources: &[&str], dll: &str, import_lib: Option<&str>) {
    let mut args = vec!["-shared"];
    args.extend_from_slice(sources);
    args.push("-Wl,--export-all-symbols");
    let option = import_lib.map(|name| format!("-Wl,--out-implib,{name}"));
    if let Some(flag) = &option {
        args.push(flag);
    }
    args.extend(["-o", dll]);
    gcc(dir, &args);
}

fn assembly_image(dir: &Path, stem: &str) -> Vec<u8> {
    let dll = format!("{stem}.dll");
    link_assembly(dir, &[&format!("{stem}.s")], &dll, None);
    fs::read(dir.join(dll)).unwrap()
}

fn entry(a: &Analyzer<'_>, name: &str) -> u32 {
    *a.map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|s| s == name))
        .unwrap_or_else(|| panic!("missing fixture export {name}"))
        .0
}

fn emit(name: &str, body: &Independent, local: u32, out: &mut String) {
    emit_with_symbols(name, body, &[(local, "local_sum")], out);
}

fn emit_with_symbols(name: &str, body: &Independent, symbols: &[(u32, &str)], out: &mut String) {
    writeln!(out, ".globl {name}\n.seh_proc {name}\n{name}:").unwrap();
    let frag = &body.fragment;
    let mut prologue = body.frame.prologue.iter().peekable();
    if prologue.peek().is_none() {
        writeln!(out, ".seh_endprologue").unwrap();
    }
    for ins in &frag.instructions {
        let end = ins.offset + u32::from(ins.decoded.len);
        let fix = frag.fixups.iter().find(|fix| {
            fix.relative_to_end == end && !matches!(fix.target, Reference::Local { .. })
        });
        let stop = fix.map_or(end, |x| x.offset);
        for byte in &frag.bytes[ins.offset as usize..stop as usize] {
            writeln!(out, ".byte {byte}").unwrap();
        }
        if let Some(fix) = fix {
            assert_eq!((fix.bits, fix.offset + 4), (32, end));
            let symbol = match &fix.target {
                Reference::Image { rva } => {
                    symbols
                        .iter()
                        .find(|(pc, _)| *rva == i64::from(*pc))
                        .unwrap_or_else(|| panic!("unbound image symbol {rva:#x}"))
                        .1
                }
                Reference::Import { symbol, .. } if symbol.ends_with("!remote") => "__imp_remote",
                Reference::Import { symbol, .. } if symbol.ends_with("!GetCurrentProcessId") => {
                    "__imp_GetCurrentProcessId"
                }
                other => panic!("unexpected external binding {other:?}"),
            };
            writeln!(out, ".long {symbol} - . - 4").unwrap();
        }
        while prologue
            .peek()
            .is_some_and(|p| u32::from(p.end_offset) == end)
        {
            match prologue.next().unwrap().op {
                Operation::Push { register } => {
                    writeln!(out, ".seh_pushreg {}", register_name(register).unwrap())
                }
                Operation::Allocate { bytes } => writeln!(out, ".seh_stackalloc {bytes}"),
                Operation::SetFrame => {
                    writeln!(out, ".seh_setframe rbp,{}", body.frame.frame_offset)
                }
                Operation::SaveXmm { register, offset } => {
                    writeln!(out, ".seh_savexmm xmm{register},{offset}")
                }
                Operation::Save { register, offset } => {
                    writeln!(
                        out,
                        ".seh_savereg {},{offset}",
                        register_name(register).unwrap()
                    )
                }
                _ => panic!("unsupported frame"),
            }
            .unwrap();
            if prologue.peek().is_none() {
                writeln!(out, ".seh_endprologue").unwrap();
            }
        }
    }
    assert!(prologue.next().is_none());
    writeln!(out, ".seh_endproc").unwrap();
}

#[test]
fn separate_callees_preserve_results_and_memory() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("independent.c"),
        include_str!("../native/independent.c"),
    )
    .unwrap();
    gcc(
        dir,
        &[
            "-O2",
            "-DPEER",
            "-shared",
            "independent.c",
            "-Wl,--out-implib,peer.a",
            "-o",
            "peer.dll",
        ],
    );
    gcc(
        dir,
        &["-O2", "-DLOCAL", "-c", "independent.c", "-o", "local.o"],
    );
    gcc(
        dir,
        &[
            "-O2",
            "-DCALLERS",
            "-fno-optimize-sibling-calls",
            "-fno-align-labels",
            "-fno-align-jumps",
            "-c",
            "independent.c",
            "-o",
            "callers.o",
        ],
    );
    gcc(
        dir,
        &[
            "-shared",
            "callers.o",
            "local.o",
            "peer.a",
            "-Wl,--out-implib,callers.a",
            "-o",
            "callers.dll",
        ],
    );
    gcc(
        dir,
        &[
            "-O2",
            "-DHARNESS",
            "independent.c",
            "callers.a",
            "-o",
            "harness.exe",
        ],
    );
    let image = fs::read(dir.join("callers.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    let local = entry(&a, "local_sum");
    let leaf = compile_independent(&a, local, 3).unwrap();
    assert!(leaf.calls.is_empty());
    let names = [
        "direct_path",
        "register_path",
        "memory_path",
        "import_path",
        "chained_path",
    ];
    let mut asm = String::from(".text\n");
    let mut def = String::from("EXPORTS\n");
    let mut bodies = Vec::new();
    for name in names.into_iter().rev() {
        let at = entry(&a, name);
        let body = compile_independent(&a, at, 4).unwrap_or_else(|e| panic!("{name}: {e:#}"));
        assert!(body.fragment.boundaries.is_empty());
        assert_eq!(body.calls.len(), if name == "chained_path" { 3 } else { 1 });
        use ExternalTarget::*;
        match (name, &body.calls[0].target) {
            ("direct_path" | "chained_path", Direct { rva }) => assert_eq!(*rva, local),
            ("register_path", Register { .. }) | ("memory_path", Memory { .. }) => {}
            (
                "import_path",
                Slot {
                    symbol: Some(label),
                    ..
                },
            ) => assert!(label.ends_with("!remote")),
            _ => panic!("unexpected calls {:?}", body.calls),
        }
        let mut inputs = std::collections::BTreeMap::new();
        for reg in ir::Location::GPRS {
            inputs.insert(reg, 1);
        }
        inputs.insert(ir::Location::Rsp, 0x2008);
        inputs.insert(ir::Location::ImageBase, a.map().headers.preferred_base);
        let mut memory = ir::Snapshot::default();
        memory.scratch(0x1000, 0x1040).unwrap();
        let (state, _) = body
            .source
            .run_checked(&body.generated, &inputs, &memory, 20000)
            .unwrap();
        assert!(state.calls.is_empty());
        assert_eq!(state.frontier.unwrap().site_rva, body.calls[0].site_rva);
        println!(
            "{name} at {at:#x} preserves {} call sites",
            body.calls.len()
        );
        emit(name, &body, local, &mut asm);
        writeln!(def, "{name}").unwrap();
        bodies.push((name, body));
    }
    let execute = || {
        run(dir, &dir.join("harness.exe"), &[]);
        let path = dir.join("observed.bin");
        let stream = fs::read(&path).unwrap();
        assert_eq!(stream.len(), 65536 * 10 * 8);
        fs::remove_file(path).unwrap();
        stream
    };
    let expected = execute();
    fs::write(dir.join("new.s"), asm).unwrap();
    fs::write(dir.join("new.def"), def).unwrap();
    fs::rename(dir.join("callers.dll"), dir.join("original.dll")).unwrap();
    gcc(
        dir,
        &[
            "-shared",
            "local.o",
            "new.s",
            "new.def",
            "peer.a",
            "-o",
            "callers.dll",
        ],
    );
    let bytes = fs::read(dir.join("callers.dll")).unwrap();
    let linked = Analyzer::new(&bytes).unwrap();
    let mut moved = 0;
    for (name, body) in bodies {
        let at = entry(&linked, name);
        moved += usize::from(at != body.fragment.entry_rva);
        let record = linked.map().lookup(at).unwrap();
        body.frame
            .check_unwind(record.unwind.as_ref().unwrap())
            .unwrap();
        let end = record.range.end_rva;
        let section = linked.map().headers.section(at).unwrap();
        let offset = (at - section.rva + section.file_offset) as usize;
        let mut expected = body.fragment.bytes.clone();
        for fix in &body.fragment.fixups {
            let dst = match &fix.target {
                Reference::Local { .. } => continue,
                Reference::Image { .. } => entry(&linked, "local_sum"),
                Reference::Import { symbol, .. } => {
                    *linked
                        .imports()
                        .iter()
                        .find(|(_, s)| *s == symbol)
                        .unwrap()
                        .0
                }
                _ => panic!("unexpected fixup"),
            };
            let delta =
                i32::try_from(i64::from(dst) - i64::from(at + fix.relative_to_end)).unwrap();
            expected[fix.offset as usize..fix.offset as usize + 4]
                .copy_from_slice(&delta.to_le_bytes());
        }
        assert_eq!(end - at, expected.len() as u32);
        assert_eq!(bytes[offset..offset + expected.len()], expected);
        assert_eq!(
            compile_independent(&linked, at, 4).unwrap().calls.len(),
            body.calls.len()
        );
    }
    assert!(moved > 0);
    let observed = execute();
    if let Some(n) = expected.iter().zip(&observed).position(|(x, y)| x != y) {
        panic!(
            "{} input {} result field {}",
            names[n / 16 % 5],
            n / 80,
            n / 8 % 2
        );
    }
    println!(
        "5 independent callers, {moved} moved, 327680 native results and 327680 memory outputs matched"
    );
}

#[test]
fn opaque_calls_require_valid_frames_and_invalidate_shadow_storage() {
    // These deliberately malformed frames are parsed offline only.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let mut exports = String::from("EXPORTS\n");
    for (name, size, code) in [
        ("short_home", 24, "call *%rcx"),
        ("bad_alignment", 32, "call *%rcx"),
        (
            "lost_home",
            40,
            "movq %rdx, 24(%rsp)\ncall *%rcx\nmovq 24(%rsp), %rax",
        ),
        (
            "own_slot",
            40,
            "movq %rdx, 32(%rsp)\ncall *%rcx\nmovq 32(%rsp), %rax",
        ),
        (
            "recur",
            40,
            "testq %rcx,%rcx\nje 1f\ndecq %rcx\ncall recur\n1:",
        ),
    ] {
        writeln!(exports, "{name}").unwrap();
        writeln!(
            asm,
            ".globl {name}
.seh_proc {name}
{name}:
subq ${size},%rsp
.seh_stackalloc {size}
.seh_endprologue
{code}
addq ${size},%rsp
ret
.seh_endproc"
        )
        .unwrap();
    }
    fs::write(dir.join("frames.s"), asm).unwrap();
    fs::write(dir.join("frames.def"), exports).unwrap();
    gcc(
        dir,
        &["-shared", "frames.s", "frames.def", "-o", "frames.dll"],
    );
    let bytes = fs::read(dir.join("frames.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_independent(&a, entry(&a, name), 4);
    for (name, reason) in [
        ("short_home", "invalid external call frame"),
        ("bad_alignment", "invalid external call frame"),
        ("lost_home", "stack read before definition"),
    ] {
        let e = compile(name).unwrap_err();
        assert!(format!("{e:#}").contains(reason), "{name}: {e:#}");
    }
    let own = compile("own_slot").unwrap();
    assert_eq!(own.stack_accesses.len(), 2);
    let recursive = compile("recur").unwrap();
    assert_eq!(recursive.calls.len(), 1);
    assert_eq!(
        recursive.calls[0].target,
        ExternalTarget::Recursive {
            rva: entry(&a, "recur")
        }
    );
}

fn direct_destination(a: &Analyzer<'_>, name: &str) -> u32 {
    let graph = a.at(entry(a, name)).unwrap();
    let e = graph
        .edges()
        .find(|e| e.kind == volcanica::cfg::EdgeKind::Call && e.target_rva.is_some())
        .unwrap();
    u32::try_from(e.target_rva.unwrap()).unwrap()
}

#[test]
fn infer_private_arguments_and_relink_native_callee() {
    use volcanica::codegen::framed::CallerIndex;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let callers = r#"
.text
.globl offset_path
.seh_proc offset_path
offset_path:
pushq %rbp
.seh_pushreg rbp
subq $80,%rsp
.seh_stackalloc 80
leaq 64(%rsp),%rbp
.seh_setframe rbp,64
.seh_endprologue
movq %rcx,-32(%rbp)
movl %edx,-24(%rbp)
call combine
addq $80,%rsp
popq %rbp
ret
.seh_endproc

.globl joined_path
.seh_proc joined_path
joined_path:
subq $56,%rsp
.seh_stackalloc 56
.seh_endprologue
testb $1,%cl
jz 1f
movq %rcx,32(%rsp)
jmp 2f
1:
movl %ecx,32(%rsp)
movq %rcx,%rax
shrq $32,%rax
movl %eax,36(%rsp)
2:
movl %edx,40(%rsp)
call combine
addq $56,%rsp
ret
.seh_endproc
"#;
    let callee = r#"
.text
.globl combine
.seh_proc combine
combine:
.seh_endprologue
movl 48(%rsp),%eax
xorq 40(%rsp),%rax
ret
.seh_endproc
"#;
    fs::write(dir.join("paths.def"), "EXPORTS\noffset_path\njoined_path\n").unwrap();
    fs::write(dir.join("paths.s"), callers).unwrap();
    fs::write(dir.join("combine.s"), callee).unwrap();
    let build = || {
        gcc(
            dir,
            &[
                "-shared",
                "paths.s",
                "combine.s",
                "paths.def",
                "-Wl,--out-implib,paths.a",
                "-o",
                "paths.dll",
            ],
        )
    };
    build();
    let bytes = fs::read(dir.join("paths.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let at = direct_destination(&a, "offset_path");
    assert_eq!(at, direct_destination(&a, "joined_path"));
    assert!(compile_independent(&a, at, 5).is_err());
    let index = CallerIndex::build(&a).unwrap();
    let (body, contract) = index.compile(at).unwrap();
    let contract = contract.unwrap();
    let (normal, no_contract) = index.compile(entry(&a, "offset_path")).unwrap();
    assert!(normal.is_some() && no_contract.is_none());
    assert_eq!(contract.minimum_slots, 6);
    assert_eq!(contract.required, vec![40..52]);
    assert_eq!(contract.callers.len(), 2);
    assert!(contract.callers.iter().all(|c| c.missing.is_empty()));
    let body = body.unwrap();
    let mut asm = String::from(".text\n");
    emit("combine", &body, 0, &mut asm);
    fs::write(
        dir.join("check.c"),
        r#"
#include <stdint.h>
typedef uint64_t W;
__declspec(dllimport) W offset_path(W,W);
__declspec(dllimport) W joined_path(W,W);
int main(void) {
    W seed=7723;
    for (unsigned i=0; i<65536; ++i) {
        W a=seed=seed*6364136223846793005ULL+1;
        W b=(seed>>17)^((W)i<<32);
        W expected=a^(uint32_t)b;
        if (offset_path(a,b)!=expected || joined_path(a,b)!=expected) return 2;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(dir, &["-O2", "check.c", "paths.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    fs::write(dir.join("combine.s"), asm).unwrap();
    build();
    let linked = fs::read(dir.join("paths.dll")).unwrap();
    let output = Analyzer::new(&linked).unwrap();
    let rebuilt = direct_destination(&output, "joined_path");
    let section = output.map().headers.section(rebuilt).unwrap();
    let offset = (section.file_offset + rebuilt - section.rva) as usize;
    assert_eq!(
        &linked[offset..offset + body.fragment.bytes.len()],
        body.fragment.bytes
    );
    body.frame
        .check_unwind(
            output
                .map()
                .lookup(rebuilt)
                .unwrap()
                .unwind
                .as_ref()
                .unwrap(),
        )
        .unwrap();
    run(dir, &dir.join("check.exe"), &[]);
    println!("131072 native results checked per DLL for the inferred six-slot contract");
}

#[test]
fn reject_unsupported_incoming_stack_claims() {
    use volcanica::codegen::framed::CallerIndex;
    // All variants are scanned offline. None of these DLLs is loaded.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let mut exports = String::from("EXPORTS\n");
    for (name, setup) in [
        ("short_write", "movl %ecx,32(%rsp)"),
        (
            "skipped_write",
            "testq %rcx,%rcx\njz 1f\nmovq %rcx,32(%rsp)\n1:",
        ),
        ("stale", "movq %rcx,32(%rsp)\ncall *%rax"),
        (
            "loop_path",
            "movq %rcx,32(%rsp)\n1: testq %rdx,%rdx\njz 2f\ncall *%rax\njmp 1b\n2:",
        ),
        ("bad_base", "movq %rcx,32(%rsp)\nmovq %rax,%rsp"),
        ("partial_alias", "movq %rcx,32(%rsp)\nmovq %rdx,(%r8)"),
        ("public_path", "movq %rcx,32(%rsp)"),
        ("two_sites", "movq %rcx,32(%rsp)\ncall callee_two_sites"),
        ("tail_path", "movq %rcx,32(%rsp)"),
        ("forward", "movq %rcx,32(%rsp)"),
        ("partial_forward", "movq %rcx,32(%rsp)"),
        ("conflict", "movl %ecx,32(%rsp)"),
    ] {
        writeln!(exports, "{name}").unwrap();
        writeln!(
            asm,
            ".globl {name}
.seh_proc {name}
{name}:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{setup}
call callee_{name}
addq $40,%rsp
ret
.seh_endproc
.globl callee_{name}
.seh_proc callee_{name}
callee_{name}:
.seh_endprologue
movq 40(%rsp),%rax
ret
.seh_endproc"
        )
        .unwrap();
    }
    asm.push_str(".globl tail\n.seh_proc tail\ntail:\n.seh_endprologue\njmp callee_tail_path\n.seh_endproc\n");
    exports.push_str("callee_public_path\ntail\n");
    for (name, store) in [
        ("forward", "movq %rcx"),
        ("partial_forward", "movl %ecx"),
        ("conflict", "movq %rcx"),
    ] {
        writeln!(
            asm,
            ".seh_proc root_{name}
root_{name}:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{store},32(%rsp)
call first_{name}
addq $40,%rsp
ret
.seh_endproc
.seh_proc first_{name}
first_{name}:
.seh_endprologue
jmp second_{name}
.seh_endproc
.seh_proc second_{name}
second_{name}:
.seh_endprologue
jmp callee_{name}
.seh_endproc"
        )
        .unwrap();
    }
    fs::write(dir.join("negative.s"), asm).unwrap();
    fs::write(dir.join("negative.def"), exports).unwrap();
    gcc(
        dir,
        &[
            "-shared",
            "negative.s",
            "negative.def",
            "-o",
            "negative.dll",
        ],
    );
    let bytes = fs::read(dir.join("negative.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let index = CallerIndex::build(&a).unwrap();
    let (compiled, proof) = index
        .compile_with_boundaries(direct_destination(&a, "forward"))
        .unwrap();
    assert!(compiled.is_some(), "{proof:?}");
    let proof = proof.unwrap();
    let parent = &proof.tail_callers[0].caller;
    assert_eq!(parent.tail_callers[0].caller.callers.len(), 1);
    for name in ["tail_path", "partial_forward", "conflict"] {
        let (compiled, proof) = index
            .compile_with_boundaries(direct_destination(&a, name))
            .unwrap();
        assert!(compiled.is_none(), "{name}: {proof:?}");
    }
    for (name, reason) in [
        ("short_write", "missing outgoing bytes"),
        ("skipped_write", "missing outgoing bytes"),
        ("stale", "missing outgoing bytes"),
        ("loop_path", "missing outgoing bytes"),
        ("two_sites", "missing outgoing bytes"),
        ("partial_alias", "missing outgoing bytes"),
        ("bad_base", "unverified stack state"),
        ("public_path", "public entry"),
        ("tail_path", "alternate incoming transfer"),
    ] {
        let (info, result) = index.infer(direct_destination(&a, name)).unwrap();
        assert_eq!(info.blocker, Some(reason), "{name}: {info:?}");
        assert!(result.is_none());
        if name == "short_write" {
            assert_eq!(info.callers[0].missing, vec![44..48]);
        }
        if name == "two_sites" {
            assert_eq!(info.callers.len(), 2);
        }
    }
}

mod tails;

mod prefetch;
mod stack_mix;

mod frame_memory;
mod home_calls;
mod instructions;
mod leaf_barrier;
mod read_proof;
mod simd;

mod outputs;

mod conditional;

mod zstd;

mod doubles;
mod external;
mod implicit_strings;

mod origins;

#[test]
fn memory_equivalence_keeps_unknown_bytes_and_aliases() {
    use ir::Location::*;
    use volcanica::codegen::framed::CallerIndex;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, op) in [
        (
            "overlap",
            "mov %cl,34(%rsp)\nmov 32(%rsp),%rax\nmovzwl 33(%rsp),%edx\nxor %rdx,%rax",
        ),
        ("known", "mov %rcx,32(%rsp)\nmov 32(%rsp),%rax"),
        ("return_address", "mov 40(%rsp),%rax"),
        ("requires_arg", "mov 32(%rsp),%rax\nadd 80(%rsp),%rax"),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\nsub $40,%rsp\n.seh_stackalloc 40\n.seh_endprologue\n{op}\nadd $40,%rsp\nret\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("pairs.s"), asm).unwrap();
    let image = assembly_image(dir, "pairs");
    let a = Analyzer::new(&image).unwrap();
    let index = CallerIndex::build(&a).unwrap();
    let compile = |name| index.compile_with_boundaries(entry(&a, name));
    assert!(
        compile("known")
            .unwrap()
            .0
            .unwrap()
            .memory_equivalence
            .is_none()
    );
    for name in ["return_address", "requires_arg"] {
        assert!(!matches!(compile(name), Ok((Some(_), _))), "{name}");
    }
    let body = compile("overlap").unwrap().0.unwrap();
    let proof = body.memory_equivalence.as_ref().unwrap();
    let init = proof.initialization.as_ref().unwrap();
    assert!(init.complete && body.read_proof.is_none());
    assert_eq!(init.unresolved.len(), 2);
    assert!(proof.reads.keys().eq(init.unresolved.iter()));
    for seed in 0..256u64 {
        let word = seed.wrapping_mul(0x0102_0304_0506_0709);
        let mut snapshot = ir::Snapshot::default();
        snapshot
            .insert_writable(0x7000, &word.to_le_bytes())
            .unwrap();
        let input = std::collections::BTreeMap::from([(Rsp, 0x7008), (Rcx, 255 - seed)]);
        let state = body
            .source
            .run_checked(&body.generated, &input, &snapshot, 1000)
            .unwrap()
            .0;
        let changed = (word & !(0xff << 16)) | ((255 - seed) << 16);
        assert_eq!(
            state.outputs[&Rax].concrete(ir::Type::I64),
            Some(changed ^ ((changed >> 8) & 0xffff))
        );
    }
}

mod cross_calls;
mod cross_indirect;
mod differential;
#[path = "../common/functions.rs"]
mod functions;
mod partial;

const HOME_READER: &str = r#"
.globl read_home
.seh_proc read_home
read_home:
.seh_endprologue
mov %cl,10(%rsp)
mov 8(%rsp),%rax
ret
.seh_endproc
"#;

#[test]
fn native_home_bytes_survive_a_partial_store() {
    use volcanica::codegen::framed::CallerIndex;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    // Seed the caller-owned outgoing area before the call. The reader
    // observes eight arbitrary bytes and changes only byte two.
    let wrapper = r#".text
.globl seeded
.seh_proc seeded
seeded:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov %rdx,(%rsp)
call read_home
add $40,%rsp
ret
.seh_endproc
"#;
    let reader = HOME_READER;
    fs::write(dir.join("seed.s"), format!("{wrapper}{reader}")).unwrap();
    fs::write(
        dir.join("check.c"),
        r#"
#include <stdint.h>
__declspec(dllimport) uint64_t seeded(uint64_t, uint64_t);
int main(void) {
    uint64_t x = 1;
    for (uint64_t i=0; i<65536; i++) {
        x = x * 6364136223846793005ULL + 1;
        if (seeded(i,x) != ((x & ~(255ULL << 16)) | ((i & 255) << 16))) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    link_assembly(dir, &["seed.s"], "seed.dll", Some("seed.a"));
    gcc(dir, &["-O2", "check.c", "seed.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    let image = fs::read(dir.join("seed.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    let index = CallerIndex::build(&a).unwrap();
    let (body, _) = index
        .compile_with_boundaries(entry(&a, "read_home"))
        .unwrap();
    let body = body.unwrap();
    assert_eq!(body.memory_equivalence.as_ref().unwrap().reads.len(), 1);
    let mut asm = wrapper.to_owned();
    emit("read_home", &body, 0, &mut asm);
    fs::write(dir.join("rebuilt.s"), asm).unwrap();
    fs::rename(dir.join("seed.dll"), dir.join("original.dll")).unwrap();
    link_assembly(dir, &["rebuilt.s"], "seed.dll", None);
    run(dir, &dir.join("check.exe"), &[]);
}
