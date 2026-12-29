//! Static inspection only. The synthetic fast-fail path is never executed.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use std::{fs, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::framed::{CompiledRange, RangeCompiler},
};

fn image(read: &str, extra: &str) -> Vec<u8> {
    image_with_call(read, extra, "call observer")
}

fn image_with_call(read: &str, extra: &str, call: &str) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("pc.s"),
        format!(
            r#"
.text
.globl wrapper
.seh_proc wrapper
wrapper:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movl $8,%ecx
{call}
addq $40,%rsp
ret
.seh_endproc

.p2align 4
.seh_proc observer
observer:
movl %ecx,8(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
testl %ecx,%ecx
jz fallback
int $0x29
fallback:
{read}
movq %rax,observed(%rip)
addq $40,%rsp
ret
.seh_endproc
{extra}
.data
.p2align 3
observed:
.quad 0
"#
        ),
    )
    .unwrap();
    for (tool, args) in [
        ("as", &["-o", "pc.o", "pc.s"][..]),
        (
            "ld",
            &[
                "-shared",
                "--export-all-symbols",
                "-e",
                "0",
                "-o",
                "pc.dll",
                "pc.o",
            ][..],
        ),
    ] {
        assert!(
            Command::new(tool)
                .current_dir(dir.path())
                .args(args)
                .status()
                .unwrap()
                .success()
        );
    }
    fs::read(dir.path().join("pc.dll")).unwrap()
}

fn wrapper_and_observer(a: &Analyzer<'_>) -> (u32, u32) {
    let owner = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "wrapper"))
        .unwrap()
        .0;
    let observer = a
        .at(owner)
        .unwrap()
        .instructions()
        .find_map(|l| l.instruction.direct_target())
        .unwrap();
    (owner, observer.try_into().unwrap())
}

#[test]
fn fast_fail_observation_pins_the_whole_direct_caller() {
    let file = image("movq 40(%rsp),%rax", "");
    let a = Analyzer::new(&file).unwrap();
    let (owner, entry) = wrapper_and_observer(&a);
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut failures = vec![];
    let result = compiler.compile_traced(entry, |stage, err| {
        failures.push((stage, format!("{err:#}")))
    });
    let Ok(CompiledRange::Fixed(body)) = result else {
        panic!("{failures:?}")
    };
    let pin = body.pinned_return.as_ref().unwrap();
    assert!(
        body.paired_reads
            .iter()
            .any(|op| op.source_rva == pin.read_rva()
                && op.entry_offset == 0
                && op.bytes == 8
                && op.read
                && !op.write)
    );
    assert_eq!(pin.caller_rva(), owner);
    assert_ne!(entry, body.fragment.begin_rva);
    let end = a.map().lookup(owner).unwrap().range.end_rva;
    let mut linked = a.code_bytes(owner, end).unwrap().to_vec();
    let base = a.map().headers.preferred_base;
    assert!(!pin.matches_caller(base, owner, &linked));
    let pos = (pin.call_rva() - owner) as usize;
    let displacement =
        i32::try_from(i64::from(body.fragment.begin_rva) - i64::from(pin.call_rva()) - 5).unwrap();
    linked[pos + 1..pos + 5].copy_from_slice(&displacement.to_le_bytes());
    assert!(pin.matches_caller(base, owner, &linked));
    assert!(!pin.matches_caller(base + 65536, owner, &linked));
    assert!(!pin.matches_caller(base, owner + 4, &linked));
    linked[pos + 5] ^= 1;
    assert!(!pin.matches_caller(base, owner, &linked));
}

#[test]
fn protected_return_observer_rejects_other_placements_and_accesses() {
    for (read, extra) in [
        ("movl 40(%rsp),%eax", ""),
        ("leaq 40(%rsp),%r10\nmovq 40(%rsp),%rax", ""),
        ("movq 40(%rsp),%rax\nmovq 40(%rsp),%rax", ""),
        ("movq %rcx,40(%rsp)\nmovq 40(%rsp),%rax", ""),
        ("movq 40(%rsp),%rax", ".globl observer"),
        ("movq 40(%rsp),%rax", ".data\n.quad observer"),
    ] {
        let file = image(read, extra);
        let a = Analyzer::new(&file).unwrap();
        let (_, entry) = wrapper_and_observer(&a);
        assert!(
            RangeCompiler::new(&a).unwrap().compile(entry).is_err(),
            "{read} {extra}"
        );
    }
}

#[test]
fn callerless_diagnostics_are_verified_only_in_the_immutable_image() {
    for (instructions, supported) in [
        ("movq 40(%rsp),%rax", true),
        ("movl 40(%rsp),%eax", false),
        ("movq %rcx,40(%rsp)\nmovq 40(%rsp),%rax", false),
        ("movq 40(%rsp),%rax\nmovq 40(%rsp),%rax", false),
    ] {
        let bytes = image_with_call(instructions, "", "nop");
        let a = Analyzer::new(&bytes).unwrap();
        let wrapper = *a.map().exports.keys().next().unwrap();
        let row = a
            .map()
            .functions
            .iter()
            .find(|r| r.range.begin_rva > wrapper)
            .unwrap();
        let entry = row.range.begin_rva;
        let index = RangeCompiler::new(&a).unwrap();
        assert!(index.compile(entry).is_err());
        let base = a.map().headers.preferred_base;
        assert!(index.stable_placement(&bytes, base + 1).is_err());
        let mut different = bytes.clone();
        different[0] ^= 1;
        assert!(index.stable_placement(&different, base).is_err());
        let placement = index.stable_placement(&bytes, base).unwrap();
        let result = placement.compile_diagnostic(entry);
        if !supported {
            assert!(result.is_err());
            continue;
        }
        let body = result.unwrap();
        assert_eq!(
            body.bytes(),
            a.code_bytes(entry, row.range.end_rva).unwrap()
        );
        assert!(body.return_read() > entry);
        assert_eq!(
            body.instruction_count(),
            a.at(entry).unwrap().instructions().count()
        );
        body.ssa().verify().unwrap();
    }
}
