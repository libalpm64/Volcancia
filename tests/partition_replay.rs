//! Verify partition recovery and the exact emitted bytes without executing the PE.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use std::{fs, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::framed::{CompiledRange, RangeCompiler},
};

fn assemble(body: &str) -> Vec<u8> {
    assemble_frame("", body)
}

fn assemble_frame(prefix: &str, body: &str) -> Vec<u8> {
    let tmp = tempfile::tempdir().unwrap();
    let source = format!(
        ".text\n.p2align 4\n.globl sample\n.seh_proc sample\nsample:\n{prefix}\n.seh_endprologue\n{body}\n.seh_endproc\n"
    );
    fs::write(tmp.path().join("sample.s"), source).unwrap();
    for (tool, args) in [
        ("as", &["-o", "sample.o", "sample.s"][..]),
        (
            "ld",
            &[
                "-shared",
                "--export-all-symbols",
                "-e",
                "0",
                "-o",
                "sample.dll",
                "sample.o",
            ][..],
        ),
    ] {
        assert!(
            Command::new(tool)
                .args(args)
                .current_dir(tmp.path())
                .status()
                .unwrap()
                .success()
        );
    }
    fs::read(tmp.path().join("sample.dll")).unwrap()
}

fn compile(body: &str, valid: bool) {
    let data = assemble(body);
    let a = Analyzer::new(&data).unwrap();
    let entry = *a.map().exports.keys().next().unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut errors = vec![];
    let result =
        compiler.compile_traced(entry, |stage, err| errors.push((stage, format!("{err:#}"))));
    if !valid {
        assert!(result.is_err(), "{body}");
        return;
    }
    let Ok(CompiledRange::Fixed(mut emitted)) = result else {
        panic!("{errors:?}")
    };
    assert_eq!(emitted.fragment.retained, 0);
    compiler
        .verify_relocation_slots(entry, &emitted.fragment)
        .unwrap();
    let end = emitted.fragment.bytes.len();
    emitted.fragment.bytes[end - 1] ^= 1;
    assert!(
        compiler
            .verify_relocation_slots(entry, &emitted.fragment)
            .is_err()
    );
}

#[test]
fn exact_zero_cleanup_return_preserves_its_slot() {
    let source = "stmxcsr 8(%rsp)\nret $0";
    compile(source, true);
    compile(&source.replace("$0", "$8"), false);
    let mut ret = volcanica::x64::decode_typed(&[0xc2, 0, 0], 0).unwrap();
    assert_eq!(
        volcanica::x64::encode::encode(&ret).unwrap().bytes,
        [0xc2, 0, 0]
    );
    ret.len = 1;
    assert!(volcanica::x64::encode::encode(&ret).is_err());
}

#[test]
fn preserves_only_proven_padding() {
    let source = "stmxcsr 8(%rsp)\njmp done\n.fill 3,1,0x66\nnop\n.fill 7,1,0x66\n.byte 15,31,132,0,0,0,0,0\ndone: ret\nint3";
    compile(source, true);
    compile("stmxcsr 8(%rsp)\nret\n.fill 10,1,0x90", true);
    compile("stmxcsr 8(%rsp)\nret\n.fill 10,1,0x90\nnop", false);
    compile(&source.replace("nop", "inc %eax"), false);
    compile(&source.replace("int3", "int3\nnop"), false);
}

#[test]
fn local_jump_requires_unreferenced_nop_suffix() {
    let source =
        "stmxcsr 8(%rsp)\ntest %ecx,%ecx\nje work\ndone: ret\nwork: jmp done\npad: .fill 4,1,0x90";
    compile(source, true);
    let wide = source
        .replace("jmp done", ".byte 0xe9\n.long done - . - 4")
        .replace(".fill 4", ".fill 1");
    compile(&wide, true);
    compile(&wide.replace("0x90", "0xcc"), false);
    compile(&source.replace(".fill 4", ".fill 3"), false);
    compile(&source.replace("0x90", "0xcc"), false);
    compile(&source.replace("0x90", "0x91"), false);
    compile(&source.replace("jmp done", "jmp *%rax"), false);
    compile(&source.replace("pad:", ".globl pad\npad:"), false);
    compile(&source.replace("je work", "je pad"), false);
    compile(
        &source.replace("pad: .fill 4,1,0x90", ".byte 0x0f,0x1f,0x40,0"),
        true,
    );
    compile(
        &source.replace(
            "pad: .fill 4,1,0x90",
            ".byte 0x0f,0x1f,0x40\n.globl interior\ninterior: .byte 0",
        ),
        false,
    );
}

#[test]
fn terminal_padding_requires_definite_output_through_derived_pointer() {
    // The early trap forces relocation replay. Only origin tracking can
    // bind the incremented pointer to the exact eight bytes later read.
    for width in ["q", "l"] {
        let source = format!(
            "test %ecx,%ecx\njne go\nstmxcsr 8(%rsp)\nint3\ngo:\nlea 15(%rsp),%rax\ninc %rax\nmov{width} $7,(%rax)\nmov 16(%rsp),%rax\nadd $40,%rsp\nret\n.p2align 4"
        );
        let bytes = assemble_frame("sub $40,%rsp\n.seh_stackalloc 40", &source);
        let a = Analyzer::new(&bytes).unwrap();
        let entry = *a.map().exports.keys().next().unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        let result = compiler.compile(entry);
        if width == "l" {
            assert!(result.is_err());
            continue;
        }
        let CompiledRange::Fixed(body) = result.unwrap() else {
            panic!("expected definite replay")
        };
        assert!(body.paired_reads.is_empty() && body.paired_call_reads.is_empty());
        assert!(!body.stack_writes.is_empty());
        compiler
            .verify_relocation_slots(entry, &body.fragment)
            .unwrap();
    }
}

#[test]
fn packed_guarded_image_table_requires_closed_case_edges() {
    let source = r#"
stmxcsr 8(%rsp)
cmpq $1,%r8
ja fallback
lea __ImageBase(%rip),%r9
.byte 0x43,0x8b,0x8c,0x81
.rva slots
add %r9,%rcx
jmp *%rcx
slots:
.rva zero,one
zero: xor %ecx,%ecx
xor %eax,%eax
ret
one: xor %ecx,%ecx
mov $1,%eax
ret
fallback: mov $2,%eax
ret
"#;
    compile(source, true);
    compile(&source.replace("zero,one", "zero,slots"), false);
    compile(&source.replace("zero,one", "zero,one+1"), false);
    compile(&source.replace("cmpq $1", "cmpq $2"), false);
}
