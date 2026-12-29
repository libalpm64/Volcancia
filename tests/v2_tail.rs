//! Synthetic Windows unwind records. No fixture code is executed.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]

use std::{fs, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::{
        framed::{CompiledRange, RangeCompiler},
        structural::Image,
    },
};

const ASM: &str = r#"
.text
.globl source
source:
pushq %rbx
xorl %eax,%eax
popq %rbx
.byte 0xe9
.long destination - . - 4
source_end:
.p2align 4
destination:
xorl %eax,%eax
ret
destination_end:
.section .xdata,"dr"
.balign 4
source_info:
.byte 2,1,3,0,6,6,6,6,1,48,0,0
dest_info:
.byte 1,0,0,0
.section .pdata,"dr"
.rva source,source_end,source_info
.rva destination,destination_end,dest_info
"#;

fn assemble(source: &str) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("tail.s"), source).unwrap();
    fs::write(
        dir.path().join("test.def"),
        "LIBRARY sample.dll\nEXPORTS\ncallee\n",
    )
    .unwrap();
    for (tool, args) in [
        ("dlltool", &["-d", "test.def", "-l", "sample.a"][..]),
        ("as", &["-o", "tail.o", "tail.s"][..]),
        (
            "ld",
            &[
                "-shared",
                "--export-all-symbols",
                "-e",
                "0",
                "-o",
                "tail.dll",
                "tail.o",
                "sample.a",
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
    fs::read(dir.path().join("tail.dll")).unwrap()
}

fn branch_end_target(bytes: &[u8], end: u32) -> u32 {
    let disp = i32::from_le_bytes(bytes[bytes.len() - 4..].try_into().unwrap());
    end.checked_add_signed(disp).unwrap()
}

#[test]
fn v2_explicit_returns_check_both_orders_and_reject_bad_boundaries() {
    let asm = ASM.replace(
        "pushq %rbx\nxorl %eax,%eax\npopq %rbx\n.byte 0xe9\n.long destination - . - 4",
        "testl %ecx,%ecx\nje 1f\nret\n1: xorl %eax,%eax\nret",
    );
    for (offsets, valid) in [
        ("4,6,1,6,0,6", true),
        ("1,6,4,6,0,6", true),
        ("4,6,4,6,0,6", false),
        ("4,6,2,6,0,6", false),
        ("4,6,1,6,3,6", false),
    ] {
        let bytes = assemble(&asm.replace(
            "2,1,3,0,6,6,6,6,1,48,0,0",
            &format!("2,0,4,0,1,6,{offsets}"),
        ));
        let a = Analyzer::new(&bytes).unwrap();
        let row = a.map().functions[0].range;
        let image = Image::new(&a).unwrap();
        assert_eq!(image.lift(row.begin_rva).is_ok(), valid, "{offsets}");
    }
}

#[test]
fn v2_tail_preserves_restores_opcode_and_destination() {
    for size in [2, 6] {
        let bytes = assemble(&ASM.replace("6,6,6,6", &format!("{size},6,6,6")));
        let a = Analyzer::new(&bytes).unwrap();
        let row = a.map().functions[0].range;
        let target = a.map().functions[1].range.begin_rva;
        let c = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = c.compile_traced(row.begin_rva, |stage, err| {
            trace.push((stage, format!("{err:#}")))
        });
        let Ok(CompiledRange::Fixed(body)) = result else {
            panic!("{trace:?}")
        };
        let f = &body.fragment;
        let source = a.code_bytes(row.begin_rva, row.end_rva).unwrap();
        assert_eq!(source.len(), f.bytes.len());
        assert_eq!(source[..5], f.bytes[..5]);
        assert_ne!(f.begin_rva, row.begin_rva);
        assert_eq!(f.runtime.unwrap().unwind_rva, row.unwind_rva);
        assert_eq!(
            branch_end_target(&f.bytes, f.begin_rva + source.len() as u32),
            target
        );
    }
}

#[test]
fn v2_tail_requires_whole_restore_and_valid_target() {
    for (from, to) in [
        ("6,6,6,6", "4,6,6,6"),
        ("6,6,6,6", "5,6,5,6"),
        ("popq %rbx", "popq %rsi"),
        ("destination - .", "destination + 2 - ."),
        ("destination - .", "source - ."),
        (".byte 0xe9", ".byte 0xe8"),
    ] {
        let bytes = assemble(&ASM.replace(from, to));
        let a = Analyzer::new(&bytes).unwrap();
        let pc = a.map().functions[0].range.begin_rva;
        assert!(Image::new(&a).unwrap().lift(pc).is_err(), "{from} -> {to}");
        assert!(
            RangeCompiler::new(&a).unwrap().compile(pc).is_err(),
            "{from} -> {to}"
        );
    }
}

#[test]
fn v2_rip_tail_requires_a_declared_import_slot() {
    for (slot, ok) in [("__imp_callee", true), ("destination", false)] {
        let asm = ASM
            .replace("6,6,6,6", "8,6,8,6")
            .replace(".byte 0xe9", ".byte 0x48,0xff,0x25")
            .replace("destination - .", &format!("{slot} - ."));
        let bytes = assemble(&asm);
        let a = Analyzer::new(&bytes).unwrap();
        let row = a.map().functions[0].range;
        let image = Image::new(&a).unwrap();
        let ir = image.lift(row.begin_rva);
        if !ok {
            assert!(ir.is_err());
            continue;
        }
        let f = ir.unwrap().relocate(row.begin_rva + 0x100000).unwrap();
        let source = a.code_bytes(row.begin_rva, row.end_rva).unwrap();
        assert_eq!(source[..7], f.bytes[..7]);
        let target = branch_end_target(&f.bytes, f.begin_rva + source.len() as u32);
        assert_eq!(target, branch_end_target(source, row.end_rva));
        assert!(a.imports().contains_key(&target));
    }
}
