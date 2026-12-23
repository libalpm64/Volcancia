use super::*;
use volcanica::codegen::framed::StackContract;

#[test]
fn scalar_parameter_widths_exclude_padding_and_missing_slots() {
    let mut c = StackContract {
        entry_rva: 0x1000,
        minimum_slots: 6,
        required: vec![40..44, 48..56],
        callers: vec![],
        tail_callers: vec![],
        blocker: Some("no independent direct caller"),
    };
    assert!(c.covered_by_parameters(&[8, 8, 8, 8, 4, 8]));
    assert!(!c.covered_by_parameters(&[8, 8, 8, 8, 4, 4]));
    assert!(!c.covered_by_parameters(&[8, 8, 8, 8, 8]));
    assert!(!c.covered_by_parameters(&[8, 8, 8, 8, 0, 8]));
    c.required[0] = 40..45;
    assert!(!c.covered_by_parameters(&[8, 8, 8, 8, 4, 8]));
}

fn source() -> String {
    let mut code = String::from(".text\n");
    for (name, body) in [
        (
            "local_sum",
            "test %rdx,%rdx\njz 1f\nmov %rdx,(%rcx)\nret\n1: movl $42,(%rcx)\nmovl $0,4(%rcx)",
        ),
        ("partial_out", "movl %edx,(%rcx)"),
        (
            "sometimes",
            "test %rdx,%rdx\njz 2f\nmov %rdx,(%rcx)\n2: nop",
        ),
        ("clobbered", "mov %ecx,%ecx\nmov %rdx,(%rcx)"),
        ("read_only", "mov (%rcx),%rax"),
    ] {
        writeln!(
            code,
            ".globl {name}\n.seh_proc {name}\n{name}:\n.seh_endprologue\n{body}\nret\n.seh_endproc"
        )
        .unwrap();
    }
    for (name, op) in [
        ("output_path", "call local_sum"),
        (
            "spill_path",
            "mov %rcx,40(%rsp)\nmov 40(%rsp),%r10\nmov %rdx,(%r10)",
        ),
        (
            "saved_path",
            "mov %rcx,40(%rsp)\nlea 48(%rsp),%rcx\ncall local_sum\nmov 40(%rsp),%r10\nmov 48(%rsp),%rax\nmov %rax,(%r10)",
        ),
        (
            "may_corrupt",
            "mov %rcx,40(%rsp)\nlea 40(%rsp),%rcx\ncall sometimes\nmov 40(%rsp),%r10\nmov %rax,(%r10)",
        ),
        ("partial_path", "call partial_out"),
        ("conditional_path", "call sometimes"),
        ("clobbered_path", "call clobbered"),
        ("read_path", "call read_only"),
        ("indirect_path", "call *%r8"),
        (
            "joined_path",
            "test %rdx,%rdx\njz 3f\nlea 40(%rsp),%rcx\n3: call local_sum",
        ),
        (
            "corrupt_pointer",
            "mov %rcx,40(%rsp)\nmovb $0,41(%rsp)\nmov 40(%rsp),%r10\nmov %rdx,(%r10)",
        ),
    ] {
        writeln!(code,".globl {name}\n.seh_proc {name}\n{name}:\nsub $56,%rsp\n.seh_stackalloc 56\n.seh_endprologue\nlea 32(%rsp),%rcx\n{op}\nmov 32(%rsp),%rax\nadd $56,%rsp\nret\n.seh_endproc").unwrap();
    }
    code
}

#[test]
fn stack_output_requires_all_bytes_on_every_return() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("original.s"), source()).unwrap();
    link_assembly(dir, &["original.s"], "stack.dll", Some("orig.a"));
    let bytes = fs::read(dir.join("stack.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    for name in [
        "partial_path",
        "conditional_path",
        "read_path",
        "indirect_path",
        "may_corrupt",
        "joined_path",
        "corrupt_pointer",
        "clobbered_path",
    ] {
        let e = compile_independent(&a, entry(&a, name), 3).unwrap_err();
        assert!(
            format!("{e:#}").contains("stack read before definition"),
            "{name}: {e:#}"
        );
    }
    let disjoint = compile_independent(&a, entry(&a, "saved_path"), 2).unwrap();
    assert!(
        disjoint
            .stack_writes
            .iter()
            .any(|w| w.entry_offset == -24 && w.bytes == 8)
    );
    let mut asm = source()
        .split(".globl partial_out")
        .next()
        .unwrap()
        .to_owned();
    let local = entry(&a, "local_sum");
    for name in ["output_path", "spill_path"] {
        let body = compile_independent(&a, entry(&a, name), 2).unwrap();
        assert_eq!(body.stack_writes.len(), 1);
        let w = &body.stack_writes[0];
        assert_eq!((w.entry_offset, w.bytes), (-24, 8));
        assert_eq!(w.callee_rva, (name == "output_path").then_some(local));
        emit(name, &body, local, &mut asm);
    }
    fs::write(
        dir.join("check.c"),
        r#"
#include <stdint.h>
__declspec(dllimport) uint64_t output_path(uint64_t, uint64_t);
__declspec(dllimport) uint64_t spill_path(uint64_t, uint64_t);
int main(void) {
  for(uint64_t i=0;i<65536;i++) {
    uint64_t value=i*UINT64_C(0x9e3779b97f4a7c15);
    if(output_path(0,value)!=(value?value:42) || spill_path(0,value)!=value) return 1;
  }
  return 0;
}"#,
    )
    .unwrap();
    gcc(dir, &["-O2", "check.c", "orig.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    fs::write(dir.join("generated.s"), asm).unwrap();
    fs::rename(dir.join("stack.dll"), dir.join("before.dll")).unwrap();
    link_assembly(dir, &["generated.s"], "stack.dll", None);
    run(dir, &dir.join("check.exe"), &[]);
}
