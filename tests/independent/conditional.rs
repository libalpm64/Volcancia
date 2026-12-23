use super::*;

const HELPER: &str = r#".text
.globl local_sum
.seh_proc local_sum
local_sum:
.seh_endprologue
test $1,%dl
jnz 1f
mov %rdx,(%rcx)
xor %eax,%eax
jmp 2f
1: mov $1,%eax
2: ret
.seh_endproc
"#;

fn wrapper(name: &str, setup: &str, check: &str, branch: &str) -> String {
    format!(
        r#"
.globl {name}
.seh_proc {name}
{name}:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
lea 40(%rsp),%rcx
{setup}
{check}
{branch}
3: mov 40(%rsp),%rax
jmp 5f
4: xor %eax,%eax
5: add $56,%rsp
ret
.seh_endproc
"#
    )
}

#[test]
fn conditional_output_follows_only_a_proven_edge() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = HELPER.to_owned();
    for (name, body) in [
        (
            "unknown_code",
            "test %rdx,%rdx\njz 1f\nmov %rdx,(%rcx)\nxor %eax,%eax\nret\n1: mov %r8d,%eax",
        ),
        (
            "partial",
            "test %rdx,%rdx\njz 1f\nmov %edx,(%rcx)\nxor %eax,%eax\nret\n1: mov $1,%eax",
        ),
        (
            "stack_output",
            "test %rdx,%rdx\njz 1f\nmov 40(%rsp),%r10\nmov %rdx,(%r10)\nxor %eax,%eax\nret\n1: mov $1,%eax",
        ),
        (
            "wide",
            "test %rdx,%rdx\njz 1f\nmov %rdx,(%rcx)\nmov $3,%eax\nret\n1: mov $-1,%rax",
        ),
        (
            "same_low",
            "test %rdx,%rdx\njz 1f\nmov %rdx,(%rcx)\nxor %eax,%eax\nret\n1: mov $0x100000000,%rax",
        ),
    ] {
        writeln!(
            asm,
            ".globl {name}\n.seh_proc {name}\n{name}:\n.seh_endprologue\n{body}\nret\n.seh_endproc"
        )
        .unwrap();
    }
    asm.push_str(".globl relay\n.seh_proc relay\nrelay:\nsub $40,%rsp\n.seh_stackalloc 40\n.seh_endprologue\ncall local_sum\nadd $40,%rsp\nret\n.seh_endproc\n");
    asm.push_str(".globl tail_relay\n.seh_proc tail_relay\ntail_relay:\n.seh_endprologue\njmp local_sum\n.seh_endproc\n");
    let ok = "test %eax,%eax";
    for (name, setup, check, jump) in [
        ("via_tail", "call tail_relay", ok, "jne 4f"),
        ("nested", "call relay", ok, "jne 4f"),
        ("stale", "call local_sum\ncall *%r8", ok, "jne 4f"),
        ("direct", "call local_sum", ok, "jne 4f"),
        (
            "spilled",
            "call local_sum",
            "mov %eax,48(%rsp)\ncmpl $0,48(%rsp)",
            "je 3f\njmp 4f",
        ),
        (
            "copied",
            "call local_sum",
            "mov %eax,%r9d\ntest %r9d,%r9d",
            "jne 4f",
        ),
        (
            "from_stack",
            "mov %rcx,32(%rsp)\ncall stack_output",
            ok,
            "jne 4f",
        ),
        ("range_test", "call wide", "cmp $-120,%rax", "ja 4f"),
        ("wrong_edge", "call local_sum", ok, "je 4f"),
        (
            "rejoin",
            "call local_sum",
            ok,
            "jne 6f\njmp 3f\n6: test %edx,%edx\nje 4f",
        ),
        (
            "bad_flags",
            "call local_sum",
            "test %eax,%eax\nadd $1,%r9d",
            "jne 4f",
        ),
        (
            "bad_status",
            "call local_sum",
            "mov %edx,%eax\ntest %eax,%eax",
            "jne 4f",
        ),
        (
            "bad_spill",
            "call local_sum",
            "mov %eax,48(%rsp)\nmovb $0,49(%rsp)\ncmpl $0,48(%rsp)",
            "jne 4f",
        ),
        ("unknown", "call unknown_code", ok, "jne 4f"),
        ("narrow", "call partial", ok, "jne 4f"),
        ("truncated", "call same_low", ok, "jne 4f"),
        ("indirect", "call *%r8", ok, "jne 4f"),
    ] {
        asm.push_str(&wrapper(name, setup, check, jump));
    }
    fs::write(dir.join("orig.s"), asm).unwrap();
    link_assembly(dir, &["orig.s"], "branch.dll", Some("orig.a"));
    let image = fs::read(dir.join("branch.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    for name in [
        "wrong_edge",
        "stale",
        "rejoin",
        "bad_flags",
        "bad_status",
        "bad_spill",
        "unknown",
        "narrow",
        "truncated",
        "indirect",
    ] {
        let err = compile_independent(&a, entry(&a, name), 3).unwrap_err();
        assert!(
            format!("{err:#}").contains("stack read before definition"),
            "{name}: {err:#}"
        );
    }
    let local = entry(&a, "local_sum");
    let mut generated = HELPER.to_owned();
    for name in [
        "via_tail",
        "nested",
        "direct",
        "spilled",
        "copied",
        "from_stack",
        "range_test",
    ] {
        let body =
            compile_independent(&a, entry(&a, name), 2).unwrap_or_else(|e| panic!("{name}: {e:#}"));
        let w = body
            .stack_writes
            .iter()
            .find(|w| w.guard.is_some())
            .unwrap();
        let g = w.guard.as_ref().unwrap();
        assert_eq!((w.entry_offset, w.bytes), (-16, 8));
        assert_eq!(
            g.compatible_returns,
            [Some(if name == "range_test" { 3 } else { 0 })]
        );
        assert_eq!(g.taken, name == "spilled");
        if w.callee_rva == Some(local) {
            emit(name, &body, local, &mut generated);
        }
    }
    fs::write(
        dir.join("check.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
__declspec(dllimport) U direct(U, U);
__declspec(dllimport) U spilled(U, U);
__declspec(dllimport) U copied(U, U);
int main(void){
    for(U i=0;i<65536;i++){
        U x=i*UINT64_C(0x9e3779b97f4a7c15), y=x&1?0:x;
        if (direct(0,x)!=y || spilled(0,x)!=y || copied(0,x)!=y) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(dir, &["-O2", "check.c", "orig.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    fs::write(dir.join("new.s"), generated).unwrap();
    fs::rename(dir.join("branch.dll"), dir.join("orig.dll")).unwrap();
    link_assembly(dir, &["new.s"], "branch.dll", None);
    run(dir, &dir.join("check.exe"), &[]);
}

#[test]
fn correlated_stack_reads_require_every_byte_on_every_feasible_path() {
    use volcanica::codegen::framed::compile_with_boundaries;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#".text
.seh_proc select_status
select_status:
.seh_endprologue
test %r8d,%r8d
je 1f
mov %rdx,(%rcx)
xor %eax,%eax
ret
1: mov %edx,%eax
test %eax,%eax
mov $1,%edx
cmove %edx,%eax
ret
.seh_endproc
.seh_proc relay_status
relay_status:
.seh_endprologue
jmp select_status
.seh_endproc
.seh_proc write_either
write_either:
.seh_endprologue
test %r8d,%r8d
je 1f
mov %r8,(%rcx)
ret
1: mov %r8,(%rdx)
ret
.seh_endproc
"#,
    );
    asm.push_str(HELPER);
    for (name, setup) in [
        (
            "aliased",
            "mov %rcx,%rdx\ncall write_either\ntest %r9d,%r9d\nje 4f",
        ),
        (
            "offset_alias",
            "lea 1(%rcx),%rdx\ncall write_either\ntest %r9d,%r9d\nje 4f",
        ),
        (
            "known_select",
            "call local_sum\nmov $1,%edx\ntest %eax,%eax\ncmovne %edx,%eax\ntest %eax,%eax\njne 4f",
        ),
        (
            "known_inverted",
            "call local_sum\nxor %edx,%edx\ntest %eax,%eax\ncmovne %edx,%eax\ntest %eax,%eax\njne 4f",
        ),
        (
            "untaken_read",
            "xor %eax,%eax\ntest %eax,%eax\ncmovne 40(%rsp),%rax\ntest %r8d,%r8d\nje 4f\nmov %rdx,40(%rsp)",
        ),
        ("status_tail", "call relay_status\ntest %eax,%eax\njne 4f"),
        ("status_wrong", "call relay_status\ntest %eax,%eax\nje 4f"),
        (
            "spill_equal",
            "mov %edx,48(%rsp)\ntest %edx,%edx\nje 1f\nmov %rdx,40(%rsp)\n1: cmpl $0,48(%rsp)\nje 4f",
        ),
        (
            "spill_changed",
            "mov %edx,48(%rsp)\nmovb $1,49(%rsp)\ntest %edx,%edx\nje 1f\nmov %rdx,40(%rsp)\n1: cmpl $0,48(%rsp)\nje 4f",
        ),
    ] {
        asm.push_str(&wrapper(name, setup, "", ""));
    }
    fs::write(dir.join("relations.s"), asm).unwrap();
    let image = assembly_image(dir, "relations");
    let a = Analyzer::new(&image).unwrap();
    for name in ["aliased", "status_tail", "spill_equal", "known_select"] {
        let body = compile_with_boundaries(&a, entry(&a, name), 4)
            .unwrap_or_else(|e| panic!("{name}: {e:#}"));
        assert!(!body.fragment.bytes.is_empty());
    }
    for name in [
        "offset_alias",
        "status_wrong",
        "spill_changed",
        "known_inverted",
        "untaken_read",
    ] {
        let err = compile_with_boundaries(&a, entry(&a, name), 4).unwrap_err();
        assert!(
            format!("{err:#}").contains("stack read before definition"),
            "{name}: {err:#}"
        );
    }
}
