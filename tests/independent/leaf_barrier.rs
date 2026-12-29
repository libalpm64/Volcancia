//! Exercise the leaf barrier on the real Win64 stack in a source-owned DLL.
use super::*;
use volcanica::codegen::framed::{CompiledRange, RangeCompiler};

fn leaf(name: &str, barrier: &str, overwrite: &str) -> String {
    format!(
        r#"
.globl {name}
.seh_proc {name}
{name}:
.seh_endprologue
mov %rcx,%rax
{barrier}
mov %rdx,%r9
{overwrite}
jne 1f
inc %rax
1: ret
.seh_endproc
"#
    )
}

const LOCKED: &str = "lock orb $0,(%rsp)";
const SHIFT: &str = "shr $5,%r9";

#[test]
fn leaf_barrier_executes() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let source = format!(
        ".text\n{}{}",
        leaf("straight", LOCKED, SHIFT),
        leaf("jumped", LOCKED, "jmp 2f\n2: shr $5,%r9")
    );
    fs::write(d.join("source.s"), source).unwrap();
    let bytes = assembly_image(d, "source");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut assembly = String::from(".text\n");
    for name in ["straight", "jumped"] {
        let CompiledRange::Fixed(b) = compiler.compile(entry(&a, name)).unwrap() else {
            panic!("{name}")
        };
        assert!(b.stack_writes.is_empty());
        assert!(b.paired_call_reads.is_empty());
        assert!(b.paired_reads.is_empty());
        assert_eq!(
            b.fragment
                .bytes
                .windows(5)
                .filter(|b| *b == [0xf0, 0x80, 0x0c, 0x24, 0])
                .count(),
            1
        );
        fs::write(d.join(format!("{name}.bin")), b.fragment.bytes).unwrap();
        writeln!(
            assembly,
            ".globl copy_{name}\ncopy_{name}:\n.incbin \"{name}.bin\""
        )
        .unwrap();
    }
    fs::write(d.join("copies.s"), assembly).unwrap();
    link_assembly(d, &["source.s", "copies.s"], "both.dll", Some("both.a"));
    fs::write(
        d.join("driver.c"),
        r#"
#include <stdint.h>
typedef uint64_t fn(uint64_t,uint64_t);
__declspec(dllimport) extern fn straight, jumped, copy_straight, copy_jumped;
int main(void) {
    for (uint64_t n=0; n<1024; ++n) {
        uint64_t x = ~n * UINT64_C(0x9e3779b97f4a7c15);
        uint64_t y = (n & 1) ? n << 48 : n >> 1;
        uint64_t expected = x + (y < 32);
        if (straight(x,y)!=expected || copy_straight(x,y)!=expected ||
            jumped(x,y)!=expected || copy_jumped(x,y)!=expected) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(
        d,
        &[
            "-O2",
            "-Wall",
            "-Werror",
            "driver.c",
            "both.a",
            "-o",
            "driver.exe",
        ],
    );
    run(d, &d.join("driver.exe"), &[]);
}

#[test]
fn leaf_barrier_rejects_changes_and_live_flags() {
    let cases = [
        ("mask", "lock orb $1,(%rsp)", SHIFT),
        ("offset", "lock orb $0,1(%rsp)", SHIFT),
        ("unlocked", "orb $0,(%rsp)", SHIFT),
        ("wide", "lock orq $0,(%rsp)", SHIFT),
        ("flag_use", LOCKED, "setz %al\nshr $5,%r9"),
        ("masked", LOCKED, "shr $64,%r9"),
        ("variable", LOCKED, "shr %cl,%r9"),
        ("other_read", LOCKED, "mov (%rsp),%rax\nshr $5,%r9"),
    ];
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let mut source = String::from(".text\n");
    for (name, op, flags) in cases {
        source.push_str(&leaf(name, op, flags));
    }
    fs::write(d.join("negative.s"), source).unwrap();
    let bytes = assembly_image(d, "negative");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _) in cases {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
}
