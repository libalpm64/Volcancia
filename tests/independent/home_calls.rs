//! Source-owned Win64 callers with SAVE_NONVOL in the incoming home area.
use super::*;
use volcanica::codegen::framed::{CompiledRange, RangeCompiler};

const HELPER: &str = r#"
.text
.globl peer
.seh_proc peer
peer:
.seh_endprologue
mov %rcx,8(%rsp)
mov %rcx,16(%rsp)
mov %rcx,24(%rsp)
mov %rcx,32(%rsp)
lea 17(%rcx,%rcx,2),%rax
xor %r9,%r8
add %r8,%rax
xor %ecx,%ecx
xor %edx,%edx
ret
.seh_endproc
"#;

fn caller(name: &str, n: u32, body: &str) -> String {
    let first = n + 8;
    let second = n + 16;
    format!(
        r#"
.globl {name}
.seh_proc {name}
{name}:
mov %rbx,8(%rsp)
mov %rsi,16(%rsp)
sub ${n},%rsp
.seh_stackalloc {n}
.seh_savereg %rbx,{first}
.seh_savereg %rsi,{second}
.seh_endprologue
mov %rcx,%rbx
mov %rcx,%rsi
not %rsi
{body}
add ${n},%rsp
ret
.seh_endproc
"#
    )
}

#[test]
fn load_fence_keeps_saved_register_caller_at_original_address() {
    let tmp = tempfile::tempdir().unwrap();
    let source = caller(
        "ordered_caller",
        40,
        r#"
lfence
call peer
xor %rbx,%rax
add %rsi,%rax
mov 48(%rsp),%rbx
mov 56(%rsp),%rsi"#,
    );
    fs::write(tmp.path().join("ordered.s"), format!("{HELPER}{source}")).unwrap();
    let data = assembly_image(tmp.path(), "ordered");
    let a = Analyzer::new(&data).unwrap();
    let pc = entry(&a, "ordered_caller");
    let mut trace = Vec::new();
    let compiled = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(pc, |stage, err| trace.push((stage, err.to_string())))
        .unwrap();
    assert!(
        matches!(compiled, CompiledRange::Independent(_, None)),
        "{trace:?}"
    );
    assert!(trace.iter().all(|(stage, _)| *stage != "relocation retry"));
}

#[test]
fn saved_registers_survive_returning_calls() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = caller(
        "original",
        40,
        r#"
lea original(%rip),%r8
mov %rcx,32(%rsp)
btq $0,32(%rsp)
jnc 1f
lfence
call peer
jmp 2f
1: lfence
call *%rdx
2: xor %rbx,%rax
add %rsi,%rax
mov 48(%rsp),%rbx
mov 56(%rsp),%rsi"#,
    );
    fs::write(dir.join("source.s"), format!("{HELPER}{source}")).unwrap();
    let bytes = assembly_image(dir, "source");
    let a = Analyzer::new(&bytes).unwrap();
    let check = |a: &Analyzer<'_>, pc| {
        let body = compile_independent(a, pc, 4).unwrap();
        assert_eq!(body.calls.len(), 2);
        assert!(body.calls.iter().all(|c| c.rsp_delta == -40));
        assert!(
            matches!(body.calls[0].target, ExternalTarget::Direct{rva} if rva == entry(a,"peer"))
        );
        assert!(matches!(
            body.calls[1].target,
            ExternalTarget::Register { name: "rdx" }
        ));
        assert!(body.memory_equivalence.is_none());
        let instructions = &body.fragment.instructions;
        assert_eq!(
            instructions
                .iter()
                .filter(|i| i.decoded.mnemonic == "lfence")
                .count(),
            2
        );
        for call in &body.calls {
            let k = instructions
                .iter()
                .position(|i| i.offset == call.offset)
                .unwrap();
            assert_eq!(instructions[k - 1].decoded.mnemonic, "lfence");
        }
        let bit = body
            .stack_accesses
            .iter()
            .find(|a| a.entry_offset == -8 && a.read)
            .unwrap();
        assert_eq!((bit.bytes, bit.write), (8, false));
        body
    };
    // A pointer to the original entry is data. Rebinding it to the
    // relocated entry changes both helper results.
    let pc = entry(&a, "original");
    let reference = check(&a, pc);
    let mut trace = Vec::new();
    let selected = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(pc, |stage, err| {
            trace.push((stage, err.to_string()));
        })
        .unwrap();
    let CompiledRange::Independent(body, None) = selected else {
        panic!("{trace:?}")
    };
    assert!(
        trace
            .iter()
            .any(|(stage, err)| *stage == "compact" && err == "extended frame exit")
    );
    assert_eq!(body.fragment.bytes, reference.fragment.bytes);
    let mut copies = String::from(".text\n");
    emit_with_symbols(
        "rebuilt",
        &body,
        &[(entry(&a, "peer"), "peer"), (pc, "original")],
        &mut copies,
    );
    // Seed two nonvolatile registers. Record both registers and the two
    // incoming home words after the selected caller returns.
    copies.push_str(
        r#"
.globl observe
.seh_proc observe
observe:
push %rbx
.seh_pushreg %rbx
push %rsi
.seh_pushreg %rsi
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %r8,%rdi
mov %rcx,%rax
mov %rdx,%rcx
lea peer(%rip),%rdx
lea original(%rip),%r9
movabs $0x1122334455667788,%rbx
movabs $0x8877665544332211,%rsi
call *%rax
mov %rax,(%rdi)
mov %rbx,8(%rdi)
mov %rsi,16(%rdi)
mov (%rsp),%rcx
mov %rcx,24(%rdi)
mov 8(%rsp),%rcx
mov %rcx,32(%rdi)
add $32,%rsp
pop %rdi
pop %rsi
pop %rbx
ret
.seh_endproc
"#,
    );
    fs::write(dir.join("copies.s"), copies).unwrap();
    link_assembly(dir, &["source.s", "copies.s"], "both.dll", Some("both.a"));
    let linked = fs::read(dir.join("both.dll")).unwrap();
    let a = Analyzer::new(&linked).unwrap();
    let pc = entry(&a, "rebuilt");
    assert_ne!(pc, entry(&a, "original"));
    body.frame
        .check_unwind(a.map().lookup(pc).unwrap().unwind.as_ref().unwrap())
        .unwrap();
    check(&a, pc);
    fs::write(
        dir.join("check.c"),
        r#"
#include <stdint.h>
#include <string.h>
typedef uint64_t U;
typedef U (*fn)(U,U(*)(U));
__declspec(dllimport) U original(U,U(*)(U));
__declspec(dllimport) U rebuilt(U,U(*)(U));
__declspec(dllimport) void observe(fn,U,U*);
int main(void) {
    U seed = 0x749ac391cf800137ULL;
    const U a=0x1122334455667788ULL, b=0x8877665544332211ULL;
    for (unsigned i=0; i<1024; i++) {
        seed = seed * 6364136223846793005ULL + 1;
        U x=i<8 ? (i & 1 ? ~(U)(i/2) : i/2) : seed;
        U want[]={((x*3+17)^x)+~x,a,b,a,b}, old[5]={0}, copy[5]={0};
        observe(original,x,old);
        observe(rebuilt,x,copy);
        if (memcmp(old,want,sizeof old) || memcmp(copy,want,sizeof copy)) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(
        dir,
        &[
            "-O2",
            "-Wall",
            "-Werror",
            "check.c",
            "both.a",
            "-o",
            "check.exe",
        ],
    );
    run(dir, &dir.join("check.exe"), &[]);
}

#[test]
fn returning_call_requires_complete_home_proofs() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(HELPER);
    let cases = [
        ("short_frame", 24, "call peer"),
        ("misaligned_frame", 32, "call peer"),
        ("before_call", 40, "movb $0,49(%rsp)\ncall peer"),
        ("after_call", 40, "call peer\nmovl $0,54(%rsp)"),
        ("alias", 40, "lea 48(%rsp),%rcx\ncall peer"),
        ("indexed", 40, "call peer\nmov %rax,8(%rsp,%rcx)"),
        ("missing_restore", 40, "call peer\ntest %eax,%eax\njz 1f"),
        ("clobbered", 40, "call peer"),
        (
            "outgoing",
            40,
            "mov %rcx,8(%rsp)\ncall peer\nmov 8(%rsp),%rax",
        ),
        ("partial_restore", 40, "call peer"),
        ("bad_bit", 40, "btq $64,32(%rsp)\ncall peer"),
        ("saved_bit", 40, "btsq $3,48(%rsp)\ncall peer"),
        ("uninit_bit", 40, "btq $1,32(%rsp)\ncall peer"),
    ];
    for (name, n, code) in cases {
        let restore = match name {
            "missing_restore" => "mov 48(%rsp),%rbx\n1: mov 56(%rsp),%rsi".to_owned(),
            "clobbered" => "mov 48(%rsp),%rbx\nmov 56(%rsp),%rsi\ninc %bl".to_owned(),
            "partial_restore" => "mov 48(%rsp),%ebx\nmov 56(%rsp),%rsi".to_owned(),
            _ => format!("mov {}(%rsp),%rbx\nmov {}(%rsp),%rsi", n + 8, n + 16),
        };
        asm.push_str(&caller(name, n, &format!("{code}\n{restore}")));
    }
    // These two do not call anything. A home save alone must not
    // change the existing choice of emitter for their instructions.
    for (name, op) in [("leaf_bit", "btq $1,(%rcx)"), ("leaf_fence", "lfence")] {
        asm.push_str(&caller(
            name,
            40,
            &format!("{op}\nmov 48(%rsp),%rbx\nmov 56(%rsp),%rsi"),
        ));
    }
    fs::write(dir.join("bad.s"), asm).unwrap();
    let bytes = assembly_image(dir, "bad");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, op) in [("leaf_bit", "bt"), ("leaf_fence", "lfence")] {
        let err = compile_independent(&a, entry(&a, name), 4).expect_err(name);
        assert_eq!(err.to_string(), format!("unsupported body operation {op}"));
    }
    for (name, _, _) in cases {
        let err = compile_independent(&a, entry(&a, name), 4).expect_err(name);
        let expected = match name {
            "short_frame" | "misaligned_frame" => "invalid saved-register call area",
            "before_call" | "after_call" | "partial_restore" | "saved_bit" => {
                "overlapping saved home slot"
            }
            "missing_restore" | "clobbered" => "missing home register restore",
            "alias" | "indexed" => "unresolved saved-register stack address",
            "outgoing" | "uninit_bit" => "stack read before definition",
            "bad_bit" => "unsupported body operation bt",
            _ => unreachable!(),
        };
        assert!(err.to_string().starts_with(expected), "{name}: {err}");
    }
}

fn based_caller(name: &str, base: &str, spill: &str, release: &str) -> String {
    format!(
        r#"
.globl {name}
.seh_proc {name}
{name}:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rbp
.seh_pushreg %rbp
{base}
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
{spill}
xor %r11d,%r11d
xor %r10d,%r10d
mov %rbx,%rcx
call triple
xor %rbx,%rax
{release}
pop %rbp
ret
.seh_endproc
"#
    )
}

const TRIPLE: &str = r#"
.text
.globl triple
.seh_proc triple
triple:
.seh_endprologue
mov %rcx,8(%rsp)
lea 17(%rcx,%rcx,2),%rax
xor %ecx,%ecx
ret
.seh_endproc
"#;
const SCRATCH: &str = "lea (%rbp),%r11\nmov 16(%r11),%rbx\nmov %r11,%rsp";
const NORMAL: &str = "mov 64(%rsp),%rbx\nadd $48,%rsp";
const SPILL: &str = "mov %rcx,-16(%r11)\nlea -8(%rbp),%r10\nmov (%r10),%rbx";

#[test]
fn checked_stack_bases_preserve_unwind_and_relinked_results() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let mut asm = TRIPLE.to_owned();
    asm.push_str(&based_caller(
        "scratch_base",
        "mov %rsp,%rbp",
        SPILL,
        SCRATCH,
    ));
    asm.push_str(&based_caller(
        "biased_base",
        "lea -16(%rsp),%rbp",
        "mov %rcx,8(%rbp)\nmov -16(%r11),%rbx",
        NORMAL,
    ));
    asm.push_str(&based_caller(
        "captured_base",
        "",
        "mov %rcx,-16(%r11)\nmov 40(%rsp),%rbx",
        NORMAL,
    ));
    fs::write(d.join("bases.s"), asm).unwrap();
    let bytes = assembly_image(d, "bases");
    let a = Analyzer::new(&bytes).unwrap();
    let mut out = String::from(".text\n");
    let cases = [
        ("scratch_base", Some(-8)),
        ("biased_base", Some(-24)),
        ("captured_base", None),
    ];
    let mut copies = vec![];
    for (name, base) in cases {
        let pc = entry(&a, name);
        let b = compile_independent(&a, pc, 4).unwrap_or_else(|e| panic!("{name}: {e:#}"));
        assert_eq!(b.frame.frame_pointer, base);
        assert_eq!(b.unwind_bytes[3], 0);
        assert_eq!(b.calls.len(), 1);
        assert_eq!(b.calls[0].rsp_delta, -56);
        let slots = b
            .stack_accesses
            .iter()
            .map(|s| (s.entry_offset, s.bytes, s.read, s.write))
            .collect::<Vec<_>>();
        assert_eq!(slots, [(-16, 8, false, true), (-16, 8, true, false)]);
        let copy = format!("copy_{name}");
        emit_with_symbols(&copy, &b, &[(entry(&a, "triple"), "triple")], &mut out);
        copies.push((copy, b));
    }
    fs::write(d.join("copies.s"), out).unwrap();
    link_assembly(
        d,
        &["bases.s", "copies.s"],
        "bases_both.dll",
        Some("bases_both.a"),
    );
    let bytes = fs::read(d.join("bases_both.dll")).unwrap();
    let linked = Analyzer::new(&bytes).unwrap();
    for (copy, b) in copies {
        let pc = entry(&linked, &copy);
        let u = linked.map().lookup(pc).unwrap().unwind.as_ref().unwrap();
        assert!(u.frame_register.is_none());
        b.frame.check_unwind(u).unwrap();
        let replay = compile_independent(&linked, pc, 4).unwrap();
        assert!(
            matches!(replay.calls[0].target,ExternalTarget::Direct{rva} if rva==entry(&linked,"triple"))
        );
        assert_eq!(replay.unwind_bytes, b.unwind_bytes);
    }
    fs::write(
        d.join("verify.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
#define CASE(n) __declspec(dllimport) U n(U); __declspec(dllimport) U copy_##n(U)
CASE(scratch_base);
CASE(biased_base);
CASE(captured_base);
int main(void) {
    U seed=0xd813a23031854077ULL;
    for (unsigned i=0; i<1024; i++) {
        seed=seed*6364136223846793005ULL+1;
        U x=i<8 ? (i&1 ? ~(U)(i/2) : i/2) : seed;
        U want=(x*3+17)^x;
#define CHECK(n) if (n(x)!=want || copy_##n(x)!=want) return 1
        CHECK(scratch_base);
        CHECK(biased_base);
        CHECK(captured_base);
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
            "verify.c",
            "bases_both.a",
            "-o",
            "verify.exe",
        ],
    );
    run(d, &d.join("verify.exe"), &[]);
}

#[test]
fn saved_register_call_rejects_unsafe_aliases_and_releases() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let mut asm = TRIPLE.to_owned();
    let cases = [
        (
            "bad_release",
            SPILL,
            "lea 8(%rbp),%r11\nmov 8(%r11),%rbx\nmov %r11,%rsp",
        ),
        (
            "lost_release",
            SPILL,
            "lea (%rbp),%r11\ninc %r11\nmov 16(%r11),%rbx\nmov %r11,%rsp",
        ),
        (
            "bad_slot",
            SPILL,
            "lea (%rbp),%r11\nmov 24(%r11),%rbx\nmov %r11,%rsp",
        ),
        (
            "short_store",
            "mov %ecx,-16(%r11)\nmov -8(%rbp),%rbx",
            NORMAL,
        ),
        ("alias_return", "mov %rcx,(%r11)\nmov %rcx,%rbx", NORMAL),
        ("alias_saved", "mov %ecx,9(%r11)\nmov %rcx,%rbx", NORMAL),
        (
            "indexed_frame",
            "mov %rcx,-8(%rbp,%rdx)\nmov %rcx,%rbx",
            NORMAL,
        ),
        ("lost_base", "xor %ebp,%ebp\nmov %rcx,%rbx", NORMAL),
        ("derived_saved", "lea 16(%rbp),%r10\nmov %rcx,%rbx", NORMAL),
        (
            "missing_path",
            "test %rcx,%rcx\njz 1f\nmov %rcx,-16(%r11)\n1: mov -8(%rbp),%rbx",
            NORMAL,
        ),
    ];
    for (name, spill, release) in cases {
        asm.push_str(&based_caller(name, "mov %rsp,%rbp", spill, release));
    }
    fs::write(d.join("unsafe_bases.s"), asm).unwrap();
    let bytes = assembly_image(d, "unsafe_bases");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, _, _) in cases {
        let err = compile_independent(&a, entry(&a, name), 4).expect_err(name);
        let reason = match name {
            "short_store" | "missing_path" => "stack read before definition",
            "alias_return" => "stack access overlaps protected or undeclared bytes",
            "alias_saved" => "overlapping saved home slot",
            "lost_base" => "unpreserved register",
            _ => "unresolved saved-register stack address",
        };
        assert!(err.to_string().starts_with(reason), "{name}: {err}");
    }
}

fn partial(name: &str, result: &str) -> String {
    format!(
        r#"
.globl {name}
.seh_proc {name}
{name}:
mov %rsp,%rax
mov %rbx,8(%rax)
sub $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
mov %rcx,%rbx
test $1,%cl
jz 1f
call triple
1:
{result}
mov 48(%rsp),%rbx
add $40,%rsp
ret
.seh_endproc
"#
    )
}

#[test]
fn captured_rax_byte_result_preserves_every_return_bit() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let mut asm = TRIPLE.to_owned();
    asm.push_str(&partial("low_result", "mov %bl,%al"));
    let invalid = [
        ("raw_result", ""),
        ("skipped_byte", "test %ecx,%ecx\njz 2f\nmov %bl,%al\n2: nop"),
        ("partial_deref", "mov %bl,%al\nmov (%rax),%ecx"),
        ("partial_store", "mov %bl,%al\nmov %rax,(%rdx)"),
        ("partial_target", "mov %bl,%al\ncall *%rax"),
        ("partial_arg", "mov %bl,%al\nmov %rax,%rcx\ncall triple"),
    ];
    for (name, body) in invalid {
        asm.push_str(&partial(name, body));
    }
    fs::write(d.join("byte.s"), asm).unwrap();
    let bytes = assembly_image(d, "byte");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, _) in invalid {
        let err = compile_independent(&a, entry(&a, name), 4).expect_err(name);
        let reason = match name {
            "raw_result" | "skipped_byte" => "stack-derived return value",
            "partial_deref" => "conflicting stack origins",
            "partial_store" => "stack pointer escapes through store",
            "partial_target" => "stack-derived call destination",
            "partial_arg" => "unverified callee pointer use",
            _ => unreachable!(),
        };
        assert!(err.to_string().starts_with(reason), "{name}: {err}");
    }
    let b = compile_independent(&a, entry(&a, "low_result"), 4).unwrap();
    let mut copy = String::from(".text\n");
    emit_with_symbols(
        "low_copy",
        &b,
        &[(entry(&a, "triple"), "triple")],
        &mut copy,
    );
    // Capture the actual entry address for each invocation independently.
    copy.push_str(
        r#"
.globl measure
.seh_proc measure
measure:
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %r8,%rdi
lea -8(%rsp),%rax
mov %rax,(%rdi)
mov %rcx,%rax
mov %rdx,%rcx
call *%rax
add $32,%rsp
pop %rdi
ret
.seh_endproc
"#,
    );
    fs::write(d.join("copy.s"), copy).unwrap();
    link_assembly(d, &["byte.s", "copy.s"], "low.dll", Some("low.a"));
    fs::write(
        d.join("low.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
typedef U (*fn)(U);
__declspec(dllimport) U low_result(U);
__declspec(dllimport) U low_copy(U);
__declspec(dllimport) U measure(fn,U,U*);
int main(void) {
    for (U i=0;i<1024;i++) {
        U x=i*0x86d516e50b04ab79ULL, a=0,b=0;
        U v=measure(low_result,x,&a);
        U w=measure(low_copy,x,&b);
        U high=(x&1) ? x*3+17 : a;
        if (a!=b || v!=w || v!=((high & ~255ULL) | (x & 255))) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(
        d,
        &["-O2", "-Wall", "-Werror", "low.c", "low.a", "-o", "low.exe"],
    );
    run(d, &d.join("low.exe"), &[]);
}

fn paired_caller(name: &str, body: &str) -> String {
    format!(
        r#"
.text
.globl {name}
.seh_proc {name}
{name}:
mov %rbx,8(%rsp)
push %rbp
.seh_pushreg %rbp
mov %rsp,%rbp
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
{body}
{SCRATCH}
pop %rbp
ret
.seh_endproc
"#
    )
}

const RECURSIVE: &str = r#"mov %rdx,%rbx
mov %rcx,-8(%rbp)
test %rcx,%rcx
jz 1f
dec %rcx
lea -8(%rbp),%rdx
mov %rdx,32(%rsp)
call recursive
1: mov -8(%rbp),%rax
add $7,%rax
mov %rax,(%rbx)"#;

const HOMED: &str = r#"mov %rcx,-8(%rbp)
lea -8(%rbp),%rax
mov %rax,24(%rbp)
lea 24(%rbp),%rcx
call *%rdx
mov -8(%rbp),%rax"#;

const CLEARED: &str = r#"mov %rcx,%rbx
mov %rcx,-8(%rbp)
xor %r9d,%r9d
lea -8(%rbp,%r9),%rcx
call *%rdx
mov -8(%rbp),%rax"#;

const CHOICE: &str = r#"mov %rcx,%rbx
mov %rcx,-8(%rbp)
lea -8(%rbp),%rcx
call *%rdx
test $1,%bl
jnz 1f
lea -8(%rbp),%rax
1:"#;

#[test]
fn paired_frame_calls_execute_emitted_bytes() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let cases = [
        ("recursive", RECURSIVE),
        ("homed", HOMED),
        ("cleared", CLEARED),
        ("choice", CHOICE),
    ];
    let source = cases.map(|(name, body)| paired_caller(name, body)).concat();
    fs::write(d.join("paired.s"), source).unwrap();
    let bytes = assembly_image(d, "paired");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut copies = String::from(".text\n");
    for (name, _) in cases {
        let pc = entry(&a, name);
        let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
            panic!("unexpected lowering for {name}");
        };
        assert!(body.paired_call_reads.iter().any(|r| r.opaque_barrier));
        let frag = &body.fragment;
        if name == "recursive" {
            let call = body
                .paired_call_reads
                .iter()
                .find(|r| r.opaque_barrier && r.callee_rva == pc)
                .unwrap();
            let off = call.call_rva - pc;
            let i = volcanica::x64::decode_typed(&frag.bytes[off as usize..], frag.begin_rva + off)
                .unwrap();
            assert_ne!(frag.begin_rva, pc);
            assert_eq!(i.direct_target(), Some(i64::from(frag.begin_rva)));
        }
        // Only indirect calls and a self-relative call. No external fixups.
        fs::write(d.join(format!("{name}.bin")), &frag.bytes).unwrap();
        writeln!(
            copies,
            ".globl copy_{name}\ncopy_{name}:\n.incbin \"{name}.bin\""
        )
        .unwrap();
    }
    // Check an address-valued result against this invocation's own slot
    // without dereferencing it after the callee returns.
    copies.push_str(
        r#"
.globl measure_choice
measure_choice:
sub $40,%rsp
mov %rcx,%rax
mov %rdx,%rcx
mov %r8,%rdx
call *%rax
lea -24(%rsp),%r10
cmp %r10,%rax
jne 1f
xor %eax,%eax
1: add $40,%rsp
ret
"#,
    );
    fs::write(d.join("paired_copy.s"), copies).unwrap();
    link_assembly(
        d,
        &["paired.s", "paired_copy.s"],
        "check.dll",
        Some("check.a"),
    );
    fs::write(
        d.join("check.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
typedef U (*cb)(U *);
typedef U (*caller)(U, cb);
#define DLL __declspec(dllimport) U
DLL recursive(U,U*); DLL copy_recursive(U,U*);
DLL cleared(U,cb); DLL copy_cleared(U,cb);
DLL homed(U,U (*)(U **)); DLL copy_homed(U,U (*)(U **));
DLL choice(U,cb); DLL copy_choice(U,cb);
DLL measure_choice(caller,U,cb);
static U update(U *p) { return *p += 7; }
static U indirect(U **p) { return update(*p); }
int main(void) {
    for (U i=0;i<1024;i++) {
        U n=i%32, a=0,b=0, x=i*0x82740b310a228b49ULL+15;
        if (recursive(n,&a)!=7*(n+1) || copy_recursive(n,&b)!=a || b!=a) return 1;
        if (cleared(x,update)!=x+7 || copy_cleared(x,update)!=x+7) return 2;
        if (homed(x,indirect)!=x+7 || copy_homed(x,indirect)!=x+7) return 3;
        U expected=(x&1)?x+7:0;
        if (measure_choice(choice,x,update)!=expected ||
            measure_choice(copy_choice,x,update)!=expected) return 4;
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
            "check.c",
            "check.a",
            "-o",
            "check.exe",
        ],
    );
    run(d, &d.join("check.exe"), &[]);
}

#[test]
fn paired_frame_calls_reject_ambiguous_addresses() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let bad = [
        ("short_index", CLEARED.replace("%r9d", "%r9w")),
        ("other_index", CLEARED.replace("%r9d", "%r8d")),
        ("stale_index", CLEARED.replace("lea -8", "inc %r9\nlea -8")),
        (
            "branch_index",
            CLEARED.replace("xor %r9d,%r9d", "test %rcx,%rcx\njz 1f\nxor %r9d,%r9d\n1:"),
        ),
        ("saved_home", HOMED.replace("24(%rbp)", "16(%rbp)")),
        ("incoming_home", HOMED.replace("24(%rbp)", "48(%rbp)")),
        ("reload_home", format!("{HOMED}\nmov 24(%rbp),%rax")),
        ("store_choice", format!("{CHOICE}\nmov %rbx,(%rax)")),
        (
            "interior",
            RECURSIVE.replace("call recursive", "call interior+5"),
        ),
    ];
    let source = bad
        .iter()
        .map(|(name, body)| paired_caller(name, body))
        .collect::<String>();
    fs::write(d.join("negative.s"), source).unwrap();
    let bytes = assembly_image(d, "negative");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _) in bad {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
}

fn buffer_caller(name: &str, body: &str, public: bool) -> String {
    let export = if public {
        format!(".globl {name}")
    } else {
        String::new()
    };
    format!(
        r#"
.text
.globl marker_{name}
marker_{name}:
ret
{export}
.seh_proc {name}
{name}:
mov %rbx,8(%rsp)
push %rbp
.seh_pushreg %rbp
mov %rsp,%rbp
sub $80,%rsp
.seh_stackalloc 80
.seh_savereg %rbx,96
.seh_endprologue
{body}
mov 16(%rbp),%rbx
add $80,%rsp
pop %rbp
ret
.seh_endproc
"#
    )
}

const BUFFER_SPILL: &str = r#"mov %rcx,-8(%rbp)
lea -8(%rbp),%rax
mov %rax,-16(%rbp)
mov %rcx,(%r8)
incq (%r8)
lea -16(%rbp),%rcx
call *%rdx
mov -8(%rbp),%rax"#;

const BUFFER_HOME: &str = r#"andq $0,24(%rbp)
lea 24(%rbp),%rcx
call *%rdx
mov 24(%rbp),%rax"#;

const BUFFER_COPY: &str = r#"mov %rcx,-8(%rbp)
lea -8(%rbp),%rax
mov %rax,-16(%rbp)
movups -16(%rbp),%xmm1
movups %xmm1,-32(%rbp)
movups %xmm1,-16(%rbp)
lea -32(%rbp),%rcx
call unused
mov -24(%rbp),%rax"#;

#[test]
fn paired_buffers_execute_without_callee_write_credit() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let cases = [
        ("disputed", BUFFER_SPILL, true),
        ("updated", BUFFER_HOME, false),
        ("aggregate", BUFFER_COPY, true),
    ];
    let mut src = cases
        .map(|(name, body, public)| buffer_caller(name, body, public))
        .concat();
    src.push_str(&buffer_caller("unused", "mov $17,%eax", true));
    fs::write(d.join("buffers.s"), &src).unwrap();
    let bytes = assembly_image(d, "buffers");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut asm = String::from(".text\n");
    for (name, _, _) in cases {
        let pc = entry(&a, &format!("marker_{name}")) + 1;
        let CompiledRange::Fixed(b) = compiler.compile(pc).unwrap() else {
            panic!("{name}")
        };
        let calls = b
            .paired_call_reads
            .iter()
            .filter(|r| r.opaque_barrier)
            .collect::<Vec<_>>();
        assert_eq!(calls.len(), 1);
        assert!(b.stack_writes.is_empty());
        if name == "updated" {
            assert!(
                b.paired_reads
                    .iter()
                    .any(|r| r.entry_offset == 16 && r.bytes == 8 && r.write && r.read)
            );
        }
        let frag = b.fragment;
        fs::write(d.join(format!("{name}.bin")), &frag.bytes).unwrap();
        writeln!(asm, ".globl copy_{name}\ncopy_{name}:").unwrap();
        if name == "aggregate" {
            let at = calls[0].call_rva - pc;
            let i = volcanica::x64::decode_typed(&frag.bytes[at as usize..], frag.begin_rva + at)
                .unwrap();
            assert_eq!(i.direct_target(), Some(i64::from(entry(&a, "unused"))));
            assert_eq!(i.len, 5);
            // Relink the sole external rel32. All other bytes come from the fragment.
            writeln!(
                asm,
                ".incbin \"{name}.bin\",0,{}\n.long unused-.-4\n.incbin \"{name}.bin\",{}",
                at + 1,
                at + 5
            )
            .unwrap();
        } else {
            writeln!(asm, ".incbin \"{name}.bin\"").unwrap();
        }
    }
    // Export the private fixture only in the execution harness.
    src.push_str("\n.globl updated\n");
    fs::write(d.join("buffers.s"), src).unwrap();
    fs::write(d.join("copies.s"), asm).unwrap();
    link_assembly(d, &["buffers.s", "copies.s"], "run.dll", Some("run.a"));
    fs::write(d.join("buffers.c"),r#"
#include <stdint.h>
typedef uint64_t U;
#define DLL __declspec(dllimport) U
DLL disputed(U, void (*)(U **), U *);
DLL copy_disputed(U, void (*)(U **), U *);
DLL updated(U,void (*)(U *));
DLL copy_updated(U,void (*)(U *));
DLL aggregate(U);
DLL copy_aggregate(U);
static void change(U *p) { *p+=7; }
static void nested(U **p) { change(*p); }
int main(void) {
    for (U i=0;i<1024;i++) {
        U x=i*0x9e3779b97f4a7c15ULL-1,a=0,b=0;
        if(disputed(x,nested,&a)!=x+7 || copy_disputed(x,nested,&b)!=x+7 || a!=x+1 || a!=b) return 1;
        if(updated(x,change)!=7 || copy_updated(x,change)!=7) return 2;
        if(aggregate(x)!=x || copy_aggregate(x)!=x) return 3;
    }
    return 0;
}
"#).unwrap();
    gcc(
        d,
        &[
            "-O2",
            "-Wall",
            "-Werror",
            "buffers.c",
            "run.a",
            "-o",
            "buffers.exe",
        ],
    );
    run(d, &d.join("buffers.exe"), &[]);
}

#[test]
fn paired_buffers_reject_reloads_and_gaps() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let bad = [
        (
            "reload",
            BUFFER_SPILL.replace("lea -16", "mov -16(%rbp),%r9\nlea -16"),
            true,
        ),
        (
            "overlap",
            BUFFER_SPILL.replace("lea -16", "mov -13(%rbp),%r9b\nlea -16"),
            true,
        ),
        (
            "backedge",
            BUFFER_SPILL
                .replace(
                    "mov %rcx,-8",
                    "jmp 2f\n1: mov -16(%rbp),%r10\n2: mov %rcx,-8",
                )
                .replace("lea -16", "test %ecx,%ecx\njz 1b\nlea -16"),
            true,
        ),
        (
            "leak",
            BUFFER_SPILL.replace("incq (%r8)", "mov %rax,(%r8)"),
            true,
        ),
        (
            "other_slot",
            BUFFER_HOME.replace("andq $0,24", "andq $0,32"),
            false,
        ),
        ("short_update", BUFFER_HOME.replace("andq", "andl"), false),
        ("not_constant", BUFFER_HOME.replace("$0,", "$1,"), false),
        (
            "bypass",
            format!(
                "test %rcx,%rcx\njz 1f\n{}",
                BUFFER_HOME.replace("lea", "1: lea")
            ),
            false,
        ),
        ("public_home", BUFFER_HOME.to_owned(), true),
    ];
    let src = bad
        .iter()
        .map(|(name, body, public)| buffer_caller(name, body, *public))
        .collect::<String>();
    fs::write(d.join("unsupported.s"), src).unwrap();
    let bytes = assembly_image(d, "unsupported");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _) in bad {
        let pc = entry(&a, &format!("marker_{name}")) + 1;
        assert!(compiler.compile(pc).is_err(), "{name}");
    }
}

const HOME_DISPUTED: &str = r#"mov %rcx,-8(%rbp)
lea -8(%rbp),%rax
mov %rax,24(%rbp)
mov %rcx,(%r8)
incq (%r8)
lea 24(%rbp),%rcx
call *%rdx
mov -8(%rbp),%rax"#;

// Writing AL leaves the high bytes of the local pointer intact. Comparisons
// are safe, but the resulting register is unusable as an address.
const PARTIAL: &str = r#"mov %rcx,-8(%rbp)
lea -8(%rbp),%rax
mov (%r8),%al
sub $7,%al
cmp %al,1(%r8)
jne 1f
incq -8(%rbp)
1: lea -8(%rbp),%rcx
xor %eax,%eax
call *%rdx
mov -8(%rbp),%rax"#;

#[test]
fn paired_partial_values_and_disputed_homes_execute() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let compare = PARTIAL.replace("sub $7,%al", "nop");
    let cases = [
        ("held", HOME_DISPUTED),
        ("partial", PARTIAL),
        ("compared", compare.as_str()),
    ];
    let src = cases
        .map(|(name, body)| buffer_caller(name, body, true))
        .concat();
    fs::write(d.join("source.s"), src).unwrap();
    let bytes = assembly_image(d, "source");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    let mut asm = String::from(".text\n");
    for (name, _) in cases {
        let CompiledRange::Fixed(b) = index.compile(entry(&a, name)).unwrap() else {
            panic!("{name}")
        };
        assert!(b.stack_writes.is_empty());
        assert_eq!(
            b.paired_call_reads
                .iter()
                .filter(|r| r.opaque_barrier)
                .count(),
            1
        );
        fs::write(d.join(format!("{name}.bin")), b.fragment.bytes).unwrap();
        writeln!(
            asm,
            ".globl copy_{name}\ncopy_{name}:\n.incbin \"{name}.bin\""
        )
        .unwrap();
    }
    fs::write(d.join("copies.s"), asm).unwrap();
    link_assembly(d, &["source.s", "copies.s"], "both.dll", Some("both.a"));
    fs::write(
        d.join("driver.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
typedef U indirect(U,void (*)(U **),U *);
typedef U compare(U,void (*)(U *),uint8_t *);
__declspec(dllimport) extern indirect held, copy_held;
__declspec(dllimport) extern compare partial, copy_partial, compared, copy_compared;
static void add(U *v) { *v += 7; }
static void nested(U **v) { add(*v); }
int main(void) {
    for (U i=0;i<1024;++i) {
        U x=i*UINT64_C(0x9e3779b97f4a7c15)-1,a=0,b=0;
        uint8_t data[]={(uint8_t)i,(uint8_t)(i-7*(i>>8))};
        U sub=x+7+((uint8_t)(data[0]-7)==data[1]);
        U same=x+7+(data[0]==data[1]);
        if (held(x,nested,&a)!=x+7 || copy_held(x,nested,&b)!=x+7 || a!=x+1 || a!=b) return 1;
        if (partial(x,add,data)!=sub || copy_partial(x,add,data)!=sub) return 2;
        if (compared(x,add,data)!=same || copy_compared(x,add,data)!=same) return 3;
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
fn paired_partial_values_cannot_escape_or_reload() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let cases = [
        (
            "bad_reload",
            HOME_DISPUTED.replace("incq (%r8)", "mov 25(%rbp),%r9b"),
        ),
        (
            "bad_pointer",
            PARTIAL.replace("cmp %al,1(%r8)", "mov (%rax),%r9\ncmp %al,1(%r8)"),
        ),
        (
            "bad_store",
            PARTIAL.replace("cmp %al,1(%r8)", "mov %rax,(%r8)"),
        ),
        ("bad_home", HOME_DISPUTED.replace("24(%rbp)", "16(%rbp)")),
    ];
    let src = cases
        .iter()
        .map(|(name, body)| buffer_caller(name, body, true))
        .collect::<String>();
    fs::write(d.join("reject.s"), src).unwrap();
    let bytes = assembly_image(d, "reject");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, _) in cases {
        assert!(index.compile(entry(&a, name)).is_err(), "{name}");
    }
}
