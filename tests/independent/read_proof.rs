use super::*;
use volcanica::codegen::framed::{Unproved, compile_with_boundaries};

const HELPERS: &str = r#"
.text
.globl write_leaf
.seh_proc write_leaf
write_leaf:
.seh_endprologue
cmp $7,%edx
jne 1f
mov %r8,(%rcx)
1: ret
.seh_endproc
.globl relay
.seh_proc relay
relay:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call write_leaf
add $40,%rsp
ret
.seh_endproc
"#;

#[test]
fn initialization_survives_shared_restores_without_combining_partial_paths() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, left, right) in [
        ("full", "movq %rdx,(%r10)", "movq %rcx,(%r10)"),
        ("halves", "movl %edx,(%r10)", "movl %ecx,4(%r10)"),
    ] {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
push %rbx
.seh_pushreg rbx
sub $48,%rsp
.seh_stackalloc 48
.seh_endprologue
lea 32(%rsp),%r10
test %ecx,%ecx
je 1f
{left}
jmp 2f
1: {right}
2: mov 32(%rsp),%rax
test %edx,%edx
je 3f
add $48,%rsp
jmp 4f
3: add $48,%rsp
4: pop %rbx
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("init.s"), asm).unwrap();
    let bytes = assembly_image(dir, "init");
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_with_boundaries(&a, entry(&a, name), 4);
    let body = compile("full").unwrap();
    let proof = body.read_proof.unwrap();
    assert_eq!(proof.strategy, Some("frame-local"));
    assert!(proof.complete && proof.unresolved.is_empty() && body.memory_equivalence.is_none());
    let err = compile("halves")
        .unwrap_err()
        .downcast::<Unproved>()
        .unwrap();
    let proof = err.report.unwrap();
    assert!(proof.complete && proof.unresolved.contains(&err.site));
    assert_eq!(proof.missing.len(), 8);
}

#[test]
fn separate_paths_and_nested_writes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let maybe = "xor %eax,%eax\ntest %rcx,%rcx\nje 1f\nmov %rcx,32(%rsp)\n1:";
    let repeated = "test %rcx,%rcx\nje 2f\nmov 32(%rsp),%rax\n2: nop";
    let fill =
        "lea 32(%rsp),%r10\nxor %edx,%edx\n1: mov %rcx,(%r10,%rdx,8)\ninc %edx\ncmp $3,%edx\njb 1b";
    let invoke = "mov %rcx,%r8\nlea 32(%rsp),%rcx";
    for (name, body) in [
        ("correlated", format!("{maybe}\n{repeated}")),
        ("stale_guard", format!("{maybe}\ninc %rcx\n{repeated}")),
        ("redefined", format!("{maybe}\nmov %rdx,%rcx\n{repeated}")),
        ("fill_all", format!("{fill}\nmov 48(%rsp),%rax")),
        (
            "long_fill",
            format!("{}\nmov 280(%rsp),%rax", fill.replace("$3,", "$32,")),
        ),
        (
            "long_short",
            format!("{}\nmov 288(%rsp),%rax", fill.replace("$3,", "$32,")),
        ),
        ("off_by_one", format!("{fill}\nmov 56(%rsp),%rax")),
        (
            "zero_trip",
            format!("test %rcx,%rcx\nje 2f\n{fill}\n2: mov 48(%rsp),%rax"),
        ),
        ("early_read", format!("mov 48(%rsp),%rax\n{fill}")),
        (
            "later_gap",
            format!("{fill}\nmov 48(%rsp),%rax\nadd 56(%rsp),%rax"),
        ),
        (
            "nested",
            format!("{invoke}\nmov $7,%edx\ncall relay\nmov 32(%rsp),%rax"),
        ),
        (
            "other_context",
            format!("{invoke}\nmov $8,%edx\ncall relay\nmov 32(%rsp),%rax"),
        ),
        (
            "unknown_context",
            format!("{invoke}\ncall relay\nmov 32(%rsp),%rax"),
        ),
        (
            "wrong_width",
            format!("{invoke}\nmov $7,%edx\ncall relay\nmov 36(%rsp),%rax"),
        ),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\nsub $328,%rsp\n.seh_stackalloc 328\n.seh_endprologue\n{body}\nadd $328,%rsp\nret\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("helpers.s"), HELPERS).unwrap();
    fs::write(dir.join("orig.s"), asm).unwrap();
    link_assembly(dir, &["orig.s", "helpers.s"], "reads.dll", Some("orig.a"));
    let bytes = fs::read(dir.join("reads.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_with_boundaries(&a, entry(&a, name), 4);
    for name in [
        "stale_guard",
        "redefined",
        "zero_trip",
        "long_short",
        "off_by_one",
        "early_read",
        "later_gap",
        "other_context",
        "unknown_context",
        "wrong_width",
    ] {
        let error = compile(name).expect_err(name);
        let failure = error
            .downcast_ref::<Unproved>()
            .unwrap_or_else(|| panic!("{name}: {error:#}"));
        let report = failure.report.as_ref().unwrap();
        assert!(report.unresolved.contains(&failure.site), "{name}");
        assert_eq!(report.missing.is_empty(), name == "later_gap", "{name}");
        assert!(
            report.complete && !report.unresolved.is_empty(),
            "{name}: {report:?}"
        );
        assert_eq!(
            report.unresolved.contains(&report.original_site),
            name != "later_gap",
            "{name}"
        );
    }
    let mut generated = String::from(".text\n");
    for name in ["correlated", "fill_all", "long_fill", "nested"] {
        let body = compile(name).unwrap_or_else(|e| panic!("{name} {e:#}"));
        let proof = body.read_proof.as_ref().unwrap();
        assert!(
            proof.complete
                && proof.required.len() == 8
                && proof.required == proof.seen_defined
                && proof.missing.is_empty()
                && proof.unresolved.is_empty()
                && proof.checked.contains(&proof.original_site)
        );
        match name {
            "correlated" => assert!(!proof.branches.is_empty()),
            "fill_all" | "long_fill" => assert!(!proof.back_edges.is_empty()),
            _ => assert!(proof.max_depth >= 3 && proof.callees.len() >= 2),
        }
        emit_with_symbols(
            name,
            &body,
            &[(entry(&a, "relay"), "relay")],
            &mut generated,
        );
    }
    fs::write(
        dir.join("check.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
__declspec(dllimport) U correlated(U),fill_all(U),long_fill(U),nested(U);
int main(void) {
    for(U n=0;n<65536;n++){
        U x=n*6364136223846793005ULL;
        if(correlated(x)!=x || fill_all(x)!=x || long_fill(x)!=x || nested(x)!=x) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(dir, &["-O2", "check.c", "orig.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    fs::rename(dir.join("reads.dll"), dir.join("orig.dll")).unwrap();
    fs::write(dir.join("new.s"), generated).unwrap();
    link_assembly(dir, &["new.s", "helpers.s"], "reads.dll", None);
    run(dir, &dir.join("check.exe"), &[]);
}

// The helper advances through register homes and a fifth stack argument.
// Its count is spilled between stores. Only a count of three proves all
// outputs, and two pointers can legitimately refer to the same object.
const CURSOR: &str = r#"
.text
.globl write_outputs
.seh_proc write_outputs
write_outputs:
sub $24,%rsp
.seh_stackalloc 24
.seh_endprologue
mov %r8,48(%rsp)
mov %r9,56(%rsp)
lea 48(%rsp),%rax
mov %rax,8(%rsp)
movl $0,(%rsp)
1:
mov 8(%rsp),%rax
lea 8(%rax),%r10
mov %r10,8(%rsp)
mov (%rax),%rax
mov %rcx,(%rax)
incl (%rsp)
inc %rcx
cmp %edx,(%rsp)
jb 1b
mov (%rsp),%eax
add $24,%rsp
ret
.seh_endproc
"#;

#[test]
fn return_count_tracks_each_output() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut source = String::from(".text\n");
    for (name, third, guard) in [
        ("three", 56, 3),
        ("aliased", 48, 3),
        ("partial", 52, 3),
        ("short_count", 56, 2),
    ] {
        writeln!(
            source,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $72,%rsp
.seh_stackalloc 72
.seh_endprologue
lea 40(%rsp),%r8
lea 48(%rsp),%r9
lea {third}(%rsp),%rax
mov %rax,32(%rsp)
call write_outputs
cmp ${guard},%eax
jne 1f
mov 40(%rsp),%rax
add 48(%rsp),%rax
add 56(%rsp),%rax
jmp 2f
1: xor %eax,%eax
2: add $72,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    let mut helpers = String::from(CURSOR);
    helpers.push_str(
        r#"
.globl write_success
.seh_proc write_success
write_success:
.seh_endprologue
mov %ecx,%eax
test %eax,%eax
jne 1f
mov %rdx,(%r8)
xor %eax,%eax
1: ret
.seh_endproc
"#,
    );
    for (name, test) in [
        ("full_status", "test %r10d,%r10d"),
        ("low_status", "test %r10b,%r10b"),
    ] {
        writeln!(
            source,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
lea 40(%rsp),%r8
call write_success
mov %eax,48(%rsp)
mov 48(%rsp),%r10d
{test}
jne 1f
mov 40(%rsp),%rax
1: add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    // Exercise a direct call to a single import jump on every MinGW build.
    // Some CRTs supply an exit wrapper with a separate frame instead.
    helpers.push_str("\n.Lexit_thunk:\njmp *__imp_exit(%rip)\n");
    for (name, branch) in [("stop_all", ""), ("stop_some", "test %rcx,%rcx\nje 1f")] {
        writeln!(
            helpers,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{branch}
xor %ecx,%ecx
call .Lexit_thunk
1: add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
        writeln!(
            source,
            r#"
.globl guard_{name}
.seh_proc guard_{name}
guard_{name}:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
test %rdx,%rdx
je 1f
mov %rcx,40(%rsp)
jmp 2f
1: call {name}
2: mov 40(%rsp),%rax
add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    for (tag, result) in [("ambiguous", "mov $3,%eax"), ("unknown", "mov %ecx,%eax")] {
        let helper = format!("write_{tag}");
        helpers.push_str(
            &CURSOR
                .replace("write_outputs", &helper)
                .replace("mov (%rsp),%eax", result),
        );
        let caller = source.split(".globl aliased").next().unwrap();
        source.push_str(
            &caller
                .replace("three", tag)
                .replace("write_outputs", &helper),
        );
    }
    fs::write(dir.join("helpers.s"), helpers).unwrap();
    fs::write(dir.join("orig.s"), source).unwrap();
    link_assembly(dir, &["orig.s", "helpers.s"], "out.dll", Some("orig.a"));
    let bytes = fs::read(dir.join("out.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_with_boundaries(&a, entry(&a, name), 4);
    let success = compile("full_status").unwrap();
    assert!(success.read_proof.as_ref().unwrap().unresolved.is_empty());
    let terminal = compile("guard_stop_all").unwrap();
    assert_eq!(terminal.read_proof.unwrap().terminating_calls.len(), 1);
    for name in [
        "aliased",
        "partial",
        "short_count",
        "ambiguous",
        "unknown",
        "guard_stop_some",
        "low_status",
    ] {
        let err = compile(name).expect_err(name);
        let proof = err
            .downcast_ref::<Unproved>()
            .unwrap_or_else(|| panic!("{name} {err:#}"))
            .report
            .as_ref()
            .unwrap();
        assert!(proof.complete && !proof.unresolved.is_empty(), "{name}");
    }
    let body = compile("three").unwrap();
    let proof = body.read_proof.as_ref().unwrap();
    assert!(proof.complete && proof.unresolved.is_empty());
    let evidence = serde_json::to_value(&proof.outputs).unwrap();
    for arg in [3, 4, 5] {
        assert!(
            evidence
                .as_array()
                .unwrap()
                .iter()
                .any(|r| r["argument"] == arg && r["result"] == 3)
        );
    }
    let mut out = String::from(".text\n");
    emit_with_symbols(
        "three",
        &body,
        &[(entry(&a, "write_outputs"), "write_outputs")],
        &mut out,
    );
    emit_with_symbols(
        "full_status",
        &success,
        &[(entry(&a, "write_success"), "write_success")],
        &mut out,
    );
    fs::write(dir.join("new.s"), out).unwrap();
    fs::write(
        dir.join("check.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
__declspec(dllimport) U three(U,unsigned),full_status(unsigned,U);
int main(void) {
    for(U n=0;n<65536;n++){
        U x=n*6364136223846793005ULL;
        if(full_status(n,x)!=(n?n:x))return 2;
        for(unsigned k=1;k<=3;k++)
            if(three(x,k)!=(k==3?3*x+3:0))return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(dir, &["-O2", "check.c", "orig.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    fs::rename(dir.join("out.dll"), dir.join("orig.dll")).unwrap();
    link_assembly(dir, &["new.s", "helpers.s"], "out.dll", None);
    run(dir, &dir.join("check.exe"), &[]);
}

#[test]
fn output_proof_keeps_tail_status_unknown_and_checks_both_exchange_operands() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, helper, ok) in [
        (
            "after_swap",
            "mov %rdx,%rax\nxchg %ah,%al\nmov %rax,(%rcx)\nret",
            true,
        ),
        ("lost_pointer", "xchg %rcx,%r9\nmov %rax,(%rcx)\nret", false),
        ("partial", "mov %edx,(%rcx)\njmp *%r8", false),
        (
            "tail_all",
            "test %edx,%edx\nje 1f\nmov %rdx,(%rcx)\njmp *%r8\n1: movq $1,(%rcx)\nret",
            true,
        ),
        (
            "tail_gap",
            "test %edx,%edx\nje 1f\njmp *%r8\n1: movq $1,(%rcx)\nret",
            false,
        ),
        (
            "scaled",
            "mov $3,%eax\nshl $2,%eax\ncmp $12,%eax\njne 1f\nmov %rdx,(%rcx)\n1: ret",
            true,
        ),
        (
            "scaled_short",
            "mov $3,%eax\nshl $2,%eax\ncmp $13,%eax\njne 1f\nmov %rdx,(%rcx)\n1: ret",
            false,
        ),
    ] {
        let label = if ok { "valid" } else { "invalid" };
        writeln!(asm,".globl {label}_{name}\n.seh_proc {label}_{name}\n{label}_{name}:\nsub $40,%rsp\n.seh_stackalloc 40\n.seh_endprologue\nlea 32(%rsp),%rcx\ncall helper_{name}\nmov 32(%rsp),%rax\nadd $40,%rsp\nret\n.seh_endproc\n.seh_proc helper_{name}\nhelper_{name}:\n.seh_endprologue\n{helper}\n.seh_endproc").unwrap();
    }
    for (name, result) in [("error_status", "$11"), ("false_success", "$0")] {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea 32(%rsp),%rcx
call nested_{name}
test %eax,%eax
jne 1f
mov 32(%rsp),%rax
1: add $40,%rsp
ret
.seh_endproc
.seh_proc nested_{name}
nested_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
xchg %ah,%al
test %edx,%edx
jne 2f
movq $42,(%rcx)
xor %eax,%eax
jmp 3f
2: mov $0,%ecx
call status_{name}
3: add $40,%rsp
ret
.seh_endproc
.seh_proc status_{name}
status_{name}:
.seh_endprologue
mov {result},%eax
ret
.seh_endproc
"#
        )
        .unwrap();
    }
    fs::write(dir.join("proof.s"), asm).unwrap();
    let bytes = assembly_image(dir, "proof");
    let a = Analyzer::new(&bytes).unwrap();
    for name in [
        "valid_after_swap",
        "valid_tail_all",
        "valid_scaled",
        "error_status",
    ] {
        let body = compile_with_boundaries(&a, entry(&a, name), 4)
            .unwrap_or_else(|e| panic!("{name}: {e:#}"));
        let proof = body.read_proof.unwrap();
        assert!(proof.complete && proof.unresolved.is_empty() && proof.missing.is_empty());
        if name == "valid_tail_all" {
            assert!(!proof.opaque_tail_returns.is_empty());
        }
    }
    for name in [
        "invalid_lost_pointer",
        "invalid_partial",
        "false_success",
        "invalid_tail_gap",
        "invalid_scaled_short",
    ] {
        let error = compile_with_boundaries(&a, entry(&a, name), 4).expect_err(name);
        assert!(error.is::<Unproved>(), "{name}: {error:#}");
    }
}

#[test]
fn observations_do_not_authorize_skipped_or_invented_stores() {
    use std::collections::BTreeSet;
    use volcanica::codegen::framed::CallerIndex;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let asm = r#"
.text
.globl maybe_write
.seh_proc maybe_write
maybe_write:
.seh_endprologue
movb $7,4(%rcx)
test %edx,%edx
jne 1f
movl $17,(%rcx)
xor %eax,%eax
ret
1: mov $1,%eax
ret
.seh_endproc
.globl unsafe_read
.seh_proc unsafe_read
unsafe_read:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea 32(%rsp),%rcx
call maybe_write
mov 32(%rsp),%eax
add $40,%rsp
ret
.seh_endproc
"#;
    fs::write(dir.join("review.s"), asm).unwrap();
    let bytes = assembly_image(dir, "review");
    let a = Analyzer::new(&bytes).unwrap();
    let mut index = CallerIndex::build(&a).unwrap();
    let target = entry(&a, "maybe_write");
    let owner = entry(&a, "unsafe_read");
    let site = a
        .at(owner)
        .unwrap()
        .instructions()
        .find(|l| l.instruction.direct_target() == Some(target.into()))
        .unwrap()
        .rva;
    use volcanica::codegen::framed::{CallbackContract, CallbackWhen};
    let hypothesis = CallbackContract {
        owner,
        site,
        interface: "test only".into(),
        argument: 1,
        bytes: Some(4),
        length_argument: None,
        when: CallbackWhen::NormalReturn,
    };
    assert!(
        index
            .probe_direct_output(owner, hypothesis.clone())
            .is_err()
    );
    assert!(
        index
            .probe_direct_output(target, hypothesis)
            .unwrap()
            .would_compile
    );
    assert!(
        index
            .compile_demanded(owner, &[])
            .unwrap_err()
            .is::<Unproved>()
    );

    let report = index
        .review_writes(target, &BTreeSet::from([(1, 0), (1, 4), (1, 5), (2, 0)]))
        .unwrap();
    assert_eq!(report.always, BTreeSet::from([(1, 4)]));
    assert_eq!(report.eax_zero, BTreeSet::from([(1, 0)]));
    assert_eq!(report.unverified, BTreeSet::from([(1, 5), (2, 0)]));
    assert!(
        index
            .review_writes(target, &BTreeSet::from([(0, 0)]))
            .is_err()
    );
    assert!(
        index
            .compile_reviewed(entry(&a, "unsafe_read"), &[])
            .unwrap_err()
            .is::<Unproved>()
    );
}

#[test]
fn aligned_fills_require_gap_free_coverage() {
    use std::collections::BTreeSet;
    use volcanica::codegen::framed::CallerIndex;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, shift) in [("filled", 3), ("gap", 4)] {
        asm.push_str(&format!(
            r#"
.globl {name}
.seh_proc {name}
{name}:
push %rdi
.seh_pushreg %rdi
.seh_endprologue
test %rcx,%rcx
je 1f
mov $37,%eax
xor %r8d,%r8d
mov %r8,(%rcx)
mov %eax,%edx
add %rcx,%rdx
add $8,%rdx
mov %r8,-16(%rdx)
lea 8(%rcx),%rdx
and $-8,%rdx
sub %rdx,%rcx
add %ecx,%eax
and $-8,%eax
shr ${shift},%eax
mov %eax,%ecx
mov %rdx,%rdi
mov %r8,%rax
rep stosq
xor %eax,%eax
pop %rdi
ret
1: mov $1,%eax
pop %rdi
ret
.seh_endproc
.globl read_{name}
.seh_proc read_{name}
read_{name}:
sub $88,%rsp
.seh_stackalloc 88
.seh_endprologue
lea 32(%rsp),%rcx
call {name}
movb $1,56(%rsp)
mov 56(%rsp),%eax
add $88,%rsp
ret
.seh_endproc
"#
        ));
    }
    fs::write(dir.join("fill.s"), asm).unwrap();
    let bytes = assembly_image(dir, "fill");
    let a = Analyzer::new(&bytes).unwrap();
    let mut index = CallerIndex::build(&a).unwrap();
    let (body, _) = index
        .compile_demanded(entry(&a, "read_filled"), &[])
        .unwrap();
    let p = body.unwrap().read_proof.unwrap();
    let d = p.demand.unwrap();
    assert!(p.complete && p.unresolved.is_empty());
    assert_eq!(d.missing.len(), 1);
    assert_eq!(p.demand_writes.len(), 3);
    for &(read, byte, writer) in &p.demand_writes {
        assert!(
            d.questions
                .iter()
                .any(|q| (q.0, q.1, q.2) == (read, byte, writer))
        );
    }
    assert_eq!(
        d.questions.iter().map(|q| q.4).collect::<Vec<_>>(),
        [25, 26, 27]
    );
    let err = index
        .compile_demanded(entry(&a, "read_gap"), &[])
        .unwrap_err();
    let p = err
        .downcast_ref::<Unproved>()
        .unwrap()
        .report
        .as_ref()
        .unwrap();
    assert!(!p.unresolved.is_empty());
    let candidates = (0..38).map(|n| (1, n)).collect();
    let report = index
        .review_writes(entry(&a, "filled"), &candidates)
        .unwrap();
    assert_eq!(report.unverified, BTreeSet::from([(1, 37)]), "{report:?}");
    assert_eq!(report.eax_zero.len(), 37);
    let bad = index.review_writes(entry(&a, "gap"), &candidates).unwrap();
    assert!(bad.unverified.contains(&(1, 25)));
}

#[test]
fn global_context_requires_every_predecessor_and_no_clobber() {
    use volcanica::codegen::framed::CallerIndex;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#"
.data
.globl ready
ready: .long 0
other: .long 0
.quad private_callback
.text
.seh_proc tail_init
tail_init:
.seh_endprologue
jmp init_ok
.seh_endproc
.seh_proc init_ok
init_ok:
.seh_endprologue
movl $1,ready(%rip)
ret
.seh_endproc
.seh_proc maybe_init
maybe_init:
.seh_endprologue
test %edx,%edx
jne 1f
movl $1,ready(%rip)
xor %eax,%eax
ret
1: movl $0,ready(%rip)
mov $1,%eax
ret
.seh_endproc
.globl clear_ready
.seh_proc clear_ready
clear_ready:
.seh_endprologue
movl $0,ready(%rip)
ret
.seh_endproc
.globl sink
.seh_proc sink
sink:
.seh_endprologue
ret
.seh_endproc
"#,
    );
    for (name, op) in [
        ("private_a", "call private_b"),
        ("private_b", "call sink"),
        ("private_conflict", "call sink"),
        ("private_callback", "call sink"),
        ("private_cycle", "call private_cycle"),
        ("private_reset", "call sink"),
        ("init_chain", "call init_ok"),
        ("clear_chain", "call clear_ready"),
        ("keep_chain", "call sink\nmovl $1,other(%rip)"),
        ("partial_chain", "movb $1,ready+1(%rip)"),
        ("maybe_chain", "call maybe_init"),
        ("recur_chain", "call recur_chain"),
        ("opaque_chain", "call *%r8"),
    ] {
        asm.push_str(&format!(".seh_proc {name}\n{name}:\nsub $40,%rsp\n.seh_stackalloc 40\n.seh_endprologue\n{op}\nadd $40,%rsp\nret\n.seh_endproc\n"));
    }
    let cases = [
        (
            "seed_root",
            "movl $1,ready(%rip)\ncall private_a\ncall private_conflict\ncall private_callback\nmovl $0,ready(%rip)\ncall private_conflict\ncall private_reset",
            false,
        ),
        ("chain_entry", "call init_chain\ncall chain_middle", true),
        ("chain_middle", "call chain_inner", false),
        ("chain_inner", "call keep_chain", false),
        ("nested_reg", "mov $1,%eax\nmov %eax,ready(%rip)", true),
        (
            "nested_loop",
            "movl $1,ready(%rip)\n1: call keep_chain\ndec %ecx\njne 1b",
            true,
        ),
        (
            "nested_loop_clear",
            "movl $1,ready(%rip)\ntest %ecx,%ecx\nje 1f\ncall clear_chain\n1:",
            false,
        ),
        ("nested_tail", "call tail_init", true),
        (
            "nested_barrier",
            "call init_chain\nlock orq $0,(%rsp)",
            true,
        ),
        ("nested_read", "mov ready(%rip),%eax", false),
        ("nested_init", "call init_chain", true),
        (
            "nested_clear",
            "movl $1,ready(%rip)\ncall clear_chain",
            false,
        ),
        ("nested_keep", "movl $1,ready(%rip)\ncall keep_chain", true),
        (
            "nested_overlap",
            "movl $1,ready(%rip)\ncall partial_chain",
            false,
        ),
        (
            "nested_status",
            "call maybe_chain\ntest %eax,%eax\njne 2f",
            true,
        ),
        ("nested_unchecked", "call maybe_chain", false),
        (
            "nested_recursive",
            "movl $1,ready(%rip)\ncall recur_chain",
            false,
        ),
        (
            "nested_opaque",
            "movl $1,ready(%rip)\ncall opaque_chain",
            false,
        ),
        ("nested_recover", "call opaque_chain\ncall init_chain", true),
        (
            "checked",
            "mov ready(%rip),%eax\ntest %eax,%eax\nje 2f",
            true,
        ),
        ("zero", "cmpl $0,ready(%rip)\njne 2f", false),
        ("written", "movl $1,ready(%rip)", true),
        (
            "reset_after",
            "movl $1,ready(%rip)\nmovl $0,ready(%rip)",
            false,
        ),
        ("aliased", "movl $1,ready(%rip)\nmovb $0,(%rcx)", false),
        (
            "intervening",
            "movl $1,ready(%rip)\ncall clear_ready",
            false,
        ),
        ("preserved", "movl $1,ready(%rip)\ncall sink", true),
        (
            "join_paths",
            "test %edx,%edx\nje 1f\nmovl $1,ready(%rip)\n1:",
            false,
        ),
    ];
    for (name, guard, _) in cases {
        asm.push_str(&format!(
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{guard}
call sink
2: add $40,%rsp
ret
.seh_endproc
"#
        ));
    }
    fs::write(dir.join("ctx.s"), asm).unwrap();
    let bytes = assembly_image(dir, "ctx");
    let a = Analyzer::new(&bytes).unwrap();
    let index = CallerIndex::build(&a).unwrap();
    let flag = a
        .at(entry(&a, "checked"))
        .unwrap()
        .instructions()
        .find_map(|i| {
            if let [
                _,
                volcanica::x64::Operand::Memory {
                    base: Some("rip"),
                    displacement,
                    ..
                },
            ] = i.instruction.operands.as_slice()
            {
                (i.rva + u32::from(i.instruction.len)).checked_add_signed(*displacement)
            } else {
                None
            }
        })
        .unwrap();
    let edge = |caller: &str, callee: &str| {
        let at = entry(&a, caller);
        let pc = a
            .at(at)
            .unwrap()
            .instructions()
            .find(|i| i.instruction.direct_target() == Some(entry(&a, callee).into()))
            .unwrap()
            .rva;
        (at, pc)
    };
    let chain = [
        edge("chain_entry", "chain_middle"),
        edge("chain_middle", "chain_inner"),
        edge("chain_inner", "sink"),
    ];
    use volcanica::codegen::framed::WordState;
    let inventory = index.entry_inventory(&bytes).unwrap();
    assert!(inventory.slots.contains(&flag));
    assert!(index.entry_inventory(&bytes[..bytes.len() - 1]).is_err());
    let facts = inventory.propagate(flag).unwrap();
    let targets = |owner| {
        a.at(owner)
            .unwrap()
            .instructions()
            .filter_map(|i| i.instruction.direct_target().map(|t| t as u32))
            .collect::<Vec<_>>()
    };
    let calls = targets(entry(&a, "seed_root"));
    assert_eq!(facts.entries[&calls[0]].state, WordState::Nonzero);
    assert_eq!(
        facts.entries[&targets(calls[0])[0]].state,
        WordState::Nonzero
    );
    assert_eq!(facts.entries[&calls[1]].state, WordState::Unknown);
    assert_eq!(facts.entries[&calls[2]].state, WordState::Unknown);
    assert!(facts.entries[&calls[2]].open.contains("absolute address"));
    assert_eq!(facts.entries[&calls[4]].state, WordState::Zero);
    assert!(
        facts
            .entries
            .values()
            .any(|e| e.open.contains("no established route"))
    );
    assert_eq!(
        index.global_chain(&chain, flag).unwrap(),
        [WordState::Nonzero; 3]
    );
    assert!(index.global_chain(&[chain[0], chain[2]], flag).is_err());
    assert_eq!(
        index
            .global_effect(entry(&a, "clear_ready"), flag)
            .unwrap()
            .unwrap()
            .result,
        WordState::Zero
    );
    for (name, _, expected) in cases {
        let owner = entry(&a, name);
        let site = a
            .at(owner)
            .unwrap()
            .instructions()
            .filter(|i| i.instruction.direct_target() == Some(entry(&a, "sink").into()))
            .map(|i| i.rva)
            .max()
            .unwrap();
        let c = index.global_context(owner, site, flag).unwrap();
        assert_eq!(c.nonzero_on_all_paths, expected, "{name} {c:?}");
        if name.starts_with("nested_") {
            let t = c.transition.unwrap();
            if name == "nested_read" {
                assert_eq!(t.eax_from_zero, WordState::Zero);
                assert_eq!(t.eax_from_nonzero, WordState::Nonzero);
            }
            if name == "nested_clear" {
                assert_eq!(t.result, WordState::Zero);
            }
            if name == "nested_unchecked" {
                assert_eq!(t.eax_zero, WordState::Nonzero);
                assert_eq!(t.eax_nonzero, WordState::Zero);
            }
            if name == "nested_recursive" {
                assert!(c.summary_stops.iter().any(|s| s.1 == "recursion"));
            }
        }
    }
}
