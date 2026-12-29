use super::*;
use volcanica::codegen::framed::{Unproved, compile_with_boundaries};

// All negative variants must fail analysis and are never executed.
const HELPERS: &str = r#"
.text
.globl no_writes
.seh_proc no_writes
no_writes:
.seh_endprologue
xor %eax,%eax
ret
.seh_endproc
.globl clear_output
.seh_proc clear_output
clear_output:
.seh_endprologue
movq $0,(%rcx)
ret
.seh_endproc
.globl relay_clear
.seh_proc relay_clear
relay_clear:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call clear_output
add $40,%rsp
ret
.seh_endproc
.globl nested_store
.seh_proc nested_store
nested_store:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call clear_output
mov 80(%rsp),%rax
movq $123,(%rax)
add $40,%rsp
ret
.seh_endproc
"#;

#[test]
fn stack_pointer_survives_only_independent_writes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let save = "lea 56(%rsp),%rax\nmov %rax,40(%rsp)";
    let load = "mov 40(%rsp),%rax\nmov %r8,(%rax)\nmov 56(%rsp),%rax";
    let call = "mov %rax,32(%rsp)\ncall nested_store\nmov 56(%rsp),%rax";
    let nested = |slot| {
        let mut code = String::from(save);
        for index in 1..=12 {
            writeln!(
                code,
                "\nlea {slot}(%rsp),%rcx\nmov ${index},%edx\ncall relay_clear"
            )
            .unwrap();
        }
        code.push_str("mov 40(%rsp),%rax\nmovq $42,(%rax)\nmov 56(%rsp),%rax");
        code
    };
    for (name, body) in [
        ("nested_ok", nested(48)),
        ("nested_overwrite", nested(40)),
        (
            "indexed",
            format!("{save}\nlea (%rcx,%rdx,8),%r10\nmov %r8,(%r10)\n{load}"),
        ),
        (
            "overlap",
            format!("{save}\nlea 40(%rsp),%r10\nmov %r8,(%r10)\n{load}"),
        ),
        (
            "mixed",
            format!(
                "{save}\nmov %rcx,%r10\ntest %rdx,%rdx\nje 1f\nlea 40(%rsp),%r10\n1: mov %r8,(%r10)\n{load}"
            ),
        ),
        (
            "reloaded",
            format!("{save}\nmov (%rcx),%r10\nmov %r8,(%r10)\n{load}"),
        ),
        (
            "volatile",
            format!("{save}\ncall no_writes\nmov %r8,(%rcx)\n{load}"),
        ),
        ("fifth", format!("lea 56(%rsp),%rax\n{call}")),
        (
            "exposed",
            format!("lea 56(%rsp),%rax\nlea 32(%rsp),%rcx\n{call}"),
        ),
        ("wrong_slot", format!("lea 48(%rsp),%rax\n{call}")),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\nsub $72,%rsp\n.seh_stackalloc 72\n.seh_endprologue\n{body}\nadd $72,%rsp\nret\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("helpers.s"), HELPERS).unwrap();
    fs::write(dir.join("orig.s"), asm).unwrap();
    link_assembly(dir, &["orig.s", "helpers.s"], "slots.dll", Some("orig.a"));
    let bytes = fs::read(dir.join("slots.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_with_boundaries(&a, entry(&a, name), 4);
    for name in [
        "overlap",
        "mixed",
        "reloaded",
        "volatile",
        "exposed",
        "wrong_slot",
        "nested_overwrite",
    ] {
        let err = compile(name).expect_err(name);
        assert!(err.downcast_ref::<Unproved>().is_some(), "{name}: {err:#}");
    }
    let mut out = String::from(".text\n");
    for name in ["indexed", "fifth", "nested_ok"] {
        let body = compile(name).unwrap_or_else(|e| panic!("{name}: {e:#}"));
        let proof = body.read_proof.as_ref().unwrap();
        assert!(proof.complete && proof.unresolved.is_empty());
        if name == "indexed" {
            assert!(!proof.disjoint_stores.is_empty())
        } else if name == "nested_ok" {
            assert!(!proof.generic_helpers.is_empty());
        } else {
            assert!(!proof.private_arguments.is_empty())
        }
        emit_with_symbols(
            name,
            &body,
            &[
                (entry(&a, "nested_store"), "nested_store"),
                (entry(&a, "relay_clear"), "relay_clear"),
            ],
            &mut out,
        );
    }
    fs::write(dir.join("new.s"), out).unwrap();
    fs::write(
        dir.join("check.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
__declspec(dllimport) U indexed(U*,U,U),fifth(U*),nested_ok(void);
int main(void) {
 for (U i=0;i<65536;i++) {
   U buf[4]={0}, k=i&3, x=(i+1)*6364136223846793005ULL;
   U other=x;
   if (indexed(buf,k,x)!=x || fifth(&other)!=123 || other!=0 || nested_ok()!=42) return 1;
   for(U j=0;j<4;j++) if(buf[j]!=(j==k?x:0))return 2;
 }
 return 0;
}
"#,
    )
    .unwrap();
    gcc(dir, &["-O2", "check.c", "orig.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    fs::rename(dir.join("slots.dll"), dir.join("original.dll")).unwrap();
    link_assembly(dir, &["new.s", "helpers.s"], "slots.dll", None);
    run(dir, &dir.join("check.exe"), &[]);
}

#[test]
fn conditional_relay_requires_all_output_bytes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".data\nstatus: .long 0\n.text\n");
    // The success path can initialize the caller slot in two pieces.
    // On error the output is untouched. The unknown CPU result must
    // neither choose a path nor retain the pre-instruction RCX.
    for (name, reload, second, check) in [
        ("both", "mov 16(%rsp),%rcx", "movl $9,4(%rcx)", "jne 1f"),
        ("partial", "mov 16(%rsp),%rcx", "movw $9,4(%rcx)", "jne 1f"),
        ("clobber", "", "movl $9,4(%rcx)", "jne 1f"),
        ("wrong_arm", "mov 16(%rsp),%rcx", "movl $9,4(%rcx)", "je 1f"),
    ] {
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
call relay_{name}
test %eax,%eax
{check}
mov 32(%rsp),%rax
1: add $40,%rsp
ret
.seh_endproc
.seh_proc relay_{name}
relay_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call output_{name}
add $40,%rsp
ret
.seh_endproc
.seh_proc output_{name}
output_{name}:
push %rbx
.seh_pushreg %rbx
.seh_endprologue
mov %rcx,16(%rsp)
xor %eax,%eax
cpuid
test %eax,%eax
je 2f
movl $1,status(%rip)
{reload}
movl $7,(%rcx)
{second}
xor %eax,%eax
jmp 3f
2: mov $1,%eax
3: pop %rbx
ret
.seh_endproc
"#
        )
        .unwrap();
    }
    fs::write(dir.join("relay.s"), asm).unwrap();
    let image = assembly_image(dir, "relay");
    let a = Analyzer::new(&image).unwrap();
    let compile = |name| compile_with_boundaries(&a, entry(&a, name), 4);
    let good = compile("both").unwrap();
    let p = good.read_proof.as_ref().unwrap();
    assert!(p.complete && p.unresolved.is_empty() && p.missing.is_empty());
    assert_eq!(p.required.len(), 8);
    assert!(p.max_depth >= 3 && !p.outputs.is_empty() && !p.opaque_cpu_results.is_empty());
    for name in ["partial", "clobber", "wrong_arm"] {
        let err = compile(name).expect_err(name);
        assert!(err.is::<Unproved>(), "{name}: {err:#}");
    }
}

#[test]
fn declared_import_outputs_require_the_right_slot_guard_and_extent() {
    // Offline only. Some of these functions deliberately violate the ABI.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let stat = "lea 32(%rsp),%rdx\nmov __imp__stat64(%rip),%rax\ncall *%rax";
    let checked = "test %eax,%eax\njne 1f\nmovzwl 38(%rsp),%eax";
    let mut asm = String::from(".text\n");
    let variants = [
        ("good_status", format!("{stat}\n{checked}"), true),
        (
            "bad_status",
            format!("{stat}\ntest %eax,%eax\nje 1f\nmovzwl 38(%rsp),%eax"),
            false,
        ),
        ("no_guard", format!("{stat}\nmovzwl 38(%rsp),%eax"), false),
        (
            "padding",
            format!("{stat}\ntest %eax,%eax\njne 1f\nmov 48(%rsp),%eax"),
            false,
        ),
        (
            "overlap_field",
            format!("{stat}\ntest %eax,%eax\njne 1f\nmov 38(%rsp),%eax"),
            false,
        ),
        (
            "lost_status",
            format!("{stat}\nxor %eax,%eax\n{checked}"),
            false,
        ),
        (
            "lost_slot",
            format!(
                "{}\n{checked}",
                stat.replace("call *", "mov %r8,%rax\ncall *")
            ),
            false,
        ),
        (
            "saved_status",
            format!("{stat}\nmov %eax,88(%rsp)\nxor %eax,%eax\nmov 88(%rsp),%eax\n{checked}"),
            true,
        ),
        (
            "changed_status",
            format!("{stat}\nmov %eax,88(%rsp)\nmovl $0,88(%rsp)\nmov 88(%rsp),%eax\n{checked}"),
            false,
        ),
        (
            "normal_output",
            String::from("lea 32(%rsp),%rcx\ncall *__imp_GetSystemInfo(%rip)\nmov 64(%rsp),%eax"),
            true,
        ),
        (
            "short_output",
            String::from("lea 64(%rsp),%rcx\ncall *__imp_GetSystemInfo(%rip)\nmov 96(%rsp),%eax"),
            false,
        ),
    ];
    for (name, body, _) in &variants {
        writeln!(asm, ".globl {name}\n.seh_proc {name}\n{name}:\nsub $104,%rsp\n.seh_stackalloc 104\n.seh_endprologue\n{body}\n1: add $104,%rsp\nret\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("imports.s"), asm).unwrap();
    let bytes = assembly_image(dir, "imports");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, _, ok) in variants {
        let result = compile_with_boundaries(&a, entry(&a, name), 4);
        if ok {
            let f = result.unwrap_or_else(|e| panic!("{name}: {e:#}"));
            let proof = f.read_proof.unwrap();
            assert!(proof.complete && proof.unresolved.is_empty());
            assert_eq!(proof.import_outputs.len(), 1);
        } else {
            let err = result.expect_err(name);
            assert!(err.downcast_ref::<Unproved>().is_some(), "{name}: {err:#}");
        }
    }
}

#[test]
fn forwarded_output_requires_a_matching_return_case() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#"
.text
.globl bridge
.seh_proc bridge
bridge:
.seh_endprologue
mov %r8,%rdx
jmp normalize
.seh_endproc
.globl normalize
.seh_proc normalize
normalize:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call *__imp__stat64(%rip)
test %eax,%eax
sete %al
movzbl %al,%eax
add $40,%rsp
ret
.seh_endproc
"#,
    );
    let variants = [
        ("relay_ok", 32, "je", true),
        ("relay_failed", 32, "jne", false),
        ("relay_short", 56, "je", false),
        ("tail_ok", 32, "je", true),
        ("tail_short", 56, "je", false),
        ("tail_failed", 32, "jne", false),
    ];
    for (name, offset, jump, _) in variants {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $104,%rsp
.seh_stackalloc 104
.seh_endprologue
lea {offset}(%rsp),%{arg}
call {callee}
test %eax,%eax
{jump} 1f
movzwl {field}(%rsp),%eax
1: add $104,%rsp
ret
.seh_endproc"#,
            arg = if name.starts_with("tail") {
                "r8"
            } else {
                "rdx"
            },
            callee = if name.starts_with("tail") {
                "bridge"
            } else {
                "normalize"
            },
            field = offset + 6
        )
        .unwrap();
    }
    fs::write(dir.join("relay.s"), asm).unwrap();
    let bytes = assembly_image(dir, "relay");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, _, _, ok) in variants {
        let result = compile_with_boundaries(&a, entry(&a, name), 4);
        if ok {
            let f = result.unwrap_or_else(|e| panic!("{name}: {e:#}"));
            let p = f.read_proof.unwrap();
            assert!(p.complete && p.unresolved.is_empty() && !p.outputs.is_empty());
            assert_eq!(p.import_outputs.len(), 1);
        } else {
            let err = result.expect_err(name);
            assert!(err.downcast_ref::<Unproved>().is_some(), "{name}: {err:#}");
        }
    }
}

#[test]
fn opaque_suffix_does_not_hide_an_unconditional_entry_store() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("definite", "movq $0,(%rdx)", true),
        ("narrow", "movl $0,(%rdx)", false),
        (
            "conditional",
            "test %ecx,%ecx\nje 1f\nmovq $0,(%rdx)",
            false,
        ),
        ("other_arg", "movq $0,(%rcx)", false),
    ];
    for (name, store, _) in cases {
        writeln!(
            asm,
            r#"
.globl helper_{name}
.seh_proc helper_{name}
helper_{name}:
.seh_endprologue
{store}
1: rdtsc
ret
.seh_endproc
.globl caller_{name}
.seh_proc caller_{name}
caller_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea 32(%rsp),%rdx
call helper_{name}
mov 32(%rsp),%rax
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("prefix.s"), asm).unwrap();
    let bytes = assembly_image(dir, "prefix");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, _, ok) in cases {
        let result = compile_with_boundaries(&a, entry(&a, &format!("caller_{name}")), 4);
        if ok {
            let f = result.unwrap_or_else(|e| panic!("{name}: {e:#}"));
            let p = f.read_proof.unwrap();
            assert!(p.complete && p.unresolved.is_empty() && p.import_outputs.is_empty());
            assert_eq!(p.entry_writes.len(), 1);
        } else {
            let err = result.expect_err(name);
            assert!(err.downcast_ref::<Unproved>().is_some(), "{name}: {err:#}");
        }
    }
}

#[test]
fn callback_output_needs_a_bound_site_and_a_compatible_status() {
    use volcanica::codegen::framed::{CallbackContract, CallbackWhen, compile_with_callbacks};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#"
.text
.globl relay
.seh_proc relay
relay:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call *%rcx
add $40,%rsp
ret
.seh_endproc
"#,
    );
    let cases = [
        ("checked", "mov $8,%r8d", "test %eax,%eax\njne 1f", true),
        ("reverse", "mov $8,%r8d", "test %eax,%eax\nje 1f", false),
        ("unchecked", "mov $8,%r8d", "nop", false),
        ("partial", "mov $4,%r8d", "test %eax,%eax\njne 1f", false),
        ("no_count", "nop", "test %eax,%eax\njne 1f", false),
        (
            "out_of_frame",
            "mov $9,%r8d",
            "test %eax,%eax\njne 1f",
            false,
        ),
        (
            "overwritten",
            "mov $8,%r8d",
            "xor %eax,%eax\ntest %eax,%eax\njne 1f",
            false,
        ),
        ("wrong_width", "mov $8,%r8d", "test %al,%al\njne 1f", false),
        (
            "copied_status",
            "mov $8,%r8d",
            "mov %eax,%edx\nxor %eax,%eax\ntest %edx,%edx\njne 1f",
            true,
        ),
        ("negative", "mov $-1,%r8d", "test %eax,%eax\njne 1f", false),
    ];
    for (name, count, guard, _) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea 32(%rsp),%rdx
{count}
call relay
{guard}
mov 32(%rsp),%rax
1: add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("callback.s"), asm).unwrap();
    let data = assembly_image(dir, "callback");
    let a = Analyzer::new(&data).unwrap();
    let owner = entry(&a, "relay");
    let site = a
        .at(owner)
        .unwrap()
        .instructions()
        .find(|i| i.instruction.mnemonic == "call")
        .unwrap()
        .rva;
    let mut c = CallbackContract {
        owner,
        site,
        argument: 2,
        interface: "fixture.read".into(),
        bytes: None,
        length_argument: Some(3),
        when: CallbackWhen::EaxZero,
    };
    let check = |name: &str, c: &CallbackContract| {
        compile_with_callbacks(&a, entry(&a, name), 4, std::slice::from_ref(c))
    };
    for (name, _, _, ok) in cases {
        assert!(compile_with_boundaries(&a, entry(&a, name), 4).is_err());
        let r = check(name, &c);
        if ok {
            let proof = r
                .unwrap_or_else(|e| panic!("{name}: {e:#}"))
                .read_proof
                .unwrap();
            assert!(proof.complete && proof.unresolved.is_empty());
            assert!(proof.callback_outputs.contains(&(c.clone(), 8)));
        } else {
            let e = r.expect_err(name);
            assert!(e.is::<Unproved>(), "{name}: {e:#}");
        }
    }
    c.when = CallbackWhen::EaxNonzero;
    assert!(check("reverse", &c).is_ok());
    assert!(check("checked", &c).is_err());
    c.when = CallbackWhen::EaxZero;
    c.bytes = Some(8);
    assert!(check("checked", &c).is_err());
    c.length_argument = None;
    assert!(check("no_count", &c).is_ok());
    c.site += 1;
    assert!(check("checked", &c).is_err());
    c.site = site;
    c.owner -= 1;
    assert!(check("checked", &c).is_err());
}

#[test]
fn inductive_outputs_require_base_and_recursive_paths() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("both_paths", "mov %rdx,(%r8)", "mov 64(%rsp),%r8", true),
        ("partial_base", "movl $42,(%r8)", "mov 64(%rsp),%r8", false),
        ("no_base", "nop", "mov 64(%rsp),%r8", false),
        ("redirected", "movq $42,(%r8)", "lea 32(%rsp),%r8", false),
        (
            "escape",
            "lea 32(%rsp),%rax\nmov %rax,(%rdx)\nmovq $42,(%r8)",
            "mov 64(%rsp),%r8",
            false,
        ),
    ];
    for (name, base, recursive, _) in cases {
        writeln!(
            asm,
            r#"
.globl recurse_{name}
.seh_proc recurse_{name}
recurse_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov %r8,64(%rsp)
test %rcx,%rcx
je 1f
mov (%rcx),%rcx
{recursive}
call recurse_{name}
jmp 2f
1: {base}
2: add $40,%rsp
ret
.seh_endproc
.globl read_{name}
.seh_proc read_{name}
read_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea 32(%rsp),%r8
call recurse_{name}
mov 32(%rsp),%rax
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("recursive.s"), asm).unwrap();
    let data = assembly_image(dir, "recursive");
    let a = Analyzer::new(&data).unwrap();
    for (name, _, _, ok) in cases {
        let result = compile_with_boundaries(&a, entry(&a, &format!("read_{name}")), 4);
        if ok {
            let f = result.unwrap_or_else(|e| panic!("{name}: {e:#}"));
            let mut generated = String::from(".text\n");
            emit_with_symbols(
                "new_recursive",
                &f,
                &[(entry(&a, "recurse_both_paths"), "recurse_both_paths")],
                &mut generated,
            );
            fs::write(dir.join("new.s"), generated).unwrap();
            fs::write(
                dir.join("check.c"),
                r#"
#include <stdint.h>
typedef struct Node { struct Node *next; } Node;
extern uint64_t read_both_paths(Node*,uint64_t), new_recursive(Node*,uint64_t);
int main(void) {
    Node nodes[64], *p=0;
    for(int depth=0;depth<=64;depth++){
        for(uint64_t i=0;i<256;i++){
            uint64_t x=(i+256u*depth)*6364136223846793005ULL;
            if(read_both_paths(p,x)!=x || new_recursive(p,x)!=x) return 1;
        }
        if(depth<64){nodes[depth].next=p;p=&nodes[depth];}
    }
    return 0;
}
"#,
            )
            .unwrap();
            gcc(
                dir,
                &["-O2", "recursive.s", "new.s", "check.c", "-o", "check.exe"],
            );
            run(dir, &dir.join("check.exe"), &[]);
            let p = f.read_proof.unwrap();
            assert!(
                p.recursive_outputs
                    .contains(&(entry(&a, &format!("recurse_{name}")), 3))
            );
        } else {
            assert!(result.expect_err(name).is::<Unproved>(), "{name}");
        }
    }
}

#[test]
fn sixth_argument_needs_a_nonnull_binding_and_disjoint_leaf() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("apart", "movl $1,72(%rcx)", "lea 48(%rsp),%rax", true),
        ("alias", "movl $1,(%rcx)", "lea 48(%rsp),%rax", false),
        ("unknown", "movl $1,72(%rcx)", "mov %rdx,%rax", false),
        ("overlap", "movl $1,72(%rcx)", "lea 49(%rsp),%rax", false),
    ];
    for (name, side, bind, _) in cases {
        writeln!(
            asm,
            r#"
.globl side_{name}
.seh_proc side_{name}
side_{name}:
.seh_endprologue
{side}
ret
.seh_endproc
.globl via_{name}
.seh_proc via_{name}
via_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
cmpq $0,88(%rsp)
je 1f
call side_{name}
mov 88(%rsp),%rax
movl $27,(%rax)
1: add $40,%rsp
ret
.seh_endproc
.globl test_{name}
.seh_proc test_{name}
test_{name}:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
{bind}
mov %rax,40(%rsp)
call via_{name}
mov 48(%rsp),%eax
add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("six.s"), asm).unwrap();
    let bytes = assembly_image(dir, "six");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, _, _, ok) in cases {
        let result = compile_with_boundaries(&a, entry(&a, &format!("test_{name}")), 4);
        if ok {
            let f = result.unwrap_or_else(|e| panic!("{name}: {e:#}"));
            let mut generated = String::from(".text\n");
            emit_with_symbols(
                "new_six",
                &f,
                &[(entry(&a, "via_apart"), "via_apart")],
                &mut generated,
            );
            fs::write(dir.join("new.s"), generated).unwrap();
            fs::write(
                dir.join("check.c"),
                r#"
#include <stdint.h>
extern int test_apart(uint32_t*), new_six(uint32_t*);
int main(void) {
    for(uint32_t i=0;i<4096;i++){
        uint32_t a[20],b[20];
        for(unsigned j=0;j<20;j++) a[j]=b[j]=i+j;
        if(test_apart(a)!=27 || new_six(b)!=27) return 1;
        for(unsigned j=0;j<20;j++) if(a[j]!=b[j] || b[j]!=(j==18?1:i+j)) return 2;
    }
    return 0;
}
"#,
            )
            .unwrap();
            gcc(
                dir,
                &["-O2", "six.s", "new.s", "check.c", "-o", "check.exe"],
            );
            run(dir, &dir.join("check.exe"), &[]);
            let p = f.read_proof.unwrap();
            assert!(p.nonnull_stack_arguments.iter().any(|&(_, n)| n == 6));
            assert!(p.preserved_slots.iter().any(|&(_, at)| at == 48));
        } else {
            assert!(result.expect_err(name).is::<Unproved>(), "{name}");
        }
    }
}

#[test]
fn private_tail_home_needs_a_restored_wrapper_and_matching_call_on_every_path() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let cases = [
        ("exact", 48, "", 72, ""),
        ("wrong_restore", 56, "", 72, ""),
        ("skipped", 48, "test %ecx,%ecx\nje 1f", 72, ""),
        ("neighbor", 48, "", 68, ""),
        ("clobber", 48, "", 72, "mov $0,%r8d"),
        ("mismatch", 48, "", 64, ""),
    ];
    let mut asm = String::from(
        r#"
.text
.seh_proc produce
produce:
.seh_endprologue
xor %eax,%eax
ret
.seh_endproc
"#,
    );
    for (name, restore, branch, slot, kill) in cases {
        writeln!(
            asm,
            r#"
.seh_proc wrapper_{name}
wrapper_{name}:
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
mov %rdx,%rbx
mov %rcx,%rdi
call produce
mov %rax,%r8
mov %rbx,%rdx
mov %rdi,%rcx
mov {restore}(%rsp),%rbx
add $32,%rsp
pop %rdi
.byte 0xe9
.long target_{name} - . - 4
.seh_endproc
.globl marker_{name}
marker_{name}:
ret
.seh_proc target_{name}
target_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{branch}
lea {slot}(%rsp),%r8
{kill}
call produce
1: mov 72(%rsp),%eax
test %eax,%eax
je 2f
int $0x29
2: add $40,%rsp
ret
.seh_endproc
"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("wrapper.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "wrapper");
    let a = Analyzer::new(&bytes).unwrap();
    let c = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let pc = entry(&a, &format!("marker_{name}")) + 1;
        let mut trace = vec![];
        let result = c.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        if name != "exact" {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let Ok(CompiledRange::Fixed(body)) = result else {
            panic!("{name} {trace:?} {:?}",result.err())
        };
        assert!(
            body.paired_reads
                .iter()
                .any(|r| r.entry_offset == 32 && r.bytes == 4 && r.read && !r.write)
        );
        assert!(body.input_contract.is_none() && body.stack_writes.is_empty());
        body.ssa.verify().unwrap();
    }
}

#[test]
fn private_home_output_requires_a_matching_object_on_all_paths() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let variants = [
        ("known", "", "QueryPerformanceCounter", 56, ""),
        ("wrong", "", "GetCurrentProcessId", 56, ""),
        ("neighbor", "", "QueryPerformanceCounter", 64, ""),
        ("partial", "", "QueryPerformanceCounter", 60, ""),
        (
            "clobber",
            "",
            "QueryPerformanceCounter",
            56,
            "xor %ecx,%ecx",
        ),
        (
            "bypass",
            "test %edx,%edx\njz 1f",
            "QueryPerformanceCounter",
            56,
            "",
        ),
    ];
    for (name, branch, import, offset, setup) in variants {
        writeln!(
            asm,
            r#"
.globl marker_{name}
marker_{name}:
ret
.seh_proc private_{name}
private_{name}:
pushq %rbp
.seh_pushreg %rbp
movq %rsp,%rbp
subq $32,%rsp
.seh_stackalloc 32
.seh_endprologue
andq $0,16(%rbp)
leaq 16(%rbp),%rcx
call *__imp_GetSystemTimeAsFileTime(%rip)
{branch}
leaq 24(%rbp),%rcx
{setup}
call *__imp_{import}(%rip)
1: movq {offset}(%rsp),%rax
addq $32,%rsp
popq %rbp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("home.s"), asm).unwrap();
    let image = assembly_image(dir.path(), "home");
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, ..) in variants {
        let pc = entry(&a, &format!("marker_{name}")) + 1;
        assert_eq!(a.map().lookup(pc).unwrap().range.begin_rva, pc);
        let mut trace = Vec::new();
        let result =
            compiler.compile_traced(pc, |stage, err| trace.push((stage, format!("{err:#}"))));
        if name == "known" {
            let Ok(CompiledRange::Fixed(body)) = result else {
                panic!("{trace:?}")
            };
            assert!(
                body.paired_reads
                    .iter()
                    .any(|r| r.entry_offset == 16 && r.bytes == 8)
            );
            assert!(body.stack_writes.is_empty());
        } else {
            assert!(result.is_err(), "{name}: {trace:?}");
        }
    }
}

#[test]
fn unused_aligned_rbp_requires_a_closed_rsp_frame() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        (
            "scan_byte",
            "vxorps %ymm2,%ymm2,%ymm2\nvpcmpeqb (%rcx),%ymm2,%ymm1\nvpmovmskb %ymm1,%eax\nvzeroupper",
            true,
        ),
        (
            "scan_word",
            "vpxor %ymm2,%ymm2,%ymm2\n1: vpcmpeqw (%rcx,%rdx,2),%ymm2,%ymm1\nvpmovmskb %ymm1,%eax\nadd $16,%rdx\ntest %eax,%eax\nje 1b\nbsf %eax,%eax\nshr $1,%eax\nvzeroupper",
            true,
        ),
        (
            "legacy_load",
            "pxor %xmm2,%xmm2\nmovdqa (%rcx),%xmm1\npcmpeqw %xmm2,%xmm1\npmovmskb %xmm1,%eax",
            true,
        ),
        (
            "two_exits",
            "je 1f\nmov $1,%eax\nadd $32,%rsp\npop %rbp\nret\n1: xor %eax,%eax",
            true,
        ),
        ("active_frame", "xor %eax,%eax", false),
        ("active_body", "xor %eax,%eax", false),
        ("wrong_save", "xor %eax,%eax", false),
        ("wrong_size", "xor %eax,%eax", false),
        ("wrong_offset", "xor %eax,%eax", false),
        ("wrong_mask", "xor %eax,%eax", false),
        ("wrong_lea", "xor %eax,%eax", false),
        ("wrong_pop", "xor %eax,%eax", false),
        ("wrong_release", "xor %eax,%eax", false),
        ("rbp_escape", "mov %rbp,%rax", false),
        ("rbp_partial", "movzbl %bpl,%eax", false),
        ("rbp_address", "movdqa (%rbp),%xmm1", false),
        ("rbp_index", "vpcmpeqb (%rcx,%rbp),%ymm2,%ymm1", false),
        ("rsp_address", "mov (%rsp),%eax", false),
        (
            "one_bad_path",
            "test %ecx,%ecx\nje 1f\nmov %rbp,%rax\n1: nop",
            false,
        ),
        ("bad_backedge", "test %ecx,%ecx\nje 2b", false),
        (
            "one_bad_exit",
            "test %ecx,%ecx\nje 1f\nadd $32,%rsp\npop %rbx\nret\n1: nop",
            false,
        ),
        ("calls_out", "call scan_byte", false),
    ];
    for (name, body, _) in cases {
        // REX PUSH RBP. The last recorded unwind operation ends at +6,
        // but SizeOfProlog also includes the nine bytes of LEA and AND.
        let saved = if name == "wrong_save" { "rbx" } else { "rbp" };
        let allocated = if name == "wrong_size" { 48 } else { 32 };
        let align = match name {
            "active_frame" => ".seh_setframe %rbp,32\nand $-32,%rbp\n.seh_endprologue",
            "active_body" => ".seh_setframe %rbp,32\n.seh_endprologue\nand $-32,%rbp",
            "wrong_mask" => "and $-16,%rbp\n.seh_endprologue",
            _ => "and $-32,%rbp\n.seh_endprologue",
        };
        let pop = if name == "wrong_pop" { "rbx" } else { "rbp" };
        let release = if name == "wrong_release" { 24 } else { 32 };
        let bias = if name == "wrong_lea" { 40 } else { 32 };
        let mut prefix =
            format!("sub $32,%rsp\n.seh_stackalloc {allocated}\n2: lea {bias}(%rsp),%rbp");
        if name == "wrong_offset" {
            prefix = "sub $32,%rsp\n2: lea 32(%rsp),%rbp\n.seh_stackalloc 32".into();
        }
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
.byte 0x40,0x55
.seh_pushreg %{saved}
{prefix}
{align}
{body}
add ${release},%rsp
pop %{pop}
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("unused.s"), asm).unwrap();
    let bytes = assembly_image(dir, "unused");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, accepted) in cases {
        let at = entry(&a, name);
        let owner = a.map().lookup(at).unwrap();
        let unwind = owner.unwind.as_ref().unwrap();
        assert_eq!(
            unwind.frame_register,
            matches!(name, "active_frame" | "active_body").then_some(5)
        );
        let mut trace = Vec::new();
        let result = compiler.compile_traced(at, |stage, e| trace.push((stage, format!("{e:#}"))));
        if !accepted {
            assert!(result.is_err(), "{name}");
            continue;
        }
        assert_eq!(
            (unwind.version, unwind.prologue_size, unwind.stack_bytes),
            (1, 15, 40)
        );
        assert_eq!(unwind.codes.len(), 2);
        assert_eq!(
            [unwind.codes[0].end_offset, unwind.codes[1].end_offset],
            [6, 2]
        );
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name}: {e:#} {trace:?}"))
        else {
            panic!("expected fixed slots for {name}")
        };
        assert_eq!(body.frame.frame_pointer, None);
        assert_eq!(body.frame.saved, [5]);
        assert_eq!(body.frame.allocation, 32);
        body.ssa.verify().unwrap();
        let access = match name {
            "legacy_load" => Some((16, ir::RangeTag::VectorStart)),
            "scan_byte" | "scan_word" => Some((1, ir::RangeTag::Vector256Start)),
            _ => None,
        };
        if let Some((alignment, range)) = access {
            let expected = ir::MemoryEffect::Read { alignment, range };
            assert!(
                body.ssa
                    .blocks
                    .values()
                    .any(|b| b.ordered_effects().any(|(_, _, effect)| effect == expected)),
                "{name}"
            );
        }
        let mut fragment = body.fragment;
        assert_eq!(fragment.runtime.unwrap().unwind_rva, owner.range.unwind_rva);
        assert_eq!(
            &fragment.bytes[..15],
            &[
                0x40, 0x55, 0x48, 0x83, 0xec, 0x20, 0x48, 0x8d, 0x6c, 0x24, 0x20, 0x48, 0x83, 0xe5,
                0xe0
            ]
        );
        compiler.verify_relocation_slots(at, &fragment).unwrap();
        fragment.bytes[14] = 0xf0;
        assert!(compiler.verify_relocation_slots(at, &fragment).is_err());
    }
}
