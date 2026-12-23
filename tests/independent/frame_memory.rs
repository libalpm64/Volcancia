use super::*;
use volcanica::codegen::framed::{CallerIndex, compile_with_boundaries};

#[test]
fn landing_paths_must_establish_outgoing_bytes_independently() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#".text
.globl rust_eh_personality
.def rust_eh_personality; .scl 2; .type 32; .endef
.seh_proc rust_eh_personality
rust_eh_personality:
.seh_endprologue
ret
.seh_endproc
"#,
    );
    let cases = [
        (
            "agree",
            "lea 32(%rsp),%r10\nmov %r10,%r11\nmov %rax,(%r11)",
            true,
        ),
        ("partial", "mov %eax,32(%rsp)", false),
        (
            "derived",
            "mov %rsp,%r10\nadd $40,%r10\nsub $8,%r10\nmov %rax,(%r10)",
            true,
        ),
        (
            "alias_join",
            "lea 32(%rsp),%r10\ntest %ecx,%ecx\nje 1f\nlea 24(%rsp),%r10\n1: mov %rax,(%r10)",
            false,
        ),
        (
            "atomic_kill",
            "mov %rax,32(%rsp)\nlock addq $1,(%rdx)",
            false,
        ),
        (
            "atomic_rewrite",
            "lock addq $1,(%rdx)\nmov %rax,32(%rsp)",
            true,
        ),
        ("missing", "nop", false),
        ("killed", "mov %rax,32(%rsp)\nmov %rax,(%rdx)", false),
        (
            "clobbered",
            "lea 32(%rsp),%r11\nmov %ecx,%r11d\nmov %rax,(%r11)",
            false,
        ),
        (
            "barrier",
            "mov %rax,32(%rsp)\ncall rust_eh_personality",
            false,
        ),
    ];
    for (name, pad, _) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.seh_handler rust_eh_personality, @unwind, @except
call rust_eh_personality
mov %rdx,32(%rsp)
jmp join_{name}
pad_{name}:
{pad}
join_{name}:
call private_{name}
add $40,%rsp
ret
.seh_handlerdata
.byte 0xff,0xff,1,4,4,5,pad_{name}-{name},0
.text
.seh_endproc
.seh_proc private_{name}
private_{name}:
.seh_endprologue
mov 40(%rsp),%rax
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("landing.s"), asm).unwrap();
    let bytes = assembly_image(dir, "landing");
    let a = Analyzer::new(&bytes).unwrap();
    let index = CallerIndex::build(&a).unwrap();
    for (name, _, ok) in cases {
        let target = a.at(entry(&a, name)).unwrap().range.end_rva;
        let (body, contract) = index.compile_with_boundaries(target).unwrap();
        let proof = contract.unwrap();
        assert_eq!(body.is_some(), ok, "{name} {proof:?}");
        assert_eq!(
            proof.callers[0].handler_rva,
            Some(entry(&a, "rust_eh_personality"))
        );
        assert_eq!(
            proof.blocker,
            (!ok).then_some("missing outgoing bytes"),
            "{name}"
        );
    }
}

fn source() -> String {
    let mut code = String::from(".text\n");
    for (name, op) in [
        (
            "vector_frame",
            "test %rcx,%rcx\nje 1f\nmovq %rcx,%xmm6\npaddq %xmm6,%xmm6\n1: movq %xmm6,%rax\nmovaps 32(%rsp),%xmm6",
        ),
        (
            "lost_restore",
            "test %rcx,%rcx\nje 1f\nmovaps 32(%rsp),%xmm6\n1: nop",
        ),
        ("overlap_save", "mov %rcx,40(%rsp)\nmovaps 32(%rsp),%xmm6"),
        ("late_clobber", "movaps 32(%rsp),%xmm6\npxor %xmm6,%xmm6"),
        ("wrong_restore", "movaps 16(%rsp),%xmm6"),
    ] {
        writeln!(code,".globl {name}\n.seh_proc {name}\n{name}:\nsub $56,%rsp\n.seh_stackalloc 56\nmovaps %xmm6,32(%rsp)\n.seh_savexmm xmm6,32\n.seh_endprologue\n{op}\nadd $56,%rsp\nret\n.seh_endproc").unwrap();
    }
    for (name, op) in [
        (
            "fenced",
            "lock orq $0,(%rsp)\njmp 1f\n1: xor %eax,%eax\nlea 3(%rcx),%rax",
        ),
        (
            "fenced_scale",
            "lock orq $0,(%rsp)\njmp 1f\n1: mov %ecx,%eax\ncdqe\nshl $3,%rax\nimul $7,%rax,%rax\nadd $1,%rax",
        ),
        (
            "zero_shift_flags",
            "lock orq $0,(%rsp)\nshl %cl,%rax\nsetz %al",
        ),
        (
            "reads_after_scale",
            "lock orq $0,(%rsp)\nshl $2,%rax\nxor %eax,%eax\nmov (%rsp),%rax",
        ),
        (
            "reads_old",
            "lock orq $0,(%rsp)\nxor %eax,%eax\nmov (%rsp),%rax",
        ),
        ("uses_flags", "lock orq $0,(%rsp)\nsetz %al"),
        (
            "fill_stack",
            "lea 32(%rsp),%rcx\nmov $42,%edx\nmov $16,%r8d\ncall memset\nmov 40(%rsp),%rax",
        ),
        (
            "small_fill",
            "lea 32(%rsp),%rcx\nmov $42,%edx\nmov $15,%r8d\ncall memset\nmov 40(%rsp),%rax",
        ),
        (
            "unknown_fill",
            "lea 32(%rsp),%rcx\nmov $42,%edx\ncall memset\nmov 40(%rsp),%rax",
        ),
    ] {
        writeln!(code,".globl {name}\n.seh_proc {name}\n{name}:\nsub $56,%rsp\n.seh_stackalloc 56\n.seh_endprologue\n{op}\nadd $56,%rsp\nret\n.seh_endproc").unwrap();
    }
    for (name, count) in [("repeat_stack", 2), ("short_repeat", 1)] {
        writeln!(code,".globl {name}\n.seh_proc {name}\n{name}:\npush %rdi\n.seh_pushreg rdi\nsub $48,%rsp\n.seh_stackalloc 48\n.seh_endprologue\nlea 32(%rsp),%rdi\nmov %rcx,%rax\nmov ${count},%ecx\nrep stosq\nmov 40(%rsp),%rax\nadd $48,%rsp\npop %rdi\nret\n.seh_endproc").unwrap();
    }
    code
}

#[test]
fn frame_memory_and_relinked_unwind() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("orig.s"), source()).unwrap();
    link_assembly(dir, &["orig.s"], "stack.dll", Some("orig.a"));
    let bytes = fs::read(dir.join("stack.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_with_boundaries(&a, entry(&a, name), 4);
    for name in [
        "lost_restore",
        "overlap_save",
        "late_clobber",
        "wrong_restore",
        "reads_old",
        "uses_flags",
        "zero_shift_flags",
        "reads_after_scale",
        "short_repeat",
        "small_fill",
        "unknown_fill",
    ] {
        assert!(compile(name).is_err(), "{name}");
    }
    let mut generated = String::from(".text\n");
    let vector = compile("vector_frame").unwrap();
    emit("vector_frame", &vector, 0, &mut generated);
    for name in ["fenced", "fenced_scale", "repeat_stack", "fill_stack"] {
        let body = compile(name).unwrap_or_else(|e| panic!("{name}: {e:#}"));
        if name.starts_with("fenced") {
            assert!(
                body.stack_accesses
                    .iter()
                    .any(|a| a.preserves_bytes && a.read && a.write)
            );
            assert!(
                body.fragment
                    .instructions
                    .iter()
                    .any(|i| i.decoded.modifier == Some("lock"))
            );
        } else {
            assert!(body.stack_writes.iter().any(|w| w.bytes == 16));
        }
        if name == "fill_stack" {
            let target = match body.calls[0].target {
                ExternalTarget::Thunk { rva, .. } => rva,
                _ => panic!("missing memory import"),
            };
            emit_with_symbols(name, &body, &[(target, "memset")], &mut generated);
        } else {
            emit(name, &body, 0, &mut generated);
        }
    }
    fs::write(dir.join("check.c"),r#"
#include <stdint.h>
typedef uint64_t U;
__declspec(dllimport) U vector_frame(U),fenced(U),fenced_scale(U),repeat_stack(U),fill_stack(U);
int main(void){
    for(U i=1;i<=65536;i++){
        U x=i*6364136223846793005ULL;
        if(fenced_scale(x)!=(U)(int32_t)x*56+1 || vector_frame(x)!=x*2 || fenced(x)!=x+3 || repeat_stack(x)!=x || fill_stack(x)!=0x2a2a2a2a2a2a2a2aULL) return 1;
    }
    return 0;
}
"#).unwrap();
    gcc(dir, &["-O2", "check.c", "orig.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    fs::rename(dir.join("stack.dll"), dir.join("orig.dll")).unwrap();
    fs::write(dir.join("new.s"), generated).unwrap();
    link_assembly(dir, &["new.s"], "stack.dll", None);
    let linked = fs::read(dir.join("stack.dll")).unwrap();
    let a = Analyzer::new(&linked).unwrap();
    let u = a
        .map()
        .lookup(entry(&a, "vector_frame"))
        .unwrap()
        .unwind
        .as_ref()
        .unwrap();
    vector.frame.check_unwind(u).unwrap();
    run(dir, &dir.join("check.exe"), &[]);
}

#[test]
fn bounded_dispatch_and_probed_callers() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\nfake_probe:\nret\n");
    let mut fixtures = Vec::new();
    for (name, section, limit, write) in [
        ("scheduled_store", ".section .rdata", 1, true),
        ("taken_switch", ".section .rdata", 1, true),
        ("early_extend", ".section .rdata", 1, true),
        ("outer_bound", ".section .rdata", 1, true),
        ("outer_clobber", ".section .rdata", 1, false),
        ("outer_too_large", ".section .rdata", 1, false),
        ("dirty_upper", ".section .rdata", 1, false),
        ("overwrite_index", ".section .rdata", 1, false),
        ("checked_switch", ".section .rdata", 1, true),
        ("writable_switch", ".data", 1, false),
        ("outside_switch", ".section .rdata", 2, false),
    ] {
        let cases = format!(
            "
cmp $LIMIT,%cl
ja 2f
lea table_{name}(%rip),%rdx
movzbl %cl,%eax
movslq (%rdx,%rax,4),%rax
add %rdx,%rax
jmp *%rax
1: movq $17,32(%rsp)
call private_{name}
2: nop
{section}
.balign 4
table_{name}: .long 1b-table_{name},2b-table_{name},private_{name}-table_{name}
.text"
        )
        .replace("LIMIT", &limit.to_string());
        let cases = match name {
            "scheduled_store" => cases.replace("add %rdx,%rax", "mov %r8,32(%rsp)\nadd %rdx,%rax"),
            "taken_switch" => cases
                .replace("cmp $1,%cl\nja 2f", "cmp $1,%rcx\njbe 4f\njmp 2f\n4:")
                .replace("movzbl %cl,%eax", "movzbl %r8b,%eax")
                .replace("%rdx,%rax,4", "%rdx,%rcx,4"),
            "outer_bound" | "outer_clobber" | "outer_too_large" => {
                let outer = if name == "outer_too_large" { 2 } else { 1 };
                let mid = if name == "outer_clobber" {
                    "mov %r8,%rax"
                } else {
                    "mov %r8,%r9"
                };
                cases
                    .replace(
                        "cmp $1,%cl",
                        &format!("cmp ${outer},%rax\nja 2f\n{mid}\ncmp $1,%cl"),
                    )
                    .replace("movzbl %cl,%eax\n", "")
            }
            "early_extend" | "dirty_upper" | "overwrite_index" => {
                let init = match name {
                    "early_extend" => "movzbl %cl,%ecx",
                    "overwrite_index" => "movzbl %cl,%ecx\nmov %r8,%rcx",
                    _ => "nop",
                };
                cases
                    .replace("cmp $1,%cl", &format!("{init}\ncmp $1,%cl"))
                    .replace("movzbl %cl,%eax\n", "")
                    .replace("%rdx,%rax,4", "%rdx,%rcx,4")
            }
            _ => cases,
        };
        fixtures.push((
            name,
            "sub $40,%rsp\n.seh_stackalloc 40".to_string(),
            cases,
            40,
            write,
        ));
    }
    for (helper, touch) in [
        ("read_probe", "test %rcx,(%rcx)"),
        ("mutated_probe", "test %rax,(%rcx)"),
    ] {
        writeln!(
            asm,
            r#"
{helper}:
push %rcx
push %rax
cmp $4096,%rax
lea 24(%rsp),%rcx
jb 2f
1: sub $4096,%rcx
{touch}
sub $4096,%rax
cmp $4096,%rax
ja 1b
2: sub %rax,%rcx
test %rcx,(%rcx)
pop %rax
pop %rcx
ret"#
        )
        .unwrap();
    }
    let limit = [
        0x48, 0x83, 0xec, 0x10, 0x4c, 0x89, 0x14, 0x24, 0x4c, 0x89, 0x5c, 0x24, 0x08, 0x4d, 0x33,
        0xdb, 0x4c, 0x8d, 0x54, 0x24, 0x18, 0x4c, 0x2b, 0xd0, 0x4d, 0x0f, 0x42, 0xd3, 0x65, 0x4c,
        0x8b, 0x1c, 0x25, 0x10, 0x00, 0x00, 0x00, 0x4d, 0x3b, 0xd3, 0x73, 0x16, 0x66, 0x41, 0x81,
        0xe2, 0x00, 0xf0, 0x4d, 0x8d, 0x9b, 0x00, 0xf0, 0xff, 0xff, 0x41, 0xc6, 0x03, 0x00, 0x4d,
        0x3b, 0xd3, 0x75, 0xf0, 0x4c, 0x8b, 0x14, 0x24, 0x4c, 0x8b, 0x5c, 0x24, 0x08, 0x48, 0x83,
        0xc4, 0x10, 0xc3,
    ];
    for (symbol, corrupt) in [("limit_probe", false), ("wrong_limit_probe", true)] {
        writeln!(asm, "{symbol}:").unwrap();
        for (n, byte) in limit.iter().enumerate() {
            writeln!(
                asm,
                ".byte {}",
                if corrupt && n == 33 { 0x18 } else { *byte }
            )
            .unwrap();
        }
    }
    for (name, helper, unwind, ok) in [
        ("limit_checked", "limit_probe", 4104, true),
        ("limit_rejected", "wrong_limit_probe", 4104, false),
        ("probed", "___chkstk_ms", 4104, true),
        ("read_probed", "read_probe", 4104, true),
        ("subpage", "read_probe", 4024, true),
        ("changed_probe", "mutated_probe", 4104, false),
        ("wrong_probe", "fake_probe", 4104, false),
        ("wrong_size", "___chkstk_ms", 4112, false),
    ] {
        let request = if name == "subpage" { 4024 } else { 4104 };
        fixtures.push((
            name,
            format!("mov ${request},%eax\ncall {helper}\nsub %rax,%rsp\n.seh_stackalloc {unwind}"),
            format!("movq $99,32(%rsp)\ncall private_{name}"),
            request,
            ok,
        ));
    }
    for (name, setup, body, release, _) in &fixtures {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{setup}\n.seh_endprologue\n{body}\nadd ${release},%rsp\nret\n.seh_endproc\n.seh_proc private_{name}\nprivate_{name}:\n.seh_endprologue\nmov 40(%rsp),%rax\nret\n.seh_endproc").unwrap();
    }
    for (name, release) in [("restart", 40), ("partial_restart", 32)] {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %ecx,%ecx
jnz 1f
movq $99,32(%rsp)
call private_{name}
add $40,%rsp
ret
1: add ${release},%rsp
jmp {name}
.seh_endproc
.seh_proc private_{name}
private_{name}:
.seh_endprologue
mov 40(%rsp),%rax
ret
.seh_endproc
"#
        )
        .unwrap();
    }
    fs::write(dir.join("callers.s"), asm).unwrap();
    let bytes = assembly_image(dir, "callers");
    let a = Analyzer::new(&bytes).unwrap();
    let index = CallerIndex::build(&a).unwrap();
    for (name, ok) in [("restart", true), ("partial_restart", false)] {
        let target = a.at(entry(&a, name)).unwrap().range.end_rva;
        let (body, contract) = index.compile_with_boundaries(target).unwrap();
        assert_eq!(body.is_some(), ok, "{name} {contract:?}");
        assert_eq!(contract.unwrap().blocker.is_none(), ok);
    }
    for (name, _, _, release, ok) in fixtures {
        let owner = entry(&a, name);
        let compiled = compile_with_boundaries(&a, owner, 4);
        assert_eq!(
            compiled.is_ok(),
            ok,
            "{name}: {:?}",
            compiled.as_ref().err()
        );
        if let Ok(body) = compiled {
            if matches!(name, "probed" | "read_probed" | "subpage" | "limit_checked") {
                assert_eq!(body.calls[0].probe_bytes, Some(release as u32));
                assert_eq!(body.calls[0].rsp_delta, 0);
                assert_eq!(body.calls[1].rsp_delta, -i64::from(release));
            } else {
                let t = &body.switches[0];
                assert_eq!(t.targets.len(), 2);
                let words = t.encode(0x2000, 0x8000).unwrap();
                for (word, dest) in words.as_chunks::<4>().0.iter().zip(&t.targets) {
                    assert_eq!(
                        i32::from_le_bytes(*word) + 0x8000,
                        0x2000 + body.fragment.blocks[dest] as i32
                    );
                }
                assert!(t.encode(0x1000, 0xfffff000).is_err());
                let mut forged = body.source.clone();
                let site = forged
                    .blocks
                    .values_mut()
                    .find_map(|b| match &mut b.exit {
                        ir::Exit::UnknownTarget { site } if !site.dispatch.is_empty() => Some(site),
                        _ => None,
                    })
                    .unwrap();
                site.dispatch[0].rva = 0;
                assert!(forged.verify().is_err());
            }
        }
        let target = a.at(owner).unwrap().range.end_rva;
        let (body, contract) = index.compile_with_boundaries(target).unwrap();
        let contract = contract.unwrap();
        assert_eq!(body.is_some(), ok, "{name} {contract:?}");
        if ok {
            assert_eq!(contract.callers.len(), 1);
            assert_eq!(contract.callers[0].caller_rva, owner);
            assert_eq!(contract.minimum_slots, 5);
        }
    }
}

#[test]
fn native_rebased_dispatch_and_stack_probe() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut source = String::from(
        r#"
.text
.globl dispatch
.seh_proc dispatch
dispatch:
.seh_endprologue
lea original_table(%rip),%rdx
cmp $2,%cl
ja 3f
movzbl %cl,%eax
movslq (%rdx,%rax,4),%rax
add %rdx,%rax
jmp *%rax
1: mov $17,%eax
ret
2: mov $42,%eax
ret
3: mov $77,%eax
ret
.seh_endproc
.section .rdata
.balign 4
original_table: .long 1b-original_table,2b-original_table,1b-original_table
.text
.globl large
.seh_proc large
large:
mov $8200,%eax
call ___chkstk_ms
sub %rax,%rsp
.seh_stackalloc 8200
.seh_endprologue
mov %ecx,4096(%rsp)
mov 4096(%rsp),%eax
add $8200,%rsp
ret
.seh_endproc
"#,
    );
    for (name, offset) in [("cold_checked", 32), ("cold_bad_save", 40)] {
        writeln!(source,".globl {name}\n.seh_proc {name}\n{name}:\n.seh_stackalloc 40\n.seh_savereg %rbx,{offset}\n.seh_endprologue\nmov 16,%eax\nud2\n.seh_endproc").unwrap();
    }
    for (name, size, body) in [
        ("cold_fault", 8, "ud2"),
        ("cold_setup", 40, "lea large(%rip),%rcx\ncall large\nud2"),
        ("cold_tiny_call", 8, "call large\nud2"),
        ("cold_edit", 40, "sub $16,%rsp\nud2"),
        ("cold_live", 40, "mov %rax,%rbx\nud2"),
    ] {
        writeln!(source,".globl {name}\n.seh_proc {name}\n{name}:\n.seh_stackalloc {size}\n.seh_endprologue\n{body}\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("input.s"), source).unwrap();
    let bytes = assembly_image(dir, "input");
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_with_boundaries(&a, entry(&a, name), 4);
    let cold = compile("cold_checked").unwrap();
    let single = compile("cold_fault").unwrap();
    assert_eq!(single.fragment.bytes, [15, 11]);
    assert_eq!(single.fragment.allocation.inherited_stack, 8);
    assert!(single.fragment.rsp_deltas.values().all(|d| *d == -8));
    let setup = compile("cold_setup").unwrap();
    assert_eq!(setup.calls[0].rsp_delta, -40);
    assert_eq!(setup.fragment.instructions.len(), 3);
    for name in ["cold_tiny_call", "cold_edit", "cold_live"] {
        assert!(compile(name).is_err(), "{name}");
    }
    assert_eq!(cold.fragment.allocation.inherited_stack, 40);
    assert!(compile("cold_bad_save").is_err());
    assert_eq!(cold.fragment.instructions[1].decoded.mnemonic, "ud2");
    let large = compile("large").unwrap();
    let ExternalTarget::Direct { rva } = large.calls[0].target else {
        panic!("missing helper")
    };
    assert_eq!(large.calls[0].probe_bytes, Some(8200));
    let mut asm = String::from(".text\n");
    emit_with_symbols("large", &large, &[(rva, "___chkstk_ms")], &mut asm);
    let dispatch = compile("dispatch").unwrap();
    let table = &dispatch.switches[0];
    assert_eq!(table.block_offsets.len(), 3);
    assert_eq!(table.block_offsets[0], table.block_offsets[2]);
    emit_with_symbols(
        "dispatch",
        &dispatch,
        &[(table.table_rva, "new_table")],
        &mut asm,
    );
    writeln!(asm, ".section .rdata\n.balign 4\nnew_table:").unwrap();
    for offset in &table.block_offsets {
        writeln!(asm, ".long dispatch+{offset}-new_table").unwrap();
    }
    fs::write(dir.join("generated.s"), asm).unwrap();
    fs::write(
        dir.join("main.c"),
        r#"
extern int large(int), dispatch(int);
int main(void) {
    for(int i=-1024;i<1024;i++) {
        unsigned char c=(unsigned char)i;
        if(dispatch(i)!=(c==1?42:c<=2?17:77))return 1;
        if(large(i)!=i)return 2;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(dir, &["main.c", "generated.s", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
}
