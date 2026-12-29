use super::*;
use volcanica::codegen::framed::{CallerIndex, compile_with_boundaries};

#[test]
fn pointer_spills_follow_reaching_paths_through_opaque_calls() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("split_home", "jmp 2f", 64, true),
        ("join_home", "jmp 1f", 64, false),
        ("partial_home", "jmp 1f", 68, false),
        ("different_home", "jmp 1f", 72, true),
        ("backedge_home", "jmp 0b", 64, false),
    ];
    for (name, edge, load, _) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
mov %rbx,32(%rsp)
sub $56,%rsp
.seh_stackalloc 56
.seh_savereg %rbx,88
.seh_endprologue
mov %edx,{load}(%rsp)
0:
test %ecx,%ecx
jne 1f
lea 40(%rsp),%rax
mov %rax,64(%rsp)
lea 64(%rsp),%rcx
call *%r9
xor %eax,%eax
{edge}
1:
mov {load}(%rsp),%eax
2:
mov 88(%rsp),%rbx
add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("spill_path.s"), asm).unwrap();
    let bytes = assembly_image(dir, "spill_path");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, ok) in cases {
        let pc = entry(&a, name);
        let mut trace = Vec::new();
        let result = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
        assert_eq!(result.is_ok(), ok, "{name} {trace:?}");
        if ok {
            let CompiledRange::Fixed(body) = result.unwrap() else {
                panic!("{name} {trace:?}")
            };
            assert!(body.paired_call_reads.iter().any(|r| r.opaque_barrier));
            compiler
                .verify_relocation_slots(pc, &body.fragment)
                .unwrap();
        }
    }
}

#[test]
fn rsp_spill_requires_no_reload_after_possible_external_alias() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("unread_slot", "", true),
        ("overlap", "mov 36(%rsp),%eax", false),
        ("reload", "mov 32(%rsp),%rax", false),
    ];
    for (name, reload, _) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
mov %rbx,32(%rsp)
sub $56,%rsp
.seh_stackalloc 56
.seh_savereg %rbx,88
.seh_endprologue
lea 40(%rsp),%rax
mov %rax,32(%rsp)
mov %edx,(%rcx)
lea 32(%rsp),%rcx
call *%r9
{reload}
mov 88(%rsp),%rbx
add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("aliased.s"), asm).unwrap();
    let bytes = assembly_image(dir, "aliased");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, ok) in cases {
        let pc = entry(&a, name);
        let mut trace = Vec::new();
        let result = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
        assert_eq!(result.is_ok(), ok, "{name} {trace:?}");
        if ok {
            let CompiledRange::Fixed(body) = result.unwrap() else {
                panic!("{name} {trace:?}")
            };
            assert!(body.paired_call_reads.iter().any(|r| r.opaque_barrier));
            compiler
                .verify_relocation_slots(pc, &body.fragment)
                .unwrap();
        }
    }
}

#[test]
fn anchored_aligned_calls_pair_exact_scratch_and_preserve_saved_slots() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\ncallback:\nret\n");
    let cases = [
        (
            "indirect",
            "and $-32,%rsp",
            "movaps %xmm0,48(%rsp)",
            96,
            "call *%rax",
            "",
            true,
        ),
        (
            "direct",
            "and $-64,%rsp",
            "movaps %xmm0,48(%rsp)",
            96,
            "call callback",
            "",
            true,
        ),
        (
            "bad_mask",
            "and $-48,%rsp",
            "movaps %xmm0,48(%rsp)",
            96,
            "call *%rax",
            "",
            false,
        ),
        (
            "short_arg",
            "and $-32,%rsp",
            "movq %rax,48(%rsp)",
            96,
            "call *%rax",
            "",
            false,
        ),
        (
            "missing_arm",
            "and $-32,%rsp",
            "test %ecx,%ecx\nje 1f\nmovaps %xmm0,48(%rsp)\n1:",
            96,
            "call *%rax",
            "",
            false,
        ),
        (
            "outside",
            "and $-32,%rsp",
            "movaps %xmm0,48(%rsp)",
            128,
            "call *%rax",
            "",
            false,
        ),
        (
            "shadow",
            "and $-32,%rsp",
            "movaps %xmm0,48(%rsp)",
            16,
            "call *%rax",
            "",
            false,
        ),
        (
            "stolen_target",
            "and $-32,%rsp",
            "movaps %xmm0,48(%rsp)",
            96,
            "call *%rcx",
            "",
            false,
        ),
        (
            "leak",
            "and $-32,%rsp",
            "movaps %xmm0,48(%rsp)",
            96,
            "mov %rcx,(%rdx)\ncall *%rax",
            "",
            false,
        ),
        (
            "corrupt",
            "and $-32,%rsp",
            "movaps %xmm0,48(%rsp)",
            96,
            "call *%rax",
            "movaps %xmm0,128(%rsp)",
            false,
        ),
        (
            "lost_anchor",
            "and $-32,%rsp",
            "movaps %xmm0,48(%rsp)",
            96,
            "call *%rax",
            "xor %ebp,%ebp",
            false,
        ),
    ];
    for (name, mask, init, off, call, after, _) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
push %rbp
.seh_pushreg %rbp
sub $144,%rsp
.seh_stackalloc 144
lea 128(%rsp),%rbp
.seh_setframe %rbp,128
movaps %xmm6,(%rbp)
.seh_savexmm xmm6,128
.seh_endprologue
{mask}
mov %rdx,%rax
{init}
movaps %xmm0,64(%rsp)
movaps %xmm0,80(%rsp)
lea 48(%rsp),%rcx
mov %rcx,32(%rsp)
lea {off}(%rsp),%rcx
lea 64(%rsp),%r8
lea 80(%rsp),%r9
{call}
movaps 96(%rsp),%xmm0
{after}
movaps (%rbp),%xmm6
lea 16(%rbp),%rsp
pop %rbp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("dynamic.s"), asm).unwrap();
    let bytes = assembly_image(dir, "dynamic");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, .., ok) in cases {
        let pc = entry(&a, name);
        let mut trace = Vec::new();
        let result = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{name}");
            continue;
        }
        let CompiledRange::Fixed(mut body) =
            result.unwrap_or_else(|e| panic!("{name}: {e:#} {trace:?}"))
        else {
            panic!("expected conditional slots")
        };
        let proof = body.aligned_contract.unwrap();
        assert_eq!(proof.private_end, 128);
        assert_eq!(proof.alignment, if name == "direct" { 64 } else { 32 });
        assert_eq!(
            proof.paired_reads.values().copied().collect::<Vec<_>>(),
            [(96, 16)]
        );
        assert!(matches!(body.paired_call_reads.as_slice(),[call] if call.opaque_barrier));
        assert!(body.stack_writes.is_empty());
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
        let load = *proof.paired_reads.keys().next().unwrap();
        body.fragment.bytes[(load - pc) as usize] ^= 1;
        assert!(
            compiler
                .verify_relocation_slots(pc, &body.fragment)
                .is_err()
        );
    }
}

#[test]
fn cached_initializer_callbacks_remain_conditional_and_require_exact_stores() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".data\n.p2align 3\ncache:\n.quad 0\n.text\n");
    let cases = [
        ("exact", "%rax", "jmp *%rax", "", "mov %rax,8(%rcx)", ""),
        (
            "other_jump",
            "%rax",
            "jmp *%r11",
            "",
            "mov %rax,8(%rcx)",
            "",
        ),
        (
            "other_cache",
            "%rdx",
            "jmp *%rax",
            "",
            "mov %rax,8(%rcx)",
            "",
        ),
        (
            "interior",
            "%rax",
            "jmp *%rax",
            "+1",
            "mov %rax,8(%rcx)",
            "",
        ),
        (
            "redefined",
            "%rax",
            "jmp *%rax",
            "",
            "xor %eax,%eax\nmov %rax,8(%rcx)",
            "",
        ),
        ("partial", "%rax", "jmp *%rax", "", "mov %eax,8(%rcx)", ""),
        (
            "overlap",
            "%rax",
            "jmp *%rax",
            "",
            "mov %rax,8(%rcx)\nmov %rax,12(%rcx)",
            "",
        ),
        (
            "branch",
            "%rax",
            "jmp *%rax",
            "",
            "mov %rax,8(%rcx)",
            "jmp 1f\n1:",
        ),
    ];
    for (name, cache, jump, offset, store, after) in cases {
        writeln!(
            asm,
            r#".globl dispatch_{name}
.seh_proc dispatch_{name}
dispatch_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea init_{name}(%rip),%rax
mov {cache},cache(%rip)
add $40,%rsp
{jump}
.seh_endproc
.seh_proc callback_{name}
callback_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
init_{name}:
lea callback_{name}{offset}(%rip),%rax
{store}
{after}
ret
.p2align 4"#
        )
        .unwrap();
    }
    fs::write(dir.join("callbacks.s"), asm).unwrap();
    let bytes = assembly_image(dir, "callbacks");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let dispatch = entry(&a, &format!("dispatch_{name}"));
        let at = a.map().lookup(dispatch).unwrap().range.end_rva;
        assert_eq!(a.map().lookup(at).unwrap().range.begin_rva, at);
        assert!(!a.is_indirect_entry(at));
        let mut trace = Vec::new();
        let result = compiler.compile_traced(at, |stage, e| trace.push((stage, format!("{e:#}"))));
        if name != "exact" {
            assert!(result.is_err(), "{name}");
            continue;
        }
        let CompiledRange::Fixed(body) = result.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
        else {
            panic!("expected conditional ABI result");
        };
        let contract = body.input_contract.unwrap();
        assert!(contract.callers.is_empty() && contract.tail_callers.is_empty());
        assert_eq!(contract.minimum_slots, 5);
        assert!(
            matches!(body.paired_reads.as_slice(), [op] if op.entry_offset==40 && op.bytes==8 && op.read && !op.write)
        );
    }
}

#[test]
fn private_vector_spills_and_image_broadcasts_keep_exact_bounds() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".section .rdata\n.p2align 2\nscalar:\n.long 0x3f800000\n.text\n");
    let cases = [
        (
            "local_spill",
            "vmovups %ymm6,(%rsp)\nvmulps (%rsp),%ymm6,%ymm0",
        ),
        ("save_overlap", "vmovups %ymm6,1(%rsp)"),
        ("below_frame", "vmovups %ymm6,-1(%rsp)"),
        ("image_store", "vmovups %ymm6,scalar(%rip)"),
        ("index_spill", "vmovups %ymm6,(%rsp,%rcx,1)"),
        ("unknown_base", "lea 32(%rsp),%rax\nvmovups %ymm6,(%rax)"),
    ];
    for (name, body) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
sub $56,%rsp
.seh_stackalloc 56
vmovaps %xmm6,32(%rsp)
.seh_savexmm xmm6,32
.seh_endprologue
vbroadcastss scalar(%rip),%ymm6
{body}
vmovaps 32(%rsp),%xmm6
vtestps %ymm0,%ymm6
vmovmskps %ymm0,%eax
vzeroupper
add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("spill.s"), asm).unwrap();
    let bytes = assembly_image(dir, "spill");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _) in cases {
        let at = entry(&a, name);
        let mut trace = Vec::new();
        let result = compiler.compile_traced(at, |stage, e| trace.push((stage, format!("{e:#}"))));
        if name != "local_spill" {
            assert!(result.is_err(), "{name}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name}: {e:#} {trace:?}"))
        else {
            panic!("expected fixed image-relative vector code");
        };
        body.ssa.verify().unwrap();
        compiler
            .verify_relocation_slots(at, &body.fragment)
            .unwrap();
    }
}

#[test]
fn wide_writes_require_low_xmm_restoration_on_every_exit() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("preserved", 32, "vmovaps 32(%rsp),%xmm6"),
        (
            "ordinary_rbp",
            32,
            "mov %rdx,%rbp\nvmovups (%rbp,%rcx),%zmm6\nvmovaps 32(%rsp),%xmm6",
        ),
        (
            "aliased_rbp",
            32,
            "lea 32(%rsp),%rbp\nvmovups %zmm6,(%rbp)\nvmovaps 32(%rsp),%xmm6",
        ),
        ("mismatch", 16, "vmovaps 32(%rsp),%xmm6"),
        ("wrong_slot", 32, "vmovaps 16(%rsp),%xmm6"),
        (
            "late_zmm",
            32,
            "vmovaps 32(%rsp),%xmm6\nvxorps %zmm6,%zmm6,%zmm6",
        ),
        (
            "late_ymm",
            32,
            "vmovaps 32(%rsp),%xmm6\nvxorps %ymm6,%ymm6,%ymm6",
        ),
        (
            "lost_path",
            32,
            "test %ecx,%ecx\nje 1f\nvmovaps 32(%rsp),%xmm6\n1: nop",
        ),
    ];
    for (name, offset, restore) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
push %rbp
.seh_pushreg %rbp
sub $48,%rsp
.seh_stackalloc 48
vmovaps %xmm6,32(%rsp)
.seh_savexmm xmm6,{offset}
.seh_endprologue
vbroadcastss (%rdx),%zmm6
vfmadd231ps %zmm6,%zmm0,%zmm1
{restore}
add $48,%rsp
pop %rbp
vzeroupper
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("wide.s"), asm).unwrap();
    link_assembly(dir, &["wide.s"], "wide.dll", None);
    let bytes = fs::read(dir.join("wide.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let pc = entry(&a, name);
        let mut trace = Vec::new();
        let result =
            compiler.compile_traced(pc, |stage, err| trace.push((stage, format!("{err:#}"))));
        if !matches!(name, "preserved" | "ordinary_rbp") {
            assert!(result.is_err(), "{name}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|err| panic!("{name}: {err:#} {trace:?}"))
        else {
            panic!("expected fixed SIMD slots");
        };
        body.ssa.verify().unwrap();
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
    }
}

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
fn nested_probe_preserves_argument_origins_through_verified_setup() {
    use volcanica::codegen::framed::RangeCompiler;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#".text
.macro probe name,field
\name:
.byte 0x48,0x83,0xec,0x10,0x4c,0x89,0x14,0x24,0x4c,0x89,0x5c,0x24
.byte 0x08,0x4d,0x33,0xdb,0x4c,0x8d,0x54,0x24,0x18,0x4c,0x2b,0xd0
.byte 0x4d,0x0f,0x42,0xd3,0x65,0x4c,0x8b,0x1c,0x25,\field,0x00,0x00
.byte 0x00,0x4d,0x3b,0xd3,0xf2,0x73,0x17,0x66,0x41,0x81,0xe2,0x00
.byte 0xf0,0x4d,0x8d,0x9b,0x00,0xf0,0xff,0xff,0x41,0xc6,0x03,0x00
.byte 0x4d,0x3b,0xd3,0xf2,0x75,0xef,0x4c,0x8b,0x14,0x24,0x4c,0x8b
.byte 0x5c,0x24,0x08,0x48,0x83,0xc4,0x10,0xf2,0xc3
.endm
probe checked,0x10
probe changed,0x18
"#,
    );
    let cases = [
        ("direct_arg", false, 40, "", 0, true),
        ("home_arg", true, 40, "", 0, true),
        ("changed_helper", false, 40, "", 0, false),
        ("wrong_allocation", false, 48, "", 0, false),
        ("loop_probe", false, 40, "test %edx,%edx\njnz 1b", 0, false),
        ("partial_reload", true, 40, "mov 49(%rsp),%eax", 0, false),
        ("past_arg", true, 40, "", 8, false),
    ];
    for (name, home, allocation, edge, offset, _) in cases {
        let helper = if name == "changed_helper" {
            "changed"
        } else {
            "checked"
        };
        let save = if home { "mov %rcx,8(%rsp)" } else { "" };
        let load = if home { "mov 48(%rsp),%rcx" } else { "" };
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
mov %rbx,8(%rsp)
mov $56,%eax
call checked
sub %rax,%rsp
.seh_stackalloc 56
.seh_savereg %rbx,64
.seh_endprologue
movq $42,48(%rsp)
lea 48(%rsp),%rcx
call inner_{name}
mov 64(%rsp),%rbx
add $56,%rsp
ret
.seh_endproc
.seh_proc inner_{name}
inner_{name}:
1:
{save}
mov $40,%eax
call {helper}
sub %rax,%rsp
.seh_stackalloc {allocation}
.seh_endprologue
{edge}
{load}
mov {offset}(%rcx),%rax
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("nested_probe.s"), asm).unwrap();
    let bytes = assembly_image(dir, "nested_probe");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, _, _, ok) in cases {
        let mut trace = vec![];
        let result =
            compiler.compile_traced(entry(&a, name), |s, e| trace.push((s, format!("{e:#}"))));
        assert_eq!(result.is_ok(), ok, "{name} {trace:?}");
    }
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

#[test]
fn probed_callback_requires_exact_address_and_read_only_inputs() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("fifth", "", 40, "mov 80(%rsp),%rax", "", true),
        ("interior", "+1", 40, "mov 80(%rsp),%rax", "", false),
        ("bad_size", "", 48, "mov 80(%rsp),%rax", "", false),
        (
            "write",
            "",
            40,
            "mov 80(%rsp),%rax\nmov %rax,80(%rsp)",
            "",
            false,
        ),
        (
            "reenter",
            "",
            40,
            "mov 80(%rsp),%rax",
            "test %edx,%edx\njnz 1b",
            false,
        ),
        ("missing", "", 40, "mov 80(%rsp),%rax", "", false),
    ];
    for (name, offset, allocation, body, edge, _) in cases {
        let target = if name == "missing" {
            "xor %eax,%eax".to_string()
        } else {
            format!("lea target_{name}{offset}(%rip),%rax")
        };
        writeln!(
            asm,
            r#"
.globl take_{name}
.seh_proc take_{name}
take_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{target}
add $40,%rsp
ret
.seh_endproc
.seh_proc target_{name}
target_{name}:
mov $40,%eax
call ___chkstk_ms
1:
sub %rax,%rsp
.seh_stackalloc {allocation}
.seh_endprologue
{body}
{edge}
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("probed_callbacks.s"), asm).unwrap();
    let image = assembly_image(dir, "probed_callbacks");
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, _, _, ok) in cases {
        let take = entry(&a, &format!("take_{name}"));
        let at = a.map().lookup(take).unwrap().range.end_rva;
        assert_eq!(a.map().lookup(at).unwrap().range.begin_rva, at);
        let mut trace = vec![];
        let result = compiler.compile_traced(at, |s, e| trace.push((s, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name}: {e:#} {trace:?}"))
        else {
            panic!("expected a conditional fixed frame");
        };
        let contract = body.input_contract.unwrap();
        assert_eq!(contract.minimum_slots, 5);
        assert!(contract.callers.is_empty() && contract.tail_callers.is_empty());
        assert!(
            matches!(body.paired_reads.as_slice(), [op] if op.entry_offset == 40 && op.bytes == 8 && op.read && !op.write)
        );
    }
}

#[test]
fn callback_counter_requires_a_higher_slot_on_every_path() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        (
            "countdown",
            "mov 96(%rsp),%eax",
            "addl $-1,88(%rsp)",
            "jne",
            true,
        ),
        (
            "lower",
            "mov 80(%rsp),%eax",
            "addl $-1,88(%rsp)",
            "jne",
            false,
        ),
        (
            "bypass",
            "test %ecx,%ecx\njz 1f\nmov 96(%rsp),%eax",
            "addl $-1,88(%rsp)",
            "jne",
            false,
        ),
        (
            "increment",
            "mov 96(%rsp),%eax",
            "addl $1,88(%rsp)",
            "jne",
            false,
        ),
        (
            "partial",
            "mov 96(%rsp),%eax",
            "addw $-1,88(%rsp)",
            "jne",
            false,
        ),
        (
            "wrong_branch",
            "mov 96(%rsp),%eax",
            "addl $-1,88(%rsp)",
            "je",
            false,
        ),
    ];
    for (name, before, update, branch, _) in cases {
        writeln!(
            asm,
            r#"
.globl take_{name}
.seh_proc take_{name}
take_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea counter_{name}(%rip),%rax
add $40,%rsp
ret
.seh_endproc
.seh_proc counter_{name}
counter_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{before}
1:
inc %eax
{update}
{branch} 1b
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("countdown.s"), asm).unwrap();
    let image = assembly_image(dir, "countdown");
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, _, ok) in cases {
        let take = entry(&a, &format!("take_{name}"));
        let at = a.map().lookup(take).unwrap().range.end_rva;
        assert_eq!(a.map().lookup(at).unwrap().range.begin_rva, at);
        let mut trace = vec![];
        let result = compiler.compile_traced(at, |s, e| trace.push((s, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name}: {e:#} {trace:?}"))
        else {
            panic!("expected a conditional fixed frame");
        };
        let contract = body.input_contract.unwrap();
        assert_eq!(contract.minimum_slots, 7);
        assert!(contract.callers.is_empty() && contract.tail_callers.is_empty());
        assert!(
            body.paired_reads
                .iter()
                .any(|op| op.entry_offset == 48 && op.bytes == 4 && op.read && op.write)
        );
        assert!(
            body.paired_reads
                .iter()
                .any(|op| op.entry_offset == 56 && op.bytes == 4 && op.read && !op.write)
        );
    }
}

#[test]
fn callback_subslot_requires_a_wider_read_on_every_path() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("byte", "mov 80(%rsp),%rax", "mov %dl,80(%rsp)", true),
        ("word", "mov 80(%rsp),%eax", "mov %dx,80(%rsp)", true),
        (
            "skip",
            "test %ecx,%ecx\njz 1f\nmov 80(%rsp),%rax",
            "mov %dl,80(%rsp)",
            false,
        ),
        ("other", "mov 88(%rsp),%rax", "mov %dl,80(%rsp)", false),
        ("misaligned", "mov 80(%rsp),%rax", "mov %dl,81(%rsp)", false),
        ("rmw", "mov 80(%rsp),%rax", "add %dl,80(%rsp)", false),
    ];
    for (name, before, store, _) in cases {
        writeln!(
            asm,
            r#"
.globl take_{name}
.seh_proc take_{name}
take_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea target_{name}(%rip),%rax
add $40,%rsp
ret
.seh_endproc
.seh_proc target_{name}
target_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{before}
1:
{store}
movzbl 80(%rsp),%eax
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("subslot.s"), asm).unwrap();
    let image = assembly_image(dir, "subslot");
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, ok) in cases {
        let at = a
            .map()
            .lookup(entry(&a, &format!("take_{name}")))
            .unwrap()
            .range
            .end_rva;
        let mut trace = vec![];
        let result = compiler.compile_traced(at, |s, e| trace.push((s, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("expected fixed callback")
        };
        assert!(
            body.paired_reads
                .iter()
                .any(|r| r.entry_offset == 40 && r.bytes >= 4 && r.read && !r.write)
        );
        assert_eq!(body.input_contract.unwrap().minimum_slots, 5);
    }
}

#[test]
fn leaf_callback_requires_an_aligned_argument_field_and_exact_address() {
    check_callback_slot(40);
}

#[test]
fn stored_home_requires_exact_callback() {
    check_callback_slot(8);
}

fn check_callback_slot(offset: i32) {
    let displacement = 40 + offset;
    let fault = if offset == 8 {
        "test %ecx,%ecx\nje 2f\nint $0x29\n2:"
    } else {
        ""
    };
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let cases = [
        ("second", "8(%rdx)", "", true),
        ("third", "16(%r8)", "", true),
        ("fourth", "0(%r9)", "", true),
        ("partial", "4(%rdx)", "", false),
        ("interior", "8(%rdx)", "+1", false),
        ("saved", "8(%rbx)", "", false),
    ];
    let mut asm = String::from(".text\n");
    for (name, field, add, _) in cases {
        writeln!(
            asm,
            r#"
.globl install_{name}
.seh_proc install_{name}
install_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call init_{name}
add $40,%rsp
ret
.seh_endproc
.seh_proc method_{name}
method_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov {displacement}(%rsp),%rax
{fault}
add $40,%rsp
ret
.seh_endproc
init_{name}:
lea method_{name}{add}(%rip),%rax
mov %rax,{field}
ret
.balign 16,0xcc"#
        )
        .unwrap();
    }
    fs::write(dir.join("leafcb.s"), asm).unwrap();
    let image = assembly_image(dir, "leafcb");
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, ok) in cases {
        let at = a
            .map()
            .lookup(entry(&a, &format!("install_{name}")))
            .unwrap()
            .range
            .end_rva;
        let mut trace = vec![];
        let result = compiler.compile_traced(at, |s, e| trace.push((s, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("expected paired callback")
        };
        assert!(
            body.paired_reads
                .iter()
                .any(|r| r.entry_offset == offset && r.bytes == 8 && r.read && !r.write)
        );
        if offset == 40 {
            assert!(body.input_contract.unwrap().callers.is_empty());
        } else {
            assert!(body.input_contract.is_none());
        }
    }
}

#[test]
fn probed_spills_require_completed_allocation_before_the_paired_call() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#".text
.globl consume
.seh_proc consume
consume:
mov $40,%eax
call ___chkstk_ms
sub.s %rax,%rsp
.seh_stackalloc 40
.seh_endprologue
call *%r9
add $40,%rsp
ret
.seh_endproc
"#,
    );
    let cases = [
        ("probed_spill", 64, 80, "", true),
        ("mismatch_spill", 72, 80, "", false),
        ("return_spill", 64, 72, "", false),
        ("reenter_spill", 64, 80, "test %edx,%edx\njnz 1b", false),
    ];
    for (name, allocation, slot, edge, _) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
mov %rbx,16(%rsp)
push %rdi
.seh_pushreg %rdi
mov $64,%eax
call ___chkstk_ms
1:
sub.s %rax,%rsp
.seh_stackalloc {allocation}
.seh_savereg %rbx,88
.seh_endprologue
mov %rcx,%rdi
mov %edx,{slot}(%rsp)
lea {slot}(%rsp),%rax
mov %rax,40(%rsp)
mov %r8,32(%rsp)
call consume
{edge}
mov {slot}(%rsp),%eax
mov 88(%rsp),%rbx
mov %eax,(%rdi)
add $64,%rsp
pop %rdi
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("probe_spill.s"), asm).unwrap();
    let image = assembly_image(dir, "probe_spill");
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, _, ok) in cases {
        let pc = entry(&a, name);
        let mut trace = Vec::new();
        let result = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
        assert_eq!(result.is_ok(), ok, "{name} {trace:?}");
        if ok {
            let CompiledRange::Fixed(body) = result.unwrap() else {
                panic!("{trace:?}")
            };
            let calls = a
                .at(pc)
                .unwrap()
                .instructions()
                .filter(|i| i.instruction.flow == volcanica::x64::Flow::Call)
                .map(|i| i.rva)
                .collect::<Vec<_>>();
            assert_eq!(calls.len(), 2);
            assert!(
                matches!(body.paired_call_reads.as_slice(),[op] if op.opaque_barrier && op.call_rva==calls[1])
            );
            compiler
                .verify_relocation_slots(pc, &body.fragment)
                .unwrap();
        }
    }
}

#[test]
fn home_relays_require_an_intact_frame() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm =
        String::from(".text\n.seh_proc helper\nhelper:\n.seh_endprologue\nret\n.seh_endproc\n");
    let cases = [
        ("saved", "mov 48(%rsp),%rbx", true),
        ("missing", "", false),
        ("wrong", "mov 56(%rsp),%rbx", false),
        ("duplicate", "mov 48(%rsp),%rbx\nmov 48(%rsp),%rbx", false),
        ("leaf", "xor %rax,%r8", true),
        ("leaf_push", "push %rax", false),
        ("leaf_stack", "mov %rax,%rsp", false),
        ("leaf_save", "mov %rax,%rbx", false),
    ];
    for (name, op, _) in cases {
        writeln!(asm, ".globl relay_{name}").unwrap();
        if name.starts_with("leaf") {
            writeln!(
                asm,
                r#"relay_{name}:
test %rax,%rax
je 1f
{op}
1: jmp target_{name}"#
            )
            .unwrap();
        } else {
            writeln!(
                asm,
                r#".seh_proc relay_{name}
relay_{name}:
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
mov %rdx,%rbx
mov %rcx,%rdi
call helper
mov %rbx,%rdx
mov %rdi,%rcx
{op}
add $32,%rsp
pop %rdi
jmp target_{name}
.seh_endproc"#
            )
            .unwrap();
        }
        writeln!(
            asm,
            r#".seh_proc target_{name}
target_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 48(%rsp),%rax
test %ecx,%ecx
je 2f
int $0x29
2: add $40,%rsp
ret
.seh_endproc
.balign 16,0xcc"#
        )
        .unwrap();
    }
    fs::write(dir.join("relay.s"), asm).unwrap();
    let bytes = assembly_image(dir, "relay");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, ok) in cases {
        let owner = entry(&a, &format!("relay_{name}"));
        let at = a
            .map()
            .functions
            .iter()
            .map(|r| r.range.begin_rva)
            .find(|&r| r > owner)
            .unwrap();
        let mut trace = vec![];
        let result = compiler.compile_traced(at, |s, e| trace.push((s, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("{name}")
        };
        assert!(body.input_contract.is_none());
        assert!(
            matches!(body.paired_reads.as_slice(),[op] if op.entry_offset==8 && op.bytes==8 && op.read && !op.write)
        );
    }
}

#[test]
fn probed_pointer_calls_need_the_completed_frame() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#".text
.seh_proc read_local
read_local:
.seh_endprologue
mov (%rcx),%eax
ret
.seh_endproc
.seh_proc relay_local
relay_local:
.seh_endprologue
mov %rcx,(%rdx)
ret
.seh_endproc
"#,
    );
    let cases = [
        ("read_after_probe", "read_local", 64, 48, "", true),
        ("relay_after_probe", "relay_local", 64, 48, "", true),
        ("bad_probe_extent", "read_local", 72, 48, "", false),
        ("read_return_pc", "read_local", 64, 72, "", false),
        ("relay_return_pc", "relay_local", 64, 72, "", false),
        ("straddles_save", "read_local", 64, 62, "", false),
        (
            "late_bad_read",
            "read_local",
            64,
            48,
            "lea 62(%rsp),%rcx\ncall read_local",
            false,
        ),
        (
            "repeat_sub",
            "read_local",
            64,
            48,
            "test %eax,%eax\njnz 1b",
            false,
        ),
    ];
    for (name, helper, allocation, slot, edge, _) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
mov %rbx,16(%rsp)
push %rdi
.seh_pushreg %rdi
mov $64,%eax
call ___chkstk_ms
1:
sub.s %rax,%rsp
.seh_stackalloc {allocation}
.seh_savereg %rbx,88
.seh_endprologue
mov %rcx,%rdi
lea {slot}(%rsp),%rcx
call {helper}
{edge}
mov 88(%rsp),%rbx
mov %eax,(%rdi)
add $64,%rsp
pop %rdi
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("probe_pointer.s"), asm).unwrap();
    let image = assembly_image(dir, "probe_pointer");
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, _, _, ok) in cases {
        let pc = entry(&a, name);
        let mut trace = Vec::new();
        let result = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
        assert_eq!(result.is_ok(), ok, "{name} {trace:?}");
        if !ok {
            continue;
        }
        let CompiledRange::Fixed(body) = result.unwrap() else {
            panic!("{name} {trace:?}")
        };
        let calls = a
            .at(pc)
            .unwrap()
            .instructions()
            .filter(|l| l.instruction.flow == volcanica::x64::Flow::Call)
            .map(|l| l.rva)
            .collect::<Vec<_>>();
        assert_eq!(calls.len(), 2);
        assert!(
            matches!(body.paired_call_reads.as_slice(),[op] if op.opaque_barrier && op.bytes==0 && op.call_rva==calls[1] && op.callee_rva!=0),
            "{name} {trace:?} {:?}",
            body.paired_call_reads
        );
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
    }
}

#[test]
fn paired_incoming_addresses_require_whole_words_from_every_caller() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#".text
.seh_proc observe
observe:
.seh_endprologue
mov %rcx,(%rdx)
ret
.seh_endproc
"#,
    );
    let cases = [
        ("whole", 80, "mov %rcx,32(%rsp)", true),
        ("partial", 80, "mov %ecx,32(%rsp)", false),
        ("off_center", 81, "mov %rcx,32(%rsp)", false),
        ("next_word", 88, "mov %rcx,32(%rsp)", false),
        ("missing", 80, "nop", false),
        ("past_mask", 176, "mov %rcx,32(%rsp)", false),
        (
            "spill_both",
            80,
            "mov %rcx,32(%rsp)\nmov %rcx,40(%rsp)",
            true,
        ),
        ("spill_missing", 80, "mov %rcx,32(%rsp)", false),
    ];
    for (name, slot, write, _) in cases {
        let spill = if name.starts_with("spill_") {
            "lea 88(%rsp),%rax\nmov %rax,32(%rsp)"
        } else {
            ""
        };
        writeln!(
            asm,
            r#"
.seh_proc body_{name}
body_{name}:
mov %rbx,16(%rsp)
sub $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,56
.seh_endprologue
mov %rdx,%rbx
lea {slot}(%rsp),%rcx
{spill}
call observe
mov %eax,(%rbx)
mov 56(%rsp),%rbx
add $40,%rsp
ret
.seh_endproc
"#
        )
        .unwrap();
        for (prefix, init) in [
            ("root", write),
            ("other", "mov %rcx,32(%rsp)\nmov %rcx,40(%rsp)"),
        ] {
            writeln!(
                asm,
                r#"
.globl {prefix}_{name}
.seh_proc {prefix}_{name}
{prefix}_{name}:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
{init}
call body_{name}
add $56,%rsp
ret
.seh_endproc
"#
            )
            .unwrap();
        }
    }
    fs::write(dir.join("incoming_address.s"), asm).unwrap();
    let image = assembly_image(dir, "incoming_address");
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, ok) in cases {
        let caller = entry(&a, &format!("root_{name}"));
        let pc = a
            .at(caller)
            .unwrap()
            .instructions()
            .find_map(|l| l.instruction.direct_target())
            .unwrap() as u32;
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
        assert_eq!(result.is_ok(), ok, "{name} {trace:?}");
        if !ok {
            continue;
        }
        let CompiledRange::Fixed(body) = result.unwrap() else {
            panic!("{name} {trace:?}")
        };
        let c = body.input_contract.as_ref().unwrap();
        assert_eq!(c.minimum_slots, if name == "spill_both" { 6 } else { 5 });
        assert_eq!(c.callers.len(), 2);
        assert!(
            c.callers
                .iter()
                .all(|s| s.missing.is_empty() && s.blocker.is_none())
        );
        assert!(
            matches!(body.paired_call_reads.as_slice(),[op] if op.opaque_barrier && op.bytes==0 && op.callee_rva!=0)
        );
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
    }
}

#[test]
fn vex_packed_comparison_slots_preserve_nonvolatile_registers() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        (
            "byte_mask",
            "vpxor %ymm2,%ymm2,%ymm2\nvpcmpeqb (%rdx),%ymm2,%ymm1\nvpor %ymm1,%ymm2,%ymm0\nvpand %ymm1,%ymm0,%ymm0\nvpmovmskb %ymm0,%eax",
            true,
        ),
        (
            "word_mask",
            "vpcmpeqw %xmm9,%xmm1,%xmm0\nvpmovmskb %xmm0,%eax",
            true,
        ),
        (
            "saved",
            "vpcmpeqb (%rdx),%ymm2,%ymm6\nvpmovmskb %ymm6,%eax",
            true,
        ),
        ("lost_xmm", "vpcmpeqb (%rdx),%ymm2,%ymm7", false),
        ("lost_gpr", "vpmovmskb %ymm0,%ebx", false),
        ("clobber_rsp", "vpmovmskb %ymm0,%esp", false),
        (
            "stack_alias",
            "lea 32(%rsp),%rdx\nvpcmpeqw (%rdx),%ymm2,%ymm1",
            false,
        ),
    ];
    for (name, body, _) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
sub $56,%rsp
.seh_stackalloc 56
vmovaps %xmm6,32(%rsp)
.seh_savexmm xmm6,32
.seh_endprologue
{body}
vmovaps 32(%rsp),%xmm6
vzeroupper
add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("packed.s"), asm).unwrap();
    let bytes = assembly_image(dir, "packed");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, ok) in cases {
        let at = entry(&a, name);
        let mut trace = Vec::new();
        let result = compiler.compile_traced(at, |stage, e| trace.push((stage, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{name}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name}: {e:#} {trace:?}"))
        else {
            panic!("expected fixed SIMD slots");
        };
        body.ssa.verify().unwrap();
        let mut fragment = body.fragment;
        compiler.verify_relocation_slots(at, &fragment).unwrap();
        // An equally long compare of a different element width is not equivalent.
        let mut pos = 0;
        loop {
            let i = volcanica::x64::decode_typed(
                &fragment.bytes[pos..],
                fragment.begin_rva + pos as u32,
            )
            .unwrap();
            if matches!(i.mnemonic, "vpcmpeqb" | "vpcmpeqw") {
                // Two- or three-byte VEX prefix followed by the opcode.
                let offset = if fragment.bytes[pos] == 0xc5 { 2 } else { 3 };
                assert!(matches!(fragment.bytes[pos + offset], 0x74 | 0x75));
                fragment.bytes[pos + offset] ^= 1;
                break;
            }
            pos += usize::from(i.len);
        }
        assert!(compiler.verify_relocation_slots(at, &fragment).is_err());
    }
}

#[test]
fn frameless_packed_masks_keep_registers_and_external_reads_checked() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, body) in [
        (
            "mask_leaf",
            "vpxor %xmm1,%xmm1,%xmm1\nvpcmpeqw (%rdx),%ymm1,%ymm1\nvpmovmskb %ymm1,%eax\nvzeroupper",
        ),
        ("lost_mask", "vpxor %xmm7,%xmm7,%xmm7\nvpmovmskb %ymm7,%eax"),
        ("bad_rsp", "vpmovmskb %ymm1,%esp"),
        ("bad_stack_cmp", "vpcmpeqb 8(%rsp),%ymm1,%ymm0"),
        ("bad_stack_load", "vmovdqu (%rsp),%ymm0"),
        ("bad_save", "vmovdqu (%rcx),%ymm8"),
    ] {
        writeln!(
            asm,
            ".p2align 4,0xcc\n.globl {name}\n{name}:\n{body}\nret\n.fill 16,1,0xcc"
        )
        .unwrap();
    }
    writeln!(
        asm,
        r#".globl vector_pair
.seh_proc vector_pair
vector_pair:
push %rbp
.seh_pushreg %rbp
sub $32,%rsp
.seh_stackalloc 32
lea 32(%rsp),%rbp
and $-32,%rbp
.seh_endprologue
vmovdqu (%rcx),%ymm0
vpcmpeqb (%rdx),%ymm0,%ymm0
add $32,%rsp
pop %rbp
ret
.seh_endproc"#
    )
    .unwrap();
    fs::write(dir.join("packed_leaf.s"), asm).unwrap();
    let bytes = assembly_image(dir, "packed_leaf");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut trace = vec![];
    let leaf = entry(&a, "mask_leaf");
    let selected = compiler
        .compile_traced(leaf, |stage, e| trace.push((stage, format!("{e:#}"))))
        .unwrap_or_else(|e| panic!("{e:#} {trace:?}"));
    let CompiledRange::Independent(body, _) = selected else {
        panic!("expected compact SIMD leaf")
    };
    assert_eq!(body.fragment.entry_rva, leaf);
    let at = entry(&a, "vector_pair");
    let CompiledRange::Fixed(body) = compiler.compile(at).unwrap() else {
        panic!("expected relocated comparison")
    };
    compiler
        .verify_relocation_slots(at, &body.fragment)
        .unwrap();
    for name in [
        "lost_mask",
        "bad_rsp",
        "bad_stack_cmp",
        "bad_stack_load",
        "bad_save",
    ] {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
}
