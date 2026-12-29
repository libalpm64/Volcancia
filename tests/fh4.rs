//! Source-owned synthetic PE metadata, never loaded into the process.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use std::{fs, process::Command};
use volcanica::cfg::Analyzer;

fn scope_fixture() -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let run = |tool: &str, args: &[&str]| {
        assert!(
            Command::new(tool)
                .current_dir(dir.path())
                .args(args)
                .status()
                .unwrap()
                .success()
        )
    };
    fs::write(
        dir.path().join("eh.def"),
        "LIBRARY VCRUNTIME140_1.dll\nEXPORTS\n__CxxFrameHandler4\n",
    )
    .unwrap();
    run("dlltool", &["-d", "eh.def", "-l", "eh.a"]);
    fs::write(
        dir.path().join("scope.s"),
        r#"
.text
.macro piece label,descriptor=info
.globl \label
.seh_proc \label
\label:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
xor %eax,%eax
jmp 2f
1: mov $1,%eax
2: addq $40,%rsp
ret
.seh_handler __CxxFrameHandler4,@unwind,@except
.seh_handlerdata
.rva \descriptor
.text
.seh_endproc
.endm
piece hot
piece cold
piece local_catch,local_info
piece absolute_catch,absolute_info
.macro catch_tail label
.globl \label
.seh_proc \label
\label:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
test %rcx,%rcx
jne 1f
add $32,%rsp
pop %rbx
.byte 0xe9
.long \label\()_owner - . - 4
1:
xor %eax,%eax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.endm
catch_tail tail_index
piece tail_index_owner,index_info
.globl index_catcher
.seh_proc index_catcher
index_catcher:
mov %rdx,16(%rsp)
push %rbp
.seh_pushreg %rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.byte 0x48,0x8b,0xea
movabs $0,%rax
add $32,%rsp
pop %rbp
ret
int3
.seh_endproc
.section .rdata,"dr"
index_info:
.byte 0x38
.rva actions,index_tries,ips
index_tries:
.byte 2,0,0,2
.rva index_handlers
index_handlers:
.byte 2,0x10
.rva index_catcher
.byte 16
.text
.globl cleanup_echo
.seh_proc cleanup_echo
cleanup_echo:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov %rcx,%rax
nop
add $40,%rsp
ret
.seh_handler __CxxFrameHandler4,@unwind,@except
.seh_handlerdata
.rva echo_info
.text
.seh_endproc
.globl use_echo
.seh_proc use_echo
use_echo:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
xor %ebx,%ebx
lea 56(%rsp),%rcx
call cleanup_echo
movq $7,(%rax)
mov 56(%rsp),%rax
mov 48(%rsp),%rbx
add $32,%rsp
pop %rdi
ret
int3
.seh_endproc
.p2align 4
.globl trapped
.seh_proc trapped
trapped:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
jmp after_align
.byte 0x66,0x66,0x0f,0x1f,0x84,0,0,0,0,0
after_align:
call catcher
int3
int3
.seh_handler __CxxFrameHandler4,@unwind,@except
.seh_handlerdata
.rva trap_info
.text
.seh_endproc
.seh_proc static_catcher
static_catcher:
.seh_endprologue
lea hot+8(%rip),%rax
ret
.seh_endproc
.seh_proc catcher
catcher:
.seh_endprologue
xor %eax,%eax
ret
.seh_endproc
.section .rdata,"dr"
echo_info:
.byte 0x28
.rva actions,ips
trap_info:
.byte 0x28
.rva actions,trap_states
trap_states:
.byte 4,8,2,36,0
local_info:
.byte 0x38
.rva actions,local_tries,ips
local_tries:
.byte 2,0,0,2
.rva local_handlers
local_handlers:
.byte 2,0x10
.rva catcher
.byte 16
absolute_info:
.byte 0x38
.rva actions,absolute_tries,ips
absolute_tries:
.byte 2,0,0,2
.rva absolute_handlers
absolute_handlers:
.byte 2,0x18
.rva catcher,absolute_catch+8
info:
.byte 0x3a
.rva actions,tries,pieces
actions:
.byte 4,8,8
tries:
.byte 2,0,0,2
.rva handlers
handlers:
.byte 4,0
.rva static_catcher
.byte 0x28
.rva catcher,hot+8,cold+8
pieces:
.byte 4
.rva hot,ips,cold,ips
ips:
.byte 4,8,2,8,0
"#,
    )
    .unwrap();
    run(
        "gcc",
        &[
            "-shared",
            "-nostdlib",
            "-Wl,--entry,hot",
            "-Wl,--export-all-symbols",
            "scope.s",
            "eh.a",
            "-o",
            "scope.dll",
        ],
    );
    fs::read(dir.path().join("scope.dll")).unwrap()
}

#[test]
fn separated_catch_entries_and_continuations() {
    let bytes = scope_fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, v)| v.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let compiler = volcanica::codegen::framed::RangeCompiler::new(&a).unwrap();
    let stable = compiler
        .stable_placement(&bytes, a.map().headers.preferred_base)
        .unwrap();
    let volcanica::codegen::framed::CompiledRange::Fixed(caller) =
        compiler.compile(entry("use_echo")).unwrap()
    else {
        panic!("expected verified caller of FH4 cleanup");
    };
    assert!(caller.paired_reads.is_empty());
    let local = entry("local_catch");
    let original = a.map().lookup(local).unwrap().range;
    let (_, _, relative) = a.relative_eh_graph(original).unwrap();
    assert_eq!(
        relative
            .scopes
            .continuations
            .into_iter()
            .collect::<Vec<_>>(),
        [local + 8]
    );
    let volcanica::codegen::framed::CompiledRange::Regions(body) = compiler.compile(local).unwrap()
    else {
        panic!("expected movable catch")
    };
    let relocated = body.fragment.runtime.unwrap();
    assert!(relocated.begin_rva >= a.map().headers.image_size);
    assert_eq!(relocated.unwind_rva, original.unwind_rva);
    assert_eq!(
        body.fragment.bytes,
        a.code_bytes(local, original.end_rva).unwrap()
    );
    let absolute = entry("absolute_catch");
    stable.compile_handler(absolute).unwrap();
    assert!(
        a.relative_eh_graph(a.map().lookup(absolute).unwrap().range)
            .is_err()
    );
    assert!(compiler.compile(absolute).is_err());
    let trapped = entry("trapped");
    let row = a.map().lookup(trapped).unwrap().range;
    let (g, resumes, _) = a.source_eh_graph(row).unwrap();
    assert_eq!(resumes.into_iter().collect::<Vec<_>>(), [trapped + 22]);
    assert_eq!(
        g.instructions()
            .filter(|l| l.instruction.mnemonic == "int3")
            .count(),
        2
    );
    let (selected, _) = stable.compile_handler(trapped).unwrap();
    assert_eq!(selected, a.code_bytes(trapped, row.end_rva).unwrap());
    let (_, _, cleanup) = a.relative_eh_graph(row).unwrap();
    assert!(cleanup.scopes.regions.is_empty());
    let volcanica::codegen::framed::CompiledRange::Regions(moved) =
        compiler.compile(trapped).unwrap()
    else {
        panic!("expected relocated cleanup")
    };
    let runtime = moved.fragment.runtime.unwrap();
    assert!(runtime.begin_rva >= a.map().headers.image_size);
    assert_eq!(runtime.unwind_rva, row.unwind_rva);
    assert_eq!(runtime.end_rva - runtime.begin_rva, row.end_rva - trapped);
    assert_eq!(moved.fragment.retained, 0);
    assert_ne!(selected, moved.fragment.bytes);
    let target = |bytes: &[u8], pc: u32| {
        i64::from(pc) + 21 + i64::from(i32::from_le_bytes(bytes[17..21].try_into().unwrap()))
    };
    assert_eq!(
        target(&selected, trapped),
        target(&moved.fragment.bytes, runtime.begin_rva)
    );
    let section = a.map().headers.section(trapped).unwrap();
    let start = (section.file_offset + trapped - section.rva) as usize;
    for pos in [6, 15, 22] {
        let mut bad = bytes.clone();
        bad[start + pos] = 0x50;
        let invalid = Analyzer::new(&bad).unwrap();
        let other = volcanica::codegen::framed::RangeCompiler::new(&invalid).unwrap();
        let placement = other
            .stable_placement(&bad, invalid.map().headers.preferred_base)
            .unwrap();
        assert!(placement.compile_handler(trapped).is_err(), "offset {pos}");
        assert!(other.compile(trapped).is_err(), "offset {pos}");
    }
    for pc in [entry("hot"), entry("cold")] {
        let row = a.map().lookup(pc).unwrap().range;
        let (g, _, proof) = a.source_eh_graph(row).unwrap();
        assert!(a.relative_eh_graph(row).is_err());
        assert!(compiler.compile(pc).is_err());
        assert_eq!(proof.scopes.contributions.len(), 2);
        assert_eq!(proof.scopes.regions.len(), 1);
        let handlers = &proof.scopes.regions[0].handlers;
        assert_eq!(handlers.len(), 2);
        assert!(handlers[0].from_funclet_return);
        assert_eq!(handlers[0].continuations, [entry("hot") + 8]);
        assert!(!handlers[1].from_funclet_return);
        let (selected, n) = stable.compile_handler(pc).unwrap();
        assert!(n > 0);
        assert_eq!(selected, a.code_bytes(pc, row.end_rva).unwrap());
        assert_eq!(
            proof.scopes.continuations.into_iter().collect::<Vec<_>>(),
            [pc + 8]
        );
        assert!(g.blocks.iter().any(|b| b.begin_rva == pc + 8));
        assert_eq!(proof.scopes.contributions[&pc][&(pc + 4)], Some(0));
        assert_eq!(proof.scopes.contributions[&pc][&(pc + 8)], None);
    }
    let hot = entry("hot");
    let cold = entry("cold");
    let pair = [(hot + 8).to_le_bytes(), (cold + 8).to_le_bytes()].concat();
    let pos = bytes.windows(8).position(|w| w == pair).unwrap();
    for bad in [hot, hot + 1, cold + 1, u32::MAX] {
        let mut image = bytes.clone();
        image[pos..pos + 4].copy_from_slice(&bad.to_le_bytes());
        let damaged = Analyzer::new(&image).unwrap();
        assert!(
            damaged
                .source_eh_graph(damaged.map().lookup(hot).unwrap().range)
                .is_err()
        );
    }
    // Both paths join the same release. Make just the catch path
    // change RSP, keeping its length and all metadata unchanged.
    let section = a.map().headers.section(hot).unwrap();
    let off = (section.file_offset + hot - section.rva + 8) as usize;
    let mut image = bytes.clone();
    image[off..off + 5].copy_from_slice(&[0x48, 0x83, 0xec, 0x10, 0x90]);
    let invalid = Analyzer::new(&image).unwrap();
    let compiler = volcanica::codegen::framed::RangeCompiler::new(&invalid).unwrap();
    let placement = compiler
        .stable_placement(&image, invalid.map().headers.preferred_base)
        .unwrap();
    assert!(placement.compile_handler(hot).is_err());
}

#[test]
fn imported_rsp_fh3_and_forwarded_c_noexcept_and_rbp_relocation() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let run = |tool: &str, args: &[&str]| {
        assert!(
            Command::new(tool)
                .current_dir(dir.path())
                .args(args)
                .status()
                .unwrap()
                .success()
        )
    };
    fs::write(
        dir.path().join("vcrt.def"),
        "LIBRARY VCRUNTIME140.dll\nEXPORTS\n__CxxFrameHandler3\n__C_specific_handler_noexcept\n",
    )
    .unwrap();
    run("dlltool", &["-d", "vcrt.def", "-l", "vcrt.a"]);
    fs::write(
        dir.path().join("cases.s"),
        r#"
.text
.globl tail_to_cleanup
.seh_proc tail_to_cleanup
tail_to_cleanup:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long fh3_rsp_noexcept - . - 4
.seh_endproc
.globl fh3_rsp_noexcept
.seh_proc fh3_rsp_noexcept
fh3_rsp_noexcept:
subq $56,%rsp
.seh_stackalloc 56
.seh_endprologue
movq $-2,40(%rsp)
movq %rcx,32(%rsp)
fh3_call:
call cleanup_fifth
movq %rcx,32(%rsp)
call cleanup_sixth
xor %eax,%eax
addq $56,%rsp
ret
.seh_handler __CxxFrameHandler3,@unwind,@except
.seh_handlerdata
.rva fh3_info
.text
.seh_endproc

.p2align 4
.macro cleanup_arg name,offset
.seh_proc \name
\name:
movq %rbx,16(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,56
.seh_endprologue
movq \offset(%rsp),%rax
movq 56(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc
.p2align 4
.endm
cleanup_arg cleanup_fifth,80
cleanup_arg cleanup_sixth,88
.globl helper_leaf
.seh_proc helper_leaf
helper_leaf:
.seh_endprologue
ret
.seh_endproc

.p2align 4
.globl dtor_funclet
.seh_proc dtor_funclet
dtor_funclet:
.seh_endprologue
ret
.seh_endproc

.p2align 4
.globl short_fh3
.seh_proc short_fh3
short_fh3:
movq %rbx,16(%rsp)
movq %rsi,24(%rsp)
pushq %rdi
.seh_pushreg %rdi
subq $64,%rsp
.seh_stackalloc 64
.seh_savereg %rsi,96
.seh_savereg %rbx,88
.seh_endprologue
.byte 0x49,0x8b,0xd9
movq %rdx,80(%rsp)
.byte 0x49,0x8b,0xf8,0x48,0x8b,0xf1
call helper_leaf
movq 8(%rbx),%rdx
movq %rdx,96(%rax)
call helper_leaf
movq 56(%rsi),%rdx
movq %rdx,104(%rax)
call helper_leaf
movq 56(%rbx),%rcx
.byte 0x4c,0x8b,0xcb,0x4c,0x8b,0xc7
movl (%rcx),%edx
.byte 0x48,0x8b,0xce
addq 96(%rax),%rdx
.byte 0x33,0xc0
movl %eax,56(%rsp)
movq %rax,48(%rsp)
movl %eax,40(%rsp)
movq %rdx,32(%rsp)
leaq 80(%rsp),%rdx
call dtor_funclet
movq 88(%rsp),%rbx
movq 96(%rsp),%rsi
addq $64,%rsp
popq %rdi
ret
.seh_endproc

.p2align 4
.globl c_noexcept_fwd
c_noexcept_fwd:
jmp __C_specific_handler_noexcept

.p2align 4
.globl c_noexcept_fn
.seh_proc c_noexcept_fn
c_noexcept_fn:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
1:
call helper_leaf
2:
xor %eax,%eax
addq $40,%rsp
ret
.seh_handler c_noexcept_fwd,@unwind,@except
.seh_handlerdata
.long 1
.rva 1b
.rva 2b
.rva dtor_funclet
.long 0
.text
.seh_endproc

.p2align 4
.globl rbp_reloc
.seh_proc rbp_reloc
rbp_reloc:
push %rbp
.seh_pushreg %rbp
subq $32,%rsp
.seh_stackalloc 32
leaq 32(%rsp),%rbp
.seh_setframe %rbp,32
.seh_endprologue
call helper_leaf
mov datum(%rip),%eax
addq $32,%rsp
pop %rbp
ret
.seh_endproc

.section .rdata,"dr"
.p2align 4
fh3_info:
.long 0x19930522
.long 1
.rva fh3_actions
.long 0
.long 0
.long 2
.rva fh3_ips
.long 40
.long 0
.long 5
fh3_actions:
.long 0xffffffff
.rva dtor_funclet
fh3_ips:
.rva fh3_rsp_noexcept
.long 0xffffffff
.rva fh3_call
.long 0

.data
datum:
.long 42
"#,
    )
    .unwrap();
    run("as", &["-o", "cases.o", "cases.s"]);
    run(
        "ld",
        &[
            "-shared",
            "--export-all-symbols",
            "-e",
            "0",
            "-o",
            "cases.dll",
            "cases.o",
            "vcrt.a",
        ],
    );
    let bytes = fs::read(dir.path().join("cases.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let compiler = RangeCompiler::new(&a).unwrap();

    let mut trace = Vec::new();
    let caller = compiler.compile_traced(entry("tail_to_cleanup"), |_, e| {
        trace.push(format!("{e:#}"))
    });
    let Ok(CompiledRange::Fixed(body)) = caller else {
        panic!("missing cleanup tail {trace:?}")
    };
    assert_eq!(body.tails.len(), 1);
    assert_eq!(body.tails[0].extended_frames, [entry("fh3_rsp_noexcept")]);

    // 1. Imported __CxxFrameHandler3 with RSP-only frame and flags=5 (EHs | noexcept)
    let fh3_pc = entry("fh3_rsp_noexcept");
    let fh3_row = a.map().lookup(fh3_pc).unwrap().range;
    a.relative_eh_graph(fh3_row).unwrap();
    let targets: Vec<_> = a
        .at(fh3_pc)
        .unwrap()
        .instructions()
        .filter_map(|l| l.instruction.direct_target())
        .collect();
    let mut trace = vec![];
    let CompiledRange::Fixed(arg) = compiler
        .compile_traced(targets[0] as u32, |s, e| trace.push((s, format!("{e:#}"))))
        .unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("expected cleanup caller witness")
    };
    let contract = arg.input_contract.unwrap();
    assert_eq!(contract.callers[0].allocation, Some(40));
    assert!(contract.callers[0].handler_rva.is_some());
    assert!(compiler.compile(targets[1] as u32).is_err());
    let CompiledRange::Regions(body) = compiler.compile(fh3_pc).unwrap() else {
        panic!("expected Regions for RSP-framed imported FH3");
    };
    assert!(body.fragment.pending_unwind.is_some());
    assert_eq!(body.fragment.retained, 0);

    let local_pc = entry("short_fh3");
    let offset = |pc| {
        let section = a.map().headers.section(pc).unwrap();
        (section.file_offset + pc - section.rva) as usize
    };
    let mut local = bytes.clone();
    let handler = offset(fh3_row.unwind_rva) + 8;
    local[handler..handler + 4].copy_from_slice(&local_pc.to_le_bytes());
    let check_local = |image: &[u8]| {
        let analyzer = Analyzer::new(image).unwrap();
        assert!(analyzer.relative_eh_graph(fh3_row).is_err());
        let compiler = RangeCompiler::new(&analyzer).unwrap();
        matches!(compiler.compile(fh3_pc), Ok(CompiledRange::Regions(b)) if b.fragment.pending_unwind.is_some())
    };
    assert!(check_local(&local));
    local[offset(local_pc) + 81] = 0x88;
    assert!(check_local(&local));
    local[offset(local_pc) + 83] ^= 1;
    assert!(!check_local(&local));
    local[offset(local_pc) + 83] ^= 1;
    let target = offset(local_pc) + 43;
    local[target..target + 4].copy_from_slice(
        &entry("dtor_funclet")
            .wrapping_sub(local_pc + 47)
            .to_le_bytes(),
    );
    assert!(!check_local(&local));

    // 2. __C_specific_handler_noexcept via direct-jump forwarding thunk
    let c_pc = entry("c_noexcept_fn");
    let g = a.at(c_pc).unwrap();
    let fwd = entry("c_noexcept_fwd");
    let end = a.forwarding_end(fwd).unwrap();
    assert_ne!(end, fwd);
    let table = volcanica::cfg::HandlerIndex::new(&a)
        .table(&g)
        .unwrap()
        .expect("expected C scope table for forwarded __C_specific_handler_noexcept");
    assert_eq!(table.ranges.len(), 1);
    assert!(table.relocated_unwind(c_pc + 0x10000).unwrap().is_some());

    // 3. RBP-framed function passes verify_relocation_slots
    let rbp_pc = entry("rbp_reloc");
    let target = rbp_pc + a.map().headers.image_size.next_multiple_of(65536);
    let out = compiler
        .structural_image()
        .lift(rbp_pc)
        .unwrap()
        .relocate(target)
        .unwrap();
    compiler.verify_relocation_slots(rbp_pc, &out).unwrap();
}

#[test]
fn relocated_opaque_call_barrier_recovers_conditional_ssa_and_rejects_unsafe_escapes() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let run = |tool: &str, args: &[&str]| {
        assert!(
            Command::new(tool)
                .current_dir(dir.path())
                .args(args)
                .status()
                .unwrap()
                .success()
        )
    };
    fs::write(
        dir.path().join("opaque.s"),
        r#"
.text
.globl indirect_local_arg
.seh_proc indirect_local_arg
indirect_local_arg:
movq %rbx,8(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
movl $0,32(%rsp)
leaq 32(%rsp),%rcx
call *%rdx
movl 32(%rsp),%eax
movq 48(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc

.p2align 4
.macro choose name, off
.globl \name
.seh_proc \name
\name:
movq %rbx,16(%rsp)
subq $56,%rsp
.seh_stackalloc 56
.seh_savereg %rbx,72
.seh_endprologue
leaq 32(%rsp),%rcx
leaq \off(%rsp),%rax
test %r8,%r8
cmovne %rax,%rcx
movq %xmm0,%rax
call *%rdx
movl 32(%rsp),%eax
movq 72(%rsp),%rbx
addq $56,%rsp
ret
.seh_endproc
.p2align 4
.endm
choose choice_ok,40
choose choice_return,56
.macro optional name, off
.globl \name
.seh_proc \name
\name:
movq %rbx,16(%rsp)
subq $56,%rsp
.seh_stackalloc 56
.seh_savereg %rbx,72
.seh_endprologue
leaq 32(%rsp),%rbx
test %r8,%r8
cmovne %r8,%rbx
movq %rbx,%rcx
call *%rdx
movl \off(%rbx),%eax
movq 72(%rsp),%rbx
addq $56,%rsp
ret
.seh_endproc
.p2align 4
.endm
optional optional_ok,0
optional optional_cross,22
.macro spilled name, off
.globl \name
.seh_proc \name
\name:
movq %rbx,16(%rsp)
subq $56,%rsp
.seh_stackalloc 56
.seh_savereg %rbx,72
.seh_endprologue
test %r8,%r8
je 1f
leaq \off(%rsp),%rax
movq %rax,48(%rsp)
1:
leaq 32(%rsp),%rcx
call *%rdx
movl 32(%rsp),%eax
movq 72(%rsp),%rbx
addq $56,%rsp
ret
.seh_endproc
.p2align 4
.endm
spilled spilled_ok,40
spilled spilled_return,56
.globl opaque_callee
.seh_proc opaque_callee
opaque_callee:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call *%rdx
addq $40,%rsp
ret
.seh_endproc

.p2align 4
.globl direct_unverified_callee
.seh_proc direct_unverified_callee
direct_unverified_callee:
movq %rbx,8(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
leaq 32(%rsp),%rcx
call opaque_callee
movl 32(%rsp),%eax
movq 48(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc

.p2align 4
.globl home_release_opaque_call
.seh_proc home_release_opaque_call
home_release_opaque_call:
movq %rsp,%r11
movq %rbx,8(%r11)
pushq %rdi
.seh_pushreg %rdi
subq $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
leaq 32(%rsp),%rcx
call *%rdx
movl 32(%rsp),%eax
leaq 48(%rsp),%r11
movq 16(%r11),%rbx
movq %r11,%rsp
popq %rdi
ret
.seh_endproc

.p2align 8
.globl tail_leaf
.seh_proc tail_leaf
tail_leaf:
.seh_endprologue
movl %ecx,%eax
ret
.seh_endproc

.p2align 8
.globl tail_opaque_call
.seh_proc tail_opaque_call
tail_opaque_call:
movq %rbx,8(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
leaq 32(%rsp),%rcx
call *%rdx
movl 32(%rsp),%ecx
movq 48(%rsp),%rbx
addq $40,%rsp
jmp tail_leaf
.seh_endproc

.p2align 4
.data
.p2align 3
sample_word: .quad 0
sample_inverse: .quad 0
.text
.macro sample_pair name, mask, use
.p2align 4
.globl \name
.seh_proc \name
\name:
movq %rbx,32(%rsp)
pushq %rbp
.seh_pushreg %rbp
movq %rsp,%rbp
subq $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,88
.seh_endprologue
movq sample_word(%rip),%rax
movabsq $0x101010101010,%rbx
cmpq %rbx,%rax
jne .Ldone\@
movq %rdx,-16(%rbp)
leaq -24(%rbp),%rcx
call *%r8
movl -24(%rbp),%eax
leaq -16(%rbp),%rcx
shlq $32,%rax
xorq -24(%rbp),%rax
xorq -16(%rbp),%rax
xorq %rcx,%rax
movabsq $\mask,%rcx
andq %rcx,%rax
movabsq $0x101010101011,%rcx
cmpq %rbx,%rax
cmoveq %rcx,%rax
movq %rax,sample_word(%rip)
.Ldone\@:
movq 88(%rsp),%rbx
notq %rax
.if \use
movq (%rax),%rdx
.endif
movq %rax,sample_inverse(%rip)
addq $48,%rsp
popq %rbp
ret
.seh_endproc
.endm
sample_pair sample_ok,0xffffffffffff,0
sample_pair sample_wide,-1,0
sample_pair sample_deref,0xffffffffffff,1

.macro repeat_data name,variant
.p2align 4
.globl \name
.seh_proc \name
\name:
movq %rsi,8(%rsp)
pushq %rdi
.seh_pushreg %rdi
subq $32,%rsp
.seh_stackalloc 32
.seh_savereg %rsi,48
.seh_endprologue
movq %rcx,%rdi
movq %rdx,%rsi
movl %r8d,%ecx
.if \variant == 1
leaq 32(%rsp),%rsi
.elseif \variant == 2
leaq 40(%rsp),%rdi
.endif
.byte 0x66,0xf3,0xa5
movl $2,%ecx
.byte 0x66,0xf3,0xab
.if \variant != 3
movq 48(%rsp),%rsi
.endif
addq $32,%rsp
popq %rdi
ret
.seh_endproc
.endm
repeat_data external_rep,0
repeat_data saved_source,1
repeat_data return_dest,2
repeat_data missing_rsi,3

.globl bad_return_addr_escape
.seh_proc bad_return_addr_escape
bad_return_addr_escape:
movq %rbx,8(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
leaq 40(%rsp),%rcx
call *%rdx
xor %eax,%eax
movq 48(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc

.p2align 4
.globl bad_stack_call_target
.seh_proc bad_stack_call_target
bad_stack_call_target:
movq %rbx,8(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
leaq 32(%rsp),%rax
call *%rax
xor %eax,%eax
movq 48(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc
"#,
    )
    .unwrap();
    run("as", &["-o", "opaque.o", "opaque.s"]);
    run(
        "ld",
        &[
            "-shared",
            "--export-all-symbols",
            "-e",
            "0",
            "-o",
            "opaque.dll",
            "opaque.o",
        ],
    );
    let bytes = fs::read(dir.path().join("opaque.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let compiler = RangeCompiler::new(&a).unwrap();

    let repeat = entry("external_rep");
    let mut trace = vec![];
    let CompiledRange::Fixed(body) = compiler
        .compile_traced(repeat, |s, e| trace.push((s, format!("{e:#}"))))
        .unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("expected fixed string transfer")
    };
    assert_eq!(body.fragment.retained, 0);
    assert!(
        body.fragment
            .bytes
            .windows(3)
            .any(|w| w == [0x66, 0xf3, 0xa5])
    );
    assert!(
        body.fragment
            .bytes
            .windows(3)
            .any(|w| w == [0x66, 0xf3, 0xab])
    );
    compiler
        .verify_relocation_slots(repeat, &body.fragment)
        .unwrap();

    for name in [
        "optional_ok",
        "choice_ok",
        "spilled_ok",
        "indirect_local_arg",
        "direct_unverified_callee",
        "home_release_opaque_call",
        "tail_opaque_call",
        "sample_ok",
    ] {
        let pc = entry(name);
        let mut trace = vec![];
        let compiled = compiler
            .compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))))
            .unwrap_or_else(|e| panic!("{name}: {e:#} | {trace:?}"));
        let CompiledRange::Fixed(body) = compiled else {
            let kind = match compiled {
                CompiledRange::Joined(_) => "Joined",
                CompiledRange::Independent(_, _) => "Independent",
                CompiledRange::Fixed(_) => "Fixed",
                CompiledRange::Exception(_) => "Exception",
                CompiledRange::Regions(_) => "Regions",
            };
            panic!("expected Fixed conditional SSA for {name}, got {kind}");
        };
        assert_eq!(body.fragment.retained, 0, "{name}");
        if name == "optional_ok" {
            assert!(
                body.paired_reads
                    .iter()
                    .any(|a| a.entry_offset == -24 && a.bytes == 4)
            );
        }
        assert!(
            body.paired_call_reads.iter().any(|r| r.opaque_barrier),
            "expected opaque_barrier certificate for {name}"
        );
    }

    for bad in [
        "optional_cross",
        "choice_return",
        "spilled_return",
        "bad_return_addr_escape",
        "bad_stack_call_target",
        "sample_wide",
        "sample_deref",
        "saved_source",
        "return_dest",
        "missing_rsi",
    ] {
        let pc = entry(bad);
        assert!(
            compiler.compile(pc).is_err(),
            "unsafe escape {bad} must remain rejected"
        );
    }
}

#[test]
fn abi_conditional_incoming_stack_args_require_indirect_entry_evidence() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let run = |tool: &str, args: &[&str]| {
        assert!(
            Command::new(tool)
                .current_dir(dir.path())
                .args(args)
                .status()
                .unwrap()
                .success()
        )
    };
    fs::write(
        dir.path().join("abi.def"),
        "LIBRARY abi.dll\nEXPORTS\nexported_fifth\nvtable_anchor\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("abi.s"),
        r#"
.text
.globl exported_fifth
.seh_proc exported_fifth
exported_fifth:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movq 80(%rsp),%rax
addq $40,%rsp
ret
.seh_endproc

.p2align 4
vtable_fifth:
.seh_proc vtable_fifth
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movq 80(%rsp),%rax
addq $40,%rsp
ret
.seh_endproc

.p2align 4
hidden_fifth:
.seh_proc hidden_fifth
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movq 80(%rsp),%rax
addq $40,%rsp
ret
.seh_endproc

.p2align 4
.globl vtable_anchor
.seh_proc vtable_anchor
vtable_anchor:
.seh_endprologue
leaq materialized_fifth(%rip),%r8
leaq materialized_home(%rip),%r9
leaq indirect_lea(%rip),%r11
leaq hidden_fifth+1(%rip),%r10
leaq vtable_data(%rip),%rax
ret
.seh_endproc

.section .rdata,"dr"
.p2align 3
vtable_data:
.quad vtable_fifth
.quad indirect_data,ambiguous_stub,bad_stub
.quad clear_home,set_home,keep_bit,return_update
.text
.macro incoming name,off
.p2align 4
.seh_proc \name
\name:
movq %rbx,16(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,56
.seh_endprologue
.ifc \name,self_only
leaq own_stub(%rip),%r11
.endif
movq \off(%rsp),%rax
movq 56(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc
.endm
incoming materialized_fifth,80
incoming materialized_home,48
incoming relayed,80
incoming missing,80
.macro relay name, target, init
.p2align 4
\name:
.byte 0xe9
.long \target - . - 4
.p2align 4
.seh_proc caller_\name
caller_\name:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.if \init
movq %rcx,32(%rsp)
.endif
call \name
addq $40,%rsp
ret
.seh_endproc
.endm
relay good_stub,relayed,1
relay bad_stub,missing,0
.macro veneer name,target
.p2align 4
\name:
.byte 0xe9
.long \target - . - 4
.endm
veneer indirect_data,via_data
veneer indirect_lea,via_lea
veneer ambiguous_stub,second_hop
veneer second_hop,via_chain
incoming via_data,80
incoming via_lea,48
incoming via_chain,80
veneer own_stub,self_only
incoming self_only,80

.macro home_update name,op,value,offset
.p2align 4
.seh_proc \name
\name:
movq %rbx,16(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,56
.seh_endprologue
\op $\value,\offset(%rsp)
movq 56(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc
.endm
home_update clear_home,andq,0,48
home_update set_home,orl,-1,48
home_update keep_bit,andq,1,48
home_update return_update,andq,0,40
home_update hidden_update,andq,0,48

.macro arg_update label,read,store
.p2align 4
.seh_proc \label
\label:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movl \read(%rsp),%eax
decl %eax
movl %eax,\store(%rsp)
addq $40,%rsp
ret
.seh_endproc
.endm
arg_update update_arg,80,80
arg_update wrong_arg,80,88
arg_update no_read,48,80
arg_update hidden_arg,80,80
incoming leaf_method,80
incoming wrong_method,80
.p2align 4
.seh_proc install
install:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call init_leaf
addq $40,%rsp
ret
.seh_endproc
.p2align 4
init_leaf:
leaq leaf_method(%rip),%rax
movq %rax,8(%rcx)
leaq wrong_method(%rip),%r10
movq %r11,16(%rcx)
ret
.section .rdata,"dr"
.p2align 3
.quad update_arg,wrong_arg,no_read
.text
"#,
    )
    .unwrap();
    run("as", &["-o", "abi.o", "abi.s"]);
    run(
        "ld",
        &["-shared", "-e", "0", "-o", "abi.dll", "abi.o", "abi.def"],
    );
    let bytes = fs::read(dir.path().join("abi.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let funcs: Vec<u32> = a
        .map()
        .functions
        .iter()
        .map(|f| f.range.begin_rva)
        .collect();
    assert_eq!(funcs.len(), 26);
    for &pc in &[funcs[19], funcs[23]] {
        let mut trace = vec![];
        let CompiledRange::Fixed(body) = compiler
            .compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))))
            .unwrap_or_else(|e| panic!("{pc:x} {e:#} {trace:?}"))
        else {
            panic!("expected conditional callback proof")
        };
        assert!(
            matches!(body.paired_reads.as_slice(), [op] if op.entry_offset == 40 && op.read && !op.write)
        );
        let c = body.input_contract.unwrap();
        assert!(c.callers.is_empty() && c.blocker.is_none());
        assert_eq!(c.minimum_slots, 5);
    }
    for &pc in &[funcs[20], funcs[21], funcs[22], funcs[24]] {
        assert!(compiler.compile(pc).is_err(), "{pc:x}");
    }
    for &pc in &funcs[14..16] {
        let mut trace = vec![];
        let CompiledRange::Fixed(body) = compiler
            .compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))))
            .unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
        else {
            panic!("missing fixed home update")
        };
        assert!(
            matches!(body.paired_reads.as_slice(),[op] if op.entry_offset == 8 && op.read && op.write && !op.preserves_bytes)
        );
        assert_eq!(body.fragment.retained, 0);
    }
    for &pc in &funcs[16..19] {
        assert!(compiler.compile(pc).is_err());
    }
    for &pc in &funcs[10..12] {
        assert!(!a.is_indirect_entry(pc));
        let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
            panic!("expected conditional stub evidence")
        };
        assert_eq!(body.paired_reads.len(), 1);
        assert_eq!(body.fragment.retained, 0);
    }
    assert!(compiler.compile(funcs[12]).is_err());
    assert!(compiler.compile(funcs[13]).is_err());
    for &pc in &funcs[4..6] {
        let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
            panic!("expected paired ABI read")
        };
        assert_eq!(body.paired_reads.len(), 1);
    }
    let mut trace = vec![];
    let CompiledRange::Fixed(body) = compiler
        .compile_traced(funcs[6], |s, e| trace.push((s, format!("{e:#}"))))
        .unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("expected relayed contract")
    };
    assert!(body.input_contract.unwrap().callers[0].via_stub.is_some());
    assert!(compiler.compile(funcs[7]).is_err());
    let [exp_pc, vt_pc, hidden_pc, _anchor_pc] = [funcs[0], funcs[1], funcs[2], funcs[3]];

    assert!(a.is_indirect_entry(exp_pc));
    assert!(a.is_indirect_entry(vt_pc));
    assert!(!a.is_indirect_entry(hidden_pc));

    let CompiledRange::Fixed(body) = compiler.compile(vt_pc).unwrap() else {
        panic!("expected Fixed conditional SSA for vtable_fifth");
    };
    assert!(
        !body.paired_reads.is_empty(),
        "vtable_fifth must be conditional"
    );
    assert_eq!(body.fragment.retained, 0);
    let contract = body.input_contract.as_ref().expect("input contract");
    assert_eq!(contract.blocker, None);
    assert_eq!(contract.minimum_slots, 5);

    assert!(
        compiler.compile(exp_pc).is_err(),
        "public export must keep public entry gate"
    );
    assert!(
        compiler.compile(hidden_pc).is_err(),
        "unreferenced hidden_fifth must remain rejected"
    );
}

#[test]
fn rbp_indexed_frame_and_indirect_tail_relocation() {
    use volcanica::codegen::framed::RangeCompiler;
    let dir = tempfile::tempdir().unwrap();
    let run = |tool: &str, args: &[&str]| {
        assert!(
            Command::new(tool)
                .current_dir(dir.path())
                .args(args)
                .status()
                .unwrap()
                .success()
        )
    };
    fs::write(
        dir.path().join("idx.s"),
        r#"
.text
.macro index_home name,off,step,read=0,ptr=0
.globl \name
.seh_proc \name
\name:
movq %rbx,16(%rsp)
pushq %rdi
.seh_pushreg %rdi
pushq %r15
.seh_pushreg %r15
pushq %rbp
.seh_pushreg %rbp
movq %rsp,%rbp
subq $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,72
.seh_endprologue
movl $\step,%r15d
xorl %edi,%edi
test %ecx,%ecx
je .Lskip\@
movq %r15,%rdi
.Lskip\@:
movb $1,\off(%rsp,%rdi)
addq %r15,%rdi
movb $2,\off(%rsp,%rdi)
.if \read
movzbl 64(%rsp),%eax
.endif
.if \ptr
leaq \ptr(%rsp),%rcx
call *%rdx
.endif
movq 72(%rsp),%rbx
addq $32,%rsp
popq %rbp
popq %r15
popq %rdi
ret
.seh_endproc
.endm
index_home bounded_home,64,1
index_home clobber_save,64,4
index_home clobber_return,63,1
index_home exceed_home,94,1
index_home unproved_read,64,1,1
index_home indexed_buffer,64,1,0,64
index_home indexed_return_ptr,64,1,0,56
index_home indexed_save_ptr,64,1,0,72

.macro guard_return name,mode
.globl \name
.seh_proc \name
\name:
testq %rcx,%rcx
je .Lret\@
.if \mode
movq %rbx,8(%rsp)
.endif
pushq %rsi
.seh_pushreg %rsi
subq $32,%rsp
.seh_stackalloc 32
.if \mode
.seh_savereg %rbx,48
.endif
.seh_endprologue
movq %rcx,%rsi
call *%rdx
.if \mode
movq %rsi,%rbx
.if \mode != 2
movq 48(%rsp),%rbx
.endif
.endif
.if \mode == 3
addq $24,%rsp
.else
addq $32,%rsp
.endif
.if \mode == 4
popq %rdi
.else
popq %rsi
.endif
.Lret\@:
ret
.seh_endproc
.endm
guard_return fast_return,0
guard_return saved_fast_return,1
guard_return missing_slow_restore,2
guard_return short_slow_release,3
guard_return wrong_slow_pop,4

.globl rbp_indexed_ok
.seh_proc rbp_indexed_ok
rbp_indexed_ok:
pushq %rbp
.seh_pushreg %rbp
subq $64,%rsp
.seh_stackalloc 64
leaq 64(%rsp),%rbp
.seh_setframe %rbp,64
.seh_endprologue
movl $1,-32(%rbp)
movl $2,-28(%rbp)
movl $3,-24(%rbp)
movl $4,-20(%rbp)
xorl %eax,%eax
cmpq $3,%rcx
ja 1f
movl -32(%rbp,%rcx,4),%eax
1:
addq $64,%rsp
popq %rbp
ret
.seh_endproc

.p2align 4
.globl indirect_tail_ok
.seh_proc indirect_tail_ok
indirect_tail_ok:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movq %rdx,%rax
addq $40,%rsp
jmp *%rax
.seh_endproc
"#,
    )
    .unwrap();
    run("as", &["-o", "idx.o", "idx.s"]);
    run(
        "ld",
        &[
            "-shared",
            "--export-all-symbols",
            "-e",
            "0",
            "-o",
            "idx.dll",
            "idx.o",
        ],
    );
    let bytes = fs::read(dir.path().join("idx.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let compiler = RangeCompiler::new(&a).unwrap();
    for name in [
        "clobber_save",
        "clobber_return",
        "exceed_home",
        "unproved_read",
        "indexed_return_ptr",
        "indexed_save_ptr",
        "missing_slow_restore",
        "short_slow_release",
        "wrong_slow_pop",
    ] {
        let mut tr = vec![];
        let got = compiler.compile_traced(entry(name), |s, e| tr.push(format!("{s}: {e:#}")));
        assert!(got.is_err(), "{name} {tr:?}");
        assert!(
            tr.iter().any(|s| s.starts_with("relocation retry")),
            "{name} {tr:?}"
        );
    }
    for name in [
        "rbp_indexed_ok",
        "indirect_tail_ok",
        "bounded_home",
        "indexed_buffer",
        "fast_return",
        "saved_fast_return",
    ] {
        let pc = entry(name);
        let mut trace = vec![];
        let body = compiler
            .compile_traced(pc, |s, e| trace.push(format!("{s}: {e:#}")))
            .unwrap_or_else(|e| panic!("{name}: {e:#} {trace:?}"));
        if matches!(
            name,
            "bounded_home" | "indexed_buffer" | "fast_return" | "saved_fast_return"
        ) {
            let volcanica::codegen::framed::CompiledRange::Fixed(result) = body else {
                panic!("expected fixed frame for {name}");
            };
            assert_eq!(
                result.paired_call_reads.iter().any(|r| r.opaque_barrier),
                name == "indexed_buffer"
            );
        }
        let target = pc + a.map().headers.image_size.next_multiple_of(65536);
        let out = compiler
            .structural_image()
            .lift(pc)
            .unwrap()
            .relocate(target)
            .unwrap();
        compiler.verify_relocation_slots(pc, &out).unwrap();
    }
}

#[test]
fn gap_leaf_tail_and_nonlocal_atomic_relocation() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let run = |tool: &str, args: &[&str]| {
        let out = Command::new(tool)
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{tool} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    fs::write(
        dir.path().join("gap_atomic.s"),
        r#".text
.p2align 4
.globl adapter_target
.seh_proc adapter_target
adapter_target:
.seh_endprologue
movq %rcx,%rax
ret
.seh_endproc

.p2align 4
.globl adapter_stack
.seh_proc adapter_stack
adapter_stack:
.seh_endprologue
movq 40(%rsp),%rax
ret
.seh_endproc

.macro adapter name,target
.p2align 4
.globl \name
\name:
leaq 8(%rcx),%rcx
.byte 0xe9
.long \target - . - 4
.endm
adapter pass_register,adapter_target
adapter need_stack,adapter_stack
.p2align 4
.globl pass_thunk
pass_thunk:
.byte 0xe9
.long adapter_target - . - 4
.p2align 4
.globl pass_callback
pass_callback:
leaq 8(%rdx),%rdx
jmp *%rcx

.p2align 4
.globl gap_leaf_tail_ok
.seh_proc gap_leaf_tail_ok
gap_leaf_tail_ok:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movq %rdx,%r9
addq $40,%rsp
.byte 0xe9
.long gap_e9_thunk - . - 4
.seh_endproc

.p2align 4
.globl gap_leaf_tail_bad
.seh_proc gap_leaf_tail_bad
gap_leaf_tail_bad:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
addq $40,%rsp
.byte 0xe9
.long gap_bad_leaf - . - 4
.seh_endproc

.p2align 4
gap_e9_thunk:
.byte 0xe9
.long gap_cfg_leaf - . - 4

.p2align 4
gap_cfg_leaf:
movq %rcx,%rax
testq %rcx,%rcx
je 1f
lock decl (%rcx)
1:
jmp *%r9

.p2align 4
gap_bad_leaf:
movq 40(%rsp),%rax
ret

.p2align 4
.globl nonlocal_atomic_ok
.seh_proc nonlocal_atomic_ok
nonlocal_atomic_ok:
pushq %rsi
.seh_pushreg %rsi
subq $48,%rsp
.seh_stackalloc 48
.seh_endprologue
movq %rcx,%rsi
movq $1,32(%rsp)
testq %rdx,%rdx
je 1f
movq $2,32(%rsp)
1:
lock decl (%rsi)
movq 32(%rsp),%rax
addq $48,%rsp
popq %rsi
ret
.seh_endproc
"#,
    )
    .unwrap();
    run("as", &["-o", "gap_atomic.o", "gap_atomic.s"]);
    run(
        "ld",
        &[
            "-shared",
            "--export-all-symbols",
            "-e",
            "0",
            "-o",
            "gap_atomic.dll",
            "gap_atomic.o",
        ],
    );
    let bytes = fs::read(dir.path().join("gap_atomic.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let compiler = RangeCompiler::new(&a).unwrap();
    for name in ["pass_register", "pass_thunk"] {
        let pc = entry(name);
        assert!(a.map().lookup(pc).is_none());
        assert!(volcanica::codegen::framed::compile_with_boundaries(&a, pc, 4).is_err());
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        let Ok(CompiledRange::Independent(body, None)) = result else {
            panic!("{name} {trace:?}");
        };
        assert!(body.stack_accesses.is_empty());
        assert!(body.unwind_bytes.is_empty());
        assert_eq!(body.tails[0].target_rva, entry("adapter_target"));
        assert!(body.tails[0].required.is_empty());
    }
    assert!(compiler.compile(entry("pass_callback")).is_err());
    assert!(compiler.compile(entry("need_stack")).is_err());
    let ok_pc = entry("gap_leaf_tail_ok");
    let CompiledRange::Fixed(ok_body) = compiler.compile(ok_pc).expect("gap_leaf_tail_ok") else {
        panic!("expected Fixed SSA for gap_leaf_tail_ok");
    };
    assert!(ok_body.paired_reads.is_empty());
    assert!(ok_body.paired_call_reads.is_empty());

    let bad_pc = entry("gap_leaf_tail_bad");
    assert!(
        compiler.compile(bad_pc).is_err(),
        "gap leaf reading [rsp+40] must be rejected"
    );

    let atomic_pc = entry("nonlocal_atomic_ok");
    compiler.compile(atomic_pc).expect("nonlocal_atomic_ok");
}

#[test]
fn relocation_checks_closed_image_switch_and_every_slot() {
    use volcanica::codegen::framed::RangeCompiler;
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("switch.s"),
        r#"
.text
.macro dispatch name, leak
.p2align 4
.globl \name
.seh_proc \name
\name:
movq %rsp,%r11
movq %rbx,8(%r11)
pushq %rdi
.seh_pushreg %rdi
subq $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
leaq 32(%rsp),%rcx
call *%rdx
movl 32(%rsp),%ecx
cmpl $2,%ecx
ja 3f
movl %ecx,%eax
lea __ImageBase(%rip),%rcx
.byte 0x8b,0x84,0x81
.rva 4f
add %rcx,%rax
jmp *%rax
1:
.if \leak == 1
movq %rax,%rdx
.elseif \leak >= 2
.if \leak != 4
testl %edx,%edx
.endif
je 5f
movl $1,%eax
jmp 6f
5:
.if \leak == 3
movq %rax,%rdx
.endif
movl $2,%eax
6:
.endif
xor %eax,%eax
testl %eax,%eax
leaq 48(%rsp),%r11
movq 16(%r11),%rbx
movq %r11,%rsp
popq %rdi
ret
2:
movl $42,%eax
testl %eax,%eax
leaq 48(%rsp),%r11
movq 16(%r11),%rbx
movq %r11,%rsp
popq %rdi
ret
3:
movl $-1,%eax
testl %eax,%eax
leaq 48(%rsp),%r11
movq 16(%r11),%rbx
movq %r11,%rsp
popq %rdi
ret
.p2align 2
4:
.rva 1b,2b,1b
.seh_endproc
.endm
dispatch checked,0
dispatch live,1
dispatch split,2
dispatch read_in_arm,3
dispatch stale_flags,4
"#,
    )
    .unwrap();
    for (tool, args) in [
        ("as", &["-o", "switch.o", "switch.s"][..]),
        (
            "ld",
            &["-shared", "-e", "0", "-o", "switch.dll", "switch.o"][..],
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
    let bytes = fs::read(dir.path().join("switch.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (n, row) in a.map().functions.iter().enumerate() {
        let pc = row.range.begin_rva;
        let dest = pc + a.map().headers.image_size.next_multiple_of(65536);
        let mut out = compiler
            .structural_image()
            .lift(pc)
            .unwrap()
            .relocate(dest)
            .unwrap();
        if matches!(n, 0 | 2) {
            compiler.verify_relocation_slots(pc, &out).unwrap();
            let mut trace = vec![];
            let body = compiler
                .compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))))
                .unwrap_or_else(|e| panic!("{e:#} {trace:?}"));
            let volcanica::codegen::framed::CompiledRange::Fixed(body) = body else {
                panic!("missing fixed switch")
            };
            assert!(body.paired_call_reads.iter().any(|r| r.opaque_barrier));
            let end = out.bytes.len();
            out.bytes[end - 4] ^= 1;
            assert!(compiler.verify_relocation_slots(pc, &out).is_err());
        } else {
            assert!(compiler.verify_relocation_slots(pc, &out).is_err());
            assert!(compiler.compile(pc).is_err());
        }
    }
    assert_eq!(a.map().functions.len(), 5);
}

#[test]
fn section_leaf_requires_independent_evidence_and_exact_padding() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    for (other, pad, expected) in [
        (true, 0xcc, true),
        (false, 0xcc, false),
        (true, 0x91, false),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let src = format!(
            r#"
.text
leaf:
movq %rcx,8(%rsp)
cmpq $0,8(%rsp)
je 1f
movq 8(%rsp),%rax
cmpl $0,56(%rax)
je 2f
1: xor %eax,%eax
jmp 3f
2: movq 8(%rsp),%rax
movq (%rax),%rax
3: ret
.byte {pad}
.p2align 4,0xcc
.macro caller name
.globl \name
.seh_proc \name
\name:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call leaf
addq $40,%rsp
ret
.seh_endproc
.endm
caller primary
.if {other}
caller secondary
.endif
"#,
            other = u8::from(other)
        );
        fs::write(dir.path().join("leaf.s"), src).unwrap();
        for (tool, args) in [
            ("as", &["-o", "leaf.o", "leaf.s"][..]),
            (
                "ld",
                &[
                    "-shared",
                    "--export-all-symbols",
                    "-e",
                    "0",
                    "-o",
                    "leaf.dll",
                    "leaf.o",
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
        let bytes = fs::read(dir.path().join("leaf.dll")).unwrap();
        let analyzer = Analyzer::new(&bytes).unwrap();
        let pc = *analyzer
            .map()
            .exports
            .iter()
            .find(|(_, v)| v.iter().any(|n| n == "primary"))
            .unwrap()
            .0;
        let compiler = RangeCompiler::new(&analyzer).unwrap();
        let mut trace = Vec::new();
        let body = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
        assert_eq!(body.is_ok(), expected, "other {other} pad {pad} {trace:?}");
        if let Ok(body) = body {
            let CompiledRange::Fixed(body) = body else {
                panic!("expected a proved section start")
            };
            let witness = body.landing_evidence.values().next().unwrap();
            assert!(witness.corroborating_edge.is_some());
            assert_eq!(
                witness.target,
                analyzer.map().headers.section(witness.target).unwrap().rva
            );
            compiler
                .verify_relocation_slots(pc, &body.fragment)
                .unwrap();
        }
    }
}

fn crt_fixture() -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let run = |tool: &str, args: &[&str]| {
        assert!(
            Command::new(tool)
                .current_dir(dir.path())
                .args(args)
                .status()
                .unwrap()
                .success()
        )
    };
    fs::write(
        dir.path().join("crt.def"),
        "LIBRARY api-ms-win-crt-runtime-l1-1-0.dll\nEXPORTS\n_exit\n_cexit\n_seh_filter_exe\n",
    )
    .unwrap();
    run("dlltool", &["-d", "crt.def", "-l", "crt.a"]);
    fs::write(
        dir.path().join("stdio.def"),
        "LIBRARY api-ms-win-crt-stdio-l1-1-0.dll\nEXPORTS\nfflush\nfprintf\n",
    )
    .unwrap();
    run("dlltool", &["-d", "stdio.def", "-l", "stdio.a"]);

    fs::write(
        dir.path().join("seh.def"),
        "LIBRARY VCRUNTIME140.dll\nEXPORTS\n__C_specific_handler\n__CxxFrameHandler3\n_CxxThrowException\n",
    )
    .unwrap();
    run("dlltool", &["-d", "seh.def", "-l", "seh.a"]);
    fs::write(
        dir.path().join("unwind.def"),
        "LIBRARY KERNEL32.dll\nEXPORTS\nRtlUnwindEx\nLeaveCriticalSection\n",
    )
    .unwrap();
    run("dlltool", &["-d", "unwind.def", "-l", "unwind.a"]);
    fs::write(
        dir.path().join("fh4.def"),
        "LIBRARY VCRUNTIME140_1.dll\nEXPORTS\n__CxxFrameHandler4\n",
    )
    .unwrap();
    run("dlltool", &["-d", "fh4.def", "-l", "fh4.a"]);
    fs::write(
        dir.path().join("contracts.s"),
        r#"
.text
.macro finish label,callee
.globl \label
.seh_proc \label
\label:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %ecx,%ecx
jne 1f
addq $40,%rsp
ret
1: call \callee
nop
.seh_endproc
.endm
finish leave_process,_exit
finish cleanup_only,_cexit

.macro delayed_vector name,slot
.globl \name
.seh_proc \name
\name:
sub $56,%rsp
.seh_stackalloc 56
movupd %xmm6,32(%rsp)
.seh_savexmm %xmm6,\slot
.seh_endprologue
xorps %xmm6,%xmm6
movups 32(%rsp),%xmm6
add $56,%rsp
ret
.seh_endproc
.endm
delayed_vector packed_save,32
delayed_vector wrong_packed_slot,16

.macro divided_frame name,bad
.globl \name
.seh_proc \name
\name:
movq %rcx,8(%rsp)
pushq %r13
.seh_pushreg %r13
subq $48,%rsp
.seh_stackalloc 48
movq %rdx,%rax
cqo
movq %rcx,%r10
.if \bad == 1
xorl %edx,%edx
.endif
idivq 8(%r10)
testq %rdx,%rdx
je .Lsave\@
addq $48,%rsp
popq %r13
ret
.Lsave\@:
.if \bad == 2
movq %rax,%rbx
.endif
movq %rbx,32(%rsp)
.seh_savereg %rbx,32
.seh_endprologue
movq %rax,%rbx
addq %rbx,%rax
movq 32(%rsp),%rbx
addq $48,%rsp
popq %r13
ret
.seh_endproc
.endm
divided_frame early_remainder,0
divided_frame changed_dividend,1
divided_frame changed_save,2

.macro delayed_after_call name,clobber
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
call *__imp__cexit(%rip)
.if \clobber
xor %ebx,%ebx
.endif
mov %rbx,48(%rsp)
.seh_savereg %rbx,48
.seh_endprologue
xor %ebx,%ebx
mov 48(%rsp),%rbx
add $40,%rsp
ret
.seh_endproc
.endm
delayed_after_call late_after_call,0
delayed_after_call late_clobber,1
.macro forwarding label,callee
.globl \label
.seh_proc \label
\label:
mov %rbx,8(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
mov %rcx,%rbx
mov 48(%rsp),%rbx
addq $40,%rsp
.byte 0xe9
.long \label\()_wrapper - . - 4
.seh_endproc
.seh_proc \label\()_wrapper
\label\()_wrapper:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
addq $40,%rsp
rex.W jmp *__imp_\callee(%rip)
.seh_endproc
.endm
forwarding flush_tail,fflush
forwarding variadic_tail,fprintf

.macro working label,slot
.globl \label
.seh_proc \label
\label:
push %rbp
.seh_pushreg %rbp
mov %rsp,%rbp
sub $80,%rsp
.seh_stackalloc 80
.seh_endprologue
mov %rcx,\slot(%rbp)
mov \slot(%rbp),%rax
add $80,%rsp
pop %rbp
ret
.seh_endproc
.endm
working stack_copy,-32
working return_write,8

.macro query label,restore_early
.globl \label
.seh_proc \label
\label:
mov %rbx,16(%rsp)
push %rdi
.seh_pushreg %rdi
sub $16,%rsp
.seh_stackalloc 16
.seh_savereg %rbx,40
.seh_endprologue
.if \restore_early
mov 40(%rsp),%rbx
.endif
mov $1,%eax
xor %ecx,%ecx
cpuid
bt $27,%ecx
jnc 1f
xor %ecx,%ecx
xgetbv
1:
.if !\restore_early
mov 40(%rsp),%rbx
.endif
add $16,%rsp
pop %rdi
ret
.seh_endproc
.endm
query cpu_features,0

.macro init_slot label,slot
.globl \label
.seh_proc \label
\label:
push %rbx
.seh_pushreg %rbx
sub $48,%rsp
.seh_stackalloc 48
mov callback_slot(%rip),%rax
mov %rax,\slot(%rsp)
.seh_endprologue
xor %eax,%eax
add $48,%rsp
pop %rbx
ret
.seh_endproc
.endm
init_slot init_local,40
init_slot init_saved,48
init_slot init_return,56

.macro argument_base label,reg
.globl \label
.seh_proc \label
\label:
push %\reg
.seh_pushreg %\reg
sub $32,%rsp
.seh_stackalloc 32
lea 48(%rdx),%rbp
.seh_endprologue
mov (%rbp),%eax
add $32,%rsp
pop %\reg
ret
.seh_endproc
.endm
argument_base init_base,rbp
argument_base init_unsaved,rbx

.p2align 4
.globl import_adapter
import_adapter:
leaq callback_slot(%rip),%rcx
jmp *__imp_fflush(%rip)

.macro slot_caller name,callee,write
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %rcx,%rcx
jnz 1f
movnti %eax,(%rdx)
.if \write == 2
mov %r9,32(%rsp)
call \callee
.endif
jmp 2f
1:
.if \write
mov %r9,32(%rsp)
.endif
call \callee
2:
add $40,%rsp
ret
.seh_endproc

.seh_proc \callee
\callee:
push %rdi
.seh_pushreg %rdi
.seh_endprologue
mov %rcx,%rdi
mov 48(%rsp),%rax
mov %rdx,%rcx
rep stosw
pop %rdi
ret
.seh_endproc
.endm
slot_caller slot_init,slot_fill,1
slot_caller slot_missing,slot_bad,0
slot_caller slot_extra,slot_hidden,2

.macro frame_query label,slot
.globl \label
.seh_proc \label
\label:
mov %rbx,16(%rsp)
push %rbp
.seh_pushreg %rbp
mov %rsp,%rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,56
.seh_endprologue
xor %eax,%eax
xor %ecx,%ecx
cpuid
mov %eax,\slot(%rbp)
mov 56(%rsp),%rbx
add $32,%rsp
pop %rbp
ret
.seh_endproc
.endm
frame_query query_local,-8
frame_query query_return,8

.macro repeat_capture label,leak
.globl \label
.seh_proc \label
\label:
mov %rsp,%rax
mov %rdi,8(%rax)
sub $40,%rsp
.seh_stackalloc 40
.seh_savereg %rdi,48
.seh_endprologue
.if \leak
mov %rax,%rdi
.else
mov %rcx,%rdi
.endif
mov %rdx,%rax
mov %r8,%rcx
rep stosw
mov 48(%rsp),%rdi
add $40,%rsp
ret
.seh_endproc
.endm
repeat_capture captured_fill,0
repeat_capture captured_overwrite,1
query clobbered_rbx,1
.globl unsaved_rbx
.seh_proc unsaved_rbx
unsaved_rbx:
.seh_endprologue
cpuid
ret
.seh_endproc

.macro bit_memory name,mode
.globl \name
.seh_proc \name
\name:
movq %rbx,16(%rsp)
subq $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,56
.seh_endprologue
.if \mode == 0
btsl $10,16(%rcx)
btrl $22,16(%rcx)
.elseif \mode == 1
btsl %edx,16(%rcx)
.else
btrl $10,40(%rsp)
.endif
setc %al
movq 56(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc
.endm
bit_memory immediate_bits,0
bit_memory variable_bits,1
bit_memory return_bit,2

.globl device_effects
.seh_proc device_effects
device_effects:
.seh_endprologue
inb %dx,%al
outw %ax,%dx
sfence
mfence
hlt
ret
.seh_endproc

.globl sample_counter
.seh_proc sample_counter
sample_counter:
.seh_endprologue
rdpmc
ret
.seh_endproc

.globl bad_counter_frame
.seh_proc bad_counter_frame
bad_counter_frame:
.seh_endprologue
rdpmc
mov (%rsp),%rax
ret
.seh_endproc

.globl stream_external
.seh_proc stream_external
stream_external:
.seh_endprologue
movnti %rax,(%rcx)
movntdq %xmm1,16(%rcx)
sfence
ret
.seh_endproc

.globl stream_indexed
.seh_proc stream_indexed
stream_indexed:
.seh_endprologue
movntps %xmm1,-16(%rcx,%rdx,2)
sfence
ret
.seh_endproc

.macro wide_stream name,src,reg,restore
.globl \name
.seh_proc \name
\name:
pushq %rbx
.seh_pushreg %rbx
.seh_endprologue
vmovups (\src),\reg
vmaxps 64(\src),\reg,\reg
vmovntps \reg,(%rcx,%r8)
popq \restore
vzeroupper
ret
.seh_endproc
.endm
wide_stream stream_ymm,%rdx,%ymm1,%rbx
wide_stream stream_zmm,%rdx,%zmm2,%rbx
wide_stream stream_stack,%rsp,%ymm1,%rbx
wide_stream stream_nonvolatile,%rdx,%zmm6,%rbx
wide_stream stream_bad_pop,%rdx,%ymm1,%rsi

.globl stream_frame_index
.seh_proc stream_frame_index
stream_frame_index:
.seh_endprologue
movntps %xmm1,(%rcx,%rbp)
ret
.seh_endproc

.globl stream_return
.seh_proc stream_return
stream_return:
.seh_endprologue
movnti %rax,(%rsp)
ret
.seh_endproc

.globl device_bad_return
.seh_proc device_bad_return
device_bad_return:
.seh_endprologue
inl %dx,%eax
mov (%rsp),%rax
ret
.seh_endproc

.macro software_exit name,vector
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %ecx,%ecx
je 1f
int $\vector
1: xor %eax,%eax
add $40,%rsp
ret
.seh_endproc
.endm
software_exit fast_fail,0x29
software_exit other_interrupt,0x28

.macro recurse_at name,offset
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %ecx,%ecx
je 1f
dec %ecx
call \name+\offset
1: test %eax,%eax
jne 2f
int $0x29
2: add $40,%rsp
ret
.seh_endproc
.endm
recurse_at recursive_entry,0
recurse_at recursive_interior,4

.seh_proc wrapper_helper
wrapper_helper:
.seh_endprologue
xor %eax,%eax
ret
.seh_endproc

.macro home_relay name,allocation,release,offset
.globl \name
.seh_proc \name
\name:
sub $\allocation,%rsp
.seh_stackalloc \allocation
.seh_endprologue
mov %rcx,%r9
call wrapper_helper
mov %r9,%rcx
add $\release,%rsp
jmp 1f
.seh_endproc
.seh_proc home_\name
home_\name:
1: sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov \offset(%rsp),%rax
test %ecx,%ecx
je 2f
int $0x29
2: add $40,%rsp
ret
.seh_endproc
.endm
home_relay relay_valid,40,40,48
home_relay relay_bad_release,40,32,48
home_relay relay_no_shadow,8,8,48
home_relay relay_return,40,40,40
home_relay relay_extra,40,40,80

.globl trailing_fault
.seh_proc trailing_fault
trailing_fault:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %ecx,%ecx
je 1f
add $40,%rsp
ret
1: ud2
int3
.seh_endproc

.macro packed name,pop,delta,tail=0
.p2align 4
.seh_proc anchor_\name
anchor_\name:
.seh_endprologue
ret
.seh_endproc
.fill 3,1,0xcc
.if \tail == 1
jmp fflush
.elseif \tail == 2
jmp no_import
.else
movl $1,%eax
ret
.endif
.p2align 2,0xcc
.Lleaf_\name:
.byte 0xc2
.short \pop
int3
.globl \name
.seh_proc \name
\name:
pushq %rbx
.seh_pushreg %rbx
subq $32,%rsp
.seh_stackalloc 32
.seh_endprologue
call .Lleaf_\name+\delta
addq $32,%rsp
popq %rbx
ret
.seh_endproc
.endm
packed leaf_ok,0,0

.macro argument_pair name,base,delta
.p2align 4
.seh_proc left_\name
left_\name:
.seh_endprologue
ret
.seh_endproc
.p2align 2,0xcc
xor %r8d,%r8d
mov $255,%r9d
lea 38(%r8),%edx
rex.W jmp *312(%rcx)
.Larg_\name:
xor %r8d,%r8d
mov $255,%r9d
lea 39(%r8),%edx
rex.W jmp *312(\base)
.globl \name
.seh_proc \name
\name:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call .Larg_\name+\delta
addq $40,%rsp
ret
.seh_endproc
.endm
argument_pair args_ok,%rcx,0
argument_pair args_stack,%rsp,0
argument_pair args_inside,%rcx,1

.macro padded_entry name,opcode,long=0
.p2align 4,0xcc
.if \long
.fill 22,1,0xcc
.byte 0x66,0x66,0x0f,\opcode,0x84,0x00,0x00,0x00,0x00,0x00
.else
.fill 6,1,0xcc
.byte 0x66,0x66,0x66,\opcode,0x66,0x66,0x66,0x90,0x66,0x90
.endif
.Lhelper\@:
mov %rcx,8(%rsp)
mov 8(%rsp),%rax
ret
.p2align 4,0xcc
.globl \name
.seh_proc \name
\name:
.byte 0x48,0x53
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.byte 0x66,0x66,0x90
call .Lhelper\@
add $32,%rsp
.byte 0x48,0x5b
ret
.seh_endproc
.endm
padded_entry padded_ok,0x90
padded_entry padded_bad,0x91
padded_entry anchored_nop,0x1f,1
padded_entry anchored_bad,0x10,1

packed leaf_pop,8,0
packed leaf_interior,0,1
packed leaf_thunk,0,0,1
packed leaf_bad_thunk,0,0,2
no_import:
jmp *fixture_cookie(%rip)

.macro relay name,pop,single=0
.p2align 4
.seh_proc left_\name
left_\name:
.seh_endprologue
ret
.seh_endproc
.fill 3,1,0xcc
.Lrelay_\name:
.byte 0xe9
.long .Ldestination_\name - . - 4
.fill 3,1,0xcc
xor %eax,%eax
ret
int3
.seh_proc middle_\name
middle_\name:
.seh_endprologue
ret
.seh_endproc
.fill 3,1,0xcc
.if !\single
xor %eax,%eax
ret
int3
.endif
.Ldestination_\name:
.if \single
xor %eax,%eax
.if \pop
ret $\pop
.else
ret
.endif
.else
.byte 0xc2
.short \pop
.endif
int3
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call .Lrelay_\name
add $40,%rsp
ret
.seh_endproc
.endm
relay relay_ok,0
relay relay_pop,8
relay relay_single,0,1
relay relay_single_pop,8,1

.macro table_return variant
.if \variant >= 6
add $32,%rsp
pop %rbp
.else
add $40,%rsp
.endif
ret
.endm
.macro chained_table label,extra,reload=0
.p2align 8,0xcc
.globl \label
\label:
.if \reload >= 6
mov %edx,16(%rsp)
push %rbp
mov %rsp,%rbp
sub $32,%rsp
.else
sub $40,%rsp
.endif
.if \reload >= 4
test %ecx,%ecx
jne 4f
xor %eax,%eax
table_return \reload
4:
lea __ImageBase(%rip),%r8
\label\()_child:
.if \reload == 5
xor %r8d,%r8d
.endif
mov %ecx,%eax
cmp $3,%eax
ja 3f
.byte 0x41,0x0f,0xb6,0x84,0x00
.rva \label\()_table+12
.byte 0x41,0x8b,0x8c,0x80
.rva \label\()_table
add %r8,%rcx
jmp *%rcx
.else
.if \reload == 3
.globl exposed_guard
exposed_guard:
.endif
mov %ecx,%eax
cmp $2,%eax
ja 3f
.if \reload
cdqe
lea __ImageBase(%rip),%rcx
.byte 0x8b,0x8c,0x81
.rva \label\()_table
.if \reload == 2
lea __ImageBase+1(%rip),%rax
.else
lea __ImageBase(%rip),%rax
.endif
add %rax,%rcx
jmp *%rcx
.else
lea __ImageBase(%rip),%rcx
.byte 0x8b,0x84,0x81
.rva \label\()_table
add %rcx,%rax
jmp *%rax
.endif
.endif
1:
xor %eax,%eax
table_return \reload
2:
mov $9,%eax
table_return \reload
3:
mov $-1,%eax
table_return \reload
.p2align 2
\label\()_table:
.rva 1b,2b,1b
.if \reload >= 4
.byte 0,1,2,0
.endif
.if \extra
.long 0
.endif
\label\()_end:
.section .xdata
.p2align 2
\label\()_info:
.if \reload >= 6
.byte 1,12,2,0,12,0x32,5
.if \reload == 6
.byte 0x50
.else
.byte 0x30
.endif
.else
.byte 1,4,1,0,4,0x42,0,0
.endif
\label\()_chain:
.byte 0x21,0,0,0
.if \reload >= 4
.rva \label,\label\()_child,\label\()_info
.section .pdata
.rva \label,\label\()_child,\label\()_info
.rva \label\()_child,\label\()_table,\label\()_chain
.else
.rva \label,\label\()_table,\label\()_info
.section .pdata
.rva \label,\label\()_table,\label\()_info
.endif
.rva \label\()_table,\label\()_end,\label\()_chain
.text
.endm
chained_table exact_table,0
chained_table extra_word,1
chained_table reload_ok,0,1
chained_table reload_bad,0,2
chained_table reload_exposed,0,3
chained_table inherited_table,0,4
chained_table clobbered_table,0,5
chained_table pushed_table,0,6
chained_table wrong_push_table,0,7

.macro captured name,disp,kill
.globl \name
.seh_proc \name
\name:
movq %rdx,16(%rsp)
movq %rsp,%rax
subq $40,%rsp
.seh_stackalloc 40
.if \kill
xor %eax,%eax
.endif
movq %rbx,\disp(%rax)
.seh_savereg %rbx,32
.seh_endprologue
movq %rcx,%rbx
movl %ebx,%eax
movq 32(%rsp),%rbx
addq $40,%rsp
ret
.seh_endproc
.endm
captured captured_ok,-8,0
captured captured_wrong_slot,-16,0
captured captured_killed,-8,1
captured captured_return,0,0

.globl aligned_fault
.seh_proc aligned_fault
aligned_fault:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %ecx,%ecx
je 1f
jmp 2f
.byte 0x0f,0x1f,0x40,0x00
1: xor %eax,%eax
add $40,%rsp
ret
2: ud2
.seh_endproc

.macro protected label,callee,offset
.globl \label
.seh_proc \label
\label:
mov %rbx,8(%rsp)
mov %rsi,16(%rsp)
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,\offset
.seh_savereg %rsi,72
.seh_endprologue
1: test %ecx,%ecx
jne 3f
2: xor %eax,%eax
mov 64(%rsp),%rbx
mov 72(%rsp),%rsi
add $48,%rsp
pop %rdi
ret
3: call \callee
nop
.seh_handler __C_specific_handler,@except
.seh_handlerdata
.long 1
.rva 1b
.rva 2b
.long 1
.rva 2b
.text
.seh_endproc
.endm
protected process_stop,_exit,64
protected cleanup_returns,_cexit,64
protected wrong_save,_exit,80

.macro dispatch_save name,local,slot
.globl \name
.seh_proc \name
\name:
.if \local
mov %rdx,16(%rsp)
mov %rsp,%rax
sub $56,%rsp
.seh_stackalloc 56
mov %rbx,-8(%rax)
.else
mov %rbx,8(%rsp)
mov %rdx,16(%rsp)
sub $56,%rsp
.seh_stackalloc 56
.endif
.seh_savereg %rbx,\slot
.seh_endprologue
1: mov (%rcx),%ebx
mov %ebx,%eax
2: jmp 4f
3: xor %eax,%eax
4:
.if \local
mov 48(%rsp),%rbx
.else
mov 64(%rsp),%rbx
.endif
add $56,%rsp
ret
.seh_handler __C_specific_handler,@except
.seh_handlerdata
.long 1
.rva 1b,2b
.long 1
.rva 3b
.text
.seh_endproc
.endm
dispatch_save c_home,0,64
dispatch_save c_home_wrong,0,72
dispatch_save c_local,1,48
dispatch_save c_local_wrong,1,40

.macro c_cleanup name,kind
.globl \name
.seh_proc \name
\name:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
movl $4,32(%rsp)
1:
movl (%rcx),%eax
2:
jmp 4f
.if \kind==0
jmp 4f
.elseif \kind==1
movl 32(%rsp),%eax
addl $5,%eax
movl %eax,32(%rsp)
.elseif \kind==2
.byte 0xeb,1
.elseif \kind==3
movl 56(%rsp),%eax
incl %eax
movl %eax,56(%rsp)
.elseif \kind==4
movl 4f(%rip),%eax
movl %eax,32(%rsp)
.elseif \kind==5
call _cexit
jmp 4f
.elseif \kind==6
jmp *%rax
.elseif \kind==7
movl 32(%rsp,%rcx,4),%eax
movl %eax,32(%rsp)
.elseif \kind==8
movl %eax,32(%rsp)
.byte 0x0f
.elseif \kind==9
movl 32(%rsp),%eax
incl %eax
movl %eax,32(%rsp)
.elseif \kind==10
movl 32(%rsp),%eax
addl $5,%eax
movl %eax,36(%rsp)
.endif
3: xorl %eax,%eax
4: add $56,%rsp
ret
.seh_handler __C_specific_handler,@except
.seh_handlerdata
.long 1
.rva 1b,2b
.long 1
.rva 3b
.text
.seh_endproc
.endm
c_cleanup c_gap_jmp,0
c_cleanup c_gap_local,1
c_cleanup c_gap_mid,2
c_cleanup c_gap_return,3
c_cleanup c_gap_rip,4
c_cleanup c_gap_call,5
c_cleanup c_gap_indirect,6
c_cleanup c_gap_index,7
c_cleanup c_gap_truncated,8
c_cleanup c_gap_inc,9
c_cleanup c_gap_other,10

.fill 16,1,0xcc
.p2align 4,0xcc
.Lc_saved_leaf:
movl %ecx,8(%rsp)
movl 8(%rsp),%eax
ret
.fill 16,1,0xcc

.macro c_leaf_scope name,bias
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
1:
movl (%rcx),%eax
2:
jmp 4f
3:
movl $3,%ecx
call .Lc_saved_leaf+\bias
4:
add $40,%rsp
ret
.seh_handler __C_specific_handler,@except
.seh_handlerdata
.long 1
.rva 1b,2b
.long 1
.rva 3b
.text
.seh_endproc
.endm
c_leaf_scope c_scope_leaf,0
c_leaf_scope c_scope_mid,1


.macro dispatch_capture name,offset,mode=0
.globl \name
.seh_proc \name
\name:
mov %rsp,%rax
push %rbx
.seh_pushreg %rbx
sub $48,%rsp
.seh_stackalloc 48
.seh_endprologue
xor %ebx,%ebx
.if \mode==1
inc %bl
.endif
and %ebx,\offset(%rax)
test %ecx,%ecx
jz 5f
sete %al
mov %al,32(%rsp)
test %al,%al
.if \mode==2
mov %ebx,16(%rax)
.elseif \mode==3
mov %ah,32(%rsp)
.endif
jmp 6f
5:
.if \mode==4
mov %rax,%rdx
.elseif \mode==5
mov %ebx,8(%rax,%rdx)
.endif
6: xor %eax,%eax
1: mov (%rcx),%ebx
mov %ebx,%eax
2: jmp 4f
3: xor %eax,%eax
4: add $48,%rsp
pop %rbx
ret
.seh_handler __C_specific_handler,@except
.seh_handlerdata
.long 1
.rva 1b,2b
.long 1
.rva 3b
.text
.seh_endproc
.endm
dispatch_capture cap_home,24
dispatch_capture cap_local,-24
dispatch_capture cap_return,0
dispatch_capture cap_saved,-8
dispatch_capture cap_straddle,38
dispatch_capture cap_nonzero,24,1
dispatch_capture cap_partial,24,2
dispatch_capture cap_high_byte,24,3
dispatch_capture cap_escape,24,4
dispatch_capture cap_indexed,24,5

.macro dispatch_tail name,source,restore,stop=
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long .Lprotected\@ - . - 4
.seh_endproc
.seh_proc .Lprotected\@
.Lprotected\@:
mov %rbx,8(%rsp)
sub $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
1: mov (%rcx),%ebx
2: mov %ebx,%eax
mov 48(%rsp),%rbx
.ifnb \stop
add $40,%rsp
ret
3: xor %ecx,%ecx
call \stop
nop
.else
jmp 4f
3: xor %eax,%eax
.if \restore
mov 48(%rsp),%rbx
.endif
4: add $40,%rsp
ret
.endif
.seh_handler __C_specific_handler,@except
.seh_handlerdata
.long 1
.rva 1b,2b,.Lfilter\@,3b
.text
.seh_endproc
.seh_proc .Lfilter\@
.Lfilter\@:
push %rbp
.seh_pushreg %rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rdx,%rbp
mov (\source),%rax
mov %rcx,%rdx
mov (%rax),%ecx
call _seh_filter_exe
nop
add $32,%rsp
pop %rbp
ret
int3
.seh_endproc
.endm
dispatch_tail dispatch_ok,%rcx,1
dispatch_tail dispatch_alias,%rbp,1
dispatch_tail dispatch_missing,%rcx,0
dispatch_tail dispatch_stop,%rcx,0,_exit
dispatch_tail dispatch_returns,%rcx,0,_cexit

.macro chain label,save,initialize,branch=0,prefix=0
.globl \label
\label:
sub $56,%rsp
.if \branch
test %ecx,%ecx
jz \label\()_child
xor %edx,%edx
.endif
\label\()_child:
mov %rbx,\save(%rsp)
.if \prefix
.byte 0x66,0x66,0x90
.endif
.if \initialize
movq $1,32(%rsp)
.endif
call \label\()_target
mov \save(%rsp),%rbx
add $56,%rsp
ret
\label\()_target:
push %rbp
mov %rsp,%rbp
sub $32,%rsp
mov 48(%rbp),%rax
add $32,%rsp
pop %rbp
ret
\label\()_end:
.section .xdata
.p2align 2
\label\()_primary_info:
.byte 1,4,1,0,4,0x62,0,0
\label\()_child_info:
.byte 0x21,5,2,0,5,0x34
.if \prefix == 2
.short (\save / 8) + 1
.else
.short (\save / 8)
.endif
.rva \label,\label\()_child,\label\()_primary_info
\label\()_target_info:
.byte 1,8,2,0,8,0x32,1,0x50
.section .pdata
.rva \label,\label\()_child,\label\()_primary_info
.rva \label\()_child,\label\()_target,\label\()_child_info
.rva \label\()_target,\label\()_end,\label\()_target_info
.text
.endm
chain saved_above,40,1
chain padded_chain,40,1,0,1
chain padded_overlap,32,1,0,1
chain padded_wrong,40,1,0,2
chain overlaps_save,32,1
chain missing_write,40,0
chain internal_child,40,1,1
chain external_child,40,1,1
chain branch_missing,40,0,1
chain branch_overlap,32,1,1
.seh_proc unrelated
unrelated:
.seh_endprologue
jmp external_child_child
.seh_endproc
.data
.balign 8
fixture_cookie: .quad 0x12345678
.text
cookie_wrapper:
sub $40,%rsp
mov 56(%r9),%r8
.byte 0x48,0x8b,0xca,0x49,0x8b,0xd1
call cookie_common
mov $1,%eax
add $40,%rsp
ret
cookie_common:
.byte 0x40,0x53,0x45,0x8b,0x18,0x48,0x8b,0xda,0x41,0x83,0xe3,0xf8,0x4c,0x8b,0xc9,0x41
.byte 0xf6,0x00,0x04,0x4c,0x8b,0xd1,0x74,0x13,0x41,0x8b,0x40,0x08,0x4d,0x63,0x50,0x04
.byte 0xf7,0xd8,0x4c,0x03,0xd1,0x48,0x63,0xc8,0x4c,0x23,0xd1,0x49,0x63,0xc3,0x4a,0x8b
.byte 0x14,0x10,0x48,0x8b,0x43,0x10,0x8b,0x48,0x08,0x48,0x8b,0x43,0x08,0xf6,0x44,0x01
.byte 0x03,0x0f,0x74,0x0b,0x0f,0xb6,0x44,0x01,0x03,0x83,0xe0,0xf0,0x4c,0x03,0xc8,0x4c
.byte 0x33,0xca,0x49,0x8b,0xc9,0x5b,0xe9
.long cookie_compare - . - 4
.globl cookie_compare
cookie_compare:
cmp fixture_cookie(%rip),%rcx
.byte 0x75,0x10,0x48,0xc1,0xc1,0x10,0x66,0xf7,0xc1,0xff,0xff,0x75,0x01,0xc3
.byte 0x48,0xc1,0xc9,0x10,0xe9
.long fail - . - 4
.space 3,0xcc
fail:
ud2

.macro homed_pair wrapper,checker,slot
\wrapper:
.byte 0x4c, 0x89, 0x4c, 0x24, 0x20, 0x4c, 0x89, 0x44, 0x24, 0x18, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48
.byte 0x89, 0x4c, 0x24, 0x08, 0x48, 0x83, 0xec, 0x28, 0x48, 0x8b, 0x44, 0x24, 0x48, 0x4c, 0x8b, 0x40
.byte 0x38, 0x48, 0x8b, 0x54, 0x24, 0x48, 0x48, 0x8b, 0x4c, 0x24, 0x38, 0xe8
.long \checker - . - 4
.byte 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x28, 0xc3
\checker:
.byte 0x4c, 0x89, 0x44, 0x24, 0x18, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48, 0x89, 0x4c, 0x24, 0x08, 0x48
.byte 0x83, 0xec, 0x58, 0x48, 0x8b, 0x44, 0x24, 0x70, 0x8b, 0x00, 0x83, 0xe0, 0xf8, 0x89, 0x44, 0x24
.byte 0x20, 0x48, 0x8b, 0x44, 0x24, 0x60, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x8b, 0x44, 0x24, 0x70
.byte 0x8b, 0x00, 0xc1, 0xe8, 0x02, 0x83, 0xe0, 0x01, 0x85, 0xc0, 0x74, 0x29, 0x48, 0x8b, 0x44, 0x24
.byte 0x70, 0x48, 0x63, 0x40, 0x04, 0x48, 0x8b, 0x4c, 0x24, 0x60, 0x48, 0x03, 0xc8, 0x48, 0x8b, 0xc1
.byte 0x48, 0x8b, 0x4c, 0x24, 0x70, 0x8b, 0x49, 0x08, 0xf7, 0xd9, 0x48, 0x63, 0xc9, 0x48, 0x23, 0xc1
.byte 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x63, 0x44, 0x24, 0x20, 0x48, 0x8b, 0x4c, 0x24, 0x38, 0x48
.byte 0x8b, 0x04, 0x01, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x44, 0x24, 0x68, 0x48, 0x8b, 0x40
.byte 0x10, 0x8b, 0x40, 0x08, 0x48, 0x8b, 0x4c, 0x24, 0x68, 0x48, 0x03, 0x41, 0x08, 0x48, 0x89, 0x44
.byte 0x24, 0x40, 0x48, 0x8b, 0x44, 0x24, 0x60, 0x48, 0x89, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x44, 0x24
.byte 0x40, 0x0f, 0xb6, 0x40, 0x03, 0x24, 0x0f, 0x0f, 0xb6, 0xc0, 0x85, 0xc0, 0x74, 0x26, 0x48, 0x8b
.byte 0x44, 0x24, 0x40, 0x0f, 0xb6, 0x40, 0x03, 0xc0, 0xe8, 0x04, 0x24, 0x0f, 0x0f, 0xb6, 0xc0, 0x6b
.byte 0xc0, 0x10, 0x48, 0x98, 0x48, 0x8b, 0x4c, 0x24, 0x28, 0x48, 0x03, 0xc8, 0x48, 0x8b, 0xc1, 0x48
.byte 0x89, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x4c, 0x24, \slot, 0x48, 0x33
.byte 0xc8, 0x48, 0x8b, 0xc1, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x4c, 0x24, 0x30, 0xe8
.long cookie_compare - . - 4
.byte 0x48, 0x83, 0xc4, 0x58, 0xc3
.endm
homed_pair homed_cookie,homed_common,0x30
homed_pair wrong_cookie,wrong_common,0x31

.macro tail_pair wrapper,checker,move
\wrapper:
.byte 0x48, 0x83, 0xec, 0x28, 0x4d, 0x8b, 0x41, 0x38, 0x48, 0x8b, 0xca, 0x49, 0x8b, 0xd1, 0xe8
.long \checker - . - 4
.byte 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x28, 0xc3
\checker:
.byte 0x40, 0x53, 0x48, 0x83, 0xec, 0x20, 0x45, 0x8b, 0x18, 0x48, 0x8b, 0xda, 0x4c, 0x8b, 0xc9, 0x41
.byte 0x83, 0xe3, 0xf8, 0x41, 0xf6, 0x00, 0x04, 0x4c, 0x8b, 0xd1, 0x74, 0x13, 0x41, 0x8b, 0x40, 0x08
.byte 0x4d, 0x63, 0x50, 0x04, 0xf7, 0xd8, 0x4c, 0x03, 0xd1, 0x48, 0x63, 0xc8, 0x4c, 0x23, 0xd1, 0x49
.byte 0x63, 0xc3, 0x4a, 0x8b, 0x14, 0x10, 0x48, 0x8b, 0x43, 0x10, 0x8b, 0x48, 0x08, 0x48, 0x03, 0x4b
.byte 0x08, 0xf6, 0x41, 0x03, 0x0f, 0x74, 0x0c, 0x0f, 0xb6, 0x41, 0x03, 0x83, 0xe0, 0xf0, 0x48, 0x98
.byte 0x4c, 0x03, 0xc8, 0x4c, 0x33, 0xca, 0x49, \move, 0xc9, 0x48, 0x83, 0xc4, 0x20, 0x5b, 0xe9
.long rep_compare - . - 4
.endm
tail_pair tail_cookie,tail_common,0x8b
tail_pair wrong_tail_cookie,wrong_tail_common,0x8a

rep_compare:
cmp fixture_cookie(%rip),%rcx
.byte 0x75,0x11,0x48,0xc1,0xc1,0x10,0x66,0xf7,0xc1,0xff,0xff,0x75,0x02,0xf3,0xc3
.byte 0x48,0xc1,0xc9,0x10,0xe9
.long fail - . - 4
gs_fh4:
.byte 0x48,0x8b,0xc4,0x48,0x89,0x58,0x8,0x48,0x89,0x68,0x10,0x48,0x89,0x70
.byte 0x18,0x48,0x89,0x78,0x20,0x41,0x56,0x48,0x83,0xec,0x20,0x49,0x8b,0x59
.byte 0x38,0x48,0x8b,0xf2,0x4d,0x8b,0xf0,0x48,0x8b,0xe9,0x49,0x8b,0xd1,0x48
.byte 0x8b,0xce,0x49,0x8b,0xf9,0x4c,0x8d,0x43,0x4
call cookie_common
.byte 0x8b,0x45,0x4,0x24,0x66,0xf6,0xd8,0xb8,0x1,0x0,0x0,0x0,0x45,0x1b
.byte 0xc0,0x41,0xf7,0xd8,0x44,0x3,0xc0,0x44,0x85,0x43,0x4,0x74,0x11,0x4c
.byte 0x8b,0xcf,0x4d,0x8b,0xc6,0x48,0x8b,0xd6,0x48,0x8b,0xcd
call __CxxFrameHandler4
.byte 0x48,0x8b,0x5c,0x24,0x30,0x48,0x8b,0x6c,0x24,0x38,0x48,0x8b,0x74,0x24
.byte 0x40,0x48,0x8b,0x7c,0x24,0x48,0x48,0x83,0xc4,0x20,0x41,0x5e,0xc3

.macro guarded_site label,slot,descriptor,write
.globl \label
.seh_proc \label
\label:
sub $56,%rsp
.seh_stackalloc 56
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,\slot(%rsp)
.seh_endprologue
.if \write
movq $1,32(%rsp)
.endif
call \label\()_reader
mov \slot(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
add $56,%rsp
ret
.seh_handler gs_fh4,@unwind,@except
.seh_handlerdata
.rva guarded_info
.long \descriptor
.text
.seh_endproc
.seh_proc \label\()_reader
\label\()_reader:
push %rbp
.seh_pushreg %rbp
mov %rsp,%rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov 48(%rbp),%rax
add $32,%rsp
pop %rbp
ret
.seh_endproc
.endm
guarded_site gs_site,40,43,1
guarded_site gs_short,32,35,1
guarded_site gs_mismatch,40,51,1
guarded_site gs_missing,40,43,0


.globl gs_rethrow_owner,gs_loop,gs_leaf,gs_adapter
.seh_proc gs_rethrow_owner
gs_rethrow_owner:
sub $72,%rsp
.seh_stackalloc 72
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,56(%rsp)
.seh_endprologue
.Lgs_try:
call gs_site
mov 56(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
add $72,%rsp
ret
.seh_handler gs_fh4,@except,@unwind
.seh_handlerdata
.rva .Lgs_map
.long 59
.text
.seh_endproc

.seh_proc gs_loop
gs_loop:
mov %rdx,16(%rsp)
push %rbx
.seh_pushreg %rbx
push %rbp
.seh_pushreg %rbp
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.byte 0x48,0x8b,0xea
mov 40(%rbp),%rbx
mov %rbx,%rcx
call gs_leaf
mov %rbx,%rcx
call gs_adapter
mov 40(%rbp),%rbx
1:
mov $1,%dl
.byte 0x48,0x8b,0xcb
call gs_site
test %al,%al
jne 1b
.byte 0x33,0xd2,0x33,0xc9
call _CxxThrowException
nop
.seh_endproc
gs_leaf:
mov 8(%rcx),%eax
test %eax,%eax
je 2f
mov $1,%eax
ret
2:
xor %eax,%eax
ret
gs_adapter:
mov %rdx,%rcx
.byte 0xe9
.long gs_site-.-4
.section .rdata,"dr"
.Lgs_map:
.byte 0x38
.rva .Lgs_actions,.Lgs_tries,.Lgs_ips
.Lgs_actions:
.byte 4,8,8
.Lgs_tries:
.byte 2,0,0,2
.rva .Lgs_catches
.Lgs_catches:
.byte 2,7,16
.rva .Lgs_type
.byte 80
.rva gs_loop
.Lgs_ips:
.byte 2,(.Lgs_try-gs_rethrow_owner)*2,2
.Lgs_type:
.quad 0,0
.asciz ".?AVTest@@"
.text
.globl aligned_gs
.seh_proc aligned_gs
aligned_gs:
mov %rbx,8(%rsp)
mov %rdi,16(%rsp)
push %rbp
.seh_pushreg %rbp
sub $256,%rsp
.seh_stackalloc 256
.seh_savereg %rbx,272
.seh_savereg %rdi,280
lea 112(%rsp),%rbp
and $-64,%rbp
mov fixture_cookie(%rip),%rax
xor %rsp,%rax
mov %rax,128(%rbp)
.seh_endprologue
.Laligned_body:
movl $1,8(%rbp)
lea 8(%rbp),%rax
mov %rax,32(%rsp)
call gs_site
mov 128(%rbp),%rcx
xor %rsp,%rcx
call cookie_compare
lea 256(%rsp),%r11
mov 16(%r11),%rbx
mov 24(%r11),%rdi
mov %r11,%rsp
pop %rbp
ret
.seh_handler gs_fh4,@unwind,@except
.seh_handlerdata
.rva .Laligned_info
.long 134,112,64
.text
.seh_endproc
.section .rdata,"dr"
.Laligned_info:
.byte 0x28
.rva guarded_actions,.Laligned_ips
.Laligned_ips:
.byte 2,(.Laligned_body-aligned_gs)*2,2
.text

.section .rdata,"dr"
guarded_info:
.byte 0x28
.rva guarded_actions,guarded_ips
guarded_actions:
.byte 2,8
guarded_ips:
.byte 2,38,2
.text

gs_cleanup:
.byte 0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x08, 0x48, 0x89, 0x68, 0x10, 0x48, 0x89, 0x70
.byte 0x18, 0x48, 0x89, 0x78, 0x20, 0x41, 0x56, 0x48, 0x83, 0xec, 0x20, 0x49, 0x8b, 0x59
.byte 0x38, 0x48, 0x8b, 0xf2, 0x4d, 0x8b, 0xf0, 0x48, 0x8b, 0xe9, 0x4c, 0x8d, 0x43, 0x04
.byte 0x49, 0x8b, 0xd1, 0x48, 0x8b, 0xce, 0x49, 0x8b, 0xf9
call tail_common
.byte 0x44, 0x8b, 0x5b, 0x04, 0x44, 0x8b, 0x55, 0x04, 0x41, 0x8b, 0xc3, 0x41, 0x83, 0xe3
.byte 0x02, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x41, 0x23, 0xc0, 0x41, 0x80, 0xe2, 0x66
.byte 0x44, 0x0f, 0x44, 0xd8, 0x45, 0x85, 0xdb, 0x74, 0x14, 0x4c, 0x8b, 0xcf, 0x4d, 0x8b
.byte 0xc6, 0x48, 0x8b, 0xd6, 0x48, 0x8b, 0xcd
call __CxxFrameHandler3
.byte 0x44, 0x8b, 0xc0, 0x48, 0x8b, 0x5c, 0x24, 0x30, 0x48, 0x8b, 0x6c, 0x24, 0x38, 0x48
.byte 0x8b, 0x74, 0x24, 0x40, 0x48, 0x8b, 0x7c, 0x24, 0x48, 0x41, 0x8b, 0xc0, 0x48, 0x83
.byte 0xc4, 0x20, 0x41, 0x5e, 0xc3

.macro cleanup_frame label,handler,state,descriptor,delayed
.globl \label
.seh_proc \label
\label:
.if \delayed
mov %rsp,%rax
.endif
sub $56,%rsp
.seh_stackalloc 56
.if \delayed
movq $-2,\state-56(%rax)
mov %rbx,8(%rax)
.seh_savereg %rbx,64
.else
movq $-2,\state(%rsp)
.endif
.if \descriptor
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,48(%rsp)
.endif
.seh_endprologue
.Lwork\@:
.if \descriptor
mov 48(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
.endif
.if \delayed
mov 64(%rsp),%rbx
.endif
add $56,%rsp
ret
.seh_handler \handler,@except,@unwind
.seh_handlerdata
.rva .Linfo\@
.if \descriptor
.long \descriptor
.endif
.text
.seh_endproc
.section .rdata,"dr"
.p2align 2
.Linfo\@:
.long 0x19930522,1
.rva .Lactions\@
.long 0,0,2
.rva .Lips\@
.long 40,0,1
.Lactions\@:
.long -1,0
.Lips\@:
.rva \label
.long -1
.rva .Lwork\@
.long 0
.text
.endm
cleanup_frame gs_delayed,gs_cleanup,40,50,1
cleanup_frame gs_after,gs_cleanup,40,51,0
cleanup_frame gs_offset,gs_cleanup,32,50,1
cleanup_frame gs_overlap,gs_cleanup,40,42,1
cleanup_frame gs_flags,gs_cleanup,40,49,0
cleanup_frame state_before_save,__CxxFrameHandler3,40,0,1
cleanup_frame wrong_state_before_save,__CxxFrameHandler3,32,0,1

.macro probe_tail label,helper,slot,allocation,reenter=0
.globl \label
.seh_proc \label
\label:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long .Lprobed\@ - . - 4
.seh_endproc
.seh_proc .Lprobed\@
.Lprobed\@:
mov $72,%eax
call \helper
.Lallocate\@:
sub %rax,%rsp
.seh_stackalloc \allocation
.seh_endprologue
.if \reenter
test %rcx,%rcx
jnz .Lallocate\@
.endif
mov %rcx,\slot(%rsp)
mov \slot(%rsp),%rax
add $72,%rsp
ret
.seh_endproc
.endm
probe_tail probed_ok,fixture_probe,56,72
probe_tail probed_bad_size,fixture_probe,56,64
probe_tail probed_return_slot,fixture_probe,72,72
probe_tail probed_fake,wrong_probe,56,72
probe_tail probed_reentry,fixture_probe,56,72,1
wrong_probe:
ret
fixture_probe:
.byte 0x51,0x50,0x48,0x3d,0,0x10,0,0,0x48,0x8d,0x4c,0x24,0x18,0x72,0x18,0x48
.byte 0x81,0xe9,0,0x10,0,0,0x48,0x85,0x09,0x48,0x2d,0,0x10,0,0,0x48,0x3d,0
.byte 0x10,0,0,0x77,0xe8,0x48,0x29,0xc1,0x48,0x85,0x09,0x58,0x59,0xc3

.macro guarded label,reg,wrapper=cookie_wrapper,padded=0
.globl \label
\label:
sub $72,%rsp
movaps \reg,48(%rsp)
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,32(%rsp)
mov %rbx,40(%rsp)
\label\()_saved:
.if \padded
.byte 0x66,0x66,0x66,0x90
.endif
mov %rcx,%rbx
mov 32(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
mov %rbx,%rax
mov 40(%rsp),%rbx
movaps 48(%rsp),%xmm6
add $72,%rsp
ret
\label\()_end:
.section .xdata
.balign 4
\label\()_info:
.byte 25,\label\()_saved-\label,5,0
.byte \label\()_saved-\label,0x34,5,0,9,0x68,3,0,4,0x82,0,0
.rva \wrapper
.long 32
.section .pdata
.rva \label,\label\()_end,\label\()_info
.text
.endm
guarded vector_cookie,%xmm6
guarded mismatched_cookie_save,%xmm7
guarded homed_ok,%xmm6,homed_cookie
guarded homed_padded,%xmm6,homed_cookie,1
guarded homed_padded_bad,%xmm6,wrong_cookie,1
guarded homed_bad,%xmm6,wrong_cookie
guarded tail_check_ok,%xmm6,tail_cookie
guarded tail_check_bad,%xmm6,wrong_tail_cookie

.macro processor_cookie label,mode
.globl \label
.seh_proc \label
\label:
.if \mode == 1
push %rdi
.seh_pushreg %rdi
.else
push %rbx
.seh_pushreg %rbx
.endif
sub $64,%rsp
.seh_stackalloc 64
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,48(%rsp)
.seh_endprologue
xor %eax,%eax
xor %ecx,%ecx
cpuid
lea 32(%rsp),%r8
mov %eax,(%r8)
mov %ebx,4(%r8)
mov %ecx,8(%r8)
mov %edx,12(%r8)
mov $4,%eax
imul $1,%rax,%rax
.if \mode == 2
cpuid
.endif
.if \mode == 3
imul $4,%rax,%rax
.endif
mov 32(%rsp,%rax),%eax
test %eax,%eax
je 1f
xor %ecx,%ecx
xgetbv
1:
mov 48(%rsp),%rcx
xor %rsp,%rcx
.if \mode == 4
call fail
.else
call cookie_compare
.endif
add $64,%rsp
.if \mode == 1
pop %rdi
.else
pop %rbx
.endif
ret
.seh_handler homed_cookie,@except,@unwind
.seh_handlerdata
.long 48
.text
.seh_endproc
.endm
processor_cookie processor_ok,0
processor_cookie processor_unsaved,1
processor_cookie processor_clobber,2
processor_cookie processor_overlap,3
processor_cookie processor_checker,4

.macro cookie_region name,mode
.globl \name
.seh_proc \name
\name:
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,32(%rsp)
.seh_endprologue
.if \mode <= 1
.if \mode < 0
mov %rsp,%rdi
.else
mov %rdx,%rdi
.endif
mov $6,%ecx
.byte 0x66,0xf3,0xab
.else
call .Lleaf\@
.endif
mov 32(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
add $48,%rsp
pop %rdi
ret
.seh_handler cookie_wrapper,@except,@unwind
.seh_handlerdata
.if \mode == 1
.long 40
.else
.long 32
.endif
.text
.seh_endproc
.if \mode >= 2
.p2align 4
.seh_proc .Lanchor\@
.Lanchor\@:
.seh_endprologue
mov %rcx,%rax
ret
.seh_endproc
.Lleaf\@:
movsd %xmm0,8(%rsp)
test %rcx,%rcx
je .Lresume\@
.byte 0xe9
.long .Ltail\@ - . - 4
.Lresume\@:
movsd 8(%rsp),%xmm0
ret
.p2align 2,0xcc
.seh_proc .Lmiddle\@
.Lmiddle\@:
.seh_endprologue
mov %rdx,%rax
ret
.seh_endproc
.Ltail\@:
.if \mode == 3
mov %rax,(%rsp)
.else
mov %rax,8(%rsp)
.endif
movsd 8(%rsp),%xmm0
ret
.p2align 2,0xcc
.seh_proc .Lafter\@
.Lafter\@:
.seh_endprologue
ret
.seh_endproc
.endif
.endm
cookie_region stack_cookie,-1
cookie_region word_cookie,0
cookie_region bad_word_cookie,1
cookie_region isolated_cookie,2
cookie_region unsafe_cookie_tail,3

.macro cookie_v2 label,ep,slot,write
.globl \label
\label:
.if \slot
sub $56,%rsp
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,\slot(%rsp)
.else
sub $40,%rsp
.endif
\label\()_setup:
.if \write
movq $1,32(%rsp)
.endif
call \label\()_reader
.if \slot
mov \slot(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
add $56,%rsp
.else
add $40,%rsp
.endif
ret
\label\()_reader:
push %rbp
mov %rsp,%rbp
sub $32,%rsp
mov 48(%rbp),%rax
add $32,%rsp
pop %rbp
ret
\label\()_end:
.section .xdata
.p2align 2
\label\()_info:
.if \slot
.byte 26,\label\()_setup-\label,3,0
.byte \ep,0x16,0,6,4,0x62,0,0
.rva tail_cookie
.long \slot
.else
.byte 2,4,3,0,\ep,0x16,0,6,4,0x42,0,0
.endif
\label\()_reader_info:
.byte 1,8,2,0,8,0x32,1,0x50
.section .pdata
.rva \label,\label\()_reader,\label\()_info
.rva \label\()_reader,\label\()_end,\label\()_reader_info
.text
.endm
cookie_v2 cookie_v2_ok,1,40,1
cookie_v2 cookie_v2_bad_ep,2,40,1
cookie_v2 cookie_v2_short,1,32,1
cookie_v2 cookie_v2_missing,1,40,0
cookie_v2 plain_v2_ok,1,0,1
cookie_v2 plain_v2_bad_ep,2,0,1
cookie_v2 plain_v2_missing,1,0,0

# Only the primary has a GS descriptor. The separated block inherits
# its allocation and returns to the checked exit inside the primary.
.macro split_gs label,slot,link,adjacent=0
.if \adjacent
.globl \label\()_tail
.seh_proc \label\()_tail
\label\()_tail:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
test %rcx,%rcx
jne 1f
add $32,%rsp
pop %rbx
.byte 0xe9
.long \label - . - 4
1:
xor %eax,%eax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.endif
.globl \label
\label:
sub $56,%rsp
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,40(%rsp)
test %ecx,%ecx
je \label\()_cold
.if \adjacent
nop
\label\()_end:
\label\()_cold:
xor %eax,%eax
.endif
\label\()_exit:
mov 40(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
add $56,%rsp
ret
.if !\adjacent
\label\()_end:
.fill 24,1,0xcc
\label\()_cold:
xor %eax,%eax
jmp \label\()_exit
.endif
\label\()_stop:
.section .xdata
.p2align 2
\label\()_info:
.if \adjacent
.byte 25,19,1,0,4,0x62,0,0
.else
.byte 26,19,3,0,1,0x16,0,6,4,0x62,0,0
.endif
.rva tail_cookie
.long \slot
\label\()_child:
.byte 34-\adjacent,0,0,0
.rva \label,\label\()_end+\link,\label\()_info
.section .pdata
.rva \label,\label\()_end,\label\()_info
.rva \label\()_cold,\label\()_stop,\label\()_child
.text
.endm
split_gs split_gs_ok,40,0
split_gs split_gs_wrong_slot,32,0
split_gs split_gs_stale,40,1
split_gs adjacent_ok,40,0,1
split_gs adjacent_wrong_slot,32,0,1
split_gs adjacent_stale,40,1,1

# The only return belongs to the nonadjacent child. Its v2 epilogue
# refers to the child end, while the inherited cookie lives in the parent.
.macro split_exit label,ep
.globl \label
\label:
sub $56,%rsp
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,40(%rsp)
jmp \label\()_cold
\label\()_end:
.fill 24,1,0xcc
\label\()_cold:
mov 40(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
add $56,%rsp
ret
\label\()_stop:
.section .xdata
.p2align 2
\label\()_info:
.byte 26,19,1,0,4,0x62,0,0
.rva tail_cookie
.long 40
\label\()_child:
.if \ep
.byte 34,0,2,0,\ep,0x16,0,6
.else
.byte 34,0,0,0
.endif
.rva \label,\label\()_end,\label\()_info
.section .pdata
.rva \label,\label\()_end,\label\()_info
.rva \label\()_cold,\label\()_stop,\label\()_child
.text
.endm
split_exit split_exit_ok,1
split_exit split_exit_unlisted,0
split_exit split_exit_wrong,2

.macro static_owner name,mode
.globl \name
.seh_proc \name
\name:
mov %rbx,8(%rsp)
sub $40,%rsp
.seh_stackalloc 40
.seh_savereg %rbx,48
.seh_endprologue
1: mov (%rcx),%ebx
mov %ebx,%eax
2: jmp 4f
.if \mode
3: xor %eax,%eax
.endif
4: mov 48(%rsp),%rbx
add $40,%rsp
ret
.if \mode
.seh_handler static_c,@except
.seh_handlerdata
.long 1
.rva 1b,2b
.long 1
.rva 3b
.else
.seh_handler static_c,@unwind
.seh_handlerdata
.long 1
.rva 1b,2b,cleanup_funclet
.long 0
.endif
.text
.seh_endproc
.endm
static_owner static_except,1
static_owner static_finally,0

.macro static_c_site label,mode
.globl \label
.seh_proc \label
\label:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
1:
.if \mode == 1
test %ecx,%ecx
je 2f
.endif
movq $1,32(%rsp)
2: call \label\()_reader
3: add $40,%rsp
ret
.seh_handler static_c,@unwind
.seh_handlerdata
.long 1
.rva 1b,3b,cleanup_funclet
.long 0
.text
.seh_endproc
.seh_proc \label\()_reader
\label\()_reader:
push %rbp
.seh_pushreg %rbp
mov %rsp,%rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov 48(%rbp),%rax
add $32,%rsp
pop %rbp
ret
.seh_endproc
.endm
static_c_site static_written,0
static_c_site static_skipped,1
.macro tail_cleanup label,mode
.globl \label
.seh_proc \label
\label:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
test %rcx,%rcx
jne 1f
add $32,%rsp
pop %rbx
.byte 0xe9
.long \label\()_owner - . - 4
1:
xor %eax,%eax
add $32,%rsp
pop %rbx
ret
.seh_endproc

.seh_proc \label\()_owner
\label\()_owner:
mov %rsp,%rax
mov %rbx,8(%rax)
mov %rsi,24(%rax)
push %rdi
.seh_pushreg %rdi
push %r14
.seh_pushreg %r14
push %r15
.seh_pushreg %r15
sub $64,%rsp
.seh_stackalloc 64
.seh_savereg %rbx,96
.seh_savereg %rsi,112
.seh_endprologue
mov %ecx,%esi
.if \mode == 5
andl $0,8(%rax)
.else
andl $0,-52(%rax)
.endif
mov $8,%ecx
call context_init
.if \mode == 1
test %esi,%esi
je 2f
.endif
.if \mode == 2
mov %ebx,104(%rsp)
.else
mov %rbx,104(%rsp)
.endif
2:
mov %rbx,%rcx
call context_init
nop
3:
mov 96(%rsp),%rbx
mov 112(%rsp),%rsi
add $64,%rsp
pop %r15
pop %r14
pop %rdi
ret
.seh_handler static_c,@unwind
.seh_handlerdata
.long 1
.rva 2b,3b,\label\()_action
.long 0
.text
.seh_endproc

.seh_proc \label\()_action
\label\()_action:
push %rbp
.seh_pushreg %rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rdx,%rbp
.if \mode == 3
mov 96(%rbp),%rcx
.elseif \mode == 6
mov 128(%rbp),%rcx
.else
mov 104(%rbp),%rcx
.endif
.if \mode == 4
call wrong_release
.else
call lock_release
.endif
nop
add $32,%rsp
pop %rbp
ret
int3
.seh_endproc
.endm
.macro padded_tail label,dest,restore=32
.globl \label
.seh_proc \label
\label:
push %rbp
.seh_pushreg %rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rdx,%rbp
mov $2,%ecx
add $\restore,%rsp
pop %rbp
.byte 0xe9
.long \dest - . - 4
.ifc \label,pad_named
.globl named_padding
named_padding:
.endif
int3
.ifc \label,pad_twice
int3
.endif
.seh_endproc
.endm
padded_tail pad_inferred,indexed_release
padded_tail pad_runtime,framed_release
padded_tail pad_named,indexed_release
padded_tail pad_twice,indexed_release
padded_tail pad_unverified,wrong_release
padded_tail pad_unbalanced,indexed_release,24
padded_tail pad_interior,framed_release+1
indexed_release:
movslq %ecx,%rax
lea (%rax,%rax,4),%rcx
lea callback_slot(%rip),%rax
lea (%rax,%rcx,8),%rcx
rex.W jmp *__imp_LeaveCriticalSection(%rip)
.seh_proc framed_release
framed_release:
.seh_endprologue
nop
add $48,%rcx
rex.W jmp *__imp_LeaveCriticalSection(%rip)
.seh_endproc
context_init:
ret
lock_release:
add $48,%rcx
rex.W jmp *__imp_LeaveCriticalSection(%rip)
wrong_release:
add $48,%rcx
rex.W jmp *__imp_RtlUnwindEx(%rip)
tail_cleanup cleanup_ok,0
tail_cleanup cleanup_skip,1
tail_cleanup cleanup_partial,2
tail_cleanup cleanup_overlap,3
tail_cleanup cleanup_wrong,4
tail_cleanup cleanup_save,5
tail_cleanup cleanup_incoming,6
cleanup_funclet:
ret
context_stub:
.byte 0xc2,0,0
notify_stub:
.byte 0x48,0x89,0x4c,0x24,8,0x48,0x89,0x54,0x24,24,0x44,0x89,0x44,0x24,16
.byte 0x49,0xc7,0xc1,0x20,5,0x93,0x19,0xeb,8
.fill 8,1,0xcc
resume_stub:
ret
.p2align 4
check_section:
.byte 0x48,0x89,0x5c,0x24,0x08,0x57,0x48,0x83,0xec,0x20,0x48,0x8b,0xd9,0x48,0x8d,0x3d
.long __ImageBase - . - 4
.byte 0x48,0x8b,0xcf,0xe8
.long resume_stub - . - 4
.byte 0x85,0xc0,0x74,0x22,0x48,0x2b,0xdf,0x48,0x8b,0xd3,0x48,0x8b,0xcf,0xe8
.long resume_stub - . - 4
.byte 0x48,0x85,0xc0,0x74,0x0f,0x8b,0x40,0x24,0xc1,0xe8,0x1f,0xf7,0xd0,0x83,0xe0,0x01
.byte 0xeb,0x02,0x33,0xc0,0x48,0x8b,0x5c,0x24,0x30,0x48,0x83,0xc4,0x20,0x5f,0xc3
check_end:
.p2align 4
.globl static_c
static_c:
.byte 0x48,0x89,0x5c,0x24,0x08,0x48,0x89,0x6c,0x24,0x10,0x48,0x89,0x74,0x24,0x18,0x57
.byte 0x41,0x54,0x41,0x55,0x41,0x56,0x41,0x57,0x48,0x83,0xec,0x40,0x4d,0x8b,0x61,0x08
.byte 0x48,0x8b,0xe9,0x4d,0x8b,0x39,0x49,0x8b,0xc8,0x49,0x8b,0x59,0x38,0x4d,0x2b,0xfc
.byte 0x4d,0x8b,0xf1,0x49,0x8b,0xf8,0x4c,0x8b,0xea,0xe8
.long context_stub - . - 4
.byte 0xf6,0x45,0x04,0x66,0x0f,0x85,0xe0,0x00,0x00,0x00,0x41,0x8b,0x76,0x48,0x48,0x89
.byte 0x6c,0x24,0x30,0x48,0x89,0x7c,0x24,0x38,0x3b,0x33,0x0f,0x83,0x7a,0x01,0x00,0x00
.byte 0x8b,0xfe,0x48,0x03,0xff,0x8b,0x44,0xfb,0x04,0x4c,0x3b,0xf8,0x0f,0x82,0xaa,0x00
.byte 0x00,0x00,0x8b,0x44,0xfb,0x08,0x4c,0x3b,0xf8,0x0f,0x83,0x9d,0x00,0x00,0x00,0x83
.byte 0x7c,0xfb,0x10,0x00,0x0f,0x84,0x92,0x00,0x00,0x00,0x83,0x7c,0xfb,0x0c,0x01,0x74
.byte 0x17,0x8b,0x44,0xfb,0x0c,0x48,0x8d,0x4c,0x24,0x30,0x49,0x03,0xc4,0x49,0x8b,0xd5
.byte 0xff,0xd0,0x85,0xc0,0x78,0x7d,0x7e,0x74,0x81,0x7d,0x00,0x63,0x73,0x6d,0xe0,0x75
.byte 0x28,0x48,0x83,0x3d
.long callback_slot - 1 - . - 4
.byte 0x00,0x74,0x1e,0x48,0x8d,0x0d
.long callback_slot - . - 4
.byte 0xe8
.long check_section - . - 4
.byte 0x85,0xc0,0x74,0x0e,0xba,0x01,0x00,0x00,0x00,0x48,0x8b,0xcd,0xff,0x15
.long callback_slot - . - 4
.byte 0x8b,0x4c,0xfb,0x10,0x41,0xb8,0x01,0x00,0x00,0x00,0x49,0x03,0xcc,0x49,0x8b,0xd5
.byte 0xe8
.long notify_stub - . - 4
.byte 0x49,0x8b,0x46,0x40,0x4c,0x8b,0xc5,0x8b,0x54,0xfb,0x10,0x49,0x8b,0xcd,0x44,0x8b
.byte 0x4d,0x00,0x49,0x03,0xd4,0x48,0x89,0x44,0x24,0x28,0x49,0x8b,0x46,0x28,0x48,0x89
.byte 0x44,0x24,0x20,0xff,0x15
.long __imp_RtlUnwindEx - . - 4
.byte 0xe8
.long resume_stub - . - 4
.byte 0xff,0xc6,0xe9,0x35,0xff,0xff,0xff,0x33,0xc0,0xe9,0xb5,0x00,0x00,0x00,0x49,0x8b
.byte 0x76,0x20,0x41,0x8b,0x7e,0x48,0x49,0x2b,0xf4,0xe9,0x96,0x00,0x00,0x00,0x8b,0xcf
.byte 0x48,0x03,0xc9,0x8b,0x44,0xcb,0x04,0x4c,0x3b,0xf8,0x0f,0x82,0x82,0x00,0x00,0x00
.byte 0x8b,0x44,0xcb,0x08,0x4c,0x3b,0xf8,0x73,0x79,0x44,0x8b,0x55,0x04,0x41,0x83,0xe2
.byte 0x20,0x74,0x44,0x45,0x33,0xc9,0x85,0xd2,0x74,0x38,0x45,0x8b,0xc1,0x4d,0x03,0xc0
.byte 0x42,0x8b,0x44,0xc3,0x04,0x48,0x3b,0xf0,0x72,0x20,0x42,0x8b,0x44,0xc3,0x08,0x48
.byte 0x3b,0xf0,0x73,0x16,0x8b,0x44,0xcb,0x10,0x42,0x39,0x44,0xc3,0x10,0x75,0x0b,0x8b
.byte 0x44,0xcb,0x0c,0x42,0x39,0x44,0xc3,0x0c,0x74,0x08,0x41,0xff,0xc1,0x44,0x3b,0xca
.byte 0x72,0xc8,0x44,0x3b,0xca,0x75,0x37,0x8b,0x44,0xcb,0x10,0x85,0xc0,0x74,0x0c,0x48
.byte 0x3b,0xf0,0x75,0x1e,0x45,0x85,0xd2,0x75,0x25,0xeb,0x17,0x8d,0x47,0x01,0x49,0x8b
.byte 0xd5,0x41,0x89,0x46,0x48,0x44,0x8b,0x44,0xcb,0x0c,0xb1,0x01,0x4d,0x03,0xc4,0x41
.byte 0xff,0xd0,0xff,0xc7,0x8b,0x13,0x3b,0xfa,0x0f,0x82,0x60,0xff,0xff,0xff,0xb8,0x01
.byte 0x00,0x00,0x00,0x4c,0x8d,0x5c,0x24,0x40,0x49,0x8b,0x5b,0x30,0x49,0x8b,0x6b,0x38
.byte 0x49,0x8b,0x73,0x40,0x49,0x8b,0xe3,0x41,0x5f,0x41,0x5e,0x41,0x5d,0x41,0x5c,0x5f
.byte 0xc3
static_end:
.section .xdata
.p2align 2
check_info:
.byte 1,10,4,0,10,0x34,6,0,10,0x32,6,0x70
static_info:
.byte 1,28,12,0,28,0x64,16,0,28,0x54,15,0,28,0x34,14,0
.byte 28,0x72,24,0xf0,22,0xe0,20,0xd0,18,0xc0,16,0x70
.section .pdata
.rva check_section,check_end,check_info
.rva static_c,static_end,static_info
.data
.p2align 3
callback_slot:
.quad 0
.text
"#,
    )
    .unwrap();
    run(
        "gcc",
        &[
            "-shared",
            "-nostdlib",
            "-Wl,--entry,leave_process",
            "-Wl,--export-all-symbols",
            "contracts.s",
            "fh4.a",
            "crt.a",
            "stdio.a",
            "seh.a",
            "unwind.a",
            "-o",
            "contracts.dll",
        ],
    );
    fs::read(dir.path().join("contracts.dll")).unwrap()
}

#[test]
fn fh4_reference_rethrow_checks_cleanup_targets_and_the_only_loop_exit() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let bytes = crt_fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let root = entry("gs_rethrow_owner");
    let mut trace = vec![];
    let answer = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(root, |s, e| trace.push((s, format!("{e:#}"))));
    let Ok(CompiledRange::Regions(body)) = answer else {
        panic!("{trace:?}")
    };
    assert!(body.fragment.begin_rva >= a.map().headers.image_size);
    assert_eq!(
        body.fragment.runtime.unwrap().unwind_rva,
        a.map().lookup(root).unwrap().range.unwind_rva
    );
    body.ssa.verify().unwrap();
    let file = |name| {
        let pc = entry(name);
        let s = a.map().headers.section(pc).unwrap();
        (s.file_offset + pc - s.rva) as usize
    };
    let catch = file("gs_loop");
    let reference = bytes
        .windows(5)
        .position(|w| w[0] == 80 && w[1..] == entry("gs_loop").to_le_bytes())
        .unwrap();
    let back = bytes[catch..]
        .windows(2)
        .position(|s| s == [0x75, 0xf2])
        .unwrap()
        + catch;
    for (at, value) in [
        (reference, 112),    // aliases the cookie
        (reference, 82),     // misaligned reference
        (reference, 144),    // outside allocation
        (reference - 5, 0),  // not a reference
        (file("gs_leaf") + 1, 0x21),    // change RSP instead of RAX
        (file("gs_leaf") + 6, 1),       // branch into an immediate
        (file("gs_adapter") + 2, 0xd4), // change RSP
        (file("gs_adapter") + 3, 0xe8), // no tail transfer
        (catch + 5, 0x57),              // wrong save
        (back + 1, 0xf4),               // omit the first argument setup
        (back + 3, 0xc9),               // no longer clears EDX
    ] {
        let mut bad = bytes.clone();
        assert_ne!(bad[at], value);
        bad[at] = value;
        let changed = Analyzer::new(&bad).unwrap();
        assert!(
            RangeCompiler::new(&changed).unwrap().compile(root).is_err(),
            "accepted {at:#x} = {value}"
        );
    }
}

#[test]
fn aligned_fh4_cookie_checks_both_bases_and_every_residue() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let bytes = crt_fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "aligned_gs"))
        .unwrap()
        .0;
    let row = a.map().lookup(entry).unwrap().range;
    assert!(
        a.relative_eh_graph(row).is_err(),
        "placement cannot establish a caller footprint"
    );
    let mut trace = vec![];
    let answer = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(entry, |s, e| trace.push((s, format!("{e:#}"))));
    let Ok(CompiledRange::Regions(body)) = answer else {
        panic!("{trace:?}")
    };
    assert!(body.fragment.begin_rva >= a.map().headers.image_size);
    assert_eq!(body.fragment.runtime.unwrap().unwind_rva, row.unwind_rva);
    body.ssa.verify().unwrap();
    let file = |pc| {
        let s = a.map().headers.section(pc).unwrap();
        (s.file_offset + pc - s.rva) as usize
    };
    let u = file(row.unwind_rva);
    let trailer = u + 4 + usize::from(bytes[u + 2]).next_multiple_of(2) * 2;
    assert_eq!(
        &bytes[trailer + 8..trailer + 20],
        &[134, 0, 0, 0, 112, 0, 0, 0, 64, 0, 0, 0]
    );
    let code = a.code_bytes(entry, row.end_rva).unwrap();
    let field =
        |s: &[u8]| file(entry) + code.windows(s.len()).position(|w| w == s).unwrap() + s.len() - 1;
    for (at, value) in [
        (trailer + 8, 142),
        (trailer + 12, 96),
        (trailer + 16, 32),
        (trailer + 16, 48),
        (field(&[0x48, 0x83, 0xe5, 0xc0]), 0xe0),
        (field(&[0x48, 0x89, 0x85, 128]), 120),
        (field(&[0x48, 0x8b, 0x8d, 128]), 120),
        (field(&[0x48, 0x89, 0x44, 0x24, 32]), 57), // crosses the lowest aligned local
        (field(&[0x48, 0x8d, 0x45, 8]), 0xff),
        (field(&[0x49, 0x8b, 0x5b, 16]), 24),
    ] {
        let mut bad = bytes.clone();
        bad[at] = value;
        let other = Analyzer::new(&bad).unwrap();
        assert!(
            RangeCompiler::new(&other).unwrap().compile(entry).is_err(),
            "accepted {at:#x} = {value}"
        );
    }
}

#[test]
fn padded_cleanup_tail_requires_a_closed_jump_and_unreferenced_break() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let bytes = crt_fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for name in ["pad_inferred", "pad_runtime"] {
        let pc = tail_entry(&a, name);
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("expected a fixed tail for {name}");
        };
        assert_ne!(body.fragment.begin_rva, pc);
        assert_eq!(body.fragment.bytes.last(), Some(&0xcc));
        assert_eq!(body.tails.len(), 1);
        let tail = &body.tails[0];
        assert!(tail.open_successors.is_empty());
        assert_eq!(tail.register_imports.len(), 1);
        assert_eq!(
            a.map().lookup(tail.target_rva).is_some(),
            name == "pad_runtime"
        );
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
        let mut altered = body.fragment;
        *altered.bytes.last_mut().unwrap() = 0x90;
        assert!(compiler.verify_relocation_slots(pc, &altered).is_err());
    }
    // An exported breakpoint is a separate entry, never dead padding.
    let CompiledRange::Regions(named) = compiler.compile(tail_entry(&a, "pad_named")).unwrap()
    else {
        panic!("lost exported breakpoint");
    };
    assert!(named.ssa.entries().contains(&tail_entry(&a, "named_padding")));
    assert_eq!(named.fragment.bytes.last(), Some(&0xcc));
    for name in [
        "pad_twice",
        "pad_unverified",
        "pad_unbalanced",
        "pad_interior",
    ] {
        assert!(compiler.compile(tail_entry(&a, name)).is_err(), "{name}");
    }
}

#[test]
fn relocated_win64_frames_and_crt_contracts() {
    let bytes = crt_fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, v)| v.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let compiler = volcanica::codegen::framed::RangeCompiler::new(&a).unwrap();
    for name in ["gs_site", "gs_short", "gs_mismatch", "gs_missing"] {
        let pc = entry(name);
        let row = a.map().lookup(pc).unwrap().range;
        let (_, _, proof) = a.relative_eh_graph(row).unwrap();
        assert!(proof.cookie.is_some());
        let mut trace = vec![];
        let result = compiler.compile_traced(row.end_rva, |s, e| trace.push((s, format!("{e:#}"))));
        if name == "gs_site" {
            let Ok(volcanica::codegen::framed::CompiledRange::Fixed(body)) = result else {
                panic!("missing protected caller proof {trace:?}")
            };
            let contract = body.input_contract.unwrap();
            assert_eq!(contract.callers.len(), 1);
            let site = &contract.callers[0];
            assert_eq!(site.caller_rva, pc);
            assert_eq!(site.handler_rva, Some(proof.handler_rva));
            assert_eq!(site.allocation, Some(40));
            assert!(site.blocker.is_none() && site.missing.is_empty());
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
    for name in ["gs_delayed", "gs_after", "state_before_save"] {
        let pc = entry(name);
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        let Ok(volcanica::codegen::framed::CompiledRange::Regions(body)) = result else {
            panic!("{name} {trace:?}")
        };
        let fragment = &body.fragment;
        assert_eq!(fragment.retained, 0);
        let xdata = fragment.pending_unwind.as_ref().unwrap();
        let base = fragment.pending_unwind_rva.unwrap();
        let word = |i: usize| u32::from_le_bytes(xdata[i..i + 4].try_into().unwrap());
        let trailer = 4 + usize::from(xdata[2]).next_multiple_of(2) * 2;
        let info = (word(trailer + 4) - base) as usize;
        assert_eq!(word(info), 0x19930522);
        assert_eq!(word(info + 24), base + info as u32 + 40);
        assert_eq!(word(info + 40), fragment.begin_rva);
        if name.starts_with("gs_") {
            assert_eq!(info, trailer + 12);
            assert_eq!(
                word(trailer + 8),
                if name == "gs_delayed" { 50 } else { 51 }
            );
            let row = a.map().lookup(pc).unwrap().range;
            assert!(a.relative_eh_graph(row).is_err());
        } else {
            assert_eq!(info, trailer + 8);
        }
    }
    let mut trace = vec![];
    let tail =
        compiler.compile_traced(entry("probed_ok"), |s, e| trace.push((s, format!("{e:#}"))));
    assert!(
        matches!(tail,Ok(volcanica::codegen::framed::CompiledRange::Fixed(b)) if b.tails.len()==1 && b.tails[0].extended_frames.len()==1),
        "{trace:?}"
    );
    for name in [
        "gs_offset",
        "gs_overlap",
        "gs_flags",
        "wrong_state_before_save",
        "probed_bad_size",
        "probed_return_slot",
        "probed_fake",
        "probed_reentry",
    ] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    compiler.compile(entry("leave_process")).unwrap();
    compiler
        .structural_image()
        .lift(entry("leave_process"))
        .unwrap();
    assert!(
        compiler
            .structural_image()
            .lift(entry("cleanup_only"))
            .is_err()
    );
    let mut trace = Vec::new();
    let result = compiler.compile_traced(entry("flush_tail"), |s, e| {
        trace.push((s, format!("{e:#}")))
    });
    let volcanica::codegen::framed::CompiledRange::Fixed(flush) =
        result.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("{trace:?}")
    };
    assert_eq!(flush.tails[0].register_imports.len(), 1);
    assert!(flush.tails[0].open_successors.is_empty());
    assert!(compiler.compile(entry("variadic_tail")).is_err());

    for name in [
        "saved_above",
        "overlaps_save",
        "padded_overlap",
        "missing_write",
        "internal_child",
        "external_child",
        "branch_missing",
        "branch_overlap",
    ] {
        let child = a.map().lookup(entry(name)).unwrap().range.end_rva;
        let target = a.map().lookup(child).unwrap().range.end_rva;
        let mut trace = Vec::new();
        let body = compiler.compile_traced(target, |s, e| trace.push((s, format!("{e:#}"))));
        if matches!(name, "saved_above" | "internal_child") {
            let volcanica::codegen::framed::CompiledRange::Fixed(f) =
                body.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
            else {
                panic!("expected fixed body")
            };
            let caller = &f.input_contract.as_ref().unwrap().callers[0];
            assert_eq!(caller.caller_rva, child);
            assert_eq!(caller.allocation, Some(40));
        } else {
            assert!(body.is_err(), "{name}");
        }
    }
    let mut diagnostics = Vec::new();
    let guarded = compiler.compile_traced(entry("vector_cookie"), |stage, e| {
        diagnostics.push((stage, format!("{e:#}")))
    });
    assert!(
        matches!(
            guarded,
            Ok(volcanica::codegen::framed::CompiledRange::Regions(_))
        ),
        "{diagnostics:?}"
    );
    assert!(compiler.compile(entry("mismatched_cookie_save")).is_err());
    for name in ["word_cookie", "isolated_cookie"] {
        let mut trace = vec![];
        let pc = entry(name);
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        let volcanica::codegen::framed::CompiledRange::Regions(body) =
            result.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("missing cookie region {name}")
        };
        assert_eq!(body.fragment.retained, 0);
        assert!(body.fragment.begin_rva > pc);
        if name == "word_cookie" {
            assert!(
                body.fragment
                    .bytes
                    .windows(3)
                    .any(|w| w == [0x66, 0xf3, 0xab])
            );
        } else {
            assert!(
                body.landing_evidence
                    .values()
                    .any(|p| p.target % 8 == 4 && p.corroborating_edge.is_none())
            );
        }
    }
    for name in ["bad_word_cookie", "unsafe_cookie_tail", "stack_cookie"] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    for name in [
        "processor_unsaved",
        "processor_clobber",
        "processor_overlap",
        "processor_checker",
    ] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    let mut errors = vec![];
    let query = compiler.compile_traced(entry("processor_ok"), |s, e| {
        errors.push((s, format!("{e:#}")))
    });
    assert!(
        matches!(
            query,
            Ok(volcanica::codegen::framed::CompiledRange::Regions(_))
        ),
        "{errors:?}"
    );
    for name in ["homed_ok", "homed_padded", "tail_check_ok"] {
        let row = a.map().lookup(entry(name)).unwrap().range;
        assert!(a.cookie_handler(row).is_err());
        assert_eq!(a.region_cookie_handler(row).unwrap().slot, 32);
        let mut trace = vec![];
        let result = compiler.compile_traced(entry(name), |s, e| trace.push((s, format!("{e:#}"))));
        assert!(
            matches!(
                result,
                Ok(volcanica::codegen::framed::CompiledRange::Regions(_))
            ),
            "{name} {trace:?}"
        );
    }
    for name in ["homed_bad", "homed_padded_bad", "tail_check_bad"] {
        assert!(
            a.region_cookie_handler(a.map().lookup(entry(name)).unwrap().range)
                .is_err()
        );
        assert!(compiler.compile(entry(name)).is_err());
    }
    let mut diagnostics = Vec::new();
    for name in ["split_exit_ok", "split_exit_unlisted", "split_exit_wrong"] {
        let pc = entry(name);
        let owner = a.map().lookup(pc).unwrap().range;
        assert!(a.region_cookie_handler(owner).is_err());
        assert!(a.split_cookie_descriptor(owner).is_ok());
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        if name != "split_exit_ok" {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let Ok(volcanica::codegen::framed::CompiledRange::Joined(body)) = result else {
            panic!("{name} {trace:?}")
        };
        assert_eq!(body.sources.len(), 2);
        assert_eq!(body.runtime[0].unwind_rva, owner.unwind_rva);
        assert_eq!(&body.xdata[..8], &[34, 0, 2, 0, 1, 0x16, 0, 6]);
        assert_eq!(body.xdata.len(), 20);
        let child = body.sources[1];
        assert_eq!(
            body.member(child.begin_rva, child.end_rva).unwrap().last(),
            Some(&0xc3)
        );
    }
    for name in ["split_gs_ok", "split_gs_wrong_slot", "split_gs_stale"] {
        let pc = entry(name);
        let owner = a.map().lookup(pc).unwrap().range;
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        if name != "split_gs_ok" {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let Ok(volcanica::codegen::framed::CompiledRange::Joined(body)) = result else {
            panic!("{name} {trace:?}")
        };
        assert_eq!(a.split_unwind_end(owner).unwrap(), owner.unwind_rva + 20);
        assert_eq!(body.sources.len(), 2);
        let moved = body.runtime[0];
        assert_eq!(moved.unwind_rva, owner.unwind_rva);
        assert_ne!(moved.begin_rva, pc);
        assert!(body.runtime[1].begin_rva - moved.end_rva < 24);
        assert_eq!(body.runtime[1].unwind_rva, body.xdata_rva);
        for (word, value) in
            body.xdata[4..]
                .chunks_exact(4)
                .zip([moved.begin_rva, moved.end_rva, moved.unwind_rva])
        {
            assert_eq!(word, value.to_le_bytes());
        }
        assert_eq!(body.xdata.len(), 16);
        let target = |base: u32, code: &[u8]| {
            (base + 11)
                .checked_add_signed(i32::from_le_bytes(code[7..11].try_into().unwrap()))
                .unwrap()
        };
        assert_eq!(
            target(pc, a.code_bytes(pc, owner.end_rva).unwrap()),
            target(moved.begin_rva, body.member(pc, owner.end_rva).unwrap())
        );
    }
    for name in [
        "cookie_v2_ok",
        "cookie_v2_bad_ep",
        "cookie_v2_short",
        "cookie_v2_missing",
        "plain_v2_ok",
        "plain_v2_bad_ep",
        "plain_v2_missing",
    ] {
        let pc = entry(name);
        let reader = a.map().lookup(pc).unwrap().range.end_rva;
        let mut trace = vec![];
        let parent = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        if name == "cookie_v2_ok" {
            let Ok(volcanica::codegen::framed::CompiledRange::Regions(body)) = parent else {
                panic!("{name} {trace:?}")
            };
            let original = a.code_bytes(pc, reader).unwrap();
            let copy = &body.fragment;
            let target = |base: u32, code: &[u8]| {
                let disp = i32::from_le_bytes(code[7..11].try_into().unwrap());
                (base + 11).checked_add_signed(disp).unwrap()
            };
            assert_ne!(copy.begin_rva, pc);
            assert_eq!(target(pc, original), target(copy.begin_rva, &copy.bytes));
            assert_eq!(original[..7], copy.bytes[..7]);
            assert_eq!(original[11..19], copy.bytes[11..19]);
            assert_eq!(original.last(), copy.bytes.last());
        } else if name == "cookie_v2_bad_ep" {
            assert!(parent.is_err());
        }
        let child = compiler.compile_traced(reader, |s, e| trace.push((s, format!("{e:#}"))));
        if matches!(name, "cookie_v2_ok" | "plain_v2_ok") {
            let volcanica::codegen::framed::CompiledRange::Fixed(body) =
                child.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
            else {
                panic!("missing caller proof {trace:?}")
            };
            let site = &body.input_contract.as_ref().unwrap().callers[0];
            assert_eq!(site.allocation, Some(40));
            assert_eq!(site.caller_rva, pc);
            assert_eq!(site.handler_rva.is_some(), name == "cookie_v2_ok");
        } else {
            assert!(child.is_err(), "{name} {trace:?}");
        }
    }
    for name in ["packed_save", "late_after_call", "early_remainder"] {
        let mut trace = vec![];
        let pc = entry(name);
        let body = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        let volcanica::codegen::framed::CompiledRange::Fixed(body) =
            body.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("missing relocated proof {name}")
        };
        assert_eq!(body.fragment.retained, 0);
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
    }
    for name in [
        "wrong_packed_slot",
        "late_clobber",
        "changed_dividend",
        "changed_save",
    ] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    let bits = compiler.compile_traced(entry("immediate_bits"), |stage, e| {
        diagnostics.push((stage, format!("{e:#}")))
    });
    assert!(
        matches!(bits, Ok(volcanica::codegen::framed::CompiledRange::Fixed(b)) if b.fragment.retained == 0),
        "{diagnostics:?}"
    );
    assert!(compiler.compile(entry("variable_bits")).is_err());
    assert!(compiler.compile(entry("return_bit")).is_err());
    let mut trace = vec![];
    let leaf = compiler.compile_traced(entry("leaf_ok"), |s, e| trace.push((s, format!("{e:#}"))));
    let volcanica::codegen::framed::CompiledRange::Fixed(leaf) =
        leaf.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("missing relocation evidence {trace:?}")
    };
    assert_eq!(leaf.landing_evidence.len(), 1);
    assert!(compiler.compile(entry("leaf_pop")).is_err());
    for name in ["padded_ok", "dispatch_ok", "dispatch_stop", "padded_chain"] {
        let pc = entry(name);
        let mut trace = vec![];
        let body = compiler
            .compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))))
            .unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"));
        match body {
            volcanica::codegen::framed::CompiledRange::Fixed(mut b) if name == "padded_ok" => {
                assert_eq!(b.landing_evidence.len(), 1);
                assert_eq!(b.fragment.retained, 0);
                compiler.verify_relocation_slots(pc, &b.fragment).unwrap();
                b.fragment.bytes[0] ^= 1;
                assert!(compiler.verify_relocation_slots(pc, &b.fragment).is_err());
            }
            volcanica::codegen::framed::CompiledRange::Fixed(b)
                if matches!(name, "dispatch_ok" | "dispatch_stop") =>
            {
                assert_eq!(b.tails.len(), 1)
            }
            volcanica::codegen::framed::CompiledRange::Joined(_) if name == "padded_chain" => {}
            _ => panic!("unexpected proof for {name} {trace:?}"),
        }
    }
    for name in [
        "padded_bad",
        "dispatch_alias",
        "dispatch_missing",
        "dispatch_returns",
        "padded_wrong",
    ] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    let anchored_pc = entry("anchored_nop");
    let anchored = compiler.compile(anchored_pc).unwrap();
    let volcanica::codegen::framed::CompiledRange::Fixed(anchored) = anchored else {
        panic!("expected a trap-anchored landing")
    };
    let proof = anchored.landing_evidence.values().next().unwrap();
    assert_eq!(proof.target - proof.padding_start, 25);
    compiler
        .verify_relocation_slots(anchored_pc, &anchored.fragment)
        .unwrap();
    assert!(compiler.compile(entry("anchored_bad")).is_err());
    let mut adapter_trace = vec![];
    let adapter = compiler.compile_traced(entry("args_ok"), |s, e| {
        adapter_trace.push((s, format!("{e:#}")))
    });
    let volcanica::codegen::framed::CompiledRange::Fixed(adapter) =
        adapter.unwrap_or_else(|e| panic!("{e:#} {adapter_trace:?}"))
    else {
        panic!("expected packed argument adapters");
    };
    assert_eq!(adapter.landing_evidence.len(), 1);
    compiler
        .verify_relocation_slots(entry("args_ok"), &adapter.fragment)
        .unwrap();
    for invalid in ["args_stack", "args_inside"] {
        assert!(compiler.compile(entry(invalid)).is_err(), "{invalid}");
    }
    assert!(compiler.compile(entry("leaf_interior")).is_err());
    assert!(compiler.compile(entry("leaf_thunk")).is_ok());
    assert!(compiler.compile(entry("leaf_bad_thunk")).is_err());
    let mut trace = vec![];
    let relay =
        compiler.compile_traced(entry("relay_ok"), |s, e| trace.push((s, format!("{e:#}"))));
    let volcanica::codegen::framed::CompiledRange::Fixed(body) =
        relay.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("missing relay evidence {trace:?}")
    };
    assert!(
        body.landing_evidence
            .values()
            .any(|e| e.forwarding_end.is_some())
    );
    assert!(compiler.compile(entry("relay_pop")).is_err());
    let single_pc = entry("relay_single");
    let single = compiler.compile(single_pc).unwrap();
    let volcanica::codegen::framed::CompiledRange::Fixed(single) = single else {
        panic!("expected independently bounded relay destination")
    };
    let proof = &single.landing_evidence[&(single_pc + 4)];
    assert_eq!(proof.forwarding_end, Some(single_pc - 4));
    assert_eq!(proof.length, 5);
    compiler
        .verify_relocation_slots(single_pc, &single.fragment)
        .unwrap();
    assert!(compiler.compile(entry("relay_single_pop")).is_err());
    let mut trace = vec![];
    let reload =
        compiler.compile_traced(entry("reload_ok"), |s, e| trace.push((s, format!("{e:#}"))));
    let volcanica::codegen::framed::CompiledRange::Joined(_) =
        reload.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("missing joined reload {trace:?}")
    };
    let mut trace = vec![];
    let inherited = compiler.compile_traced(entry("inherited_table"), |s, e| {
        trace.push((s, format!("{e:#}")))
    });
    let volcanica::codegen::framed::CompiledRange::Joined(body) =
        inherited.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("missing child table {trace:?}")
    };
    assert_eq!(body.sources.len(), 3);
    let data = body.sources[2];
    let remap_bytes = body.member(data.begin_rva, data.end_rva).unwrap();
    assert_eq!(&remap_bytes[12..], &[0, 1, 2, 0]);
    assert!(compiler.compile(entry("clobbered_table")).is_err());
    let mut trace = vec![];
    let pushed = compiler.compile_traced(entry("pushed_table"), |s, e| {
        trace.push((s, format!("{e:#}")))
    });
    assert!(
        matches!(
            pushed,
            Ok(volcanica::codegen::framed::CompiledRange::Joined(_))
        ),
        "{trace:?}"
    );
    assert!(compiler.compile(entry("wrong_push_table")).is_err());
    assert!(compiler.compile(entry("reload_bad")).is_err());
    assert!(compiler.compile(entry("reload_exposed")).is_err());
    let mut trace = vec![];
    let table = compiler.compile_traced(entry("exact_table"), |s, e| {
        trace.push((s, format!("{e:#}")))
    });
    let volcanica::codegen::framed::CompiledRange::Joined(joined) =
        table.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("missing joined table {trace:?}")
    };
    assert_eq!(joined.runtime.len(), 2);
    let tail = joined.sources[1];
    let words = joined.member(tail.begin_rva, tail.end_rva).unwrap();
    let delta = joined.runtime[0].begin_rva - joined.sources[0].begin_rva;
    for (src, dst) in a
        .code_bytes(tail.begin_rva, tail.end_rva)
        .unwrap()
        .as_chunks::<4>()
        .0
        .iter()
        .zip(words.as_chunks::<4>().0)
    {
        assert_eq!(u32::from_le_bytes(*src) + delta, u32::from_le_bytes(*dst));
    }
    assert!(compiler.compile(tail.begin_rva).is_err());
    assert!(compiler.compile(entry("extra_word")).is_err());
    let mut trace = vec![];
    let captured = compiler.compile_traced(entry("captured_ok"), |s, e| {
        trace.push((s, format!("{e:#}")))
    });
    let volcanica::codegen::framed::CompiledRange::Fixed(saved) =
        captured.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("missing fixed save {trace:?}")
    };
    assert_eq!(saved.fragment.retained, 0);
    compiler
        .verify_relocation_slots(entry("captured_ok"), &saved.fragment)
        .unwrap();
    for name in ["captured_wrong_slot", "captured_killed", "captured_return"] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    let mut trace = vec![];
    let adapter = compiler.compile_traced(entry("import_adapter"), |s, e| {
        trace.push((s, format!("{e:#}")))
    });
    let Ok(volcanica::codegen::framed::CompiledRange::Independent(adapter, None)) = adapter else {
        panic!("import adapter {trace:?}");
    };
    assert_eq!(adapter.indirect_tails.len(), 1);
    assert!(
        matches!(&adapter.indirect_tails[0].target, volcanica::codegen::framed::ExternalTarget::Slot { symbol: Some(name), .. } if name.ends_with("!fflush"))
    );
    let slot_target = |name| {
        let caller = a.at(entry(name)).unwrap();
        assert!(!caller.issues.is_empty());
        caller
            .instructions()
            .find(|l| l.instruction.mnemonic == "call")
            .unwrap()
            .instruction
            .direct_target()
            .unwrap() as u32
    };
    let mut trace = vec![];
    let fill = compiler.compile_traced(slot_target("slot_init"), |s, e| {
        trace.push((s, format!("{e:#}")))
    });
    let Ok(volcanica::codegen::framed::CompiledRange::Fixed(fill)) = fill else {
        panic!("slot caller {trace:?}");
    };
    assert_eq!(fill.input_contract.as_ref().unwrap().minimum_slots, 5);
    for name in ["slot_missing", "slot_extra"] {
        assert!(compiler.compile(slot_target(name)).is_err(), "{name}");
    }
    for name in ["init_local", "init_base"] {
        let pc = entry(name);
        let row = a.map().lookup(pc).unwrap();
        let u = row.unwind.as_ref().unwrap();
        assert!(u.prologue_size > u.codes[0].end_offset);
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        let Ok(volcanica::codegen::framed::CompiledRange::Fixed(body)) = result else {
            panic!("{name} {trace:?}");
        };
        assert_eq!(
            body.fragment.runtime.unwrap().unwind_rva,
            row.range.unwind_rva
        );
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
    }
    for name in ["init_saved", "init_return", "init_unsaved"] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    for name in ["query_local", "captured_fill"] {
        let pc = entry(name);
        let mut trace = vec![];
        let selected = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        let Ok(volcanica::codegen::framed::CompiledRange::Fixed(body)) = selected else {
            panic!("{name} {trace:?}");
        };
        assert_eq!(body.fragment.retained, 0);
        assert_eq!(
            body.fragment.bytes,
            a.code_bytes(pc, a.map().lookup(pc).unwrap().range.end_rva)
                .unwrap()
        );
    }
    for name in ["query_return", "captured_overwrite"] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    let cpu = entry("cpu_features");
    let mut trace = vec![];
    let selected = compiler.compile_traced(cpu, |s, e| trace.push((s, format!("{e:#}"))));
    let volcanica::codegen::framed::CompiledRange::Fixed(body) =
        selected.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("expected fixed CPU leaf")
    };
    assert_eq!(body.fragment.retained, 0);
    assert_eq!(
        body.fragment.bytes,
        a.code_bytes(cpu, a.map().lookup(cpu).unwrap().range.end_rva)
            .unwrap()
    );
    assert!(compiler.compile(entry("clobbered_rbx")).is_err());
    assert!(compiler.compile(entry("unsaved_rbx")).is_err());
    assert!(compiler.compile(entry("trailing_fault")).is_err());
    for name in [
        "device_effects",
        "stream_external",
        "stream_indexed",
        "stream_ymm",
        "stream_zmm",
        "sample_counter",
    ] {
        let pc = entry(name);
        assert!(!a.at(pc).unwrap().issues.is_empty());
        let mut trace = Vec::new();
        let result = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
        let volcanica::codegen::framed::CompiledRange::Fixed(mut body) =
            result.unwrap_or_else(|err| panic!("{name}: {err:#} {trace:?}"))
        else {
            panic!("expected fixed slots for {name}");
        };
        body.ssa.verify().unwrap();
        assert_eq!(body.fragment.retained, 0);
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
        use volcanica::ir::{Location, Snapshot};
        match name {
            "device_effects" => {
                let err = body.ssa.run(&Default::default(), 1000).unwrap_err();
                assert!(format!("{err:#}").contains("external processor state"));
            }
            "stream_ymm" | "stream_zmm" => {
                assert!(
                    body.fragment
                        .bytes
                        .ends_with(&[0x5b, 0xc5, 0xf8, 0x77, 0xc3])
                );
            }
            "stream_indexed" => {
                let mut memory = Snapshot::default();
                memory.scratch(0x1000, 16).unwrap();
                let run = |index| {
                    body.ssa.run_with_memory(
                        &[(Location::Rcx, 0x1000), (Location::Rdx, index)].into(),
                        &memory,
                        1000,
                    )
                };
                assert_eq!(run(8).unwrap().stores, 2);
                assert!(run(9).is_err());
                assert!(run(16).is_err());
            }
            "stream_external" => {
                let mut memory = Snapshot::default();
                memory.scratch(0x1000, 64).unwrap();
                let run = |address| {
                    body.ssa
                        .run_with_memory(&[(Location::Rcx, address)].into(), &memory, 1000)
                };
                assert_eq!(run(0x1000).unwrap().stores, 3);
                assert!(run(0x1001).is_err());
                assert!(run(0x1030).is_err());
            }
            _ => {
                let run = body.ssa.run(&Default::default(), 1000).unwrap();
                assert_eq!(run.outputs[&Location::Rax].known, 0xffff_ffff_0000_0000);
                assert_eq!(run.outputs[&Location::Rdx].known, 0xffff_ffff_0000_0000);
            }
        }
        body.fragment.bytes[0] ^= 2;
        assert!(
            compiler
                .verify_relocation_slots(pc, &body.fragment)
                .is_err()
        );
        assert!(!a.at(pc).unwrap().issues.is_empty());
    }
    for name in [
        "stream_return",
        "stream_stack",
        "stream_bad_pop",
        "stream_nonvolatile",
        "stream_frame_index",
        "device_bad_return",
        "bad_counter_frame",
    ] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    let pc = entry("fast_fail");
    let mut trace = Vec::new();
    let selected = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
    let volcanica::codegen::framed::CompiledRange::Fixed(mut fast) =
        selected.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("expected fixed relocation");
    };
    assert_ne!(fast.fragment.begin_rva, pc);
    assert_eq!(&fast.fragment.bytes[8..10], &[0xcd, 0x29]);
    compiler
        .verify_relocation_slots(pc, &fast.fragment)
        .unwrap();
    fast.fragment.bytes[9] = 0x28;
    assert!(
        compiler
            .verify_relocation_slots(pc, &fast.fragment)
            .is_err()
    );
    assert!(compiler.compile(entry("other_interrupt")).is_err());
    let pc = entry("recursive_entry");
    let mut trace = Vec::new();
    let selected = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
    let volcanica::codegen::framed::CompiledRange::Fixed(recursive) =
        selected.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("expected fixed recursion");
    };
    let mut relocated = recursive.fragment;
    compiler.verify_relocation_slots(pc, &relocated).unwrap();
    assert_eq!(&relocated.bytes[10..15], &[0xe8, 0xf1, 0xff, 0xff, 0xff]);
    relocated.bytes[11..15].copy_from_slice(&(-11i32).to_le_bytes());
    assert!(compiler.verify_relocation_slots(pc, &relocated).is_err());
    assert!(compiler.compile(entry("recursive_interior")).is_err());
    let sibling = |name| a.map().lookup(entry(name)).unwrap().range.end_rva;
    let pc = sibling("relay_valid");
    let mut trace = Vec::new();
    let selected = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
    let volcanica::codegen::framed::CompiledRange::Fixed(home) =
        selected.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("expected conditional home read");
    };
    assert_eq!(home.paired_reads.len(), 1);
    assert_eq!(home.paired_reads[0].entry_offset, 8);
    assert!(home.input_contract.is_none());
    for name in [
        "relay_bad_release",
        "relay_no_shadow",
        "relay_return",
        "relay_extra",
    ] {
        assert!(compiler.compile(sibling(name)).is_err(), "{name}");
    }
    let pc = entry("aligned_fault");
    let target = pc + a.map().headers.image_size.next_multiple_of(65536);
    let mut out = compiler
        .structural_image()
        .lift(pc)
        .unwrap()
        .relocate(target)
        .unwrap();
    compiler.verify_relocation_slots(pc, &out).unwrap();
    let gap = out
        .bytes
        .windows(4)
        .position(|b| b == [0x0f, 0x1f, 0x40, 0])
        .unwrap();
    for pos in [gap, out.bytes.len() - 1] {
        out.bytes[pos] ^= 1;
        assert!(compiler.verify_relocation_slots(pc, &out).is_err());
        out.bytes[pos] ^= 1;
    }
    // A cleanup-only static C handler can supply caller evidence, but
    // only when all paths reaching the call wrote the fifth argument.
    for name in ["static_written", "static_skipped"] {
        let pc = entry(name);
        let end = a.map().lookup(pc).unwrap().range.end_rva;
        let result = compiler.compile(end);
        if name == "static_skipped" {
            assert!(result.is_err());
            continue;
        }
        let volcanica::codegen::framed::CompiledRange::Fixed(body) = result.unwrap() else {
            panic!("missing static C caller proof")
        };
        let c = body.input_contract.unwrap();
        assert_eq!(c.callers.len(), 1);
        let site = &c.callers[0];
        assert_eq!(site.caller_rva, pc);
        assert_eq!(site.handler_rva, Some(entry("static_c")));
        assert_eq!(site.allocation, Some(40));
        assert!(site.blocker.is_none() && site.missing.is_empty());
    }
    for name in ["static_except", "static_finally"] {
        let pc = entry(name);
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        let volcanica::codegen::framed::CompiledRange::Exception(body) =
            result.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("missing static table")
        };
        let moved = &body.fragment;
        let range = &body.ssa.table().ranges[0];
        let record = moved.pending_unwind.as_ref().unwrap();
        let scope = &record[record.len() - 16..];
        let field = |n: usize| u32::from_le_bytes(scope[n..n + 4].try_into().unwrap());
        assert_eq!(field(0), moved.begin_rva + range.start_offset);
        assert_eq!(field(4), moved.begin_rva + range.end_offset);
        assert_eq!(field(8), range.action);
        assert_eq!(
            field(12),
            range.landing_offset.map_or(0, |pc| pc + moved.begin_rva)
        );
        assert_eq!(body.ssa.table().handler_rva, entry("static_c"));
        assert_eq!(moved.retained, 0);
        assert!(
            a.at(pc)
                .unwrap()
                .exception
                .unwrap()
                .handler
                .unwrap()
                .scopes
                .is_none()
        );
    }
    let handler = entry("static_c");
    let code = a.code_bytes(handler, handler + 507).unwrap();
    let at = bytes.windows(code.len()).position(|s| s == code).unwrap();
    for offset in [0x56, 188, 273, 0x1bf] {
        let mut altered = bytes.clone();
        altered[at + offset] ^= 1;
        let other = Analyzer::new(&altered).unwrap();
        let alt = volcanica::codegen::framed::RangeCompiler::new(&other).unwrap();
        assert!(alt.compile(entry("static_except")).is_err(), "{offset}");
        assert!(alt.compile(entry("static_finally")).is_err(), "{offset}");
    }
    for name in ["c_gap_jmp", "c_gap_local", "c_gap_inc"] {
        let pc = entry(name);
        let volcanica::codegen::framed::CompiledRange::Exception(body) = compiler
            .compile(pc)
            .unwrap_or_else(|e| panic!("{name}: {e:#}"))
        else {
            panic!("missing C table")
        };
        let table = body.ssa.table();
        let landing = table.ranges[0].landing_offset.unwrap();
        let moved = &body.fragment;
        assert_ne!(pc, moved.begin_rva);
        assert_eq!(
            moved.bytes,
            a.code_bytes(pc, pc + u32::try_from(moved.bytes.len()).unwrap())
                .unwrap()
        );
        let unwind = moved.pending_unwind.as_ref().unwrap();
        assert_eq!(
            u32::from_le_bytes(unwind[unwind.len() - 4..].try_into().unwrap()),
            moved.begin_rva + landing
        );
        let graph = a
            .survey_with_roots(pc, &std::collections::BTreeSet::from([pc + landing]))
            .unwrap();
        assert_eq!(graph.unvisited.len(), 1);
        assert!(a.preserved_gap_bytes(&graph).is_err());
        assert!(a.independent_alignment(&graph).is_err());
    }
    for name in [
        "c_gap_mid",
        "c_gap_return",
        "c_gap_rip",
        "c_gap_call",
        "c_gap_indirect",
        "c_gap_index",
        "c_gap_truncated",
        "c_gap_other",
    ] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    {
        let pc = entry("c_scope_leaf");
        let volcanica::codegen::framed::CompiledRange::Exception(body) =
            compiler.compile(pc).unwrap()
        else {
            panic!("missing C landing")
        };
        assert_eq!(body.landing_evidence.len(), 1);
        let (&call, proof) = body.landing_evidence.iter().next().unwrap();
        let rel = (call - pc) as usize;
        let moved = &body.fragment;
        assert_eq!(moved.bytes[rel], 0xe8);
        let dest = i32::from_le_bytes(moved.bytes[rel + 1..rel + 5].try_into().unwrap());
        assert_eq!(
            (moved.begin_rva + call - pc + 5).checked_add_signed(dest),
            Some(proof.target)
        );
        assert!(compiler.compile(entry("c_scope_mid")).is_err());
    }
    for name in ["c_home", "c_local", "cap_home", "cap_local"] {
        let pc = entry(name);
        let body = compiler
            .compile(pc)
            .unwrap_or_else(|e| panic!("{name} {e:#}"));
        let volcanica::codegen::framed::CompiledRange::Exception(body) = body else {
            panic!("missing scope table")
        };
        let moved = &body.fragment;
        assert_ne!(moved.begin_rva, pc);
        let range = &body.ssa.table().ranges[0];
        let record = moved.pending_unwind.as_ref().unwrap();
        let scope = &record[record.len() - 16..];
        for (at, off) in [
            (0, range.start_offset),
            (4, range.end_offset),
            (12, range.landing_offset.unwrap()),
        ] {
            assert_eq!(
                u32::from_le_bytes(scope[at..at + 4].try_into().unwrap()),
                moved.begin_rva + off
            );
        }
    }
    for name in [
        "c_home_wrong",
        "c_local_wrong",
        "cap_return",
        "cap_saved",
        "cap_straddle",
        "cap_nonzero",
        "cap_partial",
        "cap_high_byte",
        "cap_escape",
        "cap_indexed",
    ] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
    for name in ["aligned_fault", "stack_copy", "process_stop"] {
        let mut trace = Vec::new();
        compiler
            .compile_traced(entry(name), |s, e| trace.push((s, format!("{e:#}"))))
            .unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"));
    }
    for name in ["return_write", "cleanup_returns", "wrong_save"] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
}

#[test]
fn checkpoint_chain_replays_base_across_two_children() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("chain.s"),
        r#"
.text
.macro owner label,variant
.p2align 6,0xcc
.globl \label
\label:
sub $40,%rsp
lea __ImageBase(%rip),%r8
\label\()_first:
test %ecx,%ecx
je 3f
.if \variant == 1
xor %r8d,%r8d
.endif
.if \variant == 2
.globl exposed_child
exposed_child:
.endif
\label\()_second:
mov %ecx,%eax
cmp $3,%eax
ja 3f
.byte 0x41,0x0f,0xb6,0x84,0x00
.rva \label\()_table+12
.byte 0x41,0x8b,0x8c,0x80
.rva \label\()_table
add %r8,%rcx
jmp *%rcx
1: xor %eax,%eax
add $40,%rsp
ret
2: mov $9,%eax
add $40,%rsp
ret
3: mov $-1,%eax
add $40,%rsp
ret
.p2align 2
\label\()_table:
.rva 1b,2b,1b
.if \variant == 3
.byte 0,1,3,0
.else
.byte 0,1,2,0
.endif
.if \variant == 4
.long 0
.endif
\label\()_end:
.section .xdata
.p2align 2
\label\()_info:
.byte 1,4,1,0,4,0x42,0,0
\label\()_chain:
.byte 0x21,0,0,0
.rva \label,\label\()_first,\label\()_info
.section .pdata
.rva \label,\label\()_first,\label\()_info
.rva \label\()_first,\label\()_second,\label\()_chain
.rva \label\()_second,\label\()_table,\label\()_chain
.rva \label\()_table,\label\()_end,\label\()_chain
.text
.endm
owner clean,0
owner changed,1
owner exposed,2
owner bad_index,3
owner extra_data,4
"#,
    )
    .unwrap();
    assert!(
        Command::new("gcc")
            .current_dir(dir.path())
            .args([
                "-shared",
                "-nostdlib",
                "-Wl,--entry,clean",
                "-Wl,--export-all-symbols",
                "chain.s",
                "-o",
                "chain.dll"
            ])
            .status()
            .unwrap()
            .success()
    );
    let bytes = fs::read(dir.path().join("chain.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, v)| v.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut trace = vec![];
    let result = compiler.compile_traced(entry("clean"), |s, e| trace.push((s, format!("{e:#}"))));
    let CompiledRange::Joined(body) = result.unwrap_or_else(|e| panic!("{e:#} {trace:?}")) else {
        panic!("expected a group")
    };
    assert_eq!(body.sources.len(), 4);
    let table = body.sources[3];
    let moved = body.member(table.begin_rva, table.end_rva).unwrap();
    assert_eq!(&moved[12..], &[0, 1, 2, 0]);
    let source = a.code_bytes(table.begin_rva, table.end_rva).unwrap();
    let delta = body.runtime[0].begin_rva - body.sources[0].begin_rva;
    for (src, dst) in source[..12]
        .as_chunks::<4>()
        .0
        .iter()
        .zip(moved[..12].as_chunks::<4>().0)
    {
        assert_eq!(u32::from_le_bytes(*src) + delta, u32::from_le_bytes(*dst));
    }
    assert!(compiler.compile(table.begin_rva).is_err());
    for name in ["changed", "exposed", "bad_index", "extra_data"] {
        assert!(compiler.compile(entry(name)).is_err(), "{name}");
    }
}

#[test]
fn live_image_cases_require_verified_repair_space() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("repair.s"),
        r#"
.text
.macro example name, space
.p2align 4
.globl \name
.seh_proc \name
\name:
.seh_endprologue
cmpq $2,%rcx
jbe 1f
mov %rdi,%r11
mov %rdx,%rdi
mov %rsi,%r10
mov %r8,%rsi
rep movsb
mov %r10,%rsi
mov %r11,%rdi
ret
.if \space
.byte 0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0
.endif
1:
lea __ImageBase(%rip),%r9
.byte 0x41,0x8b,0x84,0x89
.rva 4f
add %r9,%rax
jmp *%rax
4:
.rva 2f,3f,2f
2:
ret
3:
movl $7,%eax
sfence
ret
.seh_endproc
.endm
example restored,1
example missing,0
"#,
    )
    .unwrap();
    for (tool, args) in [
        ("as", &["-o", "repair.o", "repair.s"][..]),
        (
            "ld",
            &["-shared", "-e", "0", "-o", "repair.dll", "repair.o"][..],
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
    let image = fs::read(dir.path().join("repair.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let rows = &a.map().functions;
    assert_eq!(rows.len(), 2);
    let pc = rows[0].range.begin_rva;
    let mut trace = vec![];
    let CompiledRange::Fixed(body) = compiler
        .compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))))
        .unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("expected fixed placement")
    };
    let mut out = body.fragment;
    compiler.verify_relocation_slots(pc, &out).unwrap();
    let cases = out
        .references
        .iter()
        .filter(|r| r.kind == "image_case")
        .collect::<Vec<_>>();
    assert_eq!(cases.len(), 3);
    assert_eq!(cases[0].target_rva, cases[2].target_rva);
    let relay = (cases[0].target_rva - out.begin_rva) as usize;
    assert_eq!(out.bytes[relay], 0xb8);
    let word = (cases[0].relocated_rva - out.begin_rva) as usize;
    for off in [relay + 1, relay + 6, relay + 9, word, word + 8] {
        out.bytes[off] ^= 1;
        assert!(compiler.verify_relocation_slots(pc, &out).is_err());
        out.bytes[off] ^= 1;
    }
    assert!(compiler.compile(rows[1].range.begin_rva).is_err());
}

#[test]
fn guarded_stack_capture_is_local_to_the_framed_edge() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("guard.s"),
        r#"
.text
.macro example name, capture, body, saved
.p2align 4
.globl \name
.seh_proc \name
\name:
test %r8d,%r8d
jle 2f
mov %rsp,\capture
mov %rbx,8(\capture)
push %r14
.seh_pushreg %r14
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
mov %r9,%rbx
mov %r8d,%r14d
.if \body == 1
mov \capture,%rcx
.elseif \body == 2
mov $7,%al
.elseif \body == 3
mov 8(\capture),%rcx
.endif
mov (%rcx),\capture
mov %r14d,(%rbx)
mov \saved(%rsp),%rbx
add $32,%rsp
pop %r14
2:
ret
.seh_endproc
.endm
example restored,%rax,0,48
example other,%r11,0,48
example leaked,%rax,1,48
example partial,%rax,2,48
example load,%r11,3,48
example broken,%rax,0,40
"#,
    )
    .unwrap();
    for (tool, args) in [
        ("as", &["-o", "guard.o", "guard.s"][..]),
        (
            "ld",
            &["-shared", "-e", "0", "-o", "guard.dll", "guard.o"][..],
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
    let bytes = fs::read(dir.path().join("guard.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    assert_eq!(a.map().functions.len(), 6);
    for (n, row) in a.map().functions.iter().enumerate() {
        let pc = row.range.begin_rva;
        let result = compiler.compile(pc);
        if n >= 2 {
            assert!(result.is_err(), "invalid fixture {n}");
            continue;
        }
        let CompiledRange::Fixed(body) = result.unwrap() else {
            panic!("expected fixed guard")
        };
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
        assert_eq!(
            body.fragment.bytes,
            a.code_bytes(pc, row.range.end_rva).unwrap()
        );
    }
}

#[test]
fn relocated_exchange_preserves_the_original_image_slot() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("exchange.s"),
        r#"
.data
.p2align 3
slot:
.quad 0
.text
.macro example name, reg
.p2align 4
.globl \name
.seh_proc \name
\name:
.seh_endprologue
sfence
xchg \reg,slot(%rip)
ret
.seh_endproc
.endm
example restored,%ecx
example high,%r10
example bad,%rbx
example stack,%rsp
"#,
    )
    .unwrap();
    for (tool, args) in [
        ("as", &["-o", "exchange.o", "exchange.s"][..]),
        (
            "ld",
            &["-shared", "-e", "0", "-o", "exchange.dll", "exchange.o"][..],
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
    let bytes = fs::read(dir.path().join("exchange.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    assert_eq!(a.map().functions.len(), 4);
    for (n, row) in a.map().functions.iter().enumerate() {
        let pc = row.range.begin_rva;
        let result = compiler.compile(pc);
        if n >= 2 {
            assert!(result.is_err(), "fixture {n}");
            continue;
        }
        let CompiledRange::Fixed(body) = result.unwrap() else {
            panic!("expected fixed placement")
        };
        let mut out = body.fragment;
        compiler.verify_relocation_slots(pc, &out).unwrap();
        let src = a.code_bytes(pc, row.range.end_rva).unwrap();
        let pos = src.len() - 5;
        let address = |start: u32, bytes: &[u8]| {
            i64::from(start)
                + pos as i64
                + 4
                + i64::from(i32::from_le_bytes(bytes[pos..pos + 4].try_into().unwrap()))
        };
        assert_eq!(address(pc, src), address(out.begin_rva, &out.bytes));
        assert_eq!(out.bytes[..pos], src[..pos]);
        assert_ne!(src, out.bytes);
        out.bytes[pos] ^= 1;
        assert!(compiler.verify_relocation_slots(pc, &out).is_err());
        out.bytes[pos] ^= 1;
        out.bytes[pos - 1] ^= 8;
        assert!(compiler.verify_relocation_slots(pc, &out).is_err());
    }
}

#[test]
fn cleanup_tail_requires_initialized_private_homes() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let bytes = crt_fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for name in [
        "cleanup_ok",
        "cleanup_skip",
        "cleanup_partial",
        "cleanup_overlap",
        "cleanup_wrong",
        "cleanup_save",
        "cleanup_incoming",
    ] {
        let pc = *a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0;
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        if name != "cleanup_ok" {
            assert!(result.is_err(), "accepted {name}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("missing fixed tail")
        };
        assert_ne!(body.fragment.begin_rva, pc);
        assert_eq!(body.tails.len(), 1);
        let dest = a.map().lookup(pc).unwrap().range.end_rva;
        assert_eq!(body.tails[0].target_rva, dest);
        assert_eq!(body.tails[0].extended_frames, [dest]);
        assert!(body.tails[0].required.is_empty());
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .unwrap();
    }
}

fn tail_entry(a: &Analyzer<'_>, name: &str) -> u32 {
    *a.map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == name))
        .unwrap()
        .0
}

fn check_tail(bytes: &[u8], caller: &str, owner: &str) {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let a = Analyzer::new(bytes).unwrap();
    let pc = tail_entry(&a, caller);
    let dest = tail_entry(&a, owner);
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut trace = vec![];
    let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
    let CompiledRange::Fixed(body) = result.unwrap_or_else(|e| panic!("{caller} {e:#} {trace:?}"))
    else {
        panic!("missing fixed tail")
    };
    assert_ne!(body.fragment.begin_rva, pc);
    assert_eq!(body.tails.len(), 1);
    assert_eq!(body.tails[0].target_rva, dest);
    assert_eq!(body.tails[0].extended_frames, [dest]);
    assert!(body.tails[0].required.is_empty());
    compiler
        .verify_relocation_slots(pc, &body.fragment)
        .unwrap();
}

#[test]
fn relocated_tail_checks_fh4_return_body_and_continuation() {
    use volcanica::codegen::framed::RangeCompiler;
    let bytes = scope_fixture();
    check_tail(&bytes, "tail_index", "tail_index_owner");
    let a = Analyzer::new(&bytes).unwrap();
    let file = |name| {
        let pc = tail_entry(&a, name);
        let section = a.map().headers.section(pc).unwrap();
        (section.file_offset + pc - section.rva) as usize
    };
    let child = file("index_catcher");
    let owner = file("tail_index_owner");
    for (off, replacement) in [
        (
            child + 13,
            &[0x48, 0x8b, 0x45, 0x58, 0x31, 0xc0, 0x90, 0x90, 0x90, 0x90][..],
        ), // parent read, then index zero
        (child + 15, &[1][..]),    // nonexistent second continuation
        (child + 26, &[0x30][..]), // mismatched restore
        (owner + 8, &[0x48, 0x83, 0xec, 0x10, 0x90][..]), // unbalanced catch exit
    ] {
        let mut changed = bytes.clone();
        changed[off..off + replacement.len()].copy_from_slice(replacement);
        let invalid = Analyzer::new(&changed).unwrap();
        let compiler = RangeCompiler::new(&invalid).unwrap();
        assert!(
            compiler
                .compile(tail_entry(&invalid, "tail_index"))
                .is_err(),
            "accepted change at {off}"
        );
    }
}

#[test]
fn relocated_tail_requires_matching_adjacent_gs_records() {
    let bytes = crt_fixture();
    check_tail(&bytes, "adjacent_ok_tail", "adjacent_ok");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = volcanica::codegen::framed::RangeCompiler::new(&a).unwrap();
    for name in ["adjacent_wrong_slot_tail", "adjacent_stale_tail"] {
        assert!(
            compiler.compile(tail_entry(&a, name)).is_err(),
            "accepted {name}"
        );
    }
}
