//! Statically verify the synthetic PE. No diagnostic code is run.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]

use std::{fs, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::framed::{CompiledRange, RangeCompiler},
};

fn image(observation: &str, calculation: &str, second: &str) -> Vec<u8> {
    assemble(&format!(
        r#"
.text
.globl wrapper
.seh_proc wrapper
wrapper:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movl $0,%ecx
call observer
addq $40,%rsp
ret
.seh_endproc

.p2align 4
.seh_proc observer
observer:
pushq %rbp
.seh_pushreg rbp
leaq -64(%rsp),%rbp
subq $96,%rsp
.seh_stackalloc 96
.seh_endprologue
testl %ecx,%ecx
jz fallback
int $0x29
fallback:
{observation}
leaq 40(%rsp),%rcx
movq %rax,8(%rbp)
leaq 72(%rbp),%rax
{calculation}
movq %rax,64(%rsp)
call helper
movq 72(%rbp),%rax
{second}
addq $96,%rsp
popq %rbp
ret
.seh_endproc

.p2align 4
.seh_proc helper
helper:
.seh_endprologue
xorl %eax,%eax
ret
.seh_endproc
"#
    ))
}

fn assemble(source: &str) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("observer.s"), source).unwrap();
    fs::write(
        dir.path().join("crt.def"),
        "LIBRARY vcruntime140.dll\nEXPORTS\nmemset\nmemcpy\n",
    )
    .unwrap();
    for (tool, args) in [
        ("dlltool", &["-d", "crt.def", "-l", "crt.a"][..]),
        ("as", &["-o", "observer.o", "observer.s"][..]),
        (
            "ld",
            &[
                "-shared",
                "--export-all-symbols",
                "-e",
                "0",
                "-o",
                "observer.dll",
                "observer.o",
                "crt.a",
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
    fs::read(dir.path().join("observer.dll")).unwrap()
}

fn entry(a: &Analyzer<'_>) -> u32 {
    let wrapper = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|s| s == "wrapper"))
        .unwrap()
        .0;
    let target = a
        .at(wrapper)
        .unwrap()
        .instructions()
        .find_map(|l| l.instruction.direct_target())
        .unwrap();
    target.try_into().unwrap()
}

const FIRST: &str = "movq 72(%rbp),%rax";
const ADVANCE: &str = "movl $8,%r8d\naddq $8,%rax";
const LAST: &str = "movq %rax,56(%rsp)";

#[test]
fn two_diagnostic_reads_remain_paired_at_the_original_caller() {
    let file = image(FIRST, ADVANCE, LAST);
    let a = Analyzer::new(&file).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut failures = Vec::new();
    let result = compiler.compile_traced(entry(&a), |stage, err| {
        failures.push((stage, format!("{err:#}")))
    });
    let Ok(CompiledRange::Fixed(body)) = result else {
        panic!("{failures:?}")
    };
    let pin = body.pinned_return.as_ref().unwrap();
    assert_eq!(pin.read_rvas().len(), 2);
    assert_ne!(pin.read_rvas()[0], pin.read_rvas()[1]);
    assert_ne!(body.fragment.begin_rva, entry(&a));
    for &pc in pin.read_rvas() {
        assert!(body.paired_reads.iter().any(|op| op.source_rva == pc
            && op.entry_offset == 0
            && op.bytes == 8
            && op.read
            && !op.write));
    }
}

#[test]
fn diagnostic_aliases_and_overlapping_destinations_are_rejected() {
    for (load, advance, store) in [
        ("movl 72(%rbp),%eax", ADVANCE, LAST),
        (FIRST, "addq $4,%rax", LAST),
        (FIRST, "movq %rax,%rdx\naddq $8,%rax", LAST),
        (FIRST, ADVANCE, "movq %rax,40(%rsp)"),
        (FIRST, ADVANCE, "movq %rax,104(%rsp)"),
        (FIRST, ADVANCE, "movq %rax,16(%rsp)"),
    ] {
        let file = image(load, advance, store);
        let a = Analyzer::new(&file).unwrap();
        assert!(
            RangeCompiler::new(&a).unwrap().compile(entry(&a)).is_err(),
            "{load} {advance} {store}"
        );
    }
}

const SNAPSHOT: &str = r#"
.text
.globl wrapper
.seh_proc wrapper
wrapper:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call observer
addq $40,%rsp
ret
.seh_endproc
.p2align 4
.seh_proc observer
observer:
movq %rbx,8(%rsp)
pushq %rbp
.seh_pushreg rbp
leaq -0x4c0(%rsp),%rbp
subq $0x5c0,%rsp
.seh_stackalloc 0x5c0
.seh_savereg rbx,0x5d0
.seh_endprologue
testl %ecx,%ecx
jz fallback
int $0x29
fallback:
movq 0x4c8(%rbp),%rax
leaq 0x50(%rsp),%rcx
movq %rax,0xe8(%rbp)
xorl %edx,%edx
leaq 0x4c8(%rbp),%rax
movl $0x98,%r8d
addq $8,%rax
movq %rax,0x88(%rbp)
call memset
movq 0x4c8(%rbp),%rax
movq %rax,0x60(%rsp)
movq 0x5d0(%rsp),%rbx
addq $0x5c0,%rsp
popq %rbp
ret
.seh_endproc
"#;

#[test]
fn saved_home_address_is_only_snapshot_data_across_a_disjoint_clear() {
    let source = SNAPSHOT;
    for (from, to, ok) in [
        ("memset", "memset", true),
        ("memset", "memcpy", false),
        ("$0x98", "$0x99", false),
        ("0xe8(%rbp)", "0xe0(%rbp)", false),
        ("0x50(%rsp)", "0x80(%rsp)", false),
        ("0x60(%rsp)", "0x68(%rsp)", false),
        ("movq 0x5d0", "movq 0x88(%rbp),%rcx\nmovq 0x5d0", false),
    ] {
        let bytes = assemble(&source.replace(from, to));
        let a = Analyzer::new(&bytes).unwrap();
        let c = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = c.compile_traced(entry(&a), |stage, err| {
            trace.push((stage, format!("{err:#}")))
        });
        assert_eq!(result.is_ok(), ok, "{from} -> {to} {trace:?}");
    }
}

const SSE_FILL: &str = r#"
.intel_syntax noprefix
.data
features: .quad 0
.text
local_fill:
mov.s r11,rcx
movzx edx,dl
movabs r9,0x0101010101010101
imul r9,rdx
cmp r8,16
jbe unused
movq xmm0,r9
punpcklbw xmm0,xmm0
cmp r8,128
ja vectors
unused:
int3
vectors:
test byte ptr [rip+features],2
jne strings
movups [rcx],xmm0
add.s r8,rcx
add rcx,16
and rcx,-16
sub.s r8,rcx
mov.s r9,r8
shr r9,7
je tail
cmp.s r9,[rip+features]
ja streaming
cached:
movaps [rcx],xmm0
movaps [rcx+16],xmm0
add rcx,128
movaps [rcx-96],xmm0
movaps [rcx-80],xmm0
dec r9
movaps [rcx-64],xmm0
movaps [rcx-48],xmm0
movaps [rcx-32],xmm0
movapd [rcx-16],xmm0
jne cached
and r8,127
tail:
mov.s r9,r8
shr r9,4
je last
int3
last:
and r8,15
je done
movups [rcx+r8-16],xmm0
done:
mov.s rax,r11
ret
streaming:
movntps [rcx],xmm0
movntps [rcx+16],xmm0
add rcx,128
movntps [rcx-96],xmm0
movntps [rcx-80],xmm0
dec r9
movntps [rcx-64],xmm0
movntps [rcx-48],xmm0
movntps [rcx-32],xmm0
movntps [rcx-16],xmm0
jne streaming
sfence
and r8,127
jmp tail
strings:
push rdi
mov.s eax,edx
mov.s rdi,rcx
mov.s rcx,r8
rep stosb
mov.s rax,r11
pop rdi
ret
"#;

fn check_static_fill(helper: &str, from: &str, to: &str, ok: bool) {
    // Give the synthetic direct call a declared landing, independently
    // of the footprint proof being tested.
    let helper = helper.replace(
        "local_fill:",
        ".p2align 4\n.seh_proc local_fill\nlocal_fill:\n.seh_endprologue",
    );
    let source = SNAPSHOT.replace("call memset", "call local_fill") + &helper + "\n.seh_endproc\n";
    assert!(source.contains(from));
    let bytes = assemble(&source.replace(from, to));
    let a = Analyzer::new(&bytes).unwrap();
    let c = RangeCompiler::new(&a).unwrap();
    let mut trace = Vec::new();
    let result = c.compile_traced(entry(&a), |stage, err| {
        trace.push((stage, format!("{err:#}")))
    });
    assert_eq!(result.is_ok(), ok, "{from} -> {to} {trace:?}");
    if let Ok(body) = result {
        let CompiledRange::Fixed(body) = body else {
            panic!("expected a conditional fixed body")
        };
        assert_eq!(body.pinned_return.unwrap().read_rvas().len(), 2);
    }
}

#[test]
fn static_clear_checks_even_inactive_dispatch_paths() {
    for (from, to, ok) in [
        ("unused:", "unused:", true),
        ("mov.s rdi,rcx", "mov.s rdi,rax", false),
        ("movntps [rcx-16]", "movntps [rcx]", false),
        ("rcx+r8-16", "rcx+r8-8", false),
        ("ja streaming", "ja unused", false),
        ("$0x98", "$0x99", false),
    ] {
        check_static_fill(SSE_FILL, from, to, ok);
    }
}

#[test]
fn cached_clear_requires_both_string_and_vector_footprints() {
    let helper = SSE_FILL
        .replace(
            "ja vectors\nunused:\nint3\nvectors:\ntest byte ptr [rip+features],2\njne strings",
            r#"jbe unused
bt dword ptr [rip+features],1
jnc vectors
mov.s eax,edx
mov.s rdx,rdi
mov.s rdi,rcx
mov.s rcx,r8
rep stosb
mov.s rdi,rdx
mov.s rax,r11
ret
unused:
int3
vectors:"#,
        )
        .replace(
            "cmp.s r9,[rip+features]\nja streaming",
            ".byte 0x66,0x0f,0x1f,0x44,0,0",
        )
        .replace("movups [rcx+r8-16]", "movups [r8+rcx-16]");
    let (body, _) = helper.split_once("streaming:").unwrap();
    for (from, to, ok) in [
        ("jnc vectors", "jnc vectors", true),
        ("[r8+rcx-16]", "[rcx+r8-16]", true),
        ("jnc vectors", "jnc cached", false),
        ("jbe unused", "ja unused", false),
        ("mov.s rdi,rdx", "mov.s rdi,rcx", false),
        ("mov.s rcx,r8", "mov.s rcx,r9", false),
        ("movaps [rcx+16]", "movaps [rcx-16]", false),
        ("[r8+rcx-16]", "[r8+rcx-8]", false),
        ("0x1f,0x44", "0x11,0x44", false),
    ] {
        check_static_fill(body, from, to, ok);
    }
}

const AVX_FILL: &str = r#"
.intel_syntax noprefix
.data
features: .quad 0
.section .rdata,"dr"
.balign 4
wide_slots:
.long 0,0,0,0
.rva four
.rva five
narrow_slots:
.long 0
.rva one
.text
local_fill:
mov.s rax,rcx
mov.s r9,rcx
lea r10,[rip+__ImageBase]
movzx edx,dl
movabs r11,0x0101010101010101
imul r11,rdx
movq xmm0,r11
cmp r8,15
ja broadcast
int3
broadcast:
punpcklqdq xmm0,xmm0
cmp r8,32
ja vectors
int3
vectors:
cmp dword ptr [rip+features],3
jb narrow
cmp r8,[rip+features]
jbe wide
cmp r8,[rip+features]
ja wide
test byte ptr [rip+features],2
jne strings
wide:
vinsertf128 ymm0,ymm0,xmm0,1
mov.s r9,rcx
and r9,31
sub r9,32
sub.s rcx,r9
sub.s rdx,r9
add.s r8,r9
cmp r8,256
jbe tail32
int3
tail32:
lea r9,[r8+31]
and r9,-32
mov.s r11,r9
shr r11,5
.byte 0x47,0x8b,0x9c,0x9a
.rva wide_slots
add.s r11,r10
jmp r11
five:
vmovdqu [rcx+r9-160],ymm0
four:
vmovdqu [rcx+r9-128],ymm0
vmovdqu [rcx+r9-96],ymm0
vmovdqu [rcx+r9-64],ymm0
vmovdqu [rcx+r8-32],ymm0
vmovdqu [rax],ymm0
vzeroupper
ret
strings:
push rdi
mov.s eax,edx
mov.s rdi,rcx
mov.s rcx,r8
rep stosb
mov.s rax,r9
pop rdi
ret
narrow:
cmp r8,[rip+features]
jbe vector16
test byte ptr [rip+features],2
jne strings
vector16:
mov.s r9,rcx
and r9,15
sub r9,16
sub.s rcx,r9
sub.s rdx,r9
add.s r8,r9
cmp r8,128
jbe tail16
.byte 0x66,0x66,0x66,0x66,0x66,0x0f,0x1f,0x84,0,0,0,0,0
chunk:
movdqa [rcx],xmm0
.irp d,16,32,48,64,80,96,112
movdqa [rcx+\d],xmm0
.endr
add rcx,128
sub r8,128
cmp r8,128
jae chunk
tail16:
lea r9,[r8+15]
and r9,-16
mov.s r11,r9
shr r11,4
.byte 0x47,0x8b,0x9c,0x9a
.rva narrow_slots
add.s r11,r10
jmp r11
one:
movdqu [rcx+r8-16],xmm0
movdqu [rax],xmm0
ret
"#;

#[test]
fn static_dispatch_requires_readonly_targets_for_both_stack_alignments() {
    for (from, to, ok) in [
        ("narrow:", "narrow:", true),
        (".rva four", ".rva five", false),
        (".rva five", ".rva four", false),
        (".rva one", ".rva strings", false),
        (".section .rdata,\"dr\"", ".data", false),
        ("ja wide", "ja strings", false),
        ("rcx+r8-32", "rcx+r8-16", false),
    ] {
        check_static_fill(AVX_FILL, from, to, ok);
    }
}

fn repeat_diagnostic(bytes: u32, after: &str, read: &str) -> Vec<u8> {
    assemble(&format!(
        r#"
.text
.globl wrapper
.seh_proc wrapper
wrapper:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call observer
{after}
addq $40,%rsp
ret
.seh_endproc

.p2align 4
.seh_proc observer
observer:
pushq %rdi
.seh_pushreg rdi
subq $128,%rsp
.seh_stackalloc 128
.seh_endprologue
testl %ecx,%ecx
jz fallback
int $0x29
fallback:
call helper
leaq 64(%rsp),%rdi
xorl %eax,%eax
movl ${bytes},%ecx
rep stosb
{read}
movq %rax,48(%rsp)
leaq 136(%rsp),%rax
addq $8,%rax
movq %rax,56(%rsp)
movq 136(%rsp),%rax
movq %rax,40(%rsp)
call *%r9
addq $128,%rsp
popq %rdi
ret
.seh_endproc

.p2align 4
.seh_proc helper
helper:
.seh_endprologue
xorl %eax,%eax
ret
.seh_endproc
"#
    ))
}
#[test]
fn rsp_snapshot_pins_both_calls_and_bounds_the_clear() {
    let file = repeat_diagnostic(64, "call helper", "movq 136(%rsp),%rax");
    let a = Analyzer::new(&file).unwrap();
    let pc = entry(&a);
    let CompiledRange::Fixed(body) = RangeCompiler::new(&a).unwrap().compile(pc).unwrap() else {
        panic!()
    };
    let pin = body.pinned_return.unwrap();
    assert_eq!(pin.read_rvas().len(), 2);
    let owner = pin.caller_rva();
    let mut linked = a
        .code_bytes(owner, a.map().lookup(owner).unwrap().range.end_rva)
        .unwrap()
        .to_vec();
    let at = (pin.call_rva() - owner) as usize;
    let delta =
        i32::try_from(i64::from(body.fragment.begin_rva) - i64::from(pin.call_rva() + 5)).unwrap();
    linked[at + 1..at + 5].copy_from_slice(&delta.to_le_bytes());
    let base = a.map().headers.preferred_base;
    assert!(pin.matches_caller(base, owner, &linked));
    linked[at + 6] ^= 1;
    assert!(!pin.matches_caller(base, owner, &linked));
}

#[test]
fn rsp_snapshot_rejects_overflow_partial_reads_and_open_continuations() {
    for (size, after, read) in [
        (65, "call helper", "movq 136(%rsp),%rax"),
        (64, "call helper", "movl 136(%rsp),%eax"),
        (64, "call *%rax", "movq 136(%rsp),%rax"),
        (64, "nop", "movq 136(%rsp),%rax"),
        (
            64,
            "call helper",
            "movq %rcx,136(%rsp)\nmovq 136(%rsp),%rax",
        ),
    ] {
        let file = repeat_diagnostic(size, after, read);
        let a = Analyzer::new(&file).unwrap();
        assert!(
            RangeCompiler::new(&a).unwrap().compile(entry(&a)).is_err(),
            "{size} {after} {read}"
        );
    }
}
