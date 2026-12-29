//! Offline relocation of a source-owned PE. Never load the DLL.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use std::{fs, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::structural::Image,
    x64::{Operand, decode_typed},
};

#[path = "structural/cross_eh.rs"]
mod cross_eh;
#[path = "common/functions.rs"]
mod functions;

#[test]
fn fixed_layout_preserves_local_edges_external_references_and_unwind() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("sample.s"),
        r#"
.text
.globl sample
.def sample; .scl 2; .type 32; .endef
.seh_proc sample
sample:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
xorl %eax,%eax
again:
addl datum(%rip),%eax
decl %ecx
jnz again
call helper
addq $40,%rsp
ret
.seh_endproc
.globl helper
.seh_proc helper
helper:
.seh_endprologue
ret
.seh_endproc
.globl absolute
.seh_proc absolute
absolute:
.seh_endprologue
movabsq $datum,%rax
ret
.seh_endproc
.globl prefixed
.seh_proc prefixed
prefixed:
.seh_endprologue
.byte 0x48
jmp *slot(%rip)
.seh_endproc
.globl dispatch
.seh_proc dispatch
dispatch:
.seh_endprologue
cmpq $1,%rcx
ja fallback
leaq slots(%rip),%rdx
movslq (%rdx,%rcx,4),%rax
addq %rdx,%rax
jmp *%rax
arm0: xorl %eax,%eax
ret
arm1: movl $1,%eax
ret
fallback: movl $2,%eax
ret
.seh_endproc
.globl copied_key
.seh_proc copied_key
copied_key:
.seh_endprologue
cmpl $1,%eax
ja copy_default
movl %eax,%edx
leaq copied_slots(%rip),%rax
movslq (%rax,%rdx,4),%rdx
addq %rdx,%rax
jmp *%rax
copy_zero: xorl %eax,%eax
ret
copy_one: movl $1,%eax
ret
copy_default: movl $2,%eax
ret
.seh_endproc
.globl across
.seh_proc across
across:
.seh_endprologue
.byte 0xe9
.long copy_one - . - 4
.seh_endproc
.globl cyclic
.seh_proc cyclic
cyclic:
.seh_endprologue
.byte 0xe9
.long hidden - . - 4
.seh_endproc
.globl oversized
.seh_proc oversized
oversized:
.seh_endprologue
subl $9,%ecx
cmpl $512,%ecx
ja large_default
leaq large_slots(%rip),%rdx
movslq (%rdx,%rcx,4),%rax
addq %rdx,%rax
jmp *%rax
large_zero: xor %eax,%eax
ret
large_one: movl $1,%eax
ret
large_default: ret
.seh_endproc
.globl carried
.seh_proc carried
carried:
.seh_endprologue
cmpq $1,%rax
movq %rax,%rdx
ja carry_default
leaq carry_slots(%rip),%rax
movslq (%rax,%rdx,4),%rdx
addq %rdx,%rax
jmp *%rax
carry_zero: xor %eax,%eax
ret
carry_one: movl $1,%eax
ret
carry_default: ret
.seh_endproc
# Neither a narrow comparison with unknown high bits nor a stale
# condition is sufficient to prove this table size.
.macro unsafe_case name, mode
.globl \name
.seh_proc \name
\name:
.seh_endprologue
.if \mode == 0
cmpl $1,%edx
.else
cmpq $1,%rax
movq %rax,%rdx
.if \mode == 1
testq %rax,%rax
.else
movb %cl,%dl
.endif
.endif
ja 3f
leaq 4f(%rip),%rax
movslq (%rax,%rdx,4),%rdx
addq %rdx,%rax
jmp *%rax
1: xor %eax,%eax
ret
2: movl $1,%eax
ret
3: ret
.seh_endproc
.section .rdata,"dr"
.balign 4
4: .long 1b-4b,2b-4b
.text
.endm
unsafe_case high_bits,0
unsafe_case stale_flags,1
unsafe_case clobbered,2
.globl scheduled_mask
.seh_proc scheduled_mask
scheduled_mask:
.seh_endprologue
mov %ecx,%eax
setne %r9b
cmp $1,%eax
ja 3f
lea scheduled_slots(%rip),%rdx
movslq (%rdx,%rax,4),%rax
add %rdx,%rax
mov %ecx,%r8d
jmp *%rax
scheduled_zero: xor %eax,%eax
ret
scheduled_one: mov $1,%eax
ret
3: ret
.seh_endproc
.globl terminal_loop
.seh_proc terminal_loop
terminal_loop:
.seh_endprologue
1: jmp 1b
.seh_endproc
.globl possible_return
.seh_proc possible_return
possible_return:
.seh_endprologue
test %eax,%eax
je 1f
ret
1: jmp 1b
.seh_endproc
.macro padded_call name, target
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call \target
nop
.seh_endproc
.endm
padded_call terminal_wrapper,terminal_loop
padded_call terminal_outer,terminal_wrapper
padded_call returns_after_call,possible_return
padded_call recursive_wrapper,recursive_wrapper
.globl reload_table
.seh_proc reload_table
reload_table:
.seh_endprologue
cmpb $1,(%rcx)
ja reload_default
movzbl (%rcx),%eax
lea reload_slots(%rip),%rdx
movslq (%rdx,%rax,4),%rax
add %rdx,%rax
jmp *%rax
reload_zero: xor %eax,%eax
ret
reload_one: mov $1,%eax
ret
reload_default: ret
.seh_endproc
.globl masked
.seh_proc masked
masked:
.seh_endprologue
andl $1,%ecx
leaq mask_slots(%rip),%rdx
movslq (%rdx,%rcx,4),%rax
addq %rdx,%rax
jmp *%rax
mask_zero: xor %eax,%eax
ret
mask_one: movl $1,%eax
ret
.seh_endproc
.globl split
.globl second
.seh_proc split
split:
.seh_endprologue
ret
second: movl datum(%rip),%eax
ret
.seh_endproc
.globl anonymous
.seh_proc anonymous
anonymous:
.seh_endprologue
ret
movl datum(%rip),%eax
ret
.seh_endproc
.globl circular_owner
.seh_proc circular_owner
circular_owner:
.seh_endprologue
ret
hidden: movl datum(%rip),%eax
ret
.seh_endproc
# Offline metadata only. This personality stub is never invoked.
.globl rust_eh_personality
.def rust_eh_personality; .scl 2; .type 32; .endef
.seh_proc rust_eh_personality
rust_eh_personality:
.seh_endprologue
ret
.seh_endproc
.def declared_entry; .scl 3; .type 32; .endef
declared_entry:
pushq %rax
popq %rax
ret
.globl eh_caller
.seh_proc eh_caller
eh_caller:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.seh_handler rust_eh_personality, @unwind, @except
call declared_entry
addq $40,%rsp
ret
eh_landing:
mov 72(%rsp),%rax
addq $40,%rsp
ret
.seh_handlerdata
.byte 0xff,0xff,1,4,4,5,eh_landing-eh_caller,0
.text
.seh_endproc
.globl tail_to_eh
.seh_proc tail_to_eh
tail_to_eh:
.seh_endprologue
jmp eh_caller
.seh_endproc
.globl open_table
.seh_proc open_table
open_table:
.seh_endprologue
movzbl (%rcx),%eax
leaq open_slots(%rip),%rdx
movslq (%rdx,%rax,4),%rax
addq %rdx,%rax
mov %ecx,%r8d
jmp *%rax
open0: xor %eax,%eax
ret
open1: mov $42,%eax
ret
.seh_endproc
.globl eh_switch
.seh_proc eh_switch
eh_switch:
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.seh_handler rust_eh_personality, @unwind, @except
call declared_entry
movzbl %al,%eax
leaq eh_slots(%rip),%rdx
movslq (%rdx,%rax,4),%rax
addq %rdx,%rax
jmp *%rax
case_zero: xor %eax,%eax
addq $40,%rsp
ret
case_one: mov $42,%eax
addq $40,%rsp
ret
# No case entry points here. Retain this island as a separate SSA root.
mov $17,%eax
addq $40,%rsp
ret
eh_error: mov $-1,%eax
addq $40,%rsp
ret
.seh_handlerdata
.byte 0xff,0xff,1,4,4,5,eh_error-eh_switch,0
.text
.seh_endproc
.globl hot_pad
.macro mixed name,allocation
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
cmp $2,%ecx
ja 3f
lea 4f(%rip),%rdx
mov %ecx,%eax
movslq (%rdx,%rax,4),%rax
add %rdx,%rax
jmp *%rax
1: xor %eax,%eax
add $40,%rsp
ret
2: mov $42,%eax
add $40,%rsp
ret
3: mov $-1,%eax
add $40,%rsp
ret
.seh_endproc
.seh_proc cold_\name
cold_\name:
.seh_stackalloc \allocation
.seh_endprologue
ud2
.seh_endproc
.section .rdata,"dr"
.p2align 2
4: .long 1b-4b,cold_\name-4b,2b-4b
.text
.endm
mixed mixed_valid,40
mixed mixed_invalid,56
.p2align 4
.globl embedded_switch
.seh_proc embedded_switch
embedded_switch:
.seh_endprologue
cmpq $1,%rcx
ja embedded_default
lea embedded_table(%rip),%r11
movslq (%r11,%rcx,4),%rax
add %r11,%rax
jmp *%rax
embedded_a: xor %eax,%eax
ret
embedded_b: mov $42,%eax
ret
embedded_default: mov $-1,%eax
ret
.p2align 2
embedded_table:
.long embedded_a-embedded_table, embedded_b-embedded_table
.seh_endproc
.macro scheduled_inline name, count, operation
.p2align 4
.globl \name
.seh_proc \name
\name:
.seh_endprologue
.if \count == 2
cmpq $1,%rcx
ja 3f
.else
movzbl (%rcx),%ecx
.endif
lea 4f(%rip),%r11
movslq (%r11,%rcx,4),%rax
add %r11,%rax
\operation
jmp *%rax
1: xor %eax,%eax
ret
2: mov $42,%eax
ret
3: mov $-1,%eax
ret
.p2align 2
4: .long 1b-4b,2b-4b
.rept \count-2
.long 3b-4b
.endr
.seh_endproc
.endm
scheduled_inline interleaved,2,"xor %edx,%edx"
scheduled_inline switch_clobbered,2,"xor %eax,%eax"
scheduled_inline escaped,2,"mov %r11,%rdx"
scheduled_inline byte_index,256,"mov %rdx,%r9"
scheduled_inline truncated,255,"mov %rdx,%r9"
.globl trap_switch
.seh_proc trap_switch
trap_switch:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea trap_slots(%rip),%r11
cmp $2,%cl
ja 3f
movzbl %cl,%eax
movslq (%r11,%rax,4),%rax
add %r11,%rax
jmp *%rax
trap_zero: xor %eax,%eax
add $40,%rsp
ret
trap_one: mov $1,%eax
add $40,%rsp
ret
3: mov $-1,%eax
add $40,%rsp
ret
.seh_endproc
.seh_proc trap_owner
trap_owner:
.seh_stackalloc 40
.seh_endprologue
call helper
trap_resume: ud2
.seh_endproc
.globl partitioned
.seh_proc partitioned
partitioned:
.seh_endprologue
lea partition_slots(%rip),%r11
cmp $1,%cl
ja 3f
movzbl %cl,%eax
movslq (%r11,%rax,4),%rax
add %r11,%rax
mov %ecx,%edx
jmp *%rax
part_zero: xor %eax,%eax
ret
part_one: mov $42,%eax
ret
# Additional terminated runs need their own input states.
.rept 11
mov $17,%eax
ret
.endr
3: mov $-1,%eax
ret
.seh_endproc
.macro cleanup_source name,offset
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.seh_handler rust_eh_personality, @unwind, @except
test %ecx,%ecx
.byte 0x0f,0x84
.long cleanup_alt+\offset - . - 4
add $40,%rsp
ret
.seh_handlerdata
.byte 0xff,0xff,1,0
.text
.seh_endproc
.endm
cleanup_source resume_owner,0
cleanup_source inside_owner,1
.seh_proc cleanup_dest
cleanup_dest:
.seh_stackalloc 40
.seh_endprologue
.seh_handler rust_eh_personality, @unwind, @except
add $40,%rsp
ret
cleanup_alt:
mov $19,%eax
add $40,%rsp
ret
.seh_handlerdata
.byte 0xff,0xff,1,0
.text
.seh_endproc
.seh_proc hot_pad
hot_pad:
pushq %rbx
.seh_pushreg %rbx
subq $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.seh_handler rust_eh_personality, @unwind, @except
call helper
addq $32,%rsp
popq %rbx
ret
pad_jump:
.byte 0xe9
.long cold_inner - . - 4
.seh_handlerdata
.byte 0xff,0xff,1,4,5,5,pad_jump-hot_pad,0
.text
.seh_endproc
.globl cold_pad
.seh_proc cold_pad
cold_pad:
.seh_stackalloc 40
.seh_savereg %rbx,32
.seh_endprologue
.seh_handler rust_eh_personality, @unwind, @except
ud2
cold_inner:
mov %rbx,%rcx
ud2
.seh_handlerdata
.byte 0xff,0xff,1,0
.text
.seh_endproc
.p2align 4
.globl image_switch
.seh_proc image_switch
image_switch:
.seh_endprologue
mov %ecx,8(%rsp)
cmpl $2,8(%rsp)
ja image_default
movslq 8(%rsp),%rax
lea __ImageBase(%rip),%rcx
.byte 0x8b,0x84,0x81
.rva image_table
add %rcx,%rax
jmp *%rax
image_zero: xor %eax,%eax
ret
image_one: mov $42,%eax
ret
image_default: mov $-1,%eax
ret
.p2align 2
image_table:
.rva image_zero,image_one,image_zero
.seh_endproc
.p2align 4
.globl image_remap
.seh_proc image_remap
image_remap:
.seh_endprologue
cmpq $3,%rcx
ja remap_default
lea __ImageBase(%rip),%rdx
.byte 0x0f,0xb6,0x8c,0x0a
.rva remap_indices
.byte 0x8b,0x84,0x8a
.rva remap_table
add %rdx,%rax
jmp *%rax
remap_zero: xor %eax,%eax
jmp remap_done
.byte 0xe9
.long remap_done - . - 4
remap_one: mov $42,%eax
remap_done: ret
remap_default: mov $-1,%eax
ret
.p2align 2
remap_table:
.rva remap_zero,remap_one
remap_indices:
.byte 0,1,1,0
.seh_endproc
.p2align 4
.globl extended_remap
.seh_proc extended_remap
extended_remap:
.seh_endprologue
cmp $3,%eax
ja extended_default
lea __ImageBase(%rip),%rdx
cdqe
.byte 0x0f,0xb6,0x8c,0x02
.rva extended_indices
.byte 0x8b,0x84,0x8a
.rva extended_table
add %rdx,%rax
jmp *%rax
extended_zero: xor %eax,%eax
ret
extended_one: mov $42,%eax
ret
extended_default: mov $-1,%eax
ret
.p2align 2
extended_table:
.rva extended_zero,extended_one
extended_indices:
.byte 0,1,1,0
.seh_endproc
.p2align 4
.globl guarded_break
.seh_proc guarded_break
guarded_break:
.seh_endprologue
cmpq $1,%rcx
ja break_stop
jmp break_pick
break_pick:
xor %edx,%edx
lea break_table(%rip),%r11
movslq (%r11,%rcx,4),%rax
add %r11,%rax
jmp *%rax
break_zero: xor %eax,%eax
ret
break_one: mov $1,%eax
ret
break_stop:
int3
.p2align 2
break_table:
.long break_zero-break_table,break_one-break_table
.seh_endproc
.section .rdata,"dr"
.balign 4
open_slots: .long open0-open_slots,open1-open_slots,open0-open_slots,0
reload_slots: .long reload_zero-reload_slots,reload_one-reload_slots
scheduled_slots: .long scheduled_zero-scheduled_slots,scheduled_one-scheduled_slots
partition_slots: .long part_zero-partition_slots,part_one-partition_slots,0
trap_slots: .long trap_zero-trap_slots,trap_one-trap_slots,trap_resume-trap_slots,0
# The next data word happens to point inside a MOV immediate.
eh_slots: .long case_zero-eh_slots,case_one-eh_slots,case_one+1-eh_slots,0
slots: .long arm0-slots, arm1-slots
copied_slots: .long copy_zero-copied_slots,copy_one-copied_slots
carry_slots: .long carry_zero-carry_slots,carry_one-carry_slots
mask_slots: .long mask_zero-mask_slots,mask_one-mask_slots
large_slots:
.rept 512
.long large_zero-large_slots
.endr
.long large_one-large_slots
.data
slot: .quad helper
datum: .long 5
"#,
    )
    .unwrap();
    assert!(
        Command::new("gcc")
            .current_dir(dir.path())
            .args([
                "-shared",
                "-Wl,--export-all-symbols",
                "sample.s",
                "-o",
                "sample.dll"
            ])
            .status()
            .unwrap()
            .success()
    );
    let bytes = fs::read(dir.path().join("sample.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let image = Image::new(&a).unwrap();
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let compiler = RangeCompiler::new(&a).unwrap();
    let pc = entry("image_switch");
    let end = a.map().lookup(pc).unwrap().range.end_rva;
    let table = end - 12;
    let layout = image.lift(pc).unwrap();
    let moved = layout.relocate(pc + 0x1000000).unwrap();
    let pos = (table - pc) as usize;
    let original = a.code_bytes(pc, end).unwrap();
    for i in (pos..pos + 12).step_by(4) {
        let old = u32::from_le_bytes(original[i..i + 4].try_into().unwrap());
        assert_eq!(moved.bytes[i..i + 4], (old + 0x1000000).to_le_bytes());
    }
    assert!(
        moved
            .references
            .iter()
            .any(|r| r.kind == "image_table" && r.target_rva == table + 0x1000000)
    );
    let section = a.map().headers.section(pc).unwrap();
    let start = (section.file_offset + pc - section.rva) as usize;
    let mut bad = bytes.clone();
    bad[start + pos..start + pos + 4].copy_from_slice(&table.to_le_bytes());
    let invalid = Analyzer::new(&bad).unwrap();
    assert!(Image::new(&invalid).unwrap().lift(pc).is_err());
    let mut bad = bytes.clone();
    let reload = original
        .windows(5)
        .position(|s| s == [0x48, 0x63, 0x44, 0x24, 8])
        .unwrap();
    bad[start + reload + 4] = 16;
    let invalid = Analyzer::new(&bad).unwrap();
    assert!(Image::new(&invalid).unwrap().lift(pc).is_err());
    compiler.compile(pc).unwrap();
    let pc = entry("guarded_break");
    let end = a.map().lookup(pc).unwrap().range.end_rva;
    let raw = a.code_bytes(pc, end).unwrap();
    let moved = image.lift(pc).unwrap().relocate(pc + 0x1000000).unwrap();
    let stop = raw.iter().rposition(|&b| b == 0xcc).unwrap();
    assert_eq!(raw[stop..], moved.bytes[stop..]);
    compiler.compile(pc).unwrap();
    let section = a.map().headers.section(pc).unwrap();
    let start = (section.file_offset + pc - section.rva) as usize;
    let clear = raw.windows(2).position(|v| v == [0x31, 0xd2]).unwrap();
    let mut bad = bytes.clone();
    // ADD EDX,ECX changes the guarded selector. Neither the trap nor
    // the apparent slot count is evidence for this new value.
    bad[start + clear..start + clear + 2].copy_from_slice(&[0x01, 0xd1]);
    let invalid = Analyzer::new(&bad).unwrap();
    assert!(Image::new(&invalid).unwrap().lift(pc).is_err());
    let pc = entry("extended_remap");
    let end = a.map().lookup(pc).unwrap().range.end_rva;
    let moved = image.lift(pc).unwrap().relocate(pc + 0x1000000).unwrap();
    assert_eq!(
        moved
            .references
            .iter()
            .filter(|r| r.kind == "image_table")
            .count(),
        2
    );
    let raw = a.code_bytes(pc, end).unwrap();
    let map = raw
        .windows(4)
        .position(|s| s == [0x0f, 0xb6, 0x8c, 0x02])
        .unwrap();
    let section = a.map().headers.section(pc).unwrap();
    let start = (section.file_offset + pc - section.rva) as usize;
    let mut bad = bytes.clone();
    // Read the remap with unguarded RCX instead of the checked RAX.
    bad[start + map + 3] = 0x0a;
    let invalid = Analyzer::new(&bad).unwrap();
    assert!(Image::new(&invalid).unwrap().lift(pc).is_err());
    compiler.compile(pc).unwrap();
    let pc = entry("image_remap");
    let end = a.map().lookup(pc).unwrap().range.end_rva;
    let layout = image.lift(pc).unwrap();
    let moved = layout.relocate(pc + 0x1000000).unwrap();
    assert_eq!(&moved.bytes[moved.bytes.len() - 4..], &[0, 1, 1, 0]);
    for base in [end - 12, end - 4] {
        assert!(
            moved
                .references
                .iter()
                .any(|r| r.kind == "image_table" && r.target_rva == base + 0x1000000)
        );
    }
    let section = a.map().headers.section(pc).unwrap();
    let pos = (section.file_offset + end - section.rva - 1) as usize;
    let mut invalid = bytes.clone();
    invalid[pos] = 2;
    let bad = Analyzer::new(&invalid).unwrap();
    assert!(Image::new(&bad).unwrap().lift(pc).is_err());
    compiler.compile(pc).unwrap();
    let embedded = entry("embedded_switch");
    let layout = image.lift(embedded).unwrap();
    let moved = layout.relocate(embedded + 0x1000000).unwrap();
    let table = a.map().lookup(embedded).unwrap().range.end_rva - 8;
    let section = a.map().headers.section(table).unwrap();
    let offset = (section.file_offset + table - section.rva) as usize;
    assert_eq!(
        &moved.bytes[(table - embedded) as usize..],
        &bytes[offset..offset + 8]
    );
    assert!(
        moved
            .references
            .iter()
            .any(|r| r.target_rva == table + 0x1000000)
    );
    let mut conflict = bytes.clone();
    conflict[offset..offset + 4].copy_from_slice(&4i32.to_le_bytes());
    let invalid = Analyzer::new(&conflict).unwrap();
    assert!(Image::new(&invalid).unwrap().lift(embedded).is_err());
    for (name, count) in [("interleaved", 2), ("byte_index", 256)] {
        let pc = entry(name);
        let table = a.map().lookup(pc).unwrap().range.end_rva - count * 4;
        let moved = image.lift(pc).unwrap().relocate(pc + 0x1000000).unwrap();
        assert!(
            moved
                .references
                .iter()
                .any(|r| r.target_rva == table + 0x1000000)
        );
        let CompiledRange::Regions(body) = compiler.compile(pc).unwrap() else {
            panic!("{name}")
        };
        assert_eq!(body.fragment.bytes, moved.bytes);
    }
    for name in ["switch_clobbered", "escaped", "truncated"] {
        let pc = entry(name);
        assert!(
            image
                .lift(pc)
                .and_then(|f| f.relocate(pc + 0x1000000))
                .is_err(),
            "{name}"
        );
        assert!(compiler.compile(pc).is_err(), "{name}");
    }
    let trap_switch = entry("trap_switch");
    let CompiledRange::Regions(traps) = compiler.compile(trap_switch).unwrap() else {
        panic!("missing trap table")
    };
    let slot = *traps.open_tables.values().next().unwrap() + 8;
    let section = a.map().headers.section(slot).unwrap();
    let field = (section.file_offset + slot - section.rva) as usize;
    let mut changed = bytes.clone();
    let word = i32::from_le_bytes(changed[field..field + 4].try_into().unwrap());
    changed[field..field + 4].copy_from_slice(&(word + 1).to_le_bytes());
    let bad = Analyzer::new(&changed).unwrap();
    assert!(Image::new(&bad).unwrap().lift(trap_switch).is_err());
    let partitioned = entry("partitioned");
    let CompiledRange::Regions(parts) = compiler.compile(partitioned).unwrap() else {
        panic!("missing partition")
    };
    assert_eq!(parts.ssa.entries().len(), 13);
    assert_eq!(parts.fragment.retained, 0);
    assert_eq!(parts.open_tables.len(), 1);
    parts.ssa.verify().unwrap();
    assert!(image.lift(entry("inside_owner")).is_err());
    let cleanup = serde_json::to_value(image.lift(entry("resume_owner")).unwrap()).unwrap();
    assert!(
        cleanup["boundary_evidence"]
            .as_object()
            .unwrap()
            .values()
            .any(|b| b["origin"] == "partitioned_cleanup")
    );
    assert!(image.lift(entry("inside_owner")).is_err());
    let mixed = entry("mixed_valid");
    let layout = image.lift(mixed).unwrap();
    assert!(layout.graph().unvisited.is_empty());
    let proof = serde_json::to_value(&layout).unwrap();
    assert_eq!(
        proof["dispatch_proofs"]
            .as_object()
            .unwrap()
            .values()
            .next()
            .unwrap()["slots"],
        3
    );
    let CompiledRange::Regions(body) = compiler.compile(mixed).unwrap() else {
        panic!("expected fixed-layout switch")
    };
    assert_eq!(body.fragment.retained, 0);
    assert_eq!(
        body.fragment.bytes,
        layout.relocate(body.fragment.begin_rva).unwrap().bytes
    );
    assert!(image.lift(entry("mixed_invalid")).is_err());
    let eh = entry("eh_switch");
    let CompiledRange::Exception(sw) = compiler.compile(eh).unwrap() else {
        panic!("missing exception-aware switch")
    };
    assert_eq!(sw.open_tables.len(), 1);
    assert_eq!(sw.fragment.retained, 0);
    assert_eq!(sw.ssa.table().ranges.len(), 1);
    let pad = eh + sw.ssa.table().ranges[0].landing_offset.unwrap();
    assert!(sw.ssa.blocks().contains_key(&pad));
    assert!(sw.ssa.blocks().contains_key(&(pad - 10)));
    // Remove the second valid destination. A single proposed case and
    // the independent landing pad cannot certify a dispatch.
    let slots = *sw.open_tables.values().next().unwrap();
    let section = a.map().headers.section(slots).unwrap();
    let second = (section.file_offset + slots - section.rva + 4) as usize;
    let mut malformed = bytes.clone();
    malformed[second..second + 4].fill(0);
    let bad = Analyzer::new(&malformed).unwrap();
    assert!(Image::new(&bad).unwrap().lift(eh).is_err());
    assert_eq!(
        sw.fragment.bytes,
        image
            .lift(eh)
            .unwrap()
            .relocate(sw.fragment.begin_rva)
            .unwrap()
            .bytes
    );
    let open = entry("open_table");
    let scheduled = entry("scheduled_mask");
    let recovered = serde_json::to_value(image.lift(scheduled).unwrap()).unwrap();
    let proofs = recovered["dispatch_proofs"].as_object().unwrap();
    assert_eq!(proofs.len(), 1);
    let proof = proofs.values().next().unwrap();
    assert_eq!(proof["slots"], 2);
    assert!(recovered["open_tables"].is_null());

    // Replacing the constant bound with a register keeps the table but loses its extent.
    let cmp = proof["producer"].as_u64().unwrap() as u32;
    let section = a.map().headers.section(cmp).unwrap();
    let pos = (section.file_offset + cmp - section.rva) as usize;
    let mut variable = bytes.clone();
    assert_eq!(&variable[pos..pos + 3], &[0x83, 0xf8, 1]);
    variable[pos..pos + 3].copy_from_slice(&[0x44, 0x39, 0xc8]);
    let changed = Analyzer::new(&variable).unwrap();
    assert!(Image::new(&changed).unwrap().lift(scheduled).is_err());

    let terminal = entry("terminal_outer");
    let wrapper = image.lift(terminal).unwrap();
    let moved = wrapper.relocate(terminal + 0x1000000).unwrap();
    assert_eq!(moved.bytes.last(), Some(&0x90));
    assert_eq!(
        serde_json::to_value(wrapper).unwrap()["terminal_padding"]["callees"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    for name in ["returns_after_call", "recursive_wrapper"] {
        assert!(image.lift(entry(name)).is_err(), "{name}");
    }
    let reload = entry("reload_table");
    let CompiledRange::Regions(recovered) = compiler.compile(reload).unwrap() else {
        panic!("missing exact layout for reloaded index")
    };
    assert_eq!(recovered.open_tables.len(), 1);
    let table = *recovered.open_tables.values().next().unwrap();
    let data = a.map().headers.section(table).unwrap();
    let second = (data.file_offset + (table - data.rva) + 4) as usize;
    let mut broken_slot = bytes.clone();
    let delta = i32::from_le_bytes(bytes[second..second + 4].try_into().unwrap());
    broken_slot[second..second + 4].copy_from_slice(&(delta + 1).to_le_bytes());
    let broken_image = Analyzer::new(&broken_slot).unwrap();
    assert!(Image::new(&broken_image).unwrap().lift(reload).is_err());
    let CompiledRange::Regions(regions) = compiler.compile(open).unwrap() else {
        panic!("expected independent table roots")
    };
    regions.ssa.verify().unwrap();
    let CompiledRange::Regions(fixed) = compiler
        .compile_regions(open, regions.fragment.begin_rva)
        .unwrap()
    else {
        panic!("expected fixed slots")
    };
    assert_eq!(fixed.fragment.bytes, regions.fragment.bytes);
    assert_eq!(fixed.open_tables, regions.open_tables);
    assert!(
        compiler
            .compile_regions(open + 1, regions.fragment.begin_rva)
            .is_err()
    );
    assert_eq!(regions.ssa.entries().len(), 2);
    assert_eq!(regions.fragment.retained, 0);
    assert_eq!(regions.open_tables.len(), 1);
    assert!(
        matches!(&regions.ssa.blocks()[&open].exit,volcanica::ir::Exit::UnknownTarget{site} if site.dispatch.is_empty())
    );
    // A scheduled write to the jump register destroys the table evidence.
    let mut broken = bytes.clone();
    let section = a.map().headers.section(open).unwrap();
    let off = (section.file_offset + open - section.rva) as usize;
    let pos = broken[off..off + 28]
        .windows(3)
        .position(|b| b == [0x41, 0x89, 0xc8])
        .unwrap()
        + off;
    broken[pos] = 0x40;
    let invalid = Analyzer::new(&broken).unwrap();
    assert!(Image::new(&invalid).unwrap().lift(open).is_err());
    let hot = entry("hot_pad");
    let cold = entry("cold_pad");
    compiler.compile(hot).unwrap();
    let CompiledRange::Exception(cleanup) = compiler.compile(cold).unwrap() else {
        panic!("missing cleanup")
    };
    assert!(cleanup.ssa.entries().contains(&(cold + 2)));
    assert_eq!(cleanup.allocation.inherited_stack, 40);
    // The same stack size is insufficient if the register differs.
    let mut mismatch = bytes.clone();
    let record = a.map().lookup(cold).unwrap().range.unwind_rva;
    let xdata = a.map().headers.section(record).unwrap();
    let field = (xdata.file_offset + record - xdata.rva + 5) as usize;
    assert_eq!(mismatch[field], 0x34);
    mismatch[field] = 0x74;
    let altered = Analyzer::new(&mismatch).unwrap();
    assert!(Image::new(&altered).unwrap().lift(hot).is_err());
    // A typed COFF function symbol can establish an exact external call
    // destination. A decodable instruction one byte inside it cannot.
    let caller = entry("eh_caller");
    let dest = caller + 0x1000000;
    let compile = |input: &[u8]| {
        let a = Analyzer::new(input)?;
        volcanica::codegen::framed::RangeCompiler::new(&a)?.compile_exception(caller, dest)
    };
    let body = compile(&bytes).unwrap();
    assert_eq!(body.declared_calls[&(caller + 4)], caller - 3);
    let mut shifted = bytes.clone();
    let text = a.map().headers.section(caller).unwrap();
    // Only the landing pad reads this slot. Changing it from the last
    // home slot to argument five must create a caller obligation.
    let check_tail = |input: &[u8]| {
        let a = Analyzer::new(input)?;
        volcanica::codegen::framed::RangeCompiler::new(&a)?.compile(entry("tail_to_eh"))
    };
    check_tail(&bytes).unwrap();
    let mut wider = bytes.clone();
    let landing = body.ssa.table().ranges[0].landing_offset.unwrap();
    let pos = (text.file_offset + (caller - text.rva) + landing) as usize;
    assert_eq!(&wider[pos..pos + 5], &[0x48, 0x8b, 0x44, 0x24, 72]);
    wider[pos + 4] = 80;
    assert_eq!(
        check_tail(&wider).err().unwrap().to_string(),
        "public entry"
    );
    let field = (text.file_offset + (caller - text.rva) + 5) as usize;
    let displacement = i32::from_le_bytes(bytes[field..field + 4].try_into().unwrap());
    shifted[field..field + 4].copy_from_slice(&(displacement + 1).to_le_bytes());
    assert_eq!(
        compile(&shifted).err().unwrap().to_string(),
        "unverified landing call"
    );
    let dispatch = entry("dispatch");
    let original = a.at(dispatch).unwrap();
    assert!(!original.unvisited.is_empty());
    let expanded = image.lift(dispatch).unwrap();
    assert!(expanded.graph().unvisited.is_empty());
    assert_eq!(expanded.relocate(dispatch + 0x1000000).unwrap().indirect, 1);
    assert!(!a.at(dispatch).unwrap().unvisited.is_empty());
    let split = entry("split");
    assert_eq!(
        image
            .lift(split)
            .unwrap()
            .relocate(split + 0x1000000)
            .unwrap()
            .changed,
        1
    );
    assert!(image.lift(entry("anonymous")).is_err());
    // A target proposed only by its own source cannot validate that source.
    assert!(image.lift(entry("cyclic")).is_err());
    for name in ["high_bits", "stale_flags", "clobbered"] {
        let err = image.lift(entry(name)).unwrap_err().to_string();
        assert!(err.contains("non-alignment bytes"), "{name}: {err}");
    }
    let cross = entry("across");
    let prior = image
        .lift(cross)
        .unwrap()
        .relocate(cross + 0x1000000)
        .unwrap();
    for name in ["copied_key", "carried", "oversized", "masked"] {
        let pc = entry(name);
        let ir = image.lift(pc).unwrap();
        assert!(ir.graph().unvisited.is_empty());
        assert_eq!(ir.relocate(pc + 0x1000000).unwrap().indirect, 1);
        let evidence = serde_json::to_value(&ir).unwrap();
        let proof = evidence["dispatch_proofs"]
            .as_object()
            .unwrap()
            .values()
            .next()
            .unwrap();
        assert_eq!(proof["slots"], if name == "oversized" { 513 } else { 2 });
    }
    let again = Image::new(&a).unwrap();
    again.lift(entry("copied_key")).unwrap();
    let second = again.lift(cross).unwrap();
    assert_eq!(
        second.relocate(cross + 0x1000000).unwrap().bytes,
        prior.bytes
    );
    assert_eq!(
        serde_json::to_value(second).unwrap()["boundary_evidence"]
            .as_object()
            .unwrap()
            .len(),
        1
    );
    let src = entry("sample");
    let declared = a.declared_function_entries();
    assert!(declared.contains(&src));
    assert!(!declared.contains(&(src + 1)));
    let ir = image.lift(src).unwrap();
    let dest = src + 0x1000000;
    let f = ir.relocate(dest).unwrap();
    let r = a.map().lookup(src).unwrap().range;
    assert_eq!(f.pdata().unwrap()[8..], r.unwind_rva.to_le_bytes());
    assert_eq!(f.end_rva - dest, r.end_rva - src);
    assert_eq!(f.changed, 2);
    assert_eq!(f.references.len(), 3);
    assert_eq!(ir.live()[0].live_out & 3, 3);
    assert!(
        ir.live()
            .iter()
            .any(|b| b.block_rva == src + 6 && b.live_in & 3 == 3)
    );
    for reference in &f.references {
        let offset = (reference.source_rva - src) as usize;
        let d = decode_typed(&f.bytes[offset..], reference.relocated_rva).unwrap();
        match reference.kind {
            "local" => assert_eq!(d.direct_target(), Some(i64::from(dest + 6))),
            "external" => assert_eq!(d.direct_target(), Some(entry("helper").into())),
            "rip" => {
                let old = decode_typed(
                    a.code_bytes(reference.source_rva, r.end_rva).unwrap(),
                    reference.source_rva,
                )
                .unwrap();
                let disp = |ops: &[Operand]| match ops[1] {
                    Operand::Memory { displacement, .. } => displacement,
                    _ => panic!(),
                };
                assert_eq!(disp(&old.operands) - disp(&d.operands), 0x1000000);
            }
            _ => panic!(),
        }
    }
    let stub = entry("prefixed");
    let moved = image
        .lift(stub)
        .unwrap()
        .relocate(stub + 0x1000000)
        .unwrap();
    assert_eq!(moved.indirect, 1);
    assert_eq!(moved.changed, 1);
    assert_eq!(&moved.bytes[..3], &[0x48, 0xff, 0x25]);
    assert!(ir.relocate(src).is_err());
    assert!(ir.relocate(dest + 1).is_err());
    assert!(ir.relocate(src + 0x90000000).is_err());
    assert!(
        image
            .lift(entry("absolute"))
            .unwrap_err()
            .to_string()
            .contains("loader relocation")
    );
}

#[test]
fn linked_cpp_exception_frame_reuses_relative_sites() {
    linked_frame(false)
}
#[test]
fn linked_rust_exception_frame_reuses_relative_sites() {
    linked_frame(true)
}
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
struct ExceptionObservation {
    mode: i32,
    held_out: bool,
    replay: bool,
    value: i32,
    cleanups: u32,
    outer_caught: bool,
}

fn observe_exception(p: &std::path::Path, name: &str, delta: u32) -> Vec<ExceptionObservation> {
    let mut observed = Vec::new();
    for (extra, modes, expected) in [
        (false, &[0, 1, 2][..], "11 1\n17 1\n23 1\n"),
        (
            true,
            &[-7, 2, 1, i32::MAX, 2],
            "11 1\n23 1\n17 1\n11 1\n23 1\n",
        ),
    ] {
        let mut cmd = Command::new(p.join(name));
        if delta != 0 {
            cmd.arg("copy");
        } else if extra {
            cmd.arg("native");
        }
        if extra {
            cmd.arg("sequence");
        }
        let run = cmd.current_dir(p).output().unwrap();
        assert!(
            run.status.success(),
            "{name}: {:?} {}",
            run.status,
            String::from_utf8_lossy(&run.stderr)
        );
        let stdout = String::from_utf8(run.stdout).unwrap().replace('\r', "");
        let stderr = String::from_utf8(run.stderr).unwrap().replace('\r', "");
        assert_eq!(stdout, expected, "{name}, extra={extra}");
        // A successful default run on a relinked file cannot stand in for
        // executing the copy. Verify the selected symbol delta under ASLR.
        let mut trace = stderr.lines();
        assert_eq!(
            trace.next().unwrap().parse::<u32>().unwrap(),
            delta,
            "{name}, selected frame"
        );
        assert_eq!(trace.clone().count(), modes.len(), "{name}, outer catches");
        for ((&mode, line), caught) in modes.iter().zip(stdout.lines()).zip(trace) {
            let (value, count) = line.split_once(' ').unwrap();
            assert_eq!(
                caught,
                if mode == 2 { "1" } else { "0" },
                "{name}, mode {mode}"
            );
            observed.push(ExceptionObservation {
                mode,
                held_out: matches!(mode, -7 | i32::MAX),
                replay: extra && matches!(mode, 1 | 2),
                value: value.parse().unwrap(),
                cleanups: count.parse().unwrap(),
                outer_caught: caught == "1",
            });
        }
    }
    observed
}

fn first_exception_difference(
    a: &[ExceptionObservation],
    b: &[ExceptionObservation],
) -> Option<usize> {
    (0..a.len().max(b.len())).find(|&i| a.get(i) != b.get(i))
}

fn linked_frame(rust: bool) {
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path();
    let driver = if rust {
        include_bytes!("native/structural_eh.rs").as_slice()
    } else {
        include_bytes!("native/structural_eh.cpp").as_slice()
    };
    fs::write(p.join(if rust { "frame.rs" } else { "frame.cpp" }), driver).unwrap();
    fs::write(
        p.join("copy.s"),
        r#"
.section .verify,"xr"
.incbin "pad.bin"
.globl copied_frame
copied_frame:
.incbin "body.bin"
.section .pdata,"dr"
.incbin "row.bin"
"#,
    )
    .unwrap();
    fs::write(p.join("frame.def"), "EXPORTS\nprotected_frame\n").unwrap();
    let link = |dest: u32, name: &str| {
        let result = if rust {
            assert!(
                Command::new("gcc")
                    .current_dir(p)
                    .args(["-c", "copy.s", "-o", "copy.o"])
                    .status()
                    .unwrap()
                    .success()
            );
            Command::new("rustc")
                .current_dir(p)
                .args([
                    "frame.rs",
                    "--edition=2024",
                    "-Copt-level=2",
                    "-Cpanic=unwind",
                    "-Cstrip=none",
                    "-Clink-arg=copy.o",
                    "-Clink-arg=frame.def",
                    "-Clink-arg=-Wl,--image-base,0x140000000",
                ])
                .arg(format!(
                    "-Clink-arg=-Wl,--section-start,.verify={:#x}",
                    0x140000000u64 + u64::from(dest)
                ))
                .args(["-o", name])
                .output()
                .unwrap()
        } else {
            Command::new("g++")
                .current_dir(p)
                .args([
                    "-O0",
                    "-fno-reorder-blocks-and-partition",
                    "-Wl,--image-base,0x140000000",
                    "frame.cpp",
                    "copy.s",
                ])
                .arg(format!(
                    "-Wl,--section-start,.verify={:#x}",
                    0x140000000u64 + u64::from(dest)
                ))
                .args(["-o", name])
                .output()
                .unwrap()
        };
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        fs::read(p.join(name)).unwrap()
    };
    let original = 0x4000000_u32;
    fs::write(p.join("pad.bin"), []).unwrap();
    fs::write(p.join("body.bin"), [0xc3]).unwrap();
    fs::write(
        p.join("row.bin"),
        [original, original + 1, 0].map(u32::to_le_bytes).concat(),
    )
    .unwrap();
    // Measure the toolchain's last section without executing the sizing link.
    let probe = link(original, "layout.exe");
    let map = Analyzer::new(&probe).unwrap();
    let original = map
        .map()
        .headers
        .sections
        .iter()
        .filter(|s| s.name != ".verify")
        .map(|s| s.rva + s.virtual_size.max(s.file_size))
        .max()
        .unwrap()
        .next_multiple_of(4096);
    fs::write(
        p.join("row.bin"),
        [original, original + 1, 0].map(u32::to_le_bytes).concat(),
    )
    .unwrap();
    let src = link(original, "source.exe");
    let a = Analyzer::new(&src).unwrap();
    let entry = *a
        .map()
        .exports
        .iter()
        .find(|(_, v)| v.iter().any(|s| s == "protected_frame"))
        .unwrap()
        .0;
    let dest = a.map().headers.image_size + (entry & 15);
    let layout = Image::new(&a).unwrap().lift(entry).unwrap();
    let structural = layout.relocate(dest).unwrap();
    let compiler = volcanica::codegen::framed::RangeCompiler::new(&a).unwrap();
    let body = compiler.compile_exception(entry, dest).unwrap();
    body.ssa.verify().unwrap();
    assert!(!body.ssa.entries().is_empty());
    assert_eq!(body.fragment.bytes, structural.bytes);
    assert_eq!(body.fragment.pdata(), structural.pdata());
    assert_eq!(body.fragment.retained, 0);
    assert!(body.allocation.peak_gpr <= 14 && body.allocation.peak_xmm <= 16);
    let mut wrong = body.ssa.table().clone();
    wrong.handler_rva += 1;
    assert!(
        volcanica::ir::lift_exception_regions(&a.at(entry).unwrap(), &wrong, Default::default())
            .is_err()
    );
    let table = structural.exception_table.as_ref().unwrap();
    assert_eq!(
        serde_json::to_value(table).unwrap(),
        serde_json::to_value(body.fragment.exception_table.as_ref().unwrap()).unwrap()
    );
    assert_eq!(
        table.personality,
        if rust {
            "rust_eh_personality"
        } else {
            "__gxx_personality_seh0"
        }
    );
    assert!(table.ranges.iter().any(|r| r.action != 0));
    // A well-formed handler name is insufficient when the table itself is bad.
    let mut corrupt = src.clone();
    let section = a.map().headers.section(table.data_rva).unwrap();
    let file_offset = section.file_offset + (table.data_rva - section.rva);
    corrupt[file_offset as usize] = 0;
    let malformed = Analyzer::new(&corrupt).unwrap();
    assert!(
        volcanica::codegen::framed::RangeCompiler::new(&malformed)
            .unwrap()
            .compile_exception(entry, dest)
            .is_err()
    );
    assert!(
        Image::new(&malformed)
            .unwrap()
            .lift(entry)
            .unwrap_err()
            .to_string()
            .contains("landing pad base")
    );
    let case = if rust { "rust" } else { "cpp" };
    let version = Command::new(if rust { "rustc" } else { "g++" })
        .arg("--version")
        .output()
        .unwrap();
    assert!(version.status.success());
    let version = String::from_utf8(version.stdout).unwrap();
    let image_sha256 = volcanica::sha256(&src);
    functions::inventory(&src, &[(if rust { "rust" } else { "cpp" }, entry)]);
    let observe = |route: &str,
                   name: &str,
                   image: &[u8],
                   selected: u32,
                   reference: Option<&[ExceptionObservation]>| {
        let observed = observe_exception(p, name, selected.checked_sub(entry).unwrap());
        let matched = reference.map(|native| {
            if let Some(i) = first_exception_difference(native, &observed) {
                panic!(
                    "{case} {route} case {i}: native {:?}, copy {:?}",
                    native.get(i),
                    observed.get(i)
                );
            }
            observed.len()
        });
        let ssa = route == "ssa";
        let generated = reference.is_some();
        let report = serde_json::json!({
            "case": case,
            "route": route,
            "image_sha256": image_sha256,
            "output_sha256": volcanica::sha256(image),
            "discovered": true,
            "emitted": generated.then_some(true),
            "linked": generated.then_some(true),
            "executed": true,
            "matched": matched,
            "total": observed.len(),
            "held_out": observed.iter().filter(|o| o.held_out).count(),
            "paths": ["normal_return", "local_handling", "outward_propagation"],
            "conditional": ssa.then_some(!body.paired_reads.is_empty() || !body.paired_call_reads.is_empty()),
            "detail": {
                "fixture_sha256": volcanica::sha256(driver),
                "replayed_modes": observed.iter().filter(|o| o.replay).map(|o| o.mode).collect::<Vec<_>>(),
                "compiler": version.lines().next().unwrap(),
                "flags": if rust { "--edition=2024 -Copt-level=2 -Cpanic=unwind -Cstrip=none" }
                         else { "-O0 -fno-reorder-blocks-and-partition" },
                "entry_rva": entry, "selected_rva": selected,
                "scope": "Only protected_frame is selected. Original callees, language runtime and unwind data remain mapped.",
                "interpreter": "not run",
                "blocks": layout.graph().blocks.len(),
                "ssa_verified": ssa.then_some(true),
                "ssa_entries": ssa.then_some(body.ssa.entries().len()),
                "personality": table.personality,
                "handler_rva": table.handler_rva,
                "landing_sites": table.ranges.iter().filter(|r| r.landing_offset.is_some()).count(),
                "observations": observed,
            }
        });
        println!("VOLCANICA_PILOT {report}");
        observed
    };
    let native = observe("native", "source.exe", &src, entry, None);
    assert_eq!(native.iter().filter(|o| o.held_out).count(), 2);
    assert_eq!(native.iter().filter(|o| o.replay).count(), 3);
    let mut bad = native.clone();
    bad[1].cleanups = 0;
    assert_eq!(first_exception_difference(&native, &bad), Some(1));
    bad[1] = native[1].clone();
    bad[1].outer_caught = true;
    assert_eq!(first_exception_difference(&native, &bad), Some(1));

    // Both routes share layout information and are expected to emit identical
    // bytes. Link each actual fragment and its own .pdata row from scratch.
    fs::write(p.join("pad.bin"), vec![0u8; (dest - original) as usize]).unwrap();
    for (route, name, f) in [
        ("structural", "structural.exe", &structural),
        ("ssa", "ssa.exe", &body.fragment),
    ] {
        fs::write(p.join("body.bin"), &f.bytes).unwrap();
        fs::write(p.join("row.bin"), f.pdata().unwrap()).unwrap();
        let output = link(original, name);
        let b = Analyzer::new(&output).unwrap();
        let row = b.map().lookup(dest).unwrap();
        assert_eq!(row.range.begin_rva, dest);
        assert_eq!(row.range.end_rva, f.end_rva);
        assert_eq!(row.range.unwind_rva, f.runtime.unwrap().unwind_rva);
        assert_eq!(b.code_bytes(dest, f.end_rva).unwrap(), f.bytes);
        let copy = Image::new(&b)
            .unwrap()
            .lift(dest)
            .unwrap()
            .relocate(dest + 0x100000)
            .unwrap();
        assert_eq!(
            serde_json::to_value(copy.exception_table.as_ref().unwrap()).unwrap(),
            serde_json::to_value(table).unwrap()
        );
        observe(route, name, &output, dest, Some(&native));
    }
}
