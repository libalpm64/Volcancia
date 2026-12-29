//! Assemble a synthetic PE for static inspection. No fixture code is run.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]

use std::{fs, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::framed::{CompiledRange, RangeCompiler},
};

fn fixture() -> Vec<u8> {
    fixture_with_catch(0)
}

fn fixture_with_catch(rethrow: u8) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let run = |tool: &str, args: &[&str]| {
        assert!(
            Command::new(tool)
                .current_dir(dir.path())
                .args(args)
                .status()
                .unwrap()
                .success()
        );
    };
    fs::write(
        dir.path().join("vcrt.def"),
        "LIBRARY VCRUNTIME140.dll\nEXPORTS\n__CxxFrameHandler3\n_CxxThrowException\n",
    )
    .unwrap();
    run("dlltool", &["-d", "vcrt.def", "-l", "vcrt.a"]);
    fs::write(
        dir.path().join("late.s"),
        r#"
.text
.globl late
.seh_proc late
late:
subq $56,%rsp
.seh_stackalloc 56
.seh_endprologue
movq $-2,40(%rsp)
threshold:
call cleanup
xor %eax,%eax
addq $56,%rsp
ret
.seh_handler __CxxFrameHandler3,@unwind,@except
.seh_handlerdata
.rva info
.rva mutable_info
.text
.seh_endproc
.p2align 4
.seh_proc cleanup
cleanup:
.seh_endprologue
ret
.seh_endproc

.if scoped
.data
dynamic_amount: .long 33
.text
.p2align 4
.globl limit_probe
.seh_proc limit_probe
limit_probe:
.seh_endprologue
.byte 0x48,0x83,0xec,0x10,0x4c,0x89,0x14,0x24,0x4c,0x89,0x5c,0x24,0x08,0x4d,0x33,0xdb,0x4c,0x8d,0x54,0x24,0x18,0x4c,0x2b,0xd0,0x4d,0x0f,0x42,0xd3,0x65,0x4c,0x8b,0x1c,0x25,0x10,0x00,0x00,0x00,0x4d,0x3b,0xd3,0x73,0x16,0x66,0x41,0x81,0xe2,0x00,0xf0,0x4d,0x8d,0x9b,0x00,0xf0,0xff,0xff,0x41,0xc6,0x03,0x00,0x4d,0x3b,0xd3,0x75,0xf0,0x4c,0x8b,0x14,0x24,0x4c,0x8b,0x5c,0x24,0x08,0x48,0x83,0xc4,0x10,0xc3
.seh_endproc
.endif

# A second owner and its outlined catch share the same IP map.
.globl owner,catch_target
.p2align 4
.seh_proc owner
owner:
.if realign
pushq %rbp
.seh_pushreg %rbp
pushq %rsi
.seh_pushreg %rsi
pushq %rbx
.seh_pushreg %rbx
subq $128,%rsp
.seh_stackalloc 128
leaq 64(%rsp),%rbp
.seh_setframe %rbp,64
.seh_endprologue
andq $-64,%rsp
movq %rsp,%rbx
movq %rbp,112(%rbx)
movq $-2,56(%rbp)
movl %ecx,80(%rbx)
.elseif returning
pushq %rbp
.seh_pushreg %rbp
subq $48,%rsp
.seh_stackalloc 48
leaq 48(%rsp),%rbp
.seh_setframe %rbp,48
.seh_endprologue
movq $-2,-8(%rbp)
.else
subq $56,%rsp
.seh_stackalloc 56
.seh_endprologue
movq $-2,40(%rsp)
.endif
.if scoped
subq $32,%rsp
call cleanup
addq $32,%rsp
movslq dynamic_amount(%rip),%rax
addq $15,%rax
andq $-16,%rax
call limit_probe
subq %rax,%rsp
movq %rsp,%rdx
subq $48,%rsp
leaq 64(%rbx),%r8
movq %r8,32(%rsp)
.endif
inside_try:
call cleanup
.if scoped
addq $48,%rsp
.endif
.if separate_table
cmpl $1,%eax
ja resume
leaq catch_cases(%rip),%rdx
movslq (%rdx,%rax,4),%rax
addq %rdx,%rax
jmp *%rax
.endif
.if (rethrow == 2) || (multi == 1)
second_try:
call cleanup
.endif
resume:
.if realign
movl 80(%rbx),%eax
leaq 64(%rbp),%rsp
popq %rbx
popq %rsi
popq %rbp
.elseif returning
xor %eax,%eax
addq $48,%rsp
popq %rbp
.else
xor %eax,%eax
addq $56,%rsp
.endif
ret
.seh_handler __CxxFrameHandler3,@unwind,@except
.seh_handlerdata
.rva shared_info
.text
.seh_endproc

.p2align 4
.seh_proc outlined
outlined:
movq %rdx,16(%rsp)
.if terminal
pushq %rbp
.seh_pushreg %rbp
pushq %rsi
.seh_pushreg %rsi
subq $56,%rsp
.seh_stackalloc 56
leaq 48(%rdx),%rbp
movaps %xmm6,32(%rsp)
.seh_savexmm %xmm6,32
.seh_endprologue
catch_target:
movq -16(%rbp),%rax
movq -16(%rbp),%rcx
cmpq %rcx,(%rax)
.if terminal == 2
cmove -16(%rbp),%rcx
.else
cmove %rax,%rcx
.endif
movq %rcx,(%rax)
xorps %xmm0,%xmm0
movups %xmm0,(%rcx)
xor %ecx,%ecx
xor %edx,%edx
call _CxxThrowException
.if terminal == 2
.byte 0xeb,0
.endif
int3
.elseif rethrow
.if iterator
pushq %rbx
.seh_pushreg %rbx
.endif
pushq %rbp
.seh_pushreg %rbp
.if iterator
pushq %rdi
.seh_pushreg %rdi
.endif
subq $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.byte 0x48,0x8b,0xea
catch_target:
.if iterator
movq 32(%rbp),%rbx
movq 48(%rbp),%rdi
.byte 0x48,0x3b,0xdf
je loop_exit
loop_head:
.byte 0x48,0x8b,0xcb
call cleanup
addq $16,%rbx
.byte 0x48,0x3b,0xdf
jne loop_head
loop_exit:
.else
movq 32(%rbp),%rcx
call cleanup
.endif
.byte 0x33,0xd2,0x33,0xc9
call _CxxThrowException
nop
.elseif realign
pushq %rbp
.seh_pushreg %rbp
pushq %rsi
.seh_pushreg %rsi
pushq %rbx
.seh_pushreg %rbx
subq $32,%rsp
.seh_stackalloc 32
leaq 64(%rdx),%rbp
.seh_endprologue
andq $-64,%rdx
movq %rdx,%rbx
.if scoped
subq $48,%rsp
leaq 12(%rbx),%r8
movq %r8,32(%rsp)
.endif
call cleanup
.if scoped
addq $48,%rsp
.endif
movl %eax,80(%rbx)
catch_target:
leaq resume(%rip),%rax
addq $32,%rsp
popq %rbx
popq %rsi
popq %rbp
ret
.elseif returning
pushq %rbp
.seh_pushreg %rbp
subq $32,%rsp
.seh_stackalloc 32
leaq 48(%rdx),%rbp
.seh_endprologue
catch_target:
.if multi == 2
leaq second_target(%rip),%rax
.elseif multi == 1
leaq second_try(%rip),%rax
.else
leaq resume(%rip),%rax
.endif
addq $32,%rsp
popq %rbp
ret
.else
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
catch_target:
leaq resume(%rip),%rax
addq $40,%rsp
ret
.endif
.seh_handler __CxxFrameHandler3,@unwind,@except
.seh_handlerdata
.rva shared_info
.text
.seh_endproc

.if (rethrow == 2) || multi
.p2align 4
.seh_proc second_catch
second_catch:
movq %rdx,16(%rsp)
.if multi
pushq %rbp
.seh_pushreg %rbp
subq $32,%rsp
.seh_stackalloc 32
leaq 48(%rdx),%rbp
.seh_endprologue
.if multi == 2
nop
nested_try:
xor %ecx,%ecx
xor %edx,%edx
call cleanup
nop
.endif
second_target:
leaq resume(%rip),%rax
addq $32,%rsp
popq %rbp
ret
.else
pushq %rbp
.seh_pushreg %rbp
subq $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.byte 0x48,0x8b,0xea
second_target:
movq 48(%rbp),%rdx
movq 32(%rbp),%rcx
call cleanup
.byte 0x33,0xd2,0x33,0xc9
call _CxxThrowException
nop
.endif
.seh_handler __CxxFrameHandler3,@unwind,@except
.seh_handlerdata
.rva shared_info
.text
.seh_endproc
.endif

.section .rdata,"dr"
.p2align 4
.if separate_table
catch_cases:
.long resume-catch_cases,inside_try-catch_cases
.endif
shared_info:
.if (rethrow == 2) || multi
.long 0x19930522,4
.rva shared_actions
.long 2
.rva try_table
.if multi == 1
.long 6
.elseif multi == 2
.long 7
.else
.long 8
.endif
.else
.long 0x19930522,2
.rva shared_actions
.long 1
.rva try_table
.long 4+rethrow
.endif
.rva shared_ips
.long 40+80*realign,0,1
shared_actions:
.if multi == 2
.long -1,0,-1,0,1,0,1,0
try_table:
.long 0,0,3,1
.rva catch_two
.long 2,2,3,1
.rva catch_array
catch_two:
.long 0x40,0,0
.rva second_catch
.long 56
.else
.long -1,0,-1,0
.if (rethrow == 2) || multi
.long -1,0,-1,0
.endif
try_table:
.long 0,0,1,1
.rva catch_array
.if (rethrow == 2) || multi
.long 2,2,3,1
.rva catch_two
catch_two:
.long 0x40,0,0
.rva second_catch
.long 56
.endif
.endif
catch_array:
.if multi == 1
.long 0
.rva type_int
.long 36
.else
.long 0x40,0,0
.endif
.rva outlined
.long 56+16*iterator+16*realign+32*(terminal&1)+16*(terminal&2)
shared_ips:
.rva owner
.long -1
.rva inside_try
.long 0
.if (rethrow == 2) || (multi == 1)
.rva second_try
.long 2
.endif
.rva resume
.long -1
.rva outlined
.if multi == 2
.long 3
.rva second_catch
.long 1
.rva nested_try
.long 2
.rva second_target
.long 1
.elseif multi == 1
.long 1
.rva second_catch
.long 3
.p2align 3
type_int:
.quad 0,0
.asciz ".H"
.else
.if rethrow
.long 0
.rva catch_target
.endif
.long 1
.if (rethrow == 2) || multi
.rva second_catch
.long 0
.rva second_target
.long 3
.endif
.endif

.macro descriptor
.long 0x19930522,1
.rva actions
.long 0,0,1
.rva ips
.long 40,0,5
.endm
.section .rdata,"dr"
.p2align 4
info:
descriptor
actions:
.long 0xffffffff
.rva cleanup
ips:
.rva threshold
.long 0
.data
.p2align 4
mutable_info:
descriptor

.text
.p2align 4
.globl dispatch_caller
.seh_proc dispatch_caller
dispatch_caller:
subq $56,%rsp
.seh_stackalloc 56
.seh_endprologue
movq $-2,40(%rsp)
cmpq $1,%rcx
ja default_case
leaq cases(%rip),%rdx
movslq (%rdx,%rcx,4),%rax
addq %rdx,%rax
jmp *%rax
arm:
movl $1,%eax
jmp store_arg
other_arm:
movl $2,%eax
jmp store_arg
default_case:
xorl %eax,%eax
store_arg:
movq %rax,32(%rsp)
call read_arg
addq $56,%rsp
ret
.seh_handler __CxxFrameHandler3,@unwind,@except
.seh_handlerdata
.rva dispatch_info
.text
.seh_endproc
.seh_proc read_arg
read_arg:
.seh_endprologue
lock incq (%r8)
movq 40(%rsp),%rax
ret
.seh_endproc

.section .rdata,"dr"
.p2align 4
cases:
.long arm-cases,other_arm-cases
dispatch_info:
.long 0x19930522,1
.rva actions
.long 0,0,2
.rva dispatch_ips
.long 40,0,1
dispatch_ips:
.rva dispatch_caller
.long -1
.rva arm
.long 0
"#,
    )
    .unwrap();
    let table = if matches!(rethrow, 5 | 11) {
        "separate_table=1"
    } else {
        "separate_table=0"
    };
    let scoped = if rethrow == 12 {
        "scoped=1"
    } else {
        "scoped=0"
    };
    let alignment = if matches!(rethrow, 6 | 12) {
        "realign=1"
    } else {
        "realign=0"
    };
    let terminal = match rethrow {
        9 | 11 => "terminal=1",
        10 => "terminal=2",
        _ => "terminal=0",
    };
    let multi = match rethrow {
        7 => "multi=1",
        8 => "multi=2",
        _ => "multi=0",
    };
    let rethrow = if matches!(rethrow, 5..=12) {
        4
    } else {
        rethrow
    };
    let returning = if rethrow == 4 {
        "returning=1"
    } else {
        "returning=0"
    };
    let rethrow = if rethrow == 4 { 0 } else { rethrow };
    let symbol = format!("rethrow={}", if rethrow == 3 { 1 } else { rethrow });
    let iterator = if rethrow == 3 {
        "iterator=1"
    } else {
        "iterator=0"
    };
    run(
        "as",
        &[
            "--defsym", scoped, "--defsym", alignment, "--defsym", table, "--defsym", returning,
            "--defsym", &symbol, "--defsym", iterator, "--defsym", multi, "--defsym", terminal,
            "-o", "late.o", "late.s",
        ],
    );
    run(
        "ld",
        &[
            "-shared",
            "--export-all-symbols",
            "-e",
            "0",
            "-o",
            "late.dll",
            "late.o",
            "vcrt.a",
        ],
    );
    fs::read(dir.path().join("late.dll")).unwrap()
}

#[test]
fn late_fh3_threshold_is_placement_only_and_requires_readonly_tables() {
    let bytes = fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let export = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let entry = export("late");
    let row = a.map().lookup(entry).unwrap().range;
    assert!(a.relative_eh_graph(row).is_err());
    let compiler = RangeCompiler::new(&a).unwrap();
    let CompiledRange::Regions(body) = compiler.compile(entry).unwrap() else {
        panic!("expected FH3 placement")
    };
    let xdata = body.fragment.pending_unwind.as_ref().unwrap();
    let threshold = u32::from_le_bytes(xdata[xdata.len() - 8..xdata.len() - 4].try_into().unwrap());
    assert_eq!(threshold, body.fragment.begin_rva + 13);
    let section = a.map().headers.section(row.unwind_rva).unwrap();
    let field = (section.file_offset + row.unwind_rva - section.rva) as usize + 12;
    let mut altered = bytes.clone();
    altered.copy_within(field + 4..field + 8, field);
    let other = Analyzer::new(&altered).unwrap();
    let error = other
        .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
        .err()
        .expect("writable FH3 descriptor");
    assert_eq!(error.to_string(), "invalid FH3 data");
    let index = RangeCompiler::new(&other).unwrap();
    assert!(index.compile(entry).is_err());
    let base = other.map().headers.preferred_base;
    assert!(index.stable_placement(&bytes, base).is_err());
    assert!(index.stable_placement(&altered, base + 1).is_err());
    let placement = index.stable_placement(&altered, base).unwrap();
    assert!(placement.compile_fh3_identity(entry + 1).is_err());
    let body = placement.compile_fh3_identity(entry).unwrap();
    body.ssa().verify().unwrap();
    assert_eq!(body.root_rva(), entry);
    assert_eq!(body.bytes(), other.code_bytes(entry, row.end_rva).unwrap());
    assert_eq!(body.instruction_count(), 6);
    assert!(index.compile(entry).is_err());
}

#[test]
fn catch_uses_original_owner_and_rejects_bad_tables() {
    let bytes = fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let export = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let entry = export("owner");
    let row = a.map().lookup(entry).unwrap().range;
    let (g, _, proof) = a.source_eh_graph(row).unwrap();
    assert!(proof.fh3.is_none());
    assert_eq!(proof.scopes.regions.len(), 1);
    assert_eq!(proof.scopes.contributions.len(), 2);
    let handlers = &proof.scopes.regions[0].handlers;
    assert_eq!(handlers.len(), 1);
    let pc = handlers[0].continuations[0];
    assert_eq!(pc, entry + 18);
    assert!(g.blocks.iter().any(|b| b.begin_rva == pc));
    assert!(a.relative_eh_graph(row).is_err());
    assert!(
        a.relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
            .is_err()
    );
    let compiler = RangeCompiler::new(&a).unwrap();
    let stable = compiler
        .stable_placement(&bytes, a.map().headers.preferred_base)
        .unwrap();
    let (code, encoded) = stable.compile_handler(entry).unwrap();
    assert!(encoded > 0);
    assert_eq!(code, a.code_bytes(entry, row.end_rva).unwrap());
    let read_word = |rva| {
        let section = a.map().headers.section(rva).unwrap();
        let pos = (section.file_offset + rva - section.rva) as usize;
        u32::from_le_bytes(bytes[pos..pos + 4].try_into().unwrap())
    };
    let info = read_word(row.unwind_rva + 12);
    let tries = read_word(info + 16);
    let catches = read_word(tries + 16);
    for (rva, value) in [
        (tries + 8, 2u32),
        (tries + 12, u32::MAX),
        (tries + 16, tries),
        (catches + 4, 1),
        (catches + 12, entry),
        (catches + 16, 48),
        (export("catch_target") + 3, 0),
    ] {
        let section = a.map().headers.section(rva).unwrap();
        let pos = (section.file_offset + rva - section.rva) as usize;
        let mut bad = bytes.clone();
        bad[pos..pos + 4].copy_from_slice(&value.to_le_bytes());
        let other = Analyzer::new(&bad).unwrap();
        assert!(other.source_eh_graph(row).is_err(), "field {rva:#x}");
    }
}

#[test]
fn empty_noexcept_map_relocates_only_the_inactive_threshold() {
    let mut bytes = fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let entry = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "late"))
        .unwrap()
        .0;
    let row = a.map().lookup(entry).unwrap().range;
    let offset = |rva| {
        let section = a.map().headers.section(rva).unwrap();
        (section.file_offset + rva - section.rva) as usize
    };
    let word = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    let info = offset(word(offset(row.unwind_rva) + 12));
    let ips = offset(word(info + 24));
    let actions = word(info + 8);
    bytes[info + 4..info + 12].fill(0);
    bytes[ips + 4..ips + 8].fill(0xff);

    let a = Analyzer::new(&bytes).unwrap();
    assert!(a.relative_eh_graph(row).is_err());
    let compiler = RangeCompiler::new(&a).unwrap();
    let CompiledRange::Regions(body) = compiler.compile(entry).unwrap() else {
        panic!("expected empty noexcept placement")
    };
    let xdata = body.fragment.pending_unwind.as_ref().unwrap();
    let tail = &xdata[xdata.len() - 48..];
    assert_ne!(entry, body.fragment.begin_rva);
    assert_eq!(&tail[4..12], &[0; 8]);
    assert_eq!(&tail[40..44], &(body.fragment.begin_rva + 13).to_le_bytes());
    assert_eq!(&tail[44..], &u32::MAX.to_le_bytes());

    for (at, value) in [
        (info + 8, actions),
        (info + 20, 0),
        (info + 20, 2),
        (info + 36, 1),
        (ips, entry - 1),
        (ips + 4, 0),
    ] {
        let mut bad = bytes.clone();
        bad[at..at + 4].copy_from_slice(&value.to_le_bytes());
        let other = Analyzer::new(&bad).unwrap();
        assert!(
            other
                .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
                .is_err(),
            "field {at:#x}"
        );
    }
}

#[test]
fn rethrow_preserves_external_thresholds_and_appends_only_the_owner() {
    let bytes = fixture_with_catch(1);
    let a = Analyzer::new(&bytes).unwrap();
    let export = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let entry = export("owner");
    let target = export("catch_target");
    let row = a.map().lookup(entry).unwrap().range;
    let child = a.map().lookup(target).unwrap().range;
    assert!(a.relative_eh_graph(row).is_err());
    let (_, _, proof) = a
        .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
        .unwrap();
    let map = proof.fh3.as_ref().unwrap();
    let base = a.map().headers.image_size;
    assert!(map.permits_rethrow(entry, base, &proof.scopes));
    assert!(!map.permits_rethrow(child.begin_rva, base, &proof.scopes));
    assert!(map.relocate(child.begin_rva, base).is_err());
    assert!(proof.scopes.continuations.is_empty());
    assert_eq!(proof.scopes.contributions.len(), 2);
    let CompiledRange::Regions(body) = RangeCompiler::new(&a).unwrap().compile(entry).unwrap()
    else {
        panic!("expected appended FH3 rethrow owner")
    };
    let dest = body.fragment.begin_rva;
    assert!(dest >= base);
    let record = body.fragment.pending_unwind.as_ref().unwrap();
    let offset = |pc| {
        let s = a.map().headers.section(pc).unwrap();
        (s.file_offset + pc - s.rva) as usize
    };
    let read = |buf: &[u8], i: usize| u32::from_le_bytes(buf[i..i + 4].try_into().unwrap());
    let info = read(&bytes, offset(row.unwind_rva + 12));
    let ips = read(&bytes, offset(info + 24));
    assert_eq!(read(record, 16 + 20), 8);
    assert_eq!(read(record, 16 + 16), read(&bytes, offset(info + 16)));
    assert_eq!(&record[56..96], &bytes[offset(ips)..offset(ips) + 40]);
    let appended: Vec<_> = record[96..]
        .chunks_exact(8)
        .map(|pair| (read(pair, 0), read(pair, 4)))
        .collect();
    assert_eq!(
        appended,
        [(dest, u32::MAX), (dest + 13, 0), (dest + 18, u32::MAX)]
    );

    let actions = read(&bytes, offset(info + 8));
    for (pc, value) in [
        (child.unwind_rva + 5, 0x52),
        (child.begin_rva + 10, 0x49),
        (target + 3, 56),   // parent's return-address slot
        (target + 4, 0xe9), // tail transfer instead of the cleanup call
        (target + 9, 0x31),
        (target + 12, 0xdb),
        (target + 13, 0xe9),
        (target + 18, 0xc3),
        (ips + 36, 0),
        (ips + 32, (target + 1) as u8),
        (actions + 8, 0),
    ] {
        let mut bad = bytes.clone();
        assert_ne!(bad[offset(pc)], value);
        bad[offset(pc)] = value;
        let other = Analyzer::new(&bad).unwrap();
        assert!(
            other
                .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
                .is_err(),
            "field {pc:#x}"
        );
    }
    let mut bad = bytes.clone();
    let name = b"_CxxThrowException\0";
    let i = bytes.windows(name.len()).position(|s| s == name).unwrap();
    bad[i + 1] = b'X';
    let other = Analyzer::new(&bad).unwrap();
    assert!(
        other
            .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
            .is_err()
    );
}

#[test]
fn rethrow_checks_each_disjoint_try_and_inherited_prologue_state() {
    let bytes = fixture_with_catch(2);
    let a = Analyzer::new(&bytes).unwrap();
    let entry = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "owner"))
        .unwrap()
        .0;
    let row = a.map().lookup(entry).unwrap().range;
    let (_, _, proof) = a
        .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
        .unwrap();
    assert_eq!(proof.scopes.regions.len(), 2);
    assert_eq!(proof.scopes.contributions.len(), 3);
    let base = a.map().headers.image_size;
    let map = proof.fh3.as_ref().unwrap();
    assert!(map.permits_rethrow(entry, base, &proof.scopes));
    let out = map.relocate(base, base + 128).unwrap();
    let file = |pc| {
        let s = a.map().headers.section(pc).unwrap();
        (s.file_offset + pc - s.rva) as usize
    };
    let word = |at| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    let info = file(word(file(row.unwind_rva + 12)));
    let ips = file(word(info + 24));
    let tries = file(word(info + 16));
    let second = proof.scopes.regions[1].handlers[0].funclet;
    assert_eq!(&out[56..120], &bytes[ips..ips + 64]);
    assert_eq!(out.len(), 56 + 12 * 8);
    let check = |image: &[u8]| {
        Analyzer::new(image)
            .unwrap()
            .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
            .is_ok()
    };
    for (pos, value) in [
        (tries + 20, 0),           // overlapping intervals
        (file(second) + 16, 56),   // second catch reads the return address
        (file(second) + 27, 0xdb), // wrong rethrow argument
        (ips + 60, 1),             // catch state from the previous handler
    ] {
        let mut bad = bytes.clone();
        assert_ne!(bad[pos], value);
        bad[pos] = value;
        assert!(!check(&bad));
    }

    // An omitted entry transition is safe only when the exact preceding
    // state already applies throughout the first catch prologue.
    let mut short = bytes.clone();
    short[info + 20] = 7;
    short.copy_within(ips + 40..ips + 64, ips + 32);
    assert!(!check(&short));
    short[ips + 28..ips + 32].fill(0);
    assert!(check(&short));
}

#[test]
fn rethrow_accepts_exactly_shared_child_records_without_sharing_body_proofs() {
    let bytes = fixture_with_catch(2);
    let a = Analyzer::new(&bytes).unwrap();
    let entry = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "owner"))
        .unwrap()
        .0;
    let row = a.map().lookup(entry).unwrap().range;
    let (_, _, proof) = a
        .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
        .unwrap();
    let child = |i: usize| {
        a.map()
            .lookup(proof.scopes.regions[i].handlers[0].funclet)
            .unwrap()
            .range
    };
    let (first, second) = (child(0), child(1));
    let file = |pc| {
        let s = a.map().headers.section(pc).unwrap();
        (s.file_offset + pc - s.rva) as usize
    };
    let tuple: Vec<_> = [second.begin_rva, second.end_rva, second.unwind_rva]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    let field = bytes.windows(12).position(|b| b == tuple).unwrap() + 8;
    let mut folded = bytes.clone();
    folded[field..field + 4].copy_from_slice(&first.unwind_rva.to_le_bytes());
    let check = |image: &[u8]| {
        Analyzer::new(image).is_ok_and(|analyzer| {
            analyzer
                .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
                .is_ok()
        })
    };
    assert!(check(&folded));
    let other = Analyzer::new(&folded).unwrap();
    let (_, _, shared) = other
        .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
        .unwrap();
    let base = a.map().headers.image_size;
    assert_eq!(
        shared.fh3.unwrap().relocate(base, base + 128).unwrap(),
        proof.fh3.unwrap().relocate(base, base + 128).unwrap()
    );
    for rva in [first.unwind_rva + 4, row.unwind_rva] {
        let mut bad = folded.clone();
        bad[field..field + 4].copy_from_slice(&rva.to_le_bytes());
        assert!(!check(&bad));
    }
    for pos in [
        file(first.unwind_rva + 12), // different FuncInfo
        file(first.unwind_rva + 5),  // inconsistent allocation
        file(second.begin_rva + 9),  // second prologue must still agree
        file(second.begin_rva + 27), // second rethrow must still be verified
    ] {
        let mut bad = folded.clone();
        bad[pos] ^= 1;
        assert!(!check(&bad));
    }
}

#[test]
fn destructor_loop_rethrows_without_a_returning_catch_path() {
    let bytes = fixture_with_catch(3);
    let a = Analyzer::new(&bytes).unwrap();
    let export = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    let row = a.map().lookup(export("owner")).unwrap().range;
    let target = export("catch_target");
    let child = a.map().lookup(target).unwrap().range;
    let (_, _, proof) = a
        .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
        .unwrap();
    assert!(proof.scopes.continuations.is_empty());
    assert!(proof.fh3.as_ref().unwrap().permits_rethrow(
        row.begin_rva,
        a.map().headers.image_size,
        &proof.scopes
    ));
    let CompiledRange::Regions(body) = RangeCompiler::new(&a)
        .unwrap()
        .compile(row.begin_rva)
        .unwrap()
    else {
        panic!("expected moved FH3 owner")
    };
    assert_ne!(body.fragment.begin_rva, row.begin_rva);
    for (pc, value) in [
        (child.unwind_rva + 7, 0x60), // wrong nonvolatile save
        (target + 1, 0x89),           // store instead of cursor read
        (target + 3, 56),             // return address
        (target + 12, 1),             // conditional escape into loop body
        (target + 16, 0xe9),          // jump instead of call
        (target + 24, 0),             // zero stride
        (target + 29, 0xff),          // backedge into instruction
        (target + 30, 0xc3),          // returning epilogue
    ] {
        let section = a.map().headers.section(pc).unwrap();
        let pos = (section.file_offset + pc - section.rva) as usize;
        let mut bad = bytes.clone();
        assert_ne!(bad[pos], value);
        bad[pos] = value;
        let other = Analyzer::new(&bad).unwrap();
        assert!(
            other
                .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
                .is_err(),
            "site {pc:#x}"
        );
    }
}

#[test]
fn pinned_conditional_requires_both_members_of_the_same_chain() {
    let mut bytes = fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let r = a.map().functions[0].range;
    let start = r.begin_rva;
    assert!(a.map().exports[&start].iter().any(|s| s == "late"));
    let file = |rva: u32| {
        let section = a.map().headers.section(rva).unwrap();
        (section.file_offset + rva - section.rva) as usize
    };
    let read = |i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
    let directory = file(read(read(60) as usize + 24 + 112 + 3 * 8));
    let child_info = a.map().functions[2].range.unwind_rva;
    let chain = file(child_info);
    let at = file(start);
    let info = file(r.unwind_rva) + 12;
    bytes.copy_within(info + 4..info + 8, info);
    // Keep the real setup. Branch to the second child or fall through to the first.
    bytes[at + 4..at + 11].copy_from_slice(&[0x85, 0xc9, 0x74, 2, 0x90, 0x90, 0xc3]);
    for (i, value) in [
        start,
        start + 8,
        r.unwind_rva,
        start + 8,
        start + 10,
        child_info,
        start + 10,
        start + 11,
        child_info,
    ]
    .into_iter()
    .enumerate()
    {
        bytes[directory + 4 * i..directory + 4 * i + 4].copy_from_slice(&value.to_le_bytes());
    }
    bytes[chain..chain + 4].copy_from_slice(&[0x21, 0, 0, 0]);
    bytes.copy_within(directory..directory + 12, chain + 4);
    let check = |data: &[u8]| {
        let a = Analyzer::new(data).unwrap();
        let index = RangeCompiler::new(&a).unwrap();
        let p = index
            .stable_placement(data, a.map().headers.preferred_base)
            .unwrap();
        p.compile_fh3_identity(start)
    };
    let body = check(&bytes).unwrap();
    assert_eq!(body.bytes(), &bytes[at..at + 8]);
    // The child returns before the taken target. Discovery has no local
    // edge to that instruction, but the pinned graph knows its exact entry.
    let mut split = bytes.clone();
    split[at + 7] = 3;
    split[at + 10..at + 12].copy_from_slice(&[0xc3, 0xc3]);
    split[directory + 28..directory + 32].copy_from_slice(&(start + 12).to_le_bytes());
    assert_eq!(check(&split).unwrap().bytes(), &split[at..at + 8]);
    split[at + 11] = 0x0f; // Truncated instruction cannot supply the target.
    assert!(check(&split).is_err());
    let mut local = bytes.clone();
    local[at + 7] = 0xfc; // Local taken edge, external fallthrough.
    assert_eq!(check(&local).unwrap().bytes(), &local[at..at + 8]);
    let mut bad = bytes.clone();
    bad[at + 7] = 5; // Outside either child.
    assert!(check(&bad).is_err());
    bytes[chain + 8] ^= 1; // Corrupt the parent end in both child records.
    assert!(check(&bytes).is_err());
}

#[test]
fn terminal_catch_compiles_with_its_owner() {
    for count in [1, 2] {
        let bytes = fixture_with_catch(count);
        let a = Analyzer::new(&bytes).unwrap();
        let target = *a
            .map()
            .exports
            .iter()
            .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
            .unwrap()
            .0;
        let child = a.map().lookup(target).unwrap().range;
        let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        let CompiledRange::Joined(group) = compiler.compile(child.begin_rva).unwrap() else {
            panic!("expected group")
        };
        assert_eq!(group.sources[0], owner);
        assert_eq!(group.sources[1], child);
        assert_eq!(group.funclets.len(), count as usize);
        assert_eq!(group.runtime.len(), group.sources.len());

        let word = |pc: u32| {
            let at = (pc - group.xdata_rva) as usize;
            u32::from_le_bytes(group.xdata[at..at + 4].try_into().unwrap())
        };
        let info = word(group.runtime[0].unwind_rva + 12);
        let tries = word(info + 16);
        assert_eq!(word(info + 12), u32::from(count));
        let ips = word(info + 24);
        let half = word(info + 20) / 2;
        for i in 0..half {
            let pc = word(ips + 8 * i);
            let index = group
                .sources
                .iter()
                .position(|r| (r.begin_rva..r.end_rva).contains(&pc))
                .unwrap();
            assert_eq!(
                word(ips + 8 * (half + i)),
                group.runtime[index].begin_rva + (pc - group.sources[index].begin_rva)
            );
            assert_eq!(word(ips + 8 * i + 4), word(ips + 8 * (half + i) + 4));
        }
        for (i, row) in group.runtime.iter().skip(1).enumerate() {
            let src = group.sources[i + 1];
            assert_eq!(word(row.unwind_rva + 12), info);
            assert_eq!(word(word(tries + 20 * i as u32 + 16) + 12), row.begin_rva);
            let moved = group.member(src.begin_rva, src.end_rva).unwrap();
            let code = a.code_bytes(src.begin_rva, src.end_rva).unwrap();
            assert_eq!(moved.last(), Some(&0x90));
            for pos in [code.len() - 15, code.len() - 6] {
                let target = |start: u32, b: &[u8]| {
                    assert_eq!(b[pos], 0xe8);
                    i64::from(start)
                        + pos as i64
                        + 5
                        + i64::from(i32::from_le_bytes(b[pos + 1..pos + 5].try_into().unwrap()))
                };
                assert_eq!(target(src.begin_rva, code), target(row.begin_rva, moved));
            }
        }
        for ssa in group.funclets.values() {
            ssa.verify().unwrap();
        }
    }
}

#[test]
fn terminal_catch_rejects_partial_or_inconsistent_groups() {
    let bytes = fixture_with_catch(2);
    let a = Analyzer::new(&bytes).unwrap();
    let entry = *a
        .map()
        .exports
        .iter()
        .find(|(_, n)| n.iter().any(|s| s == "owner"))
        .unwrap()
        .0;
    let row = a.map().lookup(entry).unwrap().range;
    let (_, _, proof) = a
        .relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))
        .unwrap();
    let map = proof.fh3.unwrap();
    let sources = map.rethrow_sources().unwrap();
    let base = a.map().headers.image_size;
    let starts: Vec<_> = sources.iter().map(|r| base + r.begin_rva).collect();
    let unwind = base * 2;
    assert!(map.relocate_rethrows(&starts, unwind).is_ok());
    for invalid in [
        &starts[..2],
        &[starts[0], starts[1], starts[1]],
        &[starts[0], starts[1], starts[2] + 1],
    ] {
        assert!(map.relocate_rethrows(invalid, unwind).is_err());
    }
    for dst in [unwind + 1, starts[1], i32::MAX as u32 - 3] {
        assert!(map.relocate_rethrows(&starts, dst).is_err());
    }
    // A valid first member must not conceal an invalid sibling.
    let second = sources[2].begin_rva;
    let section = a.map().headers.section(second).unwrap();
    let mut bad = bytes.clone();
    bad[(section.file_offset + second + 27 - section.rva) as usize] = 0xdb;
    let other = Analyzer::new(&bad).unwrap();
    assert!(
        RangeCompiler::new(&other)
            .unwrap()
            .compile(sources[1].begin_rva)
            .is_err()
    );
}

fn dispatch_target(a: &Analyzer<'_>) -> (u32, u32) {
    let owner = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "dispatch_caller"))
        .unwrap()
        .0;
    (owner, a.map().lookup(owner).unwrap().range.end_rva)
}
#[test]
fn cleanup_caller_replays_cases_before_checking_fh3_states() {
    let data = fixture();
    let a = Analyzer::new(&data).unwrap();
    let (owner, pc) = dispatch_target(&a);
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut trace = vec![];
    let compiled = compiler
        .compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))))
        .unwrap_or_else(|e| panic!("{e:#} {trace:?}"));
    let CompiledRange::Fixed(body) = compiled else {
        panic!("expected fixed argument consumer")
    };
    let c = body.input_contract.unwrap();
    assert_eq!(c.required, vec![40..48]);
    assert_eq!(c.callers.len(), 1);
    assert_eq!(c.callers[0].caller_rva, owner);
    assert_eq!(
        c.callers[0].handler_rva,
        a.map()
            .lookup(owner)
            .unwrap()
            .unwind
            .as_ref()
            .unwrap()
            .handler_rva
    );
    assert!(c.callers[0].missing.is_empty());
}
#[test]
fn cleanup_caller_rejects_partial_argument_and_unbounded_index() {
    let data = fixture();
    let a = Analyzer::new(&data).unwrap();
    let (owner, pc) = dispatch_target(&a);
    let section = a.map().headers.section(owner).unwrap();
    let base = (section.file_offset + owner - section.rva) as usize;
    let code = a.code_bytes(owner, pc).unwrap();
    for (pattern, replacement) in [
        (&[0x48, 0x89, 0x44, 0x24, 0x20][..], 0x40),
        (&[0x77][..], 0x76),
    ] {
        let pos = code
            .windows(pattern.len())
            .position(|w| w == pattern)
            .unwrap();
        let mut bad = data.clone();
        bad[base + pos] = replacement;
        let b = Analyzer::new(&bad).unwrap();
        assert!(
            RangeCompiler::new(&b).unwrap().compile(pc).is_err(),
            "{pattern:?}"
        );
    }
}

#[test]
fn returning_catch_rebinds_only_with_its_parent() {
    let bytes = fixture_with_catch(4);
    let a = Analyzer::new(&bytes).unwrap();
    let target = *a
        .map()
        .exports
        .iter()
        .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
        .unwrap()
        .0;
    let child = a.map().lookup(target).unwrap().range;
    let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
    let (_, _, proof) = a
        .relative_eh_with_switches(owner, &mut |_, _, _, _| Ok(()))
        .unwrap();
    let map = proof.fh3.unwrap();
    let pc = map.group_continuation().unwrap();
    let base = a.map().headers.image_size;
    assert!(map.relocate(base, base + 128).is_err());
    assert!(
        map.relocate_rethrows(&[base, base + 64], base + 128)
            .is_err()
    );
    assert!(map.group_sources().is_some() && map.rethrow_sources().is_none());
    assert!(map.relocate_group(&[base], base + 128).is_err());
    let compiler = RangeCompiler::new(&a).unwrap();
    for entry in [owner.begin_rva, child.begin_rva] {
        let CompiledRange::Joined(group) = compiler.compile(entry).unwrap() else {
            panic!("incomplete FH3 group")
        };
        assert_eq!(group.sources, [owner, child]);
        let dst = group.runtime[1].begin_rva;
        let moved = group.member(child.begin_rva, child.end_rva).unwrap();
        let off = (target - child.begin_rva) as usize;
        let displacement = i32::from_le_bytes(moved[off + 3..off + 7].try_into().unwrap());
        assert_eq!(
            (dst + off as u32 + 7).checked_add_signed(displacement),
            Some(group.runtime[0].begin_rva + (pc - owner.begin_rva))
        );
        let word = |at: u32| {
            let off = (at - group.xdata_rva) as usize;
            u32::from_le_bytes(group.xdata[off..off + 4].try_into().unwrap())
        };
        let info = word(group.runtime[0].unwind_rva + 16);
        assert_eq!(word(group.runtime[1].unwind_rva + 12), info);
        assert_eq!(word(word(word(info + 16) + 16) + 12), dst);
        assert_eq!(word(info + 20), 8);
        let table = word(info + 24);
        assert_eq!(word(table + 56), dst);
        assert_eq!(word(table + 60), 1);
    }
}

#[test]
fn returning_catch_rejects_inconsistent_targets_and_restores() {
    let bytes = fixture_with_catch(4);
    let a = Analyzer::new(&bytes).unwrap();
    let target = *a
        .map()
        .exports
        .iter()
        .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
        .unwrap()
        .0;
    let child = a.map().lookup(target).unwrap().range;
    let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
    let sec = a.map().headers.section(target).unwrap();
    let off = (target - sec.rva + sec.file_offset) as usize;
    for (index, value) in [
        (off - 1, 16),
        (off + 2, 0x0d),
        (off + 10, 40),
        (off + 11, 0x5b),
    ] {
        let mut bad = bytes.clone();
        bad[index] = value;
        let analyzer = Analyzer::new(&bad).unwrap();
        assert!(
            analyzer
                .relative_eh_with_switches(owner, &mut |_, _, _, _| Ok(()))
                .is_err()
        );
    }
    let mut bad = bytes.clone();
    bad[off + 3..off + 7].copy_from_slice(&0i32.to_le_bytes());
    let analyzer = Analyzer::new(&bad).unwrap();
    assert!(
        analyzer
            .relative_eh_with_switches(owner, &mut |_, _, _, _| Ok(()))
            .is_err()
    );
}

#[test]
fn returning_catch_cannot_keep_a_switch_into_the_source_owner() {
    let bytes = fixture_with_catch(5);
    let a = Analyzer::new(&bytes).unwrap();
    let target = *a
        .map()
        .exports
        .iter()
        .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
        .unwrap()
        .0;
    let child = a.map().lookup(target).unwrap().range;
    let parent = a.fh3_catch_candidate(child.begin_rva).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for row in [parent, child] {
        assert!(!matches!(
            compiler.compile(row.begin_rva),
            Ok(CompiledRange::Joined(_))
        ));
    }
}

#[test]
fn aligned_returning_catch_requires_matching_owner_and_bounded_locals() {
    check_aligned_catch(6);
}

#[test]
fn scoped_fh3_requires_a_verified_probe_and_balanced_outgoing_areas() {
    check_aligned_catch(12);
}

fn check_aligned_catch(mode: u8) {
    let data = fixture_with_catch(mode);
    let a = Analyzer::new(&data).unwrap();
    let target = *a
        .map()
        .exports
        .iter()
        .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
        .unwrap()
        .0;
    let child = a.map().lookup(target).unwrap().range;
    let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for entry in [owner.begin_rva, child.begin_rva] {
        let mut trace = vec![];
        let result = compiler.compile_traced(entry, |s, e| trace.push((s, format!("{e:#}"))));
        let CompiledRange::Joined(group) = result.unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
        else {
            panic!("incomplete group")
        };
        assert_eq!(group.sources, [owner, child]);
        let moved = group.member(child.begin_rva, child.end_rva).unwrap();
        let off = (target - child.begin_rva) as usize;
        let resume = i32::from_le_bytes(moved[off + 3..off + 7].try_into().unwrap());
        assert_eq!(
            (group.runtime[1].begin_rva + off as u32 + 7).checked_add_signed(resume),
            Some(group.runtime[0].end_rva - 11)
        );
    }
    let mut changes = vec![
        (child, &[0x48, 0x83, 0xe2, 0xc0][..], 0xe0), // different mask
        (child, &[0x48, 0x89, 0xd3], 0xcb),           // wrong establisher
        (child, &[0x89, 0x43, 80], if mode == 12 { 255 } else { 79 }), // below locals for one residue
        (child, &[0x89, 0x43, 80], 109),                               // partial frame-link overlap
        (child, &[0x89, 0x43, 80], 120),                               // state slot
        (child, &[0x5b, 0x5e], 0x5f),                                  // wrong restore
        (owner, &[0x48, 0x83, 0xe4, 0xc0], 0xe0),
        (owner, &[0x48, 0x89, 0x6b, 112], 113),
        (owner, &[0x89, 0x4b, 80], 112),
        (owner, &[0x8b, 0x43, 80], 120),
        (owner, &[0x48, 0x8d, 0x65, 64], 56),
    ];
    if mode == 12 {
        for row in [owner, child] {
            changes.push((row, &[0x48, 0x83, 0xec, 48], 40));
            changes.push((row, &[0x48, 0x83, 0xc4, 48], 32));
            changes.push((row, &[0x4c, 0x89, 0x44, 0x24, 32], 41));
        }
        changes.push((owner, &[0x48, 0x83, 0xe0, 0xf0], 0xf8));
        changes.push((owner, &[0x48, 0x83, 0xc0, 15], 14));
        changes.push((owner, &[0x48, 0x29, 0xc4], 0xcc));
        changes.push((child, &[0x4c, 0x8d, 0x43, 12], 112));
        // Keep the allocation and the call intact but alter the probe's page step.
        let probe = *a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|s| s == "limit_probe"))
            .unwrap()
            .0;
        changes.push((
            a.map().lookup(probe).unwrap().range,
            &[0x4d, 0x8d, 0x9b, 0, 0xf0],
            0xe0,
        ));
    }
    for (row, pattern, change) in changes {
        let sec = a.map().headers.section(row.begin_rva).unwrap();
        let code = a.code_bytes(row.begin_rva, row.end_rva).unwrap();
        let at = code
            .windows(pattern.len())
            .position(|w| w == pattern)
            .unwrap();
        let mut bad = data.clone();
        bad[(sec.file_offset + row.begin_rva - sec.rva) as usize + at + pattern.len() - 1] = change;
        let other = Analyzer::new(&bad).unwrap();
        let compiler = RangeCompiler::new(&other).unwrap();
        for entry in [owner.begin_rva, child.begin_rva] {
            assert!(
                !matches!(compiler.compile(entry), Ok(CompiledRange::Joined(_))),
                "{entry:x} {pattern:?} {change}"
            );
        }
    }
}

#[test]
fn multiple_returning_catches_preserve_handler_order_and_rebind_each_exit() {
    for mode in [7, 8] {
        let bytes = fixture_with_catch(mode);
        let a = Analyzer::new(&bytes).unwrap();
        let target = *a
            .map()
            .exports
            .iter()
            .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
            .unwrap()
            .0;
        let child = a.map().lookup(target).unwrap().range;
        let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
        let (_, _, mut proof) = a
            .relative_eh_with_switches(owner, &mut |_, _, _, _| Ok(()))
            .unwrap();
        let map = proof.fh3.unwrap();
        let sources = map.group_sources().unwrap();
        let second = sources[2];
        assert_eq!(sources.len(), 3);
        assert_eq!(sources[1], child);
        assert_eq!(
            proof.scopes.continuations.len(),
            if mode == 7 { 2 } else { 1 }
        );
        assert!(map.has_returning_catches());
        assert!(map.rethrow_sources().is_none());
        let base = a.map().headers.image_size;
        assert!(map.relocate(base, base + 256).is_err());
        assert!(map.permits_group(owner.begin_rva, base, &proof.scopes));
        proof.scopes.regions[0].handlers[0].continuations[0] += 1;
        assert!(!map.permits_group(owner.begin_rva, base, &proof.scopes));
        let compiler = RangeCompiler::new(&a).unwrap();
        for r in &sources {
            let mut trace = vec![];
            let CompiledRange::Joined(group) = compiler
                .compile_traced(r.begin_rva, |s, e| trace.push((s, format!("{e:#}"))))
                .unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
            else {
                panic!("expected all catches")
            };
            assert_eq!(group.sources, sources);
            let word = |at: u32| {
                let off = (at - group.xdata_rva) as usize;
                u32::from_le_bytes(group.xdata[off..off + 4].try_into().unwrap())
            };
            let info = word(group.runtime[0].unwind_rva + 16);
            let table = word(info + 16);
            assert_eq!(word(info + 12), 2);
            assert_eq!(word(info + 20), if mode == 7 { 12 } else { 14 });
            for i in 1..=2 {
                let dst = group.runtime[i].begin_rva;
                let index = if mode == 7 { i - 1 } else { 2 - i };
                assert_eq!(word(word(table + 20 * index as u32 + 16) + 12), dst);
                assert_eq!(word(group.runtime[i].unwind_rva + 12), info);
                let row = sources[i];
                let pc = map.catch_continuation(row.begin_rva).unwrap();
                let j = if mode == 8 && i == 1 { 2 } else { 0 };
                assert!((sources[j].begin_rva..sources[j].end_rva).contains(&pc));
                let code = group.member(row.begin_rva, row.end_rva).unwrap();
                let load = code.len() - 13;
                let disp = i32::from_le_bytes(code[load + 3..load + 7].try_into().unwrap());
                assert_eq!(
                    (dst + load as u32 + 7).checked_add_signed(disp),
                    Some(group.runtime[j].begin_rva + (pc - sources[j].begin_rva))
                );
            }
        }
        assert!(second.begin_rva >= child.end_rva);
    }
}

#[test]
fn multiple_returning_catches_reject_corrupt_siblings_and_state_maps() {
    for mode in [7, 8] {
        let bytes = fixture_with_catch(mode);
        let a = Analyzer::new(&bytes).unwrap();
        let target = *a
            .map()
            .exports
            .iter()
            .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
            .unwrap()
            .0;
        let child = a.map().lookup(target).unwrap().range;
        let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
        let file = |pc: u32| {
            let s = a.map().headers.section(pc).unwrap();
            (s.file_offset + pc - s.rva) as usize
        };
        let word = |pc: u32| u32::from_le_bytes(bytes[file(pc)..file(pc) + 4].try_into().unwrap());
        let info = word(owner.unwind_rva + 16);
        let ips = word(info + 24);
        let table = word(info + 16);
        let actions = word(info + 8);
        let first = word(table + 16);
        let second = word(table + 36);
        let mut edits = vec![
            (second + 12, word(first + 12)),
            (table + 20, 0),
            (ips + 36, 0),
            (actions + 12, child.begin_rva),
        ];
        if mode == 7 {
            edits.extend([
                (first + 8, 40),
                (first + 8, 38),
                (word(first + 4) + 16, 0x4a2e),
            ]);
        } else {
            // The nested catch may only return to its parent's final LEA.
            edits.extend([
                (target + 3, word(target + 3) - 1),
                (ips + 44, 1),
                (ips + 48, word(ips + 48) - 1),
                (actions + 24, 0),
            ]);
        }
        for (pc, value) in edits {
            let mut bad = bytes.clone();
            bad[file(pc)..file(pc) + 4].copy_from_slice(&value.to_le_bytes());
            let other = Analyzer::new(&bad).unwrap();
            assert!(
                other
                    .relative_eh_with_switches(owner, &mut |_, _, _, _| Ok(()))
                    .is_err(),
                "mode {mode} edit {pc:x}"
            );
            assert!(
                RangeCompiler::new(&other)
                    .unwrap()
                    .compile(child.begin_rva)
                    .is_err()
            );
        }
    }
}

#[test]
fn frame_rethrow_checks_parent_locals_vector_saves_and_throw_path() {
    let bytes = fixture_with_catch(9);
    let a = Analyzer::new(&bytes).unwrap();
    let target = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|s| s == "catch_target"))
        .unwrap()
        .0;
    let child = a.map().lookup(target).unwrap().range;
    let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
    let (_, _, proof) = a
        .relative_eh_with_switches(owner, &mut |_, _, _, _| Ok(()))
        .unwrap();
    let map = proof.fh3.unwrap();
    assert!(proof.scopes.continuations.is_empty());
    assert_eq!(map.rethrow_sources().unwrap(), [owner, child]);
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut trace = vec![];
    let CompiledRange::Joined(g) = compiler
        .compile_traced(child.begin_rva, |s, e| trace.push((s, format!("{e:#}"))))
        .unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
    else {
        panic!("missing rethrow group")
    };
    let source = a.code_bytes(child.begin_rva, child.end_rva).unwrap();
    let moved = g.member(child.begin_rva, child.end_rva).unwrap();
    let n = source.len();
    assert_eq!(&moved[..n - 5], &source[..n - 5]);
    assert_eq!(moved[n - 1], 0xcc);
    let call = |b: &[u8], end: u32| {
        (end - 1)
            .checked_add_signed(i32::from_le_bytes(b[n - 5..n - 1].try_into().unwrap()))
            .unwrap()
    };
    assert_eq!(
        call(source, child.end_rva),
        call(moved, g.runtime[1].end_rva)
    );
    g.funclets[&child.begin_rva].verify().unwrap();
    for (pc, value) in [
        (target - 1, 16),
        (target + 3, 0xf8),
        (target + 3, 0xe0),
        (target + 3, 0x08),
        (child.end_rva - 10, 0x90),
        (child.end_rva - 7, 0xc9),
        (child.end_rva - 5, source[n - 5] ^ 1),
        (child.end_rva - 1, 0xc3),
    ] {
        let section = a.map().headers.section(pc).unwrap();
        let mut bad = bytes.clone();
        let offset = (section.file_offset + pc - section.rva) as usize;
        assert_ne!(bad[offset], value);
        bad[offset] = value;
        let other = Analyzer::new(&bad).unwrap();
        assert!(
            other
                .relative_eh_with_switches(owner, &mut |_, _, _, _| Ok(()))
                .is_err(),
            "accepted {pc:x}"
        );
        assert!(
            RangeCompiler::new(&other)
                .unwrap()
                .compile(child.begin_rva)
                .is_err()
        );
    }
}

#[test]
fn frame_rethrow_keeps_the_dead_jump_local_to_its_trap() {
    let bytes = fixture_with_catch(10);
    let a = Analyzer::new(&bytes).unwrap();
    let target = *a
        .map()
        .exports
        .iter()
        .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
        .unwrap()
        .0;
    let child = a.map().lookup(target).unwrap().range;
    let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for entry in [owner, child] {
        let mut trace = vec![];
        let CompiledRange::Joined(g) = compiler
            .compile_traced(entry.begin_rva, |s, e| trace.push((s, format!("{e:#}"))))
            .unwrap_or_else(|e| panic!("{e:#} {trace:?}"))
        else {
            panic!("missing group")
        };
        assert_eq!(g.sources, [owner, child]);
        assert!(
            g.member(child.begin_rva, child.end_rva)
                .unwrap()
                .ends_with(&[0xeb, 0, 0xcc])
        );
    }
    let section = a.map().headers.section(target).unwrap();
    let mut bad = bytes.clone();
    bad[(child.end_rva - 2 - section.rva + section.file_offset) as usize] = 1;
    let other = Analyzer::new(&bad).unwrap();
    assert!(
        other
            .relative_eh_with_switches(owner, &mut |_, _, _, _| Ok(()))
            .is_err()
    );
}

#[test]
fn frame_rethrow_rejects_external_tables_into_the_source_owner() {
    let bytes = fixture_with_catch(11);
    let a = Analyzer::new(&bytes).unwrap();
    let target = *a
        .map()
        .exports
        .iter()
        .find(|(_, n)| n.iter().any(|s| s == "catch_target"))
        .unwrap()
        .0;
    let child = a.map().lookup(target).unwrap().range;
    let owner = a.fh3_catch_candidate(child.begin_rva).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for row in [owner, child] {
        let mut seen = vec![];
        let out = compiler.compile_traced(row.begin_rva, |s, e| seen.push((s, format!("{e:#}"))));
        assert!(out.is_err());
        assert!(
            seen.iter()
                .any(|(_, why)| why.contains("unverified FH3 dispatch")),
            "{seen:?}"
        );
    }
}
