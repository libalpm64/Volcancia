use super::*;
use volcanica::codegen::framed::{compile_with_boundaries, compile_with_tails};

const SUPPORT: &str = r#"
.text
.globl split_cold
.seh_proc split_cold
split_cold:
.seh_stackalloc 40
.seh_savereg rbx,32
.seh_endprologue
lea 9(%rcx),%rax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.data
.globl cell
cell: .quad local_sum
.text
.globl local_sum
.seh_proc local_sum
local_sum:
.seh_endprologue
lea 7(%rcx),%rax
ret
.seh_endproc
"#;
const FRAME: &str = "sub $40,%rsp\n.seh_stackalloc 40";
const RESUME: &str = ".globl resume\nresume:\nadd $40,%rsp\nret\n";

#[test]
fn fixed_stack_evidence_and_live_xmm_trap_frame() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = SUPPORT.to_string();
    asm.push_str(".section .rdata,\"dr\"\n.balign 4\nindex_table: .long 0,8,-8,16\n.data\n.balign 4\nmutable_index: .long 8\n.text\n");
    asm.push_str(".globl fill_slot\n.seh_proc fill_slot\nfill_slot:\n.seh_endprologue\nmovq %rdx,(%rcx)\nret\n.seh_endproc\n");
    let restore = "movaps 48(%rsp),%xmm6";
    asm.push_str(
        r#"
.text
.globl transfer_pair
transfer_pair:
mov %rcx,%rax
mov (%rdx),%rcx
mov %rcx,(%rax)
movq $0,(%rdx)
ret
.globl return_field
.seh_proc return_field
return_field:
.seh_endprologue
test %edx,%edx
jz 8f
lea -8(%rcx),%rax
ret
8: mov %rcx,%rax
sub $8,%rax
ret
.seh_endproc
.globl return_conflict
.seh_proc return_conflict
return_conflict:
.seh_endprologue
test %edx,%edx
jz 8f
lea -8(%rcx),%rax
ret
8: mov %rcx,%rax
ret
.seh_endproc
.globl nested_atomic
.seh_proc nested_atomic
nested_atomic:
.seh_endprologue
lock incl (%rdx)
movq $1,-8(%rcx)
ret
.seh_endproc
"#,
    );
    for (name, exit, access) in [
        (
            "mixed_result",
            restore,
            "lock incl (%r8)\nlea 40(%rsp),%rcx\ncall return_field\nmovq $1,(%rax)",
        ),
        (
            "mixed_conflict",
            restore,
            "lock incl (%r8)\nlea 40(%rsp),%rcx\ncall return_conflict\nmovq $1,(%rax)",
        ),
        (
            "mixed_origin",
            restore,
            "lock incl (%r8)\nlea 40(%rsp),%rcx\nmov %rcx,40(%rsp)\nmov 40(%rsp),%rax\nmov $8,%edx\nsub %rdx,%rax\nmovq $1,(%rax)",
        ),
        (
            "mixed_nested",
            restore,
            "lock incl (%r8)\nlea 40(%rsp),%rcx\ncall nested_atomic",
        ),
        (
            "mixed_leaf",
            restore,
            "lea 32(%rsp),%rcx\nlea 40(%rsp),%rdx\nmov %rcx,40(%rsp)\nlock incl (%r8)\ncall transfer_pair",
        ),
        (
            "mixed_induction",
            restore,
            "xor %r10d,%r10d\n3: mov %cl,32(%rsp,%r10)\ninc %r10\ncmp $16,%r10\njne 3b",
        ),
        (
            "mixed_wrap",
            restore,
            "xor %r10d,%r10d\n3: mov %cl,32(%rsp,%r10)\nadd $2,%r10\ncmp $15,%r10\njne 3b",
        ),
        (
            "mixed_induction_over",
            restore,
            "xor %r10d,%r10d\n3: mov %cl,32(%rsp,%r10)\ninc %r10\ncmp $17,%r10\njne 3b",
        ),
        (
            "mixed_written",
            restore,
            "lea 32(%rsp),%rcx\ncall fill_slot",
        ),
        (
            "mixed_table",
            restore,
            "lea index_table(%rip),%rax\nmov %rax,40(%rsp)\nmov 40(%rsp),%rax\nmovslq 4(%rax),%rax\nmov %rcx,32(%rsp,%rax)",
        ),
        (
            "mixed_table_negative",
            restore,
            "lea index_table(%rip),%rax\nmovslq 8(%rax),%rax\nmov %rcx,32(%rsp,%rax)",
        ),
        (
            "mixed_table_over",
            restore,
            "lea index_table(%rip),%rax\nmovslq 12(%rax),%rax\nmov %rcx,32(%rsp,%rax)",
        ),
        (
            "mixed_table_mutable",
            restore,
            "movslq mutable_index(%rip),%rax\nmov %rcx,32(%rsp,%rax)",
        ),
        (
            "mixed_table_overlap",
            restore,
            "lea index_table(%rip),%rax\nmov %rax,40(%rsp)\nmovb %cl,43(%rsp)\nmov 40(%rsp),%rax\nmovslq 4(%rax),%rax\nmov %rcx,32(%rsp,%rax)",
        ),
        ("mixed_home", restore, "movq 80(%rsp),%rcx"),
        ("mixed_rip", restore, "lock incl cell(%rip)"),
        (
            "mixed_loop",
            restore,
            "2: movq 32(%rsp),%rax\nlock incl (%rcx)\njnz 2b\nmovq %rax,32(%rsp)",
        ),
        (
            "mixed_image_alias",
            restore,
            "lea cell(%rip),%r10\nmov %r10,%r11\nlock incq (%r11)",
        ),
        (
            "mixed_reload",
            restore,
            "lea 40(%rsp),%r10\nmov %r10,40(%rsp)\nmov 40(%rsp),%r11\nlock incq (%r11)",
        ),
        (
            "mixed_reload_partial",
            restore,
            "lea 40(%rsp),%r10\nmov %r10,40(%rsp)\nmovb $0,43(%rsp)\nmov 40(%rsp),%r11\nlock incq (%r11)",
        ),
        (
            "mixed_private_alias",
            restore,
            "lea 40(%rsp),%r10\nlock incq (%r10)",
        ),
        (
            "mixed_alias_overlap",
            restore,
            "lea 36(%rsp),%r10\nlock incq (%r10)",
        ),
        (
            "mixed_clobber",
            restore,
            "lea cell(%rip),%r10\nmov %cx,%r10w\nlock incq (%r10)",
        ),
        (
            "mixed_index",
            restore,
            "and $1,%edx\nmov %rcx,32(%rsp,%rdx,8)",
        ),
        (
            "mixed_over",
            restore,
            "and $3,%edx\nmov %rcx,32(%rsp,%rdx,8)",
        ),
        (
            "mixed_join_index",
            restore,
            "lea index_table(%rip),%rax\nmov %rax,40(%rsp)\ntest %edx,%edx\njz 3f\nnop\n3: mov 40(%rsp),%rax\nmovslq 4(%rax),%rax\nmov %rcx,32(%rsp,%rax)",
        ),
        (
            "mixed_join_partial",
            restore,
            "lea index_table(%rip),%rax\nmov %rax,40(%rsp)\ntest %edx,%edx\njz 3f\nmovb %cl,43(%rsp)\n3: mov 40(%rsp),%rax\nmovslq 4(%rax),%rax\nmov %rcx,32(%rsp,%rax)",
        ),
        (
            "mixed_atomic_replace",
            restore,
            "test %edx,%edx\njz 3f\nlock incl (%rcx)\nmovl %edx,32(%rsp)\nmovl %eax,36(%rsp)\n3: nop",
        ),
        (
            "mixed_atomic_alias_replace",
            restore,
            "test %edx,%edx\njz 3f\nlock incl (%rcx)\nlea 32(%rsp),%r10\nmovq %rdx,(%r10)\n3: nop",
        ),
        (
            "mixed_atomic_alias_hole",
            restore,
            "test %edx,%edx\njz 3f\nlock incl (%rcx)\nlea 32(%rsp),%r10\nmovl %edx,(%r10)\n3: nop",
        ),
        (
            "mixed_atomic_hole",
            restore,
            "test %edx,%edx\njz 3f\nlock incl (%rcx)\nmovl %edx,32(%rsp)\nmovw %ax,36(%rsp)\n3: nop",
        ),
        ("mixed_locked", restore, "lock incq (%rcx)"),
        ("mixed_ok", restore, "movq %rcx,32(%rsp)"),
        ("mixed_bad", "nop", "movq %rcx,32(%rsp)"),
        ("mixed_partial", restore, "movb %cl,32(%rsp)"),
        ("mixed_argument", restore, "movq 112(%rsp),%rcx"),
    ] {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $72,%rsp
.seh_stackalloc 72
movaps %xmm6,48(%rsp)
.seh_savexmm %xmm6,48
.seh_endprologue
pxor %xmm6,%xmm6
test %ecx,%ecx
jz 1f
{exit}
add $72,%rsp
ret
1:
{access}
movq 32(%rsp),%rcx
movq 32(%rsp),%rdx
call local_sum
int3
.seh_endproc"#
        )
        .unwrap();
    }
    for (name, restore) in [("ud1_good", restore), ("ud1_bad", "nop")] {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $72,%rsp
.seh_stackalloc 72
movaps %xmm6,48(%rsp)
.seh_savexmm %xmm6,48
.seh_endprologue
pxor %xmm6,%xmm6
test %ecx,%ecx
jz 1f
{restore}
add $72,%rsp
ret
1:
call local_sum
.byte 0x67,15,185,64,1
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("mixed.s"), asm).unwrap();
    let bytes = assembly_image(dir, "mixed");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, count) in [
        ("mixed_leaf", 0),
        ("mixed_result", 0),
        ("mixed_origin", 0),
        ("mixed_nested", 0),
        ("mixed_induction", 2),
        ("mixed_join_index", 2),
        ("mixed_atomic_replace", 2),
        ("mixed_atomic_alias_replace", 2),
        ("mixed_ok", 0),
        ("mixed_partial", 2),
        ("mixed_written", 0),
        ("mixed_rip", 2),
        ("mixed_image_alias", 2),
        ("mixed_private_alias", 2),
        ("mixed_reload", 2),
        ("mixed_index", 2),
        ("mixed_table", 2),
        ("ud1_good", 0),
    ] {
        let pc = entry(&a, name);
        let CompiledRange::Fixed(b) = compiler.compile(pc).unwrap() else {
            panic!("expected fixed SSA")
        };
        if name == "mixed_rip" {
            assert!(b.fragment.bytes.windows(3).any(|w| w == [0xf0, 0xff, 0x05]));
        }
        if name == "ud1_good" {
            assert!(b.fragment.bytes.ends_with(&[0x67, 15, 185, 64, 1]));
        }
        assert_eq!(b.paired_reads.len(), count);
        assert_eq!(
            !b.stack_writes.is_empty(),
            matches!(
                name,
                "mixed_written" | "mixed_leaf" | "mixed_result" | "mixed_origin" | "mixed_nested" | "mixed_atomic_alias_replace"
            )
        );
        for op in &b.paired_reads {
            assert_eq!((op.entry_offset, op.bytes), (-40, 8));
            let offset = (op.source_rva - pc) as usize;
            assert_eq!(&b.fragment.bytes[offset + 3..offset + 5], &[0x24, 32]);
        }
    }
    for (name, expected) in [
        ("mixed_bad", "missing XMM restore"),
        ("mixed_argument", "public entry"),
        ("mixed_home", "uninitialized caller home slot"),
        ("mixed_join_partial", "unverified indexed frame"),
        ("mixed_atomic_hole", "atomic fixed memory trace"),
        ("mixed_atomic_alias_hole", "atomic fixed memory trace"),
        ("mixed_locked", "atomic fixed memory trace"),
        ("mixed_conflict", "atomic fixed memory trace"),
        ("mixed_alias_overlap", "atomic fixed memory trace"),
        ("mixed_clobber", "atomic fixed memory trace"),
        ("mixed_reload_partial", "atomic fixed memory trace"),
        ("mixed_wrap", "unverified indexed frame"),
        ("mixed_induction_over", "unverified indexed frame"),
        ("mixed_over", "unverified indexed frame"),
        ("mixed_table_negative", "unverified indexed frame"),
        ("mixed_table_over", "unverified indexed frame"),
        ("mixed_table_mutable", "unverified indexed frame"),
        ("mixed_table_overlap", "unverified indexed frame"),
        ("mixed_loop", "atomic fixed memory trace"),
        ("ud1_bad", "missing XMM restore"),
    ] {
        let mut reasons = vec![];
        assert!(
            compiler
                .compile_traced(entry(&a, name), |_, e| reasons.push(format!("{e:#}")))
                .is_err(),
            "{name} {reasons:?}"
        );
        assert!(reasons.iter().any(|r| r.contains(expected)), "{reasons:?}");
    }
}

#[test]
fn direct_stub_needs_independent_corroboration() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("forward.s"),
        r#"
.text
.macro caller name
.globl \name
.seh_proc \name
\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call stub
add $40,%rsp
ret
.seh_endproc
.endm
caller first_owner
caller second_owner
.balign 16,0xcc
.byte 0xcc
stub:
.byte 0xe9
.long leaf - . - 4
.balign 16,0xcc
.byte 0xcc,0xcc,0xcc,0xcc
leaf:
mov %rcx,%rax
int3
ret
"#,
    )
    .unwrap();
    let bytes = assembly_image(dir.path(), "forward");
    let a = Analyzer::new(&bytes).unwrap();
    let first = entry(&a, "first_owner");
    let second = entry(&a, "second_owner");
    let (evidence, fragment) = match RangeCompiler::new(&a).unwrap().compile(first).unwrap() {
        CompiledRange::Fixed(body) => (body.landing_evidence, body.fragment),
        CompiledRange::Regions(body) => (body.landing_evidence, body.fragment),
        _ => panic!(
            "expected fixed call, {:?}",
            a.at(first).unwrap().edges().collect::<Vec<_>>()
        ),
    };
    let proof = &evidence[&(first + 4)];
    assert_eq!(proof.corroborating_edge, Some((second, second + 4)));
    assert_eq!(
        proof.forwarding_end,
        Some(a.forwarding_end(proof.target).unwrap())
    );
    assert!(
        fragment
            .references
            .iter()
            .any(|r| r.target_rva == proof.target)
    );
    let section = a.map().headers.section(second).unwrap();
    let pos = (section.file_offset + second - section.rva + 5) as usize;
    let mut single = bytes.clone();
    single[pos..pos + 4].copy_from_slice(&((first as i32) - (second as i32 + 9)).to_le_bytes());
    let other = Analyzer::new(&single).unwrap();
    assert!(RangeCompiler::new(&other).unwrap().compile(first).is_err());
}

#[test]
fn fixed_call_breakpoint_retains_return_pc_and_trap() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = SUPPORT.to_string();
    for (name, body) in [
        (
            "interior_stop",
            "test %ecx,%ecx\njz 1f\ninc %eax\nint3\n1: add $40,%rsp\nret",
        ),
        (
            "gap_stop",
            "test %ecx,%ecx\njz 1f\nint3\ninc %eax\n1: add $40,%rsp\nret",
        ),
        (
            "invalid_stop",
            "test %ecx,%ecx\njz 1f\nint3\nsub $8,%rsp\n1: add $40,%rsp\nret",
        ),
        ("checked_stop", "call local_sum\nint3"),
        (
            "shared_stop",
            "test %ecx,%ecx\nje 1f\ncall local_sum\n1: int3",
        ),
        ("indirect_stop", "call *%rax\nint3"),
        ("later_stop", "call local_sum\nnop\nint3"),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{FRAME}\n.seh_endprologue\n{body}\n.seh_endproc").unwrap();
    }
    asm.push_str(
        r#"
.globl working_base
.seh_proc working_base
working_base:
push %rbp
.seh_pushreg %rbp
lea -64(%rsp),%rbp
sub $96,%rsp
.seh_stackalloc 96
.seh_endprologue
mov %rcx,(%rbp)
mov (%rbp),%rax
add $96,%rsp
pop %rbp
ret
.seh_endproc
"#,
    );
    fs::write(dir.join("stops.s"), asm).unwrap();
    let bytes = assembly_image(dir, "stops");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let working = entry(&a, "working_base");
    let CompiledRange::Fixed(body) = compiler.compile(working).unwrap() else {
        panic!("expected fixed working base")
    };
    assert_eq!(body.frame.frame_pointer, Some(-72));
    assert_eq!(body.frame.frame_offset, 0);
    assert!(
        a.map()
            .lookup(working)
            .unwrap()
            .unwind
            .as_ref()
            .unwrap()
            .frame_register
            .is_none()
    );
    for name in ["interior_stop", "gap_stop"] {
        let addr = entry(&a, name);
        let mut trace = vec![];
        let result = compiler
            .compile_traced(addr, |_, e| trace.push(e.to_string()))
            .unwrap_or_else(|e| panic!("{name} {trace:?} {e}"));
        let code = match result {
            CompiledRange::Fixed(body) => body.fragment.bytes,
            CompiledRange::Regions(body) => body.fragment.bytes,
            _ => panic!("expected fixed slots"),
        };
        let g = a.at(addr).unwrap();
        assert_eq!(code, a.code_bytes(addr, g.range.end_rva).unwrap());
    }
    assert!(compiler.compile(entry(&a, "invalid_stop")).is_err());
    let pc = entry(&a, "checked_stop");
    let g = a.at(pc).unwrap();
    let trap = g.range.end_rva - 1;
    let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
        panic!("expected fixed SSA")
    };
    assert!(
        matches!(&body.ssa.blocks[&trap].exit,ir::Exit::Finding{site}
        if site.finding.site_rva==trap && site.finding.mnemonic=="int3")
    );
    assert_eq!(body.fragment.bytes.len(), (trap - pc + 1) as usize);
    assert_eq!(body.fragment.bytes.last(), Some(&0xcc));
    let call = g.call_ending_at(trap).unwrap();
    let pos = (call.from_rva - pc) as usize;
    let out = volcanica::x64::decode_typed(
        &body.fragment.bytes[pos..],
        body.fragment.begin_rva + pos as u32,
    )
    .unwrap();
    assert_eq!(out.direct_target(), call.target_rva);
    assert_eq!(pos + usize::from(out.len), (trap - pc) as usize);
    for name in ["shared_stop", "indirect_stop", "later_stop"] {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
}

#[test]
fn callee_reads_need_all_private_bytes_before_call() {
    use volcanica::codegen::framed::RangeCompiler;
    let temp = tempfile::tempdir().unwrap();
    let mut asm = String::from(
        r#".text
.seh_proc reader
reader:
.seh_endprologue
cmpq $7,(%rcx)
mov (%rcx),%rax
ret
.seh_endproc
.seh_proc all_writer
all_writer:
.seh_endprologue
test %edx,%edx
jz 1f
movq $7,(%rcx)
ret
1: movl $7,(%rcx)
movl $0,4(%rcx)
ret
.seh_endproc
.seh_proc maybe_writer
maybe_writer:
.seh_endprologue
test %edx,%edx
jz 1f
movq $7,(%rcx)
1: ret
.seh_endproc
.seh_proc half_writer
half_writer:
.seh_endprologue
movl $7,(%rcx)
ret
.seh_endproc
.seh_proc outer_writer
outer_writer:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call all_writer
add $40,%rsp
ret
.seh_endproc
.seh_proc split_reader
split_reader:
.seh_endprologue
movq $1,(%rcx)
test %edx,%edx
jz reader
.seh_endproc
.seh_proc next_reader
next_reader:
.seh_endprologue
mov (%rcx),%rax
ret
.seh_endproc
.seh_proc island_write
island_write:
.seh_endprologue
test %edx,%edx
jz 1f
int3
movq $1,(%rcx)
jmp 1f
1: xor %eax,%eax
ret
.seh_endproc
.seh_proc island_read
island_read:
.seh_endprologue
test %edx,%edx
jz 1f
int3
mov (%rcx),%rax
jmp 1f
1: xor %eax,%eax
ret
.seh_endproc
.seh_proc resumed_reader
resumed_reader:
.seh_endprologue
test %edx,%edx
jz 1f
int3
1: mov (%rcx),%rax
ret
.seh_endproc
.seh_proc resumed_kill
resumed_kill:
.seh_endprologue
test %edx,%edx
jz 1f
int3
1: xor %ecx,%ecx
xor %eax,%eax
ret
.seh_endproc
.macro slot_chain name, overlap, width
.seh_proc pass_\name
pass_\name:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
mov %rcx,40(%rsp)
.if \overlap
movl $0,44(%rsp)
.endif
xor %ecx,%ecx
call load_\name
add $56,%rsp
ret
.seh_endproc
.seh_proc load_\name
load_\name:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.if \width
mov 88(%rsp),%rdx
.else
mov 88(%rsp),%edx
.endif
mov (%rdx),%rax
add $40,%rsp
ret
.seh_endproc
.endm
slot_chain exact,0,1
slot_chain overwrite,1,1
slot_chain truncated,0,0
.macro home_reader name, overwrite
.seh_proc \name
\name:
mov %rcx,8(%rsp)
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
xor %ecx,%ecx
.if \overwrite
movl $0,52(%rsp)
.endif
mov 48(%rsp),%rdx
mov (%rdx),%rax
add $40,%rsp
ret
.seh_endproc
.endm
home_reader homed,0
home_reader corrupted,1
.seh_proc frame_home
frame_home:
mov %rcx,8(%rsp)
push %rbp
.seh_pushreg %rbp
sub $32,%rsp
.seh_stackalloc 32
lea 32(%rsp),%rbp
.seh_setframe %rbp,32
.seh_endprologue
xor %ecx,%ecx
mov 16(%rbp),%rdx
mov (%rdx),%rax
add $32,%rsp
pop %rbp
ret
.seh_endproc
.seh_proc repeat_home
repeat_home:
mov %rcx,8(%rsp)
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
xor %ecx,%ecx
mov 48(%rsp),%rdx
mov (%rdx),%rax
mov 48(%rsp),%rcx
mov (%rcx),%rax
add $40,%rsp
ret
.seh_endproc
.seh_proc witnessed_read
witnessed_read:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
mov (%rbx),%rcx
mov (%rcx),%rax
call *8(%rax)
mov (%rbx),%rax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.seh_proc field_reader
field_reader:
.seh_endprologue
mov 8(%rcx),%rdx
mov (%rdx),%rax
ret
.seh_endproc
.seh_proc field_writer
field_writer:
.seh_endprologue
movl $0,12(%rcx)
ret
.seh_endproc
.seh_proc field_forward
field_forward:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call field_reader
add $40,%rsp
ret
.seh_endproc
.seh_proc field_escape
field_escape:
.seh_endprologue
mov 8(%rcx),%rdx
mov %rdx,(%r8)
ret
.seh_endproc
.seh_proc stack_field
stack_field:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rdx
mov (%rdx),%rax
add $40,%rsp
ret
.seh_endproc
.seh_proc field_partial
field_partial:
.seh_endprologue
mov 12(%rcx),%edx
ret
.seh_endproc
.seh_proc field_repeat
field_repeat:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rdx
mov (%rdx),%rax
mov 80(%rsp),%rcx
mov (%rcx),%rax
add $40,%rsp
ret
.seh_endproc
.macro phi_reader name, both, overwrite
.seh_proc \name
\name:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
test %edx,%edx
jz 1f
mov (%rbx),%rcx
jmp 2f
1:
.if \both
cmpq $0,(%rbx)
.else
nop
.endif
2:
.if \overwrite
movl $1,4(%rbx)
.endif
xor %ecx,%ecx
call *%rax
mov (%rbx),%rax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.endm
phi_reader all_arms,1,0
phi_reader one_arm,0,0
phi_reader split_def,1,1
.seh_proc send_pair
send_pair:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
mov %rcx,32(%rsp)
lea 4(%rcx),%rdx
mov %rdx,40(%rsp)
xor %ecx,%ecx
xor %edx,%edx
call receive_pair
add $56,%rsp
ret
.seh_endproc
.seh_proc receive_pair
receive_pair:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rcx
mov 88(%rsp),%rdx
mov (%rcx),%eax
add (%rdx),%eax
add $40,%rsp
ret
.seh_endproc
.seh_proc object_write
object_write:
.seh_endprologue
movq $1,(%rcx)
ret
.seh_endproc
.seh_proc object_capture
object_capture:
.seh_endprologue
mov %rcx,(%rdx)
ret
.seh_endproc
.seh_proc object_return
object_return:
.seh_endprologue
mov %rcx,%rax
ret
.seh_endproc
.seh_proc object_forward
object_forward:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea 8(%rcx),%rcx
call object_write
add $40,%rsp
ret
.seh_endproc
.macro borrowed name, displacement, target
.seh_proc \name
\name:
mov %rcx,8(%rsp)
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
lea \displacement(%rsp),%rcx
call \target
mov 64(%rsp),%rdx
mov (%rdx),%rax
add $56,%rsp
ret
.seh_endproc
.endm
borrowed borrow_direct,32,object_write
borrowed borrow_nested,32,object_forward
borrowed borrow_overlap,60,object_write
borrowed borrow_shift,56,object_forward
borrowed borrow_escape,32,object_capture
borrowed borrow_return,32,object_return
.macro conditional_writer name, second
.seh_proc \name
\name:
.seh_endprologue
test %edx,%edx
jz 1f
movq $7,(%rcx)
ret
1:
movl $1,\second(%rcx)
ret
.seh_endproc
.endm
conditional_writer object_branches,8
conditional_writer object_bad_branch,30
.seh_proc object_loop
object_loop:
.seh_endprologue
1: movq $1,(%rcx)
dec %edx
jnz 1b
ret
.seh_endproc
.seh_proc object_loop_clobber
object_loop_clobber:
.seh_endprologue
1: movq $1,32(%rcx)
test %edx,%edx
jnz 1b
ret
.seh_endproc
.seh_proc object_branch_escape
object_branch_escape:
.seh_endprologue
test %edx,%edx
jz 1f
mov %rcx,(%r8)
1: ret
.seh_endproc

.seh_proc reads_only
reads_only:
.seh_endprologue
test %rdx,%rdx
jz 1f
mov (%rdx),%eax
1: ret
.seh_endproc
.seh_proc writes_on_one_path
writes_on_one_path:
.seh_endprologue
test %rdx,%rdx
jz 1f
mov %eax,(%rdx)
1: ret
.seh_endproc
.seh_proc opaque_saved
opaque_saved:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
mov %rdi,24(%rsp)
.seh_savereg %rdi,24
.seh_endprologue
mov %rcx,%rbx
mov $0,%ecx
call *%rax
cmpq $0,(%rbx)
mov 24(%rsp),%rdi
add $32,%rsp
pop %rbx
ret
.seh_endproc
.macro opaque_frame name, allocation, target, clear
.seh_proc \name
\name:
push %rbx
.seh_pushreg %rbx
sub $\allocation,%rsp
.seh_stackalloc \allocation
.seh_endprologue
mov %rcx,%rbx
.if \clear
mov $0,%ecx
.endif
call *\target
cmpq $0,(%rbx)
add $\allocation,%rsp
pop %rbx
ret
.seh_endproc
.endm
opaque_frame opaque_register,32,%rax,1
opaque_frame opaque_memory,32,8(%rax),1
opaque_frame opaque_bad_alignment,40,%rax,1
opaque_frame opaque_no_shadow,16,%rax,1
opaque_frame opaque_argument,32,%rax,0
opaque_frame opaque_target,32,(%rbx),1
.seh_proc pair_framed
pair_framed:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
test %edx,%edx
jz 1f
cmpw $0,2(%rbx)
jmp 2f
1: cmpb $0,1(%rbx)
2: add $32,%rsp
pop %rbx
ret
.seh_endproc
.seh_proc pair_pc_shift
pair_pc_shift:
push %rbx
.seh_pushreg %rbx
.seh_endprologue
cmpq $0,(%rcx)
mov 8(%rsp),%rax
pop %rbx
ret
.seh_endproc
.seh_proc pair_cmp
pair_cmp:
.seh_endprologue
cmpq $0,(%rcx)
ret
.seh_endproc
.seh_proc pair_scalar
pair_scalar:
.seh_endprologue
mov (%rcx),%eax
test %eax,%eax
mov $0,%eax
ret
.seh_endproc
.seh_proc guarded_reload
guarded_reload:
.seh_endprologue
cmpq $0,(%rcx)
je 1f
mov (%rcx),%rcx
mov (%rcx),%eax
ret
1:
xor %eax,%eax
ret
.seh_endproc
.seh_proc pair_pointer
pair_pointer:
.seh_endprologue
mov (%rcx),%rax
mov (%rax),%eax
ret
.seh_endproc
.seh_proc pair_pc
pair_pc:
.seh_endprologue
cmpq $0,(%rcx)
mov (%rsp),%rax
ret
.seh_endproc
borrowed borrow_branches,32,object_branches
borrowed borrow_bad_branch,32,object_bad_branch
borrowed borrow_loop,32,object_loop
borrowed borrow_loop_clobber,32,object_loop_clobber
borrowed borrow_branch_escape,32,object_branch_escape
.seh_proc tagged_reader
tagged_reader:
.seh_endprologue
movzbl 8(%rcx),%edx
cmpb $1,%dl
ja need_payload
xor %eax,%eax
ret
need_payload:
mov (%rcx),%rax
ret
.seh_endproc
.seh_proc nested_tag
nested_tag:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call tagged_reader
add $40,%rsp
ret
.seh_endproc
.seh_proc consumes_argument
consumes_argument:
.seh_endprologue
mov 40(%rsp),%rax
ret
.seh_endproc
.seh_proc unrelated
unrelated:
.seh_endprologue
xor %eax,%eax
ret
.seh_endproc
.macro nested_reader name, operand
.seh_proc \name
\name:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
xor %ecx,%ecx
call *\operand
movq $1,(%rbx)
add $32,%rsp
pop %rbx
ret
.seh_endproc
.endm
nested_reader independent_target,%rax
nested_reader tracked_target,%rbx
nested_reader tracked_address,(%rbx)
.seh_proc checked_nested_reader
checked_nested_reader:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
movq $7,(%rbx)
xor %ecx,%ecx
call unrelated
mov (%rbx),%rax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.seh_proc short_nested_reader
short_nested_reader:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
movl $7,(%rbx)
xor %ecx,%ecx
call unrelated
mov (%rbx),%rax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.seh_proc opaque_nested_reader
opaque_nested_reader:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
movq $7,(%rbx)
xor %ecx,%ecx
call *%rax
mov (%rbx),%rax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.seh_proc nested_read
nested_read:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
xor %ecx,%ecx
call *%rax
mov (%rbx),%rax
add $32,%rsp
pop %rbx
ret
.seh_endproc
.seh_proc partial_reader
partial_reader:
.seh_endprologue
test %edx,%edx
jz reader
movq $1,(%rcx)
jmp reader
.seh_endproc
"#,
    );
    let cases = [
        ("whole", "movq $7,32(%rsp)", 32, true),
        ("post_both", "lea 32(%rsp),%rcx\ncall all_writer", 32, true),
        (
            "post_missing",
            "lea 32(%rsp),%rcx\ncall maybe_writer",
            32,
            false,
        ),
        (
            "post_half",
            "lea 32(%rsp),%rcx\ncall half_writer",
            32,
            false,
        ),
        (
            "post_shift",
            "lea 32(%rsp),%rcx\ncall all_writer",
            33,
            false,
        ),
        (
            "post_barrier",
            "lea 32(%rsp),%rcx\ncall all_writer\ncall unrelated",
            32,
            false,
        ),
        (
            "post_nested",
            "lea 32(%rsp),%rcx\ncall outer_writer",
            32,
            true,
        ),
        (
            "both",
            "test %edx,%edx\njz 1f\nmovq $7,32(%rsp)\njmp 2f\n1: movq $8,32(%rsp)\n2: nop",
            32,
            true,
        ),
        (
            "mixed",
            "test %edx,%edx\njz 1f\nmovq $7,32(%rsp)\njmp 2f\n1: movl $8,32(%rsp)\n2: nop",
            32,
            false,
        ),
        ("pieces", "movl $7,32(%rsp)\nmovl $0,36(%rsp)", 32, true),
        ("partial", "movl $7,32(%rsp)", 32, false),
        ("shifted", "movq $7,32(%rsp)", 33, false),
        ("shadow", "movq $7,24(%rsp)", 24, false),
        (
            "conditional",
            "test %edx,%edx\njz 1f\nmovq $7,32(%rsp)\n1: nop",
            32,
            false,
        ),
        ("saved", "", 64, false),
        ("incoming_home", "movq $7,72(%rsp)", 72, true),
        ("incoming_half", "movl $7,72(%rsp)", 72, false),
        ("incoming_empty", "", 72, false),
        ("incoming_edge", "movq $7,88(%rsp)", 89, false),
    ];
    let cases = cases
        .into_iter()
        .map(|(name, store, offset, ok)| (name, store, offset, ok, "reader"))
        .chain([
            (
                "post_trap_read",
                "movq $7,32(%rsp)",
                32,
                false,
                "resumed_reader",
            ),
            ("island_store", "", 32, true, "island_write"),
            ("island_stale", "movq $7,32(%rsp)", 32, false, "island_read"),
            ("post_trap_kill", "", 32, true, "resumed_kill"),
            ("split_full", "", 32, true, "split_reader"),
            ("split_missing", "", 32, false, "partial_reader"),
            (
                "kept_home",
                "movq $7,72(%rsp)\nxor %r11d,%r11d\ncall unrelated",
                72,
                true,
                "reader",
            ),
            (
                "partial_home",
                "movl $7,72(%rsp)\nxor %r11d,%r11d\ncall unrelated",
                72,
                false,
                "reader",
            ),
            (
                "exposed_home",
                "movq $7,72(%rsp)\nlea 72(%rsp),%rcx\nxor %r11d,%r11d\ncall unrelated",
                72,
                false,
                "reader",
            ),
            (
                "kept_aligned_object",
                "movups %xmm0,32(%rsp)\nxor %r11d,%r11d\ncall unrelated",
                32,
                true,
                "reader",
            ),
            (
                "overlapping_argument",
                "movups %xmm0,32(%rsp)\nxor %r11d,%r11d\ncall consumes_argument",
                32,
                false,
                "reader",
            ),
            (
                "killed_local",
                "movq $7,32(%rsp)\nxor %r11d,%r11d\ncall unrelated",
                32,
                false,
                "reader",
            ),
            ("home_exact", "movq $7,32(%rsp)", 32, true, "homed"),
            ("home_missing", "movl $7,32(%rsp)", 32, false, "homed"),
            ("home_overlap", "movq $7,32(%rsp)", 32, false, "corrupted"),
            ("via_frame", "movq $7,32(%rsp)", 32, true, "frame_home"),
            ("via_frame_short", "movl $7,32(%rsp)", 32, false, "frame_home"),
            ("repeat_exact", "movq $7,32(%rsp)", 32, true, "repeat_home"),
            ("repeat_missing", "", 32, false, "repeat_home"),
            (
                "witnessed",
                "movq $7,32(%rsp)",
                32,
                true,
                "witnessed_read",
            ),
            (
                "incomplete_witness",
                "movl $7,32(%rsp)",
                32,
                false,
                "witnessed_read",
            ),
            (
                "field_exact",
                "movq $7,32(%rsp)\nlea 32(%rsp),%rax\nmov %rax,40(%rsp)\nxor %eax,%eax\nxor %r11d,%r11d",
                32,
                true,
                "field_reader",
            ),
            (
                "field_nested",
                "movq $7,32(%rsp)\nlea 32(%rsp),%rax\nmov %rax,40(%rsp)\nxor %eax,%eax\nxor %r11d,%r11d",
                32,
                true,
                "field_forward",
            ),
            (
                "field_short",
                "movl $7,32(%rsp)\nlea 32(%rsp),%rax\nmov %rax,40(%rsp)\nxor %eax,%eax\nxor %r11d,%r11d",
                32,
                false,
                "field_reader",
            ),
            (
                "field_overwrite",
                "movq $7,32(%rsp)\nlea 32(%rsp),%rax\nmov %rax,40(%rsp)\nxor %eax,%eax\nxor %r11d,%r11d",
                32,
                false,
                "field_writer",
            ),
            (
                "field_publish",
                "movq $7,32(%rsp)\nlea 32(%rsp),%rax\nmov %rax,40(%rsp)\nxor %eax,%eax\nxor %r11d,%r11d",
                32,
                false,
                "field_escape",
            ),
            (
                "field_stack",
                "movq $7,40(%rsp)\nlea 40(%rsp),%rax\nmov %rax,32(%rsp)",
                40,
                true,
                "stack_field",
            ),
            (
                "field_stack_short",
                "movl $7,40(%rsp)\nlea 40(%rsp),%rax\nmov %rax,32(%rsp)",
                40,
                false,
                "stack_field",
            ),
            (
                "field_repeated_arg",
                "movq $7,40(%rsp)\nlea 40(%rsp),%rax\nmov %rax,32(%rsp)",
                40,
                true,
                "field_repeat",
            ),
            (
                "field_truncated",
                "movq $7,32(%rsp)\nlea 32(%rsp),%rax\nmov %rax,40(%rsp)\nxor %eax,%eax\nxor %r11d,%r11d",
                32,
                false,
                "field_partial",
            ),
            ("graph_0", "movq $7,32(%rsp)", 32, true, "all_arms"),
            ("graph_1", "movq $7,32(%rsp)", 32, false, "one_arm"),
            ("graph_2", "movq $7,32(%rsp)", 32, false, "split_def"),
            ("pair_complete", "movq $7,32(%rsp)", 32, true, "send_pair"),
            ("pair_partial", "movl $7,32(%rsp)", 32, false, "send_pair"),
            ("obj_direct", "movq $7,32(%rsp)", 32, true, "borrow_direct"),
            ("obj_nested", "movq $7,32(%rsp)", 32, true, "borrow_nested"),
            ("obj_overlap", "movq $7,32(%rsp)", 32, false, "borrow_overlap"),
            ("obj_shift", "movq $7,32(%rsp)", 32, false, "borrow_shift"),
            ("obj_escape", "movq $7,32(%rsp)", 32, false, "borrow_escape"),
            ("obj_return", "movq $7,32(%rsp)", 32, false, "borrow_return"),
            ("kept_scalar", "mov %rax,32(%rsp)\nxor %r11d,%r11d\ncall reads_only", 32, true, "pair_pointer"),
            ("short_scalar", "mov %eax,32(%rsp)\nxor %r11d,%r11d\ncall reads_only", 32, false, "pair_pointer"),
            ("maybe_clobber", "mov %rax,32(%rsp)\nxor %r11d,%r11d\ncall writes_on_one_path", 32, false, "pair_pointer"),
            ("replay_store", "mov %rax,32(%rsp)\nxor %r11d,%r11d\ncall *%r9", 32, true, "guarded_reload"),
            ("replay_relative", "mov %rax,32(%rsp)\nxor %r11d,%r11d\ncall *%r9\ncall reads_only", 32, true, "guarded_reload"),
            ("replay_missing", "xor %r11d,%r11d\ncall *%r9", 32, false, "guarded_reload"),
            ("replay_partial", "mov %eax,32(%rsp)\nxor %r11d,%r11d\ncall *%r9", 32, false, "guarded_reload"),
            ("replay_branch", "test %rdx,%rdx\njz 1f\nmov %rax,32(%rsp)\n1: xor %r11d,%r11d\ncall *%r9", 32, false, "guarded_reload"),
            ("opaque_clobber", "mov %rax,32(%rsp)\nxor %r11d,%r11d\ncall *%r9", 32, false, "pair_pointer"),
            ("missing_path", "test %rdx,%rdx\njz 1f\nmov %rax,32(%rsp)\n1: call reads_only", 32, false, "pair_pointer"),
            ("boundary_save_overlap", "", 32, false, "opaque_saved"),
            ("boundary_register", "", 32, true, "opaque_register"),
            ("boundary_memory", "", 32, true, "opaque_memory"),
            ("boundary_align", "", 32, false, "opaque_bad_alignment"),
            ("boundary_shadow", "", 32, false, "opaque_no_shadow"),
            ("boundary_arg", "", 32, false, "opaque_argument"),
            ("boundary_target", "", 32, false, "opaque_target"),
            ("pair_paths", "", 32, true, "pair_framed"),
            ("pair_shifted_pc", "", 32, false, "pair_pc_shift"),
            ("pair_compare", "", 32, true, "pair_cmp"),
            ("pair_killed", "", 32, true, "pair_scalar"),
            ("pair_escape", "", 32, false, "pair_pointer"),
            ("pair_saved", "", 44, false, "pair_cmp"),
            ("pair_return_pc", "", 32, false, "pair_pc"),
            ("pair_defined", "movq $1,32(%rsp)", 32, true, "pair_cmp"),
            ("object_0", "movq $7,32(%rsp)", 32, true, "borrow_branches"),
            ("object_1", "movq $7,32(%rsp)", 32, false, "borrow_bad_branch"),
            ("object_2", "movq $7,32(%rsp)", 32, true, "borrow_loop"),
            ("object_3", "movq $7,32(%rsp)", 32, false, "borrow_loop_clobber"),
            ("object_4", "movq $7,32(%rsp)", 32, false, "borrow_branch_escape"),
            ("slot_exact", "movq $7,32(%rsp)", 32, true, "pass_exact"),
            ("slot_missing", "", 32, false, "pass_exact"),
            (
                "slot_overlap",
                "movq $7,32(%rsp)",
                32,
                false,
                "pass_overwrite",
            ),
            (
                "slot_narrow",
                "movq $7,32(%rsp)",
                32,
                false,
                "pass_truncated",
            ),
            ("tag_valid", "movw $257,40(%rsp)", 32, true, "nested_tag"),
            ("tag_invalid", "movw $258,40(%rsp)", 32, false, "nested_tag"),
            (
                "tag_replaced",
                "movw $257,40(%rsp)\nmovb $2,40(%rsp)",
                32,
                false,
                "nested_tag",
            ),
            (
                "tag_merged",
                "movb $1,40(%rsp)\ntest %edx,%edx\nje 1f\nmovb $3,40(%rsp)\n1:",
                32,
                false,
                "nested_tag",
            ),
            (
                "tag_unknown",
                "movb $1,40(%rsp)\nmovb $0,(%rdx)",
                32,
                false,
                "nested_tag",
            ),
            ("nested_home", "movq $7,72(%rsp)", 72, true, "nested_read"),
            (
                "nested_partial",
                "movl $7,72(%rsp)",
                72,
                false,
                "nested_read",
            ),
            (
                "nested_private",
                "movq $7,32(%rsp)",
                32,
                false,
                "nested_read",
            ),
            ("checked_nested", "", 32, true, "checked_nested_reader"),
            ("short_nested", "", 32, false, "short_nested_reader"),
            ("opaque_nested", "", 32, false, "opaque_nested_reader"),
            ("nested_clear", "", 32, true, "independent_target"),
            ("nested_register", "", 32, false, "tracked_target"),
            ("nested_address", "", 32, false, "tracked_address"),
        ])
        .collect::<Vec<_>>();
    for &(name, store, offset, _, callee) in &cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
{store}
lea {offset}(%rsp),%rcx
call {callee}
mov 64(%rsp),%rbx
add $48,%rsp
pop %rdi
ret
int3
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(temp.path().join("private.s"), asm).unwrap();
    let bytes = assembly_image(temp.path(), "private");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, ok, _) in cases {
        let mut trace = vec![];
        let result =
            compiler.compile_traced(entry(&a, name), |s, e| trace.push((s, e.to_string())));
        assert_eq!(result.is_ok(), ok, "{name} {trace:?}");
        if matches!(name, "replay_store" | "replay_relative") {
            let Ok(volcanica::codegen::framed::CompiledRange::Fixed(body)) = &result else {
                panic!("expected paired SSA");
            };
            assert_eq!(body.paired_call_reads.len(), 2);
            assert_eq!(body.paired_call_reads[1].opaque_guard, Some(body.paired_call_reads[0].read_rva));
            assert!(body.stack_writes.is_empty());
            assert!(body.ssa.blocks.values().any(|b| b.ordered_effects().any(|(_, _, e)| matches!(e,
                volcanica::ir::MemoryEffect::OpaqueCall { target: None, continuation: Some(_), .. }))));
        }
        if name == "kept_scalar" {
            let Ok(volcanica::codegen::framed::CompiledRange::Fixed(body)) = &result else {
                panic!("missing frame proof");
            };
            assert!(body.paired_call_reads.is_empty() && body.paired_reads.is_empty());
        }
        if matches!(name, "boundary_register" | "boundary_memory") {
            let Ok(volcanica::codegen::framed::CompiledRange::Fixed(body)) = &result else {
                panic!("missing direct call certificate");
            };
            assert_eq!(body.paired_call_reads.len(), 1);
            let read = body.paired_call_reads[0];
            assert_eq!((read.entry_offset, read.bytes), (-24, 8));
            assert!(read.read_rva > read.callee_rva);
            assert!(body.paired_reads.is_empty() && body.stack_writes.is_empty());
        }
        if name == "pair_paths" {
            let Ok(volcanica::codegen::framed::CompiledRange::Fixed(body)) = &result else {
                panic!("missing paired branch body");
            };
            let fields: Vec<_> = body.paired_call_reads.iter()
                .map(|r| (r.entry_offset, r.bytes))
                .collect();
            assert_eq!(fields, [(-22, 2), (-23, 1)]);
        }
        if matches!(name, "pair_compare" | "pair_killed" | "pair_defined") {
            let volcanica::codegen::framed::CompiledRange::Fixed(body) = result.unwrap() else {
                panic!("missing fixed body");
            };
            assert!(body.paired_reads.is_empty());
            if name == "pair_defined" {
                assert!(body.paired_call_reads.is_empty());
            } else {
                assert_eq!(body.paired_call_reads.len(), 1);
                let read = body.paired_call_reads[0];
                assert_eq!(read.entry_offset, -24);
                assert_eq!(read.bytes, if name == "pair_compare" { 8 } else { 4 });
                assert_eq!(read.callee_rva, read.read_rva);
                assert!(read.call_rva > entry(&a, name));
                assert!(body.stack_writes.is_empty());
            }
        }
    }
}

#[test]
fn stack_origins_require_consensus_and_bounded_access() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#".text
.seh_proc writer
writer:
.seh_endprologue
movq $7,(%rcx)
ret
.seh_endproc
.seh_proc chain_writer
chain_writer:
.seh_endprologue
jmp writer
.seh_endproc
.seh_proc chain_overrun
chain_overrun:
.seh_endprologue
jmp overrun
.seh_endproc
.seh_proc chain_cycle
chain_cycle:
.seh_endprologue
jmp chain_cycle2
.seh_endproc
.seh_proc chain_cycle2
chain_cycle2:
.seh_endprologue
jmp chain_cycle
.seh_endproc
.seh_proc maybe_writer
maybe_writer:
.seh_endprologue
test %edx,%edx
jz 1f
movq $7,(%rcx)
1: ret
.seh_endproc
.seh_proc forward_writer
forward_writer:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call writer
add $40,%rsp
ret
.seh_endproc
.seh_proc overrun
overrun:
.seh_endprologue
movq $7,-8(%rcx)
ret
.seh_endproc
.seh_proc echo_slot
echo_slot:
.seh_endprologue
mov %rcx,%rax
ret
.seh_endproc
.seh_proc relay_slot
relay_slot:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lock orl $0,(%rsp)
call echo_slot
add $40,%rsp
ret
.seh_endproc
.seh_proc maybe_slot
maybe_slot:
.seh_endprologue
mov %rcx,%rax
test %edx,%edx
jz 1f
lea 8(%rcx),%rax
1: ret
.seh_endproc
"#,
    );
    let cases = [
        (
            "copy",
            "mov %r11,%r10\nadd $16,%r10\nmov %rcx,(%r10)\nmov 56(%rsp),%rax",
            true,
        ),
        (
            "join_good",
            "test %ecx,%ecx\njz 1f\nlea 16(%r11),%r10\njmp 2f\n1: lea 56(%rsp),%r10\n2: mov %rdx,(%r10)\nmov 56(%rsp),%rax",
            true,
        ),
        (
            "join_bad",
            "test %ecx,%ecx\njz 1f\nlea 16(%r11),%r10\njmp 2f\n1: lea 64(%rsp),%r10\n2: mov %rdx,(%r10)",
            false,
        ),
        (
            "reload",
            "mov %r11,16(%rsp)\nmov 16(%rsp),%r10\nmov %rdx,16(%r10)\nmov 56(%rsp),%rax",
            true,
        ),
        (
            "short_reload",
            "mov %r11,16(%rsp)\nmovb $1,17(%rsp)\nmov 16(%rsp),%r10\nmov %rdx,16(%r10)",
            false,
        ),
        (
            "stable_loop",
            "lea 16(%r11),%r10\n1: mov %rdx,(%r10)\ndec %ecx\njnz 1b\nmov 56(%rsp),%rax",
            true,
        ),
        (
            "moving_loop",
            "lea 16(%r11),%r10\n1: mov %rdx,(%r10)\nadd $8,%r10\ndec %ecx\njnz 1b",
            false,
        ),
        ("overlap", "mov %r11,%r10\nmov %ecx,14(%r10)", false),
        (
            "narrow",
            "mov %r11,%r10\nmov $1,%r10b\nmov %ecx,16(%r10)",
            false,
        ),
        ("short_def", "mov %edx,16(%r11)\nmov 56(%rsp),%rax", false),
        ("write_ok", "lea 56(%rsp),%rcx\ncall writer", true),
        ("nested_ok", "lea 56(%rsp),%rcx\ncall forward_writer", true),
        ("tail_writer", "lea 56(%rsp),%rcx\ncall chain_writer", true),
        (
            "tail_overrun",
            "lea 56(%rsp),%rcx\ncall chain_overrun",
            false,
        ),
        ("tail_cycle", "lea 56(%rsp),%rcx\ncall chain_cycle", false),
        (
            "relay_store",
            "lea 56(%rsp),%rcx\ncall relay_slot\nmovq $3,(%rax)\nmov 56(%rsp),%rax",
            true,
        ),
        (
            "mixed_store",
            "lea 56(%rsp),%rcx\ncall maybe_slot\nmovq $3,(%rax)\nxor %eax,%eax",
            false,
        ),
        (
            "dead_result",
            "lea 56(%rsp),%rcx\ncall maybe_slot\nxor %eax,%eax",
            true,
        ),
        ("return_escape", "lea 56(%rsp),%rcx\ncall echo_slot", false),
        (
            "returned_overrun",
            "lea 56(%rsp),%rcx\ncall echo_slot\nmovq $3,-8(%rax)\nxor %eax,%eax",
            false,
        ),
        (
            "uncertain_read",
            "lea 56(%rsp),%rcx\ncall maybe_writer\nmov 56(%rsp),%rax",
            false,
        ),
        ("write_bad", "lea 56(%rsp),%rcx\ncall overrun", false),
        ("unverified", "lea 56(%rsp),%rcx\ncall *%rdx", false),
    ];
    for (name, body, _) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
xor %ebx,%ebx
{body}
mov 48(%rsp),%rbx
add $32,%rsp
pop %rdi
ret
int3
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("origins.s"), asm).unwrap();
    let bytes = assembly_image(dir, "origins");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, expected) in cases {
        let pc = entry(&a, name);
        let mut trace = vec![];
        let product = compiler.compile_traced(pc, |stage, e| trace.push((stage, e.to_string())));
        assert_eq!(product.is_ok(), expected, "{name} {trace:?}");
        if expected {
            let CompiledRange::Fixed(body) = product.unwrap() else {
                panic!("{name}")
            };
            assert!(body.paired_reads.is_empty());
            assert_eq!(
                body.fragment.runtime.unwrap().unwind_rva,
                a.map().lookup(pc).unwrap().range.unwind_rva
            );
        }
    }
}

#[test]
fn tail_target_must_protect_and_restore_its_home() {
    let tmp = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("sound", "mov 48(%rsp),%rbx", true),
        ("corrupt", "movb $1,51(%rsp)\nmov 48(%rsp),%rbx", false),
        (
            "missing",
            "test %eax,%eax\njz 1f\nmov 48(%rsp),%rbx\n1: nop",
            false,
        ),
    ];
    for (name, body, _) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
.seh_endprologue
jmp {name}_dest
.seh_endproc
.seh_proc {name}_dest
{name}_dest:
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
xor %ebx,%ebx
{body}
add $32,%rsp
pop %rdi
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(tmp.path().join("targets.s"), asm).unwrap();
    let bytes = assembly_image(tmp.path(), "targets");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, _, ok) in cases {
        let result = compile_with_tails(&a, entry(&a, name), 4);
        assert_eq!(result.is_ok(), ok, "{name}: {:?}", result.as_ref().err());
    }
}

#[test]
fn tail_target_requires_a_complete_r11_release() {
    let tmp = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("complete", 32, "mov 16(%r11),%rbx", true),
        ("wrong_slot", 32, "mov 24(%r11),%rbx", false),
        ("wrong_delta", 24, "mov 16(%r11),%rbx", false),
        ("clobbered", 32, "xor %r11d,%r11d\nmov 16(%r11),%rbx", false),
        ("missing", 32, "nop", false),
    ];
    for (name, delta, restore, _) in cases {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
.seh_endprologue
jmp {name}_callee
.seh_endproc
.seh_proc {name}_callee
{name}_callee:
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
xor %ebx,%ebx
jmp 1f
1:
lea {delta}(%rsp),%r11
{restore}
mov %r11,%rsp
pop %rdi
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(tmp.path().join("r11.s"), asm).unwrap();
    let bytes = assembly_image(tmp.path(), "r11");
    let a = Analyzer::new(&bytes).unwrap();
    for (name, _, _, ok) in cases {
        let result = compile_with_tails(&a, entry(&a, name), 4);
        assert_eq!(result.is_ok(), ok, "{name} {:?}", result.as_ref().err());
    }
}

#[test]
fn standalone_replays_tied_register_saves() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    for (name, slot, body) in [
        ("direct", 8, "mov 48(%rsp),%rbx"),
        ("wrong_slot", 16, "mov 48(%rsp),%rbx"),
        (
            "skip_restore",
            8,
            "test %eax,%eax\njz 1f\nmov 48(%rsp),%rbx\n1: nop",
        ),
        ("partial_store", 8, "movb $1,49(%rsp)\nmov 48(%rsp),%rbx"),
        ("partial_register", 8, "mov 48(%rsp),%rbx\nmov $1,%bl"),
        ("wrong_width", 8, "mov 48(%rsp),%ebx"),
    ] {
        writeln!(
            asm,
            r#".globl {name}
.seh_proc {name}
{name}:
mov %rbx,{slot}(%rsp)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
xor %ebx,%ebx
{body}
add $32,%rsp
pop %rdi
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(tmp.path().join("ties.s"), asm).unwrap();
    let bytes = assembly_image(tmp.path(), "ties");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    // The standalone compiler must independently replay tied unwind
    // records. Range selection must still prefer the old fixed product.
    for name in [
        "direct",
        "wrong_slot",
        "skip_restore",
        "partial_store",
        "partial_register",
        "wrong_width",
    ] {
        let pc = entry(&a, name);
        let result = volcanica::codegen::framed::compile_independent(&a, pc, 4);
        assert_eq!(
            result.is_ok(),
            name == "direct",
            "{name}: {:?}",
            result.as_ref().err()
        );
        let chosen = compiler.compile(pc);
        assert_eq!(chosen.is_ok(), name == "direct", "{name}");
        if name == "direct" {
            assert!(matches!(chosen, Ok(CompiledRange::Fixed(_))))
        }
        if let Ok(product) = result {
            product
                .frame
                .check_unwind(a.map().lookup(pc).unwrap().unwind.as_ref().unwrap())
                .unwrap();
        }
    }
}

#[test]
fn saved_home_registers_require_matching_slots_and_all_exit_paths() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("direct", "mov %rbx,8(%rsp)", "mov 48(%rsp),%rbx", true),
        (
            "loop_restore",
            "mov %rbx,8(%rsp)",
            "1: dec %ecx\njnz 1b\nmov 48(%rsp),%rbx",
            true,
        ),
        (
            "loop_clobber",
            "mov %rbx,8(%rsp)",
            "mov 48(%rsp),%rbx\n1: test %ecx,%ecx\njz 2f\ndec %ecx\ninc %ebx\njmp 1b\n2: nop",
            false,
        ),
        (
            "spill_arg",
            "mov %rbx,8(%rsp)\nmov %edx,16(%rsp)",
            "mov 56(%rsp),%eax\nmov 48(%rsp),%rbx",
            true,
        ),
        (
            "partial_arg",
            "mov %rbx,8(%rsp)\nmov %edx,16(%rsp)",
            "mov 56(%rsp),%rax\nmov 48(%rsp),%rbx",
            false,
        ),
        (
            "alias_store",
            "mov %rsp,%r11\nmov %rbx,8(%r11)\nmov %rdx,16(%r11)",
            "mov 56(%rsp),%rax\nmov 48(%rsp),%rbx",
            true,
        ),
        (
            "alias",
            "mov %rsp,%rax\nmov %rbx,8(%rax)",
            "xor %eax,%eax\nmov 48(%rsp),%rbx",
            true,
        ),
        (
            "shared",
            "mov %rbx,8(%rsp)",
            "test %ecx,%ecx\njz 1f\nmov 48(%rsp),%rbx\njmp 2f\n1: mov 48(%rsp),%rbx\n2: nop",
            true,
        ),
        (
            "wrong_slot",
            "mov %rbx,16(%rsp)",
            "mov 48(%rsp),%rbx",
            false,
        ),
        (
            "skip_restore",
            "mov %rbx,8(%rsp)",
            "test %ecx,%ecx\njz 1f\nmov 48(%rsp),%rbx\n1: nop",
            false,
        ),
        (
            "partial_store",
            "mov %rbx,8(%rsp)",
            "movb $1,51(%rsp)\nmov 48(%rsp),%rbx",
            false,
        ),
        (
            "partial_register",
            "mov %rbx,8(%rsp)",
            "mov 48(%rsp),%rbx\nmov $1,%bl",
            false,
        ),
        (
            "wrong_width",
            "mov %rbx,8(%rsp)",
            "mov 48(%rsp),%ebx",
            false,
        ),
        (
            "alias_write",
            "mov %rsp,%r11\nmov %rbx,8(%r11)",
            "mov %rcx,8(%r11)\nmov 48(%rsp),%rbx",
            false,
        ),
        (
            "exposed_home",
            "mov %rbx,8(%rsp)",
            "lea 48(%rsp),%rdx\nmov 48(%rsp),%rbx",
            false,
        ),
    ];
    for (name, save, body, _) in cases {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{save}\npush %rdi\n.seh_pushreg %rdi\nsub $32,%rsp\n.seh_stackalloc 32\n.seh_savereg %rbx,48\n.seh_endprologue\nxor %ebx,%ebx\n{body}\nadd $32,%rsp\npop %rdi\nret\nint3\n.seh_endproc").unwrap();
    }
    for (name, setup, release) in [
        (
            "scratch",
            "push %rdi\n.seh_pushreg %rdi",
            "lea 32(%rsp),%r11\nmov 16(%r11),%rbx\nmov %r11,%rsp\npop %rdi",
        ),
        (
            "base_copy",
            "push %rbp\n.seh_pushreg %rbp\nmov %rsp,%rbp",
            "lea (%rbp),%r11\nmov 16(%r11),%rbx\nmov %r11,%rsp\npop %rbp",
        ),
        (
            "wrong_base",
            "push %rdi\n.seh_pushreg %rdi",
            "lea 24(%rsp),%r11\nmov 16(%r11),%rbx\nmov %r11,%rsp\npop %rdi",
        ),
        (
            "changed_base",
            "push %rdi\n.seh_pushreg %rdi",
            "lea 32(%rsp),%r11\ninc %r11\nmov 16(%r11),%rbx\nmov %r11,%rsp\npop %rdi",
        ),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\nmov %rbx,8(%rsp)\n{setup}\nsub $32,%rsp\n.seh_stackalloc 32\n.seh_savereg %rbx,48\n.seh_endprologue\nxor %ebx,%ebx\n{release}\nret\nint3\n.seh_endproc").unwrap();
    }
    asm.push_str(
        r#"
.globl direct_v2
direct_v2:
mov %rbx,8(%rsp)
push %rdi
sub $32,%rsp
xor %ebx,%ebx
mov 48(%rsp),%rbx
add $32,%rsp
pop %rdi
ret
int3
end_v2:
.section .xdata,"dr"
.balign 4
save_info:
.byte 2,10,6,0,2,6,3,6,10,52,6,0,10,50,6,112
.section .pdata,"dr"
.rva direct_v2,end_v2,save_info
"#,
    );
    for (name, setup, slot) in [
        ("captured_vector", "mov %rsp,%r11", "-24(%r11)"),
        ("wrong_vector", "mov %rsp,%r11", "-40(%r11)"),
        ("probed_vector", "", "8160(%rsp)"),
        ("wrong_probe_size", "", "8160(%rsp)"),
    ] {
        let large = setup.is_empty();
        let size = if large { 8192 } else { 64 };
        let allocation = if large {
            format!(
                "mov ${},%eax\ncall ___chkstk_ms\nsub %rax,%rsp",
                if name == "wrong_probe_size" {
                    8208
                } else {
                    size
                }
            )
        } else {
            format!("sub ${size},%rsp")
        };
        let vector = if large { 8160 } else { 48 };
        let home = size + 16;
        writeln!(
            asm,
            r#"
.text
.globl {name}
.seh_proc {name}
{name}:
{setup}
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
{allocation}
.seh_stackalloc {size}
.seh_savereg %rbx,{home}
movaps %xmm6,{slot}
.seh_savexmm %xmm6,{vector}
.seh_endprologue
xor %ebx,%ebx
xorps %xmm6,%xmm6
movaps {vector}(%rsp),%xmm6
mov {home}(%rsp),%rbx
add ${size},%rsp
pop %rdi
ret
int3
.seh_endproc"#
        )
        .unwrap();
    }
    for (name, work, slot) in [
        ("local_island", "mov %rcx,%rdi", 48),
        ("save_overlap", "mov %rcx,%rdi", 44),
        ("premature_vector", "xorps %xmm7,%xmm7", 48),
        ("scheduled_return", "mov 104(%rsp),%rax", 48),
        ("scheduled_alias", "xor %r11d,%r11d", 48),
    ] {
        writeln!(
            asm,
            r#"
.text
.globl {name}
.seh_proc {name}
{name}:
mov %rsp,%r11
push %rdi
.seh_pushreg %rdi
sub $96,%rsp
.seh_stackalloc 96
movaps %xmm6,32(%rsp)
.seh_savexmm %xmm6,32
{work}
movaps %xmm7,-40(%r11)
.seh_savexmm %xmm7,64
.seh_endprologue
mov %rdi,{slot}(%rsp)
mov {slot}(%rsp),%rax
movaps 64(%rsp),%xmm7
movaps 32(%rsp),%xmm6
add $96,%rsp
pop %rdi
ret
int3
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("home.s"), asm).unwrap();
    let bytes = assembly_image(dir, "home");
    {
        let a = Analyzer::new(&bytes).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        for (name, ok) in [
            ("captured_vector", true),
            ("wrong_vector", false),
            ("probed_vector", true),
            ("wrong_probe_size", false),
            ("local_island", true),
            ("save_overlap", false),
            ("premature_vector", false),
            ("scheduled_return", false),
            ("scheduled_alias", false),
        ] {
            let pc = entry(&a, name);
            let mut trace = vec![];
            let product = compiler.compile_traced(pc, |s, e| trace.push((s, e.to_string())));
            assert_eq!(product.is_ok(), ok, "{name} {trace:?}");
            if let Ok(CompiledRange::Fixed(body)) = product {
                assert_eq!(
                    body.fragment.runtime.unwrap().unwind_rva,
                    a.map().lookup(pc).unwrap().range.unwind_rva
                );
            } else {
                assert!(!ok);
            }
        }
    }
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, ok) in cases {
        let pc = entry(&a, name);
        let mut trace = Vec::new();
        let product = compiler.compile_traced(pc, |stage, e| trace.push((stage, e.to_string())));
        assert_eq!(product.is_ok(), ok, "{name} {trace:?}");
        if ok {
            let CompiledRange::Fixed(body) = product.unwrap() else {
                panic!("{name}")
            };
            let range = a.map().lookup(pc).unwrap().range;
            assert_eq!(
                body.fragment.bytes,
                a.code_bytes(pc, range.end_rva).unwrap()
            );
            assert_eq!(body.fragment.runtime.unwrap().unwind_rva, range.unwind_rva);
            assert_eq!(body.frame.saved, [7]);
            assert_eq!(body.frame.allocation, 32);
        }
    }
    for (name, ok) in [
        ("scratch", true),
        ("base_copy", true),
        ("wrong_base", false),
        ("changed_base", false),
    ] {
        let mut trace = vec![];
        let product = compiler.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, e.to_string()))
        });
        assert_eq!(product.is_ok(), ok, "{name} {trace:?}");
    }
    let mut oracle = vec![];
    for name in ["direct", "direct_v2"] {
        let pc = entry(&a, name);
        let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
            panic!("{name}")
        };
        let info = body.fragment.runtime.unwrap().unwind_rva;
        let sec = a.map().headers.section(info).unwrap();
        let offset = (sec.file_offset + info - sec.rva) as usize;
        assert_eq!(body.fragment.bytes.len(), 24);
        oracle.extend_from_slice(&bytes[offset..offset + 16]);
        oracle.extend_from_slice(&body.fragment.bytes);
    }
    fs::write(dir.join("home.bin"), oracle).unwrap();
    fs::write(dir.join("home.c"), include_str!("../native/unwind_home.c")).unwrap();
    gcc(dir, &["-Wall", "-Werror", "home.c", "-o", "home.exe"]);
    run(dir, &dir.join("home.exe"), &[]);
}

#[test]
fn fixed_v2_unwind_preserves_end_relative_epilogues() {
    use volcanica::codegen::{
        framed::{CompiledRange, RangeCompiler},
        structural::Image,
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("v2.s"),
        r#"
.text
.globl two_returns
two_returns:
push %rbx
test %ecx,%ecx
je 1f
pop %rbx
ret
1: pop %rbx
ret
range_end:
.section .xdata,"dr"
.balign 4
v2_record:
.byte 2,1,3,0,2,22,4,6,1,48,0,0,0,0,0,0
.section .pdata,"dr"
.rva two_returns,range_end,v2_record
"#,
    )
    .unwrap();
    let bytes = assembly_image(dir, "v2");
    let a = Analyzer::new(&bytes).unwrap();
    let pc = entry(&a, "two_returns");
    let range = a.map().lookup(pc).unwrap().range;
    let sec = a.map().headers.section(range.unwind_rva).unwrap();
    let pos = (sec.file_offset + range.unwind_rva - sec.rva) as usize;
    let mut oracle = Vec::new();
    for descriptors in [
        [2, 22, 4, 6, 1, 48, 0, 0, 0, 0, 0, 0],
        [2, 6, 2, 6, 4, 6, 0, 6, 1, 48, 0, 0],
    ] {
        let mut input = bytes.clone();
        input[pos + 2] = if descriptors[1] == 22 { 3 } else { 5 };
        input[pos + 4..pos + 16].copy_from_slice(&descriptors);
        let a = Analyzer::new(&input).unwrap();
        let layout = Image::new(&a).unwrap().lift(pc).unwrap();
        let f = layout.relocate(pc + 0x1000000).unwrap();
        assert_eq!(f.runtime.unwrap().unwind_rva, range.unwind_rva);
        assert_eq!(f.bytes, a.code_bytes(pc, range.end_rva).unwrap());
        let CompiledRange::Fixed(body) = RangeCompiler::new(&a).unwrap().compile(pc).unwrap()
        else {
            panic!("expected fixed layout")
        };
        assert_eq!(body.fragment.bytes, f.bytes);
        assert_eq!(body.fragment.runtime.unwrap().unwind_rva, range.unwind_rva);
        assert_eq!(f.bytes.len(), 9);
        oracle.extend_from_slice(&input[pos..pos + 16]);
        oracle.extend_from_slice(&f.bytes);
        oracle.extend_from_slice(&body.fragment.bytes);
    }
    fs::write(dir.join("slots.bin"), oracle).unwrap();
    fs::write(dir.join("oracle.c"), include_str!("../native/unwind_v2.c")).unwrap();
    gcc(dir, &["-Wall", "-Werror", "oracle.c", "-o", "oracle.exe"]);
    run(dir, &dir.join("oracle.exe"), &[]);
    let mut missing = bytes.clone();
    missing[pos + 2] = 4;
    missing[pos + 4..pos + 12].copy_from_slice(&[2, 6, 2, 6, 4, 6, 1, 48]);
    let malformed = Analyzer::new(&missing).unwrap();
    assert!(malformed.map().lookup(pc).unwrap().unwind.is_none());
    for (offset, value) in [(6, 2), (6, 3), (6, 5), (6, 0), (9, 80), (4, 1)] {
        let mut bad = bytes.clone();
        bad[pos + offset] = value;
        let a = Analyzer::new(&bad).unwrap();
        assert!(
            Image::new(&a).unwrap().lift(pc).is_err(),
            "{offset} {value}"
        );
        assert!(RangeCompiler::new(&a).unwrap().compile(pc).is_err());
    }
}

#[test]
fn fixed_fault_suffixes_keep_exact_resume_bytes() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, body) in [
        ("terminal_break", "int3\nud2\nint3"),
        ("ret_breaks", "xor %eax,%eax\nret\nint3\nint3"),
        ("jump_break", "jmp 1f\nint3\n1: xor %eax,%eax\nret"),
        ("mixed_break", "ret\nint3\nnop"),
        ("long_break", "ret\n.fill 256,1,0xcc"),
        ("named_break", "ret\n.globl live_break\nlive_break: int3"),
        (
            "inside_break",
            "test %ecx,%ecx\njz 1f\nint3\nud2\n.byte 0x67,15,185,64,1\n1: ret",
        ),
        ("direct_fault", ".byte 0x67,15,185,64,18"),
        (
            "resume_join",
            "test %ecx,%ecx\njz 1f\nint3\nxor %eax,%eax\njmp 1f\n1: ret",
        ),
        (
            "middle_jump",
            "1: test %ecx,%ecx\nint3\nxor %eax,%eax\njmp 1b+1",
        ),
        ("indirect_resume", "int3\njmp *%rax"),
        ("broken_fault", "int3\nud2\n.byte 0x67,15,185,64"),
        ("resume_code", "int3\nud2\ninc %eax\nret"),
        ("bare_break", "int3"),
        ("bad_resume", "int3\nret"),
    ] {
        writeln!(
            asm,
            ".globl {name}\n.seh_proc {name}\n{name}:\n.seh_endprologue\n{body}\n.seh_endproc"
        )
        .unwrap();
    }
    fs::write(dir.join("faults.s"), asm).unwrap();
    let bytes = assembly_image(dir, "faults");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for name in ["ret_breaks", "jump_break"] {
        let pc = entry(&a, name);
        let graph = a.at(pc).unwrap();
        assert!(a.independent_alignment(&graph).is_err());
        assert_eq!(
            a.preserved_gap_bytes(&graph).unwrap(),
            graph.unvisited_bytes()
        );
        let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
            panic!("{name}")
        };
        assert_eq!(
            body.fragment.bytes,
            a.code_bytes(pc, graph.range.end_rva).unwrap()
        );
    }
    // A referenced breakpoint must remain an explicit secondary entry.
    let named = entry(&a, "named_break");
    assert!(a.preserved_gap_bytes(&a.at(named).unwrap()).is_err());
    let CompiledRange::Regions(body) = compiler.compile(named).unwrap() else {
        panic!("missing secondary entry")
    };
    assert!(body.ssa.entries().contains(&entry(&a, "live_break")));
    assert_eq!(body.fragment.bytes, [0xc3, 0xcc]);
    for name in ["mixed_break", "long_break"] {
        let pc = entry(&a, name);
        assert!(a.preserved_gap_bytes(&a.at(pc).unwrap()).is_err(), "{name}");
        assert!(compiler.compile(pc).is_err(), "{name}");
    }
    for name in [
        "terminal_break",
        "inside_break",
        "direct_fault",
        "resume_join",
    ] {
        let pc = entry(&a, name);
        let graph = a.at(pc).unwrap();
        assert!(graph.issues.is_empty());
        let roots = a.fault_roots(&graph).unwrap();
        if name != "direct_fault" {
            assert!(a.independent_alignment(&graph).is_err());
            assert_eq!(roots.len(), if name == "resume_join" { 1 } else { 2 });
        }
        let product = compiler
            .compile(pc)
            .unwrap_or_else(|e| panic!("{name}: {e:#}"));
        let fragment = match product {
            CompiledRange::Fixed(body) if name == "direct_fault" => body.fragment,
            CompiledRange::Regions(body) => {
                assert_eq!(body.ssa.entries(), &roots);
                body.ssa.verify().unwrap();
                body.fragment
            }
            _ => panic!("{name}"),
        };
        assert_eq!(
            fragment.bytes,
            a.code_bytes(pc, graph.range.end_rva).unwrap()
        );
    }
    for name in [
        "broken_fault",
        "resume_code",
        "bad_resume",
        "bare_break",
        "middle_jump",
        "indirect_resume",
    ] {
        let pc = entry(&a, name);
        if name != "bare_break" {
            assert!(a.fault_roots(&a.at(pc).unwrap()).unwrap().is_empty());
        }
        assert!(compiler.compile(pc).is_err(), "{name}");
    }
}

#[test]
fn fault_paths_and_external_leaf_contracts() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = SUPPORT.to_owned();
    asm.push_str(
        r#"
.text
leaf_five:
mov 40(%rsp),%rax
ret
.def adapter; .scl 3; .type 32; .endef
adapter:
mov (%rcx),%rax
mov 8(%rcx),%r9
mov %rax,%rcx
jmp *24(%r9)
.def indexed; .scl 3; .type 32; .endef
indexed:
mov 8(%rcx),%r9
jmp *(%r9,%rdx,8)
.def modified; .scl 3; .type 32; .endef
modified:
push %rax
jmp *(%rcx)
"#,
    );
    let mut generated = asm.clone();
    for (name, prologue, body) in [
        (
            "fault_branch",
            "",
            "test %ecx,%ecx\njnz 1f\nud2\n1: mov $42,%eax\nret",
        ),
        ("fault_call", FRAME, "call local_sum\nud2"),
        ("fault_read", FRAME, "mov 24(%rsp),%rax\nud2"),
        ("fault_bad", FRAME, "mov 40(%rsp),%rax\nud2"),
        ("wrong_trap", "", "int3"),
        ("tail_five", "", "jmp leaf_five"),
        ("tail_adapter", "", "jmp adapter"),
        ("call_adapter", FRAME, "call adapter\nadd $40,%rsp\nret"),
        ("bad_indexed", "", "jmp indexed"),
        ("bad_modified", "", "jmp modified"),
        ("bad_interior", "", "jmp adapter+3"),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{prologue}\n.seh_endprologue\n{body}\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("cases.s"), asm).unwrap();
    link_assembly(dir, &["cases.s"], "cases.dll", Some("cases.a"));
    let bytes = fs::read(dir.join("cases.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let get = |name| {
        let CompiledRange::Independent(body, _) = compiler
            .compile(entry(&a, name))
            .unwrap_or_else(|e| panic!("{name}: {e:#}"))
        else {
            panic!("wrong mode")
        };
        body
    };
    let branch = get("fault_branch");
    for rcx in [0, 1] {
        let (state, _) = branch
            .source
            .run_checked(
                &branch.generated,
                &std::collections::BTreeMap::from([(ir::Location::Rcx, rcx)]),
                &ir::Snapshot::default(),
                2000,
            )
            .unwrap();
        if rcx == 0 {
            assert_eq!(state.finding.unwrap().mnemonic, "ud2");
        } else {
            assert_eq!(
                state.outputs[&ir::Location::Rax].concrete(ir::Type::I64),
                Some(42)
            );
        }
    }
    let call = get("fault_call");
    assert_eq!(call.calls.len(), 1);
    assert_eq!(
        &call.fragment.bytes[call.calls[0].return_offset as usize..],
        &[15, 11]
    );
    let read = get("fault_read");
    assert_eq!(read.memory_equivalence.unwrap().reads.len(), 1);
    let leaf = entry(&a, "tail_five");
    assert!(compile_with_boundaries(&a, leaf, 4).is_err());
    let tail = compile_with_boundaries(&a, leaf, 5).unwrap();
    assert_eq!(tail.tails[0].required, vec![40..48]);
    let adapter = get("tail_adapter");
    assert_eq!(adapter.tails[0].open_successors.len(), 1);
    assert!(matches!(
        adapter.tails[0].open_successors[0].target,
        ExternalTarget::Memory { .. }
    ));
    let direct = get("call_adapter");
    assert_eq!(direct.calls.len(), 1);
    for name in [
        "wrong_trap",
        "fault_bad",
        "bad_indexed",
        "bad_modified",
        "bad_interior",
    ] {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
    // Exercise only the normal branch natively. The IR comparison above
    // checks the fault branch without raising an exception on the host.
    let symbols = [
        (adapter.tails[0].target_rva, "adapter"),
        (tail.tails[0].target_rva, "leaf_five"),
    ];
    for (name, body) in [
        ("fault_branch", branch.as_ref()),
        ("tail_five", &tail),
        ("tail_adapter", adapter.as_ref()),
        ("call_adapter", direct.as_ref()),
    ] {
        emit_with_symbols(name, body, &symbols, &mut generated);
    }
    fs::write(dir.join("compiled.s"), generated).unwrap();
    fs::write(
        dir.join("compare.c"),
        r#"
#include <stdint.h>
typedef uint64_t U;
typedef U (*F)(U);
struct args { U value; F *slots; };
__declspec(dllimport) U tail_five(U,U,U,U,U), tail_adapter(struct args*),
    call_adapter(struct args*), fault_branch(U);
static U f(U x) { return x * 3 + 7; }
static U g(U x) { return x ^ UINT64_C(0x844322321905acef); }
int main(void) {
    F slots[4] = {0};
    for(U n=1;n<=65536;n++) {
        U x=n*UINT64_C(0x9e3779b97f4a7c15);
        slots[3]=(n&1)?f:g;
        struct args a={x,slots};
        U want=slots[3](x);
        if(tail_five(1,2,3,4,x)!=x || fault_branch(n)!=42 ||
           tail_adapter(&a)!=want || call_adapter(&a)!=want) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(dir, &["-O2", "compare.c", "cases.a", "-o", "compare.exe"]);
    run(dir, &dir.join("compare.exe"), &[]);
    fs::rename(dir.join("cases.dll"), dir.join("original.dll")).unwrap();
    link_assembly(dir, &["compiled.s"], "cases.dll", None);
    run(dir, &dir.join("compare.exe"), &[]);
}

#[test]
fn external_transfers_preserve_the_operand_and_resume_address() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = SUPPORT.to_owned();
    for (name, prologue, body) in [
        ("slot_tail", FRAME, "add $40,%rsp\njmp *cell(%rip)"),
        ("reg_tail", FRAME, "mov %rdx,%rax\nadd $40,%rsp\njmp *%rax"),
        ("memory_tail", "", "jmp *(%rdx)"),
        ("callback", "", "mov (%rdx),%rax\njmp *%rax"),
        ("argument", "", "jmp *%rdx"),
        (
            "bad_dispatch",
            "",
            "movslq (%rcx,%rdx,4),%rax\nadd %rcx,%rax\njmp *%rax",
        ),
        ("chain_tail", "", "jmp slot_tail"),
        ("import_tail", "", "jmp GetCurrentProcessId"),
        (
            "branch_tail",
            "",
            "mov %rcx,%rax\ntest %rcx,%rcx\njne local_sum\nret",
        ),
        (
            "split_hot",
            "push %rbx\n.seh_pushreg rbx\nsub $32,%rsp\n.seh_stackalloc 32",
            "mov %rcx,%rax\ntest %rcx,%rcx\njne split_cold\nadd $32,%rsp\npop %rbx\nret",
        ),
        (
            "split_wrong",
            "push %rdi\n.seh_pushreg rdi\nsub $32,%rsp\n.seh_stackalloc 32",
            "mov %rcx,%rax\ntest %rcx,%rcx\njne split_cold\nadd $32,%rsp\npop %rdi\nret",
        ),
        (
            "split_direct",
            "push %rbx\n.seh_pushreg rbx\nsub $32,%rsp\n.seh_stackalloc 32",
            "jmp split_cold",
        ),
        (
            "wrong_direct",
            "push %rdi\n.seh_pushreg rdi\nsub $32,%rsp\n.seh_stackalloc 32",
            "jmp split_cold",
        ),
        ("bad_frame", FRAME, "jmp *cell(%rip)"),
        ("bad_index", "", "jmp *(%rcx,%rdx,8)"),
        ("bad_stack", "", "jmp *40(%rsp)"),
        (
            "bad_branch",
            FRAME,
            "test %rcx,%rcx\njne local_sum\nadd $40,%rsp\nret",
        ),
        (
            "vector_tail",
            "sub $56,%rsp\n.seh_stackalloc 56\nmovaps %xmm6,32(%rsp)\n.seh_savexmm xmm6,32",
            "pxor %xmm6,%xmm6\nmovaps 32(%rsp),%xmm6\nadd $56,%rsp\njmp local_sum",
        ),
        ("tail_resume", "", "jmp end_call"),
        ("tail_no_call", "", "jmp bad_end"),
        (
            "joined_callback",
            "",
            "mov (%rdx),%rax\ntest %rcx,%rcx\nje 1f\nmov 8(%rdx),%rax\n1: rol $8,%dx\njmp *%rax",
        ),
        (
            "bad_join",
            "",
            "mov (%rdx),%rax\ntest %rcx,%rcx\nje 1f\nadd %rcx,%rax\n1: rol $8,%dx\njmp *%rax",
        ),
        (
            "cas_word",
            "",
            "mov %edx,%eax\nlock cmpxchg %r8d,(%rcx)\nxor %r9d,%r9d\nret",
        ),
        ("bad_end", "", "nop"),
        ("end_call", FRAME, "call local_sum\nnop"),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{prologue}\n.seh_endprologue\n{body}\n.seh_endproc").unwrap();
    }
    asm.push_str(RESUME);
    fs::write(dir.join("source.s"), asm).unwrap();
    link_assembly(dir, &["source.s"], "test.dll", Some("orig.a"));
    let image = fs::read(dir.join("test.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    for name in [
        "split_wrong",
        "wrong_direct",
        "bad_frame",
        "bad_dispatch",
        "bad_index",
        "bad_stack",
        "bad_branch",
        "tail_no_call",
        "bad_join",
        "bad_end",
    ] {
        assert!(
            compile_with_boundaries(&a, entry(&a, name), 16).is_err(),
            "{name}"
        );
    }
    let mut generated = String::from(".text\n");
    let get = |name| {
        let k = entry(&a, name);
        assert!(compile_with_tails(&a, k, 4).is_err(), "{name}");
        compile_with_boundaries(&a, k, 4).unwrap_or_else(|e| panic!("{name}: {e:#}"))
    };
    let vector = compile_with_boundaries(&a, entry(&a, "vector_tail"), 4).unwrap();
    assert_eq!(vector.tails[0].rsp_delta, 0);
    assert!(vector.tails[0].required.is_empty());
    let tail = get("tail_resume");
    let ends = &tail.tails[0].open_continuations;
    assert_eq!(ends.len(), 1);
    assert_eq!(ends[0].owner_rva, entry(&a, "end_call"));
    assert_eq!(ends[0].resume_rva, ends[0].site_rva + 1);
    assert_eq!(ends[0].rsp_delta, -40);
    assert_eq!(get("joined_callback").indirect_tails.len(), 1);
    let cas = compile_with_boundaries(&a, entry(&a, "cas_word"), 4).unwrap();
    assert!(
        cas.fragment
            .bytes
            .windows(4)
            .any(|w| w == [0xf0, 0x44, 0x0f, 0xb1])
    );
    // The following XOR makes all status outputs dead, but CMPXCHG's
    // decision must still depend on the comparison, never on incoming ZF.
    {
        use ir::Location::*;
        let mut memory = ir::Snapshot::default();
        memory.insert_writable(0x1000, &7u32.to_le_bytes()).unwrap();
        for (expected, zf, stored) in [(7, 0, 11u32), (9, 1, 7u32)] {
            let inputs = std::collections::BTreeMap::from([
                (Rcx, 0x1000),
                (Rdx, expected),
                (R8, 11),
                (Zf, zf),
            ]);
            let (state, _) = cas
                .source
                .run_checked(&cas.generated, &inputs, &memory, 100)
                .unwrap();
            assert_eq!(state.outputs[&Rax].concrete(ir::Type::I64), Some(7));
            for (j, byte) in stored.to_le_bytes().iter().enumerate() {
                assert_eq!(
                    state.written[&(0x1000 + j as u64)].concrete(ir::Type::I8),
                    Some(u64::from(*byte))
                );
            }
        }
    }
    let import = get("import_tail");
    let stub = import.tails[0].target_rva;
    let thunk = compile_with_boundaries(&a, stub, 4).unwrap();
    assert_eq!(thunk.source.origin, volcanica::cfg::Origin::ImportThunk);
    assert!(thunk.unwind_bytes.is_empty());
    assert_eq!(thunk.fragment.bytes.len(), 6);
    assert_eq!(import.tails[0].open_successors.len(), 1);
    let symbols = [
        (stub, "stub"),
        (entry(&a, "split_cold"), "split_cold"),
        (
            a.at(entry(&a, "slot_tail"))
                .unwrap()
                .edges()
                .find_map(|e| e.slot_rva)
                .unwrap(),
            "cell",
        ),
        (entry(&a, "slot_tail"), "slot_tail"),
        (entry(&a, "local_sum"), "local_sum"),
        (entry(&a, "resume"), "resume"),
    ];
    let direct = compile_with_boundaries(&a, entry(&a, "split_direct"), 4).unwrap();
    assert!(direct.tails.is_empty());
    let split = &direct.split_branches[0];
    assert!(split.unconditional);
    assert_eq!(
        (split.resume_rva, split.rsp_delta),
        (entry(&a, "split_cold"), -40)
    );
    emit_with_symbols("split_direct", &direct, &symbols, &mut generated);
    emit_with_symbols("stub", &thunk, &symbols, &mut generated);
    emit_with_symbols("import_tail", &import, &symbols, &mut generated);
    for name in [
        "branch_tail",
        "chain_tail",
        "split_hot",
        "memory_tail",
        "callback",
        "argument",
        "reg_tail",
        "slot_tail",
        "end_call",
    ] {
        let body = get(name);
        match name {
            "chain_tail" => assert_eq!(body.tails[0].open_successors.len(), 1),
            "end_call" => {
                let c = body.range_continuation.as_ref().unwrap();
                assert_eq!((c.resume_rva, c.rsp_delta), (entry(&a, "resume"), -40));
            }
            "split_hot" => {
                let split = &body.split_branches[0];
                assert_eq!(
                    (split.resume_rva, split.rsp_delta),
                    (entry(&a, "split_cold"), -40)
                );
            }
            "branch_tail" => assert!(body.tails[0].open_successors.is_empty()),
            _ => assert_eq!(body.indirect_tails.len(), 1),
        }
        emit_with_symbols(name, &body, &symbols, &mut generated);
    }
    generated.push_str(SUPPORT);
    generated.push_str(RESUME);
    fs::write(dir.join("new.s"), generated).unwrap();
    fs::write(dir.join("test.c"),r#"
#include <stdint.h>
#include <windows.h>
typedef uint64_t U;
typedef U (*F)(U);
__declspec(dllimport) U slot_tail(U), split_hot(U), split_direct(U), chain_tail(U), branch_tail(U), end_call(U), reg_tail(U,F), memory_tail(U,F*), callback(U,F*), argument(U,F);
__declspec(dllimport) DWORD import_tail(void);
static U plus(U x) { return x+17; }
int main(void) {
    F f=plus;
    if(import_tail()!=GetCurrentProcessId()) return 1;
    for(U n=0;n<65536;n++) {
        U x=n*UINT64_C(0x9e3779b97f4a7c15);
        if(split_direct(x)!=x+9 || split_hot(x)!=(x?x+9:0) || slot_tail(x)!=x+7 || chain_tail(x)!=x+7 || reg_tail(x,f)!=x+17 ||
           memory_tail(x,&f)!=x+17 || callback(x,&f)!=x+17 || argument(x,f)!=x+17 || branch_tail(x)!=(x?x+7:0) || end_call(x)!=x+7) return 2;
    }
    return 0;
}
"#).unwrap();
    gcc(dir, &["-O2", "test.c", "orig.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    fs::rename(dir.join("test.dll"), dir.join("orig.dll")).unwrap();
    link_assembly(dir, &["new.s"], "test.dll", None);
    run(dir, &dir.join("check.exe"), &[]);
}

#[test]
fn live_dispatch_and_cold_frames_keep_restore_obligations() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = SUPPORT.to_owned();
    asm.push_str(
        r#"
.globl marker
.seh_proc marker
marker:
.seh_endprologue
ret
.seh_endproc
.seh_proc hidden_input
hidden_input:
.seh_endprologue
mov 40(%rsp),%rax
ret
.seh_endproc
.globl trap_cold
.seh_proc trap_cold
trap_cold:
.seh_stackalloc 40
.seh_savereg rbx,32
.seh_endprologue
ud2
sibling:
mov 0,%eax
ud2
arithmetic_sibling:
mov %r9,%rax
neg %rax
sar $3,%rax
or %eax,(%r8)
ud2
call_sibling:
lea marker(%rip),%rcx
call marker
return_site:
mov $1,%eax
call marker
nop
.seh_endproc
.seh_proc partial_cold
partial_cold:
.seh_stackalloc 40
.seh_savereg rbx,32
.seh_endprologue
ud2
partial_sibling:
add $32,%rsp
ud2
.seh_endproc
.globl vector_cold
.seh_proc vector_cold
vector_cold:
.seh_stackalloc 56
.seh_savexmm xmm6,32
.seh_endprologue
movaps 32(%rsp),%xmm6
add $56,%rsp
ret
.seh_endproc
"#,
    );
    let vectors = "sub $56,%rsp\n.seh_stackalloc 56\nmovaps %xmm6,32(%rsp)\n.seh_savexmm xmm6,32";
    for (name, prologue, body) in [
        ("hot_vector", vectors, "pxor %xmm6,%xmm6\njmp vector_cold"),
        (
            "missing_vector",
            vectors,
            "pxor %xmm6,%xmm6\nadd $56,%rsp\nret",
        ),
        (
            "wrong_vector",
            vectors,
            "pxor %xmm6,%xmm6\nmovaps 16(%rsp),%xmm6\nadd $56,%rsp\nret",
        ),
        (
            "hot_interior",
            "push %rbx\n.seh_pushreg rbx\nsub $32,%rsp\n.seh_stackalloc 32",
            "lea 9(%rcx),%rax\njmp split_cold+4",
        ),
        (
            "wrong_interior",
            "push %rsi\n.seh_pushreg rsi\nsub $32,%rsp\n.seh_stackalloc 32",
            "jmp split_cold+4",
        ),
        (
            "swapped",
            "push %rbx\n.seh_pushreg rbx\npush %rsi\n.seh_pushreg rsi",
            "pop %rbx\npop %rsi\nret",
        ),
        ("dispatch_caller", "", "jmp dispatch_target"),
        ("broken_caller", "", "jmp broken_target"),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{prologue}\n.seh_endprologue\n{body}\n.seh_endproc").unwrap();
    }
    for (name, restore) in [("dispatch", "rbx"), ("broken", "rsi")] {
        writeln!(
            asm,
            r#"
.globl {name}_target
.seh_proc {name}_target
{name}_target:
push %rbx
.seh_pushreg rbx
.seh_endprologue
lea {name}_table(%rip),%rbx
movslq (%rbx,%rcx,4),%rax
add %rbx,%rax
jmp *%rax
{name}_first:
mov $10,%eax
pop %rbx
ret
{name}_second:
mov $20,%eax
pop %{restore}
ret
.seh_endproc
.section .rdata,"dr"
.p2align 2
{name}_table:
.long {name}_first-{name}_table
.long {name}_second-{name}_table
.long {name}_second+1-{name}_table
.text"#
        )
        .unwrap();
    }
    for (name, target) in [
        ("hot_sibling", "sibling"),
        ("hot_arithmetic", "arithmetic_sibling"),
        ("hot_call", "call_sibling"),
        ("hot_resume", "return_site"),
        ("inside_resume", "return_site+1"),
        ("inside_sibling", "arithmetic_sibling+3"),
        ("partial_save", "partial_sibling"),
        ("bad_sibling", "sibling+1"),
        ("mid_pop", "split_cold+8"),
    ] {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
push %rbx
.seh_pushreg rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
jmp {target}
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("frames.s"), asm).unwrap();
    let bytes = assembly_image(dir, "frames");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let hidden = entry(&a, "marker") + 1;
    assert!(compiler.compile(hidden).is_err());
    let (_, contract) = compiler.compile_unbound(hidden).unwrap();
    assert_eq!(contract.required, vec![40..48]);
    assert_eq!(contract.minimum_slots, 5);
    assert_eq!(contract.blocker, Some("no independent direct caller"));
    for name in [
        "hot_vector",
        "hot_interior",
        "dispatch_caller",
        "hot_sibling",
        "hot_arithmetic",
        "hot_call",
        "hot_resume",
    ] {
        let CompiledRange::Independent(body, _) = compiler
            .compile(entry(&a, name))
            .unwrap_or_else(|e| panic!("{name}: {e:#}"))
        else {
            panic!("wrong compilation")
        };
        if name == "dispatch_caller" {
            let sites = &body.tails[0].open_dispatches;
            assert_eq!(sites.len(), 1);
            assert_eq!(sites[0].rsp_delta, -8);
        } else {
            assert_eq!(body.split_branches.len(), 1);
        }
    }
    for name in [
        "wrong_interior",
        "broken_caller",
        "mid_pop",
        "bad_sibling",
        "inside_sibling",
        "inside_resume",
        "partial_save",
        "swapped",
        "wrong_vector",
        "missing_vector",
    ] {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
}

#[test]
fn shared_restores_and_loop_register_joins() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, arm) in [
        ("shared", "add $32,%rsp"),
        ("unequal", "nop"),
        ("mispop", "pop %rbx"),
    ] {
        writeln!(
            asm,
            r#"
.globl {name}_caller
.seh_proc {name}_caller
{name}_caller:
.seh_endprologue
jmp {name}
.seh_endproc
.globl {name}
.seh_proc {name}
{name}:
push %rbx
.seh_pushreg rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
test %ecx,%ecx
je 1f
add $32,%rsp
jmp 2f
1:
{arm}
2:
pop %rbx
ret
.seh_endproc"#
        )
        .unwrap();
    }
    for (name, back) in [
        ("stable", "mov %rbx,%rsi"),
        ("lost", "mov $0,%sil"),
        ("conflict", "lea elsewhere(%rip),%rsi"),
    ] {
        writeln!(
            asm,
            r#"
.globl {name}_caller
.seh_proc {name}_caller
{name}_caller:
.seh_endprologue
jmp {name}
.seh_endproc
.globl {name}
.seh_proc {name}
{name}:
push %rbx
.seh_pushreg rbx
push %rsi
.seh_pushreg rsi
.seh_endprologue
lea {name}_table(%rip),%rbx
mov %rbx,%rsi
jmp 2f
1:
{back}
2:
{name}_dispatch:
movzbl %cl,%eax
movslq (%rsi,%rax,4),%rax
add %rsi,%rax
mov %rax,%r10
xor %eax,%eax
jmp *%r10
{name}_loop:
xor %ecx,%ecx
jmp 1b
{name}_done:
pop %rsi
pop %rbx
ret
.seh_endproc
.section .rdata,"dr"
.p2align 2
{name}_table:
.long {name}_done-{name}_table
.long {name}_dispatch-{name}_table
.long {name}_loop-{name}_table
.long 0
.text"#
        )
        .unwrap();
    }
    asm.push_str(".section .rdata,\"dr\"\nelsewhere: .quad 0\n");
    fs::write(dir.join("join.s"), asm).unwrap();
    let bytes = assembly_image(dir, "join");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let CompiledRange::Regions(region) = compiler.compile(entry(&a, "stable")).unwrap() else {
        panic!("expected a fixed switch region")
    };
    assert_eq!(region.open_tables.len(), 1);
    assert_eq!(region.fragment.retained, 0);
    for name in ["shared", "shared_caller", "stable_caller"] {
        let CompiledRange::Independent(body, _) = compiler
            .compile(entry(&a, name))
            .unwrap_or_else(|e| panic!("{name}: {e:#}"))
        else {
            panic!("wrong compilation")
        };
        if name == "stable_caller" {
            let sites = &body.tails[0].open_dispatches;
            assert_eq!(sites.len(), 1);
            assert_eq!(sites[0].rsp_delta, -16);
        }
    }
    for name in [
        "unequal",
        "unequal_caller",
        "mispop",
        "mispop_caller",
        "lost",
        "conflict",
        "lost_caller",
        "conflict_caller",
    ] {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
}

#[test]
fn fixed_slots_preserve_prefixes_and_enforce_frame_contracts() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, code) in [
        ("atomic_ok", "lock incq (%rcx)\nmov (%rcx),%rax"),
        ("needs_arg", "lock incq (%rcx)\nmov 40(%rsp),%rax"),
        ("clobber", "lock xaddq %rbx,(%rcx)"),
        ("uninitialized", "lock incq (%rcx)\nmov 8(%rsp),%rax"),
    ] {
        writeln!(
            asm,
            ".globl {name}\n.seh_proc {name}\n{name}:\n.seh_endprologue\n{code}\nret\n.seh_endproc"
        )
        .unwrap();
    }
    for (name, store) in [("full_arg", "movq"), ("partial_arg", "movl")] {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{store} $42,32(%rsp)
call local_{name}
add $40,%rsp
ret
.seh_endproc
.seh_proc local_{name}
local_{name}:
.seh_endprologue
lock incq (%rcx)
mov 40(%rsp),%rax
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("fixed.s"), asm).unwrap();
    let bytes = assembly_image(dir, "fixed");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let pc = entry(&a, "atomic_ok");
    let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
        panic!("expected fixed-slot emission")
    };
    assert_eq!(body.fragment.retained, 0);
    assert_eq!(body.fragment.encoded, 3);
    assert_eq!(body.fragment.bytes[0], 0xf0);
    assert_eq!(
        body.fragment.bytes,
        a.code_bytes(pc, pc + body.fragment.bytes.len() as u32)
            .unwrap()
    );
    for name in ["needs_arg", "clobber", "uninitialized"] {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
    let callee = |name| a.at(entry(&a, name)).unwrap().range.end_rva;
    let CompiledRange::Fixed(f) = compiler.compile(callee("full_arg")).unwrap() else {
        panic!("missing bound fixed fragment")
    };
    let contract = f.input_contract.unwrap();
    assert_eq!(contract.minimum_slots, 5);
    assert_eq!(contract.required, vec![40..48]);
    assert_eq!(contract.callers[0].caller_rva, entry(&a, "full_arg"));
    assert!(compiler.compile(callee("partial_arg")).is_err());
}

#[test]
fn p0_home_chain_and_c_scope_relocation() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("group.s"),
        r#"
.text
.globl home_v1
.seh_proc home_v1
home_v1:
mov %r9d,32(%rsp)
push %rbx
.seh_pushreg %rbx
.seh_endprologue
mov 40(%rsp),%eax
pop %rbx
ret
.seh_endproc

.macro home_probe name, helper
.globl \name
.seh_proc \name
\name:
mov %r9d,32(%rsp)
push %rbp
.seh_pushreg %rbp
lea -7936(%rsp),%rbp
mov $8192,%eax
call \helper
sub %rax,%rsp
.seh_stackalloc 8192
.seh_endprologue
mov %ecx,32(%rbp)
mov 32(%rbp),%eax
add $8192,%rsp
pop %rbp
ret
.seh_endproc
.endm
home_probe probed_home, ___chkstk_ms
home_probe forwarded_home, probe_stub
.p2align 4,0xcc
probe_stub:
.byte 0xe9
.long ___chkstk_ms - . - 4
.globl parent_piece
parent_piece:
sub $40,%rsp
child_piece:
mov %rbx,32(%rsp)
mov %rcx,%rbx
mov %rbx,%rax
mov 32(%rsp),%rbx
add $40,%rsp
ret
end_piece:
.globl switch_parent
switch_parent:
sub $40,%rsp
switch_child:
mov %rbx,32(%rsp)
cmpq $1,%rcx
ja switch_default
lea switch_data(%rip),%r11
movslq (%r11,%rcx,4),%rax
add %r11,%rax
jmp *%rax
switch_zero: xor %eax,%eax
jmp switch_exit
switch_detached: mov $71,%eax
jmp switch_exit
switch_one: mov $9,%eax
jmp switch_exit
switch_default: mov $-1,%eax
switch_exit:
mov 32(%rsp),%rbx
add $40,%rsp
ret
.balign 4
switch_data:
.long switch_zero-switch_data,switch_one-switch_data
switch_end:
.globl nested_root
nested_root:
mov %rsp,%rax
sub $72,%rsp
nested_save:
mov %rbx,-40(%rax)
mov %rcx,%rbx
mov %rsi,40(%rsp)
nested_inner:
mov %rdi,48(%rsp)
mov %rbx,%rax
mov 48(%rsp),%rdi
nested_exit:
mov 40(%rsp),%rsi
mov 32(%rsp),%rbx
add $72,%rsp
ret
nested_end:
.globl __C_specific_handler
.seh_proc __C_specific_handler
__C_specific_handler:
.seh_endprologue
xor %eax,%eax
ret
.seh_endproc
.globl scoped
scoped:
mov %ecx,%eax
scope_end:
ret
catch_entry:
xor %eax,%eax
ret
scoped_end:
.section .xdata,"dr"
.balign 4
primary_info:
.byte 1,4,1,0,4,0x42,0,0
child_info:
.byte 33,5,2,0,5,0x34,4,0
.rva parent_piece,child_piece,primary_info
switch_child_info:
.byte 33,5,2,0,5,0x34,4,0
.rva switch_parent,switch_child,primary_info
nested_primary:
.byte 1,7,1,0,7,0x82,0,0
nested_outer:
.byte 33,12,4,0,12,0x64,5,0,4,0x34,4,0
.rva nested_root,nested_save,nested_primary
nested_deep:
.byte 33,5,2,0,5,0x74,6,0
.rva nested_save,nested_inner,nested_outer
nested_restores:
.byte 33,0,4,0,0,0x64,5,0,0,0x34,4,0
.rva nested_root,nested_save,nested_primary
scope_info:
.byte 9,0,0,0
.rva __C_specific_handler
.long 1
.rva scoped,scope_end
.long 1
.rva catch_entry
.section .pdata,"dr"
.rva parent_piece,child_piece,primary_info
.rva child_piece,end_piece,child_info
.rva switch_parent,switch_child,primary_info
.rva switch_child,switch_end,switch_child_info
.rva nested_root,nested_save,nested_primary
.rva nested_save,nested_inner,nested_outer
.rva nested_inner,nested_exit,nested_deep
.rva nested_exit,nested_end,nested_restores
.rva scoped,scoped_end,scope_info
"#,
    )
    .unwrap();
    let bytes = assembly_image(dir, "group");
    let a = Analyzer::new(&bytes).unwrap();
    let c = RangeCompiler::new(&a).unwrap();
    let compile = |pc| {
        let mut trace = vec![];
        c.compile_traced(pc, |s, e| trace.push((s, e.to_string())))
            .unwrap_or_else(|e| panic!("{pc:x} {trace:?} {e:#}"))
    };
    let home = entry(&a, "home_v1");
    let _ = compile(home);
    let _ = compile(entry(&a, "probed_home"));
    let _ = compile(entry(&a, "forwarded_home"));
    let start = entry(&a, "parent_piece");
    let switch = entry(&a, "switch_parent");
    let CompiledRange::Joined(dispatch) = compile(switch) else {
        panic!("missing joined switch")
    };
    assert_eq!(dispatch.sources.len(), 2);
    let table = dispatch.sources[1].end_rva - 8;
    let delta = dispatch.runtime[0].begin_rva - switch;
    assert!(
        dispatch
            .body
            .fragment
            .references
            .iter()
            .any(|r| r.target_rva == table + delta)
    );
    let section = a.map().headers.section(table).unwrap();
    let offset = (section.file_offset + table - section.rva) as usize;
    let arm = table
        .checked_add_signed(i32::from_le_bytes(
            bytes[offset..offset + 4].try_into().unwrap(),
        ))
        .unwrap();
    let island = arm + 4;
    assert!(dispatch.body.ssa.entries().contains(&island));
    let pos = (section.file_offset + island - section.rva) as usize;
    let moved = (island - switch) as usize;
    assert_eq!(
        dispatch.body.fragment.bytes[moved..moved + 5],
        bytes[pos..pos + 5]
    );
    for replacement in [[0x48, 0x83, 0xec, 8, 0x90], [0xeb, 0xfe, 0x90, 0x90, 0x90]] {
        let mut invalid = bytes.clone();
        invalid[pos..pos + 5].copy_from_slice(&replacement);
        let bad = Analyzer::new(&invalid).unwrap();
        assert!(RangeCompiler::new(&bad).unwrap().compile(switch).is_err());
    }
    let mut malformed = bytes.clone();
    malformed[offset..offset + 4].copy_from_slice(&4i32.to_le_bytes());
    let broken = Analyzer::new(&malformed).unwrap();
    assert!(
        RangeCompiler::new(&broken)
            .unwrap()
            .compile(switch)
            .is_err()
    );
    let CompiledRange::Joined(body) = compile(start) else {
        panic!("missing group")
    };
    assert_eq!(body.sources.len(), 2);
    assert_eq!(body.xdata[8..12], body.runtime[0].begin_rva.to_le_bytes());
    assert_eq!(body.runtime[0].end_rva, body.runtime[1].begin_rva);
    assert!(body.body.fragment.pdata().is_none());
    let child = body.sources[1];
    let CompiledRange::Joined(other) = compile(child.begin_rva) else {
        panic!("child")
    };
    assert_eq!(other.body.fragment.bytes, body.body.fragment.bytes);
    let nested = entry(&a, "nested_root");
    let CompiledRange::Joined(group) = compile(nested + 7) else {
        panic!("missing nested group")
    };
    assert_eq!(group.runtime.len(), 4);
    let outer = group.runtime[1];
    let inner = group.runtime[2];
    let trailer = (inner.unwind_rva - group.xdata_rva + 8) as usize;
    for (i, field) in [outer.begin_rva, outer.end_rva, outer.unwind_rva]
        .into_iter()
        .enumerate()
    {
        assert_eq!(
            group.xdata[trailer + 4 * i..trailer + 4 * i + 4],
            field.to_le_bytes()
        );
    }
    let CompiledRange::Joined(deep) = compile(group.sources[2].begin_rva) else {
        panic!("missing child")
    };
    assert_eq!(deep.runtime, group.runtime);
    // An inherited slot must be established on every incoming edge.
    let exit = group.sources[3];
    let mut broken = bytes.clone();
    let section = a.map().headers.section(exit.unwind_rva).unwrap();
    broken[(section.file_offset + exit.unwind_rva - section.rva + 6) as usize] = 7;
    let bad = Analyzer::new(&broken).unwrap();
    let mut errors = Vec::new();
    assert!(
        RangeCompiler::new(&bad)
            .unwrap()
            .compile_traced(exit.begin_rva, |_, e| errors.push(e.to_string()))
            .is_err()
    );
    assert!(
        errors.iter().any(|s| s == "missing incoming chained save"),
        "{errors:?}"
    );
    let CompiledRange::Exception(e) = compile(entry(&a, "scoped")) else {
        panic!("missing C scope")
    };
    let f = e.fragment;
    assert!(f.pdata().is_none());
    let data = f.pending_unwind.as_ref().unwrap();
    assert_eq!(data[12..16], f.begin_rva.to_le_bytes());
    assert_eq!(data[16..20], (f.begin_rva + 2).to_le_bytes());
    assert_eq!(data[20..24], 1u32.to_le_bytes());
    assert_eq!(data[24..28], (f.begin_rva + 3).to_le_bytes());
    assert!(f.bind_unwind(f.begin_rva).is_err());
    assert!(f.bind_unwind(f.end_rva.next_multiple_of(4)).is_ok());
    let mut invalid = bytes.clone();
    let sec = a.map().headers.section(child.unwind_rva).unwrap();
    invalid[(sec.file_offset + child.unwind_rva - sec.rva + 6) as usize] = 3;
    let bad = Analyzer::new(&invalid).unwrap();
    assert!(
        RangeCompiler::new(&bad)
            .unwrap()
            .compile(child.begin_rva)
            .is_err()
    );
}

fn cookie_tail_fixture(dir: &Path) -> Vec<u8> {
    fs::write(
        dir.join("cookie.s"),
        r#"
.data
.balign 8
fixture_cookie: .quad 0x12345678
.text
.globl tail_to_cookie
.seh_proc tail_to_cookie
tail_to_cookie:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long standalone_cookie - . - 4
.seh_endproc
.globl guarded_root
guarded_root:
sub $72,%rsp
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,48(%rsp)
guarded_child:
mov %rbx,40(%rsp)
mov %rcx,%rbx
test %rcx,%rcx
jnz cookie_rejoin
int3
jmp cookie_rejoin
cookie_rejoin:
test %rcx,%rcx
jnz reload_end
nop
int3
mov 32(%rsp),%rcx
reload_end:
mov 48(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
test %rbx,%rbx
jnz main_exit
nop
int3
mov %rbx,%rax
mov 40(%rsp),%rbx
add $72,%rsp
ret
main_exit:
mov %rbx,%rax
mov 40(%rsp),%rbx
add $72,%rsp
ret
guarded_end:
.globl probe_cookie
probe_cookie:
push %rbp
probe_push:
lea -7936(%rsp),%rbp
mov $8192,%eax
call ___chkstk_ms
sub %rax,%rsp
probe_alloc:
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,7920(%rbp)
probe_child:
mov %rbx,40(%rsp)
mov %rcx,%rbx
mov 7920(%rbp),%rcx
xor %rsp,%rcx
call cookie_compare
mov %rbx,%rax
mov 40(%rsp),%rbx
add $8192,%rsp
pop %rbp
ret
probe_end:
.globl standalone_cookie
standalone_cookie:
sub $72,%rsp
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,48(%rsp)
mov 48(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
add $72,%rsp
ret
standalone_end:
.balign 16
.globl delayed_cookie
delayed_cookie:
sub $72,%rsp
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,48(%rsp)
test %ecx,%ecx
.byte 0x74,0x01
nop
mov %rbx,40(%rsp)
delayed_saved:
mov %rcx,%rbx
test %ecx,%ecx
.byte 0xeb,12
.byte 0x66,0x90,0x66,0x66,0x0f,0x1f,0x84,0,0,0,0,0
mov 48(%rsp),%rcx
xor %rsp,%rcx
call cookie_compare
mov %rbx,%rax
mov 40(%rsp),%rbx
add $72,%rsp
ret
delayed_end:
.globl alias_probe
alias_probe:
push %rbp
mov %rsp,%rbp
mov $8192,%eax
call ___chkstk_ms
sub %rax,%rsp
alias_alloc:
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc4
mov %rax,-16(%rbp)
alias_child:
mov %rbx,40(%rsp)
mov %rcx,%rbx
mov -16(%rbp),%rcx
xor %rsp,%rcx
call cookie_compare
mov %rbx,%rax
mov 40(%rsp),%rbx
add $8192,%rsp
pop %rbp
ret
alias_end:
.globl cookie_forward
cookie_forward:
.byte 0xe9
.long cookie_wrapper - . - 4
.globl cookie_wrapper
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
.balign 16,0xcc
.globl prefix_probe
.seh_proc prefix_probe
prefix_probe:
sub $16,%rsp
.seh_stackalloc 16
.seh_endprologue
.byte 0x4c,0x89,0x14,0x24,0x4c,0x89,0x5c,0x24,0x08,0x4d,0x33,0xdb,0x4c,0x8d,0x54,0x24,0x18,0x4c,0x2b,0xd0,0x4d,0x0f,0x42,0xd3,0x65,0x4c,0x8b,0x1c,0x25,0x10,0x00,0x00,0x00,0x4d,0x3b,0xd3,0xf2,0x73,0x17,0x66,0x41,0x81,0xe2,0x00,0xf0,0x4d,0x8d,0x9b,0x00,0xf0,0xff,0xff,0x41,0xc6,0x03,0x00,0x4d,0x3b,0xd3,0xf2,0x75,0xef,0x4c,0x8b,0x14,0x24,0x4c,0x8b,0x5c,0x24,0x08,0x48,0x83,0xc4,0x10,0xf2,0xc3
.seh_endproc
.section .xdata,"dr"
.balign 4
root_data:
.byte 25,19,1,0,4,0x82,0,0
.rva cookie_wrapper
.long 48
child_data:
.byte 33,5,2,0,5,0x34,5,0
.rva guarded_root,guarded_child,root_data
probe_data:
.byte 25,probe_child-probe_cookie,3,0,probe_alloc-probe_cookie,1
.short 1024
.byte probe_push-probe_cookie,0x50,0,0
.rva cookie_wrapper
.long 8176
probe_child_data:
.byte 33,5,2,0,5,0x34,5,0
.rva probe_cookie,probe_child,probe_data
delayed_data:
.byte 25,delayed_saved-delayed_cookie,3,0
.byte delayed_saved-delayed_cookie,0x34,5,0,4,0x82,0,0
.rva cookie_wrapper
.long 48
alias_data:
.byte 25,alias_child-alias_probe,3,0,alias_alloc-alias_probe,1
.short 1024
.byte 1,0x50,0,0
.rva cookie_wrapper
.long 8176
alias_child_data:
.byte 33,5,2,0,5,0x34,5,0
.rva alias_probe,alias_child,alias_data
.section .pdata,"dr"
.rva guarded_root,guarded_child,root_data
.rva guarded_child,guarded_end,child_data
.rva probe_cookie,probe_child,probe_data
.rva probe_child,probe_end,probe_child_data
.rva standalone_cookie,standalone_end,root_data
.rva delayed_cookie,delayed_end,delayed_data
.rva alias_probe,alias_child,alias_data
.rva alias_child,alias_end,alias_child_data

.macro stack_buffer name,twice
.text
.p2align 4
.globl \name
\name:
push %rbp
sub $80,%rsp
lea 32(%rsp),%rbp
mov %rbx,64(%rbp)
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc5
mov %rax,40(%rbp)
\name\()_setup:
lea 16(%rdx),%rcx
cmp %rcx,%rdx
sbb %rax,%rax
.if \twice == 2
and %rcx,%rax
je \name\()_done
movabs $0xffffffffffffff0,%r8
cmp $1024,%rax
ja \name\()_done
lea 15(%rax),%rcx
.byte 0x48,0x3b,0xc8
ja \name\()_round
.byte 0x49,0x8b,0xc8
\name\()_round:
and $-16,%rcx
.byte 0x48,0x8b,0xc1
call prefix_probe
.byte 0x48,0x2b,0xe1
xor %r11d,%r11d
.else
.if \twice == 1
test %rax,%rcx
je \name\()_done
.byte 0x48,0x8d,0x4a,16,0x48,0x3b,0xd1,0x48,0x1b,0xc0,0x48,0x23,0xc1
cmp $1024,%rax
lea 16(%rdx),%rax
ja \name\()_done
.byte 0x48,0x3b,0xd0,0x48,0x1b,0xc9,0x48,0x23,0xc8
.else
and %rax,%rcx
je \name\()_done
cmp $1024,%rcx
ja \name\()_done
.endif
lea 15(%rcx),%rax
.byte 0x48,0x3b,0xc1
ja \name\()_round
movabs $0xffffffffffffff0,%rax
\name\()_round:
and $-16,%rax
call prefix_probe
.byte 0x48,0x2b,0xe0
.endif
lea 32(%rsp),%rbx
test %rbx,%rbx
je \name\()_done
movl $0xcccc,(%rbx)
\name\()_done:
mov 40(%rbp),%rcx
xor %rbp,%rcx
call cookie_compare
mov 64(%rbp),%rbx
lea 48(%rbp),%rsp
pop %rbp
ret
\name\()_end:
.section .xdata,"dr"
.balign 4
\name\()_info:
.byte 25,\name\()_setup-\name,5,0x25
.byte 14,0x34,12,0,10,0x23,5,0x92,1,0x50,0,0
.rva cookie_wrapper
.long 72
.section .pdata,"dr"
.rva \name,\name\()_end,\name\()_info
.endm
stack_buffer guarded_alloca,0
stack_buffer repeated_alloca,1
stack_buffer copied_alloca,2

.text
.p2align 4
.globl inline_alloca
inline_alloca:
push %rbp
sub $80,%rsp
lea 32(%rsp),%rbp
mov %rbx,64(%rbp)
mov fixture_cookie(%rip),%rax
.byte 0x48,0x33,0xc5
mov %rax,40(%rbp)
inline_setup:
test %edx,%edx
je inline_exit
mov (%rsp),%eax
sub $128,%rsp
lea 32(%rsp),%rbx
mov (%rbx),%eax
test %eax,%eax
cmovne %edx,%eax
not %eax
setne %al
mov %rbx,%rcx
call inline_use
inline_exit:
mov 40(%rbp),%rcx
xor %rbp,%rcx
call cookie_compare
mov 64(%rbp),%rbx
lea 48(%rbp),%rsp
pop %rbp
ret
inline_end:
.seh_proc inline_use
inline_use:
.seh_endprologue
xor %eax,%eax
ret
.seh_endproc
.p2align 4
.seh_proc inline_wrapper
inline_wrapper:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 56(%r9),%r8
.byte 0x48,0x8b,0xca,0x49,0x8b,0xd1
call mask_first
mov $1,%eax
add $40,%rsp
ret
.seh_endproc
.p2align 4
.globl mask_first
.seh_proc mask_first
mask_first:
.byte 0x40,0x53
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.byte 0x45,0x8b,0x18,0x48,0x8b,0xda,0x41,0x83,0xe3,0xf8,0x4c,0x8b,0xc9
.byte 0x41,0xf6,0x00,0x04,0x4c,0x8b,0xd1,0x74,0x13,0x41,0x8b,0x40,0x08,0x4d,0x63
.byte 0x50,0x04,0xf7,0xd8,0x4c,0x03,0xd1,0x48,0x63,0xc8,0x4c,0x23,0xd1,0x49,0x63
.byte 0xc3,0x4a,0x8b,0x14,0x10,0x48,0x8b,0x43,0x10,0x8b,0x48,0x08,0x48,0x03,0x4b
.byte 0x08,0xf6,0x41,0x03,0x0f,0x74,0x0c,0x0f,0xb6,0x41,0x03,0x83,0xe0,0xf0,0x48
.byte 0x98,0x4c,0x03,0xc8,0x4c,0x33,0xca,0x49,0x8b,0xc9,0x48,0x83,0xc4,0x20,0x5b,0xe9
.long cookie_compare - . - 4
.seh_endproc
.section .xdata,"dr"
.balign 4
inline_info:
.byte 25,inline_setup-inline_alloca,5,0x25
.byte 14,0x34,12,0,10,0x23,5,0x92,1,0x50,0,0
.rva inline_wrapper
.long 72
.section .pdata,"dr"
.rva inline_alloca,inline_end,inline_info
"#,
    )
    .unwrap();
    assembly_image(dir, "cookie")
}

#[test]
fn dynamic_cookie_regions_require_checked_size_and_anchored_return() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let bytes = cookie_tail_fixture(tmp.path());
    let a = Analyzer::new(&bytes).unwrap();
    let file = |at| {
        let s = a.map().headers.section(at).unwrap();
        (s.file_offset + at - s.rva) as usize
    };
    for name in ["guarded_alloca", "repeated_alloca", "copied_alloca"] {
        let pc = entry(&a, name);
        let owner = a.map().lookup(pc).unwrap();
        assert!(owner.unwind.is_none());
        let row = owner.range;
        let mut errors = vec![];
        let result = RangeCompiler::new(&a)
            .unwrap()
            .compile_traced(pc, |s, e| errors.push((s, format!("{e:#}"))));
        let Ok(CompiledRange::Regions(body)) = result else {
            panic!("{name} {errors:?}")
        };
        assert_eq!(body.fragment.runtime.unwrap().unwind_rva, row.unwind_rva);
        assert_eq!(body.fragment.retained, 0);
        assert_eq!(
            body.fragment.end_rva - body.fragment.begin_rva,
            row.end_rva - pc
        );
        assert!(body.fragment.begin_rva >= a.map().headers.image_size);
        body.ssa.verify().unwrap();
        let end = row.end_rva;
        let reject = |at, value| {
            let mut changed = bytes.clone();
            assert_ne!(changed[file(at)], value);
            changed[file(at)] = value;
            let image = Analyzer::new(&changed).unwrap();
            assert!(
                RangeCompiler::new(&image).unwrap().compile(pc).is_err(),
                "{name} accepted change at {at:#x}"
            );
        };
        // Bias metadata, LEA displacement, home store, cookie store, JE,
        // allocation alignment, probe body, pointer, cookie load, restore, release.
        for (at, value) in [
            (row.unwind_rva + 9, 0x33),
            (pc + 9, 48),
            (pc + 13, 56),
            (pc + 27, 32),
            (pc + 41, 0x75),
            (entry(&a, "prefix_probe") + 7, 0x40),
            (end - 34, 48),
            (end - 19, 32),
            (end - 7, 56),
            (end - 3, 40),
        ] {
            reject(at, value);
        }
        // A taken zero-size edge cannot jump straight to the mix or the
        // restoration sequence, even though both are valid instructions.
        let skip = bytes[file(pc + 42)];
        assert_eq!(pc + 43 + u32::from(skip), end - 22);
        reject(pc + 42, skip + 4);
        reject(pc + 42, skip + 12);
        let find = |seq: &[u8]| {
            let src = &bytes[file(pc)..file(end)];
            pc + src.windows(seq.len()).position(|w| w == seq).unwrap() as u32
        };
        reject(find(&[0xc7, 0x03, 0xcc, 0xcc, 0, 0]) + 1, 0x00);
        if name == "copied_alloca" {
            reject(find(&[0x48, 0x83, 0xe1, 0xf0]) + 3, 0xf8);
            reject(find(&[0x48, 0x2b, 0xe1]) + 2, 0xe2);
            reject(find(&[0x48, 0x8b, 0xc1, 0xe8]) + 2, 0xc2);
        } else {
            reject(find(&[0x48, 0x83, 0xe0, 0xf0]) + 3, 0xf8);
            reject(find(&[0x48, 0x2b, 0xe0]) + 2, 0xe1);
        }
    }
}

#[test]
fn inline_stack_probe_requires_an_intact_frame_and_both_touches() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let bytes = cookie_tail_fixture(tmp.path());
    let a = Analyzer::new(&bytes).unwrap();
    let pc = entry(&a, "inline_alloca");
    let owner = a.map().lookup(pc).unwrap();
    assert!(owner.unwind.is_none());
    let row = owner.range;
    let file = |at| {
        let s = a.map().headers.section(at).unwrap();
        (s.file_offset + at - s.rva) as usize
    };
    let mut trace = vec![];
    let result = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
    let Ok(CompiledRange::Regions(body)) = result else {
        panic!("{trace:?}")
    };
    assert_eq!(body.fragment.runtime.unwrap().unwind_rva, row.unwind_rva);
    assert_eq!(body.fragment.retained, 0);
    assert!(body.fragment.begin_rva >= a.map().headers.image_size);
    body.ssa.verify().unwrap();
    let source = &bytes[file(pc)..file(row.end_rva)];
    let sub = pc
        + source
            .windows(4)
            .position(|w| w == [0x48, 0x81, 0xec, 128])
            .unwrap() as u32;
    let helper = entry(&a, "mask_first");
    for (at, value) in [
        (helper + 15, 0xfc),
        (helper + 94, 0xe8),
        (row.unwind_rva + 9, 0x33),
        (pc + 9, 48),
        (sub - 4, 3),    // branch directly to the subtraction
        (sub - 3, 0x89), // write instead of touching the old RSP
        (sub + 3, 0),
        (sub + 3, 120),
        (sub + 4, 0x10),
        (sub + 11, 24), // address inside the outgoing area
        (sub + 12, 0x89),
        (sub + 13, 0x01), // write or read from another base
        (row.end_rva - 3, 32),
    ] {
        let mut changed = bytes.clone();
        assert_ne!(changed[file(at)], value);
        changed[file(at)] = value;
        let image = Analyzer::new(&changed).unwrap();
        assert!(
            RangeCompiler::new(&image).unwrap().compile(pc).is_err(),
            "accepted {at:#x}"
        );
    }
}

#[test]
fn relocated_tail_checks_cookie_and_release() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let bytes = cookie_tail_fixture(tmp.path());
    let a = Analyzer::new(&bytes).unwrap();
    let caller = entry(&a, "tail_to_cookie");
    let target = entry(&a, "standalone_cookie");
    let row = a.map().lookup(target).unwrap().range;
    let sec = a.map().headers.section(target).unwrap();
    let at = |pc| (sec.file_offset + pc - sec.rva) as usize;
    for scheduled in [false, true] {
        let mut image = bytes.clone();
        if scheduled {
            // End SizeOfProlog at the stack allocation, before the GS store.
            let x = a.map().headers.section(row.unwind_rva).unwrap();
            image[(x.file_offset + row.unwind_rva - x.rva + 1) as usize] = 4;
        }
        let check = |data: &[u8]| {
            let analyzer = Analyzer::new(data).unwrap();
            let mut trace = vec![];
            let result = RangeCompiler::new(&analyzer)
                .unwrap()
                .compile_traced(caller, |_, e| trace.push(format!("{e:#}")));
            (result, trace)
        };
        let (result, trace) = check(&image);
        let Ok(CompiledRange::Fixed(body)) = result else {
            panic!("scheduled {scheduled} {trace:?}")
        };
        assert_eq!(body.tails.len(), 1);
        assert_eq!(body.tails[0].target_rva, target);
        assert_eq!(body.tails[0].extended_frames, [target]);
        for (pc, expected, bad) in [(target + 18, 48, 40), (row.end_rva - 2, 72, 64)] {
            let mut broken = image.clone();
            assert_eq!(broken[at(pc)], expected);
            broken[at(pc)] = bad;
            assert!(
                check(&broken).0.is_err(),
                "accepted invalid byte at {pc:#x}"
            );
        }
    }
}

#[test]
fn joined_cookie_handler_preserves_record_and_checks_source() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let bytes = cookie_tail_fixture(dir);
    let a = Analyzer::new(&bytes).unwrap();
    let delayed = entry(&a, "delayed_cookie");
    let mut errors = vec![];
    let compiled = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(delayed, |_, e| errors.push(e.to_string()));
    assert!(
        matches!(compiled, Ok(CompiledRange::Regions(_))),
        "{errors:?}"
    );
    // Cookie displacement, skipped save, RBX displacement and non-NOP gap.
    for (offset, replacement) in [(18, 40), (22, 6), (28, 32), (38, 0xcc)] {
        let sec = a.map().headers.section(delayed).unwrap();
        let mut mutated = bytes.clone();
        mutated[(sec.file_offset + delayed - sec.rva + offset) as usize] = replacement;
        let changed = Analyzer::new(&mutated).unwrap();
        assert!(
            RangeCompiler::new(&changed)
                .unwrap()
                .compile(delayed)
                .is_err(),
            "offset {offset}"
        );
    }
    let single = entry(&a, "standalone_cookie");
    let row = a.map().lookup(single).unwrap().range;
    // Older x64 builds add the image base into RCX and use BND
    // branches. Keep the same cookie, handler and failure target.
    let compare = entry(&a, "cookie_compare");
    let sec = a.map().headers.section(compare).unwrap();
    let at = (sec.file_offset + compare - sec.rva) as usize;
    let mut legacy = bytes.clone();
    legacy[at - 34..at - 6].copy_from_slice(&[
        0x48, 0x03, 0x4b, 0x08, 0xf6, 0x41, 0x03, 0x0f, 0x74, 0x0a, 0x0f, 0xb6, 0x41, 0x03, 0x83,
        0xe0, 0xf0, 0x4c, 0x03, 0xc8, 0x4c, 0x33, 0xca, 0x49, 0x8b, 0xc9, 0x5b, 0xe9,
    ]);
    legacy[at - 6..at].copy_from_slice(&[2, 0, 0, 0, 0xcc, 0xcc]);
    // Verify placement with the ordinary comparison entry first. The
    // BND comparator below has no independently declared runtime range.
    let compact = Analyzer::new(&legacy).unwrap();
    assert!(matches!(
        RangeCompiler::new(&compact).unwrap().compile(single),
        Ok(CompiledRange::Regions(_))
    ));
    legacy[at + 7..at + 33].copy_from_slice(&[
        0xf2, 0x75, 0x12, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1, 0xff, 0xff, 0xf2, 0x75, 0x02,
        0xf2, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9, 0, 0, 0, 0,
    ]);
    let alt = Analyzer::new(&legacy).unwrap();
    assert_eq!(
        alt.cookie_handler(row).unwrap().cookie_rva,
        a.cookie_handler(row).unwrap().cookie_rva
    );
    assert_eq!(alt.cookie_handler(row).unwrap().slot, 48);
    for i in (at - 34..at - 6).chain(at + 7..at + 29) {
        let mut broken = legacy.clone();
        broken[i] ^= 1;
        assert!(
            Analyzer::new(&broken).unwrap().cookie_handler(row).is_err(),
            "{i}"
        );
    }
    let mut forwarded = bytes.clone();
    let sec = a.map().headers.section(row.unwind_rva).unwrap();
    let pos = (sec.file_offset + row.unwind_rva - sec.rva + 8) as usize;
    let thunk = entry(&a, "cookie_forward");
    forwarded[pos..pos + 4].copy_from_slice(&thunk.to_le_bytes());
    let copy = Analyzer::new(&forwarded).unwrap();
    assert_eq!(
        copy.forwarding_end(thunk).unwrap(),
        entry(&a, "cookie_wrapper")
    );
    assert_eq!(copy.cookie_handler(row).unwrap().handler_rva, thunk);
    assert!(RangeCompiler::new(&copy).unwrap().compile(single).is_ok());
    let sec = a.map().headers.section(thunk).unwrap();
    let displacement = (sec.file_offset + thunk - sec.rva + 1) as usize;
    forwarded[displacement..displacement + 4].copy_from_slice(&(-5i32).to_le_bytes());
    assert!(
        Analyzer::new(&forwarded)
            .unwrap()
            .cookie_handler(row)
            .is_err()
    );
    let mut errors = vec![];
    let CompiledRange::Regions(body) = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(single, |_, e| errors.push(e.to_string()))
        .unwrap_or_else(|e| panic!("{errors:?} {e}"))
    else {
        panic!("expected standalone cookie")
    };
    assert_eq!(
        body.fragment.runtime.unwrap().unwind_rva,
        a.map().lookup(single).unwrap().range.unwind_rva
    );
    let mut damaged = bytes.clone();
    let sec = a.map().headers.section(single).unwrap();
    damaged[(sec.file_offset + single - sec.rva + 18) as usize] = 40;
    let bad = Analyzer::new(&damaged).unwrap();
    assert!(RangeCompiler::new(&bad).unwrap().compile(single).is_err());
    let root = entry(&a, "guarded_root");
    let record = a.map().lookup(root).unwrap().range;
    let proot = a.map().lookup(entry(&a, "probe_cookie")).unwrap().range;
    let mut trace = Vec::new();
    let CompiledRange::Joined(probed) = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(proot.end_rva, |s, e| trace.push((s, e.to_string())))
        .unwrap_or_else(|e| panic!("{trace:?} {e}"))
    else {
        panic!("expected joined probe")
    };
    let probe = entry(&a, "prefix_probe");
    let mut prefixed = bytes.clone();
    let section = a.map().headers.section(proot.begin_rva).unwrap();
    let call = a.at(proot.begin_rva).unwrap().blocks[0]
        .instructions
        .last()
        .unwrap()
        .rva;
    let start = (section.file_offset + call - section.rva + 1) as usize;
    prefixed[start..start + 4].copy_from_slice(&(probe as i32 - call as i32 - 5).to_le_bytes());
    let bnd = Analyzer::new(&prefixed).unwrap();
    let mut why = vec![];
    assert!(
        matches!(
            RangeCompiler::new(&bnd)
                .unwrap()
                .compile_traced(proot.end_rva, |_, e| why.push(e.to_string())),
            Ok(CompiledRange::Joined(_))
        ),
        "{why:?}"
    );
    for offset in [0, 40, 42, 63, 65, 79, 80] {
        let mut broken = prefixed.clone();
        broken[(section.file_offset + probe - section.rva + offset) as usize] ^= 1;
        let bad = Analyzer::new(&broken).unwrap();
        assert!(
            RangeCompiler::new(&bad)
                .unwrap()
                .compile(proot.end_rva)
                .is_err()
        );
    }
    assert_eq!(probed.body.frame.allocation, 8192);
    assert_eq!(probed.body.frame.frame_pointer, Some(-7944));
    let alias = a.map().lookup(entry(&a, "alias_probe")).unwrap().range;
    let mut why = vec![];
    let CompiledRange::Joined(checked) = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(alias.end_rva, |s, e| why.push((s, e.to_string())))
        .unwrap_or_else(|e| panic!("{why:?} {e}"))
    else {
        panic!("expected joined GS frame with working RBP")
    };
    assert_eq!(checked.body.frame.frame_pointer, Some(-8));
    assert_eq!(checked.body.frame.allocation, 8192);
    let section = a.map().headers.section(alias.begin_rva).unwrap();
    // An incorrect size or cookie displacement breaks the setup proof.
    for (rva, expected, wrong) in [
        (alias.begin_rva + 6, 0x20, 0x10),
        (alias.end_rva - 1, 0xf0, 0xe8),
    ] {
        let mut bad = bytes.clone();
        let at = (section.file_offset + rva - section.rva) as usize;
        assert_eq!(bad[at], expected);
        bad[at] = wrong;
        let image = Analyzer::new(&bad).unwrap();
        assert!(
            RangeCompiler::new(&image)
                .unwrap()
                .compile(alias.end_rva)
                .is_err()
        );
    }
    let cookie = a.cookie_handler(record).unwrap();
    assert_eq!(cookie.slot, 48);
    let child = record.end_rva;
    let mut trace = vec![];
    let CompiledRange::Joined(group) = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(child, |s, e| trace.push((s, e.to_string())))
        .unwrap_or_else(|e| panic!("{trace:?} {e}"))
    else {
        panic!("expected joined cookie frame")
    };
    let (graph, resumes) = a.chained_graph_with_resumes(&group.sources).unwrap();
    assert_eq!(resumes.len(), 3);
    for &resume in &resumes {
        let trap = graph.blocks.iter().find(|b| b.end_rva == resume).unwrap();
        assert!(trap.edges.is_empty());
        assert_eq!(
            group.body.fragment.bytes[(resume - root - 1) as usize],
            0xcc
        );
    }
    let reload = *resumes.iter().nth(1).unwrap();
    let rejoin = graph.blocks.iter().find(|b| b.begin_rva == reload).unwrap();
    assert_eq!(rejoin.end_rva, reload + 5);
    assert!(
        rejoin
            .edges
            .iter()
            .any(|e| e.target_rva == Some(i64::from(reload + 5)))
    );
    // Same length, but the resumed path would change RSP at the merge.
    let mut broken = bytes.clone();
    let sec = a.map().headers.section(reload).unwrap();
    let index = (sec.file_offset + reload - sec.rva) as usize;
    broken[index..index + 5].copy_from_slice(&[0x48, 0x83, 0xec, 8, 0x90]);
    let invalid = Analyzer::new(&broken).unwrap();
    let mut errors = Vec::new();
    assert!(
        RangeCompiler::new(&invalid)
            .unwrap()
            .compile_traced(child, |_, e| errors.push(e.to_string()))
            .is_err()
    );
    assert!(
        errors.iter().any(|s| s == "inconsistent joined RSP"),
        "{errors:?}"
    );
    assert_eq!(group.runtime[0].unwind_rva, record.unwind_rva);
    assert_eq!(&group.xdata[16..20], &record.unwind_rva.to_le_bytes());
    for (pc, mask) in [
        (record.unwind_rva + 12, 8),
        (cookie.handler_rva + 19, 1),
        (root + 7, 8),
        (root + 18, 8),
        (record.unwind_rva + 12, 4),
    ] {
        let mut changed = bytes.clone();
        let sec = a.map().headers.section(pc).unwrap();
        changed[(sec.file_offset + pc - sec.rva) as usize] ^= mask;
        let bad = Analyzer::new(&changed).unwrap();
        assert!(
            RangeCompiler::new(&bad).unwrap().compile(child).is_err(),
            "accepted mutation at {pc:x}"
        );
    }
}

#[test]
fn joined_stack_origins_require_agreement_and_disjoint_writes() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("origins.s"),
        r#"
.text
.globl origin_root
origin_root:
push %rbp
sub $80,%rsp
origin_alloc:
lea 88(%rsp),%rax
mov %rax,%r10
test %ecx,%ecx
jz origin_loop
lea 88(%rsp),%r10
origin_loop:
dec %ecx
jnz origin_loop
origin_child:
mov %rbx,-56(%r10)
first_save:
lea 16(%rsp),%r11
movups %xmm0,32(%r11)
movslq %ecx,%r8
mov %rsi,-48(%r10)
last_save:
mov 40(%rsp),%rsi
mov 32(%rsp),%rbx
lea 80(%rsp),%r11
mov %r11,%rsp
pop %rbp
ret
origin_end:
.section .xdata,"dr"
.balign 4
origin_owner:
.byte 1,origin_alloc-origin_root,2,0,origin_alloc-origin_root,0x92,1,0x50
origin_secondary:
.byte 33,last_save-origin_child,4,0,last_save-origin_child,0x64,5,0,first_save-origin_child,0x34,4,0
.rva origin_root,origin_child,origin_owner
.section .pdata,"dr"
.rva origin_root,origin_child,origin_owner
.rva origin_child,origin_end,origin_secondary
"#,
    )
    .unwrap();
    let data = assembly_image(dir, "origins");
    let a = Analyzer::new(&data).unwrap();
    let root = entry(&a, "origin_root");
    let child = a.map().lookup(root).unwrap().range.end_rva;
    let mut trace = vec![];
    let body = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(child, |_, e| trace.push(e.to_string()))
        .unwrap_or_else(|e| panic!("{trace:?} {e}"));
    assert!(matches!(body, CompiledRange::Joined(_)));
    let sec = a.map().headers.section(root).unwrap();
    let start = (sec.file_offset + root - sec.rva) as usize;
    let end = start + (a.map().lookup(child).unwrap().range.end_rva - root) as usize;
    assert_eq!(data[end - 6], 80);
    for (offset, byte, expected) in [
        (end - 6, 72, "unproven joined stack release"),
        (end - 2, 0x5b, "unmatched joined pop"),
    ] {
        let mut malformed = data.clone();
        malformed[offset] = byte;
        let a = Analyzer::new(&malformed).unwrap();
        let mut errors = vec![];
        assert!(
            RangeCompiler::new(&a)
                .unwrap()
                .compile_traced(child, |_, e| errors.push(e.to_string()))
                .is_err()
        );
        assert!(errors.iter().any(|e| e == expected), "{errors:?}");
    }
    let at = start + (child - root) as usize;
    // A conflicting predecessor, a partial write to the address register,
    // a 16-byte store overlapping a save, and a partial pending-save clobber.
    for (offset, patch, reason) in [
        (at - 5, &[80u8][..], "chained save disagrees with unwind"),
        (
            at + 14,
            &[0x41, 0xb2, 0][..],
            "chained save disagrees with unwind",
        ),
        (at + 13, &[24u8][..], "unverified interleaved instruction"),
        (
            at + 14,
            &[0x40, 0xb6, 0][..],
            "unverified interleaved instruction",
        ),
    ] {
        let mut bad = data.clone();
        bad[offset..offset + patch.len()].copy_from_slice(patch);
        let a = Analyzer::new(&bad).unwrap();
        let mut errors = vec![];
        assert!(
            RangeCompiler::new(&a)
                .unwrap()
                .compile_traced(child, |_, e| errors.push(e.to_string()))
                .is_err()
        );
        assert!(
            errors.iter().any(|e| e == reason),
            "{errors:?} at {offset:x}"
        );
    }
}

#[test]
fn source_placement_preserves_observed_return_pc() {
    use volcanica::codegen::framed::RangeCompiler;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#"
.text
.globl report_pc
.seh_proc report_pc
report_pc:
.seh_endprologue
mov %r9,%rax
ret
.seh_endproc
.globl pc_caller
.seh_proc pc_caller
pc_caller:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
nop
call observe_pc
.globl expected_pc
expected_pc:
add $40,%rsp
ret
.seh_endproc
"#,
    );
    for (name, op) in [
        ("observe_pc", "mov 40(%rsp),%r9"),
        ("partial_pc", "mov 40(%rsp),%r9d"),
        ("overwrite_pc", "mov 40(%rsp),%r9\nmov %rcx,40(%rsp)"),
        ("second_pc", "mov 40(%rsp),%r9\nmov 40(%rsp),%rax"),
        ("undeclared_pc", "mov 40(%rsp),%r9\nmov 80(%rsp),%rdx"),
    ] {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{FRAME}\n.seh_endprologue\n{op}\ncall report_pc\nadd $40,%rsp\nret\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("pc.s"), asm).unwrap();
    fs::write(dir.join("pc.c"),"extern char expected_pc; extern void *pc_caller(void); int main(void){return pc_caller()!=&expected_pc;}").unwrap();
    gcc(
        dir,
        &["pc.c", "pc.s", "-Wl,--export-all-symbols", "-o", "pc.exe"],
    );
    run(dir, &dir.join("pc.exe"), &[]);
    let file = fs::read(dir.join("pc.exe")).unwrap();
    let a = Analyzer::new(&file).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let base = a.map().headers.preferred_base;
    let stable = compiler.stable_placement(&file, base).unwrap();
    let start = entry(&a, "observe_pc");
    assert!(compiler.compile(start).is_err());
    let product = stable.compile(start).unwrap();
    assert_eq!(product.return_read(), start + 4);
    assert_eq!(product.instruction_count(), 5);
    let offset = |rva| {
        let section = a.map().headers.section(rva).unwrap();
        (section.file_offset + rva - section.rva) as usize
    };
    let mut emitted = file.clone();
    let pos = offset(start);
    emitted[pos..pos + product.bytes().len()].copy_from_slice(product.bytes());
    compiler.stable_placement(&emitted, base).unwrap();
    fs::write(dir.join("emitted.exe"), &emitted).unwrap();
    run(dir, &dir.join("emitted.exe"), &[]);
    for name in ["partial_pc", "overwrite_pc", "second_pc", "undeclared_pc"] {
        assert!(stable.compile(entry(&a, name)).is_err(), "{name}");
    }
    assert!(compiler.stable_placement(&file, base + 65536).is_err());
    let end = entry(&a, "expected_pc");
    let pos = offset(end - 6);
    assert_eq!(&emitted[pos..pos + 2], &[0x90, 0xe8]);
    emitted[pos] = 0xe8;
    emitted[pos + 1..pos + 5].copy_from_slice(&(start as i32 - (end - 1) as i32).to_le_bytes());
    emitted[pos + 5] = 0x90;
    let call = volcanica::x64::decode_typed(&emitted[pos..], end - 6).unwrap();
    assert_eq!(call.direct_target(), Some(i64::from(start)));
    assert!(compiler.stable_placement(&emitted, base).is_err());
}

#[test]
fn delayed_home_save_requires_matching_state_on_both_paths() {
    use volcanica::codegen::framed::RangeCompiler;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    for (id, pre, target) in [
        ("valid", "mov %ecx,%eax", "1f"),
        ("clobber", "mov %ecx,%ebx", "1f"),
        ("skip", "mov %ecx,%eax", "2f"),
    ] {
        writeln!(
            asm,
            r#"
.globl late_{id}
.seh_proc late_{id}
late_{id}:
sub $40,%rsp
.seh_stackalloc 40
test %edx,%edx
je {target}
{pre}
1: mov %rbx,48(%rsp)
.seh_savereg %rbx,48
.seh_endprologue
2: mov %ecx,%ebx
mov %ebx,%eax
mov 48(%rsp),%rbx
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    for (id, pre, target, slot, restore) in [
        (
            "mixed",
            "movaps %xmm0,%xmm1",
            "1f",
            32,
            "movaps 32(%rsp),%xmm6",
        ),
        (
            "xclobber",
            "movaps %xmm0,%xmm6",
            "1f",
            32,
            "movaps 32(%rsp),%xmm6",
        ),
        (
            "xskip",
            "movaps %xmm0,%xmm1",
            "2f",
            32,
            "movaps 32(%rsp),%xmm6",
        ),
        (
            "xslot",
            "movaps %xmm0,%xmm1",
            "1f",
            16,
            "movaps 32(%rsp),%xmm6",
        ),
        ("xrestore", "movaps %xmm0,%xmm1", "1f", 32, "nop"),
    ] {
        writeln!(
            asm,
            r#"
.globl late_{id}
.seh_proc late_{id}
late_{id}:
sub $56,%rsp
.seh_stackalloc 56
mov %rbx,64(%rsp)
.seh_savereg %rbx,64
test %edx,%edx
je {target}
{pre}
1: movaps %xmm6,{slot}(%rsp)
.seh_savexmm %xmm6,32
.seh_endprologue
2: movaps %xmm0,%xmm6
mov %ecx,%ebx
mov %ebx,%eax
{restore}
mov 64(%rsp),%rbx
add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    for (id, early, body, restore) in [
        (
            "local",
            "xor %eax,%eax",
            "mov %ecx,%ebx",
            "mov 32(%rsp),%rbx",
        ),
        (
            "early_clobber",
            "xor %ebx,%ebx",
            "mov %ecx,%ebx",
            "mov 32(%rsp),%rbx",
        ),
        (
            "overlap",
            "xor %eax,%eax",
            "mov %ecx,36(%rsp)",
            "mov 32(%rsp),%rbx",
        ),
        ("local_missing", "xor %eax,%eax", "mov %ecx,%ebx", "nop"),
        (
            "exposed",
            "xor %eax,%eax",
            "lea 32(%rsp),%rax",
            "mov 32(%rsp),%rbx",
        ),
    ] {
        writeln!(
            asm,
            r#"
.globl late_{id}
.seh_proc late_{id}
late_{id}:
sub $40,%rsp
.seh_stackalloc 40
test %edx,%edx
jne 1f
{early}
add $40,%rsp
ret
1: mov %rbx,32(%rsp)
.seh_savereg %rbx,32
.seh_endprologue
{body}
{restore}
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    for (id, prep) in [
        ("vector_alias", "shufps $0,%xmm0,%xmm0"),
        ("vector_stale", "xor %eax,%eax"),
    ] {
        writeln!(
            asm,
            r#"
.globl late_{id}
.seh_proc late_{id}
late_{id}:
mov %rsp,%rax
sub $56,%rsp
.seh_stackalloc 56
{prep}
movaps %xmm6,-24(%rax)
.seh_savexmm %xmm6,32
.seh_endprologue
mov $42,%eax
movaps %xmm0,%xmm6
movaps 32(%rsp),%xmm6
add $56,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    for (id, disp, intervene) in [
        ("release", -24, ""),
        ("release_bad_slot", -8, ""),
        ("release_clobber", -24, "xor %r11d,%r11d"),
        ("release_stale", -24, "xorps %xmm6,%xmm6"),
    ] {
        writeln!(
            asm,
            r#"
.globl late_{id}
.seh_proc late_{id}
late_{id}:
sub $56,%rsp
.seh_stackalloc 56
movaps %xmm6,32(%rsp)
.seh_savexmm %xmm6,32
.seh_endprologue
movaps %xmm0,%xmm6
lea 56(%rsp),%r11
movaps {disp}(%r11),%xmm6
{intervene}
mov %r11,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("late.s"), asm).unwrap();
    let data = assembly_image(dir, "late");
    let a = Analyzer::new(&data).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (id, expected) in [
        ("late_valid", true),
        ("late_clobber", false),
        ("late_skip", false),
        ("late_mixed", true),
        ("late_xclobber", false),
        ("late_xskip", false),
        ("late_xslot", false),
        ("late_xrestore", false),
        ("late_local", true),
        ("late_early_clobber", false),
        ("late_overlap", false),
        ("late_local_missing", false),
        ("late_exposed", false),
        ("late_vector_alias", true),
        ("late_vector_stale", false),
        ("late_release", true),
        ("late_release_bad_slot", false),
        ("late_release_clobber", false),
        ("late_release_stale", false),
    ] {
        let mut reasons = vec![];
        let ok = compiler
            .compile_traced(entry(&a, id), |_, e| reasons.push(e.to_string()))
            .is_ok();
        assert_eq!(ok, expected, "{id}: {reasons:?}");
    }
}

#[test]
fn fh3_rebases_only_the_owner_state_map() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("cleanup.s"), r#"
.text
.p2align 4
.globl owner
.seh_proc owner
owner:
push %rbp
.seh_pushreg %rbp
sub $48,%rsp
.seh_stackalloc 48
lea 48(%rsp),%rbp
.seh_setframe %rbp,48
.seh_endprologue
.seh_handler adapter,@unwind,@except
movq $-2,-8(%rbp)
live:
mov %ecx,%eax
done:
add $48,%rsp
pop %rbp
ret
owner_end:
.seh_handlerdata
.rva info
.text
.seh_endproc
.p2align 4
.globl switched
.seh_proc switched
switched:
push %rbp
.seh_pushreg %rbp
sub $48,%rsp
.seh_stackalloc 48
lea 48(%rsp),%rbp
.seh_setframe %rbp,48
.seh_endprologue
.seh_handler adapter,@unwind,@except
movq $-2,-8(%rbp)
cmpq $1,%rcx
ja fallback
lea table(%rip),%r11
movslq (%r11,%rcx,4),%rax
add %r11,%rax
jmp *%rax
zero: xor %eax,%eax
jmp finish
one: xor %ecx,%ecx
call switched
jmp finish
fallback: mov $-1,%eax
finish:
add $48,%rsp
pop %rbp
ret
.balign 4
table:
.long zero-table,one-table
.seh_handlerdata
.rva switch_info
.text
.seh_endproc
.p2align 4
.globl adapter
.seh_proc adapter
adapter:
.byte 0x48,0x8b,0xc4,0x48,0x89,0x58,0x10,0x48,0x89,0x68,0x18,0x48,0x89,0x70,0x20,0x57,0x48,0x83,0xec,0x40,0x49,0x8b,0x59,0x08,0x49,0x8b,0xf9,0x49,0x8b,0xf0,0x48,0x89,0x50,0x08,0x48,0x8b,0xe9
call tls_stub
.byte 0x48,0x89,0x58,0x60,0x48,0x8b,0x5d,0x38
call tls_stub
.byte 0x48,0x89,0x58,0x68
call tls_stub
.byte 0x48,0x8b,0x4f,0x38,0x4c,0x8b,0xcf,0x4c,0x8b,0xc6,0x8b,0x11,0x48,0x8b,0xcd,0x48,0x03,0x50,0x60,0x33,0xc0,0x88,0x44,0x24,0x38,0x48,0x89,0x44,0x24,0x30,0x89,0x44,0x24,0x28,0x48,0x89,0x54,0x24,0x20,0x48,0x8d,0x54,0x24,0x50
call dispatcher
.byte 0x48,0x8b,0x5c,0x24,0x58,0x48,0x8b,0x6c,0x24,0x60,0x48,0x8b,0x74,0x24,0x68,0x48,0x83,0xc4,0x40,0x5f,0xc3
.seh_endproc
.p2align 4
.seh_proc tls_stub
tls_stub:
.seh_endprologue
ret
.seh_endproc
.p2align 4
.seh_proc dispatcher
dispatcher:
.seh_endprologue
ret
.seh_endproc
.section .rdata,"dr"
.balign 4
.globl info,ipmap,actions
info:
.long 0x19930522,1
.rva actions
.long 0,0,3
.rva ipmap
.long 40,0,1
actions:
.long -1
.rva dispatcher
ipmap:
.rva owner
.long -1
.rva live+1
.long 0
.rva owner_end
.long -1
switch_info:
.long 0x19930522,1
.rva actions
.long 0,0,3
.rva switch_ips
.long 40,0,1
switch_ips:
.rva switched
.long -1
.rva zero+1
.long 0
.rva one
.long -1
"#).unwrap();
    let bytes = assembly_image(dir, "cleanup");
    let a = Analyzer::new(&bytes).unwrap();
    let switched = entry(&a, "switched");
    let row = a.map().lookup(switched).unwrap().range;
    assert!(a.relative_eh_graph(row).is_err());
    let mut trace = vec![];
    let Ok(CompiledRange::Regions(body)) = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(switched, |_, e| trace.push(e.to_string()))
    else {
        panic!("{trace:?}")
    };
    let fragment = body.fragment;
    assert!(
        fragment
            .references
            .iter()
            .any(|r| r.kind == "local" && r.target_rva == fragment.begin_rva)
    );
    let metadata = fragment.pending_unwind.as_ref().unwrap();
    let table = fragment.bytes.len() - 8;
    for (i, bias) in [(0, 1), (1, 0)] {
        let offset = table + i * 4;
        let rel = i32::from_le_bytes(fragment.bytes[offset..offset + 4].try_into().unwrap());
        let case = (fragment.begin_rva + table as u32)
            .checked_add_signed(rel)
            .unwrap();
        let ip = metadata.len() - 16 + i * 8;
        assert_eq!(metadata[ip..ip + 4], (case + bias).to_le_bytes());
    }
    // A duplicate case leaves the other state unreachable. The state
    // map cannot supply an independent edge to rescue the proof.
    let mut missing = bytes.clone();
    let section = a.map().headers.section(switched).unwrap();
    let off = (section.file_offset + row.end_rva - section.rva - 8) as usize;
    missing.copy_within(off..off + 4, off + 4);
    let bad = Analyzer::new(&missing).unwrap();
    assert!(RangeCompiler::new(&bad).unwrap().compile(switched).is_err());
    let pc = entry(&a, "owner");
    let mut errors = vec![];
    let result = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(pc, |_, err| errors.push(err.to_string()));
    let Ok(CompiledRange::Regions(body)) = result else {
        panic!("{errors:?}")
    };
    let f = body.fragment;
    let base = f.pending_unwind_rva.unwrap();
    assert!(f.pdata().is_none());
    assert_eq!(f.bind_unwind(base).unwrap().unwind_rva, base);
    assert!(f.bind_unwind(base + 4).is_err());
    let data = f.pending_unwind.unwrap();
    let off = data.len() - 64;
    let at = |i: usize| u32::from_le_bytes(data[i..i + 4].try_into().unwrap());
    assert_eq!(at(off - 4), base + off as u32);
    let read_source = |r: u32| {
        let s = a.map().headers.section(r).unwrap();
        let i = (s.file_offset + r - s.rva) as usize;
        u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap())
    };
    let info = read_source(a.map().lookup(pc).unwrap().range.unwind_rva + off as u32 - 4);
    let symbol = |name: &str| match name {
        "actions" => info + 40,
        "ipmap" => info + 48,
        "info" => info,
        _ => entry(&a, name),
    };
    assert_eq!(at(off + 8), symbol("actions"));
    assert_eq!(at(off + 24), base + off as u32 + 40);
    assert_eq!(
        [at(off + 40), at(off + 48), at(off + 56)],
        [f.begin_rva, f.begin_rva + 19, f.end_rva]
    );
    assert_eq!(
        [at(off + 44), at(off + 52), at(off + 60)],
        [u32::MAX, 0, u32::MAX]
    );
    for (name, offset, value) in [
        ("ipmap", 8, pc + 3),
        ("ipmap", 12, 1),
        ("ipmap", 20, 0),
        ("info", 12, 1),
        ("info", 24, symbol("actions")),
        ("actions", 0, 0),
        ("adapter", 0, 0),
    ] {
        let mut damaged = bytes.clone();
        let r = symbol(name) + offset;
        let s = a.map().headers.section(r).unwrap();
        let i = (s.file_offset + r - s.rva) as usize;
        damaged[i..i + 4].copy_from_slice(&value.to_le_bytes());
        let bad = Analyzer::new(&damaged).unwrap();
        assert!(
            bad.relative_eh_graph(bad.map().lookup(pc).unwrap().range)
                .is_err(),
            "{name}+{offset}"
        );
    }
}

#[test]
fn masked_switch_callers_must_write_each_stack_argument() {
    use volcanica::codegen::framed::CallerIndex;
    let temp = tempfile::tempdir().unwrap();
    for (mask, second, expected) in [
        ("and $1,%ecx", "mov %rdx,32(%rsp)", None),
        ("and $1,%ecx", "nop", Some("missing outgoing bytes")),
        (
            "nop",
            "mov %rdx,32(%rsp)",
            Some("no independent direct caller"),
        ),
    ] {
        let asm = format!(
            r#"
.text
.globl switch_caller
.seh_proc switch_caller
switch_caller:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
{mask}
lea offsets(%rip),%r10
movslq (%r10,%rcx,4),%rax
add %r10,%rax
jmp *%rax
left:
mov %r8,32(%rsp)
call needs_fifth
jmp done
right:
{second}
call needs_fifth
done:
add $40,%rsp
ret
.seh_endproc
.balign 16,0xcc
.seh_proc needs_fifth
needs_fifth:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
.section .rdata,"dr"
.balign 4
offsets:
.long left-offsets,right-offsets
"#
        );
        fs::write(temp.path().join("cases.s"), asm).unwrap();
        let data = assembly_image(temp.path(), "cases");
        let a = Analyzer::new(&data).unwrap();
        let caller = entry(&a, "switch_caller");
        let callee = a
            .map()
            .functions
            .iter()
            .find(|f| f.range.begin_rva > caller)
            .unwrap()
            .range
            .begin_rva;
        let (proof, body) = CallerIndex::build(&a).unwrap().infer(callee).unwrap();
        assert_eq!(proof.blocker, expected);
        assert_eq!(body.is_some(), expected.is_none());
        if mask != "nop" {
            assert_eq!(proof.callers.len(), 2);
        }
    }
}

#[test]
fn adjacent_landing_requires_a_second_owner_and_an_exact_boundary() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut source = String::from(".section .landing,\"xr\"\n");
    for name in ["first_owner", "second_owner"] {
        source.push_str(&format!(
            ".globl {name}\n.seh_proc {name}\n{name}:\nsub $40,%rsp\n.seh_stackalloc 40\n.seh_endprologue\ncall leaf\nadd $40,%rsp\nret\n.seh_endproc\n"
        ));
    }
    source.push_str(
        r#"
.balign 16,0xcc
.seh_proc preceding
preceding:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.fill 15,1,0x90
add $40,%rsp
ret
.seh_endproc
leaf:
mov %rcx,%rax
int3
ret
"#,
    );
    fs::write(dir.path().join("adjacent.s"), &source).unwrap();
    let bytes = assembly_image(dir.path(), "adjacent");
    let a = Analyzer::new(&bytes).unwrap();
    let first = entry(&a, "first_owner");
    let second = entry(&a, "second_owner");
    let evidence = match RangeCompiler::new(&a).unwrap().compile(first).unwrap() {
        CompiledRange::Fixed(body) => body.landing_evidence,
        CompiledRange::Regions(body) => body.landing_evidence,
        _ => panic!("expected fixed call"),
    };
    let proof = &evidence[&(first + 4)];
    assert_eq!(proof.target % 16, 8);
    assert_eq!(proof.padding_start, proof.target);
    assert_eq!(proof.corroborating_edge, Some((second, second + 4)));
    // A direct tail can rule out fixed lowering. A compact retry must
    // bind the same call and preserve its position and continuation.
    let adapter = source.replace(
        "call leaf\nadd $40,%rsp\nret",
        "call leaf\nadd $40,%rsp\njmp preceding",
    );
    fs::write(dir.path().join("retry.s"), &adapter).unwrap();
    let image = assembly_image(dir.path(), "retry");
    let a = Analyzer::new(&image).unwrap();
    let owner = entry(&a, "second_owner");
    let mut stages = Vec::new();
    let body = RangeCompiler::new(&a)
        .unwrap()
        .compile_traced(owner, |s, e| stages.push((s, e.to_string())))
        .unwrap();
    let CompiledRange::Independent(body, None) = body else {
        panic!("expected compact lowering {stages:?}")
    };
    assert_eq!(body.calls.len(), 1);
    assert_eq!(body.calls[0].site_rva, owner + 4);
    assert_eq!(body.calls[0].offset, 4);
    assert_eq!(body.calls[0].return_offset, 9);
    assert!(
        stages
            .iter()
            .any(|(_, e)| e == "unverified direct call destination")
    );
    let single = adapter.replacen("call leaf", "call first_owner", 1);
    fs::write(dir.path().join("single.s"), single).unwrap();
    let image = assembly_image(dir.path(), "single");
    let a = Analyzer::new(&image).unwrap();
    let owner = entry(&a, "second_owner");
    assert!(RangeCompiler::new(&a).unwrap().compile(owner).is_err());
    for (ops, expected) in [
        (
            "lock incl 8(%rcx)\nlock decl 8(%rcx)\nsetc %al",
            Some("inc dec"),
        ),
        (
            "lock addq $1,(%rdx)\nlock xaddl %eax,(%rcx)",
            Some("add xadd"),
        ),
        ("lock xaddl %ebx,(%rcx)", None),
        ("lock decl 8(%rcx)\nmov 32(%rsp),%rax", None),
        ("lock incq 40(%rsp)", None),
    ] {
        let variant = adapter.replace("call leaf", &format!("{ops}\ncall leaf"));
        fs::write(dir.path().join("atomic.s"), variant).unwrap();
        let image = assembly_image(dir.path(), "atomic");
        let a = Analyzer::new(&image).unwrap();
        let owner = entry(&a, "second_owner");
        let mut errors = vec![];
        let result = RangeCompiler::new(&a)
            .unwrap()
            .compile_traced(owner, |s, e| errors.push((s, e.to_string())));
        if let Some(expected) = expected {
            let Ok(CompiledRange::Independent(body, _)) = result else {
                panic!("{ops}: {errors:?}")
            };
            let locked: Vec<_> = body
                .fragment
                .instructions
                .iter()
                .filter(|i| i.decoded.modifier == Some("lock"))
                .map(|i| i.decoded.mnemonic)
                .collect();
            assert_eq!(locked.join(" "), expected);
        } else {
            assert!(result.is_err(), "{ops}");
        }
    }
    // A private read preceding a potentially aliasing update can be
    // paired. Reversing the order is the rejected case above.
    let variant = adapter.replace(
        "call leaf",
        "mov 32(%rsp),%rax\nlock decl 8(%rcx)\ncall leaf",
    );
    fs::write(dir.path().join("paired_atomic.s"), variant).unwrap();
    let image = assembly_image(dir.path(), "paired_atomic");
    let a = Analyzer::new(&image).unwrap();
    let owner = entry(&a, "second_owner");
    let CompiledRange::Independent(body, _) =
        RangeCompiler::new(&a).unwrap().compile(owner).unwrap()
    else {
        panic!("expected paired replay")
    };
    let proof = body.memory_equivalence.as_ref().unwrap();
    assert_eq!(proof.reads.len(), 1);
    assert_eq!(proof.reads[&(owner + 4)], 4);
    for (prefix, trap, accepted) in [
        ("", "int3", true),
        ("nop\n", "int3", false),
        ("", "int $4", false),
        ("", "int3\nnop", false),
    ] {
        let variant = adapter.replace(
            "call leaf",
            &format!("call leaf\n{prefix}test %eax,%eax\njne 1f\n{trap}\n1:"),
        );
        fs::write(dir.path().join("breakpoint.s"), variant).unwrap();
        let image = assembly_image(dir.path(), "breakpoint");
        let a = Analyzer::new(&image).unwrap();
        let owner = entry(&a, "second_owner");
        let mut errors = vec![];
        let result = RangeCompiler::new(&a)
            .unwrap()
            .compile_traced(owner, |s, e| errors.push((s, e.to_string())));
        if accepted {
            let Ok(CompiledRange::Independent(body, _)) = result else {
                panic!("expected compact breakpoint {errors:?}")
            };
            assert_eq!(body.fragment.bytes[13], 0xcc);
            assert_eq!(body.fragment.blocks[&(owner + 14)], 14);
            assert!(matches!(
                body.fragment.boundaries.get(&13),
                Some(volcanica::codegen::Boundary::Trap {
                    mnemonic: "int3",
                    vector: Some(3)
                })
            ));
        } else {
            assert!(result.is_err(), "{prefix} {trap} {errors:?}");
        }
    }
    for bad in [
        source.replace("mov %rcx,%rax\nint3\nret", ".fill 15,1,0x66"),
        // The linker can pad the last two bytes to eight. MOVABS needs ten.
        source.replace("mov %rcx,%rax\nint3\nret", ".byte 0x48,0xb8"),
        source.replacen("call leaf", "call first_owner", 1),
        source
            .replace(".fill 15", ".fill 14")
            .replace("leaf:", "nop\nleaf:"),
    ] {
        fs::write(dir.path().join("negative.s"), &bad).unwrap();
        let image = assembly_image(dir.path(), "negative");
        let a = Analyzer::new(&image).unwrap();
        let owner = entry(&a, "second_owner");
        assert!(
            RangeCompiler::new(&a).unwrap().compile(owner).is_err(),
            "{bad}"
        );
    }
    // A four-byte aligned, unpadded target requires an entire checked
    // adapter in addition to independent callers and the runtime boundary.
    let tail = source.replace(".fill 15", ".fill 11").replace(
        "mov %rcx,%rax\nint3\nret",
        "movl $0,16(%rsp)\nmov 16(%rsp),%eax\njmp preceding",
    );
    for (body, expected) in [
        (tail.clone(), true),
        (tail.replace("16(%rsp)", "0(%rsp)"), false),
        (tail.replace("16(%rsp)", "40(%rsp)"), false),
        (tail.replace("%eax", "%ebx"), false),
        (tail.replace("jmp preceding", "jmp *%rax"), false),
        (
            tail.replace(
                "jmp preceding",
                "test %eax,%eax\njz 1f\nxor %eax,%eax\n1: ret",
            ),
            true,
        ),
        (
            tail.replace(
                "jmp preceding",
                "test %eax,%eax\njz 1f+1\n1: mov $7,%eax\nret",
            ),
            false,
        ),
        (
            tail.replace("jmp preceding", "push %rbx\npop %rbx\nret"),
            false,
        ),
        (
            source.replace("leaf:", "mov %rcx,%rax\n.fill 4,1,0x90\nret\nleaf:"),
            true,
        ),
        (
            source.replace("leaf:", "mov %rcx,%rax\n.fill 5,1,0x90\nleaf:"),
            false,
        ),
        (tail.replacen("call leaf", "call first_owner", 1), false),
    ] {
        fs::write(dir.path().join("adapter.s"), &body).unwrap();
        let image = assembly_image(dir.path(), "adapter");
        let a = Analyzer::new(&image).unwrap();
        let owner = entry(&a, "second_owner");
        assert_eq!(
            RangeCompiler::new(&a).unwrap().compile(owner).is_ok(),
            expected,
            "{body}"
        );
    }
}

#[test]
fn direct_landing_after_unrecorded_leaves_requires_a_complete_chain() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let source = r#"
.section .leaves,"xr"
.globl leaf_owner
.seh_proc leaf_owner
leaf_owner:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call target
add $40,%rsp
ret
.seh_endproc
.balign 16,0xcc
.seh_proc anchor
anchor:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
ret
.seh_endproc
.fill 7,1,0xcc
mov %rcx,%rax
ret
.fill 12,1,0xcc
mov %rdx,%rax
ret
.fill 12,1,0xcc
target:
mov %rcx,%rax
int3
ret
"#;
    for (assembly, valid) in [
        (source.to_owned(), true),
        (
            source.replace(
                "mov %rdx,%rax\nret\n.fill 12,1,0xcc",
                "test %eax,%eax\njz 1f\nret\n1: int3\nud2\n.fill 8,1,0xcc",
            ),
            true,
        ),
        (
            source.replace(
                "mov %rcx,%rax\nret\n.fill 12,1,0xcc",
                ".fill 15,1,0x90\nret",
            ),
            true,
        ),
        (
            source.replace(
                "mov %rdx,%rax\nret\n.fill 12,1,0xcc",
                "test %eax,%eax\njz 1f\nret\n1: int3\nnop\n.fill 9,1,0xcc",
            ),
            false,
        ),
        (source.replace(".fill 7,1,0xcc", ".fill 7,1,0x90"), true),
        (source.replace(".fill 7,1,0xcc", ".fill 7,1,0x41"), false),
        (
            source.replace("mov %rdx,%rax\nret", "mov %rdx,%rax\nnop"),
            false,
        ),
        (
            source.replacen(".fill 12,1,0xcc", ".fill 12,1,0x41", 1),
            false,
        ),
    ] {
        fs::write(dir.path().join("chain.s"), assembly).unwrap();
        let bytes = assembly_image(dir.path(), "chain");
        let a = Analyzer::new(&bytes).unwrap();
        let owner = entry(&a, "leaf_owner");
        let compiler = RangeCompiler::new(&a).unwrap();
        let result = compiler.compile(owner);
        if !valid {
            assert!(result.is_err());
            continue;
        }
        let evidence = match result.unwrap() {
            CompiledRange::Fixed(body) => body.landing_evidence,
            CompiledRange::Regions(body) => body.landing_evidence,
            _ => panic!("expected fixed landing"),
        };
        let proof = &evidence[&(owner + 4)];
        assert_eq!(proof.target, owner + 64);
        assert_eq!(proof.corroborating_edge, None);
    }
}

#[test]
fn tail_target_inherits_only_verified_chained_frames() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    for (slot, count, expected) in [
        (48, 2, true),
        (40, 2, false),
        (48, 5, false),
        (48, 0, false),
        (48, 17, false),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let source = format!(
            r#"
.text
.globl wrapper
wrapper:
jmp target
wrapper_end:
target:
sub $72,%rsp
test %rcx,%rcx
je child
inc %rcx
child:
mov %rbx,{slot}(%rsp)
lea 32(%rsp),%rdx
mov ${count},%r8d
again:
lea 4(%rdx),%rdx
mov %ecx,-4(%rdx)
add $-1,%r8d
jne again
mov %rsi,56(%rsp)
saved:
mov %rcx,%rbx
mov %rbx,%rax
mov 56(%rsp),%rsi
mov {slot}(%rsp),%rbx
add $72,%rsp
ret
child_end:
.section .xdata,"dr"
.balign 4
wrapper_info:
.byte 1,0,0,0
target_info:
.byte 1,4,1,0,4,0x82,0,0
child_info:
.byte 33,saved-child,4,0,saved-child,0x64,7,0,5,0x34,6,0
.rva target,child,target_info
.section .pdata,"dr"
.rva wrapper,wrapper_end,wrapper_info
.rva target,child,target_info
.rva child,child_end,child_info
"#
        );
        fs::write(dir.path().join("inherit.s"), source).unwrap();
        let bytes = assembly_image(dir.path(), "inherit");
        let a = Analyzer::new(&bytes).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result =
            compiler.compile_traced(entry(&a, "wrapper"), |_, e| trace.push(e.to_string()));
        assert_eq!(result.is_ok(), expected, "{trace:?}");
        if let Ok(body) = result {
            let CompiledRange::Independent(body, _) = body else {
                panic!("expected external tail")
            };
            assert_eq!(body.tails[0].extended_frames, [body.tails[0].target_rva]);
        }
    }
}

// The fifth argument is relative to the completed allocation. A helper
// call and a delayed nonvolatile save both split the setup into blocks.
fn probe_call_fixture(
    prefix: &str,
    helper: &str,
    bytes: u32,
    setup: &str,
    save: u32,
    calls: &str,
) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let source = format!(
        r#"
.text
.globl caller
.seh_proc caller
caller:
{prefix}
mov ${bytes},%eax
call {helper}
1:
sub %rax,%rsp
.seh_stackalloc 4104
{setup}
mov %rbx,{save}(%rsp)
.seh_savereg %rbx,48
.seh_endprologue
{calls}
call read_fifth
mov 48(%rsp),%rbx
add $4104,%rsp
ret
.seh_endproc
.seh_proc read_fifth
read_fifth:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
other:
ret
"#
    );
    fs::write(dir.path().join("probe_calls.s"), source).unwrap();
    assembly_image(dir.path(), "probe_calls")
}

fn check_probe_call(data: &[u8], positive: bool, count: usize) {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let a = Analyzer::new(data).unwrap();
    let caller = entry(&a, "caller");
    let pc = a.map().lookup(caller).unwrap().range.end_rva;
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut trace = vec![];
    let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
    if !positive {
        assert!(result.is_err(), "accepted invalid probe {trace:?}");
        return;
    }
    let Ok(CompiledRange::Fixed(body)) = result else {
        panic!("missing caller proof {trace:?}")
    };
    compiler
        .verify_relocation_slots(pc, &body.fragment)
        .unwrap();
    let c = body.input_contract.unwrap();
    assert!(body.paired_reads.is_empty());
    assert_eq!(c.minimum_slots, 5);
    assert_eq!(c.required, vec![40..48]);
    assert!(c.blocker.is_none());
    assert_eq!(c.callers.len(), count);
    for site in c.callers {
        assert_eq!(site.caller_rva, caller);
        assert_eq!(site.allocation, Some(48));
        assert!(site.blocker.is_none() && site.missing.is_empty());
    }
}

#[test]
fn probed_caller_checks_each_argument_after_the_last_call() {
    let store = "mov %rcx,32(%rsp)";
    for (setup, calls, positive, count) in [
        ("call other", store, true, 1),
        (
            "call other",
            "mov %rcx,32(%rsp)\ncall read_fifth\nmov %rdx,32(%rsp)",
            true,
            2,
        ),
        ("mov %rcx,32(%rsp)\ncall other", "", false, 1),
        ("call other", "mov %rcx,32(%rsp)\ncall read_fifth", false, 2),
        (
            "call other",
            "test %rcx,%rcx\nje 2f\nmov %rcx,32(%rsp)\n2:",
            false,
            1,
        ),
        ("call other", "mov %ecx,32(%rsp)", false, 1),
    ] {
        let data = probe_call_fixture("", "___chkstk_ms", 4104, setup, 48, calls);
        check_probe_call(&data, positive, count);
    }
}

#[test]
fn probed_caller_rejects_stale_setup_and_save_records() {
    let store = "mov %rcx,32(%rsp)";
    for (prefix, helper, bytes, save, calls, ok) in [
        (
            "mov %rsp,%rax\nmov %rcx,8(%rax)",
            "___chkstk_ms",
            4104,
            48,
            store,
            true,
        ),
        ("", "other", 4104, 48, store, false),
        ("", "___chkstk_ms", 4088, 48, store, false),
        ("", "___chkstk_ms", 4104, 56, store, false),
        (
            "",
            "___chkstk_ms",
            4104,
            48,
            "test %rcx,%rcx\nje 1b\nmov %rcx,32(%rsp)",
            false,
        ),
    ] {
        let data = probe_call_fixture(prefix, helper, bytes, "call other", save, calls);
        check_probe_call(&data, ok, 1);
    }
}

#[test]
fn probed_chain_replays_only_writes_after_allocation() {
    use volcanica::codegen::framed::RangeCompiler;
    let dir = tempfile::tempdir().unwrap();
    for (bytes, store, written) in [
        (72, "mov %rcx,32(%rsp)", 8),
        (72, "mov %ecx,32(%rsp)", 4),
        (72, "mov %rcx,24(%rsp)", 0),
        (88, "mov %rcx,32(%rsp)", 0),
    ] {
        let source = format!(
            r#"
.text
.globl probe_owner
probe_owner:
mov ${bytes},%eax
call ___chkstk_ms
sub %rax,%rsp
allocated:
test %rcx,%rcx
je secondary
inc %rcx
secondary:
mov %rbx,48(%rsp)
saved:
{store}
call read_fifth
mov 48(%rsp),%rbx
add $72,%rsp
ret
read_fifth:
sub $40,%rsp
mov 80(%rsp),%rax
add $40,%rsp
ret
done:
.section .xdata,"dr"
.balign 4
owner_info:
.byte 1,allocated-probe_owner,1,0,allocated-probe_owner,0x82,0,0
secondary_info:
.byte 33,saved-secondary,2,0,saved-secondary,0x34,6,0
.rva probe_owner,secondary,owner_info
fifth_info:
.byte 1,4,1,0,4,0x42,0,0
.section .pdata,"dr"
.rva probe_owner,secondary,owner_info
.rva secondary,read_fifth,secondary_info
.rva read_fifth,done,fifth_info
"#
        );
        fs::write(dir.path().join("probed.s"), source).unwrap();
        let data = assembly_image(dir.path(), "probed");
        let a = Analyzer::new(&data).unwrap();
        let child = a
            .map()
            .lookup(entry(&a, "probe_owner"))
            .unwrap()
            .range
            .end_rva;
        let fifth = a.map().lookup(child).unwrap().range.end_rva;
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = compiler.compile_traced(fifth, |_, e| trace.push(format!("{e:#}")));
        if written == 0 {
            assert!(result.is_err(), "{bytes} {store} {trace:?}");
            continue;
        }
        let Ok(volcanica::codegen::framed::CompiledRange::Fixed(body)) = result else {
            panic!("expected fixed replay for {store} {trace:?}");
        };
        let contract = body.input_contract.unwrap();
        assert_eq!(contract.minimum_slots, 5);
        assert_eq!(contract.required, vec![40..40 + written]);
        assert_eq!(contract.callers.len(), 1);
        assert_eq!(contract.callers[0].caller_rva, child);
        assert_eq!(contract.callers[0].allocation, Some(48));
        if written == 4 {
            // Only the low half is known. The complete eight-byte read
            // must stay paired even though the slot has enough space.
            assert_eq!(body.paired_reads.len(), 1);
            let access = &body.paired_reads[0];
            assert_eq!((access.entry_offset, access.bytes), (40, 8));
        } else {
            assert!(body.paired_reads.is_empty());
        }
    }
}

#[test]
fn recursive_home_prefix_requires_a_fresh_call_frame() {
    use volcanica::codegen::framed::CallerIndex;
    let dir = tempfile::tempdir().unwrap();
    for (edge, valid) in [("call recurse", true), ("jne recurse", false)] {
        let source = format!(
            r#"
.text
.globl recurse
.seh_proc recurse
recurse:
mov %rcx,8(%rsp)
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %rcx,%rcx
je done
dec %rcx
{edge}
done:
mov %rdx,32(%rsp)
call fifth
add $40,%rsp
ret
.seh_endproc
.seh_proc fifth
fifth:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
"#
        );
        fs::write(dir.path().join("recursive.s"), source).unwrap();
        let data = assembly_image(dir.path(), "recursive");
        let a = Analyzer::new(&data).unwrap();
        let (proof, body) = CallerIndex::build(&a)
            .unwrap()
            .infer(a.map().lookup(entry(&a, "recurse")).unwrap().range.end_rva)
            .unwrap();
        assert_eq!(body.is_some(), valid, "{:?}", proof.blocker);
    }
}

#[test]
fn scheduled_vector_restore_requires_unwind_slot_and_live_release_base() {
    use volcanica::codegen::framed::RangeCompiler;
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("scheduled", 32, "", true),
        ("scheduled_tail", 32, "", true),
        ("tail_lost_base", 32, "xor %r11d,%r11d", false),
        ("bad_home", 32, "", false),
        ("wrong_slot", 16, "", false),
        ("lost_base", 32, "xor %r11d,%r11d", false),
    ];
    for (name, slot, extra, _) in cases {
        let exit = if name.contains("tail") {
            ".byte 0xe9\n.long plain_tail - . - 4"
        } else {
            "ret"
        };
        let home = match name {
            "scheduled_tail" => "64(%rsp)",
            "bad_home" => "72(%rsp)",
            _ => "16(%r11)",
        };
        asm.push_str(&format!(
            r#"
.globl {name}
.seh_proc {name}
{name}:
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
movaps %xmm6,32(%rsp)
.seh_savexmm %xmm6,32
.seh_endprologue
xorps %xmm6,%xmm6
mov %rcx,%rbx
lea 48(%rsp),%r11
mov {home},%rbx
{extra}
movaps {slot}(%rsp),%xmm6
mov %r11,%rsp
pop %rdi
{exit}
.seh_endproc
"#
        ));
    }
    asm.push_str(
        r#"
.globl plain_tail
.seh_proc plain_tail
plain_tail:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov %rcx,%rax
add $40,%rsp
ret
.seh_endproc
"#,
    );
    fs::write(dir.path().join("scheduled.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "scheduled");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, ok) in cases {
        let mut trace = vec![];
        let result =
            compiler.compile_traced(entry(&a, name), |s, e| trace.push((s, e.to_string())));
        assert_eq!(result.is_ok(), ok, "{name} {trace:?}");
    }
}

#[test]
fn stack_index_requires_an_intact_image_base_and_mapped_table() {
    use volcanica::codegen::framed::RangeCompiler;
    let tmp = tempfile::tempdir().unwrap();
    let source = r#"
.data
.balign 8
table:
.fill 512,1,0
.text
.globl bitmap_owner
.seh_proc bitmap_owner
bitmap_owner:
mov %rbx,16(%rsp)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,56
.seh_endprologue
lea table(%rip),%rcx
lea 48(%rsp),%r8
shr $12,%r8
and $4095,%r8d
mov %r8d,%eax
shr $6,%rax
and $63,%r8d
lea (%rcx,%rax,8),%rdx
prefetchw (%rdx)
mov (%rdx),%rax
mov %rax,%rcx
bts %r8,%rcx
lock cmpxchg %rcx,(%rdx)
mov 56(%rsp),%rbx
add $32,%rsp
pop %rdi
ret
.seh_endproc
"#;
    for (asm, expected) in [
        (source.to_string(), true),
        (source.replace("$4095", "$8388607"), false),
        (source.replace("lea 48", "mov %r9b,%cl\nlea 48"), false),
        (source.replace("shr $6", "shr $5"), false),
    ] {
        fs::write(tmp.path().join("bitmap.s"), &asm).unwrap();
        let bytes = assembly_image(tmp.path(), "bitmap");
        let a = Analyzer::new(&bytes).unwrap();
        let mut errors = Vec::new();
        let result = RangeCompiler::new(&a)
            .unwrap()
            .compile_traced(entry(&a, "bitmap_owner"), |stage, e| {
                errors.push((stage, e.to_string()))
            });
        assert_eq!(result.is_ok(), expected, "{asm} {errors:?}");
    }
}

#[test]
fn relays_preserve_checked_caller_bytes_and_biased_frame_coordinates() {
    use volcanica::codegen::framed::CallerIndex;
    for (write, blocker) in [
        ("mov %rdx,-128(%rbp)", None),
        ("mov %edx,-128(%rbp)", Some("missing outgoing bytes")),
        ("mov %rdx,-120(%rbp)", Some("missing outgoing bytes")),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.globl relay_owner
.seh_proc relay_owner
relay_owner:
push %rbp
.seh_pushreg %rbp
lea 112(%rsp),%rbp
sub $48,%rsp
.seh_stackalloc 48
.seh_endprologue
{write}
call relay_first
add $48,%rsp
pop %rbp
ret
.seh_endproc
.balign 16,0xcc
.byte 0xcc
relay_first:
.byte 0xe9
.long relay_reader - . - 4
.balign 16,0xcc
.globl other_owner
.seh_proc other_owner
other_owner:
.seh_endprologue
jmp relay_reader
.seh_endproc
.balign 16,0xcc
.seh_proc relay_reader
relay_reader:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
"#
        );
        fs::write(dir.path().join("relay.s"), asm).unwrap();
        let data = assembly_image(dir.path(), "relay");
        let a = Analyzer::new(&data).unwrap();

        let reader = a
            .map()
            .functions
            .iter()
            .find(|f| f.range.begin_rva > entry(&a, "other_owner"))
            .unwrap()
            .range
            .begin_rva;
        let (proof, body) = CallerIndex::build(&a).unwrap().infer(reader).unwrap();
        assert_eq!(proof.callers.len(), 1, "{proof:?}");
        let stub = proof.callers[0].via_stub.unwrap();
        assert_eq!(a.forwarding_end(stub).unwrap(), reader);
        assert_eq!(proof.callers[0].blocker, blocker, "{proof:?}");
        // A second tail transfer keeps the overall contract open.
        assert_eq!(proof.blocker, Some("alternate incoming transfer"));
        assert!(body.is_none());
    }
}

#[test]
fn chained_memory_fences_preserve_slots_and_effect_order() {
    use volcanica::{
        codegen::framed::{CompiledRange, RangeCompiler},
        ir::{MemoryEffect, SystemBarrier},
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("barriers.s"),
        r#"
.text
.globl ordered
ordered:
push %rbx
test %ecx,%ecx
je child
pop %rbx
ret
child:
mov %edx,(%r8)
sfence
mfence
mov (%r8),%eax
pop %rbx
ret
end_ordered:
.section .xdata,"dr"
.balign 4
parent_info:
.byte 1,1,1,0,1,48,0,0
child_info:
.byte 33,0,0,0
.rva ordered,child,parent_info
.section .pdata,"dr"
.rva ordered,child,parent_info
.rva child,end_ordered,child_info
"#,
    )
    .unwrap();
    let bytes = assembly_image(dir, "barriers");
    let a = Analyzer::new(&bytes).unwrap();
    let root = entry(&a, "ordered");
    let child = a.map().lookup(root).unwrap().range.end_rva;
    let end = a.map().lookup(child).unwrap().range.end_rva;
    let compiler = RangeCompiler::new(&a).unwrap();
    for start in [root, child] {
        let mut trace = vec![];
        let result = compiler.compile_traced(start, |s, e| trace.push((s, e.to_string())));
        let Ok(CompiledRange::Joined(group)) = result else {
            panic!("expected chained frame: {trace:?}")
        };
        group.body.ssa.verify().unwrap();
        assert_eq!(
            group.member(child, end).unwrap(),
            a.code_bytes(child, end).unwrap()
        );
        let effects: Vec<_> = group
            .body
            .ssa
            .blocks()
            .values()
            .flat_map(|b| b.ordered_effects())
            .filter(|(at, _, _)| (child..child + 12).contains(at))
            .map(|(at, _, effect)| (at - child, effect))
            .collect();
        assert!(
            matches!(
                effects.as_slice(),
                [
                    (0, MemoryEffect::Write { .. }),
                    (3, MemoryEffect::SystemBarrier(SystemBarrier::StoreFence)),
                    (6, MemoryEffect::SystemBarrier(SystemBarrier::FullFence)),
                    (9, MemoryEffect::Read { .. })
                ]
            ),
            "{effects:?}"
        );
    }
    let section = a.map().headers.section(child).unwrap();
    let offset = (section.file_offset + child - section.rva) as usize;
    assert_eq!(
        &bytes[offset + 3..offset + 9],
        &[0x0f, 0xae, 0xf8, 0x0f, 0xae, 0xf0]
    );
    for replacement in [[0xfa, 0x90, 0x90], [0x0f, 0x31, 0x90]] {
        let mut bad = bytes.clone();
        bad[offset + 3..offset + 6].copy_from_slice(&replacement);
        let altered = Analyzer::new(&bad).unwrap();
        let c = RangeCompiler::new(&altered).unwrap();
        assert!(c.compile(child).is_err());
    }
}

#[test]
fn chained_v2_epilogues_use_the_primary_pushes_and_local_end() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("chained.s"),
        r#"
.text
.globl shared_owner
shared_owner:
push %rbx
test %ecx,%ecx
je shared_child
pop %rbx
ret
shared_child:
mov %edx,%eax
pop %rbx
ret
shared_end:
.section .xdata,"dr"
.balign 4
owner_info:
.byte 2,1,3,0,2,22,0,6,1,48,0,0
child_info:
.byte 34,0,2,0,2,22,0,6
.rva shared_owner,shared_child,owner_info
.section .pdata,"dr"
.rva shared_owner,shared_child,owner_info
.rva shared_child,shared_end,child_info
"#,
    )
    .unwrap();
    let bytes = assembly_image(dir, "chained");
    let a = Analyzer::new(&bytes).unwrap();
    let root = entry(&a, "shared_owner");
    let child = a.map().lookup(root).unwrap().range.end_rva;
    let row = a.map().lookup(child).unwrap().range;
    let CompiledRange::Joined(group) = RangeCompiler::new(&a).unwrap().compile(child).unwrap()
    else {
        panic!("expected joint frame")
    };
    assert_eq!(group.sources.len(), 2);
    assert_eq!(
        group.member(child, row.end_rva).unwrap(),
        a.code_bytes(child, row.end_rva).unwrap()
    );
    for (pc, bad) in [
        (row.end_rva - 2, 0x5d),
        (row.unwind_rva + 4, 3),
        (row.unwind_rva + 8, 1),
    ] {
        let mut altered = bytes.clone();
        let section = a.map().headers.section(pc).unwrap();
        altered[(section.file_offset + pc - section.rva) as usize] = bad;
        if let Ok(other) = Analyzer::new(&altered) {
            assert!(
                RangeCompiler::new(&other)
                    .and_then(|c| c.compile(child))
                    .is_err()
            );
        }
    }
}
#[test]
fn hoisted_switch_caller_replays_bounds_and_stack_writes() {
    use volcanica::codegen::framed::CallerIndex;
    for (guard, write, expected) in [
        ("cmp $1,%rcx", "mov %rdx,32(%rsp)", None),
        (
            "cmp $1,%rcx",
            "mov %edx,32(%rsp)",
            Some("missing outgoing bytes"),
        ),
        (
            "cmp $1,%cl",
            "mov %rdx,32(%rsp)",
            Some("no independent direct caller"),
        ),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.globl hoisted
.seh_proc hoisted
hoisted:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea table(%rip),%r10
{guard}
ja done
movslq (%r10,%rcx,4),%rax
add %r10,%rax
mov %rdx,%r9
jmp *%rax
first:
mov %r8,32(%rsp)
call reader
jmp done
second:
{write}
call reader
done:
add $40,%rsp
ret
.seh_endproc
.balign 16,0xcc
.seh_proc reader
reader:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
.section .rdata,"dr"
.balign 4
table:
.long first-table,second-table
"#
        );
        fs::write(tmp.path().join("indexed.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "indexed");
        let a = Analyzer::new(&data).unwrap();
        let reader = a
            .map()
            .functions
            .iter()
            .find(|f| f.range.begin_rva > entry(&a, "hoisted"))
            .unwrap()
            .range
            .begin_rva;
        let (proof, body) = CallerIndex::build(&a).unwrap().infer(reader).unwrap();
        assert_eq!(proof.blocker, expected, "{proof:?}");
        assert_eq!(body.is_some(), expected.is_none());
        if expected.is_none() {
            assert_eq!(proof.callers.len(), 2);
        }
    }
}

#[test]
fn aligned_frames() {
    use volcanica::codegen::framed::RangeCompiler;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        (
            "normal",
            "andq $-64,%rsp",
            "vmovdqu %xmm0,(%rsp)",
            "leaq 32(%rbp),%rsp",
            true,
        ),
        (
            "wrong_anchor",
            "andq $-64,%rsp",
            "vmovdqu %xmm0,(%rsp)",
            "leaq 24(%rbp),%rsp",
            false,
        ),
        (
            "bad_mask",
            "andq $-48,%rsp",
            "vmovdqu %xmm0,(%rsp)",
            "leaq 32(%rbp),%rsp",
            false,
        ),
        (
            "unwritten",
            "andq $-64,%rsp",
            "vmovdqu %xmm0,16(%rsp)",
            "leaq 32(%rbp),%rsp",
            false,
        ),
        (
            "overflow",
            "andq $-64,%rsp",
            "vmovdqu %xmm0,(%rsp)\nvmovdqu %xmm0,64(%rsp)",
            "leaq 32(%rbp),%rsp",
            false,
        ),
        (
            "lost_anchor",
            "andq $-64,%rsp",
            "vmovdqu %xmm0,(%rsp)\nxorl %ebp,%ebp",
            "leaq 32(%rbp),%rsp",
            false,
        ),
        (
            "index_ok",
            "andq $-64,%rsp",
            "vmovdqu %xmm0,(%rsp)\nvmovdqu %xmm0,16(%rsp)\nandl $15,%ecx\nvmovdqu (%rsp,%rcx),%xmm1",
            "leaq 32(%rbp),%rsp",
            true,
        ),
        (
            "index_bad",
            "andq $-64,%rsp",
            "vmovdqu %xmm0,(%rsp)\nvmovdqu (%rsp,%rcx),%xmm1",
            "leaq 32(%rbp),%rsp",
            false,
        ),
        (
            "index_gap",
            "andq $-64,%rsp",
            "vmovdqu %xmm0,(%rsp)\nandl $15,%ecx\nvmovdqu (%rsp,%rcx),%xmm1",
            "leaq 32(%rbp),%rsp",
            false,
        ),
        (
            "one_arm",
            "andq $-64,%rsp",
            "testq %rcx,%rcx\nje 1f\nvmovdqu %xmm0,(%rsp)\n1:",
            "leaq 32(%rbp),%rsp",
            false,
        ),
    ];
    for (name, align, op, restore, _) in cases {
        asm.push_str(&format!(
            ".globl {name}
.seh_proc {name}
{name}:
pushq %rbp
.seh_pushreg %rbp
subq $32,%rsp
.seh_stackalloc 32
movq %rsp,%rbp
.seh_setframe %rbp,0
.seh_endprologue
subq $64,%rsp
{align}
{op}
vmovdqu (%rsp),%xmm1
{restore}
popq %rbp
.byte 0xf3,0xc3
.seh_endproc
"
        ));
    }
    fs::write(dir.join("aligned.s"), asm).unwrap();
    let bytes = assembly_image(dir, "aligned");
    let a = Analyzer::new(&bytes).unwrap();
    let c = RangeCompiler::new(&a).unwrap();
    for (name, _, _, _, ok) in cases {
        let result = c.compile(entry(&a, name));
        assert_eq!(result.is_ok(), ok, "{name} {:?}", result.err());
    }
}

#[test]
fn scheduled_dispatch_requires_an_intact_base_and_selector() {
    use volcanica::cfg::bounds::guarded_relative;
    for (setup, ok) in [
        ("pxor %xmm1,%xmm1", true),
        ("mov %rdx,%r10", false),
        ("mov %dl,%cl", false),
        ("movq %xmm1,%rcx", false),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.globl hoisted
.seh_proc hoisted
hoisted:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea table(%rip),%r10
cmp $1,%rcx
ja done
{setup}
movslq (%r10,%rcx,4),%rax
add %r10,%rax
jmp *%rax
first:
inc %eax
second:
dec %eax
done:
add $40,%rsp
ret
.seh_endproc
.section .rdata,"dr"
.balign 4
table:
.long first-table,second-table
"#
        );
        fs::write(tmp.path().join("indexed.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "indexed");
        let a = Analyzer::new(&data).unwrap();
        let g = a.at(entry(&a, "hoisted")).unwrap();
        let b = g
            .blocks
            .iter()
            .find(|b| b.instructions.last().unwrap().instruction.mnemonic == "jmp")
            .unwrap();
        let p = guarded_relative(&g, b, &Default::default(), |_| true);
        assert_eq!(p.map(|p| p.slots), ok.then_some(2), "{setup}");
    }
}

#[test]
fn caller_binding_requires_unique_unclobbered_definition() {
    use volcanica::codegen::framed::CallerIndex;
    for (setup, ok) in [
        ("mov %r10,%r11", true),
        ("mov %dl,%r10b\nmov %r10,%r11", false),
        ("mov %rdx,%r11", false),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.globl bound_owner
.seh_proc bound_owner
bound_owner:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
lea reader(%rip),%r10
test %ecx,%ecx
je done
{setup}
mov %rdx,32(%rsp)
call *%r11
done:
add $40,%rsp
ret
.seh_endproc
.balign 16,0xcc
.seh_proc reader
reader:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov 80(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
"#
        );
        fs::write(tmp.path().join("binding.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "binding");
        let a = Analyzer::new(&data).unwrap();
        let reader = a
            .map()
            .functions
            .iter()
            .find(|f| f.range.begin_rva > entry(&a, "bound_owner"))
            .unwrap()
            .range
            .begin_rva;
        let (proof, body) = CallerIndex::build(&a).unwrap().infer(reader).unwrap();
        assert_eq!(body.is_some(), ok, "{setup} {proof:?}");
        assert_eq!(proof.callers.len(), usize::from(ok));
    }
}

#[test]
fn result_guard_only_licenses_matching_successor() {
    use volcanica::codegen::framed::RangeCompiler;
    for (branch, ok) in [("je", true), ("jne", false)] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.seh_proc reader
reader:
.seh_endprologue
cmpq $7,(%rcx)
mov (%rcx),%rax
ret
.seh_endproc
.seh_proc writer
writer:
.seh_endprologue
test %edx,%edx
je 1f
movq $7,(%rcx)
mov $1,%eax
ret
1: xor %eax,%eax
ret
.seh_endproc
.globl guarded_consumer
.seh_proc guarded_consumer
guarded_consumer:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
lea 32(%rsp),%rcx
call writer
test %eax,%eax
{branch} done
lea 32(%rsp),%rcx
call reader
done:
mov 64(%rsp),%rbx
add $48,%rsp
pop %rdi
ret
int3
.seh_endproc
"#
        );
        fs::write(tmp.path().join("guarded.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "guarded");
        let a = Analyzer::new(&data).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = compiler.compile_traced(entry(&a, "guarded_consumer"), |s, e| {
            trace.push((s, e.to_string()))
        });
        assert_eq!(result.is_ok(), ok, "{branch} {trace:?}");
    }
}

#[test]
fn private_pointer_reload_requires_disjoint_calls_and_full_initialization() {
    use volcanica::codegen::framed::RangeCompiler;
    for (width, between, expected) in [
        ("q", "call leaf", true),
        ("q", "test %edx,%edx\nje 1f\ncall leaf\n1:", true),
        ("l", "test %edx,%edx\nje 1f\nmov %r9,32(%rsp)\n1:", false),
        ("l", "call leaf", false),
        ("q", "movb $0,33(%rsp)", false),
        ("q", "call *%r10", false),
        ("q", "call stack_reader", false),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.seh_proc leaf
leaf:
.seh_endprologue
xor %eax,%eax
ret
.seh_endproc
.seh_proc stack_reader
stack_reader:
.seh_endprologue
mov 40(%rsp),%rax
ret
.seh_endproc
.seh_proc relay
relay:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %r8d,%r8d
jne 2f
nop
2: mov %rcx,32(%rsp)
xor %ecx,%ecx
{between}
mov 32(%rsp),%rdx
cmpq $7,(%rdx)
mov (%rdx),%rax
add $40,%rsp
ret
.seh_endproc
.globl spill_owner
.seh_proc spill_owner
spill_owner:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
mov{width} $7,32(%rsp)
lea 32(%rsp),%rcx
call relay
mov 64(%rsp),%rbx
add $48,%rsp
pop %rdi
ret
int3
.seh_endproc
"#
        );
        fs::write(tmp.path().join("borrow.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "borrow");
        let a = Analyzer::new(&data).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = compiler.compile_traced(entry(&a, "spill_owner"), |s, e| {
            trace.push((s, e.to_string()))
        });
        assert_eq!(result.is_ok(), expected, "{width} {between} {trace:?}");
    }
}

#[test]
fn borrowed_incoming_argument_requires_every_caller_byte() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    for (width, init, ok) in [
        ("q", "", true),
        ("l", "", false),
        ("l", "movl $0,100(%rsp)", true),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.seh_proc reader
reader:
.seh_endprologue
cmpq $7,(%rcx)
mov (%rcx),%rax
ret
.seh_endproc
.globl supplier
.seh_proc supplier
supplier:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov{width} $7,32(%rsp)
call borrower
add $40,%rsp
ret
.seh_endproc
.seh_proc borrower
borrower:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
{init}
lea 96(%rsp),%rcx
call reader
mov 64(%rsp),%rbx
add $48,%rsp
pop %rdi
ret
int3
.seh_endproc
"#
        );
        fs::write(tmp.path().join("arg.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "arg");
        let a = Analyzer::new(&data).unwrap();
        let borrower = a
            .map()
            .functions
            .iter()
            .find(|f| f.range.begin_rva > entry(&a, "supplier"))
            .unwrap()
            .range
            .begin_rva;
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = compiler.compile_traced(borrower, |s, e| trace.push((s, e.to_string())));
        assert_eq!(result.is_ok(), ok, "{width} {trace:?}");
        if let Ok(CompiledRange::Fixed(body)) = result {
            assert!(body.paired_call_reads.is_empty());
        }
    }
}

#[test]
fn paired_frame_and_nested_reads_retain_their_witnesses() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    for (offset, nested) in [
        (104, false),
        (68, false),
        (96, false),
        (72, false),
        (32, true),
        (72, true),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.seh_proc reader
reader:
.seh_endprologue
cmpq $7,(%rcx)
mov $0,%eax
ret
.seh_endproc
.seh_proc relay
relay:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call reader
add $40,%rsp
ret
.seh_endproc
.globl supplier
.seh_proc supplier
supplier:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movl $7,32(%rsp)
call borrower
add $40,%rsp
ret
.seh_endproc
.seh_proc borrower
borrower:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
{action}
mov 64(%rsp),%rbx
add $48,%rsp
pop %rdi
ret
int3
.seh_endproc
"#,
            action = if nested {
                format!("lea {offset}(%rsp),%rcx\ncall relay")
            } else {
                format!("mov {offset}(%rsp),%rax")
            }
        );
        fs::write(tmp.path().join("arg.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "arg");
        let a = Analyzer::new(&data).unwrap();
        let borrower = a
            .map()
            .functions
            .iter()
            .find(|f| f.range.begin_rva > entry(&a, "supplier"))
            .unwrap()
            .range
            .begin_rva;
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = compiler.compile_traced(borrower, |s, e| trace.push((s, e.to_string())));
        if matches!(offset, 104 | 68) {
            assert!(result.is_err(), "{offset}");
            continue;
        }
        let Ok(CompiledRange::Fixed(body)) = result else {
            panic!("{offset} {nested} {trace:?}")
        };
        if nested {
            assert_eq!(body.paired_call_reads.len(), 1);
            assert!(body.paired_call_reads[0].path[0].is_some());
        } else {
            assert_eq!(body.paired_reads.len(), 1);
        }
    }
}

#[test]
fn fixed_residual_reads_require_verified_stops_and_atomic_order() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    for (action, allowed) in [
        ("test %eax,%eax\njne 1f\nint3\n1:\nmov 72(%rsp),%rax", true),
        (
            "test %eax,%eax\njne 1f\nint $4\n1:\nmov 72(%rsp),%rax",
            false,
        ),
        ("mov 72(%rsp),%rax\nlock incl (%rcx)", true),
        ("lock incl (%rcx)\nmov 72(%rsp),%rax", false),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.globl supplier
.seh_proc supplier
supplier:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movl $7,32(%rsp)
call borrower
add $40,%rsp
ret
.seh_endproc
.seh_proc borrower
borrower:
mov %rsp,%r11
mov %rbx,8(%r11)
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
.seh_savereg %rbx,64
.seh_endprologue
{action}
mov 64(%rsp),%rbx
add $48,%rsp
pop %rdi
ret
int3
.seh_endproc
"#
        );
        fs::write(tmp.path().join("arg.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "arg");
        let a = Analyzer::new(&data).unwrap();
        let borrower = a
            .map()
            .functions
            .iter()
            .find(|f| f.range.begin_rva > entry(&a, "supplier"))
            .unwrap()
            .range
            .begin_rva;
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = compiler.compile_traced(borrower, |s, e| trace.push((s, e.to_string())));
        if !allowed {
            assert!(result.is_err(), "{action} {trace:?}");
            continue;
        }
        let Ok(CompiledRange::Fixed(body)) = result else {
            panic!("{action} {trace:?}")
        };
        assert_eq!(body.paired_reads.len(), 1);
        if action.contains("int3") {
            assert!(body.fragment.bytes.contains(&0xcc));
        }
    }
}

#[test]
fn fixed_stack_alias_requires_all_read_bytes() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    for width in ["q", "l"] {
        let tmp = tempfile::tempdir().unwrap();
        let asm = format!(
            r#"
.text
.globl alias_owner
.seh_proc alias_owner
alias_owner:
push %rdi
.seh_pushreg %rdi
sub $64,%rsp
.seh_stackalloc 64
.seh_endprologue
lea 32(%rsp),%rdi
mov{width} $7,8(%rdi)
mov 40(%rsp),%rax
lock cmpxchgl %edx,(%rcx)
add $64,%rsp
pop %rdi
ret
.seh_endproc
"#
        );
        fs::write(tmp.path().join("alias.s"), asm).unwrap();
        let data = assembly_image(tmp.path(), "alias");
        let a = Analyzer::new(&data).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = compiler.compile_traced(entry(&a, "alias_owner"), |s, e| {
            trace.push((s, e.to_string()))
        });
        let Ok(CompiledRange::Fixed(body)) = result else {
            panic!("{width} {trace:?}")
        };
        assert!(trace.iter().any(|(stage,e)|*stage=="compact" && e.contains("stack read before definition")),"{width} {trace:?}");
        assert_eq!(body.paired_reads.is_empty(), width == "q");
        if width == "q" {
            assert!(!body.stack_writes.is_empty());
        }
    }
}

#[test]
fn source_pinned_blocks_leave_whole_range_rejected() {
    use volcanica::codegen::framed::RangeCompiler;
    let tmp = tempfile::tempdir().unwrap();
    fs::write(
        tmp.path().join("pinned.s"),
        r#"
.text
.globl pinned
.seh_proc pinned
pinned:
.seh_endprologue
test %ecx,%ecx
je 1f
mov (%rsp),%rax
ret
1:
mov %rdx,%rax
ret
.seh_endproc
"#,
    )
    .unwrap();
    let data = assembly_image(tmp.path(), "pinned");
    let a = Analyzer::new(&data).unwrap();
    let pc = entry(&a, "pinned");
    let compiler = RangeCompiler::new(&a).unwrap();
    assert!(compiler.compile(pc).is_err());
    let body = compiler.compile_partial(pc).unwrap();
    assert!(body.blocks.iter().any(|b| !b.edges.is_empty()));
    for b in &body.blocks {
        assert_eq!(b.bytes(), a.code_bytes(b.begin_rva, b.end_rva).unwrap());
    }
    assert!(compiler.compile(pc).is_err());
}

#[test]
fn nested_readonly_calls_keep_isolated_spills() {
    use volcanica::codegen::framed::RangeCompiler;
    for (action, ok) in [
        ("mov (%rcx),%eax", true),
        ("mov %eax,(%rcx)", false),
        ("mov %rbx,%rax", false),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        fs::write(
            tmp.path().join("tree.s"),
            format!(
                r#"
.text
.seh_proc leaf
leaf:
.seh_endprologue
{action}
ret
.seh_endproc
.seh_proc relay
relay:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call leaf
add $40,%rsp
ret
.seh_endproc
.globl owner
.seh_proc owner
owner:
mov %rbx,8(%rsp)
sub $56,%rsp
.seh_stackalloc 56
.seh_savereg %rbx,64
.seh_endprologue
lea 32(%rsp),%rbx
mov %rbx,40(%rsp)
call relay
mov 40(%rsp),%rcx
movq $0,(%rcx)
mov 64(%rsp),%rbx
add $56,%rsp
ret
int3
.seh_endproc
"#
            ),
        )
        .unwrap();
        let data = assembly_image(tmp.path(), "tree");
        let a = Analyzer::new(&data).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result =
            compiler.compile_traced(entry(&a, "owner"), |s, e| trace.push((s, e.to_string())));
        assert_eq!(result.is_ok(), ok, "{action} {trace:?}");
    }
}

#[test]
fn composed_blocks_preserve_source_and_reject_invalid_links() {
    use volcanica::codegen::framed::RangeCompiler;
    for (code, ok, calls) in [
        (
            "test %ecx,%ecx\nje 1f\nmov (%rsp),%rax\nret\n1: mov %rdx,%rax\nret",
            true,
            0,
        ),
        ("1: dec %ecx\njne 1b\nret", true, 0),
        (
            "sub $40,%rsp\n.seh_stackalloc 40\n.seh_endprologue\ncall helper\nadd $40,%rsp\nret",
            true,
            1,
        ),
        ("call helper\nret", false, 0),
        ("test %ecx,%ecx\nje 1f\nsub $8,%rsp\n1: ret", false, 0),
        ("ret\n.byte 0x90\nret", false, 0),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let prologue = if code.contains(".seh_endprologue") {
            ""
        } else {
            ".seh_endprologue"
        };
        fs::write(
            tmp.path().join("compose.s"),
            format!(
                r#"
.text
.globl compose
.seh_proc compose
compose:
{prologue}
{code}
.seh_endproc
.p2align 4
.seh_proc helper
helper:
.seh_endprologue
mov %ecx,%eax
ret
.seh_endproc
"#
            ),
        )
        .unwrap();
        let data = assembly_image(tmp.path(), "compose");
        let a = Analyzer::new(&data).unwrap();
        let pc = entry(&a, "compose");
        let compiler = RangeCompiler::new(&a).unwrap();
        let base = a.map().headers.preferred_base;
        let mut other = data.clone();
        other[1] ^= 1;
        assert!(compiler.stable_placement(&other, base).is_err());
        assert!(compiler.stable_placement(&data, base + 65536).is_err());
        let place = compiler.stable_placement(&data, base).unwrap();
        let result = place.compose(pc);
        if !ok {
            assert!(result.is_err(), "{code}");
            continue;
        }
        let body = result.unwrap_or_else(|e| panic!("{code}: {e:#}"));
        body.ssa().verify().unwrap();
        assert_eq!(body.call_count(), calls);
        assert_eq!(
            body.bytes(),
            a.code_bytes(pc, body.ssa().range.end_rva).unwrap()
        );
        if code.contains("(%rsp)") {
            assert!(compiler.compile(pc).is_err());
        }
    }
}

#[test]
fn relocation_rejects_modified_slots_and_runtime_rows() {
    use volcanica::codegen::framed::RangeCompiler;
    let tmp = tempfile::tempdir().unwrap();
    fs::write(
        tmp.path().join("reloc.s"),
        r#"
.text
.globl reloc
.seh_proc reloc
reloc:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %ecx,%ecx
je 1f
call helper
1:
mov datum(%rip),%eax
add $40,%rsp
ret
.seh_endproc
.p2align 4
.seh_proc helper
helper:
.seh_endprologue
mov %ecx,%eax
ret
.seh_endproc
.data
datum:
.long 7
"#,
    )
    .unwrap();
    let data = assembly_image(tmp.path(), "reloc");
    let a = Analyzer::new(&data).unwrap();
    let pc = entry(&a, "reloc");
    let compiler = RangeCompiler::new(&a).unwrap();
    let target = pc + a.map().headers.image_size.next_multiple_of(65536);
    let mut out = compiler
        .structural_image()
        .lift(pc)
        .unwrap()
        .relocate(target)
        .unwrap();
    compiler.verify_relocation_slots(pc, &out).unwrap();
    for at in [3, 7, 9, 15] {
        out.bytes[at] ^= 1;
        assert!(
            compiler.verify_relocation_slots(pc, &out).is_err(),
            "mutation at {at}"
        );
        out.bytes[at] ^= 1;
    }
    compiler.verify_relocation_slots(pc, &out).unwrap();
    out.runtime.as_mut().unwrap().unwind_rva += 4;
    assert!(compiler.verify_relocation_slots(pc, &out).is_err());
}

#[test]
fn relocated_load_fence_preserves_order_and_stack_obligations() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    fs::write(
        tmp.path().join("fences.s"),
        r#"
.text
.globl ordered
.seh_proc ordered
ordered:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov %rcx,32(%rsp)
lfence
mov 32(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
.p2align 4
.globl partial
.seh_proc partial
partial:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov %ecx,32(%rsp)
lfence
mov 32(%rsp),%rax
add $40,%rsp
ret
.seh_endproc
"#,
    )
    .unwrap();
    let data = assembly_image(tmp.path(), "fences");
    let a = Analyzer::new(&data).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let pc = entry(&a, "ordered");
    let delta = a.map().headers.image_size.next_multiple_of(65536);
    let relocate = |at| {
        compiler
            .structural_image()
            .lift(at)
            .unwrap()
            .relocate(at + delta)
            .unwrap()
    };
    let mut out = relocate(pc);
    compiler.verify_relocation_slots(pc, &out).unwrap();
    assert_eq!(&out.bytes[9..12], &[0x0f, 0xae, 0xe8]);
    for replacement in [[0x0f, 0xae, 0xf0], [0x0f, 0x1f, 0x00]] {
        out.bytes[9..12].copy_from_slice(&replacement);
        assert!(compiler.verify_relocation_slots(pc, &out).is_err());
    }
    for (name, expected) in [("ordered", 0), ("partial", 1)] {
        let CompiledRange::Fixed(body) = compiler.compile(entry(&a, name)).unwrap() else {
            panic!("expected relocated frame for {name}")
        };
        assert_eq!(body.paired_reads.len(), expected);
        let at = if name == "partial" { 8 } else { 9 };
        assert_eq!(&body.fragment.bytes[at..at + 3], &[0x0f, 0xae, 0xe8]);
    }
}

#[test]
fn relocated_call_slots_need_definite_local_bytes_or_nonstack_base() {
    use volcanica::codegen::framed::RangeCompiler;
    for (setup, ok) in [
        ("mov %rcx,32(%rsp)\ncall *32(%rsp)", true),
        ("mov %ecx,32(%rsp)\ncall *32(%rsp)", false),
        (
            "test %edx,%edx\nje 1f\nmov %rcx,32(%rsp)\n1: call *32(%rsp)",
            false,
        ),
        ("call *40(%rsp)", false),
        ("mov %rcx,%rbp\ncall *(%rbp)", true),
        ("lea 32(%rsp),%rbp\ncall *(%rbp)", false),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        fs::write(
            tmp.path().join("slot.s"),
            format!(
                r#"
.text
.globl slot
.seh_proc slot
slot:
push %rbp
.seh_pushreg %rbp
sub $48,%rsp
.seh_stackalloc 48
.seh_endprologue
{setup}
add $48,%rsp
pop %rbp
ret
.seh_endproc
"#
            ),
        )
        .unwrap();
        let data = assembly_image(tmp.path(), "slot");
        let a = Analyzer::new(&data).unwrap();
        let pc = entry(&a, "slot");
        let compiler = RangeCompiler::new(&a).unwrap();
        let mut diagnostics = vec![];
        let r = compiler.compile_traced(pc, |s, e| diagnostics.push(format!("{s} {e:#}")));
        assert_eq!(r.is_ok(), ok, "{setup} {diagnostics:?}");
    }
}

#[test]
fn joined_dispatch_intersects_bases_and_rechecks_case_edges() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("joined_dispatch.s"),
        r#"
.text
.seh_proc choose
choose:
.seh_endprologue
mov %ecx,%eax
ret
.seh_endproc

.macro joined name,variant
.p2align 4,0xcc
.globl \name
\name:
push %rsi
sub $32,%rsp
lea __ImageBase(%rip),%rsi
\name\()_child:
.if \variant == 5
mov %rsi,%r10
.endif
call choose
.if \variant == 5
mov %r10,%rsi
.endif
test %eax,%eax
jne 1f
.if \variant == 1
mov $1,%sil
.else
nop
.endif
1:
cmp $3,%eax
ja 4f
.if \variant == 2
.globl bypass
bypass:
.endif
cdqe
.byte 0x0f,0xb6,0x84,0x06
.rva \name\()_map
.byte 0x8b,0x84,0x86
.rva \name\()_table
add %rsi,%rax
jmp *%rax
2:
.if \variant == 3
xor %esi,%esi
mov $1,%eax
jmp 1b
.else
mov $7,%eax
jmp 5f
.endif
3:
mov $8,%eax
jmp 5f
4:
mov $-1,%eax
5:
add $32,%rsp
pop %rsi
ret
.p2align 2
\name\()_table:
.rva 2b,3b
\name\()_map:
.if \variant == 4
.byte 0,1,2,0
.else
.byte 0,1,1,0
.endif
\name\()_end:
.section .xdata,"dr"
.p2align 2
\name\()_info:
.byte 1,5,2,0,5,0x32,1,0x60
\name\()_chain:
.byte 0x21,0,0,0
.rva \name,\name\()_child,\name\()_info
.section .pdata,"dr"
.rva \name,\name\()_child,\name\()_info
.rva \name\()_child,\name\()_end,\name\()_chain
.text
.endm
joined preserved_base,0
joined partial_write,1
joined alternate_entry,2
joined poisoned_back_edge,3
joined invalid_remap,4
joined volatile_base,5
"#,
    )
    .unwrap();
    let bytes = assembly_image(dir, "joined_dispatch");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for name in [
        "preserved_base",
        "partial_write",
        "alternate_entry",
        "poisoned_back_edge",
        "invalid_remap",
        "volatile_base",
    ] {
        let primary = entry(&a, name);
        let child = a.map().lookup(primary).unwrap().range.end_rva;
        for pc in [primary, child] {
            let mut reasons = Vec::new();
            let result = compiler.compile_traced(pc, |_, e| reasons.push(format!("{e:#}")));
            if name != "preserved_base" {
                assert!(result.is_err(), "{name} at {pc:#x}");
                continue;
            }
            let Ok(CompiledRange::Joined(group)) = result else {
                panic!("lost {name} at {pc:#x}: {reasons:?}");
            };
            let end = group.sources.last().unwrap().end_rva;
            let delta = group.body.fragment.begin_rva - primary;
            let relocated = group.member(child, end).unwrap();
            assert_eq!(&relocated[relocated.len() - 4..], &[0, 1, 1, 0]);
            for offset in [12, 8] {
                let old = a.code_bytes(end - offset, end - offset + 4).unwrap();
                let i = relocated.len() - offset as usize;
                assert_eq!(
                    &relocated[i..i + 4],
                    &(u32::from_le_bytes(old.try_into().unwrap()) + delta).to_le_bytes()
                );
            }
        }
    }
}

#[test]
fn relocated_tail_checks_guarded_frame_exits() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("guard_ok", "test %rcx,%rcx", "", "add $32,%rsp", "pop %rbx"),
        (
            "guard_short",
            "test %rcx,%rcx",
            "",
            "add $24,%rsp",
            "pop %rbx",
        ),
        (
            "guard_register",
            "test %rcx,%rcx",
            "",
            "add $32,%rsp",
            "pop %rdi",
        ),
        (
            "guard_early",
            "test %rcx,%rcx",
            "test %edx,%edx\nje 2f",
            "add $32,%rsp",
            "pop %rbx",
        ),
        (
            "guard_reentry",
            "test %rcx,%rcx",
            "test %edx,%edx\nje 1b",
            "add $32,%rsp",
            "pop %rbx",
        ),
        (
            "guard_read",
            "cmpq $0,8(%rsp)",
            "",
            "add $32,%rsp",
            "pop %rbx",
        ),
    ];
    for (name, check, body, release, pop) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long {name}_target - . - 4
.seh_endproc
.seh_proc {name}_target
{name}_target:
{check}
je 2f
1:
push %rbx
.seh_pushreg %rbx
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rcx,%rbx
{body}
{release}
{pop}
2:
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("guarded.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "guarded");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let mut trace = vec![];
        let result = index.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, e.to_string()))
        });
        if name == "guard_ok" {
            let Ok(CompiledRange::Fixed(body)) = result else {
                panic!("missing guarded tail {trace:?}")
            };
            assert_eq!(body.tails.len(), 1);
            let edge = &body.tails[0];
            assert_eq!(edge.extended_frames, [edge.target_rva]);
            assert!(edge.required.is_empty());
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
}

#[test]
fn relocated_guarded_probe_checks_both_paths() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\nfake_helper:\nret\n");
    let cases = [
        (
            "guarded_ok",
            "test %rcx,%rcx",
            64,
            "___chkstk_ms",
            "",
            "add $64,%rsp",
            "pop %rbx",
        ),
        (
            "guarded_short",
            "test %rcx,%rcx",
            64,
            "___chkstk_ms",
            "",
            "add $56,%rsp",
            "pop %rbx",
        ),
        (
            "guarded_size",
            "test %rcx,%rcx",
            80,
            "___chkstk_ms",
            "",
            "add $64,%rsp",
            "pop %rbx",
        ),
        (
            "guarded_fake",
            "test %rcx,%rcx",
            64,
            "fake_helper",
            "",
            "add $64,%rsp",
            "pop %rbx",
        ),
        (
            "guarded_restore",
            "test %rcx,%rcx",
            64,
            "___chkstk_ms",
            "",
            "add $64,%rsp",
            "pop %rdi",
        ),
        (
            "guarded_enter",
            "test %rcx,%rcx",
            64,
            "___chkstk_ms",
            "test %edx,%edx\nje 1b",
            "add $64,%rsp",
            "pop %rbx",
        ),
        (
            "guarded_skip",
            "test %rcx,%rcx",
            64,
            "___chkstk_ms",
            "test %edx,%edx\nje 2f",
            "add $64,%rsp",
            "pop %rbx",
        ),
        (
            "guarded_read",
            "cmpq $0,8(%rsp)",
            64,
            "___chkstk_ms",
            "",
            "add $64,%rsp",
            "pop %rbx",
        ),
    ];
    for (name, check, size, helper, body, release, pop) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
{check}
je 2f
push %rbx
.seh_pushreg %rbx
mov ${size},%eax
call {helper}
1:
sub %rax,%rsp
.seh_stackalloc 64
.seh_endprologue
mov %rcx,%rbx
{body}
{release}
{pop}
2:
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("guarded_probe.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "guarded_probe");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let mut trace = vec![];
        let result = index.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, e.to_string()))
        });
        if name == "guarded_ok" {
            assert!(
                matches!(result, Ok(CompiledRange::Fixed(_))),
                "{name} {trace:?}"
            );
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
}

#[test]
fn relocated_delayed_saves_check_live_body() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("late_checked", "", 48, "mov 48(%rsp),%rbx"),
        (
            "late_skip",
            "test %edx,%edx\nje 2f",
            48,
            "mov 48(%rsp),%rbx",
        ),
        ("late_changed", "xor %ebx,%ebx", 48, "mov 48(%rsp),%rbx"),
        ("late_offset", "", 56, "mov 56(%rsp),%rbx"),
        ("late_live", "mov %rcx,72(%rsp)", 48, "mov 48(%rsp),%rbx"),
        ("late_missing", "", 48, ""),
    ];
    for (name, body, offset, restore) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
mov $72,%eax
call ___chkstk_ms
sub %rax,%rsp
.seh_stackalloc 72
test %rcx,%rcx
jne 1f
add $72,%rsp
ret
1:
{body}
mov %rbx,{offset}(%rsp)
.seh_savereg %rbx,48
.seh_endprologue
2:
mov %rcx,%rbx
{restore}
add $72,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("late_probe.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "late_probe");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let mut trace = vec![];
        let result = index.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, e.to_string()))
        });
        if name == "late_checked" {
            assert!(
                matches!(result, Ok(CompiledRange::Fixed(_))),
                "{name} {trace:?}"
            );
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
}

#[test]
fn local_unwind_rebinds_only_a_proven_finally_exit() {
    use volcanica::codegen::framed::RangeCompiler;
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("runtime.def"),
        "LIBRARY VCRUNTIME140.dll\nEXPORTS\n__C_specific_handler\n_local_unwind\n",
    )
    .unwrap();
    run(
        dir,
        Path::new("dlltool"),
        &["-d", "runtime.def", "-l", "runtime.a"],
    );
    fs::write(
        dir.join("owner.s"),
        r#"
.text
.globl owner
.seh_proc owner
owner:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
mov %rsp,40(%rsp)
movl $11,32(%rsp)
test %ecx,%ecx
je resume
protected:
lea resume(%rip),%rdx
mov 40(%rsp),%rcx
call _local_unwind
nop
finished:
addl $3,32(%rsp)
resume:
mov 32(%rsp),%eax
add $56,%rsp
ret
.seh_handler __C_specific_handler,@unwind
.seh_handlerdata
.long 1
.rva protected,finished,cleanup
.long 0
.text
.seh_endproc
.p2align 4
.seh_proc cleanup
cleanup:
.byte 0x40,0x55
.seh_pushreg rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
mov %rdx,%rbp
addl $3,32(%rbp)
add $32,%rsp
pop %rbp
ret
.seh_endproc
"#,
    )
    .unwrap();
    gcc(
        dir,
        &[
            "-nostdlib",
            "-shared",
            "owner.s",
            "runtime.a",
            "-Wl,--export-all-symbols",
            "-Wl,--entry,0",
            "-o",
            "owner.dll",
        ],
    );
    let bytes = fs::read(dir.join("owner.dll")).unwrap();
    let image = Analyzer::new(&bytes).unwrap();
    let owner = entry(&image, "owner");
    let g = image.at(owner).unwrap();
    let table = volcanica::cfg::HandlerIndex::new(&image)
        .table(&g)
        .unwrap()
        .unwrap();
    let (site, resume) = table
        .local_unwind_resume(&image, &g)
        .expect("valid local resume");
    let index = RangeCompiler::new(&image).unwrap();
    let dst = owner + 0x10000;
    let body = index.compile_exception(owner, dst).unwrap();
    let fragment = body.fragment;
    let refs: Vec<_> = fragment
        .references
        .iter()
        .filter(|r| r.kind == "local_unwind")
        .collect();
    assert_eq!(refs.len(), 1);
    assert_eq!(refs[0].source_rva, site);
    assert_eq!(refs[0].target_rva, resume + 0x10000);
    let offset = (site - owner) as usize;
    let disp = i32::from_le_bytes(fragment.bytes[offset + 3..offset + 7].try_into().unwrap());
    assert_eq!(
        (refs[0].relocated_rva + 7).checked_add_signed(disp),
        Some(resume + 0x10000)
    );
    let meta = fragment.pending_unwind.unwrap();
    let word = |off| u32::from_le_bytes(meta[off..off + 4].try_into().unwrap());
    assert_eq!(word(16), dst + table.ranges[0].start_offset);
    assert_eq!(word(20), dst + table.ranges[0].end_offset);
    assert_eq!(word(24), table.ranges[0].action);
    assert_eq!(word(28), 0);

    let rejects = |bad: &[u8]| {
        let changed = bad.iter().zip(&bytes).position(|(a, b)| a != b).unwrap();
        let a = Analyzer::new(bad).unwrap();
        assert!(
            RangeCompiler::new(&a)
                .unwrap()
                .compile_exception(owner, dst)
                .is_err(),
            "unexpected success after changing file offset {changed:#x}"
        );
    };
    let file_offset = |pc: u32| {
        let s = image.map().headers.section(pc).unwrap();
        (s.file_offset + pc - s.rva) as usize
    };
    for (pc, value) in [
        (owner + 8, 32),                   // snapshot conflicts with the local
        (owner + 12, 40),                  // overwrite the snapshot
        (site + 11, 32),                   // reload the wrong slot
        (table.ranges[0].action + 11, 40), // cleanup overwrites the snapshot
        (site + 3, 0),                     // target is not the continuation
    ] {
        let mut bad = bytes.clone();
        let pos = file_offset(pc);
        assert_ne!(bad[pos], value);
        bad[pos] = value;
        rejects(&bad);
    }
    for name in [b"VCRUNTIME140.dll".as_slice(), b"_local_unwind"] {
        let mut bad = bytes.clone();
        let pos = bad.windows(name.len()).position(|w| w == name).unwrap();
        bad[pos] = b'x';
        rejects(&bad);
    }
}

#[test]
fn returning_finally_moves_with_the_owner_and_its_scope_table() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("runtime.def"),
        "LIBRARY VCRUNTIME140.dll\nEXPORTS\n__C_specific_handler\n_local_unwind\n",
    )
    .unwrap();
    run(
        dir,
        Path::new("dlltool"),
        &["-d", "runtime.def", "-l", "runtime.a"],
    );
    fs::write(
        dir.join("group.s"),
        r#"
.text
.globl owner,cleanup
.seh_proc owner
owner:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
mov %rsp,40(%rsp)
movl $11,32(%rsp)
first:
movl (%rcx),%eax
after:
jmp jump_over
resume:
incl 32(%rsp)
jmp jump_over
jump_over:
test %eax,%eax
je finish
second:
lea finish(%rip),%rdx
mov 40(%rsp),%rcx
call _local_unwind
nop
second_end:
addl $3,32(%rsp)
finish:
mov 32(%rsp),%eax
add $56,%rsp
ret
.seh_handler __C_specific_handler,@unwind
.seh_handlerdata
.long 2
.rva first,after,cleanup
.long 0
.rva second,second_end,plain
.long 0
.text
.seh_endproc

.p2align 4
.seh_proc cleanup
cleanup:
.byte 0x40,0x55
.seh_pushreg rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.byte 0x48,0x8b,0xea
incl 32(%rbp)
lea resume(%rip),%rdx
mov 40(%rbp),%rcx
call _local_unwind
nop
add $32,%rsp
pop %rbp
ret
int3
.seh_endproc
.p2align 4
.seh_proc plain
plain:
.byte 0x40,0x55
.seh_pushreg rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.byte 0x48,0x8b,0xea
addl $3,32(%rbp)
add $32,%rsp
pop %rbp
ret
.seh_endproc
"#,
    )
    .unwrap();
    gcc(
        dir,
        &[
            "-nostdlib",
            "-shared",
            "group.s",
            "runtime.a",
            "-Wl,--export-all-symbols",
            "-Wl,--entry,0",
            "-o",
            "group.dll",
        ],
    );
    let bytes = fs::read(dir.join("group.dll")).unwrap();
    let image = Analyzer::new(&bytes).unwrap();
    let owner = entry(&image, "owner");
    let child = entry(&image, "cleanup");
    let graph = image.at(owner).unwrap();
    assert_eq!(graph.unvisited.len(), 1);
    let target = graph.unvisited[0].begin_rva;
    let index = RangeCompiler::new(&image).unwrap();
    assert!(index.compile_exception(owner, owner + 0x10000).is_err());
    let CompiledRange::Joined(group) = index.compile(owner).unwrap() else {
        panic!("missing cleanup group")
    };
    assert_eq!(group.sources.len(), 2);
    assert_eq!(group.sources[1].begin_rva, child);
    group.body.ssa.verify().unwrap();
    group.funclets[&child].verify().unwrap();
    assert!(group.body.ssa.entries().contains(&target));
    let parent = group.runtime[0].begin_rva;
    let action = group.runtime[1].begin_rva;
    let word = |at| u32::from_le_bytes(group.xdata[at..at + 4].try_into().unwrap());
    assert_eq!(word(24), action);
    assert_eq!(word(28), 0);
    let refs: Vec<_> = group
        .body
        .fragment
        .references
        .iter()
        .filter(|r| r.kind == "local_unwind")
        .collect();
    assert_eq!(refs.len(), 2);
    let site = refs.iter().find(|r| r.source_rva >= child).unwrap();
    assert_eq!(site.target_rva, parent + (target - owner));
    for r in &refs {
        let offset = (r.relocated_rva - parent) as usize;
        let d = i32::from_le_bytes(
            group.body.fragment.bytes[offset + 3..offset + 7]
                .try_into()
                .unwrap(),
        );
        assert_eq!(
            (r.relocated_rva + 7).checked_add_signed(d),
            Some(r.target_rva)
        );
    }
    let file = |pc: u32| {
        let s = image.map().headers.section(pc).unwrap();
        (s.file_offset + pc - s.rva) as usize
    };
    let epilogue = group.sources[1].end_rva;
    let lea = site.source_rva;
    for (pos, value) in [
        (owner + 8, 32),
        (owner + 12, 40),
        (child + 11, 40),
        (lea + 2, 0x0d),
        (lea + 10, 32),
        (epilogue - 4, 40),
        (epilogue - 1, 0x90),
    ] {
        let mut bad = bytes.clone();
        assert_ne!(bad[file(pos)], value);
        bad[file(pos)] = value;
        let a = Analyzer::new(&bad).unwrap();
        assert!(
            RangeCompiler::new(&a).unwrap().compile(owner).is_err(),
            "{pos:x}"
        );
    }
    for dest in [owner, owner + 4, target + 1, group.sources[0].end_rva] {
        let mut bad = bytes.clone();
        bad[file(lea + 3)..file(lea + 7)]
            .copy_from_slice(&((i64::from(dest) - i64::from(lea) - 7) as i32).to_le_bytes());
        let a = Analyzer::new(&bad).unwrap();
        assert!(
            RangeCompiler::new(&a).unwrap().compile(owner).is_err(),
            "{dest:x}"
        );
    }
}

#[test]
fn guarded_tail_requires_a_saved_home_on_every_framed_exit() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("saved_guard_ok", 48, "", "mov 48(%rsp),%rbx"),
        ("saved_guard_wrong_unwind", 56, "", "mov 48(%rsp),%rbx"),
        ("saved_guard_missing", 48, "", ""),
        ("saved_guard_slot", 48, "", "mov 56(%rsp),%rbx"),
        (
            "saved_guard_alias",
            48,
            "movb $0,55(%rsp)",
            "mov 48(%rsp),%rbx",
        ),
        (
            "saved_guard_skip",
            48,
            "test %edx,%edx\nje 1f",
            "mov 48(%rsp),%rbx",
        ),
        (
            "saved_guard_bypass",
            48,
            "test %edx,%edx\nje 2f",
            "mov 48(%rsp),%rbx",
        ),
    ];
    for (name, offset, body, restore) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long {name}_target - . - 4
.seh_endproc
.seh_proc {name}_target
{name}_target:
test %rcx,%rcx
je 2f
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,{offset}
.seh_endprologue
mov %rcx,%rbx
{body}
{restore}
1:
add $32,%rsp
pop %rdi
2:
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("saved_guard.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "saved_guard");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let mut trace = vec![];
        let result = index.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, format!("{e:#}")))
        });
        if name == "saved_guard_ok" {
            let Ok(CompiledRange::Fixed(body)) = result else {
                panic!("missing saved guarded tail {trace:?}")
            };
            assert_eq!(body.tails.len(), 1);
            let edge = &body.tails[0];
            assert_eq!(edge.extended_frames, [edge.target_rva]);
            assert!(edge.required.is_empty());
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
}

#[test]
fn tail_probe_checks_homes_continuation_and_bypass() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\nfake_helper:\nret\n");
    let target = r#"
test %rcx,%rcx
je 2f
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
mov $32,%eax
call ___chkstk_ms
1:
sub %rax,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
mov %rcx,%rbx
mov 48(%rsp),%rbx
add $32,%rsp
pop %rdi
2:
ret"#;
    let cases = [
        ("probe_guarded", target.to_owned(), true),
        (
            "probe_saved",
            target.replace("test %rcx,%rcx\nje 2f", ""),
            true,
        ),
        (
            "probe_arg",
            target
                .replace("mov %rbx,8", "mov %rdx,16")
                .replace(".seh_savereg %rbx,48", "")
                .replace("mov %rcx,%rbx\nmov 48(%rsp),%rbx", ""),
            true,
        ),
        (
            "probe_read",
            target.replace("test %rcx,%rcx", "cmpq $0,8(%rsp)"),
            false,
        ),
        (
            "probe_fake",
            target.replace("___chkstk_ms", "fake_helper"),
            false,
        ),
        ("probe_size", target.replace("$32,%eax", "$48,%eax"), false),
        ("probe_unwind", target.replace("%rbx,48", "%rbx,56"), false),
        (
            "probe_missing",
            target.replace("mov 48(%rsp),%rbx", ""),
            false,
        ),
        (
            "probe_overlap",
            target.replace("mov %rcx,%rbx", "movb $0,55(%rsp)"),
            false,
        ),
        (
            "probe_reenter",
            target.replace("mov %rcx,%rbx", "test %edx,%edx\nje 1b"),
            false,
        ),
        (
            "probe_skip",
            target.replace("mov %rcx,%rbx", "test %edx,%edx\nje 2f"),
            false,
        ),
        (
            "probe_late_write",
            target.replace("add $32,%rsp", "xor %ebx,%ebx\nadd $32,%rsp"),
            false,
        ),
    ];
    for (name, code, _) in &cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long {name}_target - . - 4
.seh_endproc
.seh_proc {name}_target
{name}_target:
{code}
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("tail_probe.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "tail_probe");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, _, expected) in cases {
        let mut trace = vec![];
        let result = index.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, format!("{e:#}")))
        });
        if expected {
            let Ok(CompiledRange::Fixed(body)) = result else {
                panic!("{name}: {trace:?}")
            };
            assert_eq!(body.tails.len(), 1);
            let edge = &body.tails[0];
            assert_eq!(edge.extended_frames, [edge.target_rva]);
            assert!(edge.required.is_empty());
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
}

#[test]
fn chained_store_requires_a_heap_or_null_result_on_every_return() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\nopaque:\nret\n");
    let cases = [
        ("fresh", "HeapAlloc", "xor %eax,%eax", "", true),
        ("borrow", "HeapAlloc", "mov %rcx,%rax", "", false),
        ("partial", "HeapAlloc", "xor %ax,%ax", "", false),
        (
            "replace",
            "HeapAlloc",
            "xor %eax,%eax",
            "mov %rdx,%rax",
            false,
        ),
        ("unknown", "GetProcessHeap", "xor %eax,%eax", "", false),
    ];
    for (name, import, fallback, after, _) in cases {
        writeln!(
            asm,
            r#"
.text
.seh_proc {name}_helper
{name}_helper:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %rcx,%rcx
je 1f
call *__imp_{import}(%rip)
{after}
jmp 2f
1:
{fallback}
2:
add $40,%rsp
ret
.seh_endproc
.globl {name}
{name}:
sub $40,%rsp
call opaque
call {name}_helper
test %rax,%rax
jne {name}_child
add $40,%rsp
ret
{name}_child:
movl $7,(%rax)
mov %rbx,32(%rsp)
{name}_saved:
mov %rax,%rbx
mov 32(%rsp),%rbx
add $40,%rsp
ret
{name}_end:
.section .xdata,"dr"
.balign 4
{name}_parent_info:
.byte 1,4,1,0,4,66,0,0
{name}_child_info:
.byte 33,{name}_saved-{name}_child,2,0,{name}_saved-{name}_child,52,4,0
.rva {name},{name}_child,{name}_parent_info
.section .pdata,"dr"
.rva {name},{name}_child,{name}_parent_info
.rva {name}_child,{name}_end,{name}_child_info
"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("heap_chain.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "heap_chain");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, _, _, expected) in cases {
        let root = entry(&a, name);
        let child = a.map().lookup(root).unwrap().range.end_rva;
        for start in [root, child] {
            let mut trace = vec![];
            let result = compiler.compile_traced(start, |s, e| trace.push((s, format!("{e:#}"))));
            if expected {
                assert!(
                    matches!(result, Ok(CompiledRange::Joined(_))),
                    "{name} {trace:?}"
                );
            } else {
                assert!(
                    result.is_err()
                        && trace
                            .iter()
                            .any(|(_, why)| why.contains("unverified interleaved instruction")),
                    "{name} {trace:?}"
                );
            }
        }
    }
}

#[test]
fn relocated_tail_tracks_working_rbp_and_incoming_bytes() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("working", "mov 16(%rbp),%rax", "pop %rbp"),
        ("partial", "mov $1,%bpl\nmov 16(%rbp),%rax", "pop %rbp"),
        ("incoming", "mov 48(%rbp),%rax", "pop %rbp"),
        ("protected", "lea 8(%rbp),%rax", "pop %rbp"),
        ("wrong_pop", "mov 16(%rbp),%rax", "pop %rbx"),
        ("scaled", "mov 16(%rbp,%rcx,8),%rax", "pop %rbp"),
        ("reenter", "test %edx,%edx\nje 1b", "pop %rbp"),
    ];
    for (name, body, pop) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long {name}_target - . - 4
.seh_endproc
.seh_proc {name}_target
{name}_target:
mov %rcx,8(%rsp)
push %rbp
.seh_pushreg %rbp
1:
mov %rsp,%rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
{body}
add $32,%rsp
{pop}
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("working.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "working");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let mut trace = vec![];
        let result = index.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, e.to_string()))
        });
        if name == "working" {
            let Ok(CompiledRange::Fixed(body)) = result else {
                panic!("missing working frame {trace:?}")
            };
            assert_eq!(body.tails.len(), 1);
            let edge = &body.tails[0];
            assert_eq!(edge.extended_frames, [edge.target_rva]);
            assert!(edge.required.is_empty());
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
}

#[test]
fn relocated_tail_checks_delayed_integer_saves_on_both_paths() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("late", "", "", "mov 32(%rsp),%rbx"),
        ("before", "xor %ebx,%ebx", "", "mov 32(%rsp),%rbx"),
        ("bypass", "test %edx,%edx\nje 2f", "", "mov 32(%rsp),%rbx"),
        ("overlap", "", "movb $1,39(%rsp)", "mov 32(%rsp),%rbx"),
        ("missing", "", "", "nop"),
        ("wrong_slot", "", "", "mov 40(%rsp),%rbx"),
    ];
    for (name, before, body, restore) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
add $40,%rsp
.byte 0xe9
.long {name}_target - . - 4
.seh_endproc
.seh_proc {name}_target
{name}_target:
push %rdi
.seh_pushreg %rdi
sub $48,%rsp
.seh_stackalloc 48
test %rcx,%rcx
jne 1f
add $48,%rsp
pop %rdi
ret
1:
{before}
mov %rbx,32(%rsp)
.seh_savereg %rbx,32
.seh_endprologue
2:
mov %rcx,%rbx
{body}
mov %rbx,%rax
{restore}
add $48,%rsp
pop %rdi
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("delayed.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "delayed");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let mut trace = vec![];
        let result = index.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, e.to_string()))
        });
        if name == "late" {
            let Ok(CompiledRange::Fixed(body)) = result else {
                panic!("missing delayed home {trace:?}")
            };
            assert_eq!(body.tails.len(), 1);
            let edge = &body.tails[0];
            assert_eq!(edge.extended_frames, [edge.target_rva]);
            assert!(edge.required.is_empty());
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
}

#[test]
fn relocated_capture_survives_pushes_but_not_a_clobber_or_slot_conflict() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    let cases = [
        ("captured", "", 8, 48),
        ("clobber", "xor %eax,%eax", 8, 48),
        ("clobber_byte", "mov $1,%al", 8, 48),
        ("collision", "", 32, 72),
        ("mismatch", "", 8, 64),
        ("return_slot", "", 0, 40),
    ];
    for (name, before, offset, slot) in cases {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
mov %rsp,%rax
mov %rbx,16(%rax)
mov %r9d,32(%rax)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,56
mov %ecx,%edi
{before}
mov %r12,{offset}(%rax)
.seh_savereg %r12,{slot}
.seh_endprologue
mov %rdi,%r12
mov %r12,%rbx
mov %rbx,%rax
mov {slot}(%rsp),%r12
mov 56(%rsp),%rbx
add $32,%rsp
pop %rdi
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.path().join("captured.s"), asm).unwrap();
    let bytes = assembly_image(dir.path(), "captured");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    for (name, ..) in cases {
        let mut trace = vec![];
        let result = index.compile_traced(entry(&a, name), |stage, e| {
            trace.push((stage, e.to_string()))
        });
        if name == "captured" {
            assert!(matches!(result, Ok(CompiledRange::Fixed(_))), "{trace:?}");
        } else {
            assert!(result.is_err(), "{name} {trace:?}");
        }
    }
}

#[test]
fn local_unwind_from_a_filter_landing_or_shared_loop_needs_a_proven_target() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("runtime.def"),
        "LIBRARY VCRUNTIME140.dll\nEXPORTS\n__C_specific_handler\n_local_unwind\n",
    )
    .unwrap();
    run(
        dir,
        Path::new("dlltool"),
        &["-d", "runtime.def", "-l", "runtime.a"],
    );
    fs::write(
        dir.join("resume.s"),
        r#"
.text
.globl landing_owner,loop_owner,filter,cleanup,again,returning,done
.seh_proc landing_owner
landing_owner:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
mov %rsp,40(%rsp)
movl $0,32(%rsp)
protected:
mov $42,%ecx
call helper
jmp ordinary
landing:
incl 32(%rsp)
lea done(%rip),%rdx
mov 40(%rsp),%rcx
call _local_unwind
nop
ordinary:
incl 32(%rsp)
done:
mov 32(%rsp),%eax
add $56,%rsp
ret
.seh_handler __C_specific_handler,@unwind,@except
.seh_handlerdata
.long 2
.rva protected,landing,filter,landing
.rva protected,ordinary,cleanup
.long 0
.text
.seh_endproc
.p2align 4
.seh_proc helper
helper:
.seh_endprologue
mov %ecx,%eax
ret
.seh_endproc
.p2align 4
.seh_proc loop_owner
loop_owner:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
mov %rsp,40(%rsp)
movl $0,32(%rsp)
jmp test_count
again:
incl 32(%rsp)
test_count:
cmpl $8,32(%rsp)
jae finish
inner:
incl 32(%rsp)
inner_end:
incl 32(%rsp)
lea again(%rip),%rdx
mov 40(%rsp),%rcx
call _local_unwind
nop
outer_end:
incl 32(%rsp)
jmp again
finish:
mov 32(%rsp),%eax
add $56,%rsp
ret
.seh_handler __C_specific_handler,@unwind
.seh_handlerdata
.long 2
.rva inner,inner_end,returning
.long 0
.rva inner,outer_end,cleanup
.long 0
.text
.seh_endproc
.macro action name
.p2align 4
.seh_proc \name
\name:
.byte 0x40,0x55
.seh_pushreg rbp
sub $32,%rsp
.seh_stackalloc 32
.seh_endprologue
.byte 0x48,0x8b,0xea
.endm
.macro end_action
add $32,%rsp
pop %rbp
ret
int3
.seh_endproc
.endm
action filter
mov %rcx,%rax
mov (%rax),%rax
test %rax,%rax
je filter_end
mov $1,%eax
filter_end:
end_action
action cleanup
incl 32(%rbp)
end_action
action returning
incl 32(%rbp)
lea again(%rip),%rdx
mov 40(%rbp),%rcx
call _local_unwind
nop
end_action
"#,
    )
    .unwrap();
    gcc(
        dir,
        &[
            "-nostdlib",
            "-shared",
            "resume.s",
            "runtime.a",
            "-Wl,--export-all-symbols",
            "-Wl,--entry,0",
            "-o",
            "resume.dll",
        ],
    );
    let bytes = fs::read(dir.join("resume.dll")).unwrap();
    let image = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&image).unwrap();
    let file = |pc: u32| {
        let s = image.map().headers.section(pc).unwrap();
        (s.file_offset + pc - s.rva) as usize
    };
    let check = |name: &str, target: &str, expected: usize| {
        let owner = entry(&image, name);
        let body = index.compile(owner).unwrap();
        let frag = match &body {
            CompiledRange::Exception(e) if expected == 1 => &e.fragment,
            CompiledRange::Joined(j) if expected == 2 => {
                assert_eq!(j.funclets.len(), 1);
                &j.body.fragment
            }
            _ => panic!("unexpected product for {name}"),
        };
        let refs = frag
            .references
            .iter()
            .filter(|r| r.kind == "local_unwind")
            .collect::<Vec<_>>();
        assert_eq!(refs.len(), expected);
        for r in refs {
            let dest = entry(&image, target);
            assert_eq!(r.target_rva, frag.begin_rva + (dest - owner));
            let off = (r.relocated_rva - frag.begin_rva) as usize;
            let delta = i32::from_le_bytes(frag.bytes[off + 3..off + 7].try_into().unwrap());
            assert_eq!(
                (r.relocated_rva + 7).checked_add_signed(delta),
                Some(r.target_rva)
            );
            for wrong in [owner, dest + 1] {
                let mut bad = bytes.clone();
                let pos = file(r.source_rva + 3);
                bad[pos..pos + 4]
                    .copy_from_slice(&((wrong as i32) - (r.source_rva as i32) - 7).to_le_bytes());
                let a = Analyzer::new(&bad).unwrap();
                assert!(RangeCompiler::new(&a).unwrap().compile(owner).is_err());
            }
        }
    };
    check("landing_owner", "done", 1);
    check("loop_owner", "again", 2);
    // The unwind LEAs alone cannot establish a loop header.
    let loop_start = entry(&image, "loop_owner");
    let latch = image
        .at(loop_start)
        .unwrap()
        .instructions()
        .find(|l| {
            l.instruction.mnemonic == "jmp"
                && l.instruction.direct_target() == Some(i64::from(entry(&image, "again")))
        })
        .unwrap()
        .rva;
    let mut changed = bytes.clone();
    assert_eq!(bytes[file(latch)], 0xeb);
    changed[file(latch + 1)] = 0;
    let changed = Analyzer::new(&changed).unwrap();
    assert!(
        RangeCompiler::new(&changed)
            .unwrap()
            .compile(loop_start)
            .is_err()
    );
    for (name, at) in [("landing_owner", "filter"), ("loop_owner", "cleanup")] {
        let mut bad = bytes.clone();
        let pos = file(entry(&image, at) + 9);
        bad[pos..pos + 3].copy_from_slice(&[0xff, 0x45, 40]);
        let a = Analyzer::new(&bad).unwrap();
        assert!(
            RangeCompiler::new(&a)
                .unwrap()
                .compile(entry(&image, name))
                .is_err()
        );
    }
}
