use super::*;
use volcanica::codegen::framed::{CallerIndex, compile_with_tails};

#[test]
fn restore_frame_forward_stack_and_relink_two_tail_jumps() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let asm = include_str!("../native/tail_calls.s");
    let (relay, rest) = asm.split_once(".globl offset_tail").unwrap();
    let (_, target) = rest.split_once(".globl local_sum").unwrap();
    fs::write(dir.join("paths.def"), "EXPORTS\nrelay\nbare\n").unwrap();
    fs::write(dir.join("check.c"), include_str!("../native/tail_calls.c")).unwrap();
    let build = |source: &str| {
        fs::write(dir.join("paths.s"), source).unwrap();
        gcc(
            dir,
            &[
                "-shared",
                "paths.s",
                "paths.def",
                "-Wl,--out-implib,paths.a",
                "-o",
                "paths.dll",
            ],
        );
        fs::read(dir.join("paths.dll")).unwrap()
    };
    let image = build(asm);
    let a = Analyzer::new(&image).unwrap();
    let at = direct_destination(&a, "relay");
    let bare = entry(&a, "bare");
    assert!(compile_independent(&a, at, 6).is_err());
    assert!(compile_with_tails(&a, bare, 5).is_err());
    assert!(compile_with_tails(&a, at, 5).is_err());
    let index = CallerIndex::build(&a).unwrap();
    let (wrapper, contract) = index.compile_with_tails(at).unwrap();
    let wrapper = wrapper.unwrap();
    let contract = contract.unwrap();
    assert_eq!(contract.minimum_slots, 6);
    assert_eq!(contract.required, vec![40..56]);
    assert_eq!(contract.callers.len(), 1);
    assert!(index.compile_with_tails(bare).unwrap().0.is_none());
    let simple = compile_with_tails(&a, bare, 6).unwrap();
    let dest = wrapper.tails[0].target_rva;
    for body in [&wrapper, &simple] {
        assert!(body.calls.is_empty() && body.fragment.boundaries.is_empty());
        assert_eq!(body.tails.len(), 1);
        let t = &body.tails[0];
        assert_eq!(t.required, vec![40..56]);
        assert_eq!((t.target_rva, t.rsp_delta), (dest, 0));
        assert_eq!(body.fragment.bytes[t.offset as usize], 0xe9);
        let original = a.at(body.fragment.entry_rva).unwrap();
        assert_eq!(original.instructions().last().unwrap().instruction.len, 2);
    }
    let mut input = std::collections::BTreeMap::new();
    for reg in ir::Location::GPRS {
        input.insert(reg, 7);
    }
    input.insert(ir::Location::Rsp, 0x2008);
    input.insert(ir::Location::ImageBase, a.map().headers.preferred_base);
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x1000, 0x1030).unwrap();
    mem.insert_writable(0x2030, &[0x55; 16]).unwrap();
    let (out, _) = wrapper
        .source
        .run_checked(&wrapper.generated, &input, &mem, 2000)
        .unwrap();
    let stop = out.frontier.unwrap();
    assert_eq!(stop.transfer, ir::Transfer::DirectJump);
    assert!(stop.continuation_rva.is_none() && out.calls.is_empty());
    assert_eq!(
        out.outputs[&ir::Location::Rsp].concrete(ir::Type::I64),
        Some(0x2008)
    );
    assert_eq!(out.written[&0x2030].concrete(ir::Type::I8), Some(0x55 ^ 7));
    assert!(!out.written.contains_key(&0x2038));
    let check = |entry: u32, jump: u32| {
        run(
            dir,
            &dir.join("check.exe"),
            &[&entry.to_string(), &jump.to_string()],
        )
    };
    gcc(dir, &["-O2", "check.c", "paths.a", "-o", "check.exe"]);
    check(at, wrapper.tails[0].site_rva);
    let mut rebuilt = relay.to_owned();
    // Relocate the target ahead of both wrappers and reverse their order.
    writeln!(rebuilt, ".globl local_sum{target}").unwrap();
    emit("bare", &simple, dest, &mut rebuilt);
    emit("offset_tail", &wrapper, dest, &mut rebuilt);
    let output = build(&rebuilt);
    let linked = Analyzer::new(&output).unwrap();
    let moved = direct_destination(&linked, "relay");
    assert_ne!(at, moved);
    let moved_target = compile_with_tails(&linked, moved, 6).unwrap().tails[0].target_rva;
    assert_ne!(dest, moved_target);
    for (start, old) in [(moved, &wrapper), (entry(&linked, "bare"), &simple)] {
        let body = compile_with_tails(&linked, start, 6).unwrap();
        assert_eq!(body.tails[0].target_rva, moved_target);
        assert_eq!(body.unwind_bytes, old.unwind_bytes);
        let u = linked.map().lookup(start).unwrap();
        old.frame.check_unwind(u.unwind.as_ref().unwrap()).unwrap();
        assert_eq!(u.range.end_rva - start, old.fragment.bytes.len() as u32);
        let section = linked.map().headers.section(start).unwrap();
        let file = (section.file_offset + start - section.rva) as usize;
        let mut expected = old.fragment.bytes.clone();
        let disp = i32::try_from(i64::from(moved_target) - i64::from(u.range.end_rva)).unwrap();
        expected[old.tails[0].offset as usize + 1..].copy_from_slice(&disp.to_le_bytes());
        assert_eq!(output[file..file + expected.len()], expected);
    }
    check(moved, moved + wrapper.tails[0].offset);
    println!(
        "131072 native results and 7 Windows unwind positions per DLL across two relocated tail jumps"
    );
}

#[test]
fn tail_contracts_follow_chains_and_reject_unproved_exits() {
    // Offline-only cases, including intentionally invalid stack restoration.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let mut exports = String::from("EXPORTS\n");
    for (name, prologue, code) in [
        ("six", "", "movq 48(%rsp),%rax\nret"),
        ("forward", "", "jmp six"),
        ("chain", "", "jmp forward"),
        ("maybe", "", "testq %rcx,%rcx\njz 1f\njmp six\n1: ret"),
        (
            "bad_pop",
            "pushq %rbx\n.seh_pushreg rbx",
            "popq %rdi\njmp six",
        ),
        (
            "bad_release",
            "subq $40,%rsp\n.seh_stackalloc 40",
            "addq $32,%rsp\njmp six",
        ),
        ("live_frame", "pushq %rbx\n.seh_pushreg rbx", "jmp six"),
        ("alias", "", "movq %rax,8(%rsp,%rcx,8)\njmp six"),
        ("clobber", "", "movq %rdx,(%rsp)\njmp six"),
        ("indirect", "", "jmp *%rax"),
        ("opaque", "", "jmp indirect"),
        ("interior", "", "jmp six+5"),
        ("conditional", "", "testq %rax,%rax\njnz six\nret"),
        ("outside", "", "movq 136(%rsp),%rax\nret"),
        ("too_wide", "", "jmp outside"),
    ] {
        writeln!(exports, "{name}").unwrap();
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{prologue}\n.seh_endprologue\n{code}\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("offline.s"), asm).unwrap();
    fs::write(dir.join("offline.def"), exports).unwrap();
    gcc(
        dir,
        &["-shared", "offline.s", "offline.def", "-o", "offline.dll"],
    );
    let bytes = fs::read(dir.join("offline.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    for name in ["forward", "chain", "maybe"] {
        let at = entry(&a, name);
        assert!(compile_with_tails(&a, at, 5).is_err());
        let body = compile_with_tails(&a, at, 6).unwrap_or_else(|e| panic!("{name}: {e:#}"));
        assert_eq!(body.tails.len(), 1);
        assert_eq!(body.tails[0].required, vec![48..56]);
    }
    for name in [
        "bad_pop",
        "bad_release",
        "live_frame",
        "alias",
        "clobber",
        "indirect",
        "opaque",
        "interior",
        "conditional",
        "too_wide",
    ] {
        assert!(
            compile_with_tails(&a, entry(&a, name), 16).is_err(),
            "{name}"
        );
    }
}

#[test]
fn tail_index_guards_and_leaf_frames() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(
        r#".text
.globl inferred_sum
inferred_sum:
lea 7(%rcx),%rax
ret
.globl uses_sum
.seh_proc uses_sum
uses_sum:
.seh_endprologue
jmp inferred_sum
.seh_endproc
"#,
    );
    for (name, guard) in [
        ("bounded", "cmp $3,%rdx\nja 1f"),
        ("one_based", "lea -1(%rdx),%rax\ncmp $3,%rax\njae 1f"),
        ("overrun", "cmp $4,%rdx\nja 1f"),
        ("partial_index", "cmp $3,%dl\nja 1f"),
        ("changed_index", "cmp $3,%rdx\nja 1f\nmov %rcx,%rdx"),
        (
            "unchecked_join",
            "test %rcx,%rcx\nje 2f\ncmp $3,%rdx\nja 1f\n2: nop",
        ),
    ] {
        writeln!(
            asm,
            r#"
.globl root_{name}
.seh_proc root_{name}
root_{name}:
.seh_endprologue
jmp callee_{name}
.seh_endproc
.seh_proc callee_{name}
callee_{name}:
sub $72,%rsp
.seh_stackalloc 72
movapd %xmm6,48(%rsp)
.seh_savexmm xmm6,48
.seh_endprologue
{guard}
shl $3,%rdx
mov %rcx,16(%rsp,%rdx)
1:
movapd 48(%rsp),%xmm6
add $72,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("bounds.s"), asm).unwrap();
    let bytes = assembly_image(dir, "bounds");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let CompiledRange::Independent(leaf, _) = compiler.compile(entry(&a, "inferred_sum")).unwrap()
    else {
        panic!("missing leaf")
    };
    assert!(leaf.unwind_bytes.is_empty());
    for name in [
        "bounded",
        "one_based",
        "overrun",
        "partial_index",
        "changed_index",
        "unchecked_join",
    ] {
        let pc = entry(&a, &format!("root_{name}"));
        for _ in 0..2 {
            let result = compiler.compile(pc);
            if matches!(name, "bounded" | "one_based") {
                result.unwrap();
            } else {
                assert!(result.is_err(), "{name}");
            }
        }
    }
}

#[test]
fn fixed_tail_checks_the_restored_owner_and_each_incoming_slot() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let dir = tempfile::tempdir().unwrap();
    let source = r#"
.text
.macro root label,callee,width
.globl \label
.seh_proc \label
\label:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
.if \width==8
mov %rcx,32(%rsp)
.else
mov %ecx,32(%rsp)
.endif
call \callee
add $40,%rsp
ret
.seh_endproc
.endm
root direct_root,destination,8
root owner_root,owner,8

.macro start label
.seh_proc \label
\label:
mov %rbx,8(%rsp)
push %rdi
.seh_pushreg %rdi
sub $32,%rsp
.seh_stackalloc 32
.seh_savereg %rbx,48
.seh_endprologue
mov 80(%rsp),%rbx
.endm

start owner
mov %rbx,80(%rsp)
mov 48(%rsp),%rbx
add $32,%rsp
pop %rdi
.byte 0xe9
.long destination - . - 4
.seh_endproc

start destination
mov %rbx,%rax
mov 48(%rsp),%rbx
add $32,%rsp
pop %rdi
ret
.seh_endproc
"#;
    let build = |code: &str| {
        fs::write(dir.path().join("fixed_tail.s"), code).unwrap();
        assembly_image(dir.path(), "fixed_tail")
    };
    let image = build(source);
    let a = Analyzer::new(&image).unwrap();
    let dest = direct_destination(&a, "direct_root");
    let owner = direct_destination(&a, "owner_root");
    let index = RangeCompiler::new(&a).unwrap();
    let check =
        || {
            let mut trace = Vec::new();
            let result = index
                .compile_traced(dest, |stage, e| trace.push((stage, format!("{e:#}"))))
                .unwrap_or_else(|e| panic!("{e:#} {trace:?}"));
            let CompiledRange::Fixed(body) = result else {
                panic!("expected fixed destination")
            };
            assert!(trace.iter().any(|(stage, e)| *stage == "relocation retry"
                && e.contains("alternate incoming transfer")));
            index.verify_relocation_slots(dest, &body.fragment).unwrap();
            let contract = body.input_contract.as_ref().unwrap();
            assert_eq!(contract.required, vec![40..48]);
            assert!(contract.blocker.is_none());
            assert_eq!(contract.tail_callers.len(), 1);
            let via = &contract.tail_callers[0];
            assert_eq!(
                via.site_rva,
                a.map().lookup(owner).unwrap().range.end_rva - 5
            );
            assert_eq!(via.caller.entry_rva, owner);
            assert!(via.declared_widths.is_none());
            for c in [contract, &via.caller] {
                assert_eq!(c.required, vec![40..48]);
                assert!(c.blocker.is_none());
                assert_eq!(c.callers.len(), 1);
                assert!(c.callers[0].blocker.is_none() && c.callers[0].missing.is_empty());
            }
            body.fragment.bytes.clone()
        };
    let bytes = check();
    assert!(index.compile(owner).is_ok());
    assert_eq!(check(), bytes);
    for (old, new) in [
        ("destination,8", "destination,4"),
        ("owner,8", "owner,4"),
        ("start owner", ".globl owner\nstart owner"),
        ("root owner_root,owner,8", "root owner_root,destination,8"),
        (
            "start owner",
            ".seh_proc extra\nextra:\n.seh_endprologue\n.byte 0xe9\n.long owner - . - 4\n.seh_endproc\nstart owner",
        ),
        ("pop %rdi\n.byte", "pop %rbx\n.byte"),
        (
            "start owner",
            ".seh_proc extra\nextra:\n.seh_endprologue\n.byte 0xe9\n.long destination - . - 4\n.seh_endproc\nstart owner",
        ),
    ] {
        let image = build(&source.replacen(old, new, 1));
        let a = Analyzer::new(&image).unwrap();
        let dest = direct_destination(&a, "direct_root");
        let index = RangeCompiler::new(&a).unwrap();
        assert!(index.compile(dest).is_err(), "{new}");
    }
}
