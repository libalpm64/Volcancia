//! Static inspection only. The synthetic fast-fail path is never executed.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use std::{fs, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::framed::{CompiledRange, RangeCompiler},
};

fn fixture(homes: &str, body: &str) -> Vec<u8> {
    fixture_with_wrapper(
        homes,
        body,
        r#"
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
movl $8,%ecx
xorl %edx,%edx
xorq %r8,%r8
call observer
addq $40,%rsp
ret
"#,
    )
}

fn fixture_with_wrapper(homes: &str, body: &str, caller: &str) -> Vec<u8> {
    fixture_with_metadata(homes, body, caller, "")
}

fn fixture_with_metadata(homes: &str, body: &str, caller: &str, extra: &str) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("pc.s"),
        format!(
            r#"
.text
.globl wrapper
.seh_proc wrapper
wrapper:
{caller}
.seh_endproc

.p2align 4
.seh_proc observer
observer:
{homes}
subq $56,%rsp
.seh_stackalloc 56
.seh_endprologue
testl %ecx,%ecx
jz fallback
int $0x29
fallback:
movq 56(%rsp),%rax
movq %rax,observed(%rip)
leaq 56(%rsp),%rax
addq $8,%rax
movq %rax,home_address(%rip)
{body}
addq $56,%rsp
ret
.seh_endproc
.data
.p2align 3
observed: .quad 0
home_address: .quad 0
sample: .quad 1
arguments: .zero 128
{extra}
"#
        ),
    )
    .unwrap();
    for (tool, args) in [
        ("as", &["-o", "pc.o", "pc.s"][..]),
        (
            "ld",
            &[
                "-shared",
                "--export-all-symbols",
                "-e",
                "0",
                "-o",
                "pc.dll",
                "pc.o",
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
    fs::read(dir.path().join("pc.dll")).unwrap()
}

fn wrapper_and_observer(a: &Analyzer<'_>) -> (u32, u32) {
    let owner = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "wrapper"))
        .unwrap()
        .0;
    let observer = a
        .at(owner)
        .unwrap()
        .instructions()
        .find_map(|l| l.instruction.direct_target())
        .unwrap();
    (owner, observer.try_into().unwrap())
}

fn check(bytes: &[u8], accepted: bool) {
    let analyzer = Analyzer::new(bytes).unwrap();
    let (owner, entry) = wrapper_and_observer(&analyzer);
    let compiler = RangeCompiler::new(&analyzer).unwrap();
    let mut errors = vec![];
    let result = compiler.compile_traced(entry, |stage, e| errors.push((stage, format!("{e:#}"))));
    if !accepted {
        assert!(result.is_err(), "unexpected protected-slot write");
        return;
    }
    let Ok(CompiledRange::Fixed(body)) = result else {
        panic!("{errors:?}")
    };
    let pin = body.pinned_return.as_ref().unwrap();
    assert_eq!(pin.caller_rva(), owner);
    assert!(
        body.paired_reads
            .iter()
            .any(|event| event.source_rva == pin.read_rva()
                && event.entry_offset == 0
                && event.bytes == 8
                && event.read
                && !event.write)
    );
    assert_eq!(body.fragment.retained, 0);
    compiler
        .verify_relocation_slots(entry, &body.fragment)
        .unwrap();
}

#[test]
fn indexed_diagnostic_writes_stay_inside_the_private_allocation() {
    let store = |factor: i32| {
        format!(
            r#"
movl $8,%eax
imulq ${factor},%rax,%rax
movq sample(%rip),%rcx
movq %rcx,32(%rsp,%rax)
"#
        )
    };
    for (factor, valid) in [(1, true), (3, false)] {
        let bytes = fixture("movq %rcx,8(%rsp)", &(store(0) + &store(factor)));
        check(&bytes, valid);
    }
}

#[test]
fn diagnostic_home_values_remain_distinct_from_the_return_slot() {
    let homes = "movq %r8,24(%rsp)\nmovl %edx,16(%rsp)\nmovl %ecx,8(%rsp)";
    let body = r#"
cmpl $0,72(%rsp)
jbe finish
cmpq $0,80(%rsp)
jne finish
movl $0,72(%rsp)
finish:
cmpl $14,72(%rsp)
jbe count
decl 72(%rsp)
count:
movl 72(%rsp),%eax
incl %eax
movl %eax,sample(%rip)
movl $8,%eax
imulq $0,%rax,%rax
leaq arguments(%rip),%rcx
movl 64(%rsp),%edx
movq %rdx,(%rcx,%rax)
movl $0,32(%rsp)
jmp bounds
advance:
incl 32(%rsp)
bounds:
movl 72(%rsp),%eax
cmpl %eax,32(%rsp)
jae done
movl 32(%rsp),%eax
movl 32(%rsp),%ecx
incl %ecx
movl %ecx,%ecx
leaq arguments(%rip),%rdx
movq 80(%rsp),%r8
movq (%r8,%rax,8),%rax
movq %rax,(%rdx,%rcx,8)
jmp advance
done:
"#;
    check(&fixture(homes, body), true);
    check(
        &fixture(homes, &body.replace("movl $0,72(%rsp)", "movl $0,56(%rsp)")),
        false,
    );
}

const CHECKER: &str = r#"
.seh_endprologue
cmpq sample(%rip),%rcx
jne failure
rolq $16,%rcx
testw $65535,%cx
jne bad
ret
bad: rorq $16,%rcx
failure:
.byte 0xe9
.long observer - . - 4
"#;

#[test]
fn unchanged_checker_must_transfer_without_changing_rsp() {
    for (code, ok) in [
        (CHECKER.to_owned(), true),
        (CHECKER.replace("rorq $16", "rorq $15"), false),
    ] {
        let bytes = fixture_with_wrapper("movq %rcx,8(%rsp)", "", &code);
        let a = Analyzer::new(&bytes).unwrap();
        let owner = *a
            .map()
            .exports
            .iter()
            .find(|(_, v)| v.iter().any(|n| n == "wrapper"))
            .unwrap()
            .0;
        let row = a.map().lookup(owner).unwrap();
        let entry = a
            .at(owner)
            .unwrap()
            .instructions()
            .last()
            .unwrap()
            .instruction
            .direct_target()
            .unwrap() as u32;
        let c = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = c.compile_traced(entry, |stage, e| trace.push((stage, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err());
            continue;
        }
        let Ok(CompiledRange::Fixed(body)) = result else {
            panic!("{trace:?}")
        };
        let pin = body.pinned_return.as_ref().unwrap();
        assert!(pin.is_tail());
        let mut caller = a.code_bytes(owner, row.range.end_rva).unwrap().to_vec();
        let base = a.map().headers.preferred_base;
        assert!(!pin.matches_caller(base, owner, &caller));
        let displacement =
            i32::try_from(i64::from(body.fragment.begin_rva) - i64::from(row.range.end_rva))
                .unwrap();
        let pos = caller.len() - 4;
        caller[pos..].copy_from_slice(&displacement.to_le_bytes());
        assert!(pin.matches_caller(base, owner, &caller));
        caller[pos - 1] = 0xe8;
        assert!(!pin.matches_caller(base, owner, &caller));
    }
}

fn guarded_fixture(wrapper: &str, extra: &str) -> Vec<u8> {
    let metadata = format!(
        r#"
.section .rdata,"dr"
.balign 8
.long 148
.zero 124
.quad targets
.quad 1
.long 0x500
targets: .rva observer
{extra}
"#
    );
    let mut bytes = fixture_with_metadata("movq %rcx,8(%rsp)", "", wrapper, &metadata);
    let a = Analyzer::new(&bytes).unwrap();
    let config = a
        .map()
        .headers
        .sections
        .iter()
        .find(|s| s.name == ".rdata")
        .unwrap();
    let rva = config.rva;
    let offset = config.file_offset as usize;
    assert_eq!(&bytes[offset..offset + 4], &148u32.to_le_bytes());
    // Make the linker's read-only fixture the PE32+ load config directory.
    let pe = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
    let directory = pe + 24 + 112 + 10 * 8;
    bytes[directory..directory + 4].copy_from_slice(&rva.to_le_bytes());
    bytes[directory + 4..directory + 8].copy_from_slice(&148u32.to_le_bytes());
    bytes
}

#[test]
fn guard_table_keeps_the_original_observer_as_its_only_indirect_target() {
    let materialized = r#"
.text
.seh_proc pointer
pointer:
.seh_endprologue
leaq observer(%rip),%rax
ret
.seh_endproc
"#;
    for (extra, guard_only, valid) in [
        ("", true, true),
        (".globl observer", false, false),
        (".data\n.quad observer", false, false),
        (materialized, true, false),
    ] {
        let bytes = guarded_fixture(CHECKER, extra);
        let a = Analyzer::new(&bytes).unwrap();
        let owner = wrapper_and_observer(&a).0;
        let graph = a.at(owner).unwrap();
        let jump = graph.instructions().last().unwrap();
        let entry = u32::try_from(jump.instruction.direct_target().unwrap()).unwrap();
        assert!(a.is_indirect_entry(entry));
        assert_eq!(a.is_guard_table_only(entry), guard_only);
        let compiler = RangeCompiler::new(&a).unwrap();
        let result = compiler.compile(entry);
        if !valid {
            assert!(result.is_err(), "unproven checker target: {extra}");
            continue;
        }
        let CompiledRange::Fixed(body) = result.unwrap() else {
            panic!("missing fixed observer")
        };
        let pin = body.pinned_return.as_ref().unwrap();
        assert!(pin.is_tail());
        assert_eq!(pin.call_rva(), jump.rva);
        assert_eq!(pin.caller_rva(), owner);
        assert_ne!(body.fragment.begin_rva, entry);
        assert!(!a.is_indirect_entry(body.fragment.begin_rva));
        compiler
            .verify_relocation_slots(entry, &body.fragment)
            .unwrap();
    }
    // Guard CF metadata alone cannot authorize a returning direct caller.
    let caller = r#"
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
call observer
addq $40,%rsp
ret
"#;
    check(&guarded_fixture(caller, ""), false);
}

#[test]
fn only_one_call_to_a_shared_diagnostic_may_be_redirected() {
    let wrapper = r#"
subq $40,%rsp
.seh_stackalloc 40
.seh_endprologue
testl %ecx,%ecx
jz fatal
call observer
addq $40,%rsp
ret
fatal:
call observer
int3
"#;
    let bytes = fixture_with_wrapper("movq %rcx,8(%rsp)", "", wrapper);
    let a = Analyzer::new(&bytes).unwrap();
    let owner = *a
        .map()
        .exports
        .iter()
        .find(|(_, v)| v.iter().any(|n| n == "wrapper"))
        .unwrap()
        .0;
    let end = a.map().lookup(owner).unwrap().range.end_rva;
    let graph = a.at(owner).unwrap();
    let calls: Vec<_> = graph
        .instructions()
        .filter(|l| l.instruction.mnemonic == "call")
        .collect();
    assert_eq!(calls.len(), 2);
    let entry = calls[1].instruction.direct_target().unwrap() as u32;
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut trace = vec![];
    let Ok(CompiledRange::Fixed(body)) =
        compiler.compile_traced(entry, |stage, e| trace.push((stage, format!("{e:#}"))))
    else {
        panic!("{trace:?}")
    };
    let pin = body.pinned_return.as_ref().unwrap();
    assert_eq!(pin.call_rva(), calls[1].rva);
    assert!(!pin.is_tail());
    let mut linked = a.code_bytes(owner, end).unwrap().to_vec();
    let base = a.map().headers.preferred_base;
    let pos = (pin.call_rva() - owner + 1) as usize;
    let disp =
        i32::try_from(i64::from(body.fragment.begin_rva) - i64::from(pin.call_rva() + 5)).unwrap();
    linked[pos..pos + 4].copy_from_slice(&disp.to_le_bytes());
    assert!(pin.matches_caller(base, owner, &linked));
    assert!(!pin.matches_caller(base + 1, owner, &linked));
    assert!(!pin.matches_caller(base, owner + 1, &linked));
    linked[(calls[0].rva - owner + 1) as usize] ^= 1;
    assert!(!pin.matches_caller(base, owner, &linked));
}

#[test]
fn prefixed_checker_requires_exact_control_flow_and_pinned_caller() {
    let prefixed = CHECKER
        .replace("jne ", ".byte 0xf2\njne ")
        .replace("\nret\n", "\n.byte 0xf2\nret\n");
    for (code, ok) in [
        (prefixed.clone(), true),
        (prefixed.replace("jne failure", "jne bad"), false),
        (prefixed.replace("jne bad", "jne failure"), false),
        (prefixed.replace("rorq $16", "rorq $15"), false),
        (prefixed.replace("0xf2\nret", "0xf3\nret"), false),
        (prefixed.replacen("0xf2", "0xf3", 1), false),
        (
            prefixed.replace(".seh_endprologue", ".seh_stackalloc 8\n.seh_endprologue"),
            false,
        ),
    ] {
        let bytes = fixture_with_wrapper("movq %rcx,8(%rsp)", "", &code);
        let a = Analyzer::new(&bytes).unwrap();
        let owner = *a
            .map()
            .exports
            .iter()
            .find(|(_, v)| v.iter().any(|n| n == "wrapper"))
            .unwrap()
            .0;
        let end = a.map().lookup(owner).unwrap().range.end_rva;
        assert_eq!(end - owner, 33);
        let original = a.code_bytes(owner, end).unwrap();
        let disp = i32::from_le_bytes(original[29..].try_into().unwrap());
        let entry = end.checked_add_signed(disp).unwrap();
        let c = RangeCompiler::new(&a).unwrap();
        let mut trace = vec![];
        let result = c.compile_traced(entry, |stage, e| trace.push((stage, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{code}");
            continue;
        }
        let Ok(CompiledRange::Fixed(body)) = result else {
            panic!("{trace:?}")
        };
        let pin = body.pinned_return.as_ref().unwrap();
        assert!(pin.is_tail());
        assert_eq!((pin.caller_rva(), pin.call_rva()), (owner, end - 5));
        let base = a.map().headers.preferred_base;
        let mut placed = original.to_vec();
        let disp = i32::try_from(i64::from(body.fragment.begin_rva) - i64::from(end)).unwrap();
        placed[29..].copy_from_slice(&disp.to_le_bytes());
        assert!(pin.matches_caller(base, owner, &placed));
        assert!(!pin.matches_caller(base + 1, owner, &placed));
        assert!(!pin.matches_caller(base, owner + 1, &placed));
        for offset in 0..placed.len() {
            placed[offset] ^= 1;
            assert!(!pin.matches_caller(base, owner, &placed));
            placed[offset] ^= 1;
        }
    }
}

#[test]
fn diagnostic_tail_requires_the_exact_checker_and_closed_reporter() {
    let relay = r#"
.text
.globl relay
.seh_proc relay
relay:
pushq %rbx
.seh_pushreg rbx
.seh_endprologue
movq %rcx,%rbx
popq %rbx
.byte 0xe9
.long wrapper - . - 4
.seh_endproc
"#;
    for (checker, extra, ok) in [
        (CHECKER.to_owned(), "", true),
        (CHECKER.replace("rorq $16", "rorq $15"), "", false),
        (CHECKER.to_owned(), "movq %rax,56(%rsp)", false),
        (CHECKER.to_owned(), "movq 96(%rsp),%rax", false),
    ] {
        let file = fixture_with_metadata("movq %rcx,8(%rsp)", extra, &checker, relay);
        let a = Analyzer::new(&file).unwrap();
        let compiler = RangeCompiler::new(&a).unwrap();
        for name in ["wrapper", "relay"] {
            let entry = *a
                .map()
                .exports
                .iter()
                .find(|(_, names)| names.iter().any(|n| n == name))
                .unwrap()
                .0;
            let mut trace = vec![];
            let result =
                compiler.compile_traced(entry, |stage, e| trace.push((stage, format!("{e:#}"))));
            if !ok {
                assert!(result.is_err(), "{name} {extra}");
                continue;
            }
            let Ok(CompiledRange::Fixed(body)) = result else {
                panic!("{name}: {trace:?}")
            };
            assert_eq!(body.tails.len(), 1);
            let tail = &body.tails[0];
            assert_eq!(tail.return_reads.len(), 1);
            assert!(tail.required.is_empty());
            assert_eq!(tail.rsp_delta, 0);
            assert_ne!(body.fragment.begin_rva, entry);
            let edge = a
                .at(entry)
                .unwrap()
                .instructions()
                .last()
                .unwrap()
                .instruction
                .direct_target()
                .unwrap();
            assert_eq!(i64::from(tail.target_rva), edge);
        }
    }
}

#[test]
fn bnd_slots_keep_prefix_and_relative_field() {
    use volcanica::x64::{decode_slot, decode_slot_with_pc_field, decode_typed, encode};
    for cc in 0x70..=0x7f {
        for delta in [0x80, 0xff, 0, 1, 0x7f] {
            let bytes = [0xf2, cc, delta];
            assert!(decode_typed(&bytes, 0x1000).is_err());
            let (branch, field) = decode_slot_with_pc_field(&bytes, 0x1000).unwrap();
            assert!(branch.is_bnd_transfer());
            assert_eq!(field, Some(2));
            assert_eq!(
                branch.direct_target(),
                Some(0x1003 + i64::from(delta as i8))
            );
            let encoded = encode::selected(&branch).unwrap();
            assert_eq!(encoded.bytes, bytes);
            assert_eq!(encoded.field, field);
        }
    }
    let ret = decode_slot(&[0xf2, 0xc3], 0).unwrap();
    assert!(ret.is_bnd_transfer());
    assert_eq!(encode::selected(&ret).unwrap().bytes, [0xf2, 0xc3]);
    assert!(!decode_slot(&[0xf3, 0xc3], 0).unwrap().is_bnd_transfer());
    for bad in [
        &[0xf2, 0x75][..],
        &[0xf2, 0xf2, 0xc3],
        &[0xf2, 0x40, 0xc3],
        &[0xf2, 0x90],
    ] {
        assert!(decode_slot(bad, 0).is_err());
    }
}

#[test]
fn bnd_slots_relocate_both_checker_branches_and_return() {
    let checker = CHECKER
        .replace("jne ", ".byte 0xf2\njne ")
        .replace("\nret\n", "\n.byte 0xf2\nret\n");
    let bytes = fixture_with_wrapper("movq %rcx,8(%rsp)", "", &checker);
    let a = Analyzer::new(&bytes).unwrap();
    let owner = *a
        .map()
        .exports
        .iter()
        .find(|(_, v)| v.iter().any(|n| n == "wrapper"))
        .unwrap()
        .0;
    let compiler = RangeCompiler::new(&a).unwrap();
    let mut trace = vec![];
    let result = compiler.compile_traced(owner, |stage, e| trace.push((stage, format!("{e:#}"))));
    let Ok(CompiledRange::Fixed(body)) = result else {
        panic!("{trace:?}")
    };
    assert_eq!(body.tails.len(), 1);
    assert_eq!(body.tails[0].return_reads.len(), 1);
    let mut moved = body.fragment;
    assert_ne!(moved.begin_rva, owner);
    assert_eq!(moved.bytes.len(), 33);
    compiler.verify_relocation_slots(owner, &moved).unwrap();
    for offset in [7, 9, 19, 21, 22] {
        moved.bytes[offset] ^= 1;
        assert!(compiler.verify_relocation_slots(owner, &moved).is_err());
        moved.bytes[offset] ^= 1;
    }
}
