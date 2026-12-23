use super::*;

#[test]
fn stack_cookie_round_trip_keeps_both_check_outcomes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let data = ".data\n.globl seed\nseed: .quad 0x123456789abcdef0\n.text\n";
    let source = r#"
.globl checked
.seh_proc checked
checked:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov seed(%rip),%r11
xor %rsp,%r11
mov %r11,32(%rsp)
mov 32(%rsp),%rax
xor %rsp,%rax
xor %rcx,%rax
cmp seed(%rip),%rax
jne 1f
mov $1,%eax
add $40,%rsp
ret
1:
xor %eax,%eax
add $40,%rsp
ret
.seh_endproc
"#;
    fs::write(dir.join("body.s"), format!("{data}{source}")).unwrap();
    fs::write(dir.join("exports.def"), "EXPORTS\nchecked\nseed DATA\n").unwrap();
    fs::write(
        dir.join("test.c"),
        r#"
#include <stdint.h>
__declspec(dllimport) int checked(uint64_t);
int main(void) {
    if (checked(0) != 1) return 1;
    for (unsigned i=0; i<64; ++i)
        if (checked(UINT64_C(1)<<i) != 0) return 2;
    return 0;
}
"#,
    )
    .unwrap();
    gcc(
        dir,
        &[
            "-shared",
            "body.s",
            "exports.def",
            "-Wl,--out-implib,original.a",
            "-o",
            "mix.dll",
        ],
    );
    gcc(dir, &["-O2", "test.c", "original.a", "-o", "test.exe"]);
    run(dir, &dir.join("test.exe"), &[]);
    let image = fs::read(dir.join("mix.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    let body = compile_independent(&a, entry(&a, "checked"), 4).unwrap();
    let mut asm = data.to_string();
    let refs: Vec<_> = body
        .fragment
        .fixups
        .iter()
        .filter_map(|f| match f.target {
            Reference::Image { rva } => Some(u32::try_from(rva).unwrap()),
            _ => None,
        })
        .collect();
    assert_eq!(refs.len(), 2);
    assert_eq!(refs[0], refs[1]);
    assert_eq!(
        body.fragment
            .instructions
            .iter()
            .filter(|ins| ins.decoded.mnemonic == "xor"
                && matches!(
                    ins.decoded.operands.get(1),
                    Some(volcanica::x64::Operand::Register {
                        name: "rsp",
                        bits: 64
                    })
                ))
            .count(),
        2
    );
    emit_with_symbols("checked", &body, &[(refs[0], "seed")], &mut asm);
    fs::write(dir.join("rebuilt.s"), asm).unwrap();
    fs::rename(dir.join("mix.dll"), dir.join("original.dll")).unwrap();
    gcc(
        dir,
        &["-shared", "rebuilt.s", "exports.def", "-o", "mix.dll"],
    );
    run(dir, &dir.join("test.exe"), &[]);
}
