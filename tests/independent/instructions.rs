use super::*;
use ir::{Location::*, Snapshot};
use std::collections::BTreeMap;
use volcanica::codegen::framed::compile_with_boundaries;

#[test]
fn native_integer_float_strings_and_gaps() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut asm = String::from(".text\n");
    let cases = [
        ("double_left", "", "mov %rdx,%rax\nshld %cl,%r8,%rax"),
        ("double_word", "", "mov %rdx,%rax\nshrd %cl,%r8w,%ax"),
        ("double_right", "", "mov %ecx,%eax\nshrd $9,%edx,%eax"),
        ("mask_ps", "", "movq %rcx,%xmm0\nmovmskps %xmm0,%eax"),
        ("mask_pd", "", "movq %rcx,%xmm1\nmovmskpd %xmm1,%eax"),
        (
            "copy_dwords",
            "push %rdi\n.seh_pushreg rdi\npush %rsi\n.seh_pushreg rsi",
            "mov %rcx,%rdi\nmov %rdx,%rsi\nmov %r8,%rcx\nrep movsl\npop %rsi\npop %rdi",
        ),
        (
            "fill_bytes",
            "push %rdi\n.seh_pushreg rdi",
            "mov %rcx,%rdi\nmov %rdx,%rax\nmov %r8,%rcx\nrep stosb\npop %rdi",
        ),
        (
            "copy_bytes",
            "push %rdi\n.seh_pushreg rdi\npush %rsi\n.seh_pushreg rsi",
            "mov %rcx,%rdi\nmov %rdx,%rsi\nmov %r8,%rcx\nrep movsb\npop %rsi\npop %rdi",
        ),
        ("exchange_byte", "", "mov %rcx,%rax\nxchg %ah,%al"),
        ("exchange_word", "", "xchg %edx,(%rcx)\nmov %edx,%eax"),
        (
            "bit_update",
            "",
            "mov %rcx,%rax\nbts %rdx,%rax\nbtr $17,%rax\nbtc $31,%rax",
        ),
        ("shift_pair", "", "shlx %rdx,%rcx,%r9\nshrx %rdx,%r9,%rax"),
        ("rotate_imm", "", "rorx $13,%rcx,%rax"),
        ("shift_signed", "", "sarx %rdx,%rcx,%rax"),
        ("widen", "", "mov %ecx,%eax\ncwde\ncdqe"),
        (
            "padding",
            "",
            "jmp 1f\n.rept 48\nnop\n.endr\n1: lea 3(%rcx),%rax",
        ),
        (
            "quotient_u",
            "",
            "mov %rdx,%r8\nxor %edx,%edx\nmov %rcx,%rax\ndiv %r8",
        ),
        (
            "quotient_s",
            "",
            "mov %rcx,%rax\nmov %rdx,%r8\ncqo\nmov %r8,%r9\nidiv %r9",
        ),
        ("product_high", "", "mov %rcx,%rax\nmul %rdx\nmov %rdx,%rax"),
        (
            "scalar",
            "",
            "cvtsi2sd %rcx,%xmm0\ncvtsi2sd %rdx,%xmm1\naddsd %xmm1,%xmm0\nmulsd %xmm1,%xmm0\nmovq %xmm0,%rax",
        ),
        ("truncate_d", "", "movq %rcx,%xmm0\ncvttsd2si %xmm0,%rax"),
        (
            "unordered",
            "",
            "movq %rcx,%xmm0\nmovq %rdx,%xmm1\nucomisd %xmm1,%xmm0\nsetp %al\nmovzbl %al,%eax",
        ),
        (
            "fill_dwords",
            "push %rdi\n.seh_pushreg rdi",
            "mov %rcx,%rdi\nmov %rdx,%rax\nmov %r8,%rcx\nrep stosl\nmov %rdi,%rax\npop %rdi",
        ),
        (
            "fill_words",
            "push %rdi\n.seh_pushreg rdi",
            "mov %rcx,%rdi\nmov %rdx,%rax\nmov %r8,%rcx\nrep stosq\npop %rdi",
        ),
        (
            "copy_words",
            "push %rdi\n.seh_pushreg rdi\npush %rsi\n.seh_pushreg rsi",
            "mov %rcx,%rdi\nmov %rdx,%rsi\nmov %r8,%rcx\nrep movsq\npop %rsi\npop %rdi",
        ),
    ];
    let rejected = [
        (
            "clobber_high",
            "",
            "mov %rdx,%r8\nxor %edx,%edx\nmov %ecx,%edx\nmov %rcx,%rax\ndiv %r8",
        ),
        (
            "bad_sign",
            "",
            "mov %rdx,%r8\nmov %rcx,%rax\ncqo\nmov %r9,%rax\nidiv %r8",
        ),
        ("bad_gap", "", "jmp 1f\n.byte 0xcc\n1: mov %rcx,%rax"),
        ("bad_save", "", "rep stosq"),
        ("bad_exchange", "", "xchg %rbx,%rcx"),
    ];
    for (name, setup, op) in cases.into_iter().chain(rejected) {
        writeln!(asm,".globl {name}\n.seh_proc {name}\n{name}:\n{setup}\n.seh_endprologue\n{op}\nret\n.seh_endproc").unwrap();
    }
    fs::write(dir.join("original.s"), asm).unwrap();
    fs::write(
        dir.join("check.c"),
        include_str!("../native/instructions.c"),
    )
    .unwrap();
    link_assembly(dir, &["original.s"], "sample.dll", Some("orig.a"));
    gcc(dir, &["-O2", "check.c", "orig.a", "-o", "check.exe"]);
    run(dir, &dir.join("check.exe"), &[]);
    let bytes = fs::read(dir.join("sample.dll")).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_with_boundaries(&a, entry(&a, name), 4);
    for ((name, _, _), reason) in rejected.into_iter().zip([
        "unproven high half",
        "unproven high half",
        "non-alignment bytes",
        "unpreserved REP register",
        "unpreserved register",
    ]) {
        let err = compile(name).err().unwrap();
        assert!(format!("{err:#}").contains(reason), "{name} {err:#}");
    }
    let mut generated = String::from(".text\n");
    for (name, _, _) in cases {
        let b = compile(name).unwrap_or_else(|e| panic!("{name} {e:#}"));
        emit(name, &b, 0, &mut generated);
        if name == "padding" {
            assert_eq!(b.alignment_bytes, 48);
        }
        let mut memory = Snapshot::default();
        memory.scratch(0x6000, 0x1030).unwrap();
        memory
            .insert_writable(
                0x1000,
                &[1u64, 2, 3, 4]
                    .into_iter()
                    .flat_map(u64::to_le_bytes)
                    .collect::<Vec<_>>(),
            )
            .unwrap();
        let check = |x, y, n, df| {
            let input = BTreeMap::from([
                (Rcx, x),
                (Rdx, y),
                (R8, n),
                (Df, df),
                (Cf, 1),
                (Of, 0),
                (Af, 1),
                (Pf, 0),
                (Sf, 1),
                (Zf, 0),
                (Rsp, 0x7008),
                (Rdi, 4),
                (Rsi, 5),
            ]);
            b.source.run_checked(&b.generated, &input, &memory, 1000)
        };
        if name == "double_word" {
            for k in 0..64 {
                let s = check(k, 0x825a, 0x54cb, 0).unwrap().0;
                let n = k & 31;
                assert_eq!(
                    s.outputs[&Rax].concrete(ir::Type::I64),
                    (n <= 16).then_some((0x54cb825a_u64 >> n) & 0xffff)
                );
                if n > 16 {
                    for flag in [Cf, Of, Af, Pf, Sf, Zf] {
                        assert_eq!(s.outputs[&flag].concrete(ir::Type::I1), None);
                    }
                }
            }
        }
        if name == "double_left" {
            let x = 0x8123456789abcdefu64;
            for k in 0..=127 {
                let s = check(k, x, 0xbad, 0).unwrap().0;
                let n = k & 63;
                let result = ((((u128::from(x) << 64) | 0xbad) << n) >> 64) as u64;
                assert_eq!(s.outputs[&Rax].concrete(ir::Type::I64), Some(result));
                if n == 0 {
                    for (flag, v) in [(Cf, 1), (Of, 0), (Af, 1), (Pf, 0), (Sf, 1), (Zf, 0)] {
                        assert_eq!(s.outputs[&flag].concrete(ir::Type::I1), Some(v));
                    }
                } else {
                    for (flag, expected) in [
                        (Cf, Some((x >> (64 - n)) & 1)),
                        (Of, (n == 1).then_some((x ^ result) >> 63)),
                        (Af, None),
                        (
                            Pf,
                            Some(u64::from((result as u8).count_ones().is_multiple_of(2))),
                        ),
                        (Sf, Some(result >> 63)),
                        (Zf, Some(u64::from(result == 0))),
                    ] {
                        assert_eq!(s.outputs[&flag].concrete(ir::Type::I1), expected);
                    }
                }
            }
        }
        if matches!(name, "copy_dwords" | "copy_bytes" | "fill_bytes") {
            for df in [0, 1] {
                let s = check(0x1010, 0x1008, 2, df).unwrap().0;
                let stride = if name == "copy_dwords" { 4 } else { 1 };
                assert_eq!(
                    s.written[&0x1010].value,
                    if name == "fill_bytes" { 8 } else { 2 }
                );
                assert_eq!(
                    s.written
                        .keys()
                        .filter(|&&p| (0x1000..0x1020).contains(&p))
                        .count(),
                    2 * stride
                );
                assert!(s.written.contains_key(
                    &(if df == 1 {
                        0x1010 - stride as u64
                    } else {
                        0x1010 + stride as u64
                    })
                ));
            }
            assert!(check(0, 0, 0, 1).is_ok());
        }
        if name == "fill_dwords" {
            for df in [0, 1] {
                let s = check(0x1010, 0xdeadbeef_11223344, 3, df).unwrap().0;
                let start = if df == 0 { 0x1010 } else { 0x1008 };
                for j in 0..12 {
                    assert_eq!(
                        s.written[&(start + j)].concrete(ir::Type::I8),
                        Some([0x44, 0x33, 0x22, 0x11][(j % 4) as usize])
                    );
                }
                assert!(!s.written.contains_key(&(start + 12)));
                assert_eq!(s.outputs[&Rdi].value, 4); // Original nonvolatile register restored.
                assert_eq!(s.outputs[&Rax].value, if df == 0 { 0x101c } else { 0x1004 });
            }
        }
        if name == "copy_words" || name == "fill_words" {
            for (dst, src, df, expected) in [(0x1008, 0x1000, 0, 1), (0x1010, 0x1018, 1, 4)] {
                let s = check(dst, src, 3, df).unwrap().0;
                for i in 0..3 {
                    let addr = if df == 1 { dst - i * 8 } else { dst + i * 8 };
                    let value = if name == "copy_words" { expected } else { src };
                    for (j, byte) in value.to_le_bytes().into_iter().enumerate() {
                        assert_eq!(
                            s.written[&(addr + j as u64)].concrete(ir::Type::I8),
                            Some(byte.into())
                        );
                    }
                }
                assert_eq!(s.outputs[&Rcx].value, 0);
            }
            assert!(check(0, 0, 0, 0).is_ok());
            assert!(check(0, 0, 1001, 0).is_err());
        }
        if name == "unordered" {
            for (x, y, cf, pf, zf) in [
                (f64::NAN, 0., 1, 1, 1),
                (-0., 0., 0, 0, 1),
                (-1., 2., 1, 0, 0),
                (1., 0., 0, 0, 0),
            ] {
                let s = check(x.to_bits(), f64::to_bits(y), 0, 0).unwrap().0;
                for (flag, v) in [(Cf, cf), (Pf, pf), (Zf, zf), (Of, 0), (Af, 0), (Sf, 0)] {
                    assert_eq!(s.outputs[&flag].concrete(ir::Type::I1), Some(v));
                }
            }
        }
        if name == "scalar" || name == "truncate_d" {
            for x in [-123i64, 0, 1, 123456789101112] {
                let (arg, result) = if name == "scalar" {
                    (x as u64, ((x as f64 + 7.) * 7.).to_bits())
                } else {
                    ((x as f64 + 0.25).to_bits(), (x as f64 + 0.25) as i64 as u64)
                };
                assert_eq!(
                    check(arg, 7, 0, 0).unwrap().0.outputs[&Rax].concrete(ir::Type::I64),
                    Some(result)
                );
            }
        }
    }
    fs::write(dir.join("new.s"), generated).unwrap();
    fs::rename(dir.join("sample.dll"), dir.join("orig.dll")).unwrap();
    link_assembly(dir, &["new.s"], "sample.dll", None);
    run(dir, &dir.join("check.exe"), &[]);
}

fn exchange_image(dir: &Path) -> Vec<u8> {
    let mut asm = String::from(".text\n");
    for (name, exchange) in [
        ("original", "xchg %rax,(%rcx)"),
        ("return_slot", "xchg %rax,(%rsp)"),
        ("narrow", "xchg %eax,(%rcx)"),
        ("indexed", "xchg %rax,(%rcx,%rdx,8)"),
        ("register_only", "xchg %rcx,%rax"),
    ] {
        writeln!(
            asm,
            r#"
.globl {name}
.seh_proc {name}
{name}:
.seh_endprologue
mov %rdx,%rax
test %rcx,%rcx
je 1f
{exchange}
ret
1: mov $3,%ecx
int $0x29
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("exchanges.s"), asm).unwrap();
    assembly_image(dir, "exchanges")
}

#[test]
fn relocated_exchange_keeps_implicit_lock_and_old_value() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    let bytes = exchange_image(d);
    let a = Analyzer::new(&bytes).unwrap();
    let pc = entry(&a, "original");
    let compiler = RangeCompiler::new(&a).unwrap();
    let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
        panic!("expected fixed relocation")
    };
    assert!(
        body.stack_writes.is_empty()
            && body.paired_reads.is_empty()
            && body.paired_call_reads.is_empty()
    );
    assert_eq!(
        body.fragment
            .bytes
            .windows(3)
            .filter(|op| *op == [0x48, 0x87, 0x01])
            .count(),
        1
    );
    fs::write(d.join("copy.bin"), body.fragment.bytes).unwrap();
    fs::write(
        d.join("copy.s"),
        ".text\n.globl relocated\nrelocated:\n.incbin \"copy.bin\"\n",
    )
    .unwrap();
    link_assembly(d, &["exchanges.s", "copy.s"], "both.dll", Some("both.a"));
    fs::write(
        d.join("driver.c"),
        r#"
#include <stdint.h>
typedef uint64_t swap_fn(uint64_t *,uint64_t);
__declspec(dllimport) extern swap_fn original, relocated;
int main(void) {
    for (uint64_t i = 0; i < 1024; ++i) {
        uint64_t old = i * UINT64_C(0xa130cd1c7a294597);
        uint64_t x = old, y = old, next = ~old;
        if (original(&x,next)!=old || relocated(&y,next)!=old ||
            x!=next || y!=next) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(
        d,
        &[
            "-O2",
            "-Wall",
            "-Werror",
            "driver.c",
            "both.a",
            "-o",
            "driver.exe",
        ],
    );
    run(d, &d.join("driver.exe"), &[]);
}

#[test]
fn relocated_exchange_rejects_unverified_forms() {
    use volcanica::codegen::framed::RangeCompiler;
    let temp = tempfile::tempdir().unwrap();
    let bytes = exchange_image(temp.path());
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for name in ["return_slot", "narrow", "indexed", "register_only"] {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
}

#[test]
fn relocated_indexed_bits_and_dword_exchange() {
    use volcanica::codegen::framed::{CompiledRange, RangeCompiler};
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let cases = [
        ("reset", "btrl $31,8(%rcx,%rdx,4)", true),
        ("set", "btsq $63,16(%rcx,%rdx,8)", true),
        ("toggle", "btcw $15,2(%rcx,%rdx,2)", true),
        ("test", "btl $0,(%rcx,%rdx,4)", true),
        ("swap", "xchg %eax,8(%rcx)", true),
        ("indexed_swap", "xchg %eax,8(%rcx,%rdx,4)", true),
        ("bit_overflow", "btrl $32,8(%rcx,%rdx,4)", false),
        ("variable_bit", "btrl %r8d,8(%rcx,%rdx,4)", false),
        ("frame_base", "btrl $7,(%rsp,%rdx,4)", false),
        (
            "derived_index",
            "lea 32(%rsp),%rdx\nbtrl $7,(%rcx,%rdx,4)",
            false,
        ),
        ("swap_alias", "lea 40(%rsp),%rcx\nxchg %eax,(%rcx)", false),
        ("swap_base", "xchg %ecx,8(%rcx)", false),
        ("swap_index", "xchg %edx,8(%rcx,%rdx,4)", false),
        ("swap_frame", "xchg %eax,(%rsp,%rdx,4)", false),
        (
            "alias_barrier",
            "xchg %eax,8(%rcx)\nxor 32(%rsp),%eax",
            false,
        ),
        ("unsaved", "xchg %ebx,8(%rcx)", false),
    ];
    let mut asm = String::from(".text\n");
    for (name, op, _) in cases {
        writeln!(
            asm,
            r#"
.globl mem_{name}
.seh_proc mem_{name}
mem_{name}:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
mov %r8d,%eax
xor 32(%rsp),%eax
{op}
btrl $1,16(%rcx,%rdx,4)
add $40,%rsp
ret
.seh_endproc"#
        )
        .unwrap();
    }
    fs::write(dir.join("memforms.s"), asm).unwrap();
    let bytes = assembly_image(dir, "memforms");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    for (name, _, ok) in cases {
        let pc = entry(&a, &format!("mem_{name}"));
        let mut trace = vec![];
        let result = compiler.compile_traced(pc, |s, e| trace.push((s, format!("{e:#}"))));
        if !ok {
            assert!(result.is_err(), "{name} {trace:?}");
            continue;
        }
        let CompiledRange::Fixed(body) =
            result.unwrap_or_else(|e| panic!("{name} {e:#} {trace:?}"))
        else {
            panic!("expected fixed relocation for {name}");
        };
        assert!(
            body.paired_reads
                .iter()
                .any(|op| op.entry_offset == -8 && op.bytes == 4 && op.read),
            "{name}"
        );
    }
}
