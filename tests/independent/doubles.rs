//! Compare VEX double precision semantics with hardware and fixed relocation.
use super::*;
use ir::{Location, Snapshot};
use std::collections::BTreeMap;
use volcanica::codegen::framed::{CompiledRange, RangeCompiler};

const OPS: &[&str] = &[
    "vaddss %xmm0,%xmm1,%xmm0",
    "vcvtps2pd %xmm1,%xmm0",
    "vcvtps2pd 64(%rcx),%xmm0",
    "vcvtsd2ss %xmm0,%xmm1,%xmm0",
    "vcvtsd2ss 64(%rcx),%xmm1,%xmm0",
    "vcvtsi2ssl 32(%rcx),%xmm2,%xmm0",
    "vcvtsi2ssq 64(%rcx),%xmm1,%xmm0",
    "vcvtss2si %xmm1,%eax\nvmovd %eax,%xmm0",
    "vcvtss2si 64(%rcx),%rax\nvmovq %rax,%xmm0",
    "vpunpckldq %xmm2,%xmm1,%xmm0",
    "vunpcklpd %xmm0,%xmm1,%xmm0",
    "vpshufd $0x1b,%xmm1,%xmm0",
    "vmulpd 64(%rcx),%xmm1,%xmm0",
    "vaddpd %xmm2,%xmm1,%xmm0",
    "vmovsd %xmm2,%xmm1,%xmm0",
    "vmovsd 64(%rcx),%xmm0",
    "vmovapd %xmm2,%xmm0",
    "vcvtpd2dq %xmm1,%xmm0",
    "vcvtdq2pd %xmm2,%xmm0",
    "vaddsd %xmm2,%xmm1,%xmm0",
    "vsubsd %xmm2,%xmm1,%xmm0",
    "vmulsd 64(%rcx),%xmm1,%xmm0",
    "vdivsd %xmm2,%xmm1,%xmm0",
    "vfmadd132sd %xmm2,%xmm1,%xmm0",
    "vfmadd213sd %xmm2,%xmm1,%xmm0",
    "vfmadd231sd 64(%rcx),%xmm1,%xmm0",
    "vfmsub132sd %xmm2,%xmm1,%xmm0",
    "vfmsub132sd 64(%rcx),%xmm1,%xmm0",
    "vfmsub231sd %xmm2,%xmm1,%xmm0",
    "vfmsub231sd 64(%rcx),%xmm1,%xmm0",
    "vfmsub213sd %xmm2,%xmm1,%xmm0",
    "vfnmadd132sd %xmm2,%xmm1,%xmm0",
    "vfnmadd132sd 64(%rcx),%xmm1,%xmm0",
    "vfnmadd213sd %xmm2,%xmm1,%xmm0",
    "vfnmadd213sd 64(%rcx),%xmm1,%xmm0",
    "vfnmadd231sd %xmm2,%xmm1,%xmm0",
    "vxorpd %xmm2,%xmm1,%xmm0",
    "vorpd %xmm2,%xmm1,%xmm0",
    "vandpd %xmm2,%xmm1,%xmm0",
    "vpsubd %xmm2,%xmm1,%xmm0",
    "vpsubq %xmm2,%xmm1,%xmm0",
    "vfmadd213sd %xmm0,%xmm1,%xmm0",
    "vaddsd %xmm0,%xmm1,%xmm0",
    "vcmpsd $2,64(%rcx),%xmm1,%xmm0",
    "vcmpsd $5,%xmm1,%xmm2,%xmm0",
    "vroundsd $1,%xmm1,%xmm2,%xmm0",
    "vroundsd $2,%xmm1,%xmm2,%xmm0",
    "vroundsd $3,%xmm2,%xmm1,%xmm0",
    "vroundsd $0,32(%rcx),%xmm2,%xmm0",
    "vcvttpd2dq %xmm1,%xmm0",
    "vmovlhps %xmm2,%xmm1,%xmm0",
    "vmovlhps %xmm0,%xmm0,%xmm0",
    "vhaddpd %xmm2,%xmm1,%xmm0",
    "vfmadd132pd 64(%rcx),%xmm1,%xmm0",
    "vmovq %xmm0,%xmm0",
    "vcvttsd2si %xmm1,%eax\nvmovd %eax,%xmm0",
];

#[test]
fn native_double_precision_and_fused_rounding() {
    if !std::is_x86_feature_detected!("fma") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let mut asm = String::from(
        ".text\n.globl math_ops\n.seh_proc math_ops\nmath_ops:\n.seh_endprologue\nvmovups 32(%rcx),%ymm1\nvmovups 64(%rcx),%ymm2\n",
    );
    for (j, op) in OPS.iter().enumerate() {
        writeln!(
            asm,
            "vmovups (%rcx),%ymm0\n{op}\nvmovups %ymm0,{}(%rdx)",
            32 * j
        )
        .unwrap();
    }
    let n = 32 * OPS.len();
    writeln!(
        asm,
        "vcomisd 64(%rcx),%xmm1\nsetc {n}(%rdx)\nsetp {}(%rdx)\nsetz {}(%rdx)\nret\n.seh_endproc",
        n + 1,
        n + 2
    )
    .unwrap();
    fs::write(d.join("native.s"), asm).unwrap();
    let bytes = assembly_image(d, "native");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    let CompiledRange::Fixed(body) = index.compile(entry(&a, "math_ops")).unwrap() else {
        panic!("expected fixed SSA")
    };
    fs::write(d.join("emitted.bin"), body.fragment.bytes).unwrap();
    fs::write(
        d.join("reloc.s"),
        ".text\n.globl relocated\nrelocated:\n.incbin \"emitted.bin\"\n",
    )
    .unwrap();
    link_assembly(d, &["native.s", "reloc.s"], "both.dll", Some("both.a"));
    let driver = r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef void fn(const uint64_t *, unsigned char *);
__declspec(dllimport) extern fn math_ops,relocated;
int main(void){
    uint64_t v[12];
    unsigned char a[N],b[N];
    FILE *src=fopen("inputs","rb"), *dst=fopen("results","wb");
    if(!src||!dst)return 1;
    while(fread(v,sizeof(v),1,src)==1){
        math_ops(v,a);
        relocated(v,b);
        if(memcmp(a,b,N)||fwrite(a,N,1,dst)!=1)return 2;
    }
    return fclose(dst)!=0;
}
"#;
    fs::write(d.join("driver.c"), driver).unwrap();
    let width = n + 3;
    gcc(
        d,
        &[
            "-O2",
            "-Wall",
            "-Werror",
            &format!("-DN={width}"),
            "driver.c",
            "both.a",
            "-o",
            "math.exe",
        ],
    );
    let mut cases = Vec::new();
    let mut push = |a: u64, b: u64, c: u64| {
        let words = [
            a,
            0x1111,
            !0,
            1,
            b,
            (-1.5f64).to_bits(),
            2,
            3,
            c,
            0x3333,
            4,
            5,
        ];
        cases.extend(words.into_iter().flat_map(u64::to_le_bytes));
    };
    // Fusing the product with the addition preserves a nonzero residue.
    let unit = 2f64.powi(-27);
    push(
        (1.0 + unit).to_bits(),
        (1.0 - unit).to_bits(),
        (-1.0f64).to_bits(),
    );
    for i in 0..64 {
        push(
            (i as f64 - 19.25).to_bits(),
            (i as f64 * 3.5).to_bits(),
            (i as f64 - 21.0).to_bits(),
        );
    }
    for bits in 0..8 {
        let arg = |k| {
            if bits & k == 0 {
                1.0f64.to_bits()
            } else {
                0x7ff8_0000_0000_0000 | k as u64
            }
        };
        push(arg(1), arg(2), arg(4));
    }
    for x in [
        0.0,
        -0.0,
        0.5,
        -0.5,
        f64::INFINITY,
        f64::NEG_INFINITY,
        2147483648.0,
        f64::from_bits(1),
    ] {
        push(x.to_bits(), x.to_bits(), (-x).to_bits());
    }
    for x in [0.5f32, -2.5, 3.5, f32::INFINITY, f32::from_bits(1)] {
        let bits = u64::from(x.to_bits());
        push(bits, bits, bits);
    }
    fs::write(d.join("inputs"), &cases).unwrap();
    run(d, &d.join("math.exe"), &[]);
    let results = fs::read(d.join("results")).unwrap();
    assert_eq!(results.len(), width * (cases.len() / 96));
    let (optimized, _) = body.ssa.optimize().unwrap();
    for (j, input) in cases.chunks_exact(96).enumerate() {
        let mut memory = Snapshot::default();
        memory.insert(0x1000, input).unwrap();
        memory.scratch(0x2000, width).unwrap();
        let regs = BTreeMap::from([
            (Location::Rcx, 0x1000),
            (Location::Rdx, 0x2000),
            (Location::Rsp, 0x4008),
        ]);
        let result = body
            .ssa
            .run_checked(&optimized, &regs, &memory, 10000)
            .unwrap()
            .0;
        for i in 0..width {
            let b = result.written[&(0x2000 + i as u64)];
            assert_eq!(
                (b.known, b.value),
                (255, u64::from(results[j * width + i])),
                "case {j} byte {i} {:?}",
                OPS.get(i / 32)
            );
        }
    }
}

#[test]
fn upper_lanes_are_required_at_each_frontier() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(
        d.join("boundary.s"),
        r#"
.text
.globl boundary
.seh_proc boundary
boundary:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
test %ecx,%ecx
je 1f
vaddsd %xmm2,%xmm1,%xmm0
1: call *%rdx
add $40,%rsp
ret
.seh_endproc
"#,
    )
    .unwrap();
    let bytes = assembly_image(d, "boundary");
    let a = Analyzer::new(&bytes).unwrap();
    let graph = a.at(entry(&a, "boundary")).unwrap();
    let mut ssa = ir::lift_independent(&graph).unwrap();
    ssa.verify().unwrap();
    let inputs = ssa
        .blocks
        .values_mut()
        .find_map(|b| match &mut b.exit {
            ir::Exit::UnknownTarget { site } => Some(&mut site.inputs),
            _ => None,
        })
        .unwrap();
    for reg in 0..16 {
        for lane in 0..8 {
            assert!(inputs.contains_key(&Location::Vector { reg, lane }));
        }
    }
    inputs
        .remove(&Location::Vector { reg: 0, lane: 6 })
        .unwrap();
    assert!(ssa.verify().is_err());
}

#[test]
fn rejects_invalid_scalar_vex_forms() {
    use volcanica::x64::decode_typed;
    for bytes in [
        &[0xc5, 0xf1, 0x2f, 0xc2][..],   // reserved comparison source
        &[0xc5, 0xff, 0x58, 0xc1],       // unsupported scalar L
        &[0xc4, 0xe2, 0xfd, 0xa9, 0xc2], // unsupported scalar FMA length
        &[0xc5, 0xf3, 0x10, 0x00],       // memory move with vvvv
        &[0xc4, 0xe2, 0xf9, 0xa9],       // missing ModRM
    ] {
        assert!(decode_typed(bytes, 0).is_err(), "{bytes:x?}");
    }
}

#[test]
fn double_vex_round_trips_registers_and_memory() {
    use volcanica::x64::{decode_typed, encode::encode};
    let cases: &[(&str, &[u8])] = &[
        ("vcmpsd", &[0xc5, 0xfb, 0xc2, 0x15, 0xf7, 0x87, 1, 0, 2]),
        ("vroundsd", &[0xc4, 0xe3, 0x71, 0x0b, 0xd1, 3]),
        ("vmovlhps", &[0xc5, 0xf0, 0x16, 0xc9]),
        ("vhaddpd", &[0xc5, 0xf1, 0x7c, 0xd1]),
        ("vcvttpd2dq", &[0xc5, 0xf9, 0xe6, 0xd1]),
        (
            "vfmadd132pd",
            &[0xc4, 0xe2, 0xf9, 0x98, 0x0d, 0x74, 0x87, 1, 0],
        ),
        ("vcvttsd2si", &[0xc5, 0xfb, 0x2c, 0xc9]),
        ("vcvttsd2si", &[0xc4, 0xe1, 0xfb, 0x2c, 0xc9]),
        ("vmovq", &[0xc5, 0xfa, 0x7e, 0xc0]),
        ("vmovq", &[0xc5, 0x79, 0xd6, 0xc0]),
    ];
    for &(name, bytes) in cases {
        let i = decode_typed(bytes, 0).unwrap();
        assert_eq!(i.mnemonic, name);
        assert_eq!(encode(&i).unwrap().bytes, bytes, "{name}");
        for len in 0..bytes.len() {
            assert!(
                decode_typed(&bytes[..len], 0).is_err(),
                "{name} truncated at {len}"
            );
        }
    }
}

#[test]
fn double_vex_requires_supported_controls_and_widths() {
    use volcanica::x64::decode_typed;
    for bytes in [
        &[0xc5, 0xfb, 0xc2, 0xc2, 8][..],   // extended predicate
        &[0xc5, 0xff, 0xc2, 0xc2, 2],       // scalar L
        &[0xc4, 0xe3, 0x71, 0x0b, 0xd1, 4], // dynamic rounding
        &[0xc4, 0xe3, 0x75, 0x0b, 0xd1, 3],
        &[0xc5, 0xf0, 0x16, 0x09], // memory selects a different operation
        &[0xc5, 0xf4, 0x16, 0xc9],
        &[0xc5, 0xf5, 0x7c, 0xd1],
        &[0xc5, 0xf1, 0xe6, 0xd1], // reserved source on conversion
        &[0xc5, 0xfd, 0xe6, 0xd1],
    ] {
        assert!(decode_typed(bytes, 0).is_err(), "{bytes:x?}");
    }
}

#[test]
fn vex_control_slots_are_checked() {
    use volcanica::x64::{decode_slot, decode_typed, encode::encode};
    for m in [0x54, 0x5c] {
        let bytes = [0xc5, 0xf8, 0xae, m, 0x24, 0x20];
        assert!(decode_typed(&bytes, 0).is_err());
        let inst = decode_slot(&bytes, 0).unwrap();
        assert!(inst.is_system_effect());
        assert_eq!(
            inst.mnemonic,
            if m == 0x54 { "vldmxcsr" } else { "vstmxcsr" }
        );
        assert_eq!(encode(&inst).unwrap().bytes, bytes);
        for len in 0..bytes.len() {
            assert!(decode_slot(&bytes[..len], 0).is_err());
        }
    }
    for bytes in [
        &[0xc5, 0xf8, 0xae, 0x54, 0x24, 0][..], // return slot
        &[0xc5, 0xf8, 0xae, 0x54, 0x44, 8],     // index
        &[0xc5, 0xf8, 0xae, 0xd0],              // register
        &[0xc5, 0xf0, 0xae, 0x54, 0x24, 8],     // reserved vvvv
        &[0xc5, 0xfc, 0xae, 0x54, 0x24, 8],     // L
        &[0xc5, 0xf0, 0x5a, 0xc0],
        &[0xc5, 0xff, 0x5a, 0xc0],
        &[0xc5, 0xfe, 0x58, 0xc0],
    ] {
        assert!(decode_slot(bytes, 0).is_err(), "{bytes:x?}");
    }
}

#[test]
fn native_vex_control_restores_rounding_state() {
    if !std::is_x86_feature_detected!("avx") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(
        d.join("round.s"),
        r#"
.text
.globl round_ops
.seh_proc round_ops
round_ops:
sub $56,%rsp
.seh_stackalloc 56
.seh_endprologue
vstmxcsr 32(%rsp)
mov 32(%rsp),%eax
or $0x1f80,%eax
mov %eax,40(%rsp)
vldmxcsr 40(%rsp)
vmovd %ecx,%xmm1
vcvtss2si %xmm1,%eax
vcvtsi2ss %eax,%xmm1,%xmm2
vldmxcsr 32(%rsp)
add $56,%rsp
ret
.seh_endproc
"#,
    )
    .unwrap();
    let bytes = assembly_image(d, "round");
    let a = Analyzer::new(&bytes).unwrap();
    let index = RangeCompiler::new(&a).unwrap();
    let CompiledRange::Fixed(body) = index.compile(entry(&a, "round_ops")).unwrap() else {
        panic!("expected fixed SSA")
    };
    fs::write(d.join("emitted.bin"), body.fragment.bytes).unwrap();
    fs::write(
        d.join("reloc.s"),
        ".text\n.globl relocated\nrelocated:\n.incbin \"emitted.bin\"\n",
    )
    .unwrap();
    link_assembly(d, &["round.s", "reloc.s"], "both.dll", Some("both.a"));
    fs::write(
        d.join("driver.c"),
        r#"
#include <xmmintrin.h>
__declspec(dllimport) int round_ops(unsigned), relocated(unsigned);
int main(void) {
    const unsigned initial = _mm_getcsr();
    const int expected[4][2] = {{2,-2},{1,-2},{2,-1},{1,-1}};
    for (unsigned mode=0; mode<4; ++mode) {
        unsigned csr = 0x1f81u | (mode<<13);
        for (unsigned neg=0; neg<2; ++neg) {
            unsigned x=0x3fc00000u | (neg<<31);
            _mm_setcsr(csr);
            if (round_ops(x)!=expected[mode][neg] || _mm_getcsr()!=csr) return 1;
            if (relocated(x)!=expected[mode][neg] || _mm_getcsr()!=csr) return 2;
        }
    }
    _mm_setcsr(initial);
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
            "check.exe",
        ],
    );
    run(d, &d.join("check.exe"), &[]);
}

#[test]
fn computed_address_spill_keeps_the_exact_unwind_record() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(
        d.join("spill.s"),
        r#"
.section .rdata,"dr"
.p2align 3
coeff:
.quad 42
.text
.globl spill_address
.seh_proc spill_address
spill_address:
sub $72,%rsp
.seh_stackalloc 72
lea coeff(%rip),%rax
movsd %xmm0,80(%rsp)
mov %rax,48(%rsp)
.seh_savereg %rax,48
movaps %xmm6,32(%rsp)
.seh_savexmm %xmm6,32
.seh_endprologue
mov 48(%rsp),%rcx
mov (%rcx),%rax
movaps 32(%rsp),%xmm6
add $72,%rsp
ret
.seh_endproc
"#,
    )
    .unwrap();
    let bytes = assembly_image(d, "spill");
    let a = Analyzer::new(&bytes).unwrap();
    let pc = entry(&a, "spill_address");
    let row = a.map().lookup(pc).unwrap().range;
    let compiler = RangeCompiler::new(&a).unwrap();
    let CompiledRange::Fixed(mut body) = compiler.compile(pc).unwrap() else {
        panic!("expected fixed placement")
    };
    assert_ne!(body.fragment.begin_rva, pc);
    assert_eq!(body.fragment.runtime.unwrap().unwind_rva, row.unwind_rva);
    compiler
        .verify_relocation_slots(pc, &body.fragment)
        .unwrap();
    let sec = a.map().headers.section(row.unwind_rva).unwrap();
    let info = (sec.file_offset + row.unwind_rva - sec.rva) as usize;
    assert_eq!(&bytes[info + 9..info + 12], &[4, 6, 0]);
    for (at, value) in [(8, bytes[info + 8] - 1), (9, 0x14), (10, 4), (10, 7)] {
        let mut bad = bytes.clone();
        bad[info + at] = value;
        let a = Analyzer::new(&bad).unwrap();
        let check = RangeCompiler::new(&a).unwrap();
        assert!(check.compile(pc).is_err(), "unwind mutation {at}");
    }
    let pos = body
        .fragment
        .bytes
        .windows(5)
        .position(|s| s == [0x48, 0x89, 0x44, 0x24, 0x30])
        .unwrap();
    body.fragment.bytes[pos + 4] = 0x38;
    assert!(
        compiler
            .verify_relocation_slots(pc, &body.fragment)
            .is_err()
    );
}
