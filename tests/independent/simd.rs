use super::*;
use ir::{Location, Snapshot};
use std::collections::BTreeMap;

const OPERATIONS: &[&str] = &[
    "pmovsxbw %xmm1,%xmm0",
    "pmovsxbd %xmm1,%xmm0",
    "pmovsxbq %xmm1,%xmm0",
    "pmovsxwd %xmm1,%xmm0",
    "pmovsxwq %xmm1,%xmm0",
    "pmovsxdq %xmm1,%xmm0",
    "pmovzxbw %xmm1,%xmm0",
    "pmovzxbd %xmm1,%xmm0",
    "pmovzxbq %xmm1,%xmm0",
    "pmovzxwd %xmm1,%xmm0",
    "pmovzxwq %xmm1,%xmm0",
    "pmovzxdq %xmm1,%xmm0",
    "pshufb %xmm1,%xmm0",
    "cvtps2dq %xmm1,%xmm0",
    "cvtpd2dq %xmm1,%xmm0",
    "phaddd %xmm1,%xmm0",
    "phsubd %xmm1,%xmm0",
    "pmovzxbd (%rdx),%xmm0",
    "pmovsxwd (%rdx),%xmm0",
    "pextrd $2,%xmm1,%eax\npinsrd $1,%eax,%xmm0",
    "pextrb $15,%xmm1,%eax\npinsrb $9,%eax,%xmm0",
    "pextrq $1,%xmm1,%rax\npinsrq $0,%rax,%xmm0",
    "cvtss2si %xmm1,%eax\nmovd %eax,%xmm0",
    "paddsb %xmm1,%xmm0",
    "paddsw %xmm1,%xmm0",
    "paddusb %xmm1,%xmm0",
    "paddusw %xmm1,%xmm0",
    "psubsb %xmm1,%xmm0",
    "psubsw %xmm1,%xmm0",
    "psubusb %xmm1,%xmm0",
    "pavgb %xmm1,%xmm0",
    "pavgw %xmm1,%xmm0",
    "pmaxsb %xmm1,%xmm0",
    "pminsb %xmm1,%xmm0",
    "pminsw %xmm1,%xmm0",
    "pmaxsw %xmm1,%xmm0",
    "pminuw %xmm1,%xmm0",
    "pmaxuw %xmm1,%xmm0",
    "pminsd %xmm1,%xmm0",
    "pmaxsd %xmm1,%xmm0",
    "pminud %xmm1,%xmm0",
    "pmaxud %xmm1,%xmm0",
    "pmulld %xmm1,%xmm0",
    "pmulhw %xmm1,%xmm0",
    "pmulhuw %xmm1,%xmm0",
    "pmulhrsw %xmm1,%xmm0",
    "pmuldq %xmm1,%xmm0",
    "psadbw %xmm1,%xmm0",
    "pmaddubsw %xmm1,%xmm0",
    "pabsb %xmm1,%xmm0",
    "pabsw %xmm1,%xmm0",
    "pabsd %xmm1,%xmm0",
    "pcmpgtw %xmm1,%xmm0",
    "sqrtps %xmm1,%xmm0",
    "rcpps %xmm1,%xmm0",
    "rsqrtps %xmm1,%xmm0",
    "rcpss %xmm1,%xmm0",
    "rsqrtss %xmm1,%xmm0",
    "rcpps (%rdx),%xmm0",
    "rsqrtps (%rdx),%xmm0",
    "rcpss 4(%rdx),%xmm0",
    "rsqrtss 4(%rdx),%xmm0",
    "sqrtpd %xmm1,%xmm0",
    "addsubps %xmm1,%xmm0",
    "addsubpd %xmm1,%xmm0",
    "psllw %xmm1,%xmm0",
    "psrlw %xmm1,%xmm0",
    "psraw %xmm1,%xmm0",
    "pslld %xmm1,%xmm0",
    "psrld %xmm1,%xmm0",
    "psrad %xmm1,%xmm0",
    "psllq %xmm1,%xmm0",
    "psrlq %xmm1,%xmm0",
    "blendps $9,%xmm1,%xmm0",
    "blendpd $1,(%rdx),%xmm0",
    "pblendw $166,%xmm1,%xmm0",
    "cvttps2dq %xmm0,%xmm0",
    "cvttps2dq (%rdx),%xmm0",
    "cvtps2pd %xmm0,%xmm0",
    "cvtps2pd (%rdx),%xmm0",
    "haddps %xmm1,%xmm0",
    "hsubps %xmm1,%xmm0",
    "hsubpd %xmm1,%xmm0",
    "pmullw %xmm1,%xmm0",
    "pmaddwd %xmm1,%xmm0",
    "pshufhw $27,%xmm1,%xmm0",
    "sqrtss %xmm1,%xmm0",
    "sqrtsd (%rdx),%xmm0",
    "cvtdq2pd %xmm0,%xmm0",
    "cvtdq2pd (%rdx),%xmm0",
    "packsswb %xmm1,%xmm0",
    "pmaxub %xmm1,%xmm0",
    "psubusw %xmm1,%xmm0",
    "lddqu (%rdx),%xmm0",
    "haddpd %xmm1,%xmm0",
    "haddpd %xmm0,%xmm0",
    "packssdw %xmm1,%xmm0",
    "pminub (%rdx),%xmm0",
    "movhpd (%rdx),%xmm0",
    "movlpd 8(%rdx),%xmm0",
    "pslldq $0,%xmm0",
    "pslldq $3,%xmm0",
    "pslldq $8,%xmm0",
    "pslldq $15,%xmm0",
    "pslldq $16,%xmm0",
    "addps %xmm1,%xmm0",
    "addpd %xmm1,%xmm0",
    "subps %xmm1,%xmm0",
    "subpd %xmm1,%xmm0",
    "mulps %xmm1,%xmm0",
    "mulpd %xmm1,%xmm0",
    "divps %xmm1,%xmm0",
    "divpd %xmm1,%xmm0",
    "minps %xmm1,%xmm0",
    "minpd %xmm1,%xmm0",
    "maxps %xmm1,%xmm0",
    "maxpd %xmm1,%xmm0",
    "cvtdq2ps %xmm1,%xmm0",
    "cvttpd2dq %xmm1,%xmm0",
    "cvtpd2ps %xmm1,%xmm0",
    "movshdup %xmm1,%xmm0",
    "movsldup %xmm1,%xmm0",
    "packuswb %xmm1,%xmm0",
    "andps %xmm1,%xmm0",
    "orps %xmm1,%xmm0",
    "orpd %xmm1,%xmm0",
    "andnps %xmm1,%xmm0",
    "andnpd %xmm1,%xmm0",
    "movlhps %xmm1,%xmm0",
    "unpcklps %xmm1,%xmm0",
    "unpckhps %xmm1,%xmm0",
    "cmpss $0,%xmm1,%xmm0",
    "cmpss $4,%xmm1,%xmm0",
    "cmpsd $1,%xmm1,%xmm0",
    "cmpsd $5,%xmm1,%xmm0",
    "cmpps $2,%xmm1,%xmm0",
    "cmpps $6,%xmm1,%xmm0",
    "cmppd $3,%xmm1,%xmm0",
    "cmppd $7,%xmm1,%xmm0",
    "cmpsd $2,(%rdx),%xmm0",
    "cvtdq2ps (%rdx),%xmm0",
    "movshdup %xmm0,%xmm0",
    "punpcklbw %xmm1,%xmm0",
    "punpckhbw %xmm1,%xmm0",
    "punpcklwd %xmm1,%xmm0",
    "punpckhwd %xmm1,%xmm0",
    "punpckldq %xmm1,%xmm0",
    "punpckhdq %xmm1,%xmm0",
    "punpcklqdq %xmm1,%xmm0",
    "punpckhqdq %xmm1,%xmm0",
    "unpckhpd %xmm1,%xmm0",
    "pshufd $0x1b,%xmm0,%xmm0",
    "pshufd $0x72,(%rdx),%xmm0",
    "pcmpeqb %xmm1,%xmm0",
    "pcmpeqw (%rdx),%xmm0",
    "pcmpeqd %xmm1,%xmm0",
    "pxor %xmm1,%xmm0",
    "xorps %xmm1,%xmm0",
    "xorpd %xmm1,%xmm0",
    "paddq %xmm1,%xmm0",
    "paddd %xmm1,%xmm0",
    "movhlps %xmm1,%xmm0",
    "movhps (%rdx),%xmm0",
    "movlps (%rdx),%xmm0",
    "movlps %xmm0,8(%rsp)\nmovlps 8(%rsp),%xmm0",
    "movddup (%rdx),%xmm0",
    "movddup %xmm1,%xmm0",
    "movddup %xmm0,%xmm0",
    "shufpd $1,%xmm1,%xmm0",
    "pshuflw $0x1b,%xmm1,%xmm0",
    "unpcklpd %xmm1,%xmm0",
    "pand %xmm1,%xmm0",
    "por %xmm1,%xmm0",
    "andpd %xmm1,%xmm0",
    "paddb %xmm1,%xmm0",
    "paddw %xmm1,%xmm0",
    "psubb %xmm1,%xmm0",
    "psubw %xmm1,%xmm0",
    "psubd %xmm1,%xmm0",
    "psubq %xmm1,%xmm0",
    "psllw $5,%xmm0",
    "psrlw $16,%xmm0",
    "psraw $23,%xmm0",
    "pslld $31,%xmm0",
    "psrld $4,%xmm0",
    "psrad $33,%xmm0",
    "psllq $18,%xmm0",
    "psrlq $5,%xmm0",
    "psrldq $7,%xmm0",
    "pcmpgtb %xmm1,%xmm0",
    "pcmpgtd (%rdx),%xmm0",
    "pandn %xmm1,%xmm0",
    "pmuludq %xmm1,%xmm0",
    "shufps $0xe8,%xmm1,%xmm0",
    "pinsrw $6,(%rdx),%xmm0",
    "pextrw $5,%xmm0,%eax\nmovd %eax,%xmm0",
];
fn assembly() -> String {
    let mut asm = String::from(
        ".text\n.globl lanes\n.seh_proc lanes\nlanes:\n.seh_endprologue\ncmp $128,%r9d\nmovdqa (%rdx),%xmm1\n",
    );
    for (i, op) in OPERATIONS.iter().enumerate() {
        writeln!(
            asm,
            "movdqu (%rcx),%xmm0\n{op}\nmovups %xmm0,{}(%r8)",
            16 * i
        )
        .unwrap();
    }
    asm.push_str(
        r#"
movd %r9d,%xmm1
punpcklbw %xmm1,%xmm1
punpcklwd %xmm1,%xmm1
pshufd $0,%xmm1,%xmm1
movaps %xmm1,8(%rsp)
movdqu (%rcx),%xmm0
pcmpeqb 8(%rsp),%xmm0
pmovmskb %xmm0,%eax
adc $0,%eax
ret
.seh_endproc
"#,
    );
    for (name, op) in [
        (
            "divide_slot",
            "mov %edx,8(%rsp)\nmov %ecx,%eax\nmov $0,%edx\ndivl 8(%rsp)",
        ),
        ("high_half", "mov %edx,8(%rsp)\nmov %ecx,%eax\ndivl 8(%rsp)"),
        ("indexed_slot", "movups %xmm0,8(%rsp,%rcx)"),
        ("clobber", "movdqu (%rcx),%xmm6"),
        ("overrun", "movups %xmm1,32(%rsp)"),
        ("partial", "movq %xmm0,8(%rsp)\nmovdqu 8(%rsp),%xmm0"),
    ] {
        writeln!(
            asm,
            ".globl {name}\n.seh_proc {name}\n{name}:\n.seh_endprologue\n{op}\nret\n.seh_endproc"
        )
        .unwrap();
    }
    asm
}

#[test]
fn native_vector_lanes_masks_and_stack_contracts() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("original.s"), assembly()).unwrap();
    fs::write(dir.join("test.c"), include_str!("../native/simd.c")).unwrap();
    link_assembly(dir, &["original.s"], "vector.dll", Some("original.a"));
    let bytes = 16 * OPERATIONS.len();
    gcc(
        dir,
        &[
            "-std=c11",
            "-O2",
            &format!("-DOUTPUT_BYTES={bytes}"),
            "test.c",
            "original.a",
            "-o",
            "test.exe",
        ],
    );
    let image = fs::read(dir.join("vector.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    for (name, reason) in [
        ("high_half", "unproven high half"),
        ("indexed_slot", "dynamic vector stack slot"),
        ("clobber", "unpreserved XMM"),
        ("overrun", "stack access overlaps"),
        ("partial", "stack read before definition"),
    ] {
        let err = compile_independent(&a, entry(&a, name), 4).err().unwrap();
        assert!(format!("{err:#}").contains(reason), "{name} {err:#}");
    }
    let body = compile_independent(&a, entry(&a, "lanes"), 4).unwrap();
    assert_eq!(
        body.stack_accesses
            .iter()
            .map(|a| a.bytes)
            .collect::<Vec<_>>(),
        [8, 8, 16, 16]
    );
    assert!(body.stack_accesses[0].write && !body.stack_accesses[0].read);
    assert!(body.stack_accesses[1].read && !body.stack_accesses[1].write);
    let division = compile_independent(&a, entry(&a, "divide_slot"), 2).unwrap();
    assert_eq!(division.stack_accesses.len(), 2);
    assert!(division.stack_accesses[1].read && !division.stack_accesses[1].write);
    assert!(division.fragment.boundaries.is_empty());
    assert_eq!(
        division
            .fragment
            .instructions
            .iter()
            .filter(|i| i.decoded.mnemonic == "div")
            .count(),
        1
    );
    assert!(
        !division
            .fragment
            .instructions
            .iter()
            .any(|i| i.decoded.mnemonic == "int3")
    );
    let execute = || {
        run(dir, &dir.join("test.exe"), &[]);
        run(dir, &dir.join("test.exe"), &["divide-zero"]);
        let data = fs::read(dir.join("simd.bin")).unwrap();
        assert_eq!(data.len(), bytes * 65536);
        data
    };
    let original = execute();
    let mut asm = String::from(".text\n");
    emit("lanes", &body, 0, &mut asm);
    emit("divide_slot", &division, 0, &mut asm);
    fs::write(dir.join("new.s"), asm).unwrap();
    fs::rename(dir.join("vector.dll"), dir.join("original.dll")).unwrap();
    link_assembly(dir, &["new.s"], "vector.dll", None);
    assert!(original == execute());
    let (optimized, _) = body.source.optimize().unwrap();
    for mask in (0..=65535u64)
        .step_by(251)
        .chain([0x5555, 0xaaaa, 0xff00, 0xff, 0x80, 0x8000, 1, 0xfe, 0xabc5])
    {
        let needle = (mask ^ (mask >> 8)) & 255;
        let lhs: [u8; 16] = std::array::from_fn(|i| {
            (needle
                + if mask & (1 << i) != 0 {
                    0
                } else {
                    i as u64 + 1
                }) as u8
        });
        let rhs: [u8; 16] = std::array::from_fn(|i| (mask + 37 * i as u64 + (mask >> 8)) as u8);
        let mut memory = Snapshot::default();
        memory.insert(0x1001, &lhs).unwrap();
        memory.insert(0x2000, &rhs).unwrap();
        memory.scratch(0x3001, bytes).unwrap();
        memory.scratch(0x4010, 16).unwrap();
        let inputs = BTreeMap::from([
            (Location::Rcx, 0x1001),
            (Location::Rdx, 0x2000),
            (Location::R8, 0x3001),
            (Location::R9, needle),
            (Location::Rsp, 0x4008),
        ]);
        let state = body
            .source
            .run_checked(&body.generated, &inputs, &memory, 10000)
            .unwrap()
            .0;
        body.source
            .run_checked(&optimized, &inputs, &memory, 10000)
            .unwrap();
        let result = state.outputs[&Location::Rax];
        assert_eq!(
            (result.known, result.value),
            (u64::MAX, mask + u64::from(needle < 128))
        );
        let start = mask as usize * bytes;
        for (i, &expected) in original[start..start + bytes].iter().enumerate() {
            let byte = state.written[&(0x3001 + i as u64)];
            assert_eq!(
                (byte.known, byte.value),
                (255, u64::from(expected)),
                "mask {mask:#x} {} byte {}",
                OPERATIONS[i / 16],
                i % 16
            );
        }
    }
}
