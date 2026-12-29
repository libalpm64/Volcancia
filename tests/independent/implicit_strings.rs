//! Cross-check the implicit index, flag outputs and read-only vector inputs.
use super::*;
use ir::{Location, Snapshot};
use std::collections::BTreeMap;
use volcanica::codegen::framed::{CompiledRange, RangeCompiler};

#[test]
fn implicit_strings_require_slot_replay_and_complete_operands() {
    use volcanica::x64::{decode_slot, decode_typed, encode::encode};
    for bytes in [
        &[0x66, 0x0f, 0x3a, 0x63, 0xc1, 12][..],
        &[0x66, 0x41, 0x0f, 0x3a, 0x63, 0x01, 64],
    ] {
        assert!(decode_typed(bytes, 0).is_err());
        let decoded = decode_slot(bytes, 0).unwrap();
        assert_eq!(decoded.mnemonic, "pcmpistri");
        assert_eq!(encode(&decoded).unwrap().bytes, bytes);
        for end in 0..bytes.len() {
            assert!(decode_slot(&bytes[..end], 0).is_err());
        }
    }
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(
        d.join("strings.s"),
        r#"
.text
.globl compare,open_compare
.seh_proc compare
compare:
.seh_endprologue
movdqu (%rcx),%xmm0
pcmpistri $0x40,1(%rdx),%xmm0
mov %ecx,%eax
ret
.seh_endproc
.seh_proc open_compare
open_compare:
sub $40,%rsp
.seh_stackalloc 40
.seh_endprologue
pcmpistri $0x40,1(%rdx),%xmm0
call compare
add $40,%rsp
ret
.seh_endproc
"#,
    )
    .unwrap();
    let bytes = assembly_image(d, "strings");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let pc = entry(&a, "compare");
    let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
        panic!("expected fixed comparison")
    };
    let end = a.map().lookup(pc).unwrap().range.end_rva;
    assert_eq!(body.fragment.bytes, a.code_bytes(pc, end).unwrap());
    assert!(compiler.compile(entry(&a, "open_compare")).is_err());
}

#[test]
fn implicit_string_controls_match_hardware() {
    if !std::is_x86_feature_detected!("sse4.2") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let mut asm = String::from(
        ".text\n.globl controls\n.seh_proc controls\ncontrols:\n.seh_endprologue\nmov %rcx,%r10\nmovdqu (%r10),%xmm0\nmovdqu 17(%r10),%xmm1\n",
    );
    // Compare all combinations of format, aggregation, polarity and index.
    // Alternate register and unaligned memory operands.
    for mode in 0..128 {
        let src = if mode & 1 == 0 { "%xmm1" } else { "17(%r10)" };
        writeln!(asm,"mov $-1,%rcx\npcmpistri ${mode},{src},%xmm0\nlahf\nseto %al\nmov %rcx,{}(%rdx)\nmov %ax,{}(%rdx)",mode*10,mode*10+8).unwrap();
    }
    asm.push_str("movdqu %xmm0,1280(%rdx)\nmovdqu %xmm1,1296(%rdx)\nret\n.seh_endproc\n");
    fs::write(d.join("controls.s"), asm).unwrap();
    let image = assembly_image(d, "controls");
    let a = Analyzer::new(&image).unwrap();
    let g = a.relocation_graph(entry(&a, "controls")).unwrap();
    assert!(g.issues.is_empty());
    let ssa = ir::lift_slot_effects(&g).unwrap();
    let (opt, _) = ssa.optimize().unwrap();
    link_assembly(d, &["controls.s"], "reference.dll", Some("reference.a"));
    fs::write(
        d.join("reference.c"),
        r#"
#include <stdio.h>
__declspec(dllimport) void controls(const unsigned char*,unsigned char*);
int main(void){
 unsigned char in[33],out[1312];
 FILE *src=fopen("inputs","rb"),*dst=fopen("results","wb");
 if(!src||!dst)return 1;
 while(fread(in,sizeof(in),1,src)==1){
  controls(in,out);
  if(fwrite(out,sizeof(out),1,dst)!=1)return 2;
 }
 return fclose(dst)!=0;
}"#,
    )
    .unwrap();
    gcc(
        d,
        &[
            "-O2",
            "-Wall",
            "-Werror",
            "reference.c",
            "reference.a",
            "-o",
            "check.exe",
        ],
    );
    let mut cases = vec![];
    for n in 0..=16 {
        for width in [1, 2] {
            let mut data = [0u8; 33];
            for i in 0..16 {
                data[i] = [1, 128, 255, 2, 127][i % 5];
                data[17 + i] = [1, 128, 255, 2, 127][(i + n) % 5];
            }
            if n * width < 16 {
                data[n * width..(n + 1) * width].fill(0);
            }
            let m = 16 - n;
            if m * width < 16 {
                data[17 + m * width..17 + (m + 1) * width].fill(0);
            }
            cases.extend(data);
        }
    }
    cases.extend([0; 33]);
    cases.extend([0xff; 33]);
    fs::write(d.join("inputs"), &cases).unwrap();
    run(d, &d.join("check.exe"), &[]);
    let results = fs::read(d.join("results")).unwrap();
    assert_eq!(results.len(), cases.len() / 33 * 1312);
    for (n, input) in cases.chunks_exact(33).enumerate() {
        let mut mem = Snapshot::default();
        mem.insert(0x1000, input).unwrap();
        mem.scratch(0x2000, 1312).unwrap();
        let regs = BTreeMap::from([
            (Location::Rcx, 0x1000),
            (Location::Rdx, 0x2000),
            (Location::Rsp, 0x4008),
        ]);
        let out = ssa.run_checked(&opt, &regs, &mem, 50000).unwrap().0;
        for k in 0..1312 {
            let b = out.written[&(0x2000 + k as u64)];
            assert_eq!(
                (b.known, b.value),
                (255, u64::from(results[1312 * n + k])),
                "input {n}, mode {}, byte {}",
                k / 10,
                k % 10
            );
        }
    }
}

#[test]
fn scan_slots_require_exact_prefixes_and_saved_destination() {
    use volcanica::x64::{decode_slot, decode_typed, encode::encode};
    for (bytes, width) in [
        (&[0xf2, 0xae][..], 1),
        (&[0x66, 0xf2, 0xaf], 2),
        (&[0xf2, 0xaf], 4),
        (&[0xf2, 0x48, 0xaf], 8),
    ] {
        assert!(decode_typed(bytes, 0).is_err());
        let decoded = decode_slot(bytes, 0).unwrap();
        assert_eq!(decoded.scan_width(), Some(width));
        assert_eq!(encode(&decoded).unwrap().bytes, bytes);
        for end in 0..bytes.len() {
            assert!(decode_slot(&bytes[..end], 0).is_err());
        }
    }
    for bytes in [
        &[0xf3, 0xae][..],
        &[0x67, 0xf2, 0xaf],
        &[0xf0, 0xf2, 0xae],
        &[0xf2, 0x49, 0xaf],
    ] {
        assert!(
            decode_slot(bytes, 0)
                .ok()
                .and_then(|i| i.scan_width())
                .is_none()
        );
    }
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, save, init) in [
        ("saved", true, "mov %rdx,%rdi"),
        ("unsaved", false, "mov %rdx,%rdi"),
        ("stack_scan", true, "lea 16(%rsp),%rdi"),
    ] {
        asm.push_str(&format!(".globl {name}\n.seh_proc {name}\n{name}:\n"));
        if save {
            asm.push_str("push %rdi\n.seh_pushreg rdi\n");
        }
        asm.push_str(&format!(
            ".seh_endprologue\n{init}\nrepne scasb\nmov %rdi,%rax\n"
        ));
        if save {
            asm.push_str("pop %rdi\n");
        }
        asm.push_str("ret\n.seh_endproc\n");
    }
    fs::write(d.join("strings.s"), asm).unwrap();
    let bytes = assembly_image(d, "strings");
    let a = Analyzer::new(&bytes).unwrap();
    let compiler = RangeCompiler::new(&a).unwrap();
    let pc = entry(&a, "saved");
    let CompiledRange::Fixed(body) = compiler.compile(pc).unwrap() else {
        panic!("expected exact scan slot")
    };
    assert_eq!(
        body.fragment.bytes,
        a.code_bytes(pc, a.map().lookup(pc).unwrap().range.end_rva)
            .unwrap()
    );
    for name in ["unsaved", "stack_scan"] {
        assert!(compiler.compile(entry(&a, name)).is_err(), "{name}");
    }
}

fn scan_fixture() -> Vec<u8> {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let mut asm = String::from(".text\n");
    for (name, op) in [
        ("byte_scan", "0xf2,0xae"),
        ("word_scan", "0x66,0xf2,0xaf"),
        ("dword_scan", "0xf2,0xaf"),
        ("qword_scan", "0xf2,0x48,0xaf"),
    ] {
        asm.push_str(&format!(".globl {name}\n.seh_proc {name}\n{name}:\n.seh_endprologue\n.byte {op}\nlahf\nseto %al\nret\n.seh_endproc\n"));
    }
    fs::write(d.join("strings.s"), asm).unwrap();
    assembly_image(d, "strings")
}

#[test]
fn scan_preserves_zero_count_flags_and_stops_at_first_match() {
    use Location::*;
    let bytes = scan_fixture();
    let a = Analyzer::new(&bytes).unwrap();
    for (name, width) in [
        ("byte_scan", 1u64),
        ("word_scan", 2),
        ("dword_scan", 4),
        ("qword_scan", 8),
    ] {
        let g = a.relocation_graph(entry(&a, name)).unwrap();
        let ssa = ir::lift_slot_effects(&g).unwrap();
        let (opt, _) = ssa.optimize().unwrap();
        for reverse in [false, true] {
            let step = if reverse { width.wrapping_neg() } else { width };
            for (count, items, flags) in [
                (0, &[][..], 0x5301),
                (u64::MAX, &[1, 0], 0x4600),
                (2, &[0], 0x4600),
                (2, &[1, 1], 0x9700),
                (
                    1,
                    &[1u64 << (width * 8 - 1)],
                    if width == 1 { 0x8301 } else { 0x8701 },
                ),
            ] {
                let regs = BTreeMap::from([
                    (Rdi, 0x2000),
                    (Rcx, count),
                    (Rax, 0),
                    (Rsp, 0x4008),
                    (Df, u64::from(reverse)),
                    (Cf, 1),
                    (Pf, 0),
                    (Af, 1),
                    (Zf, 1),
                    (Sf, 0),
                    (Of, 1),
                ]);
                let mut mem = Snapshot::default();
                let mut ptr = 0x2000u64;
                for item in items {
                    mem.insert(ptr, &item.to_le_bytes()[..width as usize])
                        .unwrap();
                    ptr = ptr.wrapping_add(step);
                }
                let out = ssa.run_checked(&opt, &regs, &mem, 1000).unwrap().0;
                assert_eq!(out.loads as usize, items.len());
                assert_eq!(out.stores, 0);
                for (reg, expected, mask) in [
                    (Rdi, ptr, u64::MAX),
                    (Rcx, count - items.len() as u64, u64::MAX),
                    (Rax, flags, 65535),
                ] {
                    let b = out.outputs[&reg];
                    assert_eq!(
                        (b.known & mask, b.value & mask),
                        (mask, expected),
                        "{name} {reg:?} {reverse} {count}"
                    );
                }
            }
        }
    }
}

#[test]
fn scan_requires_ordered_projection_and_charges_each_read() {
    use Location::*;
    let bytes = scan_fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let g = a.relocation_graph(entry(&a, "byte_scan")).unwrap();
    let mut ssa = ir::lift_slot_effects(&g).unwrap();
    let (opt, _) = ssa.optimize().unwrap();
    let regs = BTreeMap::from([
        (Rdi, 0x2000),
        (Rcx, u64::MAX),
        (Rax, 0),
        (Rsp, 0x4008),
        (Df, 0),
    ]);
    let mut mem = Snapshot::default();
    mem.insert(0x2000, &[1; 1024]).unwrap();
    let err = ssa.run_checked(&opt, &regs, &mem, 256).unwrap_err();
    let exceeded = err.downcast_ref::<ir::BudgetExceeded>().unwrap();
    assert!(exceeded.location.contains("SCAS"));
    assert!(ssa.run_checked(&opt, &regs, &mem, 5000).is_err());
    let defs = &mut ssa.blocks.values_mut().next().unwrap().definitions;
    let i = defs
        .iter()
        .position(|d| matches!(d.op, ir::Op::ScanLast { .. }))
        .unwrap();
    defs.swap(i, i + 1);
    assert!(ssa.verify().is_err());
}
