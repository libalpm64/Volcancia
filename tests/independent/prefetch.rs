use super::*;
use ir::{Location, Op, PrefetchHint};

const LOCAL: &str =
    ".globl local_sum\n.seh_proc local_sum\nlocal_sum:\n.seh_endprologue\nret\n.seh_endproc\n";
const BODY: &str = r#"
.globl hinted
.seh_proc hinted
hinted:
.seh_endprologue
mov %r8, %rax
cmp %r9, %r8
prefetcht0 (%rcx)
prefetcht0 (%rcx)
prefetcht1 64(%rcx,%rdx,8)
prefetcht0 local_sum(%rip)
prefetcht1 128(%rsp)
prefetchnta (%rcx)
prefetcht2 64(%rcx)
prefetchw (%rcx)
adc %r9, %rax
ret
.seh_endproc
"#;

#[test]
fn preserve_order_addresses_relocation_and_carry() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("original.s"), format!(".text\n{BODY}{LOCAL}")).unwrap();
    fs::write(dir.join("exports.def"), "EXPORTS\nhinted\nlocal_sum\n").unwrap();
    fs::write(
        dir.join("test.c"),
        r#"
#include <stdint.h>
typedef uint64_t u64;
__declspec(dllimport) u64 hinted(const unsigned char *, u64, u64, u64);
int main(void) {
    unsigned char data[256] = {0};
    for (u64 i = 0; i < 65536; ++i) {
        u64 x = i * UINT64_C(0x9e3779b97f4a7c15);
        u64 y = i << 48;
        if (hinted(data, i & 15, x, y) != x + y + (x < y)) return 1;
    }
    return 0;
}
"#,
    )
    .unwrap();
    gcc(
        dir,
        &[
            "-shared",
            "original.s",
            "exports.def",
            "-Wl,--out-implib,original.a",
            "-o",
            "hints.dll",
        ],
    );
    gcc(dir, &["-O2", "test.c", "original.a", "-o", "test.exe"]);
    let check = || run(dir, &dir.join("test.exe"), &[]);
    check();
    let image = fs::read(dir.join("hints.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    let local = entry(&a, "local_sum");
    let body = compile_independent(&a, entry(&a, "hinted"), 4).unwrap();
    assert!(body.stack_accesses.is_empty());
    assert_eq!(
        body.fragment
            .instructions
            .iter()
            .filter(|i| i.decoded.is_prefetch())
            .map(|i| i.decoded.mnemonic)
            .collect::<Vec<_>>(),
        [
            "prefetcht0",
            "prefetcht0",
            "prefetcht1",
            "prefetcht0",
            "prefetcht1",
            "prefetchnta",
            "prefetcht2",
            "prefetchw"
        ]
    );
    let mut inputs = Location::GPRS
        .into_iter()
        .map(|r| (r, 1))
        .collect::<std::collections::BTreeMap<_, _>>();
    inputs.insert(Location::ImageBase, a.map().headers.preferred_base);
    inputs.insert(Location::Rsp, 0x2008);
    inputs.insert(Location::Rdx, 3);
    let replay = |other: &ir::Function| {
        body.source
            .run_checked(other, &inputs, &ir::Snapshot::default(), 1000)
    };
    let (optimized, _) = body.source.optimize().unwrap();
    for f in [&body.generated, &optimized] {
        let (state, _) = replay(f).unwrap();
        assert_eq!((state.loads, state.stores), (0, 0));
        assert!(state.written.is_empty());
    }
    for mode in 0..3 {
        let mut changed = optimized.clone();
        let block = changed.blocks.values_mut().next().unwrap();
        let other = block.params[&Location::Rdx];
        let def = block
            .definitions
            .iter_mut()
            .find(|d| matches!(d.op, Op::Prefetch { .. }))
            .unwrap();
        let Op::Prefetch { address, hint } = &mut def.op else {
            unreachable!()
        };
        match mode {
            0 => *hint = PrefetchHint::T1,
            1 => *address = other,
            _ => {
                def.ty = ir::Type::I64;
                assert!(changed.verify().is_err());
                continue;
            }
        }
        changed.verify().unwrap();
        assert!(
            replay(&changed)
                .unwrap_err()
                .to_string()
                .contains("trace changed")
        );
    }
    let mut asm = format!(".text\n{LOCAL}");
    emit("hinted", &body, local, &mut asm);
    fs::write(dir.join("new.s"), asm).unwrap();
    fs::rename(dir.join("hints.dll"), dir.join("original.dll")).unwrap();
    gcc(dir, &["-shared", "new.s", "exports.def", "-o", "hints.dll"]);
    let new = fs::read(dir.join("hints.dll")).unwrap();
    let linked = Analyzer::new(&new).unwrap();
    let start = entry(&linked, "hinted");
    let dest = entry(&linked, "local_sum");
    assert!(dest < start && local > entry(&a, "hinted"));
    let rebuilt = compile_independent(&linked, start, 4).unwrap();
    assert!(
        rebuilt
            .fragment
            .fixups
            .iter()
            .any(|x| matches!(x.target,Reference::Image{rva} if rva==i64::from(dest)))
    );
    check();
}
