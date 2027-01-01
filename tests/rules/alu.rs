//! Independent arithmetic formulas for scalar and bundled flags.
use std::collections::{BTreeMap, BTreeSet};
use volcanica::{
    cfg,
    ir::{self, Location::*, Type},
    lang, x64,
};

#[path = "../native/flags.rs"]
mod flags;
#[path = "../common/graph.rs"]
mod graph;

#[test]
fn integer_results_and_flags_match_vc_rules() {
    let rules = lang::compile_formula(include_str!("alu.vc")).unwrap();
    let outputs = rules.evaluate(&BTreeMap::new()).unwrap().types;
    for (width, prefix) in [(8, &[][..]), (16, &[0x66]), (32, &[]), (64, &[0x48])] {
        let mut pending: BTreeSet<_> = outputs.keys().cloned().collect();
        let sign = 1u64 << (width - 1);
        let mask = sign | (sign - 1);
        // Check both register directions independently against the decoded name.
        let mut forms = vec![];
        let mut emit = |name, op: u8, modrm: u8| {
            forms.push((name, [prefix, &[op + u8::from(width != 8), modrm]].concat()));
        };
        for (op, name) in ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"]
            .into_iter()
            .enumerate()
            .map(|(n, name)| ((n as u8) << 3, name))
            .chain([(0x88, "mov")])
        {
            emit(name, op, 0xc8);
            emit(name, op + 2, 0xc1);
        }
        emit("test", 0x84, 0xc8);
        emit("inc", 0xfe, 0xc0);
        emit("dec", 0xfe, 0xc8);
        emit("not", 0xf6, 0xd0);
        emit("neg", 0xf6, 0xd8);
        for (name, byte) in [("adcx", 0x66), ("adox", 0xf3)] {
            if width >= 32 {
                forms.push((name, [&[byte], prefix, &[0x0f, 0x38, 0xf6, 0xc1]].concat()));
            } else {
                pending.remove(name);
                pending.remove(&format!("{name}_flags"));
            }
        }
        for (name, bytes) in forms {
            let g = graph::runtime(0x1000, [bytes.as_slice(), &[0xc3]], graph::typed);
            assert_eq!(g.blocks[0].instructions[0].instruction.mnemonic, name);
            let status = format!("{name}_flags");
            pending.remove(name);
            pending.remove(&status);
            let scalar = ir::lift(&g).unwrap();
            let bundled = ir::lift_independent(&g).unwrap();
            let variants = [&scalar, &bundled].map(|f| (f, f.optimize().unwrap().0));
            // Missing inputs stand for unknown bits. Compare both paths'
            // masks before checking concrete values against the VC formulas.
            for input in [
                BTreeMap::new(),
                BTreeMap::from([(Rax, mask)]),
                BTreeMap::from([(Rcx, 0)]),
            ] {
                let [plain, packed] = variants.each_ref().map(|(f, opt)| {
                    f.run_checked(opt, &input, &ir::Snapshot::default(), 512)
                        .unwrap()
                        .0
                });
                for loc in ir::Location::FLAGS.into_iter().chain([Rax]) {
                    assert_eq!(
                        plain.outputs[&loc], packed.outputs[&loc],
                        "{name}{width} {loc:?} {input:?}"
                    );
                }
            }
            for (a, b) in [
                (0, 0),
                (0, 1),
                (0xf, 1),
                (0x10, 1),
                (sign - 1, 1),
                (sign, 1),
                (sign, sign),
                (mask, 0),
                (mask, 1),
                (mask, mask),
                (0xa55a_0123_4567_89ab, 0xff00_89ab_cdef_7654),
            ] {
                let x = a | (0xa5a5_5a5a_1234_5600 & !mask);
                let y = b | (0x5a5a_a5a5_4321_ab00 & !mask);
                for flags in [0u64, 0x401, 0x8d4, 0xcd5] {
                    let args = BTreeMap::from([
                        ("x".into(), x.into()),
                        ("y".into(), y.into()),
                        ("top".into(), (width - 1).into()),
                        ("flags".into(), flags.into()),
                    ]);
                    let expected = rules.evaluate(&args).unwrap().outputs;
                    let result = expected[name].as_u64().unwrap();
                    let bits = expected[&status].as_u64().unwrap();
                    let mut input = BTreeMap::from([(Rax, x), (Rcx, y)]);
                    input.extend(flags::FLAGS.map(|(flag, bit)| (flag, (flags >> bit) & 1)));
                    for (f, opt) in &variants {
                        let (run, _) = f
                            .run_checked(opt, &input, &ir::Snapshot::default(), 512)
                            .unwrap();
                        let case =
                            format!("{name}{width} {bytes:02x?} {x:#x} {y:#x} flags={flags:#x}");
                        assert_eq!(
                            run.outputs[&Rax].concrete(Type::I64),
                            Some(result),
                            "{case}"
                        );
                        // Ordinary lifting omits unmodified secondary registers.
                        if let Some(rcx) = run.outputs.get(&Rcx) {
                            assert_eq!(rcx.concrete(Type::I64), Some(y), "{case}");
                        }
                        let family = match name {
                            "and" | "or" | "xor" | "test" => "logical",
                            _ => name,
                        };
                        for (flag, bit) in flags::FLAGS {
                            let value =
                                flags::defined_flag(family, y, flag).then_some((bits >> bit) & 1);
                            assert_eq!(
                                run.outputs[&flag].concrete(Type::I1),
                                value,
                                "{case} {flag:?}"
                            );
                        }
                    }
                }
            }
        }
        assert!(
            pending.is_empty(),
            "untested {width}-bit rules: {pending:?}"
        );
    }
}
