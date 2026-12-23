use super::*;
use crate::{
    Location::{Cf, Rax, Rcx},
    Op,
    ir::eval::eval,
    lowering::{Pattern, pattern, pattern_with_flags},
};

fn run(p: &Pattern, a: Bits, b: Bits, c: Bits) -> [(Type, Bits); 48] {
    let mut values = [(Type::I1, Bits::default()); 48];
    for (&loc, &id) in &p.params {
        values[id.0 as usize] = (
            loc.ty(),
            match loc {
                Rax => a,
                Rcx => b,
                Cf => c,
                _ => panic!("unexpected {loc}"),
            },
        );
    }
    for d in &p.definitions {
        values[d.value.0 as usize] = (d.ty, eval(d, &values));
    }
    values
}

#[test]
fn packed_matches_scalar_flags_including_partial_bits() {
    let mut seed = 0x123456789abcdeffu64;
    let mut cases = 0;
    for (byte, wide) in [
        (0x00, 0x01),
        (0x10, 0x11),
        (0x18, 0x19),
        (0x28, 0x29),
        (0x20, 0x21),
        (0x08, 0x09),
        (0x30, 0x31),
        (0x38, 0x39),
        (0x84, 0x85),
        (0xfe, 0xff),
        (0xf6, 0xf7),
    ] {
        for w in [8, 16, 32, 64] {
            for modrm in if byte == 0xf6 {
                [0xd8, 0xd8]
            } else if byte == 0xfe {
                [0xc0, 0xc8]
            } else {
                [0xc8, 0xc0]
            } {
                let mut bytes = match w {
                    16 => vec![0x66],
                    64 => vec![0x48],
                    _ => vec![],
                };
                bytes.extend([if w == 8 { byte } else { wide }, modrm]);
                let i = crate::x64::decode_typed(&bytes, 0).unwrap();
                let expanded = pattern(0, &i, false).unwrap();
                let packed = pattern_with_flags(0, &i, false, Some(FlagDemand(STATUS))).unwrap();
                assert_eq!(
                    packed.results.keys().collect::<Vec<_>>(),
                    expanded.results.keys().collect::<Vec<_>>()
                );
                assert_eq!(
                    packed
                        .definitions
                        .iter()
                        .filter(|d| matches!(d.op, Op::FlagBundle { .. }))
                        .count(),
                    1
                );
                for demand in [0, CF, OF, CF | OF, STATUS] {
                    let projected =
                        pattern_with_flags(0, &i, false, Some(FlagDemand(demand))).unwrap();
                    let work: usize = projected
                        .definitions
                        .iter()
                        .map(|d| match d.op {
                            Op::FlagBundle { extra_steps, .. } => 1 + usize::from(extra_steps),
                            _ => 1,
                        })
                        .sum();
                    assert_eq!(
                        work,
                        expanded.definitions.len(),
                        "scalar budget {i} mask {demand:x}"
                    );
                }
                let exhaustive = w == 8 && modrm == 0xc8;
                let n = if exhaustive { 131072 } else { 0 };
                for t in 0..n + 1024 {
                    let mut next = || {
                        seed ^= seed << 13;
                        seed ^= seed >> 7;
                        seed ^= seed << 17;
                        seed
                    };
                    let mut arg = |bits| {
                        let known = if t < n + 512 { u64::MAX } else { next() };
                        Bits {
                            known,
                            value: known & if t < n { bits } else { next() },
                        }
                    };
                    let x = arg((t >> 1) & 255);
                    let y = arg((t >> 9) & 255);
                    let c = if t >= n && t % 3 == 0 {
                        Bits::default()
                    } else {
                        Bits {
                            known: 1,
                            value: t & 1,
                        }
                    };
                    let a = run(&expanded, x, y, c);
                    let b = run(&packed, x, y, c);
                    for (loc, v) in &expanded.results {
                        assert_eq!(
                            a[v.0 as usize], b[packed.results[loc].0 as usize],
                            "{i} {loc} {x:?} {y:?} {c:?}"
                        );
                    }
                    cases += 1;
                }
            }
        }
    }
    eprintln!("{cases} bundled/scalar comparisons");
}

#[test]
fn overwrite_demand_preserves_carry_and_unknown_consumers() {
    let mut pc = 0;
    let instructions = [
        [0x01, 0xc8],
        [0xff, 0xc0],
        [0x11, 0xc8],
        [0x89, 0xc1],
        [0x31, 0xc0],
        [0xd3, 0xe0],
        [0x29, 0xc8],
    ]
    .iter()
    .map(|bytes| {
        let rva = pc;
        let instruction = crate::x64::decode_typed(bytes, rva).unwrap();
        pc += u32::from(instruction.len);
        cfg::Located { rva, instruction }
    })
    .collect();
    let plan = flag_plan(&cfg::Block {
        begin_rva: 0,
        end_rva: pc,
        instructions,
        edges: vec![],
    });
    assert_eq!(
        plan.iter().map(|d| d.0).collect::<Vec<_>>(),
        [CF, CF, 0, 0, STATUS, 0, STATUS]
    );
}
