use super::*;

#[test]
fn alignment_needs_code_on_both_sides() {
    let bounded = |begin_rva, end_rva| interior_gap(10, 20, &cfg::Span { begin_rva, end_rva });
    assert!(bounded(11, 19));
    assert!(!bounded(10, 19));
    assert!(!bounded(11, 20));
    assert!(!bounded(19, 19));
}

#[test]
fn query_patterns_read_selectors_before_zero_extending_outputs() {
    use volcanica_ir::{Location, Op, Type, lowering};
    for (bytes, inputs, outputs) in [
        (
            &[0x0f, 0xa2][..],
            &[Location::Rax, Location::Rcx][..],
            &[0, 1, 2, 3][..],
        ),
        (&[0x0f, 0x01, 0xd0][..], &[Location::Rcx][..], &[0, 2][..]),
    ] {
        let i = volcanica_x64::decode_typed(bytes, 0x1000).unwrap();
        let p = lowering::pattern(0x1000, &i, false).unwrap();
        assert!(p.params.keys().copied().eq(inputs.iter().copied()));
        assert_eq!(p.results.len(), outputs.len());
        for &r in outputs {
            let register = Location::GPRS[r];
            let value = p.results[&register];
            let extended = p.definitions.iter().find(|d| d.value == value).unwrap();
            assert_eq!(extended.ty, Type::I64);
            let Op::Extend {
                source,
                signed: false,
            } = extended.op
            else {
                panic!("expected zero extension")
            };
            let part = p.definitions.iter().find(|d| d.value == source).unwrap();
            assert_eq!(part.ty, Type::I32);
            assert!(matches!(part.op,Op::ProcessorQuery{output,leaf,..}
                if usize::from(output)==r && leaf.is_some()==(inputs.len()==2)));
            assert!(part.op.is_memory_effect());
        }
    }
}

#[test]
fn processor_reads_split_one_sample_and_preserve_order() {
    use volcanica_ir::{Location, Op, Type, lowering};
    use volcanica_x64::{decode_slot, encode::encode};
    for opcode in [0x31, 0x32, 0x33] {
        let bytes = [0x0f, opcode];
        let i = decode_slot(&bytes, 0).unwrap();
        assert_eq!(encode(&i).unwrap().bytes, bytes);
        let p = lowering::pattern(0, &i, false).unwrap();
        let mut effects = p.definitions.iter().filter(|d| d.op.is_memory_effect());
        let sample = effects.next().unwrap();
        assert!(effects.next().is_none());
        assert_eq!(sample.ty, Type::I64);
        assert!(
            matches!(sample.op,Op::ProcessorRead{source,selector} if source.mnemonic()==i.mnemonic && selector.is_some()==(opcode!=0x31))
        );
        for (loc, shift) in [(Location::Rax, 0), (Location::Rdx, 32)] {
            let result = p.results[&loc];
            let d = p.definitions.iter().find(|d| d.value == result).unwrap();
            let Op::Extend {
                source: part,
                signed: false,
            } = d.op
            else {
                panic!("missing zero extension")
            };
            assert!(p.definitions.iter().any(|d| d.value==part && matches!(d.op,Op::Extract{source,offset} if offset==shift && source==sample.value)));
        }
    }
    let write = decode_slot(&[0x0f, 0x30], 0).unwrap();
    let p = lowering::pattern(0, &write, false).unwrap();
    assert!(p.results.is_empty());
    assert!(
        p.definitions
            .iter()
            .any(|d| matches!(d.op, Op::ProcessorWrite { .. }) && d.op.is_memory_effect())
    );
    assert_eq!(p.params.len(), 3);
    for bytes in [[0x66, 0x0f, 0x32], [0xf0, 0x0f, 0x30], [0x48, 0x0f, 0x33]] {
        assert!(decode_slot(&bytes, 0).is_err());
    }
}

#[test]
fn slot_effects_round_trip_without_seeding_discovery() {
    use volcanica_ir::{Op, RangeTag, Type, lowering};
    use volcanica_x64::{decode_slot, decode_typed, encode::encode};

    for (bytes, width) in [
        (&[0xec][..], Type::I8),
        (&[0x66, 0xed], Type::I16),
        (&[0xed], Type::I32),
        (&[0xee], Type::I8),
        (&[0x66, 0xef], Type::I16),
        (&[0xef], Type::I32),
    ] {
        assert!(decode_typed(bytes, 0).is_err());
        let i = decode_slot(bytes, 0).unwrap();
        assert_eq!(encode(&i).unwrap().bytes, bytes);
        let p = lowering::pattern(0, &i, false).unwrap();
        let mut effects = p.definitions.iter().filter(|d| d.op.is_memory_effect());
        let d = effects.next().unwrap();
        assert_eq!(d.ty, width);
        assert!(
            matches!(d.op,Op::PortIo {output,..} if output.is_some()==(bytes.last().unwrap() >= &0xee))
        );
        assert!(effects.next().is_none());
        assert_eq!(p.results.is_empty(), i.mnemonic == "out");
    }
    for bytes in [
        &[0x0f, 0xc3, 0x11][..],
        &[0x4c, 0x0f, 0xc3, 0x49, 8],
        &[0x66, 0x0f, 0xe7, 0x01],
        &[0x0f, 0x2b, 0x01],
        &[0x66, 0x0f, 0x2b, 0x01],
    ] {
        assert!(decode_typed(bytes, 0).is_err());
        let i = decode_slot(bytes, 0).unwrap();
        assert_eq!(encode(&i).unwrap().bytes, bytes);
        let p = lowering::pattern(0, &i, false).unwrap();
        let stores: Vec<_> = p
            .definitions
            .iter()
            .filter_map(|d| match d.op {
                Op::Store {
                    alignment, range, ..
                } => Some((alignment, range)),
                _ => None,
            })
            .collect();
        if i.mnemonic == "movnti" {
            assert_eq!(stores, [(1, RangeTag::Streaming)]);
        } else {
            assert_eq!(
                stores,
                [
                    (16, RangeTag::StreamingVectorStart),
                    (1, RangeTag::Streaming)
                ]
            );
        }
    }
    for bytes in [
        &[0x0f, 0xae, 0xf8][..],
        &[0x0f, 0xae, 0xf0],
        &[0xf4],
        &[0xfa],
        &[0xfb],
    ] {
        let i = decode_slot(bytes, 0).unwrap();
        assert_eq!(encode(&i).unwrap().bytes, bytes);
        let p = lowering::pattern(0, &i, false).unwrap();
        assert!(
            p.definitions
                .iter()
                .any(|d| matches!(d.op,Op::SystemBarrier {kind} if kind.mnemonic()==i.mnemonic))
        );
    }
    for bytes in [
        &[0x0f, 0xc3, 0xc1][..],
        &[0x66, 0x0f, 0xe7, 0xc1],
        &[0x0f, 0x2b, 0xc1],
        &[0x66, 0xec],
        &[0x48, 0xef],
        &[0xf0, 0xed],
        &[0xf3, 0xf4],
    ] {
        assert!(decode_slot(bytes, 0).is_err(), "{bytes:x?}");
    }
}

#[test]
fn only_relocated_traces_can_end_in_exact_ud2() {
    let decode = |b: &[u8]| volcanica_x64::decode_typed(b, 0x1000).unwrap();
    let fault = decode(&[0x0f, 0x0b]);
    assert_eq!(
        fixed::terminal_encoding(&fault, true),
        Some(&[0x0f, 0x0b][..])
    );
    assert_eq!(fixed::terminal_encoding(&fault, false), None);
    assert_eq!(
        fixed::terminal_encoding(&decode(&[0xcd, 0x29]), false),
        None
    );
    assert_eq!(
        fixed::terminal_encoding(&decode(&[0xcc]), false),
        Some(&[0xcc][..])
    );
}

#[test]
fn relocated_fast_fail_requires_an_exact_vector_and_encoding() {
    for vector in 0..=u8::MAX {
        let instruction = volcanica_x64::decode_typed(&[0xcd, vector], 0x1000).unwrap();
        assert_eq!(
            fixed::terminal_encoding(&instruction, true),
            (vector == 0x29).then_some(&[0xcd, 0x29][..])
        );
        assert_eq!(fixed::terminal_encoding(&instruction, false), None);
    }
    let mut malformed = volcanica_x64::decode_typed(&[0xcd, 0x29], 0x1000).unwrap();
    malformed.len = 3;
    assert_eq!(fixed::terminal_encoding(&malformed, true), None);
}

#[test]
fn recursion_rebases_only_an_exact_call_to_the_entry() {
    let call = volcanica_x64::decode_typed(&[0xe8, 0xeb, 0xff, 0xff, 0xff], 0x1010).unwrap();
    assert!(recursive_call(&call, 0x1000));
    assert!(!recursive_call(&call, 0x0fff));
    let jump = volcanica_x64::decode_typed(&[0xe9, 0xeb, 0xff, 0xff, 0xff], 0x1010).unwrap();
    assert!(!recursive_call(&jump, 0x1000));
    let indirect = volcanica_x64::decode_typed(&[0xff, 0xd0], 0x1010).unwrap();
    assert!(!recursive_call(&indirect, 0x1000));
}

#[test]
fn dispatch_kills_require_full_overwrite_and_fresh_flags() {
    let at = |bytes: &[u8]| cfg::Located {
        rva: 0x1000,
        instruction: volcanica_x64::decode_typed(bytes, 0x1000).unwrap(),
    };
    let kills_dispatch_state = |code: &[cfg::Located], r: u8| {
        dispatch_remainder(code, DISPATCH_FLAGS | (1u64 << r)) == Some(0)
    };
    let carry = dispatch_remainder(&[at(&[0x85, 0xc9])], DISPATCH_FLAGS | 1).unwrap();
    assert_eq!(carry, 1);
    assert_eq!(dispatch_remainder(&[at(&[0x89, 0xc8])], carry), Some(0));
    assert_eq!(dispatch_remainder(&[at(&[0x8b, 0x08])], carry), None);
    assert!(kills_dispatch_state(&[at(&[0x31, 0xc0])], 0));
    assert!(!kills_dispatch_state(&[at(&[0x89, 0xc8])], 0));
    assert!(!kills_dispatch_state(
        &[at(&[0x85, 0xc0]), at(&[0x31, 0xc0])],
        0
    ));
    assert!(!kills_dispatch_state(
        &[at(&[0xb0, 0]), at(&[0x85, 0xc9])],
        0
    ));
}
#[test]
fn reject_address_width_order_and_target_changes() {
    let f = Fragment {
        entry_rva: 0x1000,
        blocks: BTreeMap::from([(0x1100, 0x30)]),
        original_instructions: 0,
        allocation: Allocation::default(),
        instructions: vec![],
        bytes: vec![],
        fixups: vec![],
        boundaries: BTreeMap::new(),
        rsp_deltas: BTreeMap::new(),
    };
    let at = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: volcanica_x64::decode_typed(bytes, rva).unwrap(),
    };
    let load = at(0x1000, &[0x48, 0x8b, 0x44, 0x24, 0x20]);
    for changed in [
        at(0x1000, &[0x48, 0x8b, 0x44, 0x24, 0x21]),
        at(0x1000, &[0x8b, 0x44, 0x24, 0x20]),
        at(0x1000, &[0x48, 0x89, 0x44, 0x24, 0x20]),
        at(0x1000, &[0x48, 0x8b, 0x44, 0x25, 0x20]),
    ] {
        assert!(!paired_instruction(&load, &changed, &f));
    }
    let rip = at(0x1000, &[0x8b, 5, 0x40, 0, 0, 0]);
    assert!(paired_instruction(
        &rip,
        &at(0x1004, &[0x8b, 5, 0x3c, 0, 0, 0]),
        &f
    ));
    assert!(!paired_instruction(
        &rip,
        &at(0x1004, &[0x8b, 5, 0x40, 0, 0, 0]),
        &f
    ));
    let branch = at(0x1000, &[0xe9, 0xfb, 0, 0, 0]);
    assert!(paired_instruction(&branch, &at(0x1000, &[0xeb, 0x2e]), &f));
    assert!(!paired_instruction(&branch, &at(0x1000, &[0xeb, 0x2f]), &f));
}
