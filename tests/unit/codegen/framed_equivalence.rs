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
fn only_relocated_traces_can_end_in_exact_ud2() {
    let decode = |b: &[u8]| volcanica_x64::decode_typed(b, 0x1000).unwrap();
    let fault = decode(&[0x0f, 0x0b]);
    assert_eq!(
        fixed::terminal_encoding(&fault, true),
        Some(&[0x0f, 0x0b][..])
    );
    assert_eq!(fixed::terminal_encoding(&fault, false), None);
    assert_eq!(fixed::terminal_encoding(&decode(&[0xcd, 0x29]), true), None);
    assert_eq!(
        fixed::terminal_encoding(&decode(&[0xcc]), false),
        Some(&[0xcc][..])
    );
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
