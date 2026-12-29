use super::*;
use volcanica_x64::decode_typed;

fn op(bytes: &[u8]) -> Decoded {
    decode_typed(bytes, 0).unwrap()
}
fn mixed() -> State {
    let mut state = [Origin::Other; 16];
    state[0] = Origin::Mixed;
    state
}
fn write(lanes: &mut Lanes, code: &[u8]) {
    lanes.advance(&op(code), &mixed(), &mixed());
}

#[test]
fn low_and_high_bytes_are_independent() {
    let mut lanes = Lanes::default();
    let al = op(&[0xb0, 2]).operands[0];
    let ah = op(&[0xb4, 3]).operands[0];
    let ax = op(&[0x66, 0xb8, 1, 0]).operands[0];
    write(&mut lanes, &[0xb0, 2]);
    assert!(lanes.contains(al));
    assert!(!lanes.contains(ah));
    assert!(!lanes.contains(ax));
    write(&mut lanes, &[0xb4, 3]);
    assert!(lanes.contains(ax));
    assert!(!lanes.contains(op(&[0x89, 0xc8]).operands[0]));
    assert!(!lanes.contains(op(&[0x48, 0x89, 0xc8]).operands[0]));
}

#[test]
fn byte_evidence_meets_at_branches_and_loop_headers() {
    let mut left = Lanes::default();
    let mut right = Lanes::default();
    let dl = op(&[0xb2, 2]).operands[0];
    let mut state = mixed();
    state[2] = Origin::Mixed;
    left.advance(&op(&[0xb2, 2]), &state, &state);
    right.advance(&op(&[0x8a, 0x51, 8]), &state, &state);
    assert!(left.contains(dl) && right.contains(dl));
    assert!(!left.meet(&right));
    right.advance(&op(&[0x88, 0xc2]), &state, &state);
    assert!(left.meet(&right));
    assert!(!left.contains(dl));
    assert!(!left.meet(&right));
}

#[test]
fn partial_fact_does_not_survive_unknown_writes_or_calls() {
    let al = op(&[0xb0, 2]).operands[0];
    for code in [
        &[0x48, 0xff, 0xc0][..],
        &[0x86, 0xc1],
        &[0xe8, 0, 0, 0, 0],
        &[0x66, 0x31, 0xc8],
    ] {
        let mut lanes = Lanes::default();
        write(&mut lanes, &[0x0f, 0x92, 0xc0]);
        write(&mut lanes, &[0x3c, 0x00]);
        assert!(lanes.contains(al));
        write(&mut lanes, code);
        assert!(!lanes.contains(al));
    }
}

#[test]
fn narrow_copy_cannot_launder_a_pointer() {
    let mut state = mixed();
    state[1] = Origin::Stack(-24);
    let al = op(&[0xb0, 2]).operands[0];
    let mut lanes = Lanes::default();
    write(&mut lanes, &[0xb0, 2]);
    lanes.advance(&op(&[0x88, 0xc8]), &state, &state);
    assert!(!lanes.contains(al));
    state[1] = Origin::Other;
    lanes.advance(&op(&[0x88, 0xc8]), &state, &state);
    assert!(lanes.contains(al));
    assert!(!lanes.contains(op(&[0xb4, 1]).operands[0]));
}

#[test]
fn capture_return_witness_is_distinct_from_byte_evidence() {
    let mut lanes = Lanes::entry(true);
    let mut before = mixed();
    before[0] = Origin::Stack(0);
    lanes.advance(&op(&[0x8a, 0x03]), &before, &mixed());
    assert!(lanes.paired_rax);
    let al = op(&[0xb0, 1]).operands[0];
    assert!(lanes.contains(al));
    let mut other = Lanes::entry(false);
    write(&mut other, &[0xb0, 1]);
    lanes.meet(&other);
    assert!(!lanes.paired_rax && lanes.contains(al));
    let mut lanes = Lanes::entry(true);
    write(&mut lanes, &[0x48, 0x01, 0xc8]);
    assert!(!lanes.paired_rax);
}

fn check_prefix(bytes: &[u8], r: usize, limit: usize) -> bool {
    let mut remaining = limit;
    prefix(0, r, &mut remaining, &|pc| {
        decode_typed(bytes.get(pc as usize..)?, pc).ok()
    })
    .is_some()
}

#[test]
fn scratch_needs_a_full_overwrite_before_first_use() {
    assert!(check_prefix(&[0x53, 0x48, 0x89, 0xc8], 0, 2));
    assert!(check_prefix(&[0x45, 0x31, 0xdb], 11, 1));
    assert!(!check_prefix(&[0x50, 0x31, 0xc0], 0, 2));
    assert!(!check_prefix(&[0x48, 0x8b, 0x40, 8], 0, 1));
    assert!(!check_prefix(&[0x8a, 0x01, 0xc3], 0, 2));
    assert!(!check_prefix(&[0x48, 0x01, 0xc8], 0, 1));
    assert!(!check_prefix(&[0xff, 0xd1, 0x31, 0xc0], 0, 3));
}

#[test]
fn scratch_proof_checks_both_arms_nested_calls_and_cycles() {
    let mut code = [0x74, 2, 0x31, 0xc0, 0x89, 0xc8];
    assert!(check_prefix(&code, 0, 3));
    assert!(!check_prefix(&code, 0, 2));
    code[2] = 0xc3;
    assert!(!check_prefix(&code, 0, 3));
    assert!(check_prefix(&[0xe8, 1, 0, 0, 0, 0xc3, 0x31, 0xc0], 0, 2));
    assert!(!check_prefix(&[0xe8, 2, 0, 0, 0, 0x31, 0xc0, 0xc3], 0, 3));
    assert!(!check_prefix(&[0xeb, 0xfe], 0, 64));
}

fn scratch(r: usize, value: Origin) -> Lanes {
    let mut state = [Origin::Other; 16];
    state[r] = value;
    let mut lanes = Lanes::default();
    lanes.seed_scratch(&state);
    lanes
}

#[test]
fn only_intact_captures_join_with_nonframe_scratch() {
    for r in [0, 10, 11] {
        let mut lanes = scratch(r, Origin::Stack(0));
        lanes.meet(&scratch(r, Origin::Other));
        assert!(lanes.intact_scratch(r));
        for k in [1, 2, 4, 5, 8, 9] {
            assert!(!lanes.intact_scratch(k));
        }
        for origin in [
            Origin::Stack(8),
            Origin::Stack(-8),
            Origin::Mixed,
            Origin::MaybeStack(-8),
            Origin::PairedChoice,
        ] {
            let mut bad = lanes;
            assert!(bad.meet(&scratch(r, origin)));
            assert!(!bad.intact_scratch(r));
            assert!(!bad.meet(&lanes));
        }
    }
}

#[test]
fn scratch_alternatives_survive_flags_and_unrelated_writes() {
    let mut lanes = scratch(0, Origin::Stack(0));
    write(&mut lanes, &[0x48, 0x85, 0xc0]);
    write(&mut lanes, &[0x74, 0x02]);
    write(&mut lanes, &[0x89, 0xd1]);
    assert!(lanes.intact_scratch(0));
    assert!(!lanes.contains(op(&[0xb0, 1]).operands[0]));
    write(&mut lanes, &[0x0f, 0x94, 0xc0]);
    assert!(!lanes.intact_scratch(0));
}

#[test]
fn scratch_evidence_dies_on_partial_implicit_and_derived_writes() {
    for code in [
        &[0xb0, 1][..],
        &[0xb4, 2],
        &[0x48, 0xff, 0xc0],
        &[0x48, 0xf7, 0xe1],
        &[0x86, 0xc1],
        &[0xe8, 0, 0, 0, 0],
    ] {
        let mut lanes = scratch(0, Origin::Stack(0));
        write(&mut lanes, code);
        assert!(!lanes.intact_scratch(0), "{code:x?}");
    }
    let mut before = mixed();
    before[0] = Origin::Stack(0);
    let mut lanes = scratch(0, Origin::Stack(0));
    lanes.advance(&op(&[0x8a, 0x03]), &before, &mixed());
    assert!(!lanes.intact_scratch(0));
}
