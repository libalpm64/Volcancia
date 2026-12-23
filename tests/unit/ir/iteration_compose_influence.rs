use super::*;

#[test]
fn carry_thresholds_match_every_pair_of_five_bit_words() {
    for a in 0..32u32 {
        for b in 0..32u32 {
            let mut m = Manager::default();
            let bits = |v: u32| (0..5).map(|i| (v >> i) & 1).collect::<Vec<_>>();
            let (mut x, mut y) = (a, b);
            let mut trips = 0;
            while x != 0 {
                (x, y) = (((x & y) << 1) & 31, x ^ y);
                trips += 1;
            }
            let tests = thresholds(&mut m, &bits(a), &bits(b), u32::from(a != 0)).unwrap();
            assert_eq!(tests, vec![TRUE; trips], "{a} {b}");
        }
    }
}

#[test]
fn count_can_change_even_when_the_first_test_is_constant() {
    let mut m = Manager::default();
    let bit = m.input(9, 4, 0).unwrap();
    let x = [TRUE, FALSE, FALSE];
    let y = [bit, TRUE, FALSE];
    let tests = thresholds(&mut m, &x, &y, TRUE).unwrap();
    assert_eq!(tests, [TRUE, bit, bit]);
    let a = m.input_bits(&x).unwrap();
    let b = m.input_bits(&y).unwrap();
    assert_eq!(count_from_skip(&a, &b, &Masks::new(), Value(9)), None);
    assert_eq!(m.input_bits(&tests).unwrap()[&9], 16);
}

#[test]
fn masks_preserve_complements_and_reject_alternative_matches() {
    let mut m = Manager::default();
    let x = m.input(7, 3, 0).unwrap();
    let y = m.input(7, 63, 0).unwrap();
    let matched = m.and(x ^ TRUE, y).unwrap();
    assert_eq!(
        m.masked_equality(matched).unwrap(),
        Some((7, (1 << 63) | 8, 1 << 63))
    );
    assert_eq!(m.masked_equality(matched ^ TRUE).unwrap(), None);
    // The support filter deliberately reuses bits after 128 inputs.
    for i in 8..135 {
        m.input(i, 0, 0).unwrap();
    }
    let other = m.input(135, 2, 0).unwrap();
    let joined = m.and(matched, other).unwrap();
    assert_eq!(m.masked_equality(joined).unwrap(), None);
    assert_eq!(
        m.input_bits(&[joined, joined ^ TRUE]).unwrap(),
        BTreeMap::from([(7, (1 << 63) | 8), (135, 4)])
    );
    m.work = MAX_WORK;
    assert_eq!(m.input_bits(&[joined]), Err(ProofLimit::Work));
}

#[test]
fn shared_input_can_cancel_in_the_sum_and_still_choose_the_path() {
    let (a, b, total) = (Value(0), Value(1), Value(2));
    let row = |ssa, op| Expression {
        ssa,
        op,
        ty: Type::I64,
        rva: None,
        input: (ssa == a).then(|| "read".to_string()),
    };
    let rows = [
        row(a, None),
        row(b, Some(Op::Not { source: a })),
        row(total, Some(Op::binary(Binary::Add, a, b))),
    ];
    let equation = Equation {
        rows: &rows,
        operands: [a, b],
        result: total,
        linked: false,
    };
    let mut slots = Vec::new();
    let mut circuit = equation.circuit(&mut slots);
    let mut case = Case {
        zero_low_image_bits: 0,
        linked: false,
        work: 0,
        limit: None,
        proof: None,
    };
    case.prove(&equation, &[(a, 1)], &mut circuit, &slots, None, None)
        .unwrap();
    let p = case.proof.unwrap();
    assert_eq!(p.back_edges, Some([0, 1]));
    let read = &p.reads[0];
    assert_eq!(read.result, "0x0");
    assert_eq!(read.skip, "0xffffffffffffffff");
    assert_eq!(read.trip_count.as_deref(), Some("0xffffffffffffffff"));
}

#[test]
fn alignment_for_the_first_update_keeps_the_load_free() {
    let mut m = Manager::default();
    let base = [m.input(1, 0, 0).unwrap(), m.input(1, 1, 0).unwrap()];
    let load = m.input(2, 1, 0).unwrap();
    let first = m.or(base[1] ^ TRUE, load).unwrap();
    assert_eq!(runs(&mut m, first, Some(&base)).unwrap(), Some(2));
    assert_eq!(runs(&mut m, load, Some(&base)).unwrap(), None);
    assert_eq!(runs(&mut m, first, None).unwrap(), None);
    assert_eq!(runs(&mut m, TRUE, None).unwrap(), Some(0));
}
