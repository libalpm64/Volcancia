use super::*;

#[test]
fn modular_coefficients_and_displacement_limits() {
    let x = Affine {
        terms: BTreeMap::from([(Location::Rcx, 1)]),
        bias: u64::MAX,
    };
    assert_eq!(x.clone().plus(&x, u64::MAX), Affine::default());
    for k in [1, 2, 3, 4, 5, 8, 9] {
        for n in [i32::MIN, -129, -128, 0, 127, 128, i32::MAX] {
            let form = Affine {
                terms: BTreeMap::from([(Location::Rcx, k)]),
                bias: n as u64,
            };
            let i = append_checked(&mut Vec::new(), 0, form.select().unwrap()).unwrap();
            let p = lowering::pattern(0, &i, false).unwrap();
            assert_eq!(
                Affine::form(&p.params, &p.definitions, p.results[&Location::Rax]),
                Some(form)
            );
        }
    }
    assert!(
        Affine {
            bias: i32::MAX as u64 + 1,
            ..x.clone()
        }
        .select()
        .is_none()
    );
    assert!(Affine::default().plus(&x, 7).select().is_none());
}

#[test]
fn refuse_partial_registers_memory_carry_and_implicit_outputs() {
    for bytes in [
        &[0x89, 0xc8][..],
        &[0x48, 0x8b, 0x01],
        &[0x48, 0x11, 0xd0],
        &[0x48, 0xf7, 0xe9],
        &[0x48, 0xd1, 0xc0],
        &[0x48, 0xff, 0xc0],
    ] {
        let i = decode_typed(bytes, 0).unwrap();
        assert!(!pure(&i, false) && !pure(&i, true));
    }
    let copy = decode_typed(&[0x48, 0x89, 0xc8], 0).unwrap();
    assert!(pure(&copy, false) && !pure(&copy, true));
}
