use super::*;

fn bound(bytes: &[u8], count: u8) -> Option<u8> {
    let mut offset = 0;
    let mut code = vec![];
    while offset < bytes.len() {
        let rva = offset as u32;
        let instruction = volcanica_x64::decode_typed(&bytes[offset..], rva).unwrap();
        offset += usize::from(instruction.len);
        code.push(cfg::Located { instruction, rva });
    }
    maximum(code.iter(), count)
}

#[test]
fn copy_bound_requires_live_unsigned_comparison() {
    let prefix = [
        0x49, 0x63, 0xe8, // movsxd rbp,r8d
        0x48, 0x8b, 0xf5, // mov rsi,rbp
        0x48, 0x3b, 0xc5, // cmp rax,rbp
        0x48, 0x0f, 0x42, 0xf0, // cmovb rsi,rax
    ];
    let mut narrow = prefix.to_vec();
    narrow.extend([0x4c, 0x8b, 0xc6]);
    assert_eq!(bound(&narrow, 3), Some(3));
    let mut wide = prefix.to_vec();
    wide.extend([0x48, 0x8d, 0x1c, 0x36, 0x4c, 0x8b, 0xc3]);
    assert_eq!(bound(&wide, 3), Some(6));
    assert_eq!(bound(&wide, 9), None);
    let mut clobbered = vec![0x41, 0xb0, 0xff]; // mov r8b,255
    clobbered.extend(&narrow);
    assert_eq!(bound(&clobbered, 3), None);
    for (pos, byte) in [(8, 0xc3), (11, 0x47), (12, 0xf1)] {
        let mut bad = narrow.clone();
        bad[pos] = byte;
        assert_eq!(bound(&bad, 3), None);
    }
    narrow.splice(9..9, [0x48, 0x2b, 0xc9]); // sub rcx,rcx
    assert_eq!(bound(&narrow, 3), None);
}

#[test]
fn copy_cases_check_exact_read_and_write_lanes() {
    let code = [
        0x8b, 0x0a, 0x44, 0x0f, 0xb7, 0x42, 4, 0x89, 8, 0x66, 0x44, 0x89, 0x40, 4, 0xc3,
    ];
    assert_eq!(case(&code, 6), Some(code.len()));
    for n in [0, 4, 5, 7, 16, 17] {
        assert!(case(&code, n).is_none())
    }
    for (i, v) in [
        (1, 0x09),
        (6, 3),
        (6, 5),
        (8, 0x10),
        (12, 0x48),
        (13, 2),
        (14, 0xcc),
    ] {
        let mut bad = code;
        bad[i] = v;
        assert!(case(&bad, 6).is_none());
    }
    assert!(case(&[0x0f, 0xb6, 0x0a, 0x88, 0x28, 0xc3], 1).is_none());
}

#[test]
fn copy_dispatch_validates_every_short_target() {
    let mut image = [0u8; 256];
    image[..16].copy_from_slice(&[
        0x4c, 0x8b, 0xd9, 0x4c, 0x8b, 0xd2, 0x49, 0x83, 0xf8, 16, 0x0f, 0x86, 16, 0, 0, 0,
    ]);
    image[32..55].copy_from_slice(&[
        0x48, 0x8b, 0xc1, 0x4c, 0x8d, 0x0d, 214, 255, 255, 255, 0x43, 0x8b, 0x8c, 0x81, 55, 0, 0,
        0, 0x49, 0x03, 0xc9, 0xff, 0xe1,
    ]);
    image[55] = 80;
    image[59] = 81;
    image[63] = 87;
    image[80..94].copy_from_slice(&[
        0xc3, 0x0f, 0xb6, 0x0a, 0x88, 0x08, 0xc3, 0x0f, 0xb7, 0x0a, 0x66, 0x89, 0x08, 0xc3,
    ]);
    let check =
        |data: &[u8], max| dispatch(0, max, |pc, len| data.get(pc as usize..(pc + len) as usize));
    assert_eq!(check(&image, 2), Some(()));
    for pos in [9, 11, 12, 38, 45, 46, 55, 59, 63, 83, 93] {
        let mut bad = image;
        bad[pos] ^= 1;
        assert!(check(&bad, 2).is_none(), "{pos}");
    }
    assert!(check(&image, 3).is_none());
}

#[test]
fn copy_source_requires_all_initialized_bytes() {
    let mut known = Inputs::default();
    known.0.insert(-1, 0x3f00);
    let mut state = [Origin::Other; 16];
    let source = Origin::Stack(-56);
    state[2] = source;
    let ok = |state: &State, known: &Inputs| applies(Some((123, 6)), 123, source, state, known);
    assert!(ok(&state, &known));
    assert!(!applies(Some((123, 6)), 124, source, &state, &known));
    state[1] = Origin::Stack(-52);
    assert!(!ok(&state, &known));
    state[1] = Origin::Other;
    known.0.insert(-1, 0x3b00);
    assert!(!ok(&state, &known));
}
