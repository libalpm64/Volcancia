use super::*;

fn check(bytes: &[u8], rbp: bool) -> Result<u32> {
    let frame = Frame {
        saved: vec![5],
        allocation: 96,
        frame_pointer: rbp.then_some(-72),
        frame_offset: if rbp { 32 } else { 0 },
        prologue: vec![],
    };
    let c = cfg::CookieHandler {
        handler_rva: 0x800,
        cookie_rva: 0x2000,
        slot: 88,
    };
    let mut code = Vec::new();
    let mut offset = 0;
    while offset < bytes.len() {
        let rva = 0x1000 + offset as u32;
        let instruction = volcanica_x64::decode_typed(&bytes[offset..], rva)?;
        offset += usize::from(instruction.len);
        code.push(cfg::Located { rva, instruction });
    }
    scheduled_store(&code, 0x1000, &frame, c, rbp.then_some(32))
}

#[test]
fn rsp_cookie_requires_the_verified_global_mix_and_live_address() {
    let load = [0x48, 0x8b, 0x05, 0xf9, 0x0f, 0, 0];
    let mix = [0x48, 0x33, 0xc4];
    let store = [0x48, 0x89, 0x44, 0x24, 0x58];
    let direct = [&load[..], &mix, &store].concat();
    assert_eq!(check(&direct, false).unwrap(), 0x100f);
    for i in [3, 9, 14] {
        let mut wrong = direct.clone();
        wrong[i] ^= 1;
        assert!(check(&wrong, false).is_err());
    }
    let alias = [0x48, 0x8d, 0x54, 0x24, 0x20];
    let indirect = [0x48, 0x89, 0x42, 0x38];
    let run = |extra: &[u8]| check(&[&load[..], &alias, extra, &mix, &indirect].concat(), false);
    assert!(run(&[0x45, 0x31, 0xc9]).is_ok());
    for bad in [
        &[0x31, 0xd2][..],
        &[0x48, 0x89, 0xca],
        &[0x31, 0xc0],
        &[0x48, 0x89, 0xc1],
        &[0x48, 0x89, 0xcc],
        &[0xeb, 0],
        &[0xe8, 0, 0, 0, 0],
        &[0x48, 0x89, 0x0a],
    ] {
        assert!(run(bad).is_err());
    }
}

#[test]
fn rbp_cookie_requires_matching_bias_and_cleanup_initialization() {
    let mut code = [
        0x48, 0x8b, 0x05, 0xf9, 0x0f, 0, 0, 0x48, 0x33, 0xc5, 0x48, 0x89, 0x45, 0x38, 0x48, 0xc7,
        0x45, 0, 0xfe, 0xff, 0xff, 0xff,
    ];
    assert_eq!(check(&code, true).unwrap(), 0x1016);
    assert!(check(&code[..14], true).is_err());
    for i in [9, 13, 17, 18] {
        code[i] ^= 1;
        assert!(check(&code, true).is_err());
        code[i] ^= 1;
    }
}
