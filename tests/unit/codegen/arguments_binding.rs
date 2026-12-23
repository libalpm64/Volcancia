#[test]
fn register_target_requires_an_unbroken_full_width_definition() {
    use volcanica_x64::decode_typed;
    let check = |extra: &[u8]| {
        let mut bytes = vec![0x48, 0x8d, 0x05, 0xf9, 0x0f, 0, 0, 0x49, 0x89, 0xc2];
        bytes.extend(extra);
        bytes.extend([0x41, 0xff, 0xd2]);
        let mut block = cfg::Block {
            begin_rva: 0x1000,
            end_rva: 0x1000 + bytes.len() as u32,
            instructions: vec![],
            edges: vec![],
        };
        let mut pos = 0;
        while pos < bytes.len() {
            let rva = 0x1000 + pos as u32;
            let instruction = decode_typed(&bytes[pos..], rva).unwrap();
            pos += instruction.len as usize;
            block.instructions.push(cfg::Located { rva, instruction });
        }
        register_call(&block)
    };
    assert_eq!(check(&[]), Some((0x2000, 0x100a, 0x1000)));
    assert_eq!(check(&[0x41, 0xb2, 0]), None);
    assert_eq!(check(&[0x45, 0x31, 0xd2]), None);
    assert_eq!(check(&[0xff, 0xd0]), None);
}
