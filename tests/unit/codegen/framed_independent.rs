use super::*;

#[test]
fn tail_adapter_preserves_frame_and_nonvolatile_registers() {
    let accepts =
        |bytes: &[u8]| frameless_instruction(&volcanica_x64::decode_typed(bytes, 0x1000).unwrap());
    assert!(accepts(&[0x48, 0x8d, 0x49, 8]));
    assert!(accepts(&[0xff, 0x25, 0, 0, 0, 0]));
    assert!(!accepts(&[0x48, 0x89, 0xcb]));
    assert!(!accepts(&[0x48, 0x8b, 0x44, 0x24, 0x28]));
    assert!(!accepts(&[0x48, 0x89, 0xe1]));
    assert!(!accepts(&[0xe8, 0, 0, 0, 0]));
}
