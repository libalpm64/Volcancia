use super::*;
use volcanica_x64::decode_typed;

#[test]
fn query_base_permits_direct_slots_only() {
    let slot = decode_typed(&[0x89, 0x45, 0xf0], 0).unwrap();
    assert!(query_instruction(&slot, true));
    assert!(!query_instruction(&slot, false));
    let indexed = decode_typed(&[0x89, 0x44, 0x85, 0xf0], 0).unwrap();
    assert!(!query_instruction(&indexed, true));
    let address = decode_typed(&[0x48, 0x8d, 0x45, 0xf0], 0).unwrap();
    assert!(!query_instruction(&address, true));
}

#[test]
fn only_entry_captures_can_bypass_the_repeat_screen() {
    for bytes in [[0x48, 0x89, 0xe0], [0x49, 0x89, 0xe3], [0x48, 0x89, 0xe7]] {
        assert!(!external_repeat_frame(&decode_typed(&bytes, 0).unwrap()));
    }
    assert!(external_repeat_frame(
        &decode_typed(&[0x48, 0x89, 0xcf], 0).unwrap()
    ));
}
