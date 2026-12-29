use super::*;
#[test]
fn exact_alignment_only() {
    let full = [
        0x0f, 0x1f, 0x40, 0, 0x66, 0x66, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0,
    ];
    for start in [0, 4, 5] {
        assert!(long_nop_alignment(&full[start..]));
    }
    let mut fourteen = full.to_vec();
    fourteen.remove(4);
    assert!(long_nop_alignment(&fourteen));
    for i in 0..full.len() {
        let mut bad = full;
        bad[i] = 0xcc;
        assert!(!long_nop_alignment(&bad));
    }
    assert!(!long_nop_alignment(&full[..14]));
    assert!(!long_nop_alignment(&[0x66, 0x66, 0x90]));
}

#[test]
fn prefixed_alignment_is_tiled_without_partial_or_executable_suffixes() {
    let mut tile = vec![0x66; 7];
    tile.extend([0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]);
    let mut run = tile.clone();
    run.extend_from_slice(&tile);
    run.push(0x90);
    assert!(padded_nop_run(&run));
    assert!(padded_nop_run(&[0x66, 0x66, 0x66, 0x90, 0x66, 0x66, 0x90]));
    for i in 0..run.len() {
        let mut bad = run.clone();
        bad[i] = 0xcc;
        assert!(!padded_nop_run(&bad));
    }
    assert!(!padded_nop_run(&tile[..14]));
    tile.insert(0, 0x66);
    assert!(!padded_nop_run(&tile));
    run.push(0x90);
    assert!(!padded_nop_run(&run));
}

#[test]
fn aligned_long_nop_requires_one_complete_tile() {
    for n in 4..=7 {
        let mut tile = vec![0x66; n];
        tile.extend([0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]);
        assert!(long_nop_alignment(&tile));
        assert!(!long_nop_alignment(&tile[..tile.len() - 1]));
        for i in 0..tile.len() {
            let mut wrong = tile.clone();
            wrong[i] = 0xcc;
            assert!(!long_nop_alignment(&wrong));
        }
        tile[n + 4] = 1;
        assert!(!long_nop_alignment(&tile));
    }
    let mut overlong = vec![0x66; 8];
    overlong.extend([0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]);
    assert!(!long_nop_alignment(&overlong));
}
