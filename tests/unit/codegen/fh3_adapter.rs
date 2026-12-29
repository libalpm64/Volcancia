use super::*;

#[test]
fn short_fh3_only_varies_the_call_displacements_and_boolean_width() {
    let ends = [34, 47, 60, 109];
    for width in [0x88, 0x89] {
        let mut code = SHORT_ADAPTER;
        code[81] = width;
        assert_eq!(adapter_calls(0, &code).unwrap(), ends);
        assert!(adapter_calls(0, &code[..124]).is_err());
        for i in 0..code.len() {
            let mut different = code;
            different[i] ^= 1;
            let allowed = i == 81 || ends.iter().any(|&end| (end - 4..end).contains(&(i as u32)));
            assert_eq!(adapter_calls(0, &different).is_ok(), allowed, "byte {i}");
        }
    }
}

#[test]
fn scheduled_fh3_adapter_requires_the_whole_sequence() {
    let mut code = ADAPTER;
    code[64..108].copy_from_slice(&REORDERED_ARGS);
    let ends = [42, 55, 64, 113];
    assert_eq!(reordered_calls(0, &code).unwrap(), ends);
    assert!(adapter_calls(0, &code).is_err());
    assert!(reordered_calls(0, &ADAPTER).is_err());
    assert!(reordered_calls(0, &code[..133]).is_err());
    for i in 0..code.len() {
        let mut different = code;
        different[i] ^= 1;
        let allowed = ends.iter().any(|&end| (end - 4..end).contains(&(i as u32)));
        assert_eq!(reordered_calls(0, &different).is_ok(), allowed, "byte {i}");
    }
}

#[test]
fn late_first_state_requires_placement_and_exact_boundaries() {
    let row = RuntimeFunction {
        begin_rva: 0x100,
        end_rva: 0x140,
        unwind_rva: 0x800,
    };
    let bounds = BTreeSet::from([0x100, 0x110, 0x130]);
    let check = |pairs: &[(u32, u32)], placement| {
        let table: Vec<_> = pairs
            .iter()
            .flat_map(|&(pc, state)| [pc, state])
            .flat_map(u32::to_le_bytes)
            .collect();
        cleanup_states(row, 2, &table, &bounds, placement)
    };
    let table = [(0x110, 0), (0x131, 1), (0x140, u32::MAX)];
    let states = check(&table, true).unwrap();
    assert_eq!(
        states,
        BTreeMap::from([(0x110, Some(0)), (0x131, Some(1)), (0x140, None)])
    );
    assert!(check(&table, false).is_err());
    assert!(check(&[(0x100, u32::MAX), (0x110, 0)], false).is_ok());
    for bad in [
        &[(0xff, 0)][..],
        &[(0x112, 0)],
        &[(0x140, u32::MAX)],
        &[(0x110, 2)],
        &[(0x110, 0), (0x110, 1)],
        &[(0x130, 1), (0x110, 0)],
        &[(0x110, 0), (0x140, 0)],
    ] {
        assert!(check(bad, true).is_err());
    }
}

#[test]
fn moving_a_late_map_preserves_its_first_threshold_and_gs_descriptor() {
    let mut prefix = vec![0u8; 16];
    prefix[12..].copy_from_slice(&0x43u32.to_le_bytes());
    let ips = [0x110, 0, 0x131, 1, 0x140, u32::MAX]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    let map = CleanupMap {
        start: 0x100,
        prefix,
        info: [0; 40],
        ips,
        terminal: None,
        rethrow: None,
    };
    let out = map.relocate(0x300, 0x400).unwrap();
    assert_eq!(word(&out, 2), 0x410);
    assert_eq!(word(&out, 3), 0x43);
    assert_eq!(word(&out, 10), 0x438);
    assert_eq!(
        (14..20).map(|i| word(&out, i)).collect::<Vec<_>>(),
        [0x310, 0, 0x331, 1, 0x340, u32::MAX]
    );
    assert!(map.relocate(u32::MAX, 0x400).is_err());
}

#[test]
fn bounded_fh3_try_and_catch_tables() {
    let parse = |fields: [u32; 5], budget: &mut u32| {
        let bytes: Vec<u8> = fields.into_iter().flat_map(u32::to_le_bytes).collect();
        try_header(bytes.as_slice().try_into().unwrap(), 7, budget)
    };
    let mut budget = 4;
    assert_eq!(
        parse([0, 1, 6, 4, 0x100], &mut budget).unwrap(),
        [0, 1, 6, 4, 0x100]
    );
    assert_eq!(budget, 0);
    assert!(parse([0, 1, 6, 1, 0x100], &mut budget).is_err());
    for bad in [
        [2, 1, 6, 1, 4],
        [1, 1, 1, 1, 4],
        [1, 1, 7, 1, 4],
        [0, 1, 6, 0, 4],
        [0, 1, 6, 1, 0],
        [0, 1, 6, 1, 5],
        [0, 1, 6, u32::MAX, 4],
    ] {
        assert!(parse(bad, &mut 256).is_err());
    }
}

#[test]
fn shared_fh3_ip_map_respects_adjacent_funclets() {
    let check_mode = |pairs: &[(u32, u32)], terminal: bool| {
        let mut pieces = BTreeMap::new();
        for start in [0x100, 0x120, 0x130] {
            let row = RuntimeFunction {
                begin_rva: start,
                end_rva: start + 16,
                unwind_rva: 0x200,
            };
            pieces.insert(start, (row, BTreeSet::from([start, start + 4])));
        }
        let bytes: Vec<_> = pairs
            .iter()
            .flat_map(|&(ip, s)| [ip, s])
            .flat_map(u32::to_le_bytes)
            .collect();
        catch_states(3, &bytes, pieces, false, terminal)
    };
    let check = |pairs: &[(u32, u32)]| check_mode(pairs, false);
    let mut sentinel = [
        (0x100, u32::MAX),
        (0x104, 0),
        (0x110, u32::MAX),
        (0x120, 1),
        (0x130, 2),
    ];
    assert!(check(&sentinel).is_err());
    assert_eq!(check_mode(&sentinel, true).unwrap()[&0x100][&0x110], None);
    for bad in [(0x110, 1), (0x111, u32::MAX), (0x120, u32::MAX)] {
        sentinel[2] = bad;
        assert!(check_mode(&sentinel, true).is_err());
    }
    let good = [(0x100, u32::MAX), (0x104, 0), (0x120, 1), (0x130, 2)];
    let parts = check(&good).unwrap();
    assert_eq!(parts[&0x120].len(), 1);
    assert_eq!(parts[&0x130][&0x130], Some(2));
    for bad in [(0x110, 1), (0x121, 1), (0x130, 1), (0x120, 3), (0x140, 1)] {
        let mut pairs = good;
        pairs[2] = bad;
        assert!(check(&pairs).is_err());
    }
    assert!(check(&good[..3]).is_err());
}
