use super::*;
#[test]
fn bounded_relative_sites() {
    let good = [255, 255, 1, 8, 0, 5, 8, 0, 5, 3, 0, 0];
    assert_eq!(parse(&good, 10, false).unwrap()[0].landing_offset, Some(8));
    for n in 0..good.len() {
        assert!(parse(&good[..n], 10, false).is_err());
    }
    for (i, v) in [(0, 0), (2, 3), (3, 9), (6, 10), (7, 1), (8, 4), (9, 6)] {
        let mut bad = good;
        bad[i] = v;
        assert!(parse(&bad, 10, false).is_err());
    }
}
#[test]
fn type_and_action_bounds() {
    let mut data = [255, 0, 16, 1, 4, 0, 5, 6, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert!(parse(&data, 8, false).is_ok());
    data[9] = 127;
    assert!(parse(&data, 8, true).is_ok());
    assert!(parse(&data, 8, false).is_err());
    data[9] = 1;
    data[10] = 127;
    assert!(parse(&data, 8, false).is_err());
    data[10] = 0;
    data[9] = 2;
    assert!(parse(&data, 8, false).is_err());
}

#[test]
fn gs_scope_relocation_keeps_wrapper_and_cookie_descriptor() {
    fn record(start: u32) -> Vec<u8> {
        [0x19, 0x2000, 1, start + 4, start + 12, 1, start + 16, 0x39]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect()
    }
    let table = ExceptionTable {
        dispatch_owner: None,
        c_scope: Some(ScopeRecord {
            owner: 0x1000,
            dispatch: true,
            unwind: true,
            bytes: record(0x1000),
            cookie: Some(crate::cfg::CookieHandler {
                handler_rva: 0x2000,
                cookie_rva: 0x4000,
                slot: 0x38,
            }),
            fields: vec![12, 16, 24],
        }),
        personality: "__GSHandlerCheck_SEH",
        handler_rva: 0x2000,
        data_rva: 0x3008,
        ranges: vec![],
    };
    assert_eq!(table.c_cookie().unwrap().slot, 0x38);
    assert_eq!(
        table.relocated_unwind(0x5000).unwrap(),
        Some(record(0x5000))
    );
    assert!(table.relocated_unwind(u32::MAX - 15).is_err());
    assert_eq!(
        table.relocated_unwind(0x1000).unwrap(),
        Some(record(0x1000))
    );
}
