use super::*;

fn row(at: u32) -> RuntimeFunction {
    RuntimeFunction {
        begin_rva: at,
        end_rva: at + 0x40,
        unwind_rva: at + 0x800,
    }
}

fn fixture() -> (ScopeMap, Vec<Record>, Vec<u8>) {
    let mut map = ScopeMap::default();
    map.continuations.insert(0x110);
    map.contributions.insert(
        0x100,
        BTreeMap::from([(0x100, None), (0x120, Some(0)), (0x130, None)]),
    );
    let mut records = vec![];
    let mut handlers = vec![];
    for pc in [0x300u32, 0x200] {
        let mut region = [0; 20];
        region[8] = 1;
        region[12] = 2;
        let mut handler = [0; 20];
        handler[12..16].copy_from_slice(&pc.to_le_bytes());
        records.push(Record {
            row: row(pc),
            unwind: vec![0; 8],
            region,
            handler,
            resume_load: Some(pc + 16),
            last_call: None,
        });
        handlers.push(Catch {
            adjectives: 8,
            type_rva: Some(pc + 0x800),
            object_offset: None,
            funclet: pc,
            continuations: vec![0x110],
            from_funclet_return: true,
        });
        map.contributions
            .insert(pc, BTreeMap::from([(pc, Some(1))]));
    }
    map.regions.push(TryRegion {
        first: 0,
        last: 0,
        catch_last: 1,
        handlers,
    });
    let actions = [u32::MAX, 0, u32::MAX, 0]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    (map, records, actions)
}

#[test]
fn sibling_handlers_keep_source_order_while_runtime_rows_follow_code() {
    let (mut scopes, records, actions) = fixture();
    let proof = return_proof(row(0x100), &scopes, &actions, records, false, false, 0x1000).unwrap();
    let mut info = [0; 40];
    info[12] = 1;
    let ips = scopes
        .contributions
        .values()
        .flat_map(|m| m.iter().flat_map(|(&pc, s)| [pc, s.unwrap_or(u32::MAX)]))
        .flat_map(u32::to_le_bytes)
        .collect();
    let map = CleanupMap {
        start: 0x100,
        prefix: vec![0; 8],
        info,
        ips,
        terminal: None,
        rethrow: Some(proof),
    };
    assert!(map.permits_group(0x100, 0x1000, &scopes));
    let (runtime, out) = map
        .relocate_group(&[0x1000, 0x1100, 0x1200], 0x2000)
        .unwrap();
    assert_eq!(runtime[1].begin_rva, 0x1100);
    let off = word(&out[8..], 4) as usize - 0x2000;
    assert_eq!(word(&out[off..], 3), 2);
    assert_eq!(word(&out[off..], 4), 0x2000 + off as u32 + 20);
    assert_eq!(word(&out[off + 20..], 3), 0x1200);
    assert_eq!(word(&out[off + 40..], 3), 0x1100);
    assert!(map.relocate_group(&[0x1000, 0x1100], 0x2000).is_err());
    scopes.regions[0].handlers.swap(0, 1);
    assert!(!map.permits_group(0x100, 0x1000, &scopes));
}

#[test]
fn sibling_handlers_require_a_shared_inactive_continuation() {
    for case in 0..4 {
        let (mut scopes, records, mut actions) = fixture();
        match case {
            0 => scopes.regions[0].handlers[1].continuations[0] += 1,
            1 => {
                scopes
                    .contributions
                    .get_mut(&0x100)
                    .unwrap()
                    .insert(0x110, Some(0));
            }
            2 => {
                scopes
                    .contributions
                    .get_mut(&0x200)
                    .unwrap()
                    .insert(0x201, None);
            }
            _ => actions[12] = 1,
        }
        assert!(
            return_proof(row(0x100), &scopes, &actions, records, false, false, 0x1000).is_err()
        );
    }
}

#[test]
fn vector_catch_prefix_checks_the_slot_and_wide_stack_adjustment() {
    use crate::unwind::Code;
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 22,
        frame_register: None,
        frame_offset: 0,
        codes: vec![
            Code {
                end_offset: 22,
                op: Operation::SaveXmm {
                    register: 6,
                    offset: 32,
                },
            },
            Code {
                end_offset: 13,
                op: Operation::Allocate { bytes: 128 },
            },
            Code {
                end_offset: 6,
                op: Operation::Push { register: 5 },
            },
        ],
        stack_bytes: 136,
        exception_handler: true,
        termination_handler: true,
        handler_rva: Some(0x800),
        chain: None,
    };
    let code = [
        0x48, 0x89, 0x54, 0x24, 0x10, 0x55, 0x48, 0x81, 0xec, 128, 0, 0, 0, 0x48, 0x8d, 0x6a, 0x30,
        0x0f, 0x29, 0x74, 0x24, 32,
    ];
    let (end, leave) = frame_prefix(&u, 48, &code, false).unwrap();
    assert_eq!(end, code.len());
    assert_eq!(leave, [0x48, 0x81, 0xc4, 128, 0, 0, 0, 0x5d, 0xc3]);
    u.codes[0].op = Operation::SaveXmm {
        register: 6,
        offset: 48,
    };
    assert!(frame_prefix(&u, 48, &code, false).is_err());
}
