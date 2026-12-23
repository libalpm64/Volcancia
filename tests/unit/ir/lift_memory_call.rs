use super::*;
use crate::Snapshot;

#[test]
fn zero_count_never_reads_either_pointer_and_clobbers_volatile_state() {
    for kind in [MemoryRoutine::Memset, MemoryRoutine::Memcpy] {
        let mut f = kind.model(0x1000).unwrap();
        assert!(canonical_contract(&f));
        f.verify().unwrap();
        let mut inputs = std::collections::BTreeMap::from([(Rcx, 0x5000), (Rdx, 0x6000), (R8, 0)]);
        let empty = Snapshot::default();
        let out = f.run_with_memory(&inputs, &empty, 1000).unwrap();
        assert!(out.written.is_empty());
        assert_eq!(out.outputs[&Rax].concrete(I64), Some(0x5000));
        for r in [Rcx, Rdx, R8, R9, R10, R11, Cf, Of, Sf, Zf, Af, Pf] {
            assert!(out.outputs[&r].concrete(r.ty()).is_none());
        }
        assert_eq!(out.outputs[&Df].concrete(I1), Some(0));
        inputs.insert(R8, 1);
        assert!(f.run_with_memory(&inputs, &empty, 1000).is_err());
        f.blocks.get_mut(&0x1000).unwrap().definitions[0].op = Op::Constant { bits: 1 };
        assert!(!canonical_contract(&f));
    }
}

#[test]
fn unknown_source_bytes_survive_optimization() {
    let f = MemoryRoutine::Memcpy.model(0x1000).unwrap();
    let before = f.read_evidence().unwrap();
    assert!(!before.is_empty());
    assert!(
        before
            .values()
            .any(|r| r.sources.iter().any(Option::is_none))
    );
    let (optimized, _) = f.optimize().unwrap();
    let after = optimized.read_evidence().unwrap();
    assert_eq!(before.len(), after.len());
    for (pc, b) in &optimized.blocks {
        assert!(b.ordered_effects().eq(f.blocks[pc].ordered_effects()));
    }
}
