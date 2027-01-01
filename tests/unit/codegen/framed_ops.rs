use super::Proof::*;

#[test]
fn permissions_stay_specific_to_each_proof() {
    for (name, allowed, denied) in [
        ("rol", Basic, Scalar),
        ("bsf", Integer, Basic),
        ("xchg", Locked, PairedLocked),
        ("shl", LocalCursor, BoundsLoad),
        ("movsx", TailExtended, Tail),
        ("movsx", HomeOutput, Dynamic),
        ("lea", HomeOutput, Indexed),
        ("sar", LeafOutput, Aligned),
        ("or", Scalar, TailExtended),
        ("inc", Tail, LeafOutput),
    ] {
        assert!(allowed.allows(name), "{name}");
        assert!(!denied.allows(name), "{name}");
    }
}

#[test]
fn unclassified_and_form_dependent_names_get_no_implicit_permissions() {
    for proof in [
        Scalar,
        Basic,
        Integer,
        HomeOutput,
        BoundsLoad,
        LocalCursor,
        Indexed,
        LeafOutput,
        Aligned,
        Dynamic,
        Tail,
        TailExtended,
        Locked,
        PairedLocked,
    ] {
        for name in ["", "unknown", "MOV", "imul", "mul", "div"] {
            assert!(!proof.allows(name), "{name}");
        }
    }
}
