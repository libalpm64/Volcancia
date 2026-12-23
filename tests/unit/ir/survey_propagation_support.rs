pub(super) fn resolve(
    rows: &BTreeMap<u32, Row>,
    caller: u32,
    call: &uses::Call,
    loc: Location,
) -> Option<Json> {
    resolve_mask(rows, caller, call, loc, loc.ty().mask())
}
