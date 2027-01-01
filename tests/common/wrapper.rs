use volcanica::cfg::Analyzer;

pub fn wrapper_and_observer(a: &Analyzer<'_>) -> (u32, u32) {
    let owner = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "wrapper"))
        .unwrap()
        .0;
    let observer = a
        .at(owner)
        .unwrap()
        .instructions()
        .find_map(|l| l.instruction.direct_target())
        .unwrap();
    (owner, observer.try_into().unwrap())
}
