use volcanica::{
    lang,
    object::{self, Backend},
    program,
};

const COUNT: &str = include_str!("../examples/programs/histogram.vc");
const SCAN: &str = include_str!("../examples/programs/scan.vc");
const CHECKOUT: &str = include_str!("../examples/programs/checkout.vc");

#[test]
fn all_histogram_fields_and_buckets() {
    let p = lang::compile_program(COUNT).unwrap();
    let plan = p.return_plan().unwrap();
    assert_eq!(plan.stats.packed_counts, 1);
    // Exhaust the 4^8 distinct low-field combinations, with unrelated
    // high bits set in every nibble and above the last field.
    for k in 0..65536u64 {
        let mut word = 0xffff_ffff_cccc_cccc;
        let mut counts = [0; 4];
        for pos in 0..8 {
            let key = (k >> (2 * pos)) & 3;
            word |= key << (4 * pos);
            counts[key as usize] += 1;
        }
        for (i, &want) in counts.iter().enumerate() {
            assert_eq!(plan.evaluate(&[word, i as u64]).unwrap(), want)
        }
    }
}

#[test]
fn no_horizontal_sum_when_top_lane_would_truncate() {
    let src = COUNT
        .replace("i < 8", "i < 4")
        .replace(">> 4", ">> 21")
        .replace("& 3", "& 1");
    let p = lang::compile_program(&src).unwrap();
    let plan = p.return_plan().unwrap();
    assert_eq!(plan.evaluate(&[0, 0]).unwrap(), 4);
    assert_eq!(plan.stats.packed_counts, 0);
}

#[test]
fn prefixes_and_periods_preserve_wraparound() {
    for src in [
        SCAN.to_owned(),
        SCAN.replace("x * 8", "x * 3").replace("17, 11", "6, 27"),
        CHECKOUT.to_owned(),
        CHECKOUT.replace(">> 2", ">> 3").replace("i & 1", "i & 3"),
    ] {
        let p = lang::compile_program(&src).unwrap();
        let plan = p.return_plan().unwrap();
        assert_eq!(plan.stats.prefix_tables + plan.stats.periodic_sums, 1);
        for n in 0..16 {
            for x in [0, 1, 7, 63, 64, 1 << 63, u64::MAX - 1, u64::MAX] {
                let inputs = if p.entry().parameters == 2 {
                    vec![x, n]
                } else {
                    vec![n, x, u64::MAX - 2]
                };
                assert_eq!(
                    plan.evaluate(&inputs).unwrap(),
                    p.run(&inputs, 4096).unwrap().result
                );
            }
        }
    }
}

#[test]
fn dynamic_bounds_and_unbounded_loops_keep_checked_path() {
    for src in [
        "fn main(i:u32)->u32{let a:[u32;2]=[1,2] let dead=a[i] return 0}",
        "fn main(n:u32)->u32{var i:u32=0 while i<n {i=i+1} return i}",
        "fn main()->u32{var i:u32=0 while i<1 {i=0} return i}",
    ] {
        let p = lang::compile_program(src).unwrap();
        assert!(p.return_plan().is_err())
    }
}

#[test]
fn speed_objects_are_relifted_and_checked_fallback_is_explicit() {
    let dir = tempfile::tempdir().unwrap();
    for (j, src) in [
        SCAN,
        COUNT,
        CHECKOUT,
        include_str!("../examples/programs/vector.vc"),
        include_str!("../examples/programs/dispatch.vc"),
        "fn main(x:u64,y:u64)->u64{let a:[u64;4]=[1,0x100000000,37,5] return (x-y) ^ a[x & 3]}",
        "fn main(x:u32)->u32{let a:[u32;2]=[11,77333] return a[x&1]}",
        "fn main()->u64{return 0xffffffffffffffff}",
        include_str!("../examples/programs/signed.vc"),
    ]
    .iter()
    .enumerate()
    {
        let p = lang::compile_program(src).unwrap();
        let body = program::compile_inlined(&p, None, Default::default()).unwrap();
        let path = dir.path().join(format!("f{j}.obj"));
        let inputs = [vec![1; p.entry().parameters]];
        let r = object::export(
            &p,
            &body,
            Backend::Speed { inputs: &inputs },
            "kernel",
            &path,
        )
        .unwrap();
        if j == 8 {
            assert_eq!(r.backend, "volcanica-x64");
            assert!(r.fallback.is_some());
            assert_eq!(r.leaf_checks, 0);
        } else {
            assert_eq!(r.backend, "volcanica-speed-x64", "{j} {:?}", r.fallback);
            assert_eq!(r.leaf_checks, 65);
        }
    }
}
