//! Compute the build cache namespace once while compiling Volcanica.
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path};

fn hash_inputs(path: &Path, hash: &mut Sha256) {
    if path.is_dir() {
        let mut children: Vec<_> = fs::read_dir(path)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        children.sort();
        for child in children {
            if !child.is_symlink() {
                hash_inputs(&child, hash)
            }
        }
    } else {
        let bytes = fs::read(path).unwrap();
        hash.update(path.to_string_lossy().as_bytes());
        hash.update([0]);
        hash.update((bytes.len() as u64).to_le_bytes());
        hash.update(bytes);
    }
}
fn main() {
    let mut hash = Sha256::new();
    for path in ["build.rs", "Cargo.toml", "Cargo.lock", "src", "crates"] {
        println!("cargo:rerun-if-changed={path}");
        hash_inputs(Path::new(path), &mut hash);
    }
    for key in ["PROFILE", "TARGET", "CARGO_ENCODED_RUSTFLAGS"] {
        hash.update(env::var(key).unwrap_or_default());
        hash.update([0]);
    }
    println!("cargo:rustc-env=VOLCANICA_BUILD_ID={:x}", hash.finalize());
}
