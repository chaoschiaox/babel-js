//! Cargo build script for `verified_js_compiler` (`babel-js`).
//! Ensures `build/` subdirectories exist using standard-library APIs only.

use std::env;
use std::fs;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

fn main() {
    let manifest_dir = env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR must be set");
    let repo_root = Path::new(&manifest_dir)
        .parent()
        .unwrap_or_else(|| Path::new(&manifest_dir));

    let build_root = repo_root.join("build");
    for subdir in [
        "artifacts",
        "reports",
        "dist",
        "generated/cpp",
        "generated/csharp",
    ] {
        let _ = fs::create_dir_all(build_root.join(subdir));
    }

    let epoch_secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);

    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rustc-env=BABEL_JS_REPO_ROOT={}", repo_root.display());
    println!("cargo:rustc-env=BABEL_JS_BUILD_EPOCH={epoch_secs}");
}
