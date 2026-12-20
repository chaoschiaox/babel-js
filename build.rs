// Build script for the verified JavaScript compiler
// This runs at compile time to set up build environment

use std::env;
use std::fs;
use std::path::Path;

fn main() {
    let out_dir = env::var("OUT_DIR").unwrap();
    let manifest_dir = env::var("CARGO_MANIFEST_DIR").unwrap();

    // Create build output directories
    let build_dir = Path::new(&manifest_dir).join("build");
    fs::create_dir_all(&build_dir).ok();

    let artifacts_dir = build_dir.join("artifacts");
    fs::create_dir_all(&artifacts_dir).ok();

    let reports_dir = build_dir.join("reports");
    fs::create_dir_all(&reports_dir).ok();

    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=src/");

    // Output build information
    println!("cargo:rustc-env=BUILD_DIR={}", build_dir.display());
    println!("cargo:rustc-env=ARTIFACTS_DIR={}", artifacts_dir.display());
    println!("cargo:rustc-env=REPORTS_DIR={}", reports_dir.display());

    // Set build timestamp
    let timestamp = chrono::Utc::now().to_rfc3339();
    println!("cargo:rustc-env=BUILD_TIMESTAMP={}", timestamp);
}
