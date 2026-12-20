//! Multi-target backends lowering Structured `JS-MIR` directly to freestanding C++20
//! (`clang++` native binaries) and self-contained C# 13 (`.NET 9` assemblies), plus Node.js
//! reference execution.

pub mod cpp_emitter;
pub mod csharp_emitter;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::frontend::{lexer::strip_types_for_node, JsProgram};
use crate::ir::{ExecSnapshot, ExecStatus};

pub use cpp_emitter::{compile_and_run_cpp, emit_cpp_program, find_cpp_compiler};
pub use csharp_emitter::{compile_and_run_csharp, emit_csharp_program, find_dotnet};

/// Locate `node` on `PATH` or standard local installation paths.
pub fn find_node() -> Option<PathBuf> {
    for cand in [
        "/Users/matthew/.local/bin/node",
        "/opt/homebrew/bin/node",
        "node",
    ] {
        let ok = Command::new(cand)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false);
        if ok {
            return Some(PathBuf::from(cand));
        }
    }
    None
}

/// Parse standardized stdout lines from a compiled binary or Node.js script into `(stdout_lines, return_val)`.
pub fn parse_process_output(code: Option<i32>, stdout: &str, stderr: &str) -> ExecSnapshot {
    let mut stdout_lines = Vec::new();
    let mut return_val = None;
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("__RETURN__:") {
            return_val = Some(rest.to_string());
        } else {
            stdout_lines.push(line.to_string());
        }
    }

    let status = match code {
        Some(0) => ExecStatus::Exited(0),
        Some(101) => ExecStatus::Panicked(stderr.trim().to_string()),
        Some(102) => ExecStatus::Overflowed(stderr.trim().to_string()),
        Some(other) => {
            ExecStatus::Crashed(format!("Unexpected exit code {other}: {}", stderr.trim()))
        }
        None => ExecStatus::Crashed("Terminated by signal".to_string()),
    };

    ExecSnapshot {
        status,
        return_val,
        stdout_lines,
        steps_taken: 0,
        gc_collections: 0,
        gc_isomorphism_verified: true,
    }
}

/// Execute `prog` directly on Node.js (`v20+`) as the ECMAScript reference oracle.
pub fn run_on_nodejs(
    node_bin: &Path,
    prog: &JsProgram,
    scratch_dir: &Path,
    stem: &str,
) -> Result<ExecSnapshot, String> {
    fs::create_dir_all(scratch_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let js_path = scratch_dir.join(format!("{stem}.node.js"));
    let plain_js = strip_types_for_node(prog);
    fs::write(&js_path, plain_js).map_err(|e| format!("write js failed: {e}"))?;

    let out = Command::new(node_bin)
        .arg(&js_path)
        .output()
        .map_err(|e| format!("Failed to invoke node: {e}"))?;

    Ok(parse_process_output(
        out.status.code(),
        &String::from_utf8_lossy(&out.stdout),
        &String::from_utf8_lossy(&out.stderr),
    ))
}
