//! Multi-target backends lowering Structured `JS-MIR` directly to freestanding C++20
//! (`clang++` native binaries) and self-contained C# 13 (`.NET 9` assemblies), plus Node.js
//! reference execution.

pub mod cpp_emitter;
pub mod csharp_emitter;
pub mod roundtrip;

use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use crate::frontend::{
    lexer::{strip_types_for_node, strip_types_raw_source},
    JsProgram,
};
use crate::ir::{ExecSnapshot, ExecStatus};

pub use cpp_emitter::{compile_and_run_cpp, emit_cpp_program, find_cpp_compiler};
pub use csharp_emitter::{compile_and_run_csharp, emit_csharp_program, find_dotnet};
pub use roundtrip::{
    convert_cpp_to_js_roundtrip, convert_csharp_to_js_roundtrip, convert_js_to_cpp_roundtrip,
    convert_js_to_csharp_roundtrip, decompile_mir_to_canonical_js, parse_emitted_cpp_to_mir,
    parse_emitted_csharp_to_mir, paste_back_cpp_to_js, paste_back_csharp_to_js, reverse_cpp_to_js,
    reverse_csharp_to_js, reverse_js_to_cpp, reverse_js_to_csharp, unsanitize_ident,
};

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
///
/// Only extracts `__RETURN__:<val>` from the **final** stdout line when `code == Some(0)`,
/// preventing user `console.log("__RETURN__:...")` output or non-zero exit traps (`101`/`102`)
/// from spoofing a clean return value.
pub fn parse_process_output(code: Option<i32>, stdout: &str, stderr: &str) -> ExecSnapshot {
    let all_lines: Vec<&str> = if stdout.is_empty() {
        Vec::new()
    } else {
        let trimmed = if cfg!(windows) {
            stdout
                .strip_suffix("\r\n")
                .or_else(|| stdout.strip_suffix('\n'))
                .unwrap_or(stdout)
        } else {
            stdout.strip_suffix('\n').unwrap_or(stdout)
        };
        trimmed
            .split('\n')
            .map(|ln| {
                if cfg!(windows) {
                    ln.strip_suffix('\r').unwrap_or(ln)
                } else {
                    ln
                }
            })
            .collect()
    };
    let (stdout_lines, return_val) = if code == Some(0) {
        if let Some((&last, init)) = all_lines.split_last() {
            if let Some(rest) = last.strip_prefix("__RETURN__:") {
                (
                    init.iter().map(|s| (*s).to_string()).collect(),
                    Some(rest.to_string()),
                )
            } else {
                (all_lines.into_iter().map(str::to_string).collect(), None)
            }
        } else {
            (Vec::new(), None)
        }
    } else {
        (all_lines.into_iter().map(str::to_string).collect(), None)
    };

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

/// Execute a target process (`node`, native C++20 binary, or `.NET 9` assembly) with a bounded
/// wall-clock step/time budget, mapping non-termination to `ExecStatus::Overflowed` (`102`).
pub fn run_command_with_timeout(
    cmd: &mut Command,
    timeout: Duration,
) -> Result<ExecSnapshot, String> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("Failed to spawn process: {e}"))?;
    let mut out_pipe = child
        .stdout
        .take()
        .ok_or_else(|| "Failed capturing child stdout".to_string())?;
    let mut err_pipe = child
        .stderr
        .take()
        .ok_or_else(|| "Failed capturing child stderr".to_string())?;
    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out_pipe.read_to_end(&mut buf);
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = err_pipe.read_to_end(&mut buf);
        buf
    });

    let start = Instant::now();
    let exit_code = loop {
        match child
            .try_wait()
            .map_err(|e| format!("Failed polling process: {e}"))?
        {
            Some(status) => break status.code(),
            None => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let stdout_bytes = out_handle.join().unwrap_or_default();
                    let _ = err_handle.join();
                    return Ok(parse_process_output(
                        Some(102),
                        &String::from_utf8_lossy(&stdout_bytes),
                        "Execution timeout / non-terminating loop",
                    ));
                }
                thread::sleep(Duration::from_millis(5));
            }
        }
    };
    let stdout_bytes = out_handle.join().unwrap_or_default();
    let stderr_bytes = err_handle.join().unwrap_or_default();
    Ok(parse_process_output(
        exit_code,
        &String::from_utf8_lossy(&stdout_bytes),
        &String::from_utf8_lossy(&stderr_bytes),
    ))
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

    let mut cmd = Command::new(node_bin);
    cmd.arg(&js_path);
    run_command_with_timeout(&mut cmd, Duration::from_secs(5))
}

/// Execute raw Typed JS source directly on Node.js via token-level type erasure (zero AST re-printing!),
/// catching any frontend string-escape, literal, or property-ordering miscompilation.
pub fn run_raw_source_on_nodejs(
    node_bin: &Path,
    raw_src: &str,
    scratch_dir: &Path,
    stem: &str,
) -> Result<ExecSnapshot, String> {
    fs::create_dir_all(scratch_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let js_path = scratch_dir.join(format!("{stem}.raw.node.js"));
    let plain_js = strip_types_raw_source(raw_src)?;
    fs::write(&js_path, plain_js).map_err(|e| format!("write raw js failed: {e}"))?;

    let mut cmd = Command::new(node_bin);
    cmd.arg(&js_path);
    run_command_with_timeout(&mut cmd, Duration::from_secs(5))
}
