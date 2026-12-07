//! Parse and validate WGSL files with naga.
#![deny(warnings)]

use naga::valid::{Capabilities, ValidationFlags, Validator};
use std::env;
use std::fs;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: naga_validate FILE.wgsl ...");
        return ExitCode::from(2);
    }

    let mut bad = false;
    for path in &args {
        match check(path) {
            Ok(()) => {}
            Err(msg) => {
                eprintln!("{path}: {msg}");
                bad = true;
            }
        }
    }

    if bad {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn check(path: &str) -> Result<(), String> {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let module = naga::front::wgsl::parse_str(&src).map_err(|e| format!("parse: {e}"))?;
    let mut validator = Validator::new(ValidationFlags::all(), Capabilities::default());
    validator
        .validate(&module)
        .map(|_| ())
        .map_err(|e| format!("validate: {e:?}"))
}
