// Driver for the Rust image of examples/tsort.muro.
// The test appends this file to that image and builds the crate with cargo.
// Zero arguments, "-", or "--" read standard input. The name in a diagnostic is "-".
// "--help" alone prints a usage line and exits 0. One other argument is a file.
// A further argument is an extra operand.

use std::ffi::{OsStr, OsString};
use std::io::{Read, Write};
use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args_os();
    let argv0 = args.next().unwrap_or_else(|| OsString::from("tsort"));
    let prog = program_name(&argv0);
    let invoked = argv0.to_string_lossy();
    let mut rest: Vec<OsString> = args.collect();
    if let [help] = rest.as_slice() {
        if help == "--help" {
            println!("Usage: {prog} [FILE]");
            return ExitCode::SUCCESS;
        }
    }
    if rest.first().is_some_and(|s| s == "--") {
        rest.remove(0);
    }
    match rest.as_slice() {
        [] => run_bytes(&prog, "-", &read_stdin(&prog)),
        [one] if one == "-" => run_bytes(&prog, "-", &read_stdin(&prog)),
        [one] => run_file(&prog, one),
        [_, extra, ..] => {
            eprintln!(
                "{prog}: extra operand '{}'\nTry '{invoked} --help' for more information.",
                extra.to_string_lossy()
            );
            ExitCode::from(1)
        }
    }
}

fn program_name(argv0: &OsStr) -> String {
    Path::new(argv0)
        .file_name()
        .unwrap_or(argv0)
        .to_string_lossy()
        .into_owned()
}

fn read_stdin(prog: &str) -> Vec<u8> {
    let mut buf = Vec::new();
    if let Err(err) = std::io::stdin().read_to_end(&mut buf) {
        eprintln!("{prog}: {err}");
        std::process::exit(1);
    }
    buf
}

fn run_file(prog: &str, path: &OsStr) -> ExitCode {
    let shown = path.to_string_lossy();
    match std::fs::read(path) {
        Ok(bytes) => run_bytes(prog, &shown, &bytes),
        Err(err) => {
            let why = match err.kind() {
                std::io::ErrorKind::NotFound => "No such file or directory",
                std::io::ErrorKind::PermissionDenied => "Permission denied",
                _ => "cannot open",
            };
            eprintln!("{prog}: {shown}: {why}");
            ExitCode::from(1)
        }
    }
}

fn run_bytes(prog: &str, file: &str, bytes: &[u8]) -> ExitCode {
    let ans = tsort(bytes_to_list(bytes));
    match &*ans.0 {
        muro__node_Answer::sorted(rows) => {
            write_rows(&mut std::io::stdout().lock(), &token_rows(rows));
            ExitCode::SUCCESS
        }
        muro__node_Answer::looped(rows) => {
            let rows = token_rows(rows);
            let mut err = std::io::stderr().lock();
            let _ = write!(err, "{prog}: {file}: input contains a loop:\n");
            for row in &rows {
                let _ = write!(err, "{prog}: ");
                let _ = err.write_all(row);
                let _ = err.write_all(b"\n");
            }
            ExitCode::from(1)
        }
        muro__node_Answer::badOdd => {
            eprintln!("{prog}: {file}: input contains an odd number of tokens");
            ExitCode::from(1)
        }
    }
}

fn write_rows(out: &mut impl Write, rows: &[Vec<u8>]) {
    for row in rows {
        let _ = out.write_all(row);
        let _ = out.write_all(b"\n");
    }
}

fn bytes_to_list(bytes: &[u8]) -> List {
    let mut acc = nil();
    for &byte in bytes.iter().rev() {
        acc = cons(muro__erase(muro__from_u64(byte as u64)), acc);
    }
    acc
}

fn token_rows(rows: &List) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut cur = rows.clone();
    loop {
        let next = match &*cur.0 {
            muro__node_List::nil => None,
            muro__node_List::cons(head, tail) => {
                let row: List = muro__reveal(head.clone());
                out.push(nat_bytes(&row));
                Some(tail.clone())
            }
        };
        match next {
            None => break,
            Some(tail) => cur = tail,
        }
    }
    out
}

fn nat_bytes(row: &List) -> Vec<u8> {
    let mut out = Vec::new();
    let mut cur = row.clone();
    loop {
        let next = match &*cur.0 {
            muro__node_List::nil => None,
            muro__node_List::cons(head, tail) => {
                let n = muro__to_u64(&muro__reveal::<muro__Nat>(head.clone()));
                out.push(n as u8);
                Some(tail.clone())
            }
        };
        match next {
            None => break,
            Some(tail) => cur = tail,
        }
    }
    out
}
