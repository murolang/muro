// Driver for the Rust image of examples/tsort.muro.
// The test appends this file to that image and builds the crate with cargo.
// Zero arguments, "-", or "--" read standard input. The name in a diagnostic is "-".
// "--help" alone prints a usage line and exits 0. One other argument is a file.
// A further argument is an extra operand.
// A directory operand is a read error. A failed write to standard output is a write error.
// A closed pipe is signal 13 and prints nothing. A NUL ends a token. Bytes after it, up to
// the next separator, are dropped.

use std::ffi::{OsStr, OsString};
use std::io::{Read, Write};
use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    // The runtime ignores SIGPIPE after constructors and before main. A closed
    // pipe would then return EPIPE, and this driver would print a write error.
    // GNU tsort keeps the default and is killed, with nothing on standard error.
    restore_sigpipe();
    let mut args = std::env::args_os();
    let argv0 = args.next().unwrap_or_else(|| OsString::from("tsort"));
    let prog = program_name(&argv0);
    let invoked = argv0.to_string_lossy();
    let mut rest: Vec<OsString> = args.collect();
    if let [help] = rest.as_slice() {
        if help == "--help" {
            let line = format!("Usage: {prog} [FILE]\n");
            return finish_stdout(&prog, write_fd(1, line.as_bytes()));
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
    let mut file = match std::fs::File::open(path) {
        Ok(file) => file,
        Err(err) => {
            if err.kind() == std::io::ErrorKind::IsADirectory {
                eprintln!("{prog}: {shown}: read error: Is a directory");
                return ExitCode::from(1);
            }
            let why = match err.kind() {
                std::io::ErrorKind::NotFound => "No such file or directory",
                std::io::ErrorKind::PermissionDenied => "Permission denied",
                _ => "cannot open",
            };
            eprintln!("{prog}: {shown}: {why}");
            return ExitCode::from(1);
        }
    };
    let mut bytes = Vec::new();
    if let Err(err) = file.read_to_end(&mut bytes) {
        let why = if err.kind() == std::io::ErrorKind::IsADirectory {
            "Is a directory".to_string()
        } else {
            io_text(&err)
        };
        eprintln!("{prog}: {shown}: read error: {why}");
        return ExitCode::from(1);
    }
    run_bytes(prog, &shown, &bytes)
}

fn run_bytes(prog: &str, file: &str, bytes: &[u8]) -> ExitCode {
    let prepared = prepare_input(bytes);
    let ans = tsort(bytes_to_list(&prepared));
    match &*ans.0 {
        muro__node_Answer::sorted(rows) => {
            finish_stdout(prog, write_rows(&token_rows(rows)))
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

fn finish_stdout(prog: &str, result: std::io::Result<()>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("{prog}: write error: {}", io_text(&err));
            ExitCode::from(1)
        }
    }
}

// GNU error() prints strerror. Rust's display may append " (os error N)".
fn io_text(err: &std::io::Error) -> String {
    let text = err.to_string();
    match text.rfind(" (os error ") {
        Some(at) if text.ends_with(')') => text[..at].to_string(),
        _ => text,
    }
}

fn write_rows(rows: &[Vec<u8>]) -> std::io::Result<()> {
    for row in rows {
        write_fd(1, row)?;
        write_fd(1, b"\n")?;
    }
    Ok(())
}

// Rust opens /dev/null onto a closed standard output before main, and
// std::io::stdout then reports success. F_GETFD is 1. A constructor records
// a closed descriptor so a later write still reports the GNU write error.
// A redirect onto /dev/null is already open here, and is not an error.
static STDOUT_AT_INIT: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

extern "C" fn note_stdout() {
    STDOUT_AT_INIT.store(unsafe { fcntl(1, 1) }, std::sync::atomic::Ordering::Relaxed);
}

#[used]
#[cfg_attr(target_vendor = "apple", link_section = "__DATA,__mod_init_func")]
#[cfg_attr(not(target_vendor = "apple"), link_section = ".init_array")]
static NOTE_STDOUT: extern "C" fn() = note_stdout;

fn write_fd(fd: i32, mut buf: &[u8]) -> std::io::Result<()> {
    if fd == 1 && STDOUT_AT_INIT.load(std::sync::atomic::Ordering::Relaxed) < 0 {
        let _ = unsafe { fcntl(-1, 1) };
        return Err(std::io::Error::last_os_error());
    }
    while !buf.is_empty() {
        let n = unsafe { c_write(fd, buf.as_ptr().cast(), buf.len()) };
        if n < 0 {
            let err = std::io::Error::last_os_error();
            if err.kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return Err(err);
        }
        if n == 0 {
            return Err(std::io::Error::from(std::io::ErrorKind::WriteZero));
        }
        buf = &buf[n as usize..];
    }
    Ok(())
}

// SIGPIPE is 13 on Linux and macOS. SIG_DFL is the null handler. In main, not
// the constructor: the runtime installs its ignore after .init_array runs.
const SIGPIPE: i32 = 13;
const SIG_DFL: usize = 0;

fn restore_sigpipe() {
    unsafe {
        signal(SIGPIPE, SIG_DFL);
    }
}

extern "C" {
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    #[link_name = "write"]
    #[allow(suspicious_runtime_symbol_definitions)]
    fn c_write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
    fn signal(sig: i32, handler: usize) -> usize;
}

fn is_sep(b: u8) -> bool {
    b == b' ' || b == 9 || b == 10
}

// GNU tsort stores a token in a C string, so the first NUL ends it.
// Bytes from that NUL through the next space, tab, or newline are dropped.
// A token with no byte before the NUL is empty in GNU tsort. This pass
// omits that token. The book still reads a NUL as an octet of a token.
fn prepare_input(bytes: &[u8]) -> std::borrow::Cow<'_, [u8]> {
    if !bytes.contains(&0) {
        return std::borrow::Cow::Borrowed(bytes);
    }
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == 0 {
            i += 1;
            while i < bytes.len() && !is_sep(bytes[i]) {
                i += 1;
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    std::borrow::Cow::Owned(out)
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
