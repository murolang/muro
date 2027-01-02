---
title: The executable
slug: binary
order: 16
summary: The self-contained muro binary, muro.toml, gen for C, Rust, Zig, JavaScript, Go, assembly, OTP, MBI, Family JSON, and Mermaid, init, and muro skills add.
---

# The executable

In brief: `muro` is a self-contained executable. It carries its own Erlang runtime, so a Rust, C, or embedded project can check, emit, and commit modules with no Elixir and no Erlang installed. The checker, the emitters, and `Muro.Gen`, `Muro.Init`, and `Muro.Manifest` are the same code the Mix tasks call. The Mix tasks stay. `mix archive.install hex muro` stays the install for an Elixir project.

## Install

Release assets are one raw binary per target, named `muro-<version>-<os>-<arch>` (with `.exe` on Windows), with a `.sha256` file beside each:

```
muro-0.29.66-macos-aarch64
muro-0.29.66-macos-x86_64
muro-0.29.66-linux-x86_64
muro-0.29.66-linux-aarch64
muro-0.29.66-windows-x86_64.exe
```

The Linux binaries are built against musl, so one file runs on glibc and on Alpine. The asset name does not contain `musl`.

The Windows asset is a single raw `.exe` (not a zip or installer). In PowerShell, download the binary and its checksum, verify the hash, rename it to `muro.exe`, and place its directory on `PATH`:

```powershell
$version = "0.29.66"
$base = "https://github.com/murolang/muro/releases/download/v$version"
$asset = "muro-$version-windows-x86_64.exe"
$dest = Join-Path $env:LOCALAPPDATA "Programs\muro"
New-Item -ItemType Directory -Path $dest -Force | Out-Null

Invoke-WebRequest "$base/$asset" -OutFile (Join-Path $dest $asset)
Invoke-WebRequest "$base/$asset.sha256" -OutFile (Join-Path $dest "$asset.sha256")

$expected = ((Get-Content (Join-Path $dest "$asset.sha256") -Raw).Trim() -split '\s+')[0].ToLowerInvariant()
$actual = (Get-FileHash (Join-Path $dest $asset) -Algorithm SHA256).Hash.ToLowerInvariant()
if ($actual -ne $expected) { throw "SHA-256 mismatch" }

Move-Item -Force (Join-Path $dest $asset) (Join-Path $dest "muro.exe")
Remove-Item (Join-Path $dest "$asset.sha256")
```

Add `$dest` (for example `%LOCALAPPDATA%\Programs\muro`) to your user `PATH`, open a new terminal, and run `muro --version`.

[mise](https://mise.jdx.dev/) installs the asset for the host:

```
mise use -g github:murolang/muro@0.29.66
```

If mise reports `No versions found` or a 404 from `mise-versions.jdx.dev`, its version mirror does not list the release yet. Turn the mirror off and ask GitHub directly:

```
mise settings set use_versions_host false
mise use -g github:murolang/muro@0.29.66
```

`mise install muro` from the mise registry follows once the assets exist. When a merge lands on main, the `Hex and tag` job in CI starts after the Elixir job on that commit succeeds. It publishes that `mix.exs` version to Hex if it is not already there, and pushes the annotated tag `vX.Y.Z` if it is missing. It does not wait for Agda or muro_visor. A push that does not bump the version succeeds without moving an existing tag and without building the binaries. When this commit published the version or created the tag, the Release workflow builds the five files, smokes the Linux binary (in a stripped environment and, when Docker is present, in a container with no Elixir and no Erlang) and the Windows binary on `windows-latest`, and attaches the assets to the GitHub release only after both smokes succeed. A failed smoke publishes no binaries. The Hex package is already on Hex by then, and its dependencies are unchanged. Burrito builds the executable and is not a runtime dependency of the package.

The first publish of a version needs the repository secret `HEX_API_KEY`. Generate a key with `mix hex.user key generate --key-name muro-ci --permission api:write` and add it as `HEX_API_KEY` on murolang/muro. A missing secret fails the publish job with a clear error and does not print the key. `muro_visor` (`ui/`) is not published this way: Hex stages that package, and it still needs 2FA. Pushing a `v*` tag runs the Release workflow stored in that tag and still rebuilds the binaries for it. Running the Release workflow by hand rebuilds the binaries for an existing tag whose tree includes the `windows_x86_64` target (0.28.35 and later); a hand run for an older tag builds the Unix binaries and then fails because that tag has no Windows executable.

```
muro --version
```

prints `Muro v` and the version, the same line as `mix muro --version`.

## Update notice

The executable tells you when a newer release is out. After a command finishes, it asks GitHub for the latest release of `murolang/muro`. When that release is newer than the running executable, it writes three lines to standard error:

```
A new version of muro is available: 0.27.2 -> 0.29.66
Update: mise use -g github:murolang/muro@0.29.66 (or download from https://github.com/murolang/muro/releases/tag/v0.29.66)
Silence this notice: MURO_NO_UPDATE_CHECK=1
```

Standard output and the exit status are never changed, so `muro emit`, `muro check`, and a pipe read the same bytes with or without the notice.

GitHub's `latest` release can be ahead of its files: the Release workflow creates the release, then attaches the binaries after the smoke test. The notice appears only when all of these hold:

- the release is not a draft and not a prerelease;
- its tag is a final SemVer version above the running one (`v0.29.66`, not `v0.29.66-rc.1`);
- the release lists a fully uploaded asset for this OS and CPU, `muro-<version>-<os>-<arch>` (or `muro-<version>-windows-x86_64.exe` on Windows).

Until the binary for your platform is attached, the running version is the newest one you can install, and nothing is printed.

The check is silent when it cannot finish. No network, a DNS failure, a timeout (1 second to connect, 1.5 seconds for the request, 2.5 seconds in all), an HTTP answer other than 200 (a rate limit is a 403), a body that is not JSON, and a cache directory that cannot be written print nothing and do not change the exit status.

The answer is cached for one hour in `$XDG_CACHE_HOME/muro/update-check`, or `~/.cache/muro/update-check` when `XDG_CACHE_HOME` is not set. On Windows, when neither `XDG_CACHE_HOME` nor `HOME` is set, the cache lives in `%LOCALAPPDATA%\muro\update-check` (falling back to `%USERPROFILE%\.cache\muro\update-check`). While the cache is fresh, `muro` makes no request. A failed check is cached for the same hour, so a machine with no network waits at most once an hour. A new release can take up to an hour to show.

Turn the check off with `MURO_NO_UPDATE_CHECK=1`. The same values turn `CI` off. For both, any value except empty, `0`, `false`, `no`, and `off` turns the check off. It runs only in the executable: `mix muro.*` tasks, tests, and a host application that depends on `muro` never check.

## Commands

```
muro check [path.muro ...] [--fuel N] [--json]
muro check --expect-refused NAME [--against PATH] path.muro
muro check --certificate BOOK.muro TARGET.core CERT.muro [--fuel N]
muro run path.muro DEF [ARGS...] [--decimal N] [--fuel N]
muro emit path.muro [--backend elixir|core|c|rust|rattle|zig|asm|otp|js|python|go|lean|haskell|v|bend|cobol|mbi|exunit|pytest|rust-test|csharp-test|fsharp-test|family-json|mermaid|wgsl|verilog] [--validate] [--module NAME] [--node NAME] [--imports] [--prefix TEXT] [--impl MODULE] [--package NAME] [--namespace NAME] [--fuel N] [--runtime-module PATH] [--emit-runtime] [--contracts] [--no-judge] [--out DIR] [--haskell-linear] [--asm-skip-unsupported] [--asm-prefix TEXT] [--checker-only]
muro gen
muro gen --check
muro init [--ci github] [--backend BACKEND] [--cargo-metadata]
muro skills add
muro deps.get
muro mutate path.muro [--only NAME] [--json] [--fuel N] [--max-mutants-per-def N] [--max-survivors N]
muro synth path.muro [--on NAME] [--oracle NAME] [--depth N] [--out out.muro] [--fuel N] [--json]
muro fill path.muro --def NAME [--bound N] [--fuel N]
muro trace SPEC.muro TRACE.ndjson [--protocol NAME] [--complete] [--require-all-actions] [--require-all-branches] [--json] [--fuel N]
muro trace --generate SPEC.muro [--protocol NAME] [--limit N] [--max-steps N] [--fuel N]
muro lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]
muro lower --from beam FILE.beam ... --spec SPEC.exs [--check] [--fuel N] [--max-states N]
muro lower --from beam V1.beam --to V2.beam --spec SPEC.exs [--check]
muro lower --from beam FILE.beam ... --print-muro [--spec SPEC.exs] [--fuel N] [-o OUT.muro]
muro lower --from beam FILE.beam ... -o OUT.muro [--fuel N]
muro words [--json]
muro --version
```

`muro check` with several paths checks those books at the same time, no more at once than the machine has schedulers, and prints each result in the order given. The header is `# ` and the path, as given. A single path, and a check with no path, print the same report as before, with no header: the version and the book's lines on standard output, and a refusal on standard error. Several paths print every report on standard output, including every refusal. The exit code is 1 when any book is refused. `--fuel` is the bound for every file. This executable runs that check and skips Mix startup.

`muro check --expect-refused NAME path.muro` checks one book that must be refused. Repeat the flag for each requirement. The book must parse, every other declaration must check, and each named requirement must fail. Success prints the version and `refused as expected: <path> (<names>)`. It does not print `All terms check`. The exit code is 0. `--against PATH` parses that book and requires each named requirement to be the same formula in both. Comments, whitespace, and line numbers are ignored. Any other outcome exits 1.

Each command takes the same flags as its Mix task and prints the same lines. Where a Mix task raises, the executable prints that message on stderr and exits 1. `muro mutate` exits 1 when survivors exceed `--max-survivors` and exits 2 when the book does not check, as `mix muro.mutate` does. Each classified mutant prints `<id> <operator> <outcome>` on standard error. A run that builds no mutants prints no such line. `muro synth` prints the book on standard output unless `--out` is set, and prints the report on standard error. It exits 0 when that book checks and contains the homomorphism of the synthesized ranking. It exits 1 for a report, including a policy whose environment does not define the homomorphism. It exits 2 when the book does not check, when the book has no `step` and no observations to synthesize against, and when `--on` is not an accepted value, as `mix muro.synth` does. The page is [Synthesis](synth.md).

`muro fill path.muro --def name` writes one definition body by search. The body starts as `?`. A run is kept when the book's closed equations about that name still check. Evidence is kept when the type checks. It is a search. It is not `muro synth`, and it certifies nothing beyond the checker. The page is [Fill](fill.md).

`muro trace SPEC.muro TRACE.ndjson` steps one session or one choreography against a recorded NDJSON trace. `muro trace --generate SPEC.muro` writes traces of that protocol. `--limit` defaults to 16 and `--max-steps` defaults to 32. The page is [Traces](trace.md).

`muro lower --from LANG` lowers supported artifacts into a Muro book through one shared interface (`beam` and `rust`). Both fronts share `--from`, lowered-book output (standard output or `-o`/`--out PATH`), and refusal reporting (exit 1, refusal message on standard error, empty standard output, and `-o` left untouched). Front-specific flags (`--laws` for `rust`; `--spec`, `--to`, `--check`, `--print-muro`, `--fuel`, `--max-states` for `beam`) are refused on the other front with `--<flag> is only valid with --from <front>`. See [BEAM lowering](beam.md) and [Lowering Rust](lower-rust.md).

`muro run path.muro DEF [ARGS...]` checks the book first, then evaluates the named public `run` definition on literal arguments by compiling the emitted Elixir module in-process and prints its value. `--decimal N` formats rational (`Rq`, `Q`) and interval (`Iv`) results to `N` decimal places on the host with exact integer arithmetic, rounding interval bounds outward (lower bound down, upper bound up). The page is [Run](run.md).

`muro words [--json]` prints every reserved and contextual word the parser recognises, generated from `Muro.Words`. Without `--json`, it prints one sorted word per line. With `--json`, it prints one JSON document on standard output (schema `muro.words/v1`) listing each word's grammar contexts, whether the lexer classifies it, and its lexer kind when classified.

The executable never compiles a host application and never starts one. That holds outside a Mix project and inside one. A suite that calls an `impl:` keeps using `mix muro.*`, because that suite needs the host compiled. The executable does not load a Mix project, so a lone `:muro` key in `mix.exs` is not a manifest for it. Write `muro.exs` or `muro.toml`. `muro init` in a directory with `mix.exs` writes `muro.exs`.

`muro deps.get` fetches Hex packages over HTTPS. The executable ships `:public_key`, `:ssl`, `:inets`, `:crypto`, and `:asn1` loaded and not started. The fetcher starts them. Mix records the code path before the boot script loads those applications, so the fetcher loads the copies beside `:muro` in the release. They are not extra applications of `:muro`, and they are not dependencies of the Hex package.

## Assembly

`muro emit path.muro --backend asm` writes `<name>.s` next to the book. `--asm-skip-unsupported` emits each run that fits the Cortex-M fragment and skips the rest. An emitted run or session that calls a skipped run refuses the book, and nothing is written. `--asm-prefix TEXT` prepends TEXT to every symbol that file defines, joined as written, so `ws_` yields `ws_has`. The file defines every symbol it mentions. `Reset_Handler` and the vector table stay in the host file. The page is [Cortex-M](cortex-m.md).

## C

`muro emit path.muro --backend c` writes `<name>.h` and `<name>.c` next to the book. `<name>` is the book stem. `--prefix TEXT` prepends TEXT to every run, to that book's session entry points, to each data struct, and to that struct's tag enum. TEXT includes the separator (`admit_`). Without it those names stay as they are. `muro__nat`, `muro__slot`, `struct muro__unit`, the session status, direction, and payload enums, `muro__slice`, `muro__str`, an `Opt` typedef, and the atom enum stay unprefixed. The page [C](c.md) lists every name the prefix does and does not cover. The executable does not load the host Mix project, so those two files are the whole output. Nothing in that output mentions `elixir_make`.

`mix muro.emit path.muro --backend c` writes the same `.h` and `.c`. When the working directory is the loaded Mix project, it also writes the NIF through `elixir_make`. The C bytes are the same in both cases. A project that wants the NIF adds `{:elixir_make, "~> 0.10", runtime: false}` and runs the Mix task. See [Elixir](elixir.md#nifs-via-elixir_make).

`muro gen` with `kind: :c` writes the `.c` target and the `.h` beside it. The source includes that header by the target stem (`src/rounding.c` from `muro/half.muro` includes `rounding.h`). It does not build a NIF.

## Go

`muro emit path.muro --backend go` writes `<stem>.go` next to the book and prints that path. `--package NAME` sets the package clause. Absent, the package is the book stem. The file is the session machines, the choreography monitors, the keyed-family dispatchers, the run functions, streams, and data declarations. A jump may enter another session or its dual. A `case` on a run of one argument calls that run. A book of `data` alone is the sealed types. A `repr` is written as `Decode<T>` and `Encode<T>` in that file. `muro gen` with `kind: :go` writes that same file. The entry omits `module`. The target ends with `.go`. The page is [Go](go.md).

## Python

`muro emit path.muro --backend python` writes one module and a `.pyi` stub beside the book and prints both paths. The file name is the stem folded the way pytest imports it. `word-kind.muro` is `word_kind.py`. A hard keyword, or a folded name that is a standard-library module, is `<name>_muro`, so `string.muro` is `string_muro.py` and `class.muro` is `class_muro.py`. `MURO_IMPL_<STEM>` overrides the pytest import and stays the book stem. Each `run` is a function. The values are the pytest literals. A `repr` writes `decode_<type>` and `encode_<type>`. `muro gen` with `kind: :python` writes a `.py` target and a `.pyi` stub beside it. The entry omits `module`. The page is [Python](python.md).

## Pytest

`muro emit path.muro --backend pytest` prints one pytest module on standard output and writes no file. The module holds the book's closed equations. When the book has a session, a choreography, or a keyed family, the same module also holds the order checker and one order test per protocol. The checker imports only the standard library. A step out of order is a returned value. `--checker-only` prints that checker alone and writes no file. A book with no such protocol is refused, and a graph the checker cannot prepare is refused. The equation module is not printed. A case on a run, a repr payload, `may revert`, a `for every key` step, and a family contract leave the equation tests in place and print `pytest: order checks not emitted:` on standard error. `muro gen` with `kind: :pytest` writes a `.py` target. The entry omits `module`. `checker` on that entry writes the order checker to a second `.py` file, which imports only the standard library, and the test file imports it. `muro gen --check` compares both files. Without `checker`, the checker stays in the test file. The header comment and the target rules are unchanged. The page is [Pytest](pytest.md).

`muro emit path.muro --backend lean` writes `<stem>.lean` next to the book and prints that path. `--namespace NAME` sets the Lean namespace. Absent, it is the book stem in UpperCamel. The file needs Lean 4 core only: data types, total run functions, a session as a state machine, a choreography as a monitor, a keyed family as a dispatcher, and each closed evidence equation as a `theorem … := rfl`. That `rfl` is Lean's kernel on the emitted file, not a proof that Muro emit is correct. A step returns `Except`. A stream is refused. The page is [Lean](lean.md).

`muro emit path.muro --backend haskell` writes `<stem>.hs` next to the book and prints that path. The module is the stem in UpperCamel. The file needs only `base`: strict data, strict runs, `Nat` as `Natural`, and a guarded stream as a lazy tail. A session in the supported fragment is a phantom channel the host drives. `--haskell-linear` emits a `%1` arrow for a binder graded linear. Affine and graded binders stay ordinary arrows. The muro checker remains the enforcement. A choreography, a keyed family, a temporal formula, a conformance, a meeting, an F32 or machine run, and a session outside that fragment are refused. This backend is not a manifest kind. The page is [Haskell](haskell.md).

`muro emit path.muro --backend bend` writes `<stem>.bend` next to the book and prints that path. The file is one Bend 2 module: data as Data types, runs as total defs, `Nat` as `Nat`, and `U32` as `U32`. A closed Nat above 4294967295 is refused. A binder used twice on one path is marked `+` when its type is Data. `bend --check-only` accepting the file is Bend's checker, not a proof that Muro emit is correct. A stream, a session, a choreography, a keyed family, a temporal formula, a conformance, a meeting, `U8`, `U64`, `I64`, `F32`, and bytes are refused. This backend is not a manifest kind. The page is [Bend](bend.md).

`muro emit path.muro --backend rattle` writes `<stem>.rt` next to the book and prints that path. `--runtime-module PATH` and `--emit-runtime` share the runtime across books (`<seg>.rt`). `--contracts` adds `#[total]` and AnTT `requires` / `ensures` blocks when proved evidence passes witness and interval checks. `--out DIR` scaffolds a Bazel (`BUILD.bazel`) and AnTT (`specs/Lib.antt`, `proofs/Lib.antt`, `proofs/Invariants.antt`) crate around `src/lib.rt`. `muro gen` with `kind: :rattle` (`backend = "rattle"`) and `kind: :rattle_runtime` (`backend = "rattle-runtime"`) writes `.rt` targets. The page is [Rattle](rattle.md).

`muro emit path.muro --backend wgsl` prints the U32 and U8 compute kernels, the F32 element kernels, and the Rust session image. With `--out DIR` it writes `DIR/kernels` and a wgpu crate and prints those paths. A run outside that fragment is a comment that names the definition. It is not approximated. The page is [GPU](gpu.md).

## muro.toml

`muro.exs` stays the Mix manifest. A project without `mix.exs` uses `muro.toml` at its root. A `Cargo.toml` may carry the same table as `[package.metadata.muro]` instead of a separate file. Loading more than one of `muro.exs`, a `:muro` key, `muro.toml`, and `[package.metadata.muro]` is an error, and the message names each of them:

```
muro.toml and [package.metadata.muro] in Cargo.toml both define a manifest
```

Three or more end with `all define a manifest`.

```toml
muro = "0.29.66"
fuel = 2000          # optional
backend = "rust"     # optional default for [[modules]]

[[modules]]
book = "muro/rounding.muro"
target = "src/rounding.rs"

[muro_deps.rounding]
git = "https://example.com/rounding.git"
tag = "v1"
```

`muro` is required. `fuel` is an optional positive integer. The default is the fuel `muro check` uses. `backend` is optional. It is `elixir`, `core`, `c`, `rust`, `rust-runtime`, `rattle`, `rattle-runtime`, `zig`, `asm`, `otp`, `js`, `python`, `go`, `v`, `cobol`, `mbi`, `exunit`, `pytest`, `rust-test`, `csharp-test`, `fsharp-test`, `family-json`, or `mermaid`, and it is the kind of every `[[modules]]` entry that omits `backend`. An entry that omits `backend` when the file omits it too is `modules entry N: missing backend`, and the message names the line.

`book` and `target` are required. Paths are relative to the project root. A book or a target outside the project is refused, a missing book is refused, and a duplicate target is refused. The errors name the entry index, as they do for `muro.exs`.

`module` is an alias string (`"MyApp.Billing.Rounding"`). It is required for `elixir` and `exunit`. A `c`, `rust`, `rust-runtime`, `zig`, `asm`, `otp`, `js`, `python`, `go`, `mbi`, `pytest`, `rust-test`, `csharp-test`, `fsharp-test`, `family-json`, or `mermaid` entry omits it. The `c` target ends with `.c`, and the header is written beside it with the same stem (`src/rounding.c` also reserves `src/rounding.h`). A `js` target ends with `.mjs`, and the declaration files are written beside it (`src/rounding.mjs` also reserves `src/rounding.d.ts` and `src/rounding.d.mts`). A `go` target ends with `.go`. A `family-json` target ends with `.json`. A `mermaid` target ends with `.mmd`. `--package` is a flag of `muro emit`, not a manifest key. The package clause is the book stem unless that command sets it. That path is checked as a target before generation, including when it is already a directory. The error names the entry index. The `rust` and `rust-runtime` targets end with `.rs`. A `rust` entry may set `runtime` to a Rust path such as `"crate::muro_rt"`; that book is `use PATH::*;` in place of its own copy of the runtime. A `rust-runtime` entry writes the shared module (`Muro.Emit.Rust.runtime_source/0`). The types, helpers, and fields in that module are `pub`, so a path such as `other_crate::muro_rt` is visible outside that crate. `rust-runtime` is a manifest kind for `muro gen`, not a `--backend` of `muro emit`. The `zig` target ends with `.zig`. The `asm` target ends with `.s`. An `otp` target ends with `.ex`. An `mbi` target ends with `.mbi`. The `pytest` target ends with `.py`. A `python` target ends with `.py`. The kind tells them apart. `impl` on that entry is a Python module name (`"host.rounding"`). `checker` is a path ending in `.py`. That file is the order checker, which imports only the standard library, and the test file imports it. `muro gen --check` compares both files. Omitted, the checker stays in the test file. A `rust-test` target ends with `.rs`, and `impl` on that entry is a Rust path (`"crate::rounding"`). A `csharp-test` target ends with `.cs`; `impl` on that entry is a C# type name (`"Host.Rounding"`), optional `namespace` is a C# namespace name (`"Acme.Billing"`), and `module` is refused. An `fsharp-test` target ends with `.fs`; `impl` on that entry is an F# module name (`"Host.Rounding"`), optional `namespace` is an F# namespace name (`"Acme.Billing"`), and `module` is refused. `imports` is a boolean and is valid on `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test`. A wrong suffix is `modules entry N: target for kind :rust must end with .rs`.

`muro_deps` is the same set of packages as `muro_deps:` in `muro.exs`. Each name is a table:

```toml
[muro_deps.shared_wire]
git = "https://github.com/acme/shared-wire"
tag = "v1.2.0"
root = "priv/muro"

[muro_deps.pricing]
hex = "pricing_rules"
requirement = "~> 2.0"
```

`git` takes optional `tag`, `ref`, and `root`. `hex` requires `requirement`. The rules in [Packages](packages.md) apply, including the refusal when `tag` and `ref` are both set.

`modules = []` is a valid empty list. `modules` entries are `[[modules]]` tables. An array of strings is not a module list.

A `[[refused]]` entry names a book that must be refused. `book` is required. `breaks` is a requirement name, or a non-empty list of them (`breaks = "restore-first"` or `breaks = ["restore-first", "keep-after"]`). `against` is optional. The same table may be `[package.metadata.muro]` with `[[package.metadata.muro.refused]]`. `muro gen` and `muro gen --check` succeed on the entry when the book parses, every declaration other than the named requirements checks, and each named requirement fails. The line is `refused as expected: <book> (<names>)`. Nothing is written for the entry. `against` requires each named formula to be the same in both books after parsing. The page is [Committed modules](gen.md).

```toml
[[refused]]
book = "refused/merge_first.muro"
breaks = "restore-first"
against = "build.muro"
```

## TOML subset

The reader accepts tables, arrays of tables, basic strings, integers, booleans, empty arrays, arrays of basic strings, and `#` comments, including a comment after a value. Table headers may contain dots: `[muro_deps.name]`, `[[package.metadata.muro.modules]]`.

A construct outside that subset is refused. The message names the file and the line. The reader does not guess. Dotted keys in an assignment (`a.b = 1`), inline tables, literal strings, multiline strings, floats, datetimes, and arrays that are not empty and not arrays of basic strings are refused.

In a `Cargo.toml`, tables other than `[package.metadata.muro]` and its children are skipped. A header there may quote a key with a basic or literal string, including `[target.'cfg(unix)'.dependencies]` and `[target."x86_64-pc-windows-msvc".dependencies]`. The quote form follows the header being opened, so that target table is skipped when it comes immediately after `[package.metadata.muro]`. Skipping follows strings, multi-line strings, arrays, and inline tables, so a `[` inside any of those is not a table. The muro table is read with the same subset: a literal string, a quoted header key of that form, and every other construct the subset does not include are refused there. A `Cargo.toml` with no `[package.metadata.muro]` is not a manifest.

## gen

`muro gen` and `mix muro.gen` write `elixir`, `exunit`, `pytest`, `rust-test`, `csharp-test`, `fsharp-test`, `c`, `rust`, `zig`, `asm`, `otp`, `js`, `go`, `mbi`, `family-json`, and `mermaid` targets. In `muro.exs` the native entries, an otp entry, an mbi entry, a Go entry, a pytest entry, a Rust test entry, a C# test entry, an F# test entry, a family JSON entry, and a Mermaid entry may omit the module:

```
{"muro/rounding.muro", "src/rounding.rs", [kind: :rust]}
{"muro/rounding.muro", "src/rounding.zig", [kind: :zig]}
{"muro/rounding.muro", "src/rounding.c", [kind: :c]}
{"muro/rounding.muro", "src/rounding.s", [kind: :asm]}
{"muro/ping.muro", "lib/ping_otp.ex", [kind: :otp]}
{"muro/rounding.muro", "src/rounding.mjs", [kind: :js]}
{"muro/ping.muro", "src/ping.go", [kind: :go]}
{"muro/one.muro", "src/one.mbi", [kind: :mbi]}
{"muro/rollout.muro", "doc/rollout.json", [kind: :family_json]}
{"muro/rollout.muro", "doc/rollout.mmd", [kind: :mermaid]}
{"muro/rounding.muro", "test/rounding_test.py", [kind: :pytest]}
{"muro/rounding.muro", "test/rounding_test.rs", [kind: :rust_test]}
{"muro/rounding.muro", "test/rounding_test.cs", [kind: :csharp_test]}
{"muro/rounding.muro", "test/rounding_test.fs", [kind: :fsharp_test]}
```

A missing `kind:` in `muro.exs` is still `:elixir`.

The header is the same two lines and the same hashes as an Elixir target, except an `:mbi` image, which is written without a gen header: `muro gen --check` compares the image bytes. The second provenance line keeps the historical text `Do not edit; change the .muro file and run mix muro.gen.` even in `muro.toml` projects so headers stay uniform and compatible across backends; run `muro gen` when using the standalone binary. A family JSON file is valid JSON. Provenance is a top-level `generated_by` object, and the body hash is the sha256 of the outline before that object is inserted. A Mermaid file uses `%% ` for those two lines, and the body after that header is the diagram. A C source includes the header written beside the target, so `src/rounding.c` from book `muro/half.muro` includes `rounding.h`. A JavaScript entry writes the `.d.ts` and the `.d.mts` beside the `.mjs`. Both carry the same declarations. `muro gen --check` checks each file the same way. The comment mark is `# ` for pytest, `// ` for C, Rust, Zig, JavaScript, Go, a Rust test file, a C# test file, and an F# test file, including the `.h`, the `.d.ts`, and the `.d.mts`, `%% ` for a Mermaid file, `@ ` for Cortex-M assembly, and `*> ` for COBOL. Formatting is left alone for `:c`, `:rust`, `:zig`, `:asm`, `:js`, `:go`, `:cobol`, `:pytest`, `:rust_test`, `:csharp_test`, `:fsharp_test`, `:family_json`, `:mermaid`, and `:mbi`, so the body hash is the sha256 of the emitter's text. An `:otp` target is a `.ex` file and is formatted the same way as an Elixir target. A `.formatter.exs` with `import_deps` or `plugins` is read without `mix.exs`: dependencies from `deps/`, plugins from `_build/<env>/lib`, the same files `mix muro.gen` reads. See [Committed modules](gen.md). `muro gen --check` reports a missing, stale, hand-edited, or differing target, or a header that names another version, with the same messages it uses for Elixir. The `.h` beside a C target is checked the same way. See [Committed modules](gen.md).

## init

`muro init` looks at the working directory, in this order, and writes one manifest. The manifest pins `muro` to the running version and has one commented example entry for the detected backend.

| Found | Writes | Default backend |
| --- | --- | --- |
| `mix.exs` | `muro.exs` and `priv/muro/` | elixir |
| `Cargo.toml` | `muro.toml` and `muro/` | rust |
| `CMakeLists.txt`, `meson.build`, or a `Makefile`, and neither `mix.exs` nor `Cargo.toml` | `muro.toml` and `muro/` | c |
| none of these | `muro.toml` with `modules = []`, and `muro/` | none |

`--backend asm` overrides the detected backend and stores it as the manifest's top-level `backend`, so `muro skills add` and later commands use `asm`. On `muro.exs` the key is `backend: :asm`. On `muro.toml` and `[package.metadata.muro]` it is `backend = "asm"`. `--backend elixir` stores that key too. Without `--backend`, a Mix project still omits it. The flag does not change which file is written. There is no detection of embedded projects. `--backend` accepts `elixir`, `core`, `c`, `rust`, `rattle`, `zig`, `asm`, `otp`, `js`, `python`, `go`, `v`, `cobol`, `mbi`, `exunit`, `pytest`, `rust-test`, `csharp-test`, or `fsharp-test`.

`--cargo-metadata` on a directory with `Cargo.toml` appends `[package.metadata.muro]` and writes `muro/`. It does not write `muro.toml`. Without a `Cargo.toml` it exits 1 and writes nothing.

`muro init` never overwrites and never writes a second manifest. Before it writes, it looks for `muro.exs`, `muro.toml`, and `[package.metadata.muro]` in `Cargo.toml`. When any of those is already a manifest, every file stays as it is. The command prints a unified diff of that manifest in its own format, against what init would write in that same format, and exits 0. `muro init` followed by `muro init --cargo-metadata` does not append a Cargo table beside `muro.toml`. A Mix directory that already has `muro.toml` does not gain `muro.exs`.

`mix muro.init` still refuses to overwrite `muro.exs` or a `:muro` key. It prints a note. The note says generated files are not edited by hand, and it points at `muro skills add`.

It does not write `AGENTS.md` or the skill files.

`--ci github` writes `.github/workflows/muro.yml` only when that file is absent. On the executable, the job installs `muro-<version>-linux-x86_64` at the pinned version and runs `muro gen --check`. On `mix muro.init --ci github`, the job installs the archive and runs `mix muro.gen --check`, as [Committed modules](gen.md) describes. An existing workflow file is left in place. When the manifest is new and the workflow file exists, init exits 1 and names `.github/workflows/muro.yml`. When the manifest already exists, init prints the diff and does not add a workflow.

## skills add

```
muro skills add
```

writes the agent index into `AGENTS.md`, and into `CLAUDE.md` when that file already exists, and writes the agent skills under `.agents/skills/`. It creates `AGENTS.md` when `AGENTS.md` is missing. It never creates `CLAUDE.md`. It does not write `.cursor/skills` or `.claude/skills`. Those trees are left to the editor. Copy or symlink the `muro-*` skill folders there if the editor only loads them from that path.

The index block is delimited by `<!-- muro:begin -->` and `<!-- muro:end -->`. A marker counts only as a whole line. A trailing carriage return is allowed, so a CRLF file is recognised. A mention of either marker inside a sentence is not a marker. A rerun replaces the lines between the markers and nothing else, keeps the file's line endings, overwrites the skill files with the same bytes, and the files are byte-identical. A file with no markers gets the block appended, in those same line endings. A file with unbalanced markers is refused with `<file>:<line>: unbalanced muro marker`, and neither the agent files nor the skills are written.

The wording comes from marked sections of the manual at build time, so the executable carries it. [For agents](for-agents.md), [Committed modules](gen.md), and [Synthesis](synth.md) are part of the Hex package, so compiling the package, or an archive built from it, reads the same source. The index is filled from the project: the running version, the commands (including `muro synth`, `muro fill`, `muro mutate`, `muro deps.get`, and `muro check --fuel`), and the nearest bundled example. The skills themselves are self-contained. They link to https://muro-lang.dev/docs rather than to `manual/` paths that a user project does not have. Three small example books (`half_ok.muro`, `nats.muro`, `meet.muro`) are written under `.agents/skills/muro-book/examples/`.

The index is under 8 KiB. It states the two jobs and the wall, lists every emit backend (`elixir`, `c`, `rust`, `zig`, `asm`, `otp`, `js`, `go`, `mbi`, `exunit`, `pytest`, `rust-test`, `csharp-test`, `fsharp-test`, `family-json`, `mermaid`), points at the six skills (`muro-book`, `muro-check`, `muro-emit`, `muro-gen`, `muro-synth`, `muro-contracts`), and records that the synthesized PredProg is itself the certified term, not the Finder's ranking. Skill bodies are distilled from the manual; they do not dump the emit or limits pages.
