---
title: Committed modules
slug: gen
order: 15
summary: A manifest names each book, module, and target. mix muro.gen writes the module. mix muro.gen --check fails when the file and the book disagree.
---

# Committed modules

In brief: a project commits the Elixir a book emits. `muro.exs` names the module and the path. `mix muro.gen` type-checks each book once, formats an Elixir, ExUnit, or OTP target, adds the header except on an `:mbi` image, writes a family JSON file with `generated_by`, writes a Mermaid file with `%% ` comments, and writes every target of that book from that copy. `mix muro.gen --check` writes nothing and fails when a committed file is not what that copy emits. The running Muro version must equal `muro:`.

`mix muro.emit` prints a module. It does not choose a path under `lib/`, format with the project's `.formatter.exs`, or record which book the file came from. This page is that step.

A `repr` is part of the committed module. `decode_<type>/1`, `decode_<type>/2`, and `encode_<type>/2` sit next to the run functions. Decode returns `{:ok, value, table}`. Encode takes that table. Change the repr and `mix muro.gen --check` fails, because the book hash changed. See [Host representations](repr.md).

An Elixir module of a book that uses `U8`, `U32`, `U64`, or `I64` calls `Muro.Word` when the host runs it. The project that compiles the module depends on muro. The archive that wrote the file does not. See [Machine numbers](machine.md).

## Manifest

`muro.exs` at the project root is a keyword list. `Code.eval_file/1` evaluates that file and nothing else. A Mix project may instead put the same keyword list under the `:muro` key in `mix.exs`. If both exist, loading stops and names both.

```
[
  muro: "0.20.17",
  fuel: 2000,
  modules: [
    {"priv/muro/rounding.muro", MyApp.Billing.Rounding, "lib/my_app/billing/rounding.ex"},
    {"priv/muro/rounding.muro", MyApp.Billing.RoundingTest, "test/rounding_test.exs",
     [kind: :exunit, impl: MyApp.Billing.Rounding]}
  ]
]
```

`muro:` is required. It is the version string the books are checked with. `fuel:` is optional. The default is the fuel `mix muro.check` uses (`Muro.Check.default_fuel/0`, 2000). `modules:` is required. It may be empty. Each entry is `{book_path, module, target_path}` or `{book_path, module, target_path, opts}`. A 3-tuple emits Elixir (runs, `repr` codecs, and order checks in one module). `opts` is a keyword list: `kind: :elixir` (the default), `kind: :core`, `kind: :exunit`, `kind: :pytest`, `kind: :rust_test`, `kind: :csharp_test`, `kind: :fsharp_test`, `kind: :c`, `kind: :rust`, `kind: :rust_runtime`, `kind: :rattle`, `kind: :rattle_runtime`, `kind: :zig`, `kind: :asm`, `kind: :js`, `kind: :python`, `kind: :go`, `kind: :v`, `kind: :cobol`, `kind: :otp`, `kind: :mbi`, `kind: :family_json`, or `kind: :mermaid`. For `:core`, the target ends with `.core`, `module` may be omitted (or set to an atom or non-empty string overriding the Core Erlang module name), and an optional `validate: true` (`validate = true` in `muro.toml`) emits and verifies the sidecar certificate `<target>.cert.muro` beside `<target>` (checked by `muro gen --check` even under `--skip-check`). `validate:` on any other kind is an error. For `:exunit`, an optional `impl:` alias is the implementation the suite calls by default. For `:pytest`, `impl:` is a Python module name. `checker:` is a relative path ending in `.py`. That file is the order checker, which imports only the standard library, and the test file imports it. Omitted, the checker stays in the test file. For `:rust_test`, `impl:` is a Rust path. For `:csharp_test`, `impl:` is a C# type name and an optional `namespace:` is a C# namespace name (emitting `namespace NAME;`). For `:fsharp_test`, `impl:` is an F# module name and an optional `namespace:` is an F# namespace name (emitting `module NAME.<stem>Tests`). `namespace:` on any other kind is an error, and setting `module` on a `:csharp_test` or `:fsharp_test` entry is an error. Each of those five takes an optional `imports:` boolean. `imports: true` also collects the closed equations of the files that book imports directly. The default is `false`. `imports:` on an `:elixir` entry is an error, and a non-boolean is an error. `c_prefix:` is only valid for `kind: :c`. It is a C identifier and it includes the separator (`admit_`). It is prepended to every run, to that book's session entry points, to each data struct, and to that struct's tag enum. Omitted, those names stay the source spellings. The prelude structs, the session ABI, `muro__slice`, `muro__str`, an `Opt` typedef, and the atom enum stay unprefixed. [C](c.md) lists the rest. An empty string, a string that is not an identifier, and `c_prefix:` on another kind are errors. In `muro.toml` the same text is `c_prefix` on a module whose backend is `c`. Unknown options, an unknown kind, `impl:` on an Elixir entry, and an `impl` that is not an alias are errors, and the message names the entry index. `impl:` and `imports:` on a `:fsm` entry are the same error: both are only valid for `kind: :exunit`, `kind: :pytest`, `kind: :rust_test`, `kind: :csharp_test`, or `kind: :fsharp_test`. The page for the suite is [Closed equations as tests](exunit.md). The page for the pytest module is [Pytest](pytest.md). The page for the Python module is [Python](python.md). The page for the Rust test file is [Rust tests](rust-test.md). The page for the C# test file is [C# tests](csharp-test.md). The page for the F# test file is [F# tests](fsharp-test.md). The page for the state machine is [State machines](fsm.md). The page for the Go file is [Go](go.md). The page for the COBOL file is [COBOL](cobol.md).
`runtime:` is only valid for `kind: :rust` and `kind: :rattle`. It is a Rust/Rattle module path such as `"crate::muro_rt"`, and that book is written as `use crate::muro_rt::*;` in place of its own copy of the runtime, so books that name the same path share `muro__slice` and the other runtime types. Omitted, the file is self-contained. `kind: :rust_runtime` and `kind: :rattle_runtime` write that shared module (`Muro.Emit.Rust.runtime_source/0` at `.rs`, `Muro.Emit.Rattle.runtime_source/0` at `.rt`). The book is read for the gen header only. The types, helpers, and fields in that module are `pub`, so a path such as `other_crate::muro_rt` is visible outside that crate. The last segment of the path is not `crate`, `self`, `super`, or `Self`. In `muro.toml` the entry's `backend` is `rust-runtime` or `rattle-runtime`, and the key is `runtime`. `runtime:` on another kind is an error, and the message names the entry index.


A `core`, `c`, `rust`, `rust_runtime`, `rattle`, `rattle_runtime`, `zig`, `asm`, `otp`, `js`, `python`, `go`, `v`, `cobol`, `mbi`, `pytest`, `rust_test`, `csharp_test`, `fsharp_test`, `family_json`, or `mermaid` entry may omit the module. The target ends with `.core`, `.c`, `.rs`, `.rt`, `.zig`, `.s`, `.ex`, `.mjs`, `.go`, `.v`, `.cob`, `.mbi`, `.py`, `.cs`, `.fs`, `.json`, or `.mmd`. A `:rust_test` target ends with `.rs`, the same suffix as `:rust`:

```
{"muro/rounding.muro", "src/rounding.core", [kind: :core, validate: true]}
{"muro/rounding.muro", "src/rounding.rs", [kind: :rust, runtime: "crate::muro_rt"]}
{"muro/rounding.muro", "src/muro_rt.rs", [kind: :rust_runtime]}
{"muro/rounding.muro", "src/rounding.rt", [kind: :rattle, runtime: "crate::muro_rt"]}
{"muro/rounding.muro", "src/muro_rt.rt", [kind: :rattle_runtime]}
{"muro/rounding.muro", "src/rounding.zig", [kind: :zig]}
{"muro/rounding.muro", "src/rounding.mjs", [kind: :js]}
{"muro/ping.muro", "src/ping.go", [kind: :go]}
{"muro/ping.muro", "lib/ping_otp.ex", [kind: :otp]}
{"muro/one.muro", "src/one.mbi", [kind: :mbi]}
{"muro/rollout.muro", "doc/rollout.json", [kind: :family_json]}
{"muro/rollout.muro", "doc/rollout.mmd", [kind: :mermaid]}
{"muro/rounding.muro", "test/rounding_test.py", [kind: :pytest, impl: "host.rounding"]}
{"muro/rounding.muro", "test/rounding_test.rs", [kind: :rust_test, impl: "crate::rounding"]}
{"muro/rounding.muro", "test/rounding_test.cs", [kind: :csharp_test, impl: "Host.Rounding"]}
{"muro/rounding.muro", "test/rounding_test.fs", [kind: :fsharp_test, impl: "Host.Rounding"]}
```

A `:c` target also writes the header beside it (`src/rounding.c` writes `src/rounding.h`). The source's `#include` names that header (`rounding.h`), the target stem, including when the book is `muro/half.muro`. That header is checked as a target before anything is written, including when the path is already a directory. The error names the entry index. It is also a target for `mix muro.gen --check`. A `:js` target writes the declaration files beside the module (`src/rounding.mjs` writes `src/rounding.d.ts` and `src/rounding.d.mts`) and reserves those paths the same way. A `:python` target writes a `.pyi` stub beside the module (`src/rounding.py` writes `src/rounding.pyi`) and reserves that path the same way. Formatting is left alone for `:c`, `:rust`, `:rust_runtime`, `:rattle`, `:rattle_runtime`, `:zig`, `:asm`, `:js`, `:python`, `:go`, `:v`, `:cobol`, `:pytest`, `:rust_test`, `:csharp_test`, `:fsharp_test`, `:family_json`, `:mermaid`, and `:mbi`, so the body hash is the sha256 of the emitter's text. An `:otp` target is a `.ex` file and is formatted the same way as an Elixir target. The comment mark is `# ` for Python and pytest, `// ` for C, Rust, Zig, JavaScript, Go, a Rust test file, a C# test file, and an F# test file, including the `.h`, the `.pyi`, the `.d.ts`, and the `.d.mts`, `%% ` for a Mermaid file, `@ ` for Cortex-M assembly, and `*> ` for COBOL. A family JSON target ends with `.json` and is valid JSON: provenance is a top-level `generated_by` object, and the body hash is the sha256 of the outline before that object is inserted. A Mermaid target ends with `.mmd`. The body after the `%% ` header is the diagram. A Rust test `impl:` that is not a Rust path is an error and names the entry index. A C# test `impl:` that is not a C# type name, or a `namespace:` that is not a C# namespace name, is an error and names the entry index. A `:csharp_test` target ends with `.cs`. An F# test `impl:` that is not an F# module name, or a `namespace:` that is not an F# namespace name, is an error and names the entry index. A `:fsharp_test` target ends with `.fs`. Setting `module` on a `:csharp_test` or `:fsharp_test` entry is an error; use `namespace:` instead. `kind: :rust`, `kind: :rust_runtime`, and `kind: :rust_test` all end in `.rs`. The kind tells them apart. The words of the header are the ones below, except an `:mbi` image, which is written without that header. A pytest `impl:` that is not a Python module name is an error and names the entry index. A `:pytest` entry on a book with a session, a choreography, or a keyed family also emits the order checker and one order test per protocol. The header comment and the target rules are unchanged. Two pytest entries whose book stems fold to one `MURO_IMPL_` variable are refused. `foo-bar.muro` and `foo_bar.muro` are both `MURO_IMPL_FOO_BAR`. The fold is on [Pytest](pytest.md).

A project without `mix.exs` uses `muro.toml`, or `[package.metadata.muro]` in `Cargo.toml`. The keys mean the same thing. `backend` there is the default kind. The page is [The executable](binary.md).

`muro_deps:` is optional. It names the git and Hex packages `import "pkg:..."` loads. `mix muro.deps.get` fetches them into `muro_deps/` and writes `muro.lock`. A project that only checks books can list `muro_deps:` without `muro:` or `modules:`; this task still requires those two. See [Packages](packages.md).

Paths are relative to the project root. A book or a target that leaves the project is refused, and so is a missing book, a target that is a directory, a duplicate target, or a module that is not an alias atom (`MyApp.Billing.Rounding`). The `.h` derived from a C target gets the same checks. `lib/./a.ex` and `lib/nested/../a.ex` are the same target. The errors name the entry.

With no Mix project, the root is the working directory. Inside a Mix project, the root is the directory of `mix.exs` when the working directory is that project or a subdirectory.

## mix muro.gen

```
mix muro.gen
```

The task type-checks each book once, with the manifest's fuel, before it emits anything. Every target of that book is emitted from that copy. If any book fails, it prints each failure and writes nothing. The line ends with `muro.gen wrote nothing`. A book that does not check is named that way. A book that checks, and that the backend then refuses, names the backend:

```
out/add.mjs: books/add.muro is refused by the js backend
c:machine in addT (Tensor)
muro.gen wrote nothing
```

Otherwise it emits each module, formats an Elixir, ExUnit, or OTP target, adds the header except on an `:mbi` image, writes a family JSON file with `generated_by`, writes a Mermaid file with `%% ` comments, and writes the target, creating directories. One line per target:

```
written lib/my_app/billing/rounding.ex
unchanged lib/my_app/billing/rounding.ex
```

A book that loaded packages prints each `conforms to` line under that target, indented by two spaces. An ExUnit target, a pytest target, a Rust test target, a C# test target, and an F# test target print one more line per skipped equation, after the `written` or `unchanged` line and after any `conforms to` lines:

```
skipped test/rounding_test.exs: step-ok (priv/muro/rounding.muro:8): step is run internal and is not exported
```

`--check` does not print those lines. The skip is in the generated file, inside the body, so the body hash covers it: an ExUnit comment, a `pytest.mark.skip` test, a `#[ignore]` test, a `[Fact]` with `Skip` set, or a `[<Fact>]` with `Skip` set. A book change that only alters the skipped set changes the book hash, and the stale message below reports it.

An unchanged target is not rewritten. Its modification time stays.

The module name is the manifest's alias. `Muro.emit_file/3` takes that atom as its second argument. An ExUnit entry passes the same atom to `Muro.emit_exunit/3` as the test module. The suite's default implementation is the book's file stem unless `impl:` names another. The alias itself is the name in the entry, whatever the file stem is.

Formatting uses the project's `.formatter.exs` when that file exists (`Mix.Tasks.Format.formatter_for_file/2` with `root:` set to the project). Otherwise it uses `Code.format_string!/2`. The executable loads no `mix.exs`. It gives the formatter the answers Mix would: `import_deps` is read from `deps/<dep>/.formatter.exs` (`MIX_DEPS_PATH` when set), and a plugin that is not loaded is looked up in `_build/<env>/lib/*/ebin` (`MIX_BUILD_PATH`, `MIX_BUILD_ROOT`, and `MIX_ENV` when set, `dev` otherwise). Those are the files `mix muro.gen` reads in the same project, so both write the same bytes and `--check` agrees. Run `mix deps.get` first, and `mix compile` when `.formatter.exs` lists `plugins`. A dependency outside that directory, such as a path dependency elsewhere, or a plugin that is not compiled, stops `muro gen` with the formatter's message, what the executable read, and the Mix archive (`mix muro.gen`), which loads the project. Under the Mix archive, loading a plugin may compile the project's deps, and compiling prunes the code path to those deps. `mix muro.gen` puts the archive's ebin back afterwards, so the task still prints its result on a fresh checkout without a separate `mix deps.compile`. The header is comments, so the formatter leaves it on its own lines. The file ends with one newline. There is no timestamp and no absolute path. Paths in the header use `/`.

## Header

The first two lines of each target are the header, except an `:mbi` image, which is written without that header. A `.json` file carries a `generated_by` field, not a comment. A `.mmd` file uses `%% ` comments. Elixir and pytest use `# `:

```
# Generated by Muro 0.20.17 from priv/muro/rounding.muro (book sha256 <hex>, body sha256 <hex>).
# Do not edit; change the .muro file and run mix muro.gen.
```

The book hash is the lowercase hex sha256 of the book together with every file it imports, including `pkg:` imports and `std:` imports. A package file's path in the hash is `muro_deps/<name>/<path>`. A standard-library book is hashed as `std/<file>`. The prelude is not in the hash, and neither is `muro.lock`. The version pin covers the checker, the emitter, the prelude, and the standard library. The conforms line covers the package version. A file is included once. A cycle includes each file once. A file that does not parse contributes its own bytes and no further imports. A missing import is omitted. Paths are relative to the project root, with `/` separators, sorted lexicographically. An import outside the project is a `..` path from that root. Each file contributes its relative path, a zero byte, its bytes, and a zero byte.

A book that loaded packages has one line per package between the two lines above:

```
# Conforms to shared_wire 1.2.0 (sha256 <hex>).
```

A book that imports no package keeps exactly those two lines. The body is every byte after the `# Do not edit` line, including the single trailing newline. The body hash is the sha256 of that body.

The second line keeps the exact wording `Do not edit; change the .muro file and run mix muro.gen.` (and the same text in a family JSON file's `generated_by.note`), including in `muro.toml` projects that run the standalone `muro` binary. Keeping that line fixed preserves compatibility with `Muro.Gen.parse_header/1` and committed files across every backend; projects without Elixir run `muro gen` to regenerate.

The module still contains the emitter's line `# Generated by Muro. Evidence never becomes a run.` That line is part of the body.

C and Rust, and the `.h` beside a C target, use `// `. Cortex-M assembly uses `@ `. The second line is unchanged:

```
// Generated by Muro 0.20.17 from muro/rounding.muro (book sha256 <hex>, body sha256 <hex>).
// Do not edit; change the .muro file and run mix muro.gen.
```

```
@ Generated by Muro 0.20.17 from muro/rounding.muro (book sha256 <hex>, body sha256 <hex>).
@ Do not edit; change the .muro file and run mix muro.gen.
```

A Mermaid file uses `%% ` for those two lines, and the body after that header is the diagram:

```
%% Generated by Muro 0.20.17 from muro/rollout.muro (book sha256 <hex>, body sha256 <hex>).
%% Do not edit; change the .muro file and run mix muro.gen.
```

A family JSON file has no comment header. Provenance is a top-level `generated_by` object, and the body hash is the sha256 of the outline before that object is inserted.

## Version pin

`mix muro.gen` and `mix muro.gen --check` refuse to run when `muro:` differs from the running version. The process exits non-zero. The message names both versions:

```
muro version mismatch: manifest says 0.16.73, running 0.20.17
```

A mismatch is an error. A different checker can accept a different book or emit different text.

## mix muro.gen --check

```
mix muro.gen --check
```

The task writes nothing. It type-checks each book once. A C target's `.c` and `.h`, a JavaScript target's `.mjs`, `.d.ts`, and `.d.mts`, and a Python target's `.py` and `.pyi`, are compared from that one copy. When every book checks and every target is the bytes `mix muro.gen` would leave in place, it prints:

```
ok
```

A refused entry that fails as required prints its line before that `ok`. See [Refused books](#refused-books).

Otherwise it exits non-zero and lists every problem. Each line names the target and the book. A refused entry that does not fail as required is one of those problems, and it names the entry.

A book that does not check:

```
lib/my_app/billing/rounding.ex: priv/muro/rounding.muro does not check
<the checker's error>
```

A missing target:

```
lib/my_app/billing/rounding.ex: missing target for priv/muro/rounding.muro
```

A stale target. The header's book hash differs from the current book. The book changed and nobody regenerated:

```
lib/my_app/billing/rounding.ex: stale target; priv/muro/rounding.muro changed (book sha256 <header>, current <current>)
```

A hand-edited target. The book hash matches, and the body no longer matches the body hash in the header:

```
lib/my_app/billing/rounding.ex: hand-edited target; priv/muro/rounding.muro is unchanged and the body no longer matches its recorded sha256
```

A target whose line endings were changed to CRLF or that gained a UTF-8 BOM (for example, through Git `core.autocrlf=true` or an editor setting on Windows; commit generated targets with `text eol=lf` in `.gitattributes`):

```
test/rounding_test.cs: uses CRLF line endings; expected LF line endings (from muro/rounding.muro)
test/rounding_test.cs: starts with a UTF-8 BOM; expected UTF-8 without BOM (from muro/rounding.muro)
```

A target that differs from what the book emits now, while both recorded hashes are still consistent with the file. The header was removed, or the body matches its recorded hash and is not what the book emits:

```
lib/my_app/billing/rounding.ex: differs from what priv/muro/rounding.muro emits
```

A header that names a different Muro version:

```
lib/my_app/billing/rounding.ex: header says Muro 0.0.1, running 0.20.17, from priv/muro/rounding.muro
```

When that header is older than the Elixir spelling rule and the body still carries the 0.20.4 `muro__` spelling of a hyphenated run, `--check` also lists the host names that changed:

```
lib/host/fold.ex: host names changed: muro__goldenzdsilence → golden_silence
```

`mix muro.gen` prints the same line under `written` when it overwrites that target.

A book that fails and a target that is stale are both reported. A hand edit is reported only when the book hash matches. A version mismatch is not also reported as "differs".

## --skip-check

```
mix muro.gen --skip-check
mix muro.gen --check --skip-check
```

`--skip-check` does not type-check the module books. A caller that has already checked the book in this process uses it to write, or to compare, without checking again. The books are still loaded. A book that does not parse still fails. With `--check`, the byte comparison stays: a missing file, a stale file, a hand edit, and a body that is not what the book emits are still errors. Without the flag, `mix muro.gen` and `mix muro.gen --check` type-check. A `[[refused]]` entry is still checked. That check is the result of the entry.

## Refused books

A `[[refused]]` entry names a book that must be refused, and the requirements that must fail.

```toml
[[refused]]
book = "refused/merge_first.muro"
breaks = "restore-first"
against = "build.muro"
```

`book` is required. It is a path relative to the project root, and the file must be there. `breaks` is a requirement name, or a non-empty list of them. A requirement is a `temporal` declaration of that book. `against` is optional. An unknown key, a missing `book` or `breaks`, an empty `breaks`, or a repeated name is an error, and the message names the entry.

`muro gen` and `muro gen --check` succeed on the entry when the book parses, every declaration other than the named requirements checks, and each named requirement fails. They print one line:

```
refused as expected: refused/merge_first.muro (restore-first)
```

Several names are printed in the order written, separated by a comma and a space. Nothing is written for the entry. `muro gen --check` prints that line, then `ok`, when every target also matches.

Any other outcome is an error that names the entry. The book checks. The book does not parse. Another declaration fails. A name in `breaks` is not a requirement of the book. Only some of the named requirements fail. `muro gen` then writes nothing. The checker reports every declaration that fails, so a failure beside the named requirements is part of that error.

`against` parses both books and requires each named requirement to be the same formula in both. Comments, whitespace, and line numbers are not part of that comparison. A requirement missing from either book, or a formula that differs, is an error. The book named by `against` is not type-checked.

The same entry in `muro.exs`:

```elixir
refused: [
  [book: "refused/merge_first.muro", breaks: "restore-first", against: "build.muro"],
  [book: "refused/both.muro", breaks: ["restore-first", "keep-after"]]
]
```

Outside a manifest, the same check is:

```
muro check --expect-refused restore-first --against build.muro refused/merge_first.muro
```

Repeat `--expect-refused` for each requirement. Success prints the version and `refused as expected: refused/merge_first.muro (restore-first)`. It does not print `All terms check`. The exit code is 0. Any other outcome exits 1. One book.

## mix muro.init

```
mix muro.init
mix muro.init --ci github
mix muro.init --backend js
```

`mix muro.init` creates `muro.exs` and `priv/muro/`. `muro:` is the running version. `modules:` is empty, with one commented example entry. An existing `muro.exs`, or a `:muro` key already in `mix.exs`, is left untouched. The message names what it refused.

`--ci github` also writes `.github/workflows/muro.yml`. An existing workflow file is left in place, and the manifest is not written either.

The job checks out the project, sets up Elixir 1.20.4 and OTP 29.1 (this repository's `mise.toml`), installs the archive, and runs `mix muro.gen --check`. The install line is:

```
mix archive.install hex muro 0.20.17 --force
```

The version is the one in the manifest, so the job installs the release that `muro:` names. `--force` skips the install question. The job does not install the checkout build or the GitHub form. `mix archive.install hex muro` without a version installs the latest release.

The task prints a note:

```
Generated files are not edited by hand. The .muro file is the source. Run mix muro.gen after changing it.
Run `muro skills add` to write the agent index into AGENTS.md and the skills under `.agents/skills/`.
```

It does not write `AGENTS.md` or the skill files. `muro skills add` does. `muro init` writes the manifest for the directory it finds. When `muro.exs`, `muro.toml`, or `[package.metadata.muro]` already exists, it prints a diff of that file and exits 0. It does not write a second manifest. See [The executable](binary.md).

The three tasks run from the archive, with no Mix project, and inside a project that depends on muro. When a project depends on muro and the archive is also installed, Mix uses the project's copy.

Next: [Host representations](repr.md).

## Agent skill: committed modules

<!-- muro-skill:gen:begin -->
# Committed modules and version pins

`muro gen` reads the manifest and writes the modules it names. The `.muro` file is the source. Do not edit a generated file by hand. Change the `.muro` file and run `muro gen`.

Docs: [Committed modules](https://muro-lang.dev/docs/gen), [The executable](https://muro-lang.dev/docs/binary), [Packages](https://muro-lang.dev/docs/packages).

## Manifest

The manifest is `muro.toml` at the project root, or `[package.metadata.muro]` in `Cargo.toml`. A Mix project uses `muro.exs`. Loading more than one manifest is an error.

It pins muro to a version, which must equal the running version. This copy is **{{version}}**. `muro gen` and `muro gen --check` refuse to run when the pin differs from the running version. The message names both versions.

Each entry names a book and a target. `elixir` (which carries order checks beside runs and `repr` codecs) and `exunit` also name a module. `otp` names a `.ex` target and may omit the module (the emitter names the module from the book stem). `pytest` names a target ending in `.py` and may omit the module. When the book has a session, a choreography, or a keyed family, that file also carries the order checker and one order test per protocol. `checker` on that entry writes the order checker to its own `.py` file, which imports only the standard library, and the test file imports it. Without `checker`, the checker stays in the test file. `muro gen --check` compares the checker file the same way it compares the `.h` beside a C target, the `.d.ts` and the `.d.mts` beside a JavaScript target, and the `.pyi` beside a Python target. The header comment and the target rules are unchanged. `rust-test` names a target ending in `.rs` and may omit the module. `csharp-test` names a target ending in `.cs`, omits `module`, and accepts an optional `namespace`. `fsharp-test` names a target ending in `.fs`, omits `module`, and accepts an optional `namespace`. `c`, `core`, `rust`, `rust-runtime`, `rattle`, `rattle-runtime`, `zig`, `asm`, `js`, `go`, `v`, `cobol`, `mbi`, `family-json`, and `mermaid` name a target ending in `.c`, `.core`, `.rs`, `.rt`, `.zig`, `.s`, `.mjs`, `.go`, `.v`, `.cob`, `.mbi`, `.json`, or `.mmd`. A `core` entry may set `validate = true` (`validate: true` in `muro.exs`) to write and verify `<target>.cert.muro` beside `<target>`. A `rust` or `rattle` entry may set `runtime` to a path such as `"crate::muro_rt"`. A `rust-runtime` entry writes the shared runtime module at a `.rs` target, and a `rattle-runtime` entry writes it at a `.rt` target. A C target also writes the `.h` beside it. A JavaScript entry also writes the `.d.ts` and the `.d.mts` beside the `.mjs`. Both carry the same declarations. A Python entry also writes the `.pyi` beside the `.py`. `muro gen --check` compares it. A Go target is one `.go` file. An optional `fuel` is the checker's bound. An optional top-level `backend` in `muro.toml` or `[package.metadata.muro]` is the default kind for every entry that omits one, and is the backend `muro skills add` writes into `muro emit`. A top-level `backend` in `muro.exs` is also the backend `muro skills add` writes into `muro emit`, but a missing `kind` on an entry still defaults to `:elixir`. In `muro.toml` and `[package.metadata.muro]`, `module` and the `impl` of an `exunit` entry are strings that name an Elixir module (`impl = "MyApp.Muro.Rounding"`), read as the alias of that name, so the suite's `@impl_mod` is `MyApp.Muro.Rounding`. A string that is not an alias is an error that names the entry index. The `impl` of a `pytest`, `rust-test`, `csharp-test`, or `fsharp-test` entry stays a string: a Python module name, a Rust path, a C# type name, or an F# module name.

The file starts with a header that names the book, the Muro version, the book sha256, and the body sha256, except an `.mbi` image, which is written without that header. A `.json` file carries a `generated_by` field, not a comment. A `.mmd` file uses `%% ` comments.

## Commands

```
muro init
muro init --backend NAME
muro gen
muro gen --check
muro gen --skip-check
muro deps.get
mix muro.init
mix muro.gen
mix muro.gen --check
mix muro.deps.get
```

`muro init` looks at the working directory and writes one manifest, pinned to the running version, plus one commented example entry. It does not write `AGENTS.md` or the skill files. It prints a note that points at `muro skills add`. `--backend` stores that backend on the manifest. The value is elixir, core, c, rust, rattle, zig, asm, otp, js, python, go, v, cobol, mbi, exunit, pytest, rust-test, csharp-test, or fsharp-test. `family-json` and `mermaid` are views of a book. A manifest entry sets `kind: :family_json` or `kind: :mermaid`, and `mix muro.emit` prints them with `--backend family-json` or `--backend mermaid`.

One `muro gen` invocation type-checks each book once, then emits every target of that book from that copy, including both files of a C target. If one book fails, it writes nothing. A target that already matches is left untouched. `--skip-check` does not type-check the module books; the caller has already checked. A `[[refused]]` entry is still checked. `--check --skip-check` still compares bytes. The default type-checks. `muro gen --check` fails when a committed module and its book disagree.

A `[[refused]]` entry names a book that must fail. `breaks` is one requirement name, or a list of them. A requirement is a `temporal` declaration of that book. The entry succeeds when the book parses, every other declaration checks, and each named requirement fails. The line is `refused as expected: <book> (<names>)`. Nothing is written for the entry. `against`, when set, requires each of those formulas to be the same in both books after parsing. Comments, whitespace, and line numbers are ignored. `muro check --expect-refused NAME [--against PATH] path.muro` is that check for one book.

`muro deps.get` fetches `muro_deps/` and writes `muro.lock`. A book that imports packages prints one `conforms to <name> <version> (sha256 <hash>)` line per package after a successful check.
<!-- muro-skill:gen:end -->
