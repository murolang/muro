---
title: F# tests
slug: fsharp-test
order: 31
summary: A book's closed equations become one F# xUnit file. Each fact compares the two normal forms, or calls the file stem or a module named with --impl. A skip is a skipped fact and is recorded.
---

# F# tests

In brief: `mix muro.emit path.muro --backend fsharp-test` prints one F# xUnit file for the closed equations in that file. The equations are the ones [Closed equations as tests](exunit.md) collects, in the same order, including `--imports`. `mix muro.gen` writes the same file when an entry sets `kind: :fsharp_test`. Each equation is one `[<Fact>]`. A skip is a `[<Fact>]` with `Skip` set, and it is also returned in the skip list. The count of facts plus the count of skips is the count of candidates. With no `--impl`, a fact that reduces on both sides compares the two normal forms, and that file compiles in a project that references xUnit and nothing else. A param equation, or a side that does not reduce to a value, still names a host module (the file stem, unless `--impl` names one). `--impl` names an F# module and the left-hand side is a call of that module. A file of `param`s is a suite. The same book prints the same file.

## The test

One fact per equation, in book order. The binding name is the evidence definition's name, folded to an F# identifier. A comment on the line above the fact, and `DisplayName`, are both `"<file>:<line> <def-name>"`. `Assert.Equal` takes the right-hand side first.

```fsharp
// rounding.muro:9 round-ok
[<global.Xunit.Fact(DisplayName = "rounding.muro:9 round-ok")>]
let round_ok () =
    global.Xunit.Assert.Equal(MuroValues.MuroNat("1"), MuroValues.MuroNat("1"))
```

The path is the same label the ExUnit suite uses: relative to the project root under `mix muro.gen`, relative to the current directory under `mix muro.emit`, never absolute. A hyphenated Muro name stays inside the message. The binding name is only the F# identifier.

A skipped equation is still a fact. The body is `()`.

```fsharp
// rounding.muro:42 keep-eq
[<global.Xunit.Fact(DisplayName = "rounding.muro:42 keep-eq",
                    Skip = "keep-eq (rounding.muro:42): argument 1 normal form is a stream")>]
let keep_eq () = ()
```

The reason is `"<def-name> (<file>:<line>): <reason>"`. The structural reasons are the ones on the ExUnit page: an erased argument, an arity that does not match, a `run internal`, a prelude run the book does not define, a name that is not a run, a param reached inside a value, and a value that does not normalize. A value this printer cannot write is a skip too. A function, a stream, a machine term, an open term, and a shape with no literal use the same sentences as ExUnit (`normal form is a function`, `a stream`, `a machine term`, `is not closed`, `has no literal`). A word that is not a literal, a string that is not a literal or is not valid UTF-8, and bytes that are not a literal name that fact.

The file starts with `module roundingTests` and no `=`, followed by a blank line. Declarations of that module sit at column 0. A nested module still uses `=`. The F# compiler rejects `module Name =` at the start of a file in a library or a multiple-file application (FS0222).

```fsharp
module roundingTests

let MURO_BOOK = "..."

module MuroValues =
    let MuroNat (digits: string) : bigint =
        bigint.Parse(
            digits,
            global.System.Globalization.NumberStyles.None,
            global.System.Globalization.CultureInfo.InvariantCulture
        )
```

The file emits no `open` declarations. Framework references (`global.Xunit.Fact`, `global.Xunit.Assert.Equal`, `global.System.Int64.MinValue`, `global.System.Globalization.NumberStyles`, `global.System.Globalization.CultureInfo`) and every `--impl` call are `global.`-qualified, so an evidence binding or constructor named `Assert`, `Fact`, `Xunit`, `System`, or matching a host module name cannot shadow them.

Emitted output matches default Fantomas 6 and 7 formatting (blank line after `module`, payload single-case unions without a leading `|`, space before `(` on lowercase, leading-underscore, and backticked calls, single-line short and skipped facts, and 120-column wrapping for long assertions and attributes). Running `fantomas` with default settings leaves generated targets unchanged so `muro gen --check` stays valid. Repositories that use non-default Fantomas settings in `.editorconfig` should list generated test files in `.fantomasignore`.

`mix muro.emit --backend fsharp-test` prints the file on standard output. Each skip goes to standard error, then `N tests, M skipped`, including when nothing was skipped. `--node` with this backend is refused (`--node writes the placement calls`).

A book with no closed equations prints the module and `MURO_BOOK`, and no facts. The count line is `0 tests, 0 skipped`.

A meeting that marks a party that may fail is refused, as the ExUnit, Rust, and C# suites refuse it. `--backend pytest` emits that book, and its order checker has `down`. See [Pytest](pytest.md).

## Names

A source name becomes a test binding in five steps.

1. Replace each `-` with `_`. Replace each other character outside `[A-Za-z0-9_]` with `_`.
2. An empty result, or one that starts with a digit, gains the prefix `muro_`.
3. Claim that name, in book order, over every candidate, tests and skips together. A second claim of the same base is the base plus `_` and a decimal starting at 2. `round-ok` and `round_ok` are `round_ok` and `round_ok_2`.
4. A binding that hides `obj` gains a trailing `_`. The names are `Equals`, `GetHashCode`, `GetType`, `ToString`, `Finalize`, and `MemberwiseClone`. Double backticks are the same identifier, and xUnit refuses the first four as test names, so the suffix is a different name. `Equals` is `Equals_`.
5. A keyword, including words F# reserves for later (such as `params`) and compiler literals (`__LINE__`, `__SOURCE_FILE__`, `__SOURCE_DIRECTORY__`), is written in double backticks. A bare `_` is written the same way, because it is not an identifier (FS0010). `record`, `field`, `extension`, and `allows` are not keywords, so they stay `record`, `field`, `extension`, and `allows`. `_red` stays `_red`.

```fsharp
``class``
``_``
```

The claim happens before the backticks are added, and the finished identifier is recorded. `Equals` finishes as `Equals_`, so an evidence named `Equals_` is `Equals__2`. `class` finishes as the backticked spelling above, which is a different identifier from `class_`, so an evidence named `class_` stays `class_`. `MURO_BOOK` and `MuroValues` are reserved on the test module. An evidence named `MuroValues` is `MuroValues_2`. An evidence named `MURO_BOOK` is `MURO_BOOK_2`. An evidence named `Values` stays `Values`.

A constructor type is claimed the same way, against the helper names `Unit`, `MuroBytes`, `MuroAtom`, `MuroNone`, `MuroSome`, `MuroNat`, and `MuroValues`. A keyword is written in double backticks, and so is a bare `_`, because `_` is not an identifier (FS0010). A name that does not start with an uppercase letter stays as folded. The declaration carries `[<RequireQualifiedAccess>]`, because the F# compiler rejects that case otherwise (FS0053). The value is `MuroValues.red.red`, `MuroValues._red._red`, or `MuroValues._Red._Red`, and `MuroValues.box.box(...)` when the case has fields. An uppercase case is the value itself: `MuroValues.Unit`. A constructor named `MuroValues` is `MuroValues_2`, so it is not the helper module. A constructor named `Values` stays `Values`. A test binding keeps the trailing `_` of an `obj` method. A constructor type does not: `Equals` as a constructor stays `Equals`.

The test module is the file stem, folded, with `Tests` appended, then double backticks when that whole name is a keyword. `rounding.muro` is `roundingTests`. `word-kind.muro` is `word_kindTests`. `class.muro` is `classTests`. `2nd.muro` is `muro_2ndTests`.

By default the file starts with `module <stem>Tests`. Pass `--namespace NAME` (or `namespace: "NAME"` in `Muro.emit_fsharp_test/2` or a manifest) to prefix the module declaration as `module NAME.<stem>Tests` (keeping the blank line after `module` so default Fantomas 6 and 7 formatting stays unchanged). Use distinct namespaces when two books in one `.fsproj` share a stem or fold to the same module name (for example `examples/list.muro` and `examples/cshrl/std/list.muro`, or `word-kind.muro` and `word_kind.muro`) to avoid `FS0247` collisions. Segments of `NAME` are split on `.` outside double backticks, and each segment is an F# identifier that is not a keyword, or a double-backticked identifier (`Acme.Billing` and double-backticked keywords are accepted; `class`, `let`, `params`, `_`, `__LINE__`, `1bad`, `.Billing`, `Billing.`, and unclosed backticks are refused with `namespace must be an F# namespace name`). `--namespace` is the same flag used by `--backend csharp-test` and `--backend lean`; other backends refuse it.

## The implementation

With no `--impl`, each fact that reduces on both sides compares the two normal forms. A param equation, or a side that does not reduce to a value, is a call of the file stem. `rounding.muro` calls `global.rounding.round`. `2nd.muro` calls `global.muro_2nd`. `Values.muro` calls `global.Values`. `MuroValues.muro` calls `global.MuroValues`, so the call is not the nested helper of the same name. A keyword stem is backticked. `class.muro` and `use.muro` call the modules below. A dotted name such as `--impl Host.Rounding` is also written `global.Host.Rounding`, so a test binding or constructor cannot shadow it. There is no F# image beside the file.

```fsharp
global.``class``
global.``use``.p ()
```

A call is tupled. `global.Host.Rounding.round (n)` is an F# function of one tuple, or a .NET method. A function of no arguments is `global.Host.Rounding.unit ()`. A keyword in that name is backticked.

```fsharp
global.Host.Rounding.``class`` ()
```

`--impl` and `impl:` name an F# module. Segments are split on `.` outside double backticks. Each segment is an identifier that is not a keyword, or a double-backticked identifier. `Host.Rounding` and a double-backticked `class` are accepted. `class`, `let`, `1bad`, `.Rounding`, `Rounding.`, and an unclosed backtick are refused: `impl must be an F# module name`. `global` is a keyword, so `global.Foo` is refused. Every `--impl` path is written `global.<path>` in the file. The module is baked into the file. There is no environment override. The left-hand side is a call of that module, and the right-hand side is the normal form.

`--impl` with any backend other than `pytest`, `rust-test`, `csharp-test`, and `fsharp-test` is `--impl is only valid with --backend pytest, --backend rust-test, --backend csharp-test, or --backend fsharp-test`.

The module defines `MURO_BOOK`, the book sha256, the same hash an ExUnit suite stores in `@muro_book`.

## Values

Arguments and the result are normalized with the checker's fuel (`Muro.Check.normalize/3`, default 2000), the same normalization the ExUnit suite uses. `Muro.Emit.FSharpTest.print_value/2` is the one printer. The helpers live in `module MuroValues`, nested in the test module, and a helper is written only when a fact uses it.

| Muro value | F# |
| --- | --- |
| `Nat`, including `0` and `suc` | `MuroValues.MuroNat("n")`, a `bigint` |
| `U8` | `nuy`, a `byte` |
| `U32` | `nu`, a `uint32` |
| `U64` | `nUL`, a `uint64` |
| `I64` | a signed `nL`, or `global.System.Int64.MinValue` |
| `WBool` | `true` or `false` |
| `wnone` | `MuroValues.MuroNone` |
| `wsome` | `MuroValues.MuroSome(...)` |
| case that does not start with an uppercase letter | `MuroValues.red.red`, `MuroValues._red._red`, `MuroValues._Red._Red`, or `MuroValues.box.box (...)` |
| uppercase constructor | `MuroValues.Unit` or `MuroValues.MuroBytes("hex")` |
| pair | `(a, b)` |
| `tt` | `MuroValues.Unit` |
| atom | `MuroValues.MuroAtom("name")` |
| string literal | an F# string |
| bytes literal | `MuroValues.MuroBytes("hex")` |

`Nat` is unbounded. A fixed-width integer would wrap, so the digits are a `bigint`. `MuroNat` parses them with `NumberStyles.None` and `CultureInfo.InvariantCulture`. A `Nat` of any size is a fact. `18446744073709551616` is `MuroValues.MuroNat("18446744073709551616")`.

`U8`, `U32`, `U64`, and `I64` are the residue of that width. `I64` is the signed residue. `subi (toI64 0) (toI64 1)` is `-1L`. The signed minimum is `global.System.Int64.MinValue`. F# accepts `-9223372036854775808L`. The name is the clearer spelling, and it is the constant the C# suite prints as `long.MinValue`. A word equation that ExUnit skips as a machine term is a fact here when the normal form is a literal.

`WBool` is `true` or `false`. `global.Xunit.Assert.Equal` compares those values. The xUnit analyzer diagnostic xUnit2004, which rejects `Assert.Equal` on two raw `bool`s, runs on C# and does not run on this file.

A constructor is a single-case discriminated union. Equality is structural, which is what `Assert.Equal` uses. A union that held a `byte[]` would compare that field by reference, so bytes are a union of a lowercase hex `string`. `b"ab"` is `MuroValues.MuroBytes("6162")`. An atom is a union of its name, so an atom does not equal a string of the same characters. A pair is a tuple. `tt` is the nullary case `MuroValues.Unit`, not `null`.

A case whose spelling does not start with an uppercase letter is declared with `[<RequireQualifiedAccess>]`. That is a lowercase letter or a leading `_`.

```fsharp
[<RequireQualifiedAccess>]
type red = | red

[<RequireQualifiedAccess>]
type _red = | _red

[<RequireQualifiedAccess>]
type _Red = | _Red

[<RequireQualifiedAccess>]
type ``_`` = | ``_``

[<RequireQualifiedAccess>]
type box<'T0> = box of 'T0
```

`red` is `MuroValues.red.red`. `_red` is `MuroValues._red._red`. `_Red` is `MuroValues._Red._Red`. `box` of a `Nat` is `MuroValues.box.box (MuroValues.MuroNat("2"))`. `_` is that case, qualified, with the name in double backticks:

```fsharp
MuroValues.``_``.``_``
```

An uppercase case needs no attribute. `Unit` is `type Unit = | Unit` and the value `MuroValues.Unit`.

An erased field is not a field of the union. A constructor applied to fewer fields than it declares is a function. A constructor name declared twice is not given a union, and a value of that name is a skip (`is not closed`).

A string literal escapes `"`, `\`, newline, carriage return, and tab. Any other control is `\u` and four lowercase hex digits. The text is a regular string, so `$` and `{` stay as they are written.

A function, a stream, an open name, `F32`, `Tensor`, and a word operation that does not reduce to a literal are skips. An erased value is a skip (`normal form is erased`). Helpers in `MuroValues` are emitted only for values that appear in retained facts, not for arguments dropped in oracle mode or values inside skipped equations.

## Param libraries

`Muro.emit_fsharp_test/2`, `mix muro.emit --backend fsharp-test`, and a `kind: :fsharp_test` entry check a library of unsupplied `param`s as assumptions (`params: :open`). `mix muro.check`, and every backend other than `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test`, still refuse the file. Machine word types (`U8`, `U32`, `U64`, `I64`, `WBool`, and `Opt`) are accepted as first-order data types on `run` params. A `run` param at the head of a side is a call of the entry file's module, `global.lib.p ()` for `lib.muro`. An `evidence` param is not a call and not a candidate.

`--imports` collects the same files the ExUnit flag collects. Every call in that file names the entry file's module. It is an error with any backend other than `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test`: `--imports is only valid with --backend exunit, --backend pytest, --backend rust-test, --backend csharp-test, or --backend fsharp-test`.

## Manifest

An F# test entry omits `module` (setting `module` on an `:fsharp_test` entry is an error; use `namespace` instead). The target ends with `.fs`. `impl:` is an F# module name, not an alias, not a Python module, and not a C# type. `namespace:` is an optional F# namespace name (`namespace = "Acme.Billing"` in `muro.toml`). `imports:` is the boolean the ExUnit entry takes. The header comment is `//`, the same mark as a C# test file. The second provenance line reads `// Do not edit; change the .muro file and run mix muro.gen.` even in `muro.toml` projects for header compatibility across backends; projects using the standalone binary run `muro gen`. The emitter outputs default Fantomas 6 and 7 formatting directly, so running `fantomas` with default settings leaves the target unchanged. Projects with custom `.editorconfig` Fantomas settings should exclude generated `.fs` targets via `.fantomasignore`. Commit generated `.fs` targets with LF line endings and without a UTF-8 BOM (for example, `*.fs text eol=lf` in `.gitattributes` on Windows). The `Skip` argument sits in the body, so `mix muro.gen --check` reports a stale target when the skipped set changes. After `written` or `unchanged`, one `skipped <target>: <name> (<file>:<line>): <reason>` line is printed per skip. `--check` does not print those lines.

```elixir
[
  muro: "0.28.33",
  modules: [
    {"priv/muro/rounding.muro", "test/rounding_test.fs",
     [kind: :fsharp_test, impl: "Host.Rounding", namespace: "Acme.Billing"]}
  ]
]
```

In `muro.toml` the same entry is `backend = "fsharp-test"`, `impl = "Host.Rounding"`, optional `namespace = "Acme.Billing"`, and `target` ending in `.fs`. `module` is omitted.

In an F# xUnit v2 `.fsproj` that sets `<GenerateProgramFile>false</GenerateProgramFile>` (the default `dotnet new xunit -lang F#` template), place generated `.fs` files after any host `.fs` files they call and before `Program.fs`; omitting `Program.fs` while `<GenerateProgramFile>false</GenerateProgramFile>` is set fails `-warnaserror` with `FS0988`, while xUnit v3 needs no `Program.fs`. For additional editor and test-runner integration notes (such as SharpLSP `DisplayName` parsing and `muro check --json` details), see [Editor and test-runner integration notes](check-json.md#editor-and-test-runner-integration-notes).
