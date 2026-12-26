---
title: Check JSON
slug: check-json
order: 38
summary: muro check --json writes one JSON document. The schema is muro.check/v1. Each declaration has a status and the source range the parser recorded. A definition may include doc, equation, and refutes.
---

# Check JSON

`muro check --json` writes one JSON document on standard output and leaves standard error empty. The schema name is `muro.check/v1`. A later shape uses a new name. The name is independent of the package version.

```
muro check --json [path.muro ...]
muro check --json --fuel N [path.muro ...]
mix muro.check --json path.muro
```

`--fuel` applies. The default is 2000, and the same bound applies to every file. `--json` does not combine with `--expect-refused` or `--against`. That misuse is a usage error, the same channel as an unknown flag, and the text is `--json does not combine with --expect-refused or --against`. It is not a JSON document. `--fuel 0` and a negative integer, such as `--fuel -3`, are `--fuel must be a positive integer`. A `--fuel` value that is not an integer, such as `--fuel abc`, is an unknown option. The text begins with `unknown option`. That check is reported first.

Exit codes are the exit codes of `muro check` without `--json`. A book the checker accepts exits 0. A book the checker refuses exits 1. The `status` field follows the rules below. An axiom can be `unknown` on exit 0. A hole, out of fuel, and a `--max-states` state-space cutoff are `unknown` on exit 1. The executable skips its update-check stderr notice when `--json` is passed.

The document is one JSON value and a trailing newline. Read keys by name. `JSON.encode!/1` writes object keys in the order this Elixir version iterates those strings.

No path checks the built-in book. Several paths are one document, files in the order given, standard error empty, exit 1 when any book is refused.

The books in `test/fixtures/check-json/` are the ones an external adapter runs. The plain command, without `--json`, prints the same text as before this flag.

## Document

`schema` is `muro.check/v1`. `version` is the muro version that ran, the text `mix muro --version` prints after `Muro v`. `files` is one object per book.

A file object has `path`, `version`, `status`, `diagnostics`, `definitions`, and `docs`.

`path` is the path as given on the command. The built-in book has `path` null. `version` is the same version as the document. `definitions` lists the entry book's declarations in source order. An `import` is omitted. Prelude definitions are omitted. `diagnostics` holds the messages that are not attached to one of those declarations.

`status` for a file is `failed` when any definition is `failed`, or a diagnostic is a definite error. Otherwise it is `unknown` when any definition is `unknown`, or a diagnostic is out of fuel, a `--max-states` cutoff, or an unsolved hole, or the checker refused the book. Otherwise it is `proved`. A definite error is a diagnostic whose text contains none of `out of fuel`, `reachable states; the search stopped`, or `unsolved hole`.

## Definition

A definition object has `name`, `kind`, `status`, `range`, `messages`, `reason`, and `parties`. It may also have `doc`, `equation`, and `refutes`. A key that does not apply is absent. It is not null.

`name` is the declaration name, or null when the declaration has none. `kind` is `spec`, `run`, or `evidence` for a definition. `run internal` is `run`. Every other declaration uses the parser's kind atom: `data`, `session`, `conform`, `meet`, `choreography`, `family`, `axiom`, and the rest as recorded. A session is `session`.

`messages` is an array. Each message has `severity`, `text`, and `range`. A checker message has severity `error`. An axiom-dependency note has severity `info`. `text` is the checker's message after the leading `file:line:col:` prefix.

`parties` is null, or an array of `{name, side, range}`.

`reason` is null, or a string.

`proved` means the checker accepted the declaration, the declaration is not an axiom, and the checker did not record that this name depends on an axiom. A `run` or a `spec` the checker accepts is `proved`.

`failed` means the checker refused the declaration. A type error, a meeting that diverged, a choreography whose branches disagree, and a `run` that depends on an axiom are `failed`. That `run` is `failed` whether or not another declaration fails.

`unknown` is one of these, in this order:

- The book was refused before each declaration was judged. `reason` is `not checked`. A parsed declaration is still listed. A parse error and a missing file list no declarations.
- A message contains `out of fuel`. `reason` is that message's text.
- A message contains `reachable states; the search stopped` (the `--max-states` bound). `reason` is that message's text.
- A message contains `unsolved hole`. `reason` is `unsolved hole`.
- The declaration is an axiom the checker accepted. `reason` is `axiom`.
- The checker recorded `<name>: depends on <File.axiom>` for this name. `reason` is that line, and the messages gain an `info` message with the same text and the declaration's range. The line is recorded for an accepted declaration even when another declaration fails. An accepted declaration that depends on an axiom is `unknown`. The plain command prints these lines only when the book is accepted.

A `run` that depends on an axiom is `failed`. The message contains `a run depends on`.

## Doc

`doc` is the text of a `doc` clause in this file that names this definition. The clause is `doc <name> "<one line>"`. The string is one line and is not interpolated. A line break is LF, CR, U+0085, U+2028, or U+2029, raw or as any `\u{…}` spelling. The page is [Terms](language.md#the-book). The key is absent when this file does not document the name. A second clause for the same name refuses the book. The definition still carries the first text, and both clauses are errors.

`docs` is an array on the file. It lists the `doc` clauses written in the entry file whose name is defined in another file, or in the prelude. Each object has `name`, `book`, and `text`, in that order when this Elixir version writes the object. `book` is `prelude` for a prelude name, the `std:` id for a standard-library file, or the defining file's path relative to the working directory. A clause written in an imported file is not an entry of the importer. It appears when that file is the one checked. The array is present when it is empty. A name that is not a definition is a diagnostic, and it is not an entry. A later clause for a name already listed does not replace the first text.

The clause is erased. The plain command does not print it. Every code backend emits the same code without the clause, apart from the book hash in the headers of the equation test backends.

## Equation

`equation` is present when the definition's type is `{f args ≡ c : T}` and the body is `refl`. `f` is a defined `run` function applied to at least one argument. Each argument, and `c`, is a closed literal. A literal is a natural number, which is a JSON number, or `true` or `false`, which are JSON true and false, or `tt`, which is `{"con": "tt", "args": []}`, or `suc` of a literal, which is `{"con": "suc", "args": […]}`, or a data constructor applied to literals, which is `{"con": "<name>", "args": […]}`. A constructor with no arguments has `"args": []`. The object is `fn`, `args`, and `is`. `fn` is the function's name. `args` are the arguments in order. `is` is `c`.

The field is that term as written. It is not a value the checker computed. `{plus 1 1 ≡ 2 : Nat}` has `"is": 2`. `{plus 1 1 ≡ plus 0 2 : Nat}` has no `equation`: the right side is not a literal. A type that wraps the equation in an arrow has no `equation`. A body other than `refl` has no `equation`. Any other shape omits the key.

## Refutes

`refutes` is true when the type has at least one arrow and its final codomain is `Empty`, the status is `proved`, and the checker did not record `<name>: depends on <File.axiom>` for this name. `Empty` on its own has no `refutes`. An axiom is `unknown`, so it has no `refutes`. A definition that depends on an axiom is `unknown`, so it has no `refutes`. Otherwise the key is absent.

## Range

A range has `start` and `end`. Each of `start` and `end` has `line` and `column`. Both numbers are 1-based. The column is the byte offset within the line, plus one. It counts bytes. It is the column `muro check` already prints.

`end` is exclusive: the first byte the parser did not consume, converted with `Muro.Print.byte_to_pos/2`. When that byte is past a file that ends in a newline, `end` is column 1 of the following line. The plain checker's `offset_to_loc/2` reports the end of such a file as the end of the last line. A declaration range uses `byte_to_pos/2`.

The range is the parser's extent, the same span the visual explorer treats as `[start, stop)`. Looking ahead for arguments can consume the blank line after the declaration, so `end` can be the first byte of the next declaration. In `test/fixtures/check-json/mismatch.muro`, `closed` is the session on line 3 and its range ends at line 5, column 1.

A declaration with no extent has `range` null. The built-in book has no source in this document, so every range on it is null.

A message range is the checker's point: `start` is the line and column named in the message, and `end` is null. Two spans are wider. When the message contains `LINE:COL: unsolved hole` and the byte at that position is `?`, the range is that one byte and `end` is the next byte. An axiom-dependency note uses the declaration's range.

A file diagnostic for this file is that same point, `end` null, and `path` null. A parse error is one of these. Its point is the checker's, including the trailing-newline adjustment of `offset_to_loc/2`. A missing file has `range` null. The text is `missing file` and the path as given.

A failure whose name is a prelude declaration has `path` `prelude` and the range of that declaration in the prelude source. `prelude` is that sentinel, not a filesystem path. Those diagnostics follow the order of the declarations in the prelude. The plain checker prints the same failure with the entry path and the prelude's line numbers.

A failure in another file that belongs to the joined book uses that file's path. When the source can be read, the range is the declaration's extent. Otherwise the range is the checker's point and `end` is null. `std:` names are read from the copy compiled into this executable.

An import that fails while it is loaded does not join the book. The diagnostic is a point and `end` is null, including when the imported source can be read. A missing import has `range` null. The text is `missing file` followed by that file's path. The entry book's declarations are still listed. Each one is `unknown`, and `reason` is `not checked`.

`path` on the file is the path given on the command. A relative path stays relative. A path in a diagnostic stays relative the same way, when the checker prints that file relative to the working directory.

## Parties

A `meet` whose message contains `diverged` has two parties, `side` `left` then `right`. Each range is that process declaration's extent. The message also carries the checker's point, with `end` null.

A choreography message that contains `NAME: branches` lists each such name once, in the order the names appear. The name is a role from the declaration. It is one identifier, the same spelling the parser accepts, so a role may contain `'` or end in `-`. A shorter role is not taken from the front of a longer one. `side` is null. The range is that role's name token on the `roles` line, the bytes of the token.

Divergence is reported on the meet. The parties are the two conforms. In `mismatch.muro` the meet is `wire`, and the parties are `left` and `right`. A session does not carry that message, and its `parties` stays null.

## What the document leaves out

Family lines, temporal lines, choreography projection lines, and `conforms to` package lines stay on the plain command. They are not fields of this document. An axiom dependency is the `reason` and the `info` message described above.

After a check the checker accepted, a name clash in the Elixir image is a file diagnostic, the outcome is refused, and the definition statuses stay as the check found them. The file status is then `failed` when that diagnostic is definite.

## Editor and test-runner integration notes

External editor adapters and test-explorer integrations (such as SharpLSP) that consume `muro check --json` alongside `--backend csharp-test` or `--backend fsharp-test` should account for five details of the documented contract:

1. **Columns are 1-based UTF-8 byte offsets, not UTF-16 code units.** Every `range.start.column` and `range.end.column` in `muro check --json` counts UTF-8 bytes within the line, starting at 1. LSP clients that expect UTF-16 code units must convert byte offsets per line (or connect to `muro lsp`, which already reports 0-based UTF-16 `Position` values). For example, in `test/fixtures/check-json/hole.muro` (`def goal : evidence {0 ≡ 0 : Nat} := ?`), `≡` takes 3 UTF-8 bytes and 1 UTF-16 code unit, so `?` is reported at 1-based byte columns `40..41`, which correspond to 1-based UTF-16 columns `38..39` (0-based LSP UTF-16 `character` `37..38`).
2. **Axiom-dependent books exit 0 with `file.status` `"unknown"`.** When a book checks cleanly but declares an `axiom` or has an accepted definition that depends on one (for example `test/fixtures/check-json/doc_axiom.muro`), `muro check --json` exits `0` while reporting `file.status = "unknown"`, with `reason = "axiom"` on the axiom declaration and `reason = "<name>: depends on <File.axiom>"` (such as `"via-axiom: depends on doc_axiom.gap"`) on dependent definitions. Adapters must always inspect the JSON `status` and `reason` fields even on exit `0`.
3. **Derive missing-evidence states from `definitions`, not `file.status`.** A book with only `run` or `spec` definitions and no `evidence` definitions (such as `test/fixtures/check-json/proved.muro`) exits `0` with `file.status = "proved"`. An adapter that reports a `MissingEvidence` state should derive it from the absence of any entry in `definitions` with `kind == "evidence"`, not from `file.status`.
4. **Parse xUnit `DisplayName` from the right.** C# and F# test files set `DisplayName = "<file>:<line> <def>"`. Because `<file>` can contain spaces (or colons in host paths), while `<def>` contains no spaces and `<line>` is decimal digits, parse `DisplayName` by splitting on the last space to extract `<def>`, then splitting the left side on the last `:` to extract `<file>` and `<line>`.
5. **F# xUnit `.fsproj` compilation order (`FS0988`).** F# compiles files strictly top-to-bottom. In an xUnit v2 `.fsproj` with `<GenerateProgramFile>false</GenerateProgramFile>` (the default `dotnet new xunit -lang F#` template), generated `.fs` test files must be listed after any host `.fs` files they reference and before `Program.fs`. Omitting `Program.fs` while `<GenerateProgramFile>false</GenerateProgramFile>` is set leaves a generated test module as the final file and fails `-warnaserror` with `FS0988: Main module of program is empty`; placing a generated file after `Program.fs` fails with `FS0222`. Projects using xUnit v3 (`xunit.v3`) supply their own entry point and need no `Program.fs`.

## Fixtures

`test/fixtures/check-json/README.md` names each book and the result. `proved.muro` exits 0 and `ok` is `proved`. `failed.muro` exits 1 and `bad` is `failed`. `hole.muro` exits 1 and `goal` is `unknown` with reason `unsolved hole`. `fuel.muro` exits 0 at the default fuel, and `muro check --json --fuel 1` exits 1 with both definitions `unknown`. `mismatch.muro` exits 1: `wire` names both conforms, and `untold` names `alice` and `bob` on the `roles` line. `parse.muro` exits 1 with one diagnostic and no definitions. `slow.muro` spends the default fuel on `slow` and exits 1 with that definition `unknown`. The fuel bound stops the walk, and the command then exits.

`doc_term.muro` documents the local run `unit`. Exit 0. `unit` carries that `doc`. `floor` does not. `docs` is empty.

`doc_catalogue.muro` imports that file and documents `floor`. Exit 0. `definitions` is empty. `docs` names `floor`, the defining book, and the text.

`doc_unknown.muro` documents a name that is not in scope. Exit 1. One diagnostic, `doc missing: not a definition in scope`. `docs` is empty.

`doc_twice.muro` documents `unit` twice. Exit 1. `unit` is `failed`, its `doc` is the first sentence, and both clauses are messages.

`doc_again.muro` imports `doc_term.muro` and documents `unit`, which that file already documents. Exit 1. The two diagnostics name both clauses. `docs` carries this file's sentence and the defining book.

`doc_break.muro` puts a newline in the string. Exit 1. One diagnostic, `a doc is one line`.

`doc_eq.muro` exits 0. `g-small` has a `doc` and an `equation` whose `is` is the constructor `refused`. `g-lim` has an `equation` whose `is` is `limited` applied to `3`. `g-plus` has an `equation` whose `is` is `2`. `g-pred` has an `equation` whose argument is `suc` of `0`. `g-bool` has an `equation` whose argument is false and whose `is` is true. `not-literal` is `proved` and has no `equation`. `clash` is `proved` and has `refutes` true.

`doc_axiom.muro` exits 0. `gap` is an axiom. `via-axiom` depends on it and is `unknown`. Neither has `refutes`. The file status is `unknown`.
