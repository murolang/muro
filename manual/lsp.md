---
title: Language server
slug: lsp
order: 39
summary: muro lsp starts a stdio Language Server Protocol server backed by Muro's parser, import loader, and checker, providing diagnostics, hover, document symbols, and go to definition.
---

# Language server

`muro lsp` starts a Language Server Protocol (LSP) server over standard input and standard output using `Content-Length` framed JSON-RPC 2.0 messages.

```
muro lsp [--fuel N] [--debounce MS]
mix muro.lsp [--fuel N] [--debounce MS]
```

The server runs Muro's real parser (`Muro.Parser`), import loader (`Muro.Load`), checker (`Muro.Check`), and surface printer (`Muro.Print`). Diagnostics, hover types, document outlines, and navigation come from the same pipeline as `muro check`.

## Options

- `--fuel N`: checker reduction fuel bound for each definition (default `2000`). Must be a positive integer.
- `--debounce MS`: milliseconds to wait after `textDocument/didChange` before re-checking the buffer (default `150`). `0` checks every edit immediately.

## Capabilities

- **Diagnostics (`textDocument/publishDiagnostics`)**:
  - Published immediately on `textDocument/didOpen` and `textDocument/didSave`, and after the debounce window on `textDocument/didChange`. Cleared on `textDocument/didClose`.
  - Unsaved buffers are checked directly from their in-memory text. Unsaved overlays apply to relative file imports: when an imported file is also open, its unsaved buffer is used, and dependent open buffers re-check when it changes. A `std:` import uses the embedded standard-library book. A `pkg:` import uses the locked file under `muro_deps/`. Other name resolution matches `muro check`.
  - Reports every failing declaration (matching `Muro.Load.diagnose/2` and `muro check`) plus parse errors, duplicate names, import errors, and unsupplied params.
  - `out of fuel` is reported as a warning (`severity: 2`, `code: "out-of-fuel"`) rather than a type error, matching `muro check`.
  - Unsolved holes (`?`) point directly to the `?` token (`code: "unsolved-hole"`) with the expected type and local context from `Muro.Print.hole_message/4`.
  - Includes `relatedInformation` when the checker identifies related locations: diverging parties of a `meet`, disagreeing roles of a `choreography`, conflicting `duplicate name` or `doc` declarations, axioms reached by a `run`, and errors in imported or prelude files.
- **Hover (`textDocument/hover`)**:
  - Shows the declared type of definitions (`def`, `axiom`, `param`), data types, constructors, and local binders (`Π`, `λ`, `match`, `let`, `rewrite`, `ν`, and data/session parameters), printed with `Muro.Print`.
  - Shows open hole obligations (`expected` and `context`) when hovering over `?`.
  - Shows `doc` text, axiom dependencies, and refusal explanations for declarations that failed checking.
- **Document symbols (`textDocument/documentSymbol`)**:
  - Lists the book's declarations (`def`, `data` with constructors as children, `axiom`, `param`, `session`, `conform`, `meet`, `family` with rules as children, `temporal`, `choreography`, `repr`, `talk`, `endpoint`, `place`, `scheme`, `read`, `prefix`, `seat`, `link`, `move`, `contract`) with their source and selection ranges.
- **Go to definition (`textDocument/definition`)**:
  - Navigates to local binders, local declarations and constructors, declarations and constructors in local relative and `pkg:*` imports, `std:*` library declarations, `prelude` declarations, and `import "..."` target files.
  - Embedded `std:*` and `prelude` sources resolve to readable `.muro` files on disk (using matching checkout files when present, or a temporary cache copy) so any LSP client can open them.

## Position encoding and robustness

- Negotiates UTF-16 code units by default (or UTF-8 if the client advertises only `"utf-8"`), converting Muro's UTF-8 byte offsets accurately on lines containing Unicode symbols such as `Π`, `λ`, `→`, and `≡`.
- Advertises incremental synchronization (`textDocumentSync.change` is 2, `TextDocumentSyncKind.Incremental`). Ranged `textDocument/didChange` edits and a full-document change are both accepted.
- Documents that fail to parse do not crash the server; parse errors are published as diagnostics and recovery happens automatically on the next valid edit.

## Exit codes

- `0`: The client sent `shutdown` followed by `exit`, or standard input reached EOF.
- `1`: The client sent `exit` without a preceding `shutdown`, standard input framing was invalid (a header that is not UTF-8, or a `Content-Length` that is missing or not a non-negative integer), or CLI flags or arguments were invalid.
