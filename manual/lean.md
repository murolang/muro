# Lean

`muro emit path.muro --backend lean` checks the book and writes `<stem>.lean` beside it. The file needs Lean 4 core only: no Mathlib, no Lake package. `lean <stem>.lean` elaborates it.

```sh
muro emit tree.muro --backend lean
muro emit tree.muro --backend lean --namespace My.Tree
lean tree.lean
```

## What is emitted

Every definition sits in one `namespace`. Absent `--namespace`, it is the book stem in UpperCamel: `keyed-release.muro` is `KeyedRelease`. A name that is not a Lean identifier keeps its spelling between `«` and `»`, so `size-t2` is `«size-t2»`.

- A `data` type is an `inductive`. Its `Type` parameters stay. A value index and an erased field are dropped. It derives `Repr`, `BEq`, `DecidableEq`, and `Inhabited` where Lean can: a type that holds a function derives none of the first three, and a nested type derives no `DecidableEq`.
- A `run` is a `def`. Types and runs that refer to each other are one `mutual` block. Lean checks termination itself.
- `Nat` is `Nat`. `U8`, `U32`, `U64`, and `I64` are `UInt8`, `UInt32`, `UInt64`, and `Int64`, with the rules of `Muro.Word`: wrapping arithmetic, checked arithmetic as `Option`, total shifts, signed order for `I64`, and division and remainder that are `none` for a zero divisor and for the `I64` minimum by `-1`. `Bool` is `Bool`, `Opt` is `Option`, a pair is `×`, a string is `String`, and `Bytes` and `Slice` are `ByteArray`. A function value is a Lean function.
- A closed `evidence` equation `{f a ≡ b : T}`, the same equations `--backend exunit` collects, is `theorem name : f a = b := rfl`. Lean's kernel reduces both sides when the file is elaborated, so the equation is checked a second time by a separate kernel. An equation the collector skips is a comment that names the reason.

The file has no `sorry`, no `partial`, and no `unsafe`. The match of an empty type, which the book's proof makes unreachable, is `panic!`. That call needs an `Inhabited` instance of the result type: Lean will refuse the file if the type does not have one (for example a `data` type that does not derive `Inhabited`, or whose constructors do not give Lean enough to synthesize one). Spec and evidence proofs are not emitted.

## Names

Types, runs, evidence theorems, and constructor short names are claimed
against one reserved set: Lean core names, the runtime helpers, and
every unqualified identifier the emitted image itself writes (`rfl` in
`:= rfl`, `min` in a shift, `linter` in the header). The set is derived
by scanning the Lean sources and string literals under
`lib/muro/emit/lean*`, so a later helper is reserved when the backend is
recompiled. A colliding name is emitted as `base_2` (then `base_3`, …)
at every use site: a constructor named `true` or `some` becomes
`true_2` or `some_2` in the inductive, in patterns, in applications, and
in theorems. Two inductives may still share a short name (`Tree.leaf`
and `Bush.leaf`).

## What is refused

A session is `lean: session <name> is not emitted`. A choreography, a keyed family, and a temporal declaration use the same shape with `choreography`, `family`, or `temporal` in place of `session`. Use `--backend go` or `--backend fsm` for those. A stream is `lean: stream in <run>`. A run whose parameter type is a type variable is `lean: opaque in <run>`.
