---
title: Run
slug: run
order: 37
summary: muro run checks a book, evaluates one public run definition on literal arguments, and prints its value.
---

# Run

`muro run` checks a `.muro` file, evaluates one public `run` definition applied to literal arguments, and prints its value on standard output.

```
muro run path.muro DEF [ARGS...] [--decimal N] [--fuel N]
mix muro.run path.muro DEF [ARGS...] [--decimal N] [--fuel N]
```

The book is type-checked first (`Muro.Load.file/2`). If it does not check, `muro run` prints the checker's diagnostics on standard error, prints nothing on standard output, and exits 1. `--fuel N` sets the checker's fuel (default 2000). `out of fuel` is not acceptance.

`DEF` must name a public `run` definition in the file or its imports. `spec`, `evidence`, `data`, `axiom`, `session`, constructors, `run internal` (including prelude `plus` and `pred`), definitions taking an erased argument, and `F32` operator runs (or runs that transitively call one) are refused. Unrelated `F32` definitions elsewhere in the book do not prevent running a non-`F32` definition.

Evaluation emits `DEF` and its transitive dependencies to Elixir (`Muro.Emit.emit_module/2`), compiles the module in-process so pinned `Nat` operations (`pred`, `plus`, `times`, `max`, `min`, `minus`, `quot`, `rem`, `compare`) run as native arbitrary-precision integer arithmetic, calls `DEF` on the parsed arguments, formats the result, and unloads the temporary module. There is no verified compilation; emit's omission of `spec` and `evidence` is trusted rather than proved.

## Arguments

The number of arguments must match `DEF`'s arity. Each argument is parsed as a literal of the corresponding parameter type (after unfolding `spec` type aliases):

- `Nat`: non-negative decimal integer (`0`, `120`).
- `U8`, `U32`, `U64`: unsigned decimal integer in range (`0..255`, `0..4294967295`, `0..18446744073709551615`), or `U8#n`, `U32#n`, `U64#n`.
- `I64`: signed decimal integer in `-9223372036854775808..9223372036854775807`, or `I64#n` in the same signed range.
- `WBool`: `wtrue` or `wfalse`.
- `Opt A`: `wnone`, or `wsome <literal>` when `<literal>` is accepted for `A` (with the same range and format checks as a direct argument of type `A`), including nested forms such as `wsome (wsome 3)` and `wsome wnone`. Quote arguments containing spaces for the shell (for example `'wsome 3'`).
- `Unit`: `tt`.
- `Atom`: `:name`.
- `String`: valid UTF-8 CLI argument.
- `Bytes` and `Slice`: Muro bytes literal `b"..."` (with `\\`, `\"`, `\n`, `\r`, `\t`, and `\xHH` escapes).
- Nullary constructors of a non-indexed declared `data` type (such as `true` and `false` for `Bool`, `posS` and `negS` for `Sign`, `[]` or `nil` for `List`). Nullary constructors of indexed `data` types are not accepted.
- Rational `Rq` (`rq : Sign → Nat → Nat → Rq`): signed integer (`-5`), fraction (`3/4`, `-1/2` with positive denominator), or decimal (`1.5`, `-0.25`).
- Interval `Iv` (`pt : Rq → Iv`, `iv : Rq → Rq → Iv`): `[lo, hi]` or a single rational literal (as a point interval).

Non-literal arguments, out-of-range machine words, zero denominators, and unsupported parameter types (such as function parameters) are refused with an error naming the argument position and expected type.

## Output and `--decimal N`

Values print in Muro syntax:

- `Nat`, `U8`, `U32`, `U64` print as unsigned decimal integers; `I64` prints as a signed decimal integer.
- `WBool` prints as `wtrue` or `wfalse`; `Opt` prints as `wnone` or `wsome v`; `Unit` prints as `tt`; `Atom` prints as `:name`.
- `String` prints as a quoted Muro string `"..."`; `Bytes` and `Slice` print as `b"..."`.
- Pairs print as `(a, b)`; `List` prints as `[a, b, c]` or `[]`; other declared `data` values print as constructor applications (`just (just 7)`, `node (leaf 1) (leaf 2)`).
- Rationals (`Rq` and dyadic `Q`) print in lowest terms as `p/q`, or `p` when the reduced denominator is 1.
- Intervals (`Iv`) print as `[lo, hi]`. A point `pt r` prints as `[r, r]`.
- Streams and function values cannot be printed and are refused.

With `--decimal N` (`N >= 0`), formatting runs on the host with exact arbitrary-precision integer arithmetic:

- A rational (`Rq` or `Q`) prints to `N` decimal places, rounded half to even.
- An interval (`Iv`) prints `[lo, hi]` to `N` decimal places, rounded **outward** (lower bound rounded down toward $-\infty$, upper bound rounded up toward $+\infty$) so the printed decimal bounds enclose the exact rational interval.
- Passing `--decimal` for any other result type is refused.

## Example

```
muro run examples/half_ok.muro half 8
```

prints `4`.

```
muro run examples/ramanujan.muro ramanujanAt 120 16 160 --decimal 40
```

prints:

```
[262537412640768743.9999999999992500720049825225599919528261, 262537412640768743.9999999999992500726254822511329652764645]
```

Both ends begin `262537412640768743.99999999999925`, the lower bound is rounded down, and the upper bound is rounded up while staying strictly below `262537412640768744`.

## Exit codes

- `0`: The book checked, and `DEF` evaluated and printed its value.
- `1`: The book did not check, `DEF` is missing or not a public `run`, `DEF` takes an erased argument, an `F32` refusal applies, arity does not match, an argument is not a valid literal, the result is a stream or function that cannot be printed, `--decimal` does not apply, evaluation fails (`evaluation failed`), or a flag is invalid.
