---
title: Zig
slug: zig
order: 18
summary: Closed run definitions as a standalone Zig file (--backend zig), integrated via muro.toml and muro gen. Repr codecs and sessions are not emitted.
---

# Zig

In brief: `muro emit path.muro --backend zig` (or `mix muro.emit path.muro --backend zig`) writes `<name>.zig` next to the book containing the book's closed `run` definitions and data types.

## Quick start

Emit a standalone Zig file:

```
muro emit path.muro --backend zig
```

To manage generated Zig files in a Zig project, add `muro.toml` at the project root and run `muro gen`:

```toml
muro = "0.29.58"
backend = "zig"

[[modules]]
book = "muro/rounding.muro"
target = "src/rounding.zig"
```

Run `muro gen --check` in CI to verify the generated `.zig` files match the books. See [The executable](binary.md).

## What is emitted

`--backend zig` writes `<name>.zig` next to the file and prints that path. It prints the same closed run as the C backend. `run internal` is a private function. `Nat` is a `u64`. User data are tagged unions. A fieldless constructor is one static value. `match` on `Nat` tests zero. `match` on declared data is `switch`. `match` on `WBool` tests the `u8` against 0. `match` on `Opt` is `if (o) |v|`, and an unused payload is `|_`. `wsome` of ordinary data is that optional. A `match` whose result is `muro__slice` is that struct. Neither word match allocates. A stream is a seed, an environment, and a step. A lambda applied on the spot is a local. `half(4)` is `2` and `plus(2, 3)` is `5`, the same integers the Nat NIF returns. A term the C backend refuses is refused here, with the same reason, including an unboxed value in a pair, a stream, or an `Opt` (`c:unboxed: run <name>: <reason>`). An unboxed product is the union, passed by value. Its constructor returns the value and does not call `create`. `Bytes` and `Slice` are `muro__slice`, an `extern struct` of `[*]const u8` and `usize`, passed by value. The layout is the C layout. A literal is a function-local struct whose bytes have static storage. A sub-slice is pointer arithmetic. Concatenation allocates once through `muro__allocator` and can return an error. The other octet operations do not. A string is `muro__str`, that same `extern struct` with its own type. `n` counts UTF-8 octets. `strLen` counts scalars by walking lead bytes and assumes well-formed UTF-8: a string muro emits always is, and a malformed host string may be miscounted. `strCat` allocates once through `muro__allocator`. `strBytes` is that pointer and length as a `muro__slice`.

A function takes `muro__allocator` first only if it allocates, directly or through a call; a function without it returns a plain type; a function with it returns an error union. The caller of a function that allocates can pass a `muro__std.heap.ArenaAllocator` and reset it. A stream step is called through `muro__Step`, so every stream step takes the allocator and returns `anyerror!*const muro__Pair`, because `uncons` does not know which step it calls. A fold step is a direct call and follows the same rule as a run. Checked `Nat` arithmetic still panics with `muro Nat overflow`. `muro__from_u64` is the integer. `muro__to_u64` reads it back. Identifiers use the same split as the C text. A source spelling contains no `__`. It gains `_k` when the encoding is a Zig keyword, a primitive such as `u64`, `bool`, `type`, or `anyopaque`, or a width such as `u8`, and a numeric suffix when that spelling is already taken. Zig has no path for a primitive, so the spelling is what keeps `u64` in scope. A binder is claimed against every name visible in its scope, including type names. A helper, a step, a constructor argument, or a temporary is `muro__` plus a tag, so a suffix cannot move it into the source spellings. A binder hidden by a later binder in the same pattern is discarded.

The text is Zig 0.15. `zig` translates it. There is no verified compilation. After the proved fragment, tests and trust take over.

`gfold2` runs from `std:gpu.muro` lower to nested `while` loops over `Vec` in `j = 0..n - 1` order with `f32` bit helpers matching `Muro.F32` (canonical NaN `0x7FC00000`, signed-zero `fmin`/`fmax`, and binary64 `@sqrt` for `frsqrt`). Other `F32` operator runs follow the refusal rules in [Machine numbers](machine.md#f32-and-tensor).

## Limits

- Repr codecs (`repr` declarations) are not emitted by `--backend zig`.
- Sessions, choreographies, and keyed families are not emitted by `--backend zig`.
- A meeting that marks a party `may fail` is refused with `c:mayfail`.
- `spec` and `evidence` definitions are erased and omitted from the emitted file.

## Related pages

- [The executable](binary.md) for `muro.toml` and `muro gen`.
- [Emit](emit.md) for the backend overview and shared rules.
