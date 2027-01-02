---
title: Verilog
slug: verilog
order: 38
summary: Synthesizable combinational Verilog-2001 modules from checked Muro books (Slice 1). Parameters and results over WBool, U8, U32, U64, I64, all-nullary data, Opt, pairs, non-recursive single-constructor records or unboxed data, and statically sized vectors. Everything outside the fragment is refused by name.
---

# Verilog

`muro emit path.muro --backend verilog` checks the book and writes `<stem>.v` beside it, printing the written path. Each exported `run` becomes one combinational Verilog-2001 module in dependency order, callee before caller.

```sh
muro emit examples/verilog_alu.muro --backend verilog
```

```sh
muro emit path.muro --backend verilog --explain
```

`Muro.emit_verilog/2` writes the same file and returns `{:ok, [path]}`. On a refusal it returns `{:error, message}` and writes nothing. Passing `explain: true` (or `--explain` on the CLI) lists every refused exported `run` in book order instead of stopping at the first, and writes nothing when any run is refused. This backend is not a `muro gen` kind; a manifest does not name it.

Both `--backend verilog` and `--backend v` write `<stem>.v` beside the book, so avoid running both on the same path without moving the output between runs.

The Verilog backend is trusted generated code, covered by emit tests. There is no verified compilation.

## Scope (Slice 1)

This backend emits combinational Verilog-2001 modules (`wire` and `assign` only, wrapped in `` `default_nettype none `` and `` `default_nettype wire ``) with no `reg` or `always` blocks. Spec, evidence, doc strings, and erased arguments and fields are omitted.

A module has one input port per live parameter (in declaration order) and one output port `muro_out`. Plain identifiers keep single underscores and fold hyphens to `_`. Names that contain `__`, collide with Verilog-2001 or SystemVerilog reserved words or `muro_out`, or use other characters fall back to injective `z`-escaping (with `_k` on reserved words), and colliding module or port names gain numeric suffixes (`_2`, `_3`, ...) so distinct Muro names do not collide.

### Supported types and bit layouts

All compound types flatten into one packed bit vector, MSB-first:

| Muro type | Bit width | Packed layout |
| --- | --- | --- |
| `WBool` | 1 | `1'b1` for `wtrue`, `1'b0` for `wfalse` |
| `U8` | 8 | `[7:0]` unsigned |
| `U32` | 32 | `[31:0]` unsigned |
| `U64` | 64 | `[63:0]` unsigned |
| `I64` | 64 | `[63:0]` two's complement |
| All-nullary `data` (`k` constructors) | `max(1, ceil(log2(k)))` | declaration-order tag `0 .. k-1` |
| `Opt T` | `1 + width(T)` | `{valid, payload}`: `1'b1` in the MSB for `wsome`; all zeros for `wnone` |
| `A × B` | `width(A) + width(B)` | `{a, b}` (`a` in the high bits, `b` in the low bits) |
| Non-recursive single-constructor `data` or `unboxed data` | sum of live field widths | `{f0, f1, ...}` in field order; erased fields are omitted |
| Statically sized `Vec A N` (closed `Nat` `N`) | `N * width(A)` (or 1 bit `1'b0` when `N = 0`) | `{e0, e1, ..., e_{N-1}}` (head in the high bits) |

### Supported operations

- **Literals and casts.** Word literals (`toU8`, `toU32`, `toU64`, `toI64` of a closed `Nat`), `wtrue`, `wfalse`, `wsome`, `wnone`, and casts (`asU8`, `asU32`, `asU64`, `asI64`, zero-extending on widening and taking low bits on narrowing).
- **Wrapping arithmetic and bitwise ops.** `addi`, `subi`, `muli`, `andi`, `ori`, `xori`, and `noti` on `U8`, `U32`, `U64`, and `I64`.
- **Checked arithmetic.** `addc`, `subc`, and `mulc` returning `Opt`, using unsigned overflow checks on `U8`/`U32`/`U64` and two's-complement range checks on `I64`.
- **Closed division and remainder.** `divi` and `remi` fold to an `Opt` constant when both operands are closed word literals of the same kind. The quotient truncates toward zero and the remainder takes the sign of the dividend. A zero divisor is `wnone`, and so is `I64` minimum divided by `-1`. No divider is emitted.
- **Comparisons.** `eqi`, `lti`, and `lei`, unsigned on `U8`/`U32`/`U64` and signed (`$signed`) on `I64`.
- **Total guarded shifts.** `shli` and `shri` by a closed `Nat` or by `toNat` of a word. Constant shifts lower to direct bit slices and concatenations. Dynamic shifts guard against out-of-range shift amounts instead of inheriting Verilog's shift behavior: when the shift amount is at least the operand width, `shli` and unsigned `shri` yield zero, and signed `I64` `shri` yields the replicated sign bit (`0` for non-negative, all ones for negative). Signed dynamic `shri` computes the arithmetic shift on a dedicated `wire signed [63:0]` before selecting on the range guard.
- **Pattern matching and bindings.** `let` bindings, pair destructuring, and `match` over `WBool`, `Opt`, all-nullary data, single-constructor records, and statically sized vectors lower to combinational multiplexers and wire slices.
- **Calls and static vector folds.** Calls to earlier exported runs instantiate the callee module. Calls to `run internal` or imported helpers are inlined. Structurally recursive folds over a statically sized vector (including custom length-indexed vectors and `std:gpu.muro` combinators such as `greduce`, `gmap`, `gzip`, and `gscan8` at a closed length) are fully unrolled into combinational logic.

## What is refused

Everything outside Slice 1 is refused by name (`verilog:scope: run <name>: <reason>`) and never approximated. Refused forms include:

- `F32` types, literals, and operators, and `Tensor` (`addt`, `packI`)
- `String`, `Bytes`, dynamic `Slice`, and `Buf` (flat buffers)
- `Nat`, `Unit`, `Atom`, `Empty`, and `Stream` (`ν`, `unfold`, `uncons`, `head`, `tail`)
- Runtime `toNat` outside a shift amount (or casting to another word)
- Heap-allocating data types: recursive data (such as `List`) and multi-constructor data with fields
- Indexed data types outside uniform statically sized `Nat`-indexed vectors
- Closures: higher-order parameters, function-valued compounds, partial constructor applications, or branching over functions
- Unbounded, mutual, or data-dependent recursion, and non-static vector lengths
- `divi` and `remi` unless both operands are closed word literals of the same kind. A variable dividend with a literal divisor, and two variables, are refused and never approximated
- Books with no exported `run` (`verilog:scope: <stem>.muro has no exported run to emit`)
- `may fail` (`c:mayfail`)

## Example and tests

`examples/verilog_alu.muro` exercises an all-nullary opcode enum (`AluOp`), a 32-bit combinational ALU with guarded shifts (`alu32`), an `unboxed data` record (`TaggedWord`) returned by a caller that instantiates `alu32` (`aluTagged`), a signed 64-bit arithmetic right shift (`signedShift`), checked addition (`safeAdd32`), `Opt` matching (`unwrapOr`), pair swapping (`swapPair`), and an unrolled 4-lane vector reduction (`sum4`), alongside checked `evidence` equations that are omitted from the `.v` output.

`test/muro_emit_verilog_test.exs` covers golden fixtures, refusals, `--explain`, and bit-for-bit differential checks against `Muro.IR.Eval` (and the Elixir evaluator for polymorphic `std:gpu.muro` folds) across boundary values (`0`, `2^w - 1`, `INT64_MIN`, `INT64_MAX`, and shift amounts at and past the operand width). Closed `divi` and `remi` are checked the same way, including `INT64_MIN / -1` as `wnone`. Checked `addc`, `subc`, and `mulc` on `U64` are checked the same way, including overflow to `wnone`. The Elixir CI job installs `iverilog` (which provides `vvp`), `verilator`, and `yosys`, and sets `MURO_REQUIRE_VERILOG`, so a missing tool fails that job and the simulation, lint, and synthesis checks run there. Without the variable, the suite runs each check when that tool is on `PATH` and skips it otherwise.
