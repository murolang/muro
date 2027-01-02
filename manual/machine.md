---
title: Machine numbers
slug: machine
order: 12
summary: U8, U32, U64, and I64 are fixed-width residues. F32 scalars are uninterpreted. Tensor stays Nx. Nat stays Peano in the book.
---

# Machine numbers

In brief: `U8`, `U32`, `U64`, and `I64` are fixed-width residues. Wrapping arithmetic stays inside the width. Checked arithmetic, division, and remainder return `Opt`. Comparisons return `WBool`. There is no implicit coercion. Nat stays Peano in the book. Emitted Elixir carries it as a non-negative integer. C, Rust, and Zig emit it as a checked `u64`, and so does `Nat` in the Cortex-M protocol image. A book that stays in the Nat fragment of `--backend asm` still builds a Peano chain ([Emit](emit.md#nat-as-a-host-integer)). `F32` scalars are uninterpreted constants. `Tensor` stays Nx.

## Residues

`U8` is ℕ modulo 256. `U32` is ℕ modulo 2^32. `U64` is ℕ modulo 2^64. `I64` is those same 64 bits read as two's complement. The bit pattern of −1 is 2^64−1. The bit pattern of the minimum is 2^63.

A value of one of these types is that residue, a machine integer. `toU8`, `toU32`, `toU64`, and `toI64` are total on `Nat` and reduce modulo the width. A closed numeral is that integer. A Peano numeral still reduces by its constructors. There is no kind-less `ofNat`. `toNat` returns the residue as a closed numeral, so `toNat` of `I64` −1 is 2^64−1, not a signed integer. A `match` still sees `0` and `suc`: it peels one successor from a closed numeral and does not expand the residue. Word operations and that numeral do not spend fuel in proportion to the value.

`asU8`, `asU32`, `asU64`, and `asI64` cast. A cast is the residue modulo the destination width. Narrowing keeps the low bits. Widening an unsigned word zero-extends. `U64` and `I64` are the same width, so each cast reinterprets the bits.

## Operations

Both arguments of a binary operation have the same width. A shift's amount is a `Nat`.

| Term | Meaning |
| --- | --- |
| `addi` `subi` `muli` | Wrap modulo 2^w. On `I64` this is the operation on the bits. `subi` of 0 and 1 is the all-ones word. |
| `addc` `subc` `mulc` | `Opt` of that width. `wsome` when the result fits, `wnone` when it does not. |
| `divi` `remi` | `Opt`. `wnone` when the divisor is 0. Signed `divi` and `remi` are also `wnone` for the minimum divided by −1. |
| `eqi` `lti` `lei` | `WBool`. |
| `andi` `ori` `xori` `noti` | Bitwise. `noti` of 0 is the all-ones word. |
| `shli` `shri` | Shift by a `Nat`. An amount at or past the width does not call a host shift. |

Unsigned `addc` and `mulc` succeed when the ℕ result is below 2^w. Unsigned `subc` succeeds when the second argument is at most the first. Signed `addc`, `subc`, and `mulc` succeed when the ℤ result lies in [−2^63, 2^63−1]. `addc` of the signed minimum with itself is `wnone`. `addc` of the signed maximum with 1 is `wnone`. `subc` of signed 0 and 1 is `wsome` of −1.

`divi` truncates toward zero. `remi` has the sign of the dividend.

Unsigned `lti` and `lei` compare the residues. Signed `lti` and `lei` compare the two's complement values, so `lti` of `I64` −1 and 0 is `wtrue`, and `lti` of `U8` 255 and 0 is `wfalse`.

`shli`, and an unsigned `shri`, yield 0 when the amount is at or past the width. A signed `shri` past the width yields 0 when the word is non-negative and the all-ones word when it is negative. A signed `shri` within the width is arithmetic: `shri` of −1 by 1 is −1.

`WBool` is `wtrue` or `wfalse`. `Opt A` is `wsome` or `wnone`. `wnone` is checked against an `Opt` type. `wsome t` is checked against an expected `Opt A`, and `t` is checked against `A`, including when `A` is ordinary data. Without an expected `Opt`, `wsome` still requires a word. Both are kernel types, not the library `Bool` and `Maybe`, and both are data, passed by value. `U8`, `U32`, `U64`, `I64`, `WBool`, and `Opt` of a data type are data, so `+` is allowed on them. `match` eliminates them. The arms are those constructors, in that order, with the motive written out. A closed scrutinee reduces before the arms are read.

Closed equations over these types reduce. `{addi (noti (toU8 0)) (toU8 (suc 0)) ≡ toU8 0 : U8}` is `refl`.

## Word and Nat

`wlink` is evidence. It is checked against an expected type, the way `refl` is, and a `run` term that contains it is refused. For `U8`, `U32`, and `U64`, and for `addc`, `subc`, and `mulc`, the checker accepts three statements:

- `addc a b ≡ wsome c` gives `toNat c ≡ plus (toNat a) (toNat b)`. `subc` gives the same with `minus`, and `mulc` with `times`.
- That `wsome` gives the fit. For `addc` and `mulc` the fit is `Le` of the successor of the Nat result below the modulus, 256, 2^32, or 2^64. For `subc` the fit is `Le (toNat b) (toNat a)`.
- The fit gives the `wsome`. The payload is `toU8`, `toU32`, or `toU64` of that Nat result.

`plus`, `minus`, `times`, and `Le` in those statements are the standard definitions: `plus` from the prelude, `minus` and `Le` from `std:le.muro`, and `times` from `std:word.muro`. A book that binds one of those names to a different definition is refused. The modulus is that closed numeral. `I64` is outside these statements: `toNat` of −1 is 2^64−1, so the Nat equation does not hold. Wrapping `addi`, `subi`, and `muli` are a different operation.

`import "std:word.muro"` states each of those lemmas ([Library](library.md)). A closed equation still reduces on its own. `addc` of `toU64 4294967295` and 1 is `wsome` of `toU64 4294967296`. The same pair at `U32` is `wnone`. `mulc` of `toU64 4294967296` with itself is `wnone`. The book also sums three `U64` amounts under the fit and cites the value lemma for the Nat total. `cup`, `lid`, `coffee`, `tip`, `tax`, and `subtotal` are `run internal`, and `line` and `bill` are evidence, so an import for `rem` or `quot` does not export them.

`wlink` is erased before emit. The emitters are unchanged.

## What the emitters write

C uses `uint8_t`, `uint32_t`, `uint64_t`, and `int64_t`, by value. A host passes an `int64_t`, including −1, and `lti` compares those signed values. Signed wrapping is unsigned arithmetic, cast back. Checked operations use `__builtin_add_overflow`, `__builtin_sub_overflow`, and `__builtin_mul_overflow`. A shift by a closed numeral strictly below the width is the host shift, and that arm does not test the width. An open amount, or an amount at or above the width, walks the `Nat` and takes the out-of-range arm, so a shift of 64 bits is not evaluated as a host shift. A constant `I64` `shri` in C is an arithmetic shift written with unsigned shifts and a sign mask, with no test of the sign bit. Rust and Zig use `>>`, which is arithmetic for `i64`. `divi` and `remi` test the divisor, and the signed minimum over −1, before `/` or `%`. A constant `I64` `divi` or `remi` binds both operands to locals before that operator, so `/` and `%` are not integer constant expressions. `Opt` is a struct with `tag` and `val`, tag 0 for `wnone` and tag 1 for `wsome`. An `Opt` of ordinary data is that struct, and `val` is a pointer to the data. `WBool` is `uint8_t`, 1 or 0. A `match` on `WBool` is a test of that word. A `match` on `Opt` is a test of `tag`, and the payload is `val`. Neither walks `Nat` and neither allocates.

Zig uses `u8`, `u32`, `u64`, and `i64`, with `+%`, `-%`, and `*%`. Checked operations use `@addWithOverflow`, `@subWithOverflow`, and `@mulWithOverflow`. Division uses `@divTrunc` and `@rem` after the same guards. A shift by a closed numeral strictly below the width is `<<` or `>>` with no width test. An `i64` left shift is the unsigned bit pattern. `Opt` is `?T`. `WBool` is `u8`. A `match` on `WBool` tests that byte against 0. A `match` on `Opt` is `if (o) |v|`. Neither allocates.

Rust uses `wrapping_add`, `wrapping_sub`, `wrapping_mul`, `checked_add`, `checked_sub`, `checked_mul`, `checked_div`, and `checked_rem`. A shift uses `<<` or `>>` only when the amount is below the width. A closed numeral below the width is that operator with no width test. `Opt` is `Option`. `WBool` is `bool`. A `match` on `WBool` is `true` and `false`. A `match` on `Opt` is `Some` and `None`. Neither builds an `Arc`.

Elixir emits the residue as an integer. A word operation carries a width when either operand is a word, including a literal on the right of a nested operation. `sliceLen` and `bytesLen` are `U64`. A name with no arguments carries the width of its type, and of its body when the type does not name one. `noti` and a shift read that width from their operand. `examples/word_kind.muro` is `subi (sliceLen s) (addi (sliceLen rest) (toU64 1))` and `andi n (noti mask)` where `mask : run U64 := toU64 7`. An `I64` value is that residue, not a negative integer. `toNat` of a residue is that integer, because a `Nat` is an integer there too. `Opt` is `{:some, n}` or `:none`. `WBool` is `true` or `false`. A `match` on `WBool` is those two booleans. A `match` on `Opt` is `{:some, n}` and `:none`. JavaScript emits the same boolean, and `Opt` as `{k: "some", v}` or `{k: "none"}`. A closed word is a function. A closed unsigned `U8`, `U32`, or `U64` operation is the integer literal it computes. A closed unsigned comparison is `true` or `false`. A closed unsigned `addc`, `subc`, `mulc`, `divi`, or `remi` is `:none` or `{:some, n}`. A closed unsigned `shli` or `shri` is that integer. An open unsigned value shifted by a constant amount from 1 to one less than the width is `Bitwise.bsl` or `Bitwise.bsr`, and that result is masked again when it can leave the width. A shift by 0 is the value. `I64`, a checked add, sub, or mul that is not one of those closed folds, and any other shift stay calls to `Muro.Word`. Those calls run in the host. The Mix archive checks the book and emits the module, and it does not put `Muro.Word` on the host's compile path. The host project depends on muro (`{:muro, "~> 0.29.67"}`). Without that dependency, `mix compile --warnings-as-errors` reports `Muro.Word` as undefined, and calling the emitted function raises `UndefinedFunctionError`. The OTP backend does not emit `run` bodies. Assembly emits a `Nat` run in the Nat fragment, and words, `Nat` as a checked 64-bit word, all-nullary data, `Opt` of a one-word payload, slices, and unboxed products in the zero-heap protocol fragment, and a zero-heap stepper for each session whose payloads are Nat, Bit, Unit, or all-nullary data. A `Nat` run beside a word or a slice is emitted on the protocol image. `I64` is in that protocol fragment, with the `U64` layout: two words, low then high, 8-byte aligned, result in `r0`/`r1`. `addi`, `subi`, and `muli` wrap on the bit pattern, so negation of the minimum is the minimum. `lti` and `lei` are signed, and `shri` is an arithmetic shift. `divi` and `remi` are `wnone` for a zero divisor and for the minimum over -1. The quotient truncates toward zero and the remainder takes the sign of the dividend. `addc`, `subc`, and `mulc` are `wnone` when the signed result lies outside [-2^63, 2^63-1]. A cast between `U64` and `I64` keeps the bits. `asU8` and `asU32` keep the low bits. `asI64` of `U8` or `U32` zero-extends. `toI64` of a closed `Nat` is the low 64 bits.

`Tensor`, `addt`, and `packI` are refused (`c:machine: run <name>`). Scalar `F32` runs and `F32` operators follow the table under [F32 and Tensor](#f32-and-tensor).

## An example

`examples/fnv.muro` is 32-bit FNV-1a over a list of `U8`. The list is a monomorphic `ByteList`, so the byte is stored by value and each `cons` is one cell. The offset basis is 2166136261 and the prime is 16777619, each built by `shli` and `ori` of one, because `Nat` is Peano. `hashEmpty` is the basis. `hashA` hashes the byte 97 and is 3826002220. `fnv-empty` and `fnv-a` are `refl`. `examples/fnv_slice.muro` is the same hash over a kernel `Slice`. The basis and the prime there are closed `U32` literals, and the walk does not allocate a cell per octet.

## F32 and Tensor

`F32` is a scalar type. A literal is `f32` followed by a decimal. The bits are the binary32 round-to-nearest-even value of that decimal. `f32 -0.0` is a different term from `f32 0.0`. A bare name `f32` is an identifier. Two source decimals that round to the same bits are the same term. The operators are `fneg`, `frsqrt`, `fadd`, `fsub`, `fmul`, `fdiv`, `fmin`, and `fmax`, which return `F32`, and `flt` and `fle`, which return `WBool`. They are uninterpreted in the checker. A term converts with the same operator and the same arguments, and no float law is assumed. `{fadd a b ≡ fadd b a : F32}` is not proved by conversion. The checker refuses an identity at `F32` or `Tensor F32` (`kernel identity is not defined on F32`). `⇒-idt` allows a well-formed identity at `F32`. Soundness is `check-sound`: `ok`, on a fragment term, over a `GoodSig`, yields `Chk`: `chk` (a derivation of the checked term), `chk′` (a derivation of a different term; the only constructor is `chk′ (⇐-conv D ≈-refl)` in `inferConv-sound`, the image of an `inf′`. `infer-sound` does build `inf′`, and only for a pair whose component is `inf′`), or `miss` (a premise is not at the type its rule requires). See [How we know the checker is right](proofs.md).

An operator run is a `run` whose type or body contains one of those operators or a literal `f32`. The refusal line is one shape, from `Muro.Emit.F32Refuse.line/2`:

```
<prefix>machine in <def> (<op>)
```

`<def>` is the run. `<op>` is the operator, and a literal is `f32`. The prefix is `c:` for C, Rust, Rattle, Zig, JavaScript, Elixir, and the NIF, `go: ` for Go, `lean: ` for Lean, `v: ` for V, `haskell: ` for Haskell, `asm: ` for assembly, and `mbi:` for an MBI image. Examples: `c:machine in saxpy (fadd)`, `go: machine in saxpy (fadd)`, `haskell: machine in saxpy (fadd)`, `asm: machine in saxpy (fadd)`, `mbi:machine in saxpy (fadd)`. Python does not use that line. It refuses the whole book. The message is `c:machine in <def> (F32)` for a parameter, a result, or an operator of type `F32`, because the elaborator refuses the type `F32` and the reported construct is `F32`. Nothing is written.

A comment uses that same text. C wraps it in `/* */`, Elixir in `#`, Lean and Haskell in `--`, assembly in `@`, and the others in `//`.

A run is carried when its declaring file also declares a session, a choreography, a keyed family, a data type, or a `repr`. The file is that declaration's `:file`. A missing file matches nothing, including another missing file. An imported declaration carries only the file it was declared in. `carry?/1` is true when the book has at least one operator run and every one of them is carried by its own file.

| Backend | Scalar `F32` and operator runs | Why |
| --- | --- | --- |
| `c`, `rust` | Emits scalar `F32` runs (type `F32`, literals `f32`, and all ten operators `fneg`, `frsqrt`, `fadd`, `fsub`, `fmul`, `fdiv`, `fmin`, `fmax`, `flt`, `fle`) and `gfold2` runs (from `std:gpu.muro`), tested bit-exact against `Muro.F32` and `Muro.IR.Eval` (canonical NaN `0x7FC00000`, signed-zero `fmin`/`fmax`, binary64-rounded `frsqrt`). C emits `float` with `#error` on `__FAST_MATH__` / `__FINITE_MATH_ONLY__`, FP contraction disabled (`#pragma STDC FP_CONTRACT OFF` / `#pragma GCC optimize("fp-contract=off")`), round-to-nearest-even, and no `<math.h>` or `-lm` dependency. Rust emits `f32` (`Copy`) reusing the `Muro.F32`-exact helpers with zero heap allocation in scalar `F32` runs. Unapplied GPU lambdas (such as `gzip` / `gmap` in `examples/gpu_f32_kernels.muro`) are refused with `c:lambda: run <name>`, and `Tensor F32`, `addt`, and `packI` stay refused with `c:machine: run <name>`. | Real-time scalar DSP and portable `gfold2` runs share one bit-exact IEEE-754 semantics with no heap allocation in scalar hot loops. |
| `asm` | Emits scalar `F32` runs (type `F32`, literals `f32`, and all ten operators) on FPU targets (`--asm-cpu cortex-m4f` and `--asm-cpu cortex-m7`, VFPv4-SP `fpv4-sp-d16`, hard-float ABI in `s0`-`s15`, callee-saved `s16`-`s31`), tested bit-exact against `Muro.F32` and `Muro.IR.Eval` on QEMU (`mps2-an386` and `mps2-an500`) with canonical NaN `0x7FC00000`, signed-zero `fmin`/`fmax`, and binary64-rounded `frsqrt` via a standalone integer helper without double-precision VFP instructions. Targets without an FPU (`cortex-m0`, the default, and `cortex-m4`) cleanly refuse scalar `F32` runs with `asm:scope: run <name>: ... (target <cpu> has no FPU; use --asm-cpu cortex-m4f or cortex-m7)` and do not link a soft-float library. Unapplied GPU lambdas (including `gfold2`) stay refused with `c:lambda: run <name>`, and `Tensor F32` stays refused with `c:machine: run <name>`. | Hard-float VFPv4-SP runs scalar DSP with zero heap allocation on Cortex-M4F and Cortex-M7, while non-FPU targets fail cleanly instead of pulling in soft-float helpers. |
| `zig`, `js`, `go` | Lowers a `gfold2` run (from `std:gpu.muro`) and inlines its scalar helpers into nested CPU loops over `i` and `j` from 0 through `n - 1` matching the `Muro.F32` bit reference. Every other F32 operator run refuses with the line when not carried; when carried, that run is dropped, the line is a comment, and the rest of the file (including lowered `gfold2` runs) is emitted. A kept non-`gfold2` run that calls a dropped operator run is refused with the line, and `<def>` is the caller. | Portable `gfold2` runs match WGSL's `j` order and `Muro.F32` bits while keeping standalone F32 operators refused outside `gfold2` on these targets. |
| `rattle`, `lean`, `haskell`, `v`, `cobol` | Refuses with the line when the run is not carried (including `gfold2`). When it is carried, the run is dropped, the line is a comment, and the rest of the file is emitted. A kept run that calls a dropped operator run is refused with the line, and `<def>` is the caller. | The image would be a call of a function the file does not define, and these backends do not emit F32 arithmetic or `gfold2`. |
| `nif` | `Muro.emit_c/2` emits C (including scalar `F32` runs) and builds the NIF wrapper for exported `Nat` runs in the same book. A direct call to `Muro.Emit.F32Refuse.prepare(book, :nif)` still refuses an uncarried `F32` operator run with the `c:` line (and drops a carried run to a comment). | The NIF image wraps exported `Nat` runs on top of the C image rather than exporting `F32` runs as NIFs, while direct `:nif` calls to `F32Refuse` still use the `c:` refusal line. |
| `elixir` | Lowers a `gfold2` run into nested loops calling `Muro.F32` (and inlines `run internal` helpers used only by `gfold2`). Omits every other F32 operator run with the comment `# c:machine in <def> (<op>)`. A kept non-`gfold2` run that calls a dropped operator run is an error with that line, and `<def>` is the caller. `emit_file` returns the error. `emit_module` returns a comment-only module. | `gfold2` runs execute directly against `Muro.F32`. Other operator runs stay commented out so Elixir does not emit a live call to a missing operator. |
| `mbi` | Refuses every exported operator run with the line, whether or not the file carries it. A caller is the same line, and `<def>` is the caller. Several such runs are joined by newlines. Erasing one operator term, apart from a book, is the bare reason `machine`. | The image has no float constructor. |
| `wgsl` | Emits the operators inside `gmap`, `gzip`, `ggen`, a simple `ggatherf`, and `gfold2`. A literal is `bitcast<f32>` of the stored bits. `gfold2` is a sequential loop, `j` from 0 to `n - 1`. A lambda applied in that step, including a fully applied curried lambda, is a WGSL `let`. Each argument of that lambda is compiled outside the new binders. A let that would hide a predeclared name is freshened. Scalar fields that would share a name are freshened in source order. `greduce` of `F32` is the comment `greduce is outside the F32 fragment`. `gscan` of `F32` is `gscan is outside the F32 fragment`. | This is the image that runs the operator. `gscan` takes `Monoid U32`, so a book that checks cannot apply it at `F32`. The `gscan` comment is locked by a synthetic kernel. See [GPU](gpu.md). |
| `otp`, `node`, `family-json`, `mermaid` | Succeeds, and the operator run is absent from the output. | These images are sessions, monitors, dispatchers, or the hold graph. They do not emit run bodies. |
| `exunit`, `pytest`, `rust-test`, `csharp-test`, `fsharp-test` | Succeeds. A closed equation whose normal form is an F32 operator or the type `F32` is skipped, with `<side> normal form is a machine term`. The suite is still written. | The suite tests closed equations. It does not emit the run. |
| `python` | Refuses the book. The line is `c:machine in <def> (F32)`. Nothing is written. | The elaborator refuses the type `F32` on a parameter or a result, and the reported construct is `F32`. A data declaration in the same file does not carry the run. |
| `bend` | Refuses the book. The message is `bend: unsupported F32 in <name>`. A carried run is refused the same way. Nothing is written. | Bend's `F32` is a different semantics, so this image does not emit it. |
| `verilog` | Refuses the book. The message is `verilog:scope: run <name>: ...` naming `F32`. Nothing is written. | `F32` is outside the Slice 1 combinational Verilog fragment. See [Verilog](verilog.md). |

A parameter of type `F32`, with no operator (such as `hold` in `examples/real_proj.muro`), is emitted by C, Rust, and Cortex-M4F/M7. On Cortex-M0 and Cortex-M4 (no FPU), assembly reports `asm:scope: run <name>: ... (target <cpu> has no FPU; use --asm-cpu cortex-m4f or cortex-m7)`. Zig reports `c:machine: run <name>`. JavaScript reports `c:machine in <def> (F32)`. Python reports `c:machine in <def> (F32)` and writes nothing. Go reports `go: machine in <def>`. Lean reports `lean: machine in <def>`. Haskell reports `haskell: machine in <def>`. V reports `v: machine in <def>`. Bend refuses the book with `bend: unsupported F32 in <name>`. Verilog refuses the book with `verilog:scope: run <name>: ...` naming `F32`.

The absolute-error story of the reals is unchanged, and these primitives are not that projection. See [Reals](reals.md) and [Limits](limits.md).

`Tensor D S` still wraps `%Nx.Tensor{}`. `addt` adds tensors. `packI` packs two `I64`s into a tensor whose shape is `toI64` of two. `Tensor D S` is data, so `+` is allowed on a tensor. `Tensor F32` stays outside the scalar fragment. Mix depends on `{:nx, "~> 0.9"}` only when a book uses a tensor. Emit of those operations is `Nx.add`, `Nx.stack`, and `Nx.tensor`, not `defn`.

`examples/nx_add.muro` keeps that tensor. Its `addI` is the wrapping `I64` word, so `addI` of 3 and 4 is 7. `doubled` is still `[2, 4]` after `Nx.to_flat_list/1`. A file that mentions `addt` or `packI` is refused by C, Rust, and Zig.

There is no second index language. A tensor shape is an `I64`.

## What you cannot do

- Identity `{e₁ ≡ e₂ : F32}` or `{e₁ ≡ e₂ : Tensor F32 S}` in the kernel.
- An implicit coercion between `Nat` and `U8`, `U32`, `U64`, or `I64`. The maps are `toU8`, `toU32`, `toU64`, `toI64`, and `toNat`.
- Index a `Vec` by a word. Lengths in [indexed data](indexed.md) are Peano.
- A shift or a division that steps outside the guards above. The guards are the result, not a host exception.

The statements are `agda/Muro/Word.agda`, checked under `--safe --without-K`. `ofNat∘toNat` and `toNat∘ofNat` are the two round trips. `wrapAdd-mod`, `wrapSub-mod`, and `wrapMul-mod` are the wrapping operations modulo 2^w. `checkedAdd-iff`, `checkedSub-iff`, and `checkedMul-iff` say a checked operation returns a value exactly when the result fits. `div-iff` and `rem-iff` say division and remainder return a value exactly when the divisor is legal. `agda/Muro/WordLink.agda` is the evidence above: the value equation and both directions of the fit, for unsigned `addc`, `subc`, and `mulc`, from `checkedAdd-val`, `checkedSub-val`, `checkedMul-val`, and those fit facts. `I64` is not among them.

Next: [Emit](emit.md).
