---
title: Rattle
slug: rattle
order: 39
summary: Data, runs, streams, linear session steps, and linear choreography role machines as one Rattle (.rt) module, mirroring the Rust backend without unchecked arithmetic, raw slice indexing, or narrowing as casts. --contracts adds #[total] and AnTT requires/ensures blocks; --out DIR scaffolds a Bazel and AnTT crate.
---

# Rattle

`muro emit path.muro --backend rattle` checks the book and writes `<stem>.rt` beside it, mirroring [`--backend rust`](emit.md#rust) while satisfying Rattle's surface rules: linear types by default unless `Drop` or `Copy` is derived, no unchecked arithmetic or shift operators, no raw slice indexing, no raw pointers, and no narrowing or reinterpreting `as` casts.

```sh
muro emit half_ok.muro --backend rattle
muro emit v_contracts.muro --backend rattle --contracts
muro emit v_contracts.muro --backend rattle --contracts --out out_crate
```

`Muro.emit_rattle/2` writes the same files and returns `{:ok, paths}`. A refusal writes nothing and prints no path. `muro gen` and `mix muro.gen` write `.rt` files when a manifest entry sets `kind: :rattle` (`backend = "rattle"` in `muro.toml`) or `kind: :rattle_runtime` (`backend = "rattle-runtime"`). `muro init --backend rattle` writes a manifest with `backend = "rattle"`.

Rattle and AnTT checking an emitted `.rt` file or crate is Rattle's checker on the emitted text, not a proof that Muro emit is correct. There is no verified compilation.

## Homogeneous `.rt` output

By default, `--backend rattle` emits one `<stem>.rt` file beside the book with the same runtime model, identifier encoding, shared-call pass (`Muro.IR.Share`), and refusals as `--backend rust`:

| Muro | Rattle (`.rt`) |
| --- | --- |
| `Nat` | `muro__Nat` (`u64`, checked on `suc`, `plus`, and `times`) |
| `Unit` | `struct Unit` |
| `WBool` | `bool` |
| `U8`, `U32`, `U64`, `I64` | `u8`, `u32`, `u64`, `i64` |
| `Bytes`, `Slice` | `muro__slice` |
| `String` | `muro__str` |
| `Opt a` | `Option<T>` |
| `a × b` | `muro__Pair` |
| a `run` stream | `muro__Stream` |
| `data`, only nullary constructors | `#[derive(..., Copy, Drop)] pub enum T` |
| `unboxed data` | `#[derive(..., Drop)] pub enum T` |
| boxed `data` | `pub struct T(::std::sync::Arc<muro__node_T>)` |
| `session` | `pub mod muro__sessions` |
| `choreography` | `pub mod muro__choreographies` |

`--runtime-module PATH` replaces the inline runtime with `use PATH::*;`, so several books can share `muro__slice`, `muro__str`, `muro__Nat`, `muro__Erased`, `muro__Pair`, and `muro__Stream`. `--emit-runtime` also writes `<seg>.rt` beside the book (`crate::muro_rt` writes `muro_rt.rt`). In a manifest, `runtime: "crate::muro_rt"` on a `:rattle` entry and a separate `:rattle_runtime` (`rattle-runtime`) entry write those two files under `muro gen`.

Two adaptations apply even without extra flags so that plain emitted `.rt` obeys Rattle's core rules:

- **Explicit `Drop` on value types, linear protocol states.** In Rattle every struct and enum is linear unless it implements `Drop` or `Copy`. Runtime types, erased trait bounds (`Send + Sync + Drop + 'static`), `dyn Fn` wrappers, declared data types, and protocol payload types derive or require `Drop` (cyclic boxed data types keep their explicit heap-stack `impl ::std::ops::Drop`, while their inner node and frame enums derive `Drop`). Protocol resting states in `muro__sessions` and `muro__choreographies` (`Ping`, `PingSend1`, `PingDone`, `ShopBuyer`, `Refused<S>`, and their siblings) intentionally omit `Drop`: a live protocol state is linear in Rattle and must be stepped to `Done` and closed with `finish(self)` (or unpacked with `into_state(self)` on `Refused`). Every non-`Err(Refused)` exit path destructures `self` explicitly (`let Self { env: _ } = self;`, `let Self { _end: () } = self;`).
- **No unchecked operators, raw indexing, raw pointers, or `as` casts.** Runtime helpers and emitted expressions use `wrapping_add`, `wrapping_sub`, `wrapping_mul`, `checked_add`, `checked_sub`, `checked_mul`, `checked_div`, `checked_rem`, `checked_shl`, `checked_shr`, and `saturating_add` / `saturating_sub` in place of `+`, `-`, `*`, `/`, `%`, `<<`, `>>`, `+=`, and `-=`. Narrowing and signed/unsigned word conversions use `to_le_bytes` and `from_le_bytes`, widening conversions use `From`, index conversions use `usize::try_from`, slice reads use `.get(...)`, and allocation identity uses `Arc::as_ptr(&n).addr()`.
- **Minimal inline runtime and sized `Arc`.** Without `--runtime-module`, only the runtime helpers referenced by the book's data types and runs are emitted: a pure word or protocol book emits no `muro__Erased`, `muro__Pair`, `muro__Stream`, `Arc<dyn Any>`, or `std::process::abort` scaffolding. `muro__slice` and `muro__str` back owned buffers with sized `Arc<Vec<u8>>` and `Arc<String>` rather than unsized `Arc<[u8]>` or `Arc<str>`. `--emit-runtime` (and `kind: :rattle_runtime`) emits the full shared runtime module.

Refusals match `--backend rust`: `may fail` is `c:mayfail`, an unapplied lambda or local function call is `c:lambda: run <name>`, a raw `ν`, `Always`, or `~` in a `run` is `c:stream: run <name>`, a numeral above `2^64 - 1` is `nat: numeral does not fit in u64`, `Tensor`, `addt`, and `packI` are `c:machine: run <name>`, and an uncarried `F32` operator run is `c:machine in <def> (<op>)` ([Machine numbers](machine.md#f32-and-tensor)).

## Contracts (`--contracts`)

Passing `--contracts` (`contracts: true` in `Muro.emit_rattle/2`) inspects checked `evidence` definitions in the book that are hole-free and depend on no axiom. When proved evidence states preconditions and postconditions about an exported `run` over `Nat`, `U8`, `U32`, `U64`, `I64`, `WBool`, or `Slice`, the emitter attaches `#[total]` and AnTT `requires` / `ensures` blocks to the function:

```rust
#[total]
pub fn inc(n: u32) -> u32
requires {
    n < 4294967295
}
ensures {
    result ≡ n + 1
}
{
    n.wrapping_add(1u32)
}
```

Inside `requires` and `ensures`, clauses use the symbols exported by Rattle's `RattleGenerated.Prelude`:

- **Unsigned (`u8`, `u32`, `u64`, `Nat`, `usize` → `ℕ`):** `+`, `-`, `*`, propositions `≡`, `≢`, `<`, `≤`, `>`, `≥`, `Bool` comparators `eqb`, `ltb`, `leb`, and field projections (`s.n`).
- **Signed (`i64` → `ℤ`):** `pos`, negative literals as `pos 0 -ℤ pos n`, arithmetic `+ℤ`, `-ℤ`, `*ℤ`, and propositions `≡`, `≢`, `<ℤ`, `≤ℤ`, `>ℤ`, `≥ℤ`.
- **Propositions vs `Bool`:** `Bool` is not a proposition in AnTT. `requires` emits `Type 0` propositions (`×` for conjunction, `⊎` for disjunction, `flag ≡ true` / `flag ≡ false` for booleans, and flipped comparisons or `≢` for negation); `ensures` on a `WBool` run emits `Bool` expressions (`true`, `false`, `not`, `&&`, `||`, `ltb`, `leb`, `eqb`).
- **Identifier hygiene:** evidence parameters are mapped positionally onto the run's lambda binders, duplicate parameter names are rejected, AnTT reserved keywords are quoted as `«name»`, and parameters that shadow a prelude symbol used by the clause (or a crate-root `main`) skip contract attachment.

Before attaching a contract, `Muro.Emit.Rattle.Contracts` checks two guards:

1. **Bounded satisfiability.** A bounded search checks that at least one concrete assignment of the run's parameters satisfies every `requires` clause under the width and signedness of the emitted types (with slice lengths at least `0`). Contradictory preconditions are dropped rather than emitted as vacuous contracts.
2. **Interval safety of the body.** Assuming the `requires` bounds, every arithmetic operation, shift, and conversion in the run's IR body must stay within its target range without wrapping, panicking, or dividing by zero, and the body must be non-recursive.

When either guard fails, the run is emitted without `#[total]`, `requires`, or `ensures`. When no run in the book gains a contract, `--contracts` produces the exact same bytes as omitting `--contracts`.

## Bazel and AnTT crate (`--out DIR`)

Passing `--out DIR` (`out: dir` in `Muro.emit_rattle/2`) scaffolds a Rattle library target and AnTT specification/proof tree under `DIR` instead of writing `<stem>.rt` beside the book:

- `DIR/BUILD.bazel`: loads `rattle_library` from `@rattle//bazel:rules.bzl` and declares a `rattle_library` target named after the book stem (avoiding keywords and reserved Rattle crate names such as `std`, `core`, and `alloc`) depending on `@rattle//library/std`.
- `DIR/src/lib.rt`: the emitted `.rt` module (with contracts when `--contracts` is also passed). When `--runtime-module crate::<rt> --emit-runtime` is given, `DIR/src/<rt>.rt` is written beside `lib.rt` and `lib.rt` begins with `pub mod <rt>;` (`crate::lib` and nested `crate::a::b` paths are refused with `--out --emit-runtime`).
- `DIR/specs/Lib.antt`: specification module stub listing the book's closed, axiom-free evidence equations in comments.
- `DIR/proofs/Lib.antt`: opens `mod proofs ⦃this_target : ThisTarget⦄ where` and re-exports `Rattle.core.specs.Lemmas.Auto` (`auto as default_tactic`).
- `DIR/proofs/Invariants.antt`: opens `mod invariants ⦃this_target : ThisTarget⦄ where`.

Every written path is printed in order. If the book fails to check or the backend refuses a declaration, nothing is written and `DIR` is not created.

## Verification boundary

Muro checks proofs in Muro's own kernel and erases specs and evidence before emitting `.rt` text; there is no verified compiler from Muro to Rattle. Muro's live test suite differentially compiles and runs emitted `.rt` modules against `Muro.Run` via `rustc --edition 2021 -F unsafe_code -D warnings` (stripping Rattle-only `Drop` derives/bounds, `#[total]`, and `requires`/`ensures` blocks when `rattle` is not on `PATH`), and invokes `rattle` when installed. Books that require erased values or guarded streams (`muro__Erased`, `muro__Stream`) emit Rust-compatible `Arc<dyn ...>` trait objects for that `rustc` harness (Rattle's own `std::sync` separates `ArcDyn` for `dyn` targets); word, data, bytes, string, and protocol books emit only sized `Arc<T>` types. Verifying the emitted `.rt` and `.antt` files end-to-end requires running Rattle's own Bazel/AnTT toolchain (`bazel build`).
