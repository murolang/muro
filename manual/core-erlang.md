---
title: Core Erlang semantics
slug: core-erlang
order: 39
summary: Sequential Core Erlang kernel book with separate syntax categories, arbitrary-precision integers, formally proved fuel monotonicity, and the layered BEAM lowering semantics.
---

# Core Erlang semantics

`core-erlang/` holds a standalone sequential Core Erlang kernel and the layered semantics of the Core Erlang subset that [BEAM lowering](beam.md) accepts. `mix muro.check core-erlang/kernel.muro` checks the sequential kernel on its own, and `mix muro.check core-erlang/book.muro` checks the kernel together with the lowering fragment and the layered `gen_server` semantics. The books are:

- `core-erlang/kernel.muro` imports `std:ord.muro` and `std:word.muro` (with no dependency on `lib/muro/beam/runtime.muro`), defines canonical arbitrary-precision signed integers (`CInt`), separate syntax categories for expressions, patterns, clauses, functions, and modules, error-free runtime values (`CVal`), evaluation outcomes (`COut`), the fuel-bounded evaluator (`ceval`, `pmatch`, `try_clauses`, `ceval_call`), core `:erlang` and `:maps` BIFs, an extension point `ExtBif`, and formally proved target fuel monotonicity (`ceval_mono`) and determinism (`ceval_agree`).
- `core-erlang/value.muro` imports `lib/muro/beam/runtime.muro` and defines `BVal` environments (`Env`, `env_get`) for the pure lowering fragment.
- `core-erlang/fragment.muro` is the pure expression fragment and the formally proved lowering agreement `lower_agrees`.
- `core-erlang/semantics.muro` layers the BEAM lowering runtime BIF allowlist (`Elixir.Map`, `:lists`, `Elixir.Enum` via `beam_ext_bif : ExtBif`) and single-mailbox `gen_server` steps (`gs_init`, `gs_step`, `post`, `gs_cont`) directly on top of `core-erlang/kernel.muro`, sharing one AST and one evaluator.
- `core-erlang/book.muro` imports `semantics.muro`.

The intended reference for a wider semantics is the ELTE Core Erlang Formalization. This directory covers the sequential Core Erlang kernel and the BEAM lowering subset, written so `muro check` accepts every book with zero axioms and zero holes. It does not claim to be that formalization.

## Sequential kernel (`core-erlang/kernel.muro`)

### Arbitrary-precision integers and values

`CInt` represents every signed integer canonically without a negative zero inhabitant:

- `ci_pos n` denotes `+n` for `n : Nat` (`n >= 0`)
- `ci_neg1 m` denotes `-(m + 1)` for `m : Nat` (`m >= 0`)

`ci_neg n` maps `0` to `ci_pos 0` and `suc m` to `ci_neg1 m`. Closed arithmetic (`ci_add`, `ci_sub`, `ci_mul`, `ci_div`, `ci_rem`, `ci_cmp`, `ci_eq`) reduces through the pinned `NatPrim` definitions from the prelude, `std:le.muro`, `std:ord.muro`, and `std:word.muro`, so values beyond 64 bits (such as `2^200`) evaluate directly in host arbitrary-precision integer arithmetic without unary Peano expansion. Division and remainder truncate toward zero (`ci_div`, `ci_rem`) and return `cio_none` on a zero divisor (`badarith`).

`CVal` holds first-class Core Erlang basic values (`cv_int`, `cv_atom`, `cv_ref`, `cv_pid`, `cv_nil`, `cv_cons`, `cv_tuple`, `cv_map`, and sorted map-entry spines `cv_kv`) with no error constructor and no value-sequence constructor inside `CVal`. Ordered value sequences `<v_1, ..., v_n>` are `CVals` (`cvs_nil`, `cvs_cons`), and non-unary value sequences (`n = 0` or `n >= 2`) are represented canonically by `CMultiVals` (`cmv_zero` for `<>`, `cmv_two v1 v2 rest` for `<v1, v2, ...>`). Evaluation returns `COut`:

- `co_val v` for a single basic value `v : CVal` (degree 1, `<v>` = `v`, including tuple values `cv_tuple xs`)
- `co_vals mv` for a canonical non-unary value sequence `mv : CMultiVals` (`<>` at degree 0 or `<v_1, v_2, ...>` at degree `>= 2`, distinct from `cv_nil` and `cv_tuple`)
- `co_err reason` for a Core Erlang runtime exception (`badarith`, `case_clause`, `badmatch`, `if_clause`, `function_clause`, `badarg`, `badmap`, `badkey`, `undef`, `badarity`, and compiler fallback tags)
- `co_fuel` when the fuel bound `0` is reached

### Separate syntax categories

Instead of one untyped term type mixing expressions, patterns, and clauses, `core-erlang/kernel.muro` defines separate inductive syntax categories:

- **Integers:** `CInt` (`ci_pos`, `ci_neg1`)
- **Patterns:** `CPat` (`cp_wild`, `cp_var`, `cp_alias`, `cp_int`, `cp_atom`, `cp_nil`, `cp_cons`, `cp_tuple`, `cp_map`), `CPats` (`cps_nil`, `cps_cons`), and `CPatKVs` (`cpkv_nil`, `cpkv_cons`)
- **Expressions:** `CExpr` (`ce_int`, `ce_atom`, `ce_nil`, `ce_var`, `ce_cons`, `ce_tuple`, `ce_map_empty`, `ce_map`, `ce_values`, `ce_let`, `ce_letn`, `ce_seq`, `ce_case`, `ce_mcase`, `ce_if`, `ce_apply`, `ce_call`, `ce_try_guard`, `ce_fail`), `CExprs` (`ces_nil`, `ces_cons`), `CMapOp` (`cm_assoc`, `cm_exact`), and `CMapExprs` (`cmes_nil`, `cmes_cons`)
- **Clauses:** `CClause` (`c_clause pats guard body`) and `CClauses` (`ccs_nil`, `ccs_fail`, `ccs_cons`)
- **Functions and modules:** `CFun` (`c_fun name arity body`), `CFuns` (`cfs_nil`, `cfs_cons`), and `CMod` (`c_mod name defs`)

Because expressions, patterns, clauses, functions, and modules are distinct types, pattern constructors cannot appear in expression position and expression constructors cannot appear in pattern position.

## What is formally proved

All evidence definitions in `core-erlang/kernel.muro`, `core-erlang/fragment.muro`, and `core-erlang/semantics.muro` check with zero axioms and zero holes:

1. **Target fuel monotonicity and determinism (`core-erlang/kernel.muro`):**
   - `ceval_mono` formally proves that any evaluation outcome other than `co_fuel` (`NotFuel (ceval f1 ext mod e env)`) is preserved at every larger fuel bound `f2` (`Le f1 f2`), universally quantified over every external BIF table `ext : ExtBif`, module `mod : CMod`, expression `e : CExpr`, and environment `env : CEnv`:
     ```
     Π (+ f1 : Nat) → Π (+ f2 : Nat) → Π (hle : Le f1 f2) →
     Π (+ ext : ExtBif) → Π (+ mod : CMod) → Π (+ e : CExpr) → Π (+ env : CEnv) →
     Π (hfin : NotFuel (ceval f1 ext mod e env)) →
       {ceval f2 ext mod e env ≡ ceval f1 ext mod e env : COut}
     ```
   - Companion monotonicity theorems `ceval_exprs_mono`, `ceval_map_entries_mono`, `try_clauses_mono`, `pmatch_mono`, `pmatch_pats_mono`, `pmatch_kvs_mono`, and `ceval_call_mono` cover all seven mutual evaluator functions and module calls.
   - Stacked corollaries and general implication lemmas (`mono_implies_val`, `mono_implies_vals`, `mono_implies_err`, `mono_implies_fuel_down`, `mono_implies_agree`) formally prove single-value stability (`ceval_mono_val`), non-unary value-sequence stability (`ceval_mono_vals`), exception stability (`ceval_mono_err`), downward fuel-exhaustion propagation (`ceval_fuel_down`), fuel-independent outcome determinism (`ceval_agree`, `ceval_call_agree`), outcome uniqueness (`ceval_agree_val`, `ceval_agree_vals`), and absence of spurious runtime exceptions or degree shifts across fuel bounds (`ceval_no_spurious_err`, `ceval_no_spurious_vals_err`, `ceval_no_spurious_val_vals`).
   - Canonical value-sequence bijection and `let` arity laws (`cvals_out_roundtrip`, `out_cvals_roundtrip`, `roundtrip_implies_out_of_cvals_inj`, `out_of_cvals_inj`, `cvals_multi_nonunary`, `co_val_ne_vals`, `val_ne_vals_implies_tuple_ne_values`, `tuple_ne_values`, `ceval_letn_1_eq_let`, `ceval_letn_0_empty`, `ceval_letn_0_tuple_err`, `ceval_letn_2plus_tuple_err`) formally prove that every Core Erlang value sequence `<v_1, ..., v_n>` has a unique `COut` representation, that tuple values are disjoint from 0-value and multi-value sequences, and that `ce_letn 1` agrees universally with `ce_let`.

2. **Canonical arbitrary-precision integer properties and `Nat` homomorphisms (`core-erlang/kernel.muro`):**
   - `ci_opp_invol`, `ci_cmp_refl`, `ci_eq_refl`, `ci_eq_sound` (`{ci_eq a b ≡ wtrue : WBool}` implies `{a ≡ b : CInt}`), and `ci_add_comm`.
   - Non-negative `Nat` embedding homomorphisms `ci_add_pos_hom`, `ci_mul_pos_hom`, `ci_div_pos_hom`, `ci_rem_pos_hom`, `ci_cmp_pos_hom`, `ci_sub_pos_ge_hom` (`Le y x` implies `{ci_sub (ci_pos x) (ci_pos y) ≡ ci_pos (minus x y) : CInt}`), `ci_div_zero`, and `ci_rem_zero`.

3. **Layered lowering monotonicity (`core-erlang/semantics.muro`):**
   - `sem_eval_mono`, `sem_eval_mono_val`, `sem_eval_mono_vals`, `sem_eval_mono_err`, `sem_eval_fuel_down`, `sem_eval_agree`, `gs_init_mono`, and `gs_step_mono` specialize `ceval_mono` and `ceval_call_mono` to `beam_ext_bif` and single-mailbox `gen_server` initialization and stepping.

4. **Pure-fragment lowering agreement (`core-erlang/fragment.muro`):**
   - `lower_agrees` formally proves `{seval e env ≡ sinterp (slower e) env : BVal}` across `SExpr` (literals, variables, cons, tuples, empty map, one-variable `let`, `seq`, guard `try`, and the unary, binary, and ternary BIF allowlist) via `bind_cong`.

## What is not formally proved

- The correspondence between `core-erlang/kernel.muro` or `core-erlang/semantics.muro`, the Elixir lowering `Muro.Beam.Lower`, the ELTE Core Erlang Formalization, and live BEAM execution is not formally proved. ExUnit differential tests compile Core Erlang modules with OTP `:from_core` and compare live BEAM execution against the emitted `core-erlang/kernel.muro` evaluator across expressions, patterns, maps, guards, mutual recursion, and `2^200` integers.
- In `core-erlang/semantics.muro`, core `:erlang`, `:maps`, `Elixir.Map`, and `:lists.append/2` BIFs execute directly on `CVal` at arbitrary precision, and the remaining external `:lists` and `Elixir.Enum` calls bridge canonically between `CInt` and `lib/muro/beam/runtime.muro`'s arbitrary-precision `BInt` via `cval_to_bval` (`bint_cint_roundtrip`), so all integer operations run at arbitrary precision without 64-bit overflow.
- Higher-order `:lists` and `Elixir.Enum` calls, `receive`, `letrec`, closures (`fun`), binaries, and full expression `try`/`catch` remain outside `ceval`. The multi-client BFS schedule explorer remains Elixir model checking (`Muro.Beam.Explorer`, `Muro.Beam.World`).

## Evaluator rules

- Variable index `0` is the most recently bound value (`cenv_get`). Multi-element argument lists, tuple patterns, and `ce_letn` bind left to right so the rightmost element is index `0`.
- Expression lists (`ceval_exprs`) evaluate strictly left to right, short-circuiting on the first `co_err` or `co_fuel`.
- `ce_values es` evaluates each element of `es` as a single basic value and returns the canonical `COut` for `<v_1, ..., v_n>`: `co_vals cmv_zero` for `<>` (`n = 0`), `co_val v_1` for `<v_1>` (`n = 1`), and `co_vals (cmv_two v_1 v_2 rest)` for `<v_1, v_2, ...>` (`n >= 2`). Non-unary value sequences in single-value subexpression positions fail with `co_err "badmatch"`.
- `ce_letn arity rhs body` evaluates `rhs` to a value sequence `<v_1, ..., v_k>`, requires exact degree `k == arity` (returning `co_err "badmatch"` otherwise, including when `arity != 1` and `rhs` evaluates to a tuple value `cv_tuple`), binds `v_1, ..., v_k` left to right, and evaluates `body`. For `arity = 1`, `ce_letn 1` agrees identically with `ce_let` (`ceval_letn_1_eq_let`). `ce_seq a b` discards any finished value sequence from `a` and evaluates `b`.
- `ce_case` (evaluating `scrut` to any value sequence `<v_1, ..., v_k>`), `ce_mcase` (explicit list of single-value scrutinees), and `ce_if` (0 scrutinees) share `try_clauses` and `pmatch_pats`. Pattern aliases (`cp_alias p`) bind the scrutinee first and then match `p`, so inner bindings sit at nearer indices. Map patterns (`cp_map`) perform subset key lookup via `ckv_find`.
- A clause guard passes (`cg_pass`) only on `cv_atom "true"`. Any other value or runtime exception fails that clause (`cg_fail`) and advances to the next clause. `co_fuel` stays `cg_fuel` (`co_fuel`), and `ce_try_guard` catches `co_err _` as `cv_atom "false"` while keeping `co_fuel`, preserving fuel monotonicity.
- Local calls (`ce_apply` and `ceval_call`) verify both function lookup (`undef`) and exact argument count (`badarity`).

## Check

```
mix muro.check core-erlang/kernel.muro core-erlang/book.muro
```

Success prints `All terms check. Design rule: evidence never becomes a run.` for each book.
