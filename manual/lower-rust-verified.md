---
title: Verified Rust lowering core
slug: lower-rust-verified
order: 38
summary: Syntax-tree to Muro-term translation for the integer and Option Rust subset, written in Muro, proved semantics-preserving against written big-step models, and emitted to Elixir.
---

# Verified Rust lowering core

In brief: `examples/lower-rust-verified/rust-core.muro` defines a core integer and `Option` subset of Rust, a fuel-free big-step evaluator for that subset, a deep embedding and evaluator for the target Muro terms, the syntax-tree translator, and a semantic preservation theorem checked by `muro check`. The translator is emitted to Elixir (`lib/muro/lower/rust_verified/rust_core.ex`) and called by `Muro.Lower.RustVerified.lower/2`. This page does not wire the emitted translator into `muro lower --from rust`, which keeps the Elixir lowering of PR #544. `Muro.Lower.RustVerified` is a separate entry point, and tests compare its output with that Elixir lowering.

## Pipeline and trust boundary

Lowering a first-slice Rust file runs four stages:

1. **Parse (untrusted Elixir):** `Muro.Lower.Rust.Lexer` and `Muro.Lower.Rust.Parser` turn Rust source text into Elixir syntax-tree tuples.
2. **Adapt (untrusted Elixir):** `Muro.Lower.RustVerified.adapt_items/1` converts those tuples into a `PProg` data value and resolves lexical variable names to de Bruijn indices.
3. **Elaborate, check, and translate (emitted Muro `run`):** `Muro.Lower.RustVerified.RustCore.lower_pprog/1` resolves unsuffixed integer literals, `None`, and overloaded `!` (`resolve-pexpr`), checks types (`infer-rust`, `check-rfn`), and translates `RExpr` / `RFn` to target `TExpr` / `TFn` (`translate-expr`, `translate-fn`).
4. **Print (untrusted Elixir):** `Muro.Lower.RustVerified.print_tprog/3` formats `TProg` into `.muro` source text, which `muro check` can then type-check directly.

## First-slice subset

The verified book covers non-recursive `const` and `fn` items with typed parameters over the following types and expressions:

- **Types:** `u8`, `u32`, `u64`, `i64`, `bool`, `()`, and `Option<W>` for `W` in `{u8, u32, u64, i64}`.
- **Literals and constructors:** `true`, `false`, `()`, integer literals across all four widths (including negative `i64` literals down to `-9223372036854775808` and context-typed unsuffixed literals), `Some(e)` / `Option::Some(e)`, and `None` / `Option::None`.
- **Wrapping integer methods:** `wrapping_add`, `wrapping_sub`, `wrapping_mul`, and `wrapping_neg`.
- **Checked integer methods:** `checked_add`, `checked_sub`, `checked_mul`, `checked_div`, and `checked_rem`, returning `Option<W>`.
- **Bitwise integer operators:** `!`, `&`, `|`, and `^`.
- **Boolean operators:** `!`, short-circuiting `&&` and `||`, `==`, and `!=`.
- **Integer comparisons:** `==`, `!=`, `<`, `<=`, `>`, and `>=`.
- **Bindings and control flow:** immutable `let` bindings (`let x = ...;`, `let x: T = ...;`, `let _ = ...;`, `let () = ...;`), blocks with expression statements and a tail expression, `return` in tail position, and `if` / `else` (including `else if` and unit `if` without `else`).
- **Pattern matching:** exhaustive `match` on integers (positive and negative literal arms, `|` or-patterns, and a wildcard `_` or variable catch-all arm) and exhaustive `match` on `Option<W>` (`Some(x)` / `Some(_)` and `None` / `_`, in either arm order).

User-defined `struct` and `enum` declarations, tuples, `Box<T>`, structural recursion, and calls between functions are outside this first slice and are refused explicitly by the adapter.

## Syntax-tree representation choices

### De Bruijn indices with passive binder names

`RExpr`, `TExpr`, and `PExpr` represent variable occurrences by `Nat` de Bruijn indices (`rVar`, `tVar`, `pVar`). Binding constructors (`rLet`, `rMatchOpt`, `rMatchOptRev`, `rIntBind`, `tLet`, `tMatchOpt`, `mkRParam`, `mkTParam`) also carry the source binder name as a passive `String`.

De Bruijn indices keep typing contexts (`TyEnv`) and runtime environments (`ValEnv`) positional. Neither the semantics nor the proof has to reason about variable capture, alpha-equivalence, or fresh identifier generation. When the translator introduces a temporary `scrut` binder for a compound `match` scrutinee, or shifts an `Option` arm whose `Some(_)` pattern ignores its payload, index shifting is handled by `wk-idx` and `wk-texpr` and justified once by the weakening theorem `eval-target-wk`. Because the passive `String` hints are ignored by `eval-rust`, `eval-target`, and `infer-rust`, the untrusted printer still recovers readable Muro binder names matching PR #544's identifier conventions.

### Direct subterms for structural induction

In Muro, matching on an inductive value marks a constructor field structurally smaller when that field's type is the matched data type itself rather than `List` of that type or a mutually defined data type. For that reason:

- A block `{ s1; s2; tail }` is represented as a right-nested `rLet` spine (`used = wtrue` for named `let`, `used = wfalse` for `let _ = ...` and expression statements).
- Integer `match` arm chains (`rIntArm`, `rIntWild`, `rIntBind`) live directly inside `RExpr` as the second child of `rMatchInt`. `infer-rust` rejects bare arm nodes outside `rMatchInt`, and `infer-int-arms` accepts only arm nodes inside `rMatchInt`.

This keeps every evaluator, type checker, translator, and induction proof structurally recursive without fuel.

## The two semantics

Both evaluators share `Val` and `EvalRes` (`okVal v` or `evalErr`), reusing Muro's kernel `U8`, `U32`, `U64`, `I64`, `WBool`, and `Opt`:

- **Rust subset semantics (`eval-rust`):** evaluates `RExpr` in a `ValEnv`. Wrapping operations wrap modulo `2^w`, with `I64` represented in two's complement on 64 bits (`i64::MIN.wrapping_neg() == i64::MIN`). Checked operations return `wnone` on signed or unsigned overflow, on division or remainder by zero, and on `i64::MIN / -1` or `i64::MIN % -1`. `&&` and `||` short-circuit when the left operand determines the boolean result. Direct and compound `match` scrutinees evaluate once and test integer arms top-to-bottom or unpack `Option` payloads.
- **Target Muro semantics (`eval-target`):** evaluates the deep embedding `TExpr` (`tVar`, `tWord`, `tBool`, `tUnit`, `tSome`, `tNone`, `tNoti`, `tBinWord`, `tLet`, `tMatchBool`, `tMatchOpt`) using Muro's kernel word operations (`addi`, `subi`, `muli`, `addc`, `subc`, `mulc`, `divi`, `remi`, `andi`, `ori`, `xori`, `noti`, `eqi`, `lti`, `lei`).

### Differences between `TExpr` and the full Muro kernel

`TExpr` models only the first-order `Data` fragment that the lowering emits:

1. `tLet` represents an immediate beta-redex `((λ (+ x : T) → body) rhs)`, and `tNone w` represents the typed empty option `((λ (+ o : Opt W) → o) wnone)`. General higher-order functions, dependent `Π` types, identity proofs, streams, and sessions are not part of `TExpr`.
2. `eval-target` is a runtime big-step evaluator: it ignores the static motive and binder type annotations stored on `tLet` and `tMatchBool` (inspecting only the width tag `w` on `tSome`, `tNone`, and `tMatchOpt`). Static well-typedness of the printed target Muro source is checked separately by running `muro check` on the lowered output in `test/muro_lower_rust_verified_test.exs`.

## What is proved

The relation `EvalSound` pairs semantic equality with evaluation totality and type soundness:

```
def EvalSound : spec Π (+ rustRes : EvalRes) → Π (+ targetRes : EvalRes) → Π (+ ty : RTy) → Type :=
  λ (+ rustRes : EvalRes) → λ (+ targetRes : EvalRes) → λ (+ ty : RTy) →
    {targetRes ≡ rustRes : EvalRes} × ResHasType rustRes ty
```

`preserve-expr` (mutually proved with `preserve-int-arms-var` and `preserve-int-arms-fresh`) and its equality projection `rust-lowering-preserves-semantics` are checked as Muro `evidence`:

```
def preserve-expr : evidence
  Π (+ e : RExpr) →
  Π (+ ctx : TyEnv) →
  Π (+ ty : RTy) →
  Π (wt : {infer-rust e ctx ≡ someRTy ty : OptRTy}) →
  Π (+ venv : ValEnv) →
  Π (wenv : WfEnv ctx venv) →
  EvalSound (eval-rust e venv) (eval-target (translate-expr e ctx) venv) ty

def rust-lowering-preserves-semantics : evidence
  Π (+ ctx : TyEnv) →
  Π (+ e : RExpr) →
  Π (+ ty : RTy) →
  Π (wt : {infer-rust e ctx ≡ someRTy ty : OptRTy}) →
  Π (+ venv : ValEnv) →
  Π (wenv : WfEnv ctx venv) →
  {eval-rust e venv ≡ eval-target (translate-expr e ctx) venv : EvalRes}
```

In plain words: for every typing context `ctx`, every Rust subset expression `e`, and every type `ty` such that `infer-rust e ctx` succeeds with `someRTy ty`, and for every runtime environment `venv` whose values have the types in `ctx` (`WfEnv ctx venv`), evaluating `e` under `eval-rust` yields `okVal v` for a value `v` of type `ty` (never `evalErr`), and evaluating the translated term `translate-expr e ctx` under `eval-target` yields the exact same result.

Two corollaries lift the expression theorem to functions and raw parser expressions:

- `preserve-fn` and `translate-fn-preserves-semantics`: for every `f : RFn` accepted by `check-rfn` and every well-typed argument list `args`, `eval-rfn f args` equals `eval-tfn (translate-fn f) args` and produces a value of `f`'s return type.
- `lower-pexpr-preserves-semantics`: whenever `lower-pexpr ctx pe (someRTy ty)` returns `someTExpr tm`, `resolve-pexpr` resolved `pe` to a well-typed `RExpr` whose `eval-rust` evaluation agrees with `eval-target tm venv`.

The book contains no `axiom` declarations and no `?` holes.

## Agreement with the Elixir lowering

`test/muro_lower_rust_verified_test.exs` checks that:

- `lib/muro/lower/rust_verified/rust_core.ex` equals the formatted output of `Muro.emit_file("examples/lower-rust-verified/rust-core.muro", Muro.Lower.RustVerified.RustCore)`.
- On the first-slice items of `point.rs` (`ORIGIN_X`, `add_wrap_u64`, `neg_wrap_i64`, `add_checked_u64`, `safe_div_i64`, `tag_code`) and across a first-slice suite covering all four widths, all wrapping and checked methods, bitwise and boolean operators, comparisons, `let`, `if`, and `Option` / integer `match` forms, `Muro.Lower.RustVerified.lower/2` produces byte-for-byte identical Muro definitions to the PR #544 Elixir lowerer and passes `Muro.check_file/1`.
- One documented syntactic difference exists when an integer `match` on a direct local variable ends with a named variable catch-all arm (`match x { 0 => 42, other => other.wrapping_add(1) }`): `translate-int-arms-var` binds `other` explicitly with `((λ (+ other : U64) → ...) x)`, whereas the Elixir lowerer aliases `other` to `x` at compile time. Both lowered definitions beta-reduce to the same normal form, verified in Muro by `refl`. When that catch-all variable is unused (`match x { k => 1, 2 => 3, _ => 4 }` on `u64`), both lowerers denote the constant 1: the verified term is `((λ (+ k : U64) → toU64 1) x)` and the #544 lowerer prints `toU64 1`. Likewise, a valid unit binding `let () = rhs;` prints `((λ (_ : Unit) → ...) rhs)` in `RustVerified` and `((λ (+ v : Unit) → ...) rhs)` in the #544 lowerer; both beta-reduce to the same normal form, verified by `refl`, and non-unit right-hand sides or annotations are rejected.
- Tail `return expr;` statements in functions, `if` branches, and `match` arms agree byte-for-byte with the #544 lowerer, while non-tail `return` and mismatched return types report the #544 error. Unsuffixed integer literal receivers on `wrapping_*` and `checked_*` infer their width from the argument across unannotated `let` bindings, expression statements, and `match` scrutinees, matching `RustCore` and the #544 lowerer.
- An integer or-pattern that binds no variable, but includes a wildcard, is exhaustive at that arm, so later arms are dropped. `match x { 0 | _ => 1, 2 => 3, _ => 4 }` on `u64` lowers to a test of `0` with `toU64 1` on both branches. The verified output follows rustc's reachable behavior: `0 | _` matches every `u64`, the later arms are unreachable, and the function returns 1. The #544 lowerer still emits a test of the unreachable literal `2`. Both lowerers reject an or-pattern that binds a variable (`0 | k`, `Some(v) | None`) with `or-patterns ('|') with variable bindings are not supported`. A binding alternative is reported before a later ill-typed one (`k | true`, `0 | k | true`). A wildcard does not skip the other alternatives: `_ | (a, b)`, `_ | Foo { y }`, `_ | Color::Red(v)`, and `_ | true` on `u64` are rejected in either order with the same type error as the #544 lowerer. The same check covers integer suffix, sign, and range (`_ | -1`, `_ | -1i64`, `_ | 1i64`, `_ | 0u8` on `u64`, `_ | 1u32` and `_ | 256` on `u8`, including a bare `256` or `-1i64` arm) and an `Option` alternative that is not `Some` or `None` (`Some(_) | None | true`, `Some(_) | None | 0`, `Some(_) | None | Some(None)`). During adaptation, the adapter maintains a parallel `TyEnv` and resolves `let` bindings and `match` scrutinees through the emitted `RustCore.resolve_pexpr/3` and `RustCore.infer_rust/2`, so every valid first-slice scrutinee (including context-typed sibling branches and arms such as `Some(1)`, `1 & 2`, `!0`, `(1).wrapping_add(2)`, `(1).checked_add(2)`, and `(1).wrapping_neg()`, bool-typed locals, and `match`-typed `if` conditions) recovers its exact concrete type before any arm or alternative is dropped. Pattern checking fails closed whenever a scrutinee type cannot be determined, and matches on `bool` or `()` remain rejected as outside the first verified slice. Parenthesized ors (`0 | (1 | 2)`, `(0 | 1) | 2`) are flattened, so each literal is tested. The #544 lowerer expands one level and drops the inner literal. A later arm after an exhaustive or is still type-checked, so `0 | _ => 1, true => 2` on `u64` and `Some(_) | None => 1, true => 2` on `Option<u64>` are the #544 type errors. A flat wildcard-or such as `_ | 0` or `0 | _` is a catch-all, whether it is leading or not, so that arm does not type-check later unreachable arms, matching the #544 lowerer. A nested or that only contains `_`, such as `(0 | _) | 1` or `0 | (_ | 1)`, is not a catch-all. A direct literal alternative produced by expanding an or one level, such as the `1` in `(0 | _) | 1`, covers a later copy of that literal, so that later body is not type-checked. A later literal that expansion does not cover, such as `2` after `(0 | _) | 1`, and any default arm dropped when flattening a nested wildcard-or, as well as any extra `Option` arm not emitted into `pMatchOpt`/`pMatchOptRev`, are preserved directly in the `PExpr` passed to `RustCore` via `pCheckArm`. During elaboration, `resolve-pexpr` checks every preserved arm against the same concrete `RTy` (and binder type, when present) as the emitted match before erasing the dead arm from `RExpr`, so no live arm can bypass `RustCore` verification and no dead code is emitted. Local variables named `None` shadow `Option::None` during adaptation, matching the #544 lowerer.

## What stays untrusted

- **The Rust lexer and parser** (`lib/muro/lower/rust/lexer.ex`, `lib/muro/lower/rust/parser.ex`), which turn Rust text into Elixir AST values.
- **The Elixir AST adapter** (`Muro.Lower.RustVerified.adapt_items/1`), which maps parser tuples and lexical scopes into `PProg` and de Bruijn indices.
- **The gap between `eval-target` and the Muro kernel:** `eval-target` is a written big-step model of the target terms. That it agrees with how `muro check` and the emitted code evaluate those terms is not proved.
- **The target-term printer** (`Muro.Lower.RustVerified.print_tprog/3`), which turns `TProg` values into `.muro` source text. Syntax or typing bugs in the printer are caught when `muro check` runs on the generated `.muro` file, but semantic fidelity of printing is not proved.
- **The gap between `eval-rust` and `rustc`:** `eval-rust` is our written specification of the Rust subset, not `rustc` itself. Round-trip tests against `rustc` remain necessary to validate that our semantics matches the Rust compiler.
- **Muro's checker and Elixir emitter:** checking `rust-core.muro` and emitting its `run` definitions to Elixir rely on Muro's standard trusted computing base; see [How we know the checker is right](proofs.md) and [Limits](limits.md).
