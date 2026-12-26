---
title: Lowering Rust
slug: lower-rust
order: 37
summary: Lower a pure total subset of Rust into Muro source so laws about the lowered terms are checked by muro check and optionally emitted as Rust tests.
---

# Lowering Rust

In brief: `muro lower --from rust` lowers a pure, total subset of Rust into a Muro book. You write laws about the lowered definitions as Muro `evidence` terms, check them with `muro check`, and optionally emit the closed equations back as Rust tests with `muro emit --backend rust-test`. Anything outside the subset is refused with a `line:col` message naming the construct. Nothing is silently approximated.

```
muro lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]
mix muro.lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]
```

Without `-o` (or `--out`), the lowered book is written to standard output. With `--laws PATH`, the contents of `PATH` are appended after the lowered definitions. You can also write a separate `.muro` file that begins with `import "module.muro"`.

`muro lower --from rust` shares `--from`, lowered-book output (standard output or `-o`/`--out PATH`), and refusal reporting with `--from beam`. Missing or unsupported `--from` exits 1 (`missing --from (supported: beam, rust)` or `unsupported --from ...`). A front-mismatched option exits 1 (`--<flag> is only valid with --from beam`). A lowering refusal exits 1, prints the `line:col` message on standard error, writes nothing to standard output, and does not create or overwrite `-o`.

## Supported subset

The parser is hand-written in Elixir with no external dependencies (`lib/muro/lower/rust/lexer.ex` and `lib/muro/lower/rust/parser.ex`). Every construct not listed below is refused.

### Items and attributes

- Plain `fn name(p1: T1, ...) -> Ret { ... }` with typed parameters (`ident` or `_`) and an explicit return type.
- `struct` with named fields (`struct Point { x: i64, y: i64 }`), tuple structs (`struct Span(u64, u64);`), and unit structs (`struct Marker;`).
- `enum` with at least one variant: unit (`Red`), tuple (`Found(u64)`), and named-field struct variants (`Ok { value: u64, fresh: bool }`).
- `const NAME: Type = expr;` for supported types and pure expressions.
- Plain `pub` visibility on items and struct fields.
- Attributes: only `#[derive(...)]` naming traits from the closed set `Clone`, `Copy`, `Debug`, `PartialEq`, `Eq`. Every other outer or inner attribute is refused.

### Types

- `bool`
- Fixed-width integers Muro models directly: `u8`, `u32`, `u64`, `i64`
- Unit `()`
- Tuples of two or more elements `(T1, T2, ...)`
- Structs and enums declared in the same file
- `Box<T>` for owned heap indirection (required by `rustc` for recursive enums such as lists and trees)
- `Option<T>` (when `Option` is not locally declared as a `struct` or `enum`), for `T` in `u8`, `u32`, `u64`, `i64`, or a declared struct or enum

### Expressions and patterns

- Literals: `true`, `false`, `()`, decimal / `0x` / `0b` / `0o` integer literals (with `_` separators and optional `u8`, `u32`, `u64`, or `i64` suffix), and negative `i64` literals down to `-9223372036854775808i64`. Unsuffixed integer literals take their type from surrounding context; an ambiguous literal is refused.
- Local variables, top-level constants, and calls to functions and constructors in the same file.
- Immutable `let` bindings with irrefutable patterns (`_`, variable, `()`, tuple, struct), blocks with a tail expression, and `return` in tail position.
- `if` / `else` (and `else if`). `if` without `else` is accepted only at type `()`.
- `match` with nested patterns: `_`, variable bindings, `()`, booleans, integer literals (requiring a wildcard or binding catch-all), tuples, structs (including `..`), tuple structs, enum unit/tuple/struct variants, `Some`/`None`, and binding-free `|` or-patterns. Matches are checked for exhaustiveness.
- Field access (`p.x`), tuple and tuple-struct indexing (`t.0`, `s.1`), struct/tuple/enum construction (including field shorthand `Point { x, y }` and struct update `Point { x, ..p }`), `Box::new(e)`, `*e` on owned `Box<T>`, `Some(e)`, `None`, and parentheses.
- Boolean operators `!`, `&&`, `||`, `==`, `!=`.
- Bitwise integer operators `!`, `&`, `|`, `^` on `u8`, `u32`, `u64`, `i64`.
- Integer comparisons `==`, `!=`, `<`, `<=`, `>`, `>=` on `u8`, `u32`, `u64`, `i64`.
- Explicit wrapping and checked integer methods (the nine methods listed under [Integer semantics](#integer-semantics)).

### Recursion

Direct and mutual structural recursion over algebraic data lowers directly to recursive `def` definitions. When a `match` scrutinee is a local variable or `*v` on a local `Box<T>` (or a tuple of such scrutinees matched element-wise), the lowerer matches directly on that variable without an extra wrapper lambda so Muro's descent checker recognizes structurally smaller subterms.

Non-structural recursion (for example recursing on `n.wrapping_sub(1)` over `u64`) lowers to Muro syntax and is then refused by `muro check`'s descent check. That refusal is expected behavior.

## Term mapping

Every type in the supported subset is copyable Muro `Data`, so function parameters, `let` bindings, and constructor fields use Muro's `+` (reuse) binder.

| Rust | Muro |
| --- | --- |
| `bool`, `true`, `false` | `WBool`, `wtrue`, `wfalse` |
| `u8`, `u32`, `u64`, `i64` | `U8`, `U32`, `U64`, `I64` |
| integer literal `n` | `toU8 n`, `toU32 n`, `toU64 n`, `toI64 (n mod 2^64)` |
| `()`, `()` | `Unit`, `tt` |
| `(T1, T2, ..., Tn)` | right-nested product `T1 × (T2 × (... × Tn))` |
| `Box<T>`, `Box::new(e)`, `*b` | erased owned indirection: `T`, `e`, `b` |
| `Option<T>`, `Some(e)`, `None` | `Opt T`, `wsome e`, `((λ (+ o : Opt T) → o) wnone)` |
| `struct S { x: T1, y: T2 }` | `data S : Type where mk-s : Π (+ x : T1) → Π (+ y : T2) → S` |
| `enum E { A, B(T) }` | `data E : Type where e-a : E` / `e-b : Π (+ f0 : T) → E` |
| `const C: T = e;` | `def c : run T := e` |
| `fn f(x: T1) -> T2 { body }` | `def f : run Π (+ x : T1) → T2 := λ (+ x : T1) → body` |
| `let x: T = e; body` | `((λ (+ x : T) → body) e)` |
| `if c { a } else { b }` | `match c motive (λ _ → R) \| wtrue => a \| wfalse => b` |
| `match e { ... }` | compiled decision tree of Muro `match ... motive ...` and `let (a, b) = ...` |
| `p.x` | single-arm `match` projecting field `x` |
| `t.0`, `t.1` | `fst` / `snd` on right-nested pairs |
| `a && b`, `a \|\| b`, `!b` (bool) | short-circuiting `match` on `WBool` |
| `!x`, `a & b`, `a \| b`, `a ^ b` (int) | `noti`, `andi`, `ori`, `xori` |
| `==`, `!=`, `<`, `<=`, `>`, `>=` (int) | `eqi`, negated `eqi`, `lti`, `lei`, swapped `lti`, swapped `lei` |

## Integer semantics

In Rust, bare `+`, `-`, `*`, and unary `-` panic on overflow in debug builds and wrap in release builds. Bare `/` and `%` panic on division by zero and on `i64::MIN / -1` or `i64::MIN % -1`. Shifts `<<` and `>>` panic on shift amounts at or above the bit width in debug builds and mask the count in release builds.

Muro's kernel word arithmetic is total: `addi`, `subi`, and `muli` always wrap modulo `2^w`, while `addc`, `subc`, `mulc`, `divi`, and `remi` return `Opt` (`wnone` on overflow, zero divisor, or `i64::MIN / -1`).

Rather than silently assuming release-mode wrapping for bare operators, `muro lower --from rust` adopts the **explicit wrapping/checked policy**:

- Bare `+`, `-`, `*`, unary `-` on non-literals, `/`, `%`, `<<`, `>>`, and `as` casts are **refused** with a `line:col` message explaining why and naming the total alternative where one exists.
- Only the nine explicit total methods below are lowered, matching Rust debug builds, Rust release builds, Muro's kernel word operations, and Muro's Rust emitter bit-for-bit:

| Rust method | Muro term | Result type |
| --- | --- | --- |
| `a.wrapping_add(b)` | `addi a b` | same integer width |
| `a.wrapping_sub(b)` | `subi a b` | same integer width |
| `a.wrapping_mul(b)` | `muli a b` | same integer width |
| `a.wrapping_neg()` | `subi (toW 0) a` | same integer width |
| `a.checked_add(b)` | `addc a b` | `Opt W` (`Option<W>`) |
| `a.checked_sub(b)` | `subc a b` | `Opt W` (`Option<W>`) |
| `a.checked_mul(b)` | `mulc a b` | `Opt W` (`Option<W>`) |
| `a.checked_div(b)` | `divi a b` | `Opt W` (`Option<W>`) |
| `a.checked_rem(b)` | `remi a b` | `Opt W` (`Option<W>`) |

Negative `i64` literals are lowered directly to their 64-bit two's complement residue: `-1i64` is `toI64 18446744073709551615`, and `-9223372036854775808i64` (`i64::MIN`) is `toI64 9223372036854775808`.

## Name mapping

Names are mapped deterministically so laws written against the lowered book are stable and readable:

1. **Types (`struct` and `enum`)**: keep PascalCase, folding interior `_` to `-`. If the name collides with a Muro keyword, built-in type, operator, or prelude name (`Unit`, `Nat`, `Empty`, `String`, ...), append `-rs` (for example `Unit` becomes `Unit-rs`).
2. **Struct constructors**: `mk-` followed by kebab-case of the struct name (`Point` becomes `mk-point`, `Span` becomes `mk-span`).
3. **Enum variant constructors**: `<kebab-enum>-<kebab-variant>` (`Entry::Found` becomes `entry-found`, `IntList::Nil` becomes `int-list-nil`). Prefixing with the enum name prevents collisions when two enums in the same file share a variant name.
4. **Functions and constants**: lowercase ASCII letters with interior `_` folded to `-` (`next_light` becomes `next-light`, `ORIGIN_X` becomes `origin-x`). Leading and trailing `_` stay `_`. A collision with a Muro reserved word or prelude definition (`plus`, `pred`, `head`, `tail`, `data`, `def`, ...) appends `-rs` (`plus` becomes `plus-rs`).
5. **Local variables and parameters**: lowercase with interior `_` folded to `-`. Collisions with Muro reserved words or prelude names append `-v` (`tail` becomes `tail-v`).
6. **Remaining scope collisions**: if a name is already claimed in the same top-level or lexical scope (including shadowing a top-level definition or outer `let` binding), `-2`, `-3`, ... is appended in declaration order.

## Refused constructs

Every refusal starts with `<line>:<col>: ` and names the construct. Nothing is written to `-o`.

| Category | Examples | Refusal names |
| --- | --- | --- |
| Unsafe | `unsafe fn`, `unsafe { ... }` | `'unsafe'` |
| Mutation | `let mut`, `mut x`, `=`, `+=` | `'let mut'`, `mutable parameter 'mut'`, `assignment` |
| References & pointers | `&T`, `&mut T`, `&x`, `ref x`, `*const T`, `*x` (non-`Box`) | `references and borrows`, `raw pointers`, `dereference` |
| Loops | `loop`, `while`, `for`, `break`, `continue`, `'lbl:` | `loops`, `loop control`, `lifetimes and loop labels` |
| Closures | `\|x\| x`, `move \|x\| x`, `\|\| 1` | `closures` |
| Generics & lifetimes | `fn f<T>`, `struct S<T>`, `Vec<u64>`, `::<T>`, `where`, `'a` | `generics`, `generic type arguments`, `turbofish`, `'where'`, `lifetimes` |
| Traits & impls | `trait`, `impl`, `dyn Trait`, `impl Trait` | `'trait'`, `'impl'`, `trait objects`, `'impl Trait'` |
| Macros | `println!(...)`, `vec![...]`, `macro_rules!` | `macro invocation`, `'macro_rules!'` |
| Async | `async fn`, `async { ... }`, `.await` | `'async'`, `'await'` |
| Modules & imports | `mod`, `use`, `extern`, `type`, `static`, `union`, `crate::` | the exact item or path keyword |
| Methods | `&self`, `self`, `x.foo()`, `x.saturating_add(1)` | `'self' parameters`, `method call '.foo(...)'` |
| Control flow extras | `x?`, `if let`, `let ... else`, non-tail `return`, match guards, range/`@` patterns | the exact construct |
| Unsupported types & literals | `f32`/`f64`, `1.5`, `str`/`String`/`"..."`, `char`/`'a'`, `[T]`/`[T; N]`, `usize`/`i32`/`u16`/..., `(T,)`, `Option<bool>` | the exact type or literal kind |
| Bare integer ops & casts | `+`, `-`, `*`, unary `-`, `/`, `%`, `<<`, `>>`, `as` | the exact operator and alternative method |
| Attributes | `#[inline]`, `#[cfg(...)]`, `#![...]`, `#[derive(Default)]` | the exact attribute or derive trait |
| Incomplete matches / types | non-exhaustive `match`, refutable `let`, ambiguous unsuffixed literal, ambiguous `None` | `non-exhaustive match`, `refutable pattern`, `cannot infer type` |

## Trust story

What `muro check` checks is **laws about the lowered Muro terms, under the documented semantics of this Rust subset**. Specifically:

- Muro's checker checks the `evidence` definitions against the lowered `data` and `run` definitions (see [How we know the checker is right](proofs.md) and [Limits](limits.md) for what the checker itself proves and trusts).
- The Rust-to-Muro lowering translation (`lib/muro/lower/rust/`) is **tested, not proved**. There is no formal proof connecting `rustc`'s operational semantics to the lowered Muro terms.
- To guard the translation, every accepted example under `examples/lower-rust/` (`traffic`, `point`, `lookup`, `int_list`, and `tree`) runs two automated checks in CI (`test/muro_lower_rust_roundtrip_test.exs`):
  1. Lower `.rs` + `.laws` to `.muro`, check with `Muro.check_file`, emit Rust (`--backend rust`) and Rust tests (`--backend rust-test`), and compile and run the emitted Rust tests with `rustc --edition 2021 --test`.
  2. Compile a behavioural round-trip driver with `rustc --edition 2021` (in debug mode, with overflow checks active) linking both the original `.rs` module and the lowered-then-emitted `.rs` module, and assert identical outputs on every lowered function across a table of inputs covering boundary integers, wrapping overflow, checked overflow, division by zero, `i64::MIN / -1`, and recursive structures.

## Worked example

`examples/lower-rust/lookup.rs` defines two enums and four pure functions implementing a primary-with-fallback lookup:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    Empty,
    Found(u64),
    Denied(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lookup {
    Ok { value: u64, fresh: bool },
    Missing,
    Failed(u8),
}

pub fn resolve(primary: Entry, fallback: Entry) -> Lookup {
    match (primary, fallback) {
        (Entry::Found(v), _) => Lookup::Ok {
            value: v,
            fresh: true,
        },
        (Entry::Denied(code), _) => Lookup::Failed(code),
        (Entry::Empty, Entry::Found(v)) => Lookup::Ok {
            value: v,
            fresh: false,
        },
        (Entry::Empty, Entry::Denied(code)) => Lookup::Failed(code),
        (Entry::Empty, Entry::Empty) => Lookup::Missing,
    }
}

pub fn unwrap_or(res: Lookup, default: u64) -> u64 {
    match res {
        Lookup::Ok { value, .. } => value,
        Lookup::Missing | Lookup::Failed(_) => default,
    }
}

pub fn is_ok(res: Lookup) -> bool {
    match res {
        Lookup::Ok { .. } => true,
        Lookup::Missing => false,
        Lookup::Failed(_) => false,
    }
}

pub fn error_code(res: Lookup) -> Option<u8> {
    match res {
        Lookup::Failed(code) => Some(code),
        Lookup::Ok { .. } => None,
        Lookup::Missing => None,
    }
}
```

`examples/lower-rust/lookup.laws` states two universally quantified laws and ten closed equations about the lowered definitions:

```muro
def primary-found-wins : evidence Π (+ v : U64) → Π (+ fb : Entry) → {unwrap-or (resolve (entry-found v) fb) (toU64 0) ≡ v : U64} :=
  λ (+ v : U64) → λ (+ fb : Entry) → refl

def primary-denied-fails : evidence Π (+ c : U8) → Π (+ fb : Entry) → {error-code (resolve (entry-denied c) fb) ≡ wsome c : Opt U8} :=
  λ (+ c : U8) → λ (+ fb : Entry) → refl

def resolve-primary-hit : evidence {resolve (entry-found (toU64 42)) entry-empty ≡ lookup-ok (toU64 42) wtrue : Lookup} := refl
...
```

### Lower, check, and emit Rust tests

```
mix muro.lower --from rust examples/lower-rust/lookup.rs \
  --laws examples/lower-rust/lookup.laws \
  -o examples/lower-rust/lookup.muro

mix muro.check examples/lower-rust/lookup.muro
```

`mix muro.check` accepts the lowered book and all twelve laws (two universal proofs and ten closed equations):

```
Muro v0.28.10
All terms check. Design rule: evidence never becomes a run.
```

To emit the lowered code and its closed-equation laws as Rust tests and run them with `rustc`:

```
mix muro.emit examples/lower-rust/lookup.muro --backend rust
mix muro.emit examples/lower-rust/lookup.muro --backend rust-test > lookup_test.rs
rustc --edition 2021 --test lookup_test.rs -o lookup_test
./lookup_test
```

The emitted suite runs all ten closed equations as `#[test]` functions (`10 tests, 0 skipped`, `test result: ok. 10 passed; 0 failed`).

Other worked examples in `examples/lower-rust/`:

- `traffic.rs` / `traffic.laws`: state enum, boolean logic, universal 3-cycle proof (`cycle-three`).
- `point.rs` / `point.laws`: named struct, tuple struct, `const`, field access, update-by-construction, tuples, wrapping and checked arithmetic, universal lens laws (`set-x-keeps-y`, `set-x-sets-x`, `set-y-keeps-x`).
- `int_list.rs` / `int_list.laws`: recursive `Box<IntList>`, structural recursion, inductive proofs (`append-nil-right`, `append-assoc`).
- `tree.rs` / `tree.laws`: recursive binary `Box<Tree>`, two-child structural recursion, inductive proof (`mirror-involutive`).
