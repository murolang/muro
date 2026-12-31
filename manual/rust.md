---
title: Rust
slug: rust
order: 15
summary: Closed runs, typed session steps, and typed choreography role machines as one Rust file, integrated via Cargo.toml [package.metadata.muro] and muro gen. Repr codecs are not emitted.
---

# Rust

In brief: `muro emit path.muro --backend rust` (or `mix muro.emit path.muro --backend rust`) writes `<name>.rs` next to the book. The file contains the book's closed `run` definitions, each session as a typed step machine in `pub mod muro__sessions`, and each role of a choreography as a typed machine in `pub mod muro__choreographies`.

## Quick start

Emit a standalone Rust file:

```
muro emit examples/ping.muro --backend rust
```

To manage generated Rust modules inside a Cargo crate, add a `[package.metadata.muro]` table to `Cargo.toml` (or a standalone `muro.toml` at the project root) and run `muro gen`:

```toml
[package.metadata.muro]
muro = "0.29.58"
backend = "rust"

[[package.metadata.muro.modules]]
book = "muro/rounding.muro"
target = "src/rounding.rs"
```

Run `muro gen --check` in CI to verify the generated `.rs` files match the books. The emitted Rust image (`--backend rust`) and shared runtime module (`--emit-runtime` / `rust-runtime`) leave `rustfmt` with default settings (editions 2021 and 2024) unchanged—the inner `#![allow(...)]` attribute and runtime module are formatted directly, and dynamically generated top-level items carry stable `#[rustfmt::skip]`—so `cargo fmt` is a no-op on committed `.rs` targets. See [The executable](binary.md).

## What is emitted

`--backend rust` writes `<name>.rs` next to the file and prints that path. `--runtime-module PATH` writes the book as `use PATH::*;` in place of its own copy of the runtime, so books emitted with the same path share `muro__slice`, `muro__Nat`, `muro__Erased`, `muro__Pair`, `muro__Stream`, and `muro__str`. `--emit-runtime` also writes that module beside the book, named after the last segment of PATH (`crate::muro_rt` is `muro_rt.rs`). The types, helpers, and fields in that module are `pub`, so a path such as `other_crate::muro_rt` is visible outside that crate. Without `--runtime-module`, the file is self-contained. `--fuel N` is how far the checker reduces each definition before the book is emitted, as for `muro check --fuel`. Every backend takes it. It prints the same closed run as the C backend. `run internal` is a private function. `muro__Nat` is a `u64`. An atom is one variant of a closed enum. A stream is a seed and a step. `muro__from_u64` is the integer and `muro__to_u64` reads it back. Identifiers use the same split as the C text: a source spelling contains no `__`, and a helper, a step, a constructor argument, or a temporary always contains `__`. A binder is claimed against every name visible in its scope, including type names. Rust reserves primitive types and the prelude names its runtime uses (`Clone`, `Copy`, `PartialEq`, `Eq`, `Fn`). It names `u64` as `::std::primitive::u64`, and it writes derives and `dyn Fn` with a full path. `half(4)` is `2` and `plus(2, 3)` is `5`, the same integers the Nat NIF returns. A term the C backend refuses is refused here, with the same reason, except an unboxed value in a pair, a stream, or an `Opt`: Rust emits those, and C and Zig still refuse them (`c:unboxed: run <name>: <reason>`). A data type whose constructors are all nullary is a plain `Copy` enum. It is not wrapped in `Arc`. An unboxed product is the enum, passed by value, and its constructor does not call `Arc::new`. An `Opt` of that product is `Option` of the enum. A pair of unboxed values is `muro__pair` of those values. Boxed data that is not an unshared recursive type, a pair, a stream, and an erased value are held in `Arc`, not `Rc`, so they are `Send` and `Sync`. A recursive boxed data type (or strongly connected component of mutually recursive boxed data types) that no run in the book clones, captures in a stream or `sliceFold` step, or passes through a cloned erased value is held in `Option<Box<muro__node_<T>>>` instead of `Arc`, which is also `Send` and `Sync`. When such a type has a single fieldless constructor (such as `nil` or `leaf`), that constructor is represented as `None` with no heap allocation. Matching on an unshared recursive value consumes the `Box` and reuses its allocation in place for one rebuilt constructor of the same type per path, with no `unsafe` code. Opening a pair moves both components out of `muro__Pair` so uniquely held values are unwrapped without cloning. Any recursive type that is cloned or shared stays on `Arc`. A `Nat` stored in one of those is the integer. A stream step is `Arc<dyn Fn(...) + Send + Sync>`. `muro__erase`, `muro__erase_opaque`, `muro__reveal`, and `muro__pair` require `Send` and `Sync`. An image that wraps those values in `Rc` and an image that wraps them in `Arc` are not a compatible pair. `Bytes` and `Slice` are `muro__slice`: a buffer, an offset, and a length. The buffer is a `&'static [u8]`, an `Arc<[u8]>`, or a `Grown(Arc<Vec<u8>>)` used when `muro__bytes_cat` grows in place. The runtime holds no raw pointer and has no `unsafe`, and `rustc -F unsafe_code -D warnings` accepts the file. A literal is a static array and allocates nothing. A length, an index, an equality, and a narrowing under one of them (`slice`, `sliceUntil`, `sliceAfter`) read a borrowed `&[u8]` or `&str`: a binder is read in place and a byte or string literal is a byte string, so none of them takes a share of a buffer. `muro__slice_eq` and `muro__slice_get` take `&[u8]`; `muro__str_eq` and `muro__str_len` take `&str`. `muro__bytes_sub`, `muro__bytes_until`, and `muro__bytes_after` narrow a borrowed view. A `sliceFold` step borrows its `Slice` captures and the rest of the input, so the loop does not increment a reference count on every octet. The accumulator stays by value. A step a stream also names keeps by-value parameters. A run that only reads a `Slice` or `String` parameter keeps its by-value signature and lends the parameter to a private `muro__ref_` function that takes it by reference; calls within the book call that function. A sub-slice, `sliceUntil`, `sliceAfter`, or `sliceUncons` that builds a `muro__slice` value, and a leftover a fold step keeps, are views of the same buffer: bounds-checked index arithmetic, plus a reference-count increment when that value is stored. No octet is copied. A binder the run reads at most once on every path is moved rather than cloned, so a unique `Arc` stays unique. `muro__bytes_cat` grows the left buffer in place when that buffer is uniquely held at offset 0; otherwise it allocates one new buffer. The result is freed when the last view of it drops. `muro__slice_static` wraps a `&'static [u8]` and `muro__slice_shared` wraps an `Arc<[u8]>`, neither by copying. `muro__slice_of` copies a borrowed `&[u8]`. `as_bytes()` reads the view and `len()` is its length. A string is `muro__str`, a `&'static str` or an `Arc<str>`, so it is always well-formed UTF-8. `muro__str_static`, `muro__str_shared`, and `muro__str_of` build one the same three ways, and `as_str()` and `as_bytes()` read it. `len()` counts UTF-8 octets. A string literal is a Rust string literal. Printable ASCII other than `"` and `\` is itself, and every other scalar is `\u{…}`. `strLen` counts scalars with `chars()`. `strCat` allocates one `Arc<str>`, freed when the last copy drops. A combined length that would wrap `usize` is `abort`, and so is `bytesCat`. `strBytes` is a `muro__slice` of the string's own buffer. Both types are `Clone`, `Send`, and `Sync`. A clone copies no octet. An unboxed value with a `Slice` field, directly or through nested unboxed data or `Opt`, derives `Clone` and not `Copy`. One whose fields are machine words and `WBool` stays `Copy`. The layout is not the C layout. A 0.22 Rust image and a 0.23 Rust image are not a compatible pair. A 0.23 Rust image and a 0.24 Rust image are not a compatible pair. A 0.24 Rust image and a 0.25 Rust image are not a compatible pair. A 0.25.4 shared runtime and a 0.25.5 shared runtime are not a compatible pair: `muro__slice_eq`, `muro__slice_get`, `muro__str_eq`, and `muro__str_len` now take `&[u8]` or `&str`, so a 0.25.4 book cannot compile against a 0.25.5 `--runtime-module` / `runtime_source/0` module, and a 0.25.5 book cannot compile against a 0.25.4 one. Regenerate the books and the module written by `--emit-runtime` together. A 0.25.5 shared runtime and a 0.26.0 shared runtime are not a compatible pair: `muro__Nat` is `u64`. A 0.25.5 book cannot compile against a 0.26.0 module, and a 0.26.0 book cannot compile against a 0.25.5 one. Regenerate those books and that module together.

The image differs from the one 0.22.14 writes. Regenerate every committed Rust module with `mix muro.gen`. A 0.22.14 image and a 0.22.15 image are not a compatible pair. A pair is four fields: the two erased components, a comparison, and a printer. `muro__pair` builds a pair whose components implement `PartialEq` and `Debug`. `muro__pair_raw` builds one from erased components. Both printers write each component. A component that implements `Debug` prints as that. A component that does not prints `..`, and the other component still prints, so a hidden half is `muro__Pair(3, ..)`. Two hidden components print `muro__Pair(.., ..)`. Equality asks both comparisons, so the result does not depend on which pair is on the left, and a pair equals itself. A component erased with `PartialEq` compares by that implementation. A component with no `PartialEq` compares by allocation. `muro__Erased` is the payload, that comparison, and that printer. A constructor of declared data is `pub`. `Nat` is `u64`, so `PartialEq`, `Debug`, and `Drop` are the primitive implementations. `Debug` prints the integer. Declared data that reaches itself through a boxed field frees with a heap-stack `Drop`, including two types that contain each other. Unshared recursive types held in `Option<Box<...>>` also implement `Clone` iteratively on a heap stack, and their `PartialEq` and `Debug` borrow nodes without cloning. When that data is comparable, `PartialEq` and `Debug` walk that cycle on a heap stack. `PartialEq` compares each field outside the cycle. `Debug` prints the number of nodes the walk visits and those fields. The text keeps the longest prefix of that print that fits in 1024 bytes and ends on a character boundary, and then `...`. A field that crosses that boundary contributes the bytes that fit, so a failing assert names the count and the payloads that fall in the prefix. Two values of equal shape that differ inside that prefix print different text. A field past the prefix is not formatted. The count includes every node the walk reaches, including nodes past the prefix. A shared node is counted again each time the walk reaches it. Comparing does not record a visited set. Each constructor allocates a fresh node. A clone shares a node, so a value the image builds is a DAG, and that sharing is not a cycle. Visiting that shared node again still compares equal. A node still on the path is a cycle, and `Debug` prints `...` there. That path is how a host-built cycle stops. The constructors do not build one. When that boxed cycle also stores itself inside a pair, `PartialEq`, `Debug`, and `Drop` walk into the pair on the same heap stack. A cycle reached only through a pair keeps the derived `PartialEq`, `Debug`, and `Drop`. A cycle that goes out through a boxed field and back only through a pair does too. One type holds the other in a boxed field, and the other holds the first only inside a pair. The pair is not an edge of the boxed-ref graph, so neither type is in an SCC, and neither is walked on the heap stack. A deep value of either shape can overflow the stack. `Unit` and comparable declared data that is not part of such a boxed cycle derive `PartialEq` and `Debug`. `Atom` derives `Debug` beside `PartialEq` and `Eq`. `muro__slice` and `muro__str` implement `PartialEq`, `Eq`, `Hash`, and `Debug` by their contents. `muro__slice` prints its octets as a list and `muro__str` prints as a quoted string. `muro__str` also implements `Display`.

A `match` on `WBool` is `true` and `false`. A `match` on `Opt` is `Some` and `None`, and an unused payload is `_`. `wsome` of ordinary data is `Some` of that value. A `match` whose result is `muro__slice` is that struct. Neither word match builds an `Arc`.

Fixed-length word buffers (`Buf U8`, `Buf U32`, `Buf U64`, `Buf I64`) lower to owned `Vec<T>` with zero `unsafe`, move-only ownership, fused `let` on `bufLen`/`bufGet`/`bufSwap`, in-place `get_mut` writes on `bufSet` and `bufSwap`, and scoped `vec![init; len]` allocation inside `withBuf` (checked by `Muro.IR.Check` before and after sharing). Unlike C, wrapping a `Buf` in a polymorphic container or an unfused pair compiles in Rust (erased through `muro__Erased` and cloned on `muro__reveal`), and `c:unboxed: run <name>: buffer in a polymorphic slot` is refused only when `bufLen`, `bufGet`, `bufSet`, or `bufSwap` directly inspects an opaque polymorphic slot. Directly self-tail-recursive runs (including those with borrowed `Slice` or `String` parameters, keeping invariant borrows as `&T` and using `std::borrow::Cow` for changing borrows with zero `unsafe`) lower to `'muro__tco: loop` with parameter reassignment and `continue 'muro__tco`, running in constant stack space.

`rustc` translates this text. `cc` translates the C. CompCert is the high-assurance C translator. Neither is the proof. There is no verified compilation. After the proved fragment, tests and trust take over.

A session in the same book is also written, in `pub mod muro__sessions`. Each resting position of an end is its own type. A step consumes the state and returns the next one, so a state that was already stepped cannot be stepped again. A step the protocol may refuse returns `Result`; the refusal hands the unchanged state back, with a reason: the payload misses a bound or a length, the nat misses the evidence bound, an index did not evaluate, or no arm of a `case` names the value. A finished session is closed with `finish()`. Every state is `Send`, `Sync`, and `'static`, so a live session can move to another thread mid-protocol. The module has no `unsafe` and no `Rc`, and `rustc -F unsafe_code -D warnings` accepts the file. The host keeps the transport. A `Nat` is `u64`. A `Bit` is `Bit`. A pick is `Pick`. A pair is a tuple, a record is a struct, a vector is `Vec`, and a data type is an enum. Recursive fields are held in `Arc`. A session the state machine cannot represent, or whose payload the module cannot name, is omitted with a comment that names the reason. The runs of the book are emitted either way. A book that marks a party `may fail` is still refused with `c:mayfail`. The page is [Sessions](sessions.md).

```rust
#[path = "meet.rs"]
mod meet;
use meet::muro__sessions::*;

fn main() {
    let s = Ping::start();
    let s = s.recv(&7);
    s.send(&8).finish();
}
```

`Ping::start` is the first receive of `session ping`. The host reads `7` from its transport, then writes `8`. A host that keeps the end in a field stores the session enum and matches on it to take the next step.

A choreography in the same book is written as one typed machine for each role, in `pub mod muro__choreographies`. The module follows `muro__sessions`: each resting position of a role is its own type, a step consumes the state and returns the next one, a state is `#[must_use]`, not `Clone`, `Send`, `Sync`, and `'static`, and the module has no `unsafe`. A role follows the whole choreography in the order it is written, with every peer at once. A message from `a` to `b` is a `send` of `a` and a `recv` of `b`. A choice by `p` is a `choose` of `p` and a `branch` of every other role. Roles that took no part in an arm of a choice still branch on it, as the plain-merge projection requires. A choreography is the roles it names, so the names are flat: for choreography `shop`, `ShopRole` lists the roles, `ShopChoice1`, `ShopChoice2`, and so on, are the choices in written order, and role `buyer` is the enum `ShopBuyer` with one struct for each resting position (`ShopBuyerSend1`, `ShopBuyerRecv1`, `ShopBuyerChoose1`, `ShopBuyerBranch1`) and `ShopBuyerDone`. `pub mod shop` re-exports them short: `shop::Role`, `shop::Choice1`, and `shop::buyer::Send1`.

A send or a receive names its peer and label in `PEER` and `LABEL`. A payload is a Rust value written as in `muro__sessions`, and a payload that misses a bound or a length its type states returns `Result` with `Refused`, the unchanged state handed back. A `Unit` payload takes no argument. The chooser has one method for each arm (`buyer.buy()`) and `choose(ShopChoice1)`, which returns `ShopBuyerChoose1Next`, an enum of the next states. Every other role takes the arm the host read from its transport in `branch(ShopChoice1)`. A choice of three or more arms is one state with one method for each arm. An arm label that is a Rust keyword, or repeats a method name, is claimed with a numeric suffix (`match_2`). `ShopRole::name`, `ShopChoice1::label`, and `ShopChoice1::from_label` map the written names to the host's transport. A role enum `ShopBuyer` holds any resting position for a host that keeps the role in a field, and has `expected`, `peer`, `label`, and `is_done`. The host keeps the transport and carries each message to the role the step names.

A choreography has no recursion, so a role is a finite machine. A choreography that the module cannot name a payload for is omitted with a comment that gives the reason, and the runs and sessions of the book are emitted either way. A book with no choreography has no `muro__choreographies`, and its text is the one it was.

```rust
#[path = "two_phase_commit.rs"]
mod book;
use book::muro__choreographies::*;

fn main() {
    let s = TwoPhaseCommitAlice::start().recv();
    let s = s.send();
    match s.branch(TwoPhaseCommitChoice1::Commit) {
        TwoPhaseCommitAliceBranch1Next::Commit(s) => s.recv().finish(),
        TwoPhaseCommitAliceBranch1Next::Abort(s) => s.recv().finish(),
    }
}
```

See [Choreography](choreography.md#rust).

## Limits

- `gfold2` runs from `std:gpu.muro` lower to nested `for` loops over `Vec F32 n` with `Muro.F32`-exact `f32` helpers (including canonical NaN `0x7FC00000`, signed-zero `fmin`/`fmax`, and binary64-rounded `frsqrt`). Other `F32` operator runs keep the refusal rules in [Machine numbers](machine.md#f32-and-tensor).
- Repr codecs (`repr` declarations) are not emitted by `--backend rust`.
- A meeting that marks a party `may fail` is refused with `c:mayfail`.
- A choreography whose payload cannot be named in the emitted Rust module is omitted with a comment giving the reason; the book's runs and sessions are still emitted.
- `spec` and `evidence` definitions are erased and omitted from the emitted file.

## Related pages

- [Rust tests](rust-test.md) to emit closed equations as a Rust `#[test]` suite calling the emitted Rust.
- [Lowering Rust](lower-rust.md) to lower a pure total subset of Rust into Muro source for checking.
- [Rattle](rattle.md) for the Rattle backend mirroring Rust without unchecked arithmetic or raw slice indexing.
- [Choreography](choreography.md) for multi-party protocol rules.
- [The executable](binary.md) for `Cargo.toml` `[package.metadata.muro]`, `muro.toml`, and `muro gen`.
- [Emit](emit.md) for the backend overview and shared rules.
