---
title: C
slug: c
order: 16
summary: Closed runs and pure session step functions as standalone C header and source files (<name>.h and <name>.c), integrated via muro.toml and muro gen. Repr codecs are not emitted.
---

# C

In brief: `muro emit path.muro --backend c` writes standalone `<name>.h` and `<name>.c` files next to the book containing the closed `run` definitions and each session as a pure step function. Pass `--prefix TEXT` to namespace symbols when linking multiple books into one binary. Inside a Mix project, `mix muro.emit path.muro --backend c` writes the same C bytes and also generates a NIF through `elixir_make`.

## Quick start

Emit C header and source files:

```
muro emit path.muro --backend c
muro emit path.muro --backend c --prefix admit_
```

To manage generated C files in a C or C++ project, add `muro.toml` at the project root and run `muro gen`:

```toml
muro = "0.29.66"
backend = "c"

[[modules]]
book = "muro/admit.muro"
target = "src/admit.c"
```

Run `muro gen --check` in CI to verify the generated files stay in sync with their books. See [The executable](binary.md).

## What is emitted

`--backend c` writes `<name>.h` and `<name>.c` next to the file and prints those paths. It emits `run` and `run internal`, and a session in the same book is a pure step. The host passes the state and an event. `muro__sess_<name>_step_word` takes a direction, a payload kind, and a `uint64_t` instead of that event. A data word is the constructor's number in this book. The name-string step remains. A word the kind does not accept is refused before the tag is stored, and `expected` is `word`. Each book's source defines `muro__sess_word_step` once, and every `step_word` in that book calls it. The function returns the next state and the action, or refuses an event the protocol does not allow. The actions are the ones the Elixir order checker takes on that step. Agreement with that machine is checked by a bounded walk: at most 14 states, and depth at most 6, including events the protocol does not allow. A foreign key and a position that is not a step are the same unexpected refusal. The host keeps the transport. There is no protocol loop. `down` is not a step. Init takes each initial nat as `uint64_t`, so a negative cannot be supplied, where the state machine's init raises on a negative. A meeting marked `may fail` is still refused (`c:mayfail`). A session the machine cannot represent, a payload with a `repr`, and an unboxed payload, including an unboxed type nested under boxed data, are refused (`c:session`). Ordinary all-nullary data is allowed as a session payload (the tag enum); `unboxed data` is still refused. A run the case calls is one this backend already emits. The value that run sees is built for the call and freed when the step finishes, including when a field of that value does not build. A nat inside that run is the integer `muro__nat`. The stepper stores it and does not cap it. `run internal` is `static`. Erased arguments are dropped. `muro__zero` is 0 and `muro__suc` adds one; overflow calls `muro__NAT_TRAP`, which raises `ArgumentError` in a NIF and aborts in standalone C. A data type whose constructors all have no live fields is an enum of those tags, passed by value, and `match` on it is a `switch` on the tag. `true` of `Bool` is tag `0` and `false` is tag `1`, in declaration order, so a C `if (b)` is not a test for `true`. `Unit` and user `data` with a fieldful constructor, indexed data included, are a tag plus fields. `match` on `Nat` is `if (n == 0)`. `match` on an atom and on declared data is a `switch`. `match` on `WBool` is a test of the `uint8_t`. `match` on `Opt` is a test of `tag`, and the payload is `val` by value. Division, remainder, and checked arithmetic declare that `Opt` struct even when the function returns the payload rather than the `Opt`. A `match` whose result is a string is `muro__str_empty()`. A `match` whose result is another struct, including `Slice` and `Bytes`, initializes the temporary with `{0}`. A pointer or a word still uses `0`. A constructor of an all-nullary data type is the enumerator, and its function returns that tag. A fieldless constructor of a type that also has fields is one static object, written as a designated initializer of the tag and the unused union member, and its function returns that address. A binder the arm does not use is not declared. An unused parameter is `(void)`. A static function the book does not call is marked unused. The generated file compiles with `-Wall -Wextra -Werror -std=c11`. A constructor with fields allocates through `muro__ALLOC`. `unboxed data` with a fieldful constructor is that same struct, returned by value. Its constructor is a compound literal and does not call `muro__ALLOC`. A field of unboxed data is the struct, not a pointer, and a boxed constructor may store one. An all-nullary `unboxed data` type is the same enum as ordinary all-nullary data. A pair that contains an unboxed struct is refused (`c:unboxed: run <name>: unboxed value in a pair`). A stream seed or environment that contains one is refused (`c:unboxed: run <name>: unboxed value in a stream`). An `Opt` of an unboxed struct is refused (`c:unboxed: run <name>: Opt of unboxed data`). An `Opt` that only a data field carries is `c:unboxed: type <name>: Opt of unboxed data`. A pair, stream seed, or environment may store an all-nullary data value by packing the tag in a pointer word. An `Opt` of all-nullary data stores the tag in `val` by value. An `Opt` of ordinary boxed data stores a pointer in `val`. `wsome t` sets `tag` to 1 and stores that payload in `val`. Every identifier is either a source spelling or a generated name. A source spelling is an injective encoding of the source identifier: `z` and `Z` are doubled, `_` is `zu`, `-` is `zd`, and `'` is `zq`. It gains `_k` when that encoding is a C keyword through C23, a typedef from `<stdint.h>` or `<stdbool.h>`, or a common function from the C library and POSIX (`true`, `read`, `malloc`). The encoding has no underscore, so a source `uint8_t` is `uint8zut` and does not spell the typedef. A spelling that is already taken, by an earlier definition or by a constructor function, gains a numeric suffix. A binder is claimed against every name visible in its scope, including type names. A source spelling contains no `__`. A helper, a step, a constructor argument, and a temporary are `muro__` plus a tag, so they always contain `__`. `a-b`, `a_b`, and `a_b_2` stay three functions. That spelling is the C, Rust, Zig, or JavaScript symbol. `--prefix TEXT` on this backend, and `c_prefix:` on a `:c` manifest entry, prepends TEXT to every run, including a `run internal`, to that book's session entry points, to each data struct, and to that struct's tag enum. TEXT is a C identifier and includes the separator (`admit_`). An empty prefix leaves every name as an unprefixed book emits it. `run internal` stays `static` and is not a header entry. Rust, Zig, JavaScript, and assembly do not take the prefix. A host export is the source name: the Elixir NIF maps it the same way as the Elixir backend and calls the prefixed symbol.

A `run` stream is a struct: the seed, an environment for values the step closes over, and a function pointer for the step. `unfold n (λ k → (k, suc k))` is `muro__stream_new` of `n` and that step. `uncons` calls the step and returns the head together with a new struct for the tail. The original seed stays in place, as `Enum.take` plus `Stream.drop` does on the Elixir backend. `examples/zeros.muro` and `examples/nats.muro` are the drivers. `Always` and `~` are evidence, so they are omitted. A lambda applied on the spot is a local: the argument is evaluated once and the body uses it. An unapplied lambda, and a call of a local function, are refused (`c:lambda: run <name>`).

A run of `U8`, `U32`, `U64`, `I64`, or `F32` is passed by value on C and Rust (and integer words on Zig). Signed wrapping on C is unsigned arithmetic, cast back. A shift at or past the width is not a host shift. Division by zero, and signed division of the minimum by −1, are not evaluated. Scalar `F32` runs (type `F32`, literals `f32`, and all ten operators `fneg`, `frsqrt`, `fadd`, `fsub`, `fmul`, `fdiv`, `fmin`, `fmax`, `flt`, `fle`) and `gfold2` runs from `std:gpu.muro` emit standalone C11 `float` code using bit helpers matching `Muro.F32` (canonical NaN `0x7FC00000`, signed-zero `fmin`/`fmax`, binary64-rounded `frsqrt`, with no `<math.h>` or `-lm` dependency) and allocate nothing in scalar `F32` runs. Whenever a book uses `F32`, `<name>.c` pins the IEEE-754 contract at the top of the file: compiling with `-ffast-math` or `__FINITE_MATH_ONLY__` fails with `#error`, FP contraction is disabled (`#pragma STDC FP_CONTRACT OFF` on Clang/non-GCC and `#pragma GCC optimize("fp-contract=off")` on GCC), and rounding is round-to-nearest-even. `Tensor`, `addt`, and `packI` are refused (`c:machine: run <name>`) and still emit on the Elixir backend. Other backends follow the table in [Machine numbers](machine.md#f32-and-tensor). A raw `ν`, `Always`, or `~` inside a `run` is refused (`c:stream: run <name>`). Evidence that mentions a string is omitted, the same way other evidence is. Elixir still emits a string as a binary, and JavaScript emits `{ string: "…" }`.

`Bytes` and `Slice` are one C type, passed and returned by value:

```
typedef struct { const uint8_t *p; size_t n; } muro__slice;
```

The header declares that typedef only when a run uses octets, under `#ifndef MURO__SLICE`, and with it a one-byte static empty buffer. Two headers that use octets define the typedef once. The empty buffer is marked unused, so a translation unit that includes the header and does not mention the buffer still compiles with `-Wall -Wextra -Werror`. `n == 0` and `p` points at that byte. `p` is never null. A literal is a `static const uint8_t` array in the function, and the value is `{p, n}` of that array. An empty literal uses the static empty buffer. `slice` is pointer arithmetic: an in-range span, including a length of zero, is `{s.p + off, len}` and shares the buffer. A span that starts past the end, or that does not fit, is the static empty value. `bytesCat` allocates once, `muro__ALLOC` of the combined length, and copies both sides. A combined length that would wrap `size_t` is `abort`, the same as an allocation failure. An empty concatenation does not allocate. The image never frees the buffer. A host buffer stays the host's: `muro__slice_of(p, n)` wraps it without copying, and a null pointer or a length of zero is the static empty value. The slice is a view into that buffer, or into a buffer `muro__ALLOC` returned. Its lifetime is the host's: the view dangles if the buffer is freed, or if the arena is reset, while the slice is still held. Read or copy what a call returns, then reset the arena cursor. Evidence that only mentions octets is omitted, and the rest of the book is unchanged. Elixir emits a binary: length is `byte_size`, a view is `:binary.part`, and an octet is `:binary.at`. JavaScript emits a `Uint8Array`. A view is a `subarray` of the same buffer. Cortex-M lowers slices and byte concatenation into a caller-provided buffer in the zero-heap protocol image (see [Cortex-M](cortex-m.md)).

A `Buf` of `U8`, `U32`, `U64`, or `I64` is a two-word value, passed and returned by value. `p` is not const. `U32` is:

```
typedef struct { uint32_t *p; size_t n; } muro__buf_u32;
```

`muro__buf_u8`, `muro__buf_u64`, and `muro__buf_i64` are the same shape. The header declares a kind only when the book uses it, under `MURO__BUF_U32` and the matching guards, after `#include <stddef.h>` under `MURO__BUF`. Each kind has a one-element static empty buffer, marked unused. `n == 0` points at that element and nothing indexes it. `withBuf` allocates with `muro__ALLOC` when the length is greater than zero, fills every element with the initial word, and calls `muro__FREE` on that pointer after the callback's result is computed. The freed pointer is the one `withBuf` allocated, kept apart from the header the callback moves. A length that does not fit in `size_t`, or a null allocation, calls `abort`. When Muro defines the default `muro__ALLOC`, it also marks `muro__ALLOC_DEFAULT`, and a buffer header defines `muro__FREE` as `free(p)` when `muro__ALLOC_DEFAULT` is set or as a no-op otherwise:

```
#ifndef muro__ALLOC
#define muro__ALLOC(n) malloc(n)
#define muro__ALLOC_DEFAULT 1
#endif
#ifndef muro__FREE
#ifdef muro__ALLOC_DEFAULT
#define muro__FREE(p) free(p)
#else
#define muro__FREE(p) ((void)(p))
#endif
#endif
```

A host that defines `muro__ALLOC` and does not define `muro__FREE` gets a no-op free, so a bump arena is not passed to `free`, while including a non-buffer header before a buffer header in the same translation unit still pairs `malloc` with `free`. A book with no buffer defines `muro__ALLOC` and `muro__ALLOC_DEFAULT` and does not declare `muro__FREE`. `let (a, b) = bufGet ...`, `bufLen`, and `bufSwap` are fused: the `Opt` (or the `U64` length) and the copied header are locals, and no pair is allocated. `bufSet` writes when the index is in range and the result is that header. An index past the end does not write. `bufGet` of an index past the end is `wnone`. A buffer pair that is not that fused `let`, an `Opt` of a buffer, and a buffer in a stream are `c:unboxed: run <name>: buffer in a pair`, `Opt of buffer`, or `buffer in a stream`. A `Buf` stored in a polymorphic slot, or loaded from a match on that slot (including through nested polymorphic wrappers), is `c:unboxed: run <name>: buffer in a polymorphic slot`. An unboxed struct stored in or read out of that slot is the same refusal when one of its fields holds a buffer, and `c:unboxed: run <name>: unboxed value in a polymorphic slot` when it does not. A monomorphic `Buf` field stays the struct, passed by value. A boxed struct that holds a buffer still passes the pointer. Rust, Rattle, Zig, and JavaScript refuse with `c:unsupported: run <name>: Buf`. Go, Python, Lean, V, Haskell, COBOL, Verilog, Elixir, and Bend refuse with `<backend>: unsupported Buf in <name>`. `mix muro.run` refuses with `elixir: unsupported Buf in <name>`. Assembly refuses with `asm:scope: run <name>: Buf`. The MBI image refuses with `mbi:buf in <name>`. WGSL prints `Buf is outside the U32 fragment`. Equation backends, OTP, the node call, family JSON, and Mermaid still accept a book whose buffer stays inside a run. The C text is trusted generated code, covered by differential tests against the checker and `Muro.IR.Eval`. There is no verified compilation.

A string is a different C type, also passed and returned by value:

```
typedef struct { const uint8_t *p; size_t n; } muro__str;
```

`n` is the number of UTF-8 octets, not the number of scalars. There is no trailing NUL, so scalar 0 is an octet in the buffer: `"a\u{0}b"` is `{0x61, 0x00, 0x62}` and `strLen` of it is 3. The header declares the typedef when a run uses a string, under `#ifndef MURO__STR`, and with it a one-byte static empty buffer. Two headers that use strings define the typedef once. The empty buffer is marked unused, so a translation unit that includes the header and does not mention the buffer still compiles with `-Wall -Wextra -Werror`. An empty string is `{p, 0}` of that byte, and `p` is never null. A literal is a `static const uint8_t` array in the function. `strEq` compares `n` and then the octets with `memcmp`, and does not allocate. `strLen` walks the lead bytes, counts scalars, and returns that count as a `muro__nat`. It assumes well-formed UTF-8. A string muro emits always is. A malformed host string, passed in over the FFI, may be miscounted. `strCat` allocates once, `muro__ALLOC` of the combined octet length, and copies both sides. A combined length that would wrap `size_t` is `abort`. An empty concatenation does not allocate. `strBytes` is `(muro__slice){s.p, s.n}`: the same buffer, no copy. A string stored in a pair slot or a stream seed is one heap copy of the struct; the octets stay where they are. Assembly refuses a string (`c:string: run <name>`).

The header is shaped like this:

```
#ifndef muro__H_halfzuok
#define muro__H_halfzuok
#include <stdint.h>
#ifndef muro__ALLOC
#define muro__ALLOC(n) malloc(n)
#define muro__ALLOC_DEFAULT 1
#endif
#ifndef MURO__PRELUDE
#define MURO__PRELUDE
typedef uint64_t muro__nat;
typedef uint64_t muro__slot;
typedef struct muro__unit muro__unit;
struct muro__unit { uint8_t muro__field_tag; };
#endif
muro__nat half(muro__nat n);
#endif
```

`MURO__PRELUDE` is the same guard in every book, so `muro__nat`, `muro__slot`, and `struct muro__unit` are defined once when two headers share a translation unit. A session header also names `muro__sess_status`, `muro__sess_dir`, and `muro__sess_tag`, and it guards `muro__sess_st` by the number of nat slots. Two session headers with that same count share the struct. A different count is a compile error. The unprefixed `muro__sess_init` and `muro__sess_step` prototypes are guarded the same way. A prefixed book emits those names with the prefix and does not use that guard, so they can sit beside an unprefixed book. Each data type has a tag enum (`muro__tag_Reply_replyzdok` is 0 when `reply-ok` is the first `Reply` constructor). The book has one flat word enum (`muro__word_<stem>_Reply_replyzdok`). A prefix is prepended to that word enum, to the tag enum, and to the data struct (`admit_Piece`, `admit_muro__tag_Piece`). These stay unprefixed: `muro__nat`, `muro__slot`, `struct muro__unit`, and the `MURO__PRELUDE` guard; the session status, direction, and payload enums and the `MURO_SESS_*` constants; `muro__sess_val`, `muro__sess_st`, and `muro__sess_res`; the `MURO__SESS_SLOTS` guard; `muro__slice` under `MURO__SLICE`, `muro__str` under `MURO__STR`, and `muro__buf_u8`, `muro__buf_u32`, `muro__buf_u64`, and `muro__buf_i64` under `MURO__BUF`; an `Opt` typedef name (`muro__opt_*`); the atom enum `muro__atom`; generated helpers (`muro__zero`, `muro__ALLOC`, `muro__ALLOC_DEFAULT`, `muro__FREE`, `muro__field_tag`); a constructor function and a union member, which keep the source spelling; and the static session helpers (`muro__sess_word_step`, `muro__sess_word_bad`, `muro__sess_src_*`, `muro__sess_build_*`, `muro__sess_free_*`). The Elixir function name stays the source name. An `Opt` of a word, `Nat`, `Unit`, a string, or a slice sits under `MURO__OPT_<PAYLOAD>`, and the field type is that shared payload. An `Opt` of data keeps `muro__opt_*` with no guard, because the field type is that book's struct spelling, prefixed when the book is. Two books that both emit an `Opt` of the same data type still share that name. Two books that both declare `Piece` can share a translation unit when each is emitted with its own prefix. Without a prefix they still cannot. Two session books with no prefix both define `muro__sess_init`.

`muro__ALLOC` is `malloc` unless you define it before the generated file is compiled. Every allocating constructor calls it, and so do `muro__mk_pair` and a stream's environment. A `Nat` is the integer and does not allocate. A constructor of an all-nullary type is the enumerator and does not. A fieldless constructor of a type that also has fields is a static object and does not. The pointer a fieldful constructor returns points into that storage. Read or copy it, then set the cursor back to the start. The next call reuses the block. The static objects stay where they are.

```
#define muro__ALLOC(n) arena_alloc(n)
```

```
muro__nat n = two();
/* n is the integer; it does not live in the arena */
arena_at = 0;
```

## Limits

- Repr codecs (`repr` declarations) are not emitted by `--backend c`.
- A meeting that marks a party `may fail` is refused with `c:mayfail`.
- `spec` and `evidence` definitions are erased and omitted from the emitted files.

## Related pages

- [Elixir](elixir.md#nifs-via-elixir_make) for building a C NIF inside a Mix project with `elixir_make`.
- [Cortex-M](cortex-m.md) for zero-heap ARM Cortex-M assembly output (`--backend asm`).
- [The executable](binary.md) for `muro.toml`, `--prefix`, and `muro gen`.
- [Emit](emit.md) for the backend overview and shared rules.
