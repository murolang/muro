# Flat indexed buffers (Design RFC for #496)

Status: phase 1 of Section 11 is implemented (surface syntax, checker, IR buffer operations, C emit, and `agda/Muro/Buf.agda` outside `Tm`). The other execution backends refuse a buffer by name. Phase 2 and phase 3 in Section 12 are not implemented. Sections 3 to 10 record the design phase 1 followed, including alternatives that were not chosen.

## 1. Problem

Muro currently has no flat mutable or indexed word array type. A dynamic-programming row or numeric scratch buffer has to be represented as an algebraic linked list (such as `data Row` with `rnil` and `rcons`) and rebuilt node by node on every step. On the Wagner-Fischer Levenshtein benchmark cited in #496, even with a per-pair bump arena in C, the linked-list `Row` build takes 189.8 ms versus 66.1 ms for hand-written C with a flat `uint32_t` array (about 2.9x slower), because every cell allocates a `Row` node and chases pointers instead of reading and overwriting a contiguous array in place.

The goal is a flat indexed buffer type for machine words with:

- total indexed read and write semantics in the checker and evaluator;
- static single-use (affine or linear) ownership so backends can lower writes to in-place array stores without aliasing or runtime reference counting;
- contiguous array lowering on native and managed backends (C, Rust, Zig, Go, V, JavaScript, and others);
- clear bounds guarantees, preserved termination/descent checking, and an explicit boundary for what is proved in Agda versus tested in emitters.

## 2. What already exists in Muro (and what it does not cover)

Several existing features cover parts of this problem, and the design should build on them rather than duplicate them:

| Existing feature | Where it lives | What it covers | What is still missing for #496 |
| --- | --- | --- | --- |
| `Bytes` and `Slice` | `lib/muro/bytes.ex`, `lib/muro/check.ex`, `agda/Muro/Bytes.agda` | Contiguous `U8` sequences lowered to pointer + length (`muro__slice` in C, `Arc<[u8]>` / `&'static [u8]` in Rust, `Uint8Array` in JS, `[]byte` in Go, `ByteArray` in Lean). Total `U64`-checked `sliceGet`/`bytesGet : Opt U8`, `sliceLen`/`bytesLen : U64`, `sliceFold`/`bytesFold`. | `U8` elements only (no `U32`, `U64`, `I64`). Both `Bytes` and `Slice` are in `Data` (`+` copyable) and immutable; there is no indexed write (`set`). Only Rust `muro__bytes_cat` opportunistically grows a unique `Arc` at offset 0. |
| Ownership algebra (`Muro.Own`) | `agda/Muro/Own/{Share,Perm,Heap,Run,Image,Example}.agda`, `manual/ownership.md` | Standalone `--safe --without-K` fractional permission algebra (`k/w` shares), sidecar buffer heap (`live (List N)` / `dead` / `vacant`), exclusive write authorization (`write-excl`, `reader-excludes-write`), framing (`frame`, `frame-slot`), erasure (`erase-agrees`), and sidecar pairing with `Muro.IR.Soundness.ev` (`heap-of-run`). | Still disconnected from surface syntax, `Tm`, `Muro.Check`, `Muro.Grade`, and the emitters. Phase 1 added `with_buf`, `buf_len`, `buf_get`, `buf_set`, and `buf_swap` to `Muro.IR`. The region frees the buffer when `withBuf` returns; there is no first-class `bufFree`. `Muro.Own` does not import `Muro.Grade` or `Muro.Base.Qty`. |
| `Muro.IR.Loop` and `inout` | `lib/muro/ir/loop.ex`, `lib/muro/emit/c.ex` | Lowers `sliceFold`/`bytesFold` to inline `while` loops in C and rewrites tail calls passing an affine/linear `unboxed data` accumulator once into `{:inout, f, args}` (`static void muro__io_N(..., T *p)`). | Covers fixed-field `unboxed data` structs only, not dynamically sized flat arrays with indexed read/write. Only `Muro.Emit.C` consumes `Muro.IR.Loop`. |
| `Vec A n` and `Fin n` | `examples/vec.muro`, `lib/muro/std/gpu.muro`, `lib/muro/emit/wgsl.ex` | Length-indexed vectors with compile-time bounds via `Fin n` (`lookup` erases `n`), and whole-array data-parallel GPU combinators (`gmap`, `gzip`, `ggen`, `ggather`, `greduce`, `gscan`) lowered to WGSL `array<u32>` / `array<f32>`. | On CPU backends `Vec` is a heap-allocated `vcons` list and `Fin n` is an `O(i)` heap-allocated `fsuc` Peano chain (`manual/machine.md`). WGSL handles pure data-parallel combinators only, not sequential loop-carried DP recurrences. |
| `Tensor D S` | `examples/nx_add.muro`, `lib/muro/check.ex` | Wraps `%Nx.Tensor{}` for Elixir `Nx` (`addt`, `packI`). | Refused on C, Rust, Zig, and other native backends (`c:machine`). No indexed element read/write or in-place update. |
| Cortex-M0 `AsmBcat` | `lib/muro/emit/asm_bcat.ex` | Caller-provided `(out_p, out_cap)` output buffer with static upper-bound analysis and `muro_trap` on overflow for `bytesCat`. | Append-only `Bytes` construction on Cortex-M0, not random-access read/write buffers. |

Two direct consequences of this audit shape the design:

1. `unboxed data` plus `sliceFold` plus `Muro.IR.Loop` already give C a zero-allocation `while` loop over `Slice` inputs with stack-local loop state (`examples/unboxed.muro`). Allowing `Buf E` as a field of `unboxed data` (just as `Slice` is already allowed in `lib/muro/check.ex` `unboxed_type/3`) immediately lets DP inner loops carry `(j, diag, left, row)` on the stack with zero per-cell heap allocation.
2. Muro's affine/linear binder discipline already tracks single use, so surface programs do not need `Muro.Own`'s fractional split/join ghost operations or a Rust-style borrow checker. Instead, read operations thread the buffer handle back in a pair, keeping uniqueness purely affine/linear.

## 3. Concrete v1 proposal: surface syntax and types

This section specifies the recommended v1 design: unindexed `Buf E` over fixed-width machine words with total `U64`-checked access and region-scoped allocation (`withBuf`). Section 5 compares this against length-indexed `Buf E n` with static `Idx n` bounds, and Section 11 lists the decisions that need maintainer sign-off before implementation.

### 3.1 Element types and buffer type former

- Type former: `Buf E`, where `E` WHNFs to one of the four fixed-width word types `U8`, `U32`, `U64`, or `I64` (`Muro.Ast.word_kind/0`).
- `Buf` is a spec-only type former, matching `Opt`, `Bytes`, and `Slice`. Writing `Buf U32` as a term in `run` or `evidence` is refused (`no promotion: Buf is an erased term`).
- `Buf E` is a valid `run` type (`run_ty` returns `true` for `{:buf, elem}`), so `run` definitions may accept, return, and bind `Buf E` values.
- `Buf E` is **not** `Data` and **not** `Copyable` (`is_data` and `is_copy` return `false`, matching `Stream`). Therefore `+ (b : Buf E)` is always refused.
- `Buf E` is permitted as a live affine/linear field of `unboxed data` (alongside `U8`, `U32`, `U64`, `I64`, `WBool`, and `Slice`), because its native handle is fixed-size (pointer + length, or a single header pointer; see Section 7.1).
- Why restrict v1 elements to `{U8, U32, U64, I64}`?
  - Every element is a fixed-width, copyable `Data` value, so `bufGet` returning a copy of an element can never duplicate a non-copyable resource (such as a `Stream` or another `Buf`), and no buffer can hold a nested `Buf` (which also guarantees region-escape safety for `withBuf`).
  - All four word kinds already exist on every machine backend.
  - `F32` (for numeric/ML loops) and `Data`-only `unboxed data` structs are natural Phase 2 extensions, with `F32` inheriting the existing `Muro.Emit.F32Refuse` policy.

### 3.2 Primitives and grammar

Following `manual/grammar.md` (camelCase primitive keywords taking `atom` arguments, matching `sliceLen`, `sliceGet`, `sliceFold`, `bytesCat`):

```
atom ::= ...
       | "Buf" atom
       | "withBuf" atom atom atom atom atom
       | "bufLen" atom
       | "bufGet" atom atom
       | "bufSet" atom atom atom
       | "bufSwap" atom atom atom
```

Keywords added to `Muro.Words`:
- `@types`: `Buf`
- `@term`: `withBuf`, `bufLen`, `bufGet`, `bufSet`, `bufSwap`

Intended signatures (each operation is a saturated kernel form, not a first-class polymorphic function value, matching `sliceGet` and `sliceFold`):

| Form | Argument types | Result type | Meaning |
| --- | --- | --- | --- |
| `Buf E` | `E in {U8, U32, U64, I64}` (checked in `spec`) | `Type` (in `spec` only) | Flat contiguous mutable buffer of `E`. |
| `withBuf E n init R f` | `E` word kind, `n : U64`, `init : E`, `R : Type` (`Data`, hence `Buf`-free), `f : Π (b : Buf E) → R` | `R` | Allocates a fresh buffer of length `n` filled with `init`, evaluates `f b`, frees the buffer on return, and yields the `R` result. |
| `bufLen b` | `b : Buf E` | `U64 × Buf E` | Returns the buffer's length and hands the unique handle `b` back. |
| `bufGet b i` | `b : Buf E`, `i : U64` | `Opt E × Buf E` | Returns `(wsome b[i], b)` when `i < len(b)`, or `(wnone, b)` when `i >= len(b)`. |
| `bufSet b i v` | `b : Buf E`, `i : U64`, `v : E` | `Buf E` | Overwrites slot `i` with `v` in place when `i < len(b)`; leaves `b` unchanged when `i >= len(b)`. |
| `bufSwap b i v` | `b : Buf E`, `i : U64`, `v : E` | `Opt E × Buf E` | When `i < len(b)`, reads old `b[i]` and writes `v` in place, returning `(wsome old, b')`; otherwise returns `(wnone, b)`. |

Why `bufGet`, `bufLen`, and `bufSwap` return a pair `(result, b)`:
- In Muro's affine/linear type system without borrowing, reading a buffer consumes the binder `b`. Returning the handle alongside the read value (`let (optUp, row1) = bufGet row j in ...`) preserves single-use statically with zero borrow-checker or lifetime syntax.
- `bufSet` returns `Buf E` directly (total no-op on out-of-range index, matching `slice` returning empty on out-of-range spans) so callers never lose the buffer handle on an out-of-bounds index and can chain writes ergonomically (`bufSet (bufSet b i1 v1) i2 v2`).
- In C (and other native backends), `let (v, b1) = bufGet b i in body` is fused so no heap `muro__pair` is allocated (Section 7.1).

### 3.3 Why scoped `withBuf` instead of (or before) first-class `bufNew` / `bufFree`

`withBuf` solves memory reclamation cleanly under Muro's existing affine core without requiring mandatory linear (`%1`) types:

1. **No escape:** Requiring `R` to satisfy `is_data(R)` (with the tightened `is_data` rule in Section 4.3) guarantees `R` cannot be `Buf E`, a pair/option/`data` containing `Buf E`, a `Stream`, a closure capturing `Buf E`, or an abstract type variable. Because `Buf` elements are words only, an inner `withBuf` pointer also cannot be stored inside an outer `withBuf` buffer.
2. **No leaks under affine drop:** Muro's default binder quantity is affine (`%0`, at most once), and `letp` (`let (a, b) = e in t`) always binds `a` and `b` as `:affine` (`lib/muro/check.ex`). With `withBuf`, even if a branch drops `b` early (for example after extracting the final `U32` answer in `levenshtein`), `withBuf` retains the raw allocation in its own frame and frees it unconditionally when `f` returns `R`.
3. **No double-free:** Without a user-callable `bufFree`, a buffer allocated by `withBuf` can never be freed twice, even when two nested `withBuf` buffers are swapped inside a loop: each `withBuf` frees the specific allocation it created, not whichever handle a local variable currently points to, and neither allocation can escape the inner `withBuf` return type `R`.
4. **First-class extension (optional):** If the maintainer also wants functions that return a freshly built buffer across a call or host FFI boundary, `bufNew E n init : Buf E`, `bufFree : Buf E → Unit`, and/or `bufToBytes : Buf U8 → Bytes` can be added. Note that combining `withBuf` with a user-callable `bufFree` on the same `Buf E` type would allow double-free unless `withBuf` is dropped in favor of `bufNew`+`bufFree` (or arena-managed allocation) or `bufFree` is omitted from scoped buffers. This is listed as Maintainer Decision 2 in Section 11.

### 3.4 Reduction on closed terms (`whnf` and `conv`)

In `Muro.Check`, buffers are purely functional values during type checking and conversion, so closed equations reduce by `refl` (matching `Bytes` and `Slice`):

- Internal checker value (not surface syntax, just like closed `{:nat, n}` and `{:blit, bin}`): `{:buflit, elem_kind, values}` where `values` is a flat list/tuple of length `n` of integer residues modulo `2^w`.
- `withBuf E n init R f`: when `n` reduces to a closed `U64` literal `k` and `init` reduces to a closed word literal of kind `E`, `whnf` constructs `{:buflit, E, List.duplicate(init, k)}` (spending fuel proportional to `k`, failing cleanly with `out of fuel` if `k` exceeds the fuel budget) and beta-reduces `app(f, buflit)`.
- `bufLen {:buflit, _, vs}` -> `{:pair, {:word, {:lit, :u64, length(vs)}, []}, {:buflit, _, vs}}`.
- `bufGet {:buflit, k, vs} {:word, {:lit, :u64, i}, []}` -> `{:pair, wsome(vs[i]), buflit}` if `i < length(vs)`, else `{:pair, wnone, buflit}`.
- `bufSet {:buflit, k, vs} {:word, {:lit, :u64, i}, []} v` -> `{:buflit, k, put_at(vs, i, v)}` if `i < length(vs)`, else `{:buflit, k, vs}` (when `v` reduces to a closed word literal of kind `k`, or an open term of type `E` if `{:buflit, ...}` stores terms).
- `bufSwap` reduces analogously to `bufGet` followed by `bufSet`.
- Conversion compares `{:buflit, k, vs1}` and `{:buflit, k, vs2}` element-wise when both are closed; open buffer expressions compare structurally as neutral terms (`conv_n`).

## 4. Typing, grades, and uniqueness invariants

### 4.1 Bidirectional typing rules

Using Muro's judgment `sigma, Gamma |- [m] e => A | u` (infer) and `sigma, Gamma |- [m] e <= A | u` (check), where `m in {run, evidence, spec}`:

1. **Type former (`=>-bufty`):**
   - In `run` or `evidence`: refuse with `no promotion: Buf is an erased term`.
   - In `spec`: check `E` WHNFs to one of `U8`, `U32`, `U64`, `I64` (`word_kind/1`). Infer `Type` with zero uses. Any other `E` is refused with `Buf element type must be U8, U32, U64, or I64`.

2. **Scoped allocation (`=>-withbuf`):**
   Given `withBuf E n init R f` in mode `m`:
   - Check `E` in `spec` as a valid buffer word kind.
   - Check `n <= U64 | un` in mode `m`.
   - Check `init <= E | ui` in mode `m`.
   - Check `R` is a small type (`check_ty` in `spec`) AND `is_data(R) == true` (with tightened `is_data` from Section 4.3; otherwise refuse with `withBuf result type must be Data (cannot contain a buffer)`).
   - Check `f <= Π (b : Buf E) → R | uf` in mode `m` (allowing either unmarked affine `(b : Buf E)` or linear `(%1 b : Buf E)` if `f` explicitly asks for `%1` via an accepted `Π`-check or fixed affine expected type; recommending affine `Π (_ : Buf E) → R` to match `fold_fun` in `lib/muro/check.ex`).
   - Combine uses: `u = combine(m, un, combine(m, ui, uf))`.
   - Infer type `R` with uses `u`.

3. **Length (`=>-buflen`):**
   Given `bufLen b` in mode `m`:
   - Infer `b => T | ub`, WHNF `T` to `Buf E` (otherwise refuse with `bufLen expects a Buf`).
   - Infer type `U64 × Buf E` with uses `ub`.

4. **Read (`=>-bufget`):**
   Given `bufGet b i` in mode `m`:
   - Infer `b => T | ub`, WHNF `T` to `Buf E` (otherwise refuse with `bufGet expects a Buf`).
   - Check `i <= U64 | ui` in mode `m`.
   - Combine `u = combine(m, ub, ui)`.
   - Infer type `Opt E × Buf E` with uses `u`.

5. **Write (`=>-bufset`):**
   Given `bufSet b i v` in mode `m`:
   - Infer `b => T | ub`, WHNF `T` to `Buf E` (otherwise refuse with `bufSet expects a Buf`).
   - Check `i <= U64 | ui` in mode `m`.
   - Check `v <= E | uv` in mode `m`.
   - Combine `u = combine(m, ub, combine(m, ui, uv))`.
   - Infer type `Buf E` with uses `u`.

6. **Swap (`=>-bufswap`):**
   Given `bufSwap b i v` in mode `m`:
   - Infer `b => T | ub`, WHNF `T` to `Buf E`.
   - Check `i <= U64 | ui` and `v <= E | uv` in mode `m`.
   - Combine `u = combine(m, ub, combine(m, ui, uv))`.
   - Infer type `Opt E × Buf E` with uses `u`.

### 4.2 Interaction with affine, `%1`, and `(c, t)` grades

- Every `Buf E` binder may be affine `(b : Buf E)` / `(%0 b : Buf E)`, linear `(%1 b : Buf E)`, graded `(b : (1, 0) Buf E)` or `(b : ([0, 1], 0) Buf E)`, or erased `(-b : Buf E)`.
- Any grade whose `Muro.Grade.kernel_qty/1` is `:reuse` (`+`, `ω`, exact `n >= 2`, or interval with upper bound `>= 2` or `ω`) is refused by `guard_copy` because `Buf E` is not copyable.
- In `Muro.Grade.walk/3`:
  - `{:bufty, e}` walks `e` in `:spec`.
  - `{:withbuf, e, n, init, r, f}` walks `e` and `r` in `:spec`, and `[n, init, f]` in `mode`.
  - `{:buflen, b}`, `{:bufget, b, i}`, `{:bufset, b, i, v}`, `{:bufswap, b, i, v}` walk all term operands in `mode` and add their use maps.
- Notice one subtlety in Muro's current `%1` checker (`lib/muro/check.ex` line 406): `combine_alt` across `match` arms uses `max_uses`, so `%1` currently rejects 0 uses across all arms, whereas `Muro.IR.Check` checks every live path for `:linear`. Because `withBuf` guarantees deallocation even on affine drops and uniqueness depends only on the upper bound `<= 1` (never `>= 1`), in-place mutation soundness requires only affinity (`<= 1` use per path), not exact linearity.

### 4.3 Critical aliasing holes in the current checker that MUST be closed

Auditing the current codebase revealed three places where Muro's existing rules do not yet prevent aliasing a non-`Data` resource like `Buf E`. Closing all three is mandatory before lowering `bufSet` to in-place mutation:

1. **`is_data` on `data` declarations (`lib/muro/check.ex:1779`, `agda/Muro/Data.agda:67`, `lib/muro/ir/check.ex:1266`):**
   - Today, `Muro.Check.is_data/3` checks a declared data type `D` by inspecting only `Enum.take(as, length(d.params))` (its type parameters), **not** its constructor fields. `Muro.IR.Check.data_lay?/1` likewise returns `true` for every `{:data, _}` unconditionally.
   - As a result, a parameterless wrapper:
     ```muro
     data Box : Type where
       box : Π (b : Buf U32) → Box
     ```
     (or `unboxed data RowState` holding a `Buf U32`) would pass `is_data`, allowing `+ (x : Box)` and letting `dup (box b)` duplicate the buffer handle into two live aliases.
   - **Required fix:** Extend `is_data` (and `Muro.IR.Check.data_lay?/2` with `book`) so a declared data type `D` is `Data` only when its parameters are `Data` AND none of its live (non-erased) constructor fields transitively contains a `Buf` (or, more strictly, every live constructor field is `Data`, guarding recursion with a visited set). Note: checking the strict version (`all live fields are Data`) also closes the same pre-existing hole for `Stream` wrapped in a `data` type, while checking `Buf`-freeness alone is guaranteed not to break any existing book that puts a `+` function field in a `data` type and marks that `data` type `+`. This choice is flagged as Maintainer Decision 3.

2. **Repeatedly invoked step closures (`lib/muro/check.ex:3485` and `:3790`):**
   - Today, `sliceFold`/`bytesFold` (`:bfold`/`:afold`) and `unfold` (`:unf`) infer or check their step lambda `f` and combine its free-variable uses `fu` directly (`combine(m, zu, fu)`), **without** scaling `fu` by `scale_omega`.
   - Because `sliceFold` executes `f` once per byte of the input slice (0, 1, 2, ... times) and `unfold` executes `f` on every `uncons`, capturing an affine outer `b : Buf E` inside `f` (instead of threading `b` through the fold accumulator or stream seed) would let a single affine binder `b` be mutated repeatedly across iterations.
   - **Required fix:** Inside `sliceFold`, `bytesFold`, and `unfold`, any variable captured free by `f` whose type is or transitively contains `Buf` must be refused (or `fu` must be scaled with `scale_omega` for all non-`Data` captures, or for all captures if compatible with existing books). A buffer used inside a fold must be threaded through the fold accumulator (as in the Levenshtein example in Section 10). Any new loop combinator (`forU64` / `forIdx`) should apply `scale_omega(fu)` unconditionally from day one.

3. **`Muro.IR.Share` CSE and hoisting (`lib/muro/ir/share.ex`):**
   - `Muro.IR.Share` assumes calls are freely shareable and hoists repeated calls into `:reuse` `let` bindings.
   - Hoisting a call that returns `Buf E` (or a struct containing `Buf E`) would alias two independent buffers into one `:reuse` variable; hoisting or duplicating a term mentioning a `Buf` variable would violate single use.
   - **Required fix:** Teach `Muro.IR.Share` a `buf_lay?(lay, reps)` predicate: never CSE, hoist, or duplicate any call or term whose result layout, operand layouts, or free variables contain `{:buf, _}` (directly or inside a pair/option/data struct). Note that `Muro.Check.whnf_app` already shares only `:reuse` (`+`) arguments, so `whnf` never duplicates a `Buf` binder.

4. **Top-level nullary definitions:**
   - Because `withBuf` returns a `Data` type `R`, a top-level `def` cannot return a bare `Buf E` under `withBuf`-only. If first-class `bufNew` is later added, a nullary `def` returning `Buf E` must stay a fresh call on every reference (never folded into a shared static global in C or CSE-hoisted in `Share`).

## 5. How bounds are guaranteed: comparing the two options

Issue #496 leaves two bounds mechanisms on the table: runtime-checked access returning an option, or a length-indexed buffer type. Both are viable in Muro; they sit at different points on the simplicity vs. static-guarantee spectrum.

### Option 1 (Recommended for v1): Unindexed `Buf E` with total `U64`-checked access

- Indices are `U64`; `bufGet` / `bufSwap` return `Opt E × Buf E`; `bufSet` is a total no-op when `i >= len`.
- **Advantages:**
  - Matches `Bytes` and `Slice` (`sliceLen : U64`, `sliceGet : Slice → U64 → Opt U8`, `slice` total clamping). Host string/slice lengths already arrive as `U64`, so DP loops over `Slice` inputs need zero `Nat <-> U64` plumbing.
  - Adds only one type former (`Buf E`) and no dependent index elimination rules.
  - Naturally compatible with future growable buffers (`bufPush` / `bufResize`) without changing types.
  - Predictable runtime cost: one unsigned compare `if (i < b.n)` per access (often hoisted or predicted in tight loops, negligible compared to the 2.9x linked-list pointer chasing and allocation overhead).
- **Trade-offs:**
  - Off-by-one index bugs are caught at runtime (`wnone` on read, no-op on write) rather than rejected by `muro check`.

### Option 2 (Alternative or Phase 2): Length-indexed `Buf E n` (`n : Nat`) + kernel `Idx n`

- Type formers: `Buf E n` where `n : Nat`, and `Idx n` (a copyable `Data` type representing an integer `0 <= i < n`, erased `n` in IR and lowered to bare `uint64_t` in C/Rust/Zig/V).
- Operations:
  - `withBuf E n init R f` takes `n : Nat` (already `uint64_t` in C, Rust, Zig, V) and passes `b : Buf E n` to `f`.
  - `bufGet : Buf E n → Idx n → E × Buf E n` (bare `E`, no `Opt`, no runtime bounds branch).
  - `bufSet : Buf E n → Idx n → E → Buf E n` (guaranteed in range, no silent no-op).
  - `idxOf : Π (n : Nat) → U64 → Opt (Idx n)` (checked dynamic bridge: checks `i < n` once and hands out a static `Idx n`).
  - `idxU64 : Idx n → U64` / `idxNat : Idx n → Nat` (extracts numeric value for arithmetic like `row[j] = j + 1`).
  - `forIdx A n z (λ (+ i : Idx n) → λ (acc : A) → ...)` (counted loop `0 .. n - 1` yielding `i : Idx n`, terminating by construction without manual `Nat` descent, and lowered by `Muro.IR.Loop` to `for (uint64_t i = 0; i < n; i++)`).
- **Advantages:**
  - The checker rejects out-of-bounds buffer indexing statically; `bufGet` returns bare `E` with no `match optUp | wsome ... | wnone ...` boilerplate; backends can omit bounds checks on `Buf` access (under the same trust boundary as `Vec`/`Fin` `lookup` in `manual/indexed.md`: checked in the book, trusted in emit, not verified compilation).
  - `forIdx` also eliminates manual `Nat` recursion for numeric DP loops that do not walk a `Slice` (matrix DP, prefix sums, sieves).
- **Trade-offs:**
  - Adds two kernel type formers (`Buf E n`, `Idx n`) plus `forIdx`, dependent `(-n : Nat)` arguments on every helper signature taking a buffer, and explicit equality `rewrite` proofs when two lengths are only propositionally equal (`{plus m 1 ≡ suc m : Nat}`).
  - Note: **do not** use existing user-declared `Fin n` (`examples/vec.muro`, `std:gpu.muro`) as the runtime index type unless `Fin` itself is given a dedicated unboxed integer representation in IR/backends. Today `Fin n` compiles to an `O(i)` heap-allocated `fsuc` linked list, which would reintroduce `O(m)` allocations per inner-loop cell.
  - Likewise, using `i : Nat` plus an erased `(-p : Le (suc i) n)` proof avoids `Idx n`, but couples the kernel checker to the library `spec` definition `Le` in `std:le.muro` (as `wlink` currently does) and still requires manual proof threading (`plus_suc`, `le-plus-left`) inside loops.

Option 1 and Option 2 are not mutually exclusive: Option 1 can ship first as a small, `Slice`-consistent core, or Option 2 can be chosen directly if static bounds checking is a hard v1 requirement (Maintainer Decision 1). Section 10 shows Levenshtein under Option 1 in full and includes the Option 2 inner loop for comparison.

## 6. IR representation (`Muro.IR` and passes)

### 6.1 Layouts and terms

In `lib/muro/ir.ex` (mirroring the `Bytes`/`Slice` pattern where type arguments that affect representation stay in the layout and erased type indices are dropped):

- **New layout:** `{:buf, elem}` where `elem in [:u8, :u32, :u64, :i64]`.
  - Under Option 2 (`Buf E n` + `Idx n`), the length index `n` is erased, so the IR layout is still `{:buf, elem}`, and `Idx n` has layout `:u64` (or `:nat`).
- **New IR terms:**
  - `{:with_buf, elem, len, init, bname, bgrade, body}`
    - Elaborating `withBuf E n init R f`: when `f` is a syntactic `λ (b : Buf E) → body` (the common case, identical to `peel_fold` for `sliceFold`), `elaborate/2` inlines the lambda directly into `{:with_buf, elem, en, einit, bname, live_grade(bq), ebody}` so the default `closures: false` image (C, Rust, Zig) **never** hits `c:lambda`.
    - When `f` is a named `run` definition `g` (not a bare lambda), `elaborate/2` can eta-expand `withBuf` into `{:with_buf, elem, en, einit, fresh, :affine, {:call, g, [{:var, fresh}]}}`.
    - An arbitrary non-lambda/non-def function expression for `f` on `closures: false` returns `c:lambda` (matching `sliceFold`); on `closures: true` it elaborates as `{:appv, ef, {:var, fresh}}` inside `{:with_buf, ...}`.
  - `{:buf_len, b}` -> layout `{:pair, :u64, {:buf, elem}}`
  - `{:buf_get, b, i}` -> layout `{:pair, {:opt, elem}, {:buf, elem}}`
  - `{:buf_set, b, i, v}` -> layout `{:buf, elem}`
  - `{:buf_swap, b, i, v}` -> layout `{:pair, {:opt, elem}, {:buf, elem}}`

### 6.2 IR passes and invariants

- **`Muro.IR.Check` (`lib/muro/ir/check.ex`):**
  - `data_lay?({:buf, _}, _book)` is `false`.
  - `data_lay?({:data, name}, book)` checks that no live constructor field of `name` transitively contains `{:buf, _}` (matching Section 4.3).
  - For `{:with_buf, elem, len, init, bname, bgrade, body}`: verify `len` has layout `:u64`, `init` has layout `elem`, `bgrade in [:affine, :linear]`, `body` is checked with `bname => %{grade: bgrade, lay: {:buf, elem}}`, and the inferred return layout of `body` is `Buf`-free (`not contains_buf_lay?(ret, book)`).
  - For `{:buf_len, b}`, `{:buf_get, b, i}`, `{:buf_set, b, i, v}`, `{:buf_swap, b, i, v}`: verify `b` has layout `{:buf, elem}`, `i` is `:u64`, `v` is `elem`, and thread path uses sequentially so `b` is consumed once on every path.
- **`Muro.IR.Eval` (`lib/muro/ir/eval.ex`):**
  - Pure reference value: `{:buf, elem, tuple}` (Erlang tuple of `n` word residues, giving `O(1)` read `elem(t, i)` and total `put_elem(t, i, v)` during differential testing; no process state or mutation).
  - `{:with_buf, ...}` spends `1 + n` fuel (or rejects absurd closed test sizes cleanly with `:out_of_fuel`), builds the tuple, evaluates `body` with `bname => {:buf, elem, tuple}`, and returns the result.
  - Because `Muro.IR.Eval` stays purely functional, the existing differential harness (`test/muro_ir_diff_test.exs`) can compare `Muro.Check.normalize`, default IR, `Share` IR, `Anf` IR, `Loop` IR, and compiled backend outputs on the exact same `Buf` programs.
- **`Muro.IR.Rep` (`lib/muro/ir/rep.ex`):**
  - `type_layout` maps `{:bufty, e}` to `{:buf, word_kind(e)}`.
  - `unboxed data` with a `{:buf, elem}` field stays `{:value, ctors}` (just like `:slice`), so `RowState` and `OuterState` in Levenshtein pass by value on the stack in C.
  - Pair/stream rules (`c:unboxed`): see Section 7.1 below regarding `Buf` inside first-class pairs or streams on C/Zig.
- **`Muro.IR.Anf` (`lib/muro/ir/anf.ex`):**
  - Splits operands of `:with_buf` (`len`, `init`), `:buf_len`, `:buf_get`, `:buf_set`, `:buf_swap` into atomic variables/literals, assigning grade `:affine` (never `:reuse`) to any fresh `let` whose layout contains `{:buf, _}`.
- **`Muro.IR.Share` (`lib/muro/ir/share.ex`):**
  - Never hoists, CSEs, or duplicates any `{:with_buf, ...}`, `{:buf_len, ...}`, `{:buf_get, ...}`, `{:buf_set, ...}`, `{:buf_swap, ...}`, or any call whose arguments, return layout, or free variables contain `{:buf, _}`.
- **`Muro.IR.Loop` (`lib/muro/ir/loop.ex`):**
  - Already supports `:affine` / `:linear` accumulators of `unboxed data` (`Muro.IR.Rep.value_lay?/2`) and marks tail calls updating them as `{:inout, f, args}`.
  - Adding `{:buf, _}` to `unboxed data` lets `sliceFold` over `RowState` lower to an inline `while` loop calling `step-cell` via `muro__io_N` with zero struct copies and zero heap allocations.
  - `io_impure?` in `lib/muro/emit/c.ex` should allow `:buf_get`, `:buf_set`, `:buf_len`, `:buf_swap` inside `inout` twins (`step-cell` mutates `row` and writes the updated `RowState` through `*p`), while keeping `{:with_buf, ...}` out of `inout` twins if desired (or allowing it since `with_buf` cleans up before returning).

## 7. Lowering per backend

### 7.1 C (`Muro.Emit.C`)

#### Runtime representation

Decided for v1, and what Phase 1 emits: the two-word fat pointer below. The flexible-array header is not emitted.

Two C representations are viable for `{:buf, elem}`:

1. **Fat pointer by value (recommended, mirrors `muro__slice`):**
   ```c
   typedef struct { uint8_t  *p; size_t n; } muro__buf_u8;
   typedef struct { uint32_t *p; size_t n; } muro__buf_u32;
   typedef struct { uint64_t *p; size_t n; } muro__buf_u64;
   typedef struct { int64_t  *p; size_t n; } muro__buf_i64;
   ```
   - Matches `muro__slice` (`typedef struct { const uint8_t *p; size_t n; } muro__slice;` in `lib/muro/emit/c.ex:3743`), except `p` is non-`const`.
   - `b.p[i]` and `b.n` stay in registers across a tight inner loop (`RowState` has `b.p` and `b.n` inline in registers, zero extra pointer hop to read `n`).
   - Empty buffer (`n == 0`) uses a static dummy pointer with `n = 0` and performs zero allocation (just like `muro__empty_bytes`).
   - Can sit directly in an `unboxed data` struct (`RowState`) by value.
   - Trade-off: 16 bytes (2 words) does not fit in a single 64-bit `muro__slot`, so a bare `Buf` stored in a polymorphic field or an unfused `muro__pair` requires either boxing into a `muro__slot` (like `muro__box_str` on line 1614 of `lib/muro/emit/c.ex`) or refusing with `c:unboxed` (like `unboxed data` in a pair). Phase 1 refuses the slot case: `c:unboxed: run <name>: buffer in a polymorphic slot`, both when a `Buf` is stored into that slot and when a match loads one out of it. An unboxed struct stored in that slot is the same refusal when a field holds a buffer, and `c:unboxed: run <name>: unboxed value in a polymorphic slot` when it does not. A match that reads the no-buffer struct back out of the slot is refused while elaborating (`c:unsupported: run <name>`) and does not emit C. A monomorphic `Buf` field stays the struct, passed by value. With `letp` fusion (below), normal `let (v, b1) = bufGet b i in ...` never creates a `muro__pair` at all.

2. **Alternative: Single header pointer `typedef struct { size_t n; uint32_t data[]; } muro__buf_u32;` passed as `muro__buf_u32 *`:**
   - Fits in one 64-bit register and directly in `muro__slot` / `void *` without boxing; one `muro__ALLOC(sizeof(muro__buf_u32) + n * sizeof(uint32_t))` allocation.
   - Slightly worse register behavior for `n` in loops (reading `b->n` loads from memory unless hoisted by the C compiler) and cannot later represent sub-buffer views without changing the struct.

#### Allocation and deallocation (`muro__ALLOC` / `muro__FREE`)

`Muro.Emit.C` currently allows hosts (including the NIF build and benchmark harnesses) to override `muro__ALLOC` with a bump arena that resets on return. Calling C `free()` on a bump-arena pointer would corrupt memory. Therefore C should pair `muro__ALLOC` with an overridable `muro__FREE`:

```c
#ifndef muro__ALLOC
#define muro__ALLOC malloc
#ifndef muro__FREE
#define muro__FREE free
#endif
#endif
#ifndef muro__FREE
#define muro__FREE(p) ((void)(p))
#endif
```

- Default build (`malloc`): `withBuf` calls `malloc` on entry and `free` on exit (zero leaks).
- Host-overridden `muro__ALLOC` without `muro__FREE` (bump arena / NIF): `muro__FREE` is a safe no-op.
- Host-overridden both `muro__ALLOC` and `muro__FREE`: both are respected.
- Overflow check on `n`: check `n > SIZE_MAX / sizeof(T)` (and `p == NULL`), trapping via `abort()` (or `muro__NAT_TRAP` in NIF builds, consistent with `bytesCat` and `Nat` overflow).
- Optional optimization: when `n` in `withBuf` is a small compile-time constant (for example `n * sizeof(T) <= 4096`), C can stack-allocate `T raw[N]` and skip both `muro__ALLOC` and `muro__FREE`.

#### Zero-allocation `letp` fusion for `bufGet`, `bufLen`, `bufSwap`

In `lib/muro/emit/c.ex:1190`, generic `{:letp, a, b, e, body}` emits a heap-allocated `muro__pair *`. If `bufGet` constructed a `muro__pair *` on every read, the inner DP loop would allocate on every cell.

Therefore `emit_ir0({:letp, a, b, e, body}, ...)` must special-case `e` when `e` is `{:buf_get, buf, idx}`, `{:buf_len, buf}`, or `{:buf_swap, buf, idx, val}`:

```c
/* let (optUp, row1) = bufGet row j in body */
muro__buf_u32 row1 = row;
uint64_t t_idx = j;
muro__opt_u32 optUp = (t_idx < row1.n)
  ? (muro__opt_u32){1, row1.p[t_idx]}
  : (muro__opt_u32){0, 0};
/* ... emit body with optUp and row1 as stack locals ... */
```

And `{:buf_set, buf, idx, val}` emits directly in place:

```c
/* bufSet row1 j cur */
muro__buf_u32 t_b = row1;
uint64_t t_i = j;
uint32_t t_v = cur;
if (t_i < t_b.n) {
  t_b.p[t_i] = t_v;
}
/* result expression is t_b */
```

If a program ever uses `bufGet`, `bufLen`, or `bufSwap` outside an immediate `letp` (for instance returning `Opt U32 × Buf U32` directly from a function), C either boxes the fat-pointer half (like `muro__box_str`) into a `muro__pair *`, or refuses unfused `Buf` in a first-class pair with `c:unboxed: run <name>: buffer in a pair`.

#### `withBuf` lowering in C

```c
/* withBuf U32 len init U32 (lam (row0 : Buf U32) -> body) */
uint64_t t_len = len;
uint32_t t_init = init;
uint32_t *t_raw = NULL;
muro__buf_u32 row0 = { muro__empty_buf_u32, 0 };
if (t_len > 0) {
  if (t_len > SIZE_MAX / sizeof(uint32_t)) abort();
  t_raw = (uint32_t *)muro__ALLOC((size_t)t_len * sizeof(uint32_t));
  if (t_raw == NULL) abort();
  for (size_t t_k = 0; t_k < (size_t)t_len; t_k++) {
    t_raw[t_k] = t_init;
  }
  row0.p = t_raw;
  row0.n = (size_t)t_len;
}
/* ... emit body producing t_res of C type uint32_t ... */
if (t_raw != NULL) muro__FREE(t_raw);
/* result expression is t_res */
```

Notice that `t_raw` is saved separately from `row0`, so even if `body` moves `row0` into helpers, swaps it with another `Buf U32`, or drops it on an early branch, `muro__FREE(t_raw)` frees the exact buffer allocated by this `withBuf`, once, after `t_res` is computed.

### 7.2 Other backends

C and Rust now lower `Buf`. Zig, Go, V, JavaScript, Elixir, Python, and Lean refuse a buffer term by name; the rows for those backends are the Phase 2 target. Haskell, assembly, Bend, MBI, and WGSL refuse a buffer term in v1, and that refusal is what the current emitters print.

| Backend | Representation of `Buf E` | In-place update & memory management | Notes / v1 status |
| --- | --- | --- | --- |
| **Rust** (`Muro.Emit.Rust`) | `Vec<u8>` / `Vec<u32>` / `Vec<u64>` / `Vec<i64>` (implemented) | Owned by value, **zero `Arc`**, **zero `unsafe`**. Because `Buf` is affine, `read_var` moves the binder (`mut b`); `bufGet` calls `b.get(i as usize).copied()`; `bufSet` and `bufSwap` update via `get_mut`; `let (a, b) = bufLen/bufGet/bufSwap ...` is fused; RAII `Drop` frees automatically on `withBuf` exit or affine drop. | Implemented with `Muro.IR.Check` before and after `Share`. `unboxed data` holding `Buf` cannot derive `Copy` (same rule `lib/muro/emit/rust.ex` already uses for fields holding `muro__slice`). |
| **Zig** (`Muro.Emit.Zig`) | `[]u8` / `[]u32` / `[]u64` / `[]i64` | `withBuf` calls `try muro__allocator.alloc(T, @intCast(n))`, `@memset(raw, init)`, and `defer muro__allocator.free(raw)`. Functions containing `withBuf` join Zig's allocator-passing fixpoint (`alloc_walk` in `lib/muro/emit/zig.ex`); functions that only read/write a passed `Buf` stay allocator-free. | Safe with both `GeneralPurposeAllocator` and `ArenaAllocator`. |
| **Go** (`Muro.Emit.Go.Pure`) | `[]uint8` / `[]uint32` / `[]uint64` / `[]int64` | `make([]T, n)` filled with `init`. `bufGet` checks `i < uint64(len(b))`; `bufSet` writes `b[i] = v` in place. GC reclaims after `withBuf`. | Check `n` fits in `int` before `make`, returning `RunError` or panic on overflow (matching `Go.Pure` conventions). |
| **V** (`Muro.Emit.V.Pure`) | `[]u8` / `[]u32` / `[]u64` / `[]i64` (`mut` slice) | `[]T{len: int(n), init: init}`. In-place `b[i] = v` under `if i < u64(b.len)`. | Parameters taking `Buf` need `mut` or local `mut` copy-by-header (V slice header move). |
| **JavaScript** (`Muro.Emit.JS`) | `Uint8Array`, `Uint32Array`, `BigUint64Array`, `BigInt64Array` | `new Uint32Array(Number(n))` + `.fill(...)`. In-place `b[idx] = val` after `i < BigInt(b.length)`. `U8`/`U32` convert between `BigInt` residue and `Number` at read/write (`BigInt(b[idx])`, `Number(v)`), matching `docs/js-backend.md`. | `.d.ts` and `.d.mts` declare `Buf` as the corresponding TypedArray (or keep `withBuf` internal if no exported run exposes `Buf`). |
| **Elixir** (`Muro.Emit`) | `:array` (pure reference) or `:atomics` (optional fast path for `withBuf`) | `:array.new(size: n, default: init)` with `:array.get` / `:array.set` gives exact pure functional semantics on BEAM with zero side-effect risk; `:atomics` (fixed-size 64-bit word array, 1-indexed) is an optional optimization inside `withBuf` where escape is statically impossible. | Default reference emitter walks named AST (`lib/muro/emit.ex`), not `Muro.IR`. |
| **Python** (`Muro.Emit.Python`) | `bytearray` (`U8`), `array.array('I'|'Q'|'q')` or `list[int]` | `[init] * n` (or `bytearray([init]) * n`) with in-place `b[i] = v` when `0 <= i < len(b)`. | Matches `Muro.Emit.Pytest` integer word values. |
| **Lean 4** (`Muro.Emit.Lean.Pure`) | `Array UInt8` / `Array UInt32` / `Array UInt64` / `Array Int64` | `Array.mkArray n.toNat init`, `b[i.toNat]?`, `b.setIfInBounds i.toNat v`. Lean 4's runtime performs in-place mutation automatically when the `Array` reference count is 1, which Muro's affine type guarantees. | Total Lean definitions; termination checks stay unchanged. |
| **Haskell** (`Muro.Emit.Haskell`) | Refuse in v1 (`haskell: unsupported Buf in <name>`), or pure `Data.IntMap` / `Data.Sequence` reference | `Muro.Emit.Haskell` emits `{-# LANGUAGE Safe #-}`, which forbids `unsafePerformIO` (so `STArray` cannot be hidden behind a pure `bufSet`). Pure immutable backing preserves exact semantics without in-place mutation; true in-place mutation would require `LinearTypes` + `Data.Array.Mutable.Linear` (`--haskell-linear`). | Flagged cleanly instead of silently weakening `Safe`. |
| **Cortex-M0 Assembly** (`Muro.Emit.Asm`) | Refused in v1 (`asm:scope: run <name>: Buf`) | Future Phase 2 could lower fixed-constant-size `withBuf` to stack allocation (or caller-provided scratch buffer, following `Muro.Emit.AsmBcat`). | Dynamic `n` has no heap on Cortex-M0. |
| **Bend 2** (`Muro.Emit.Bend`), **MBI** (`Muro.Emit.Mbi`), **WGSL** (`Muro.Emit.Wgsl`) | Refused in v1 | Bend 2 already refuses `Bytes`, `U8`, `U64`, `I64`; MBI erases only the core graded fragment (`agda/Muro/Beam.agda`); WGSL lowers `std:gpu.muro` combinators only. | Clean explicit refusals (Section 9). |
| **Test and protocol backends** (`exunit`, `pytest`, `rust-test`, `csharp-test`, `fsharp-test`, `otp`, `node`, `family-json`, `mermaid`) | Unchanged | Closed `evidence` equations whose `run` uses `withBuf` internally reduce to `Data` normal forms (such as `U32`), so closed-equation test suites work automatically. `Buf` is refused as a session payload (`ill-formed payload`), matching `Bytes`/`Slice`. | No runtime protocol changes. |

## 8. Interaction with termination, descent, and the Agda model

### 8.1 Termination and structural descent

- `Buf E` is **not** an inductive `data` type and has no `match` eliminator, so a recursive `def` cannot structurally descend on a `Buf` argument.
- Existing termination mechanisms work with `Buf E` without changing `Muro.Descent`:
  1. **`sliceFold` / `bytesFold`:** For string/byte DP (like Levenshtein), both outer and inner loops fold over `Slice` inputs and thread `Buf E` inside an `unboxed data` accumulator. Neither loop uses recursion at all.
  2. **Structural recursion on `Nat`:** For numeric loops without a `Slice` (initializing a buffer of size `n`, prefix sums, matrix DP, sieve), a `def` descends on a `rem : Nat` counter (`match rem | 0 => ... | suc rem1 => ...`), threading `j : U64` and `row : Buf E`. `Muro.Check.check_rec` accepts this today, `Nat` is already a 64-bit integer in C/Rust/Zig/V, and direct self-tail calls compile to loops under `-O3` (or via a self-TCO `while` pass in C, as JS and Python already emit).
  3. **Optional counted loop (`forU64` / `forIdx`):** Adding a built-in counted loop `forU64 A n z (λ (+ i : U64) → λ (acc : A) → ...)` terminates by construction on finite `n` without touching `Muro.Descent` and lowers directly to a C `for` loop in `Muro.IR.Loop`.
- In `Muro.Check.whnf`, every buffer initialization and loop step spends fuel, so large closed buffers fail cleanly with `out of fuel` rather than hanging.

### 8.2 What the Agda model proves today vs. what would need to be proved

To keep claims strictly honest (following `manual/proofs.md` and `manual/limits.md`):

- **What is proved today:**
  - `agda/Muro/Bytes.agda` (`--safe`) models immutable octet sequences as `List N` outside `Tm`.
  - `agda/Muro/Own/` (`--safe --without-K`) proves share exclusivity (`write-excl`, `reader-excludes-write`), framing (`frame`, `frame-slot`), modification causality (`covered-safe`), erasure (`erase-agrees`), and pure-step heap preservation (`heap-of-run`) for a sidecar heap beside `Muro.IR.Soundness.ev`.
  - `agda/Muro/Soundness.agda` proves Agda `Check` sound for `|-` on the `Frag` core fragment (without `Bytes`, `String`, `Buf`, grades, or `%1`).
  - `agda/Muro/IR/Soundness.agda` proves `toIR-preserves` for pure `Core`/`FTm` terms with no store.
  - Nothing in Agda currently proves anything about `Buf`, `withBuf`, `bufGet`/`bufSet`, or in-place mutation of emitted C/Rust/Zig/Go/V/JS code.

- **Two paths for modeling `Buf` in Agda (Maintainer Decision 4):**

  **Path A (Standalone specification + ownership bridge, following `Bytes` and `String`):**
  1. Add `agda/Muro/Buf.agda` (`--safe --without-K`) defining the pure functional reference semantics of word buffers (`List N` of masked residues) and proving algebraic laws:
     - `len-mkBuf : len (mkBuf w n v) ≡ n`
     - `len-set : len (set w b i v) ≡ len b`
     - `get-set-same : i < len b → get (set w b i v) i ≡ some (mask w v)`
     - `get-set-other : i ≢ j → get (set w b i v) j ≡ get b j`
     - `get-oob : len b ≤ i → get b i ≡ nothing`
     - `set-oob : len b ≤ i → set w b i v ≡ b`
  2. Tighten `IsData` in `agda/Muro/Data.agda` (if closing Hole 1 in the core fragment) and re-verify `Data.agda`, `Judgement.agda`, `Typing.agda`, `Check.agda`, `Soundness.agda`, `Wall.agda`, and `Consistency.agda` under `make agda` (`--safe --without-K`).
  3. **To formally justify in-place lowering at the IR level (future proof milestone, not required for v1 semantics):**
     - Extend `agda/Muro/IR.agda` with `bufL`, `WithBuf`, `BufLen`, `BufGet`, `BufSet`, `BufSwap` and define both a pure functional evaluator `evPure` and a store-passing evaluator `evStore` over `Muro.Own.Heap.Heap`.
     - Define an IR uniqueness/affinity invariant (mirroring `Muro.IR.Check` on `{:buf, _}`: every live address in the store has at most one reference in the environment/continuation, i.e., `lookup p a ≡ w` and `lookup held a ≡ 0`).
     - Prove **uniqueness preservation** along evaluation and **simulation between `evPure` and `evStore`**: for every well-typed affine/linear IR program, `evStore` never hits `refused` or `missing` on a live buffer address (connecting to `Muro.Own.Run.safe` and `erase-agrees`), frees every `WithBuf` slot on exit with no dangling pointer in the `Data` result, and returns the exact same `Data` value as `evPure`.

  **Path B (Full kernel integration inside `Tm`, following `manual/extending.md`):**
  - Adding `bufty`, `withBuf`, `bufLen`, `bufGet`, `bufSet`, `bufSwap` directly to `Tm` in `agda/Muro/Syntax.agda` requires updating every core metatheory file under `--safe --without-K`:
    - `Syntax.agda`, `Tag.agda`, `Subst.agda`, `SubstLemmas.agda`
    - `Data.agda` (`IsData` excludes `bufty` and `Buf`-containing `data`), `Reduction.agda` (`⇛`, `dev`, `tri`), `Convert.agda` (`⟶`, `≈-shape`), `Frag.agda`
    - `Judgement.agda` (`⇒-bufty`, `⇒-withbuf`, `⇒-buflen`, `⇒-bufget`, `⇒-bufset`, `⇒-bufswap`), `Typing.agda` (`⊨⁰`, `forget`, `pres⁰`)
    - `Wall.agda` (`specHead (bufty _) = true`, `no-spec-head-⇒/⇐`), `Wall/Mode.agda`, `Wall/Frag.agda`
    - `Consistency.agda` (`Empty-nf`, `progress`), `Pos.agda`, `WfData.agda`
    - `Check.agda`, `Descent.agda`, `DescentAccept.agda`, `Soundness.agda` (+ `Soundness/Conv.agda`, `Soundness/Views.agda`)
  - Under either Path A or Path B, emitted C, Rust, Zig, Go, V, JS, Elixir, Python, and Lean code remains trusted generated code validated by differential tests against `Muro.Check.normalize` and `Muro.IR.Eval`, not verified compilation.

## 9. Refusal messages

All refusal messages follow Muro's existing conventions (`line:col` prefixes in checker, `code: run <name>` in default IR, `<backend>: ...` in target emitters).

### Checker (`Muro.Check`, `Muro.Grade`, `Muro.Session`)

| Condition | Message |
| --- | --- |
| `Buf E` written in `run` or `evidence` term position | `no promotion: Buf is an erased term` |
| `Buf E` where `E` is not `U8`, `U32`, `U64`, or `I64` | `Buf element type must be U8, U32, U64, or I64` |
| `+ (b : Buf E)` or `+ (st : RowState)` (where `RowState` holds `Buf`) | `+ requires a copyable type: Data, a pair of them, or a function` (existing) |
| Using an affine/linear `b : Buf E` twice on one path | `affine variable used twice` (existing) |
| Leaving a `%1 b : Buf E` unused | `linear variable unused` (existing) |
| Capturing `b : Buf E` in a `+` closure | `affine variable used as reusable` (existing) |
| Capturing a `Buf`-containing variable inside a `sliceFold` / `bytesFold` / `unfold` step | `cannot capture a buffer inside a repeated step (thread it through the accumulator)` |
| Capturing a non-`Data` affine/linear value (type variable, closure, or non-`Data` wrapper) inside a repeated `sliceFold` / `bytesFold` / stream `unfold` step | `cannot capture a non-Data value inside a repeated step (thread it through the accumulator or pass a + reusable value)` |
| `withBuf` whose result type `R` is not `Data` (e.g. `Buf E`, `U32 × Buf E`, `Box`, `Unit → U32`, type var) | `withBuf result type must be Data (cannot contain a buffer)` |
| `bufLen` / `bufGet` / `bufSet` / `bufSwap` applied to a non-`Buf` value | `<op> expects a Buf` |
| `Buf E` used as a session / choreography payload | `ill-formed payload` (existing) |
| `Buf E` in a `repr` declaration | `repr: unsupported type Buf` |

### IR and backends

| Backend / Stage | Condition | Message |
| --- | --- | --- |
| `Muro.IR` (`closures: false`) | `withBuf` callback is neither a syntactic `λ` nor a named `run` def | `c:lambda: run <name>` |
| `Muro.IR.Rep` / C | `Buf` in a stream, `Opt` of a buffer, or a buffer pair that is not fused with `let` | `c:unboxed: run <name>: buffer in a stream` / `c:unboxed: run <name>: Opt of buffer` / `c:unboxed: run <name>: buffer in a pair` |
| C | a `Buf`, or an unboxed struct whose field holds a `Buf`, stored in or read from a polymorphic `muro__slot` (including nested wrappers) | `c:unboxed: run <name>: buffer in a polymorphic slot` |
| C | an unboxed struct with no buffer stored in or read from a polymorphic `muro__slot` | `c:unboxed: run <name>: unboxed value in a polymorphic slot` (or `c:unsupported: run <name>` when elaborating) |
| Rust | a buffer operation (`bufLen`, `bufGet`, `bufSet`, or `bufSwap`) directly inspecting an opaque polymorphic slot | `c:unboxed: run <name>: buffer in a polymorphic slot` |
| Rattle, Zig, JavaScript (render and outline) | Any buffer term in v1 (including through `spec` aliases), before that backend lowers the book | `c:unsupported: run <name>: Buf` |
| Go (render and `Go.Pure.outline`), Python, Lean, V, COBOL, Verilog (with `--explain` listing `verilog:scope: run <name>: ...` for exported runs), Elixir (render, outline, and `mix muro.run`) | Any buffer term in v1 (including through `spec` aliases) | `<backend>: unsupported Buf in <name>` |
| `Muro.Emit.Asm` | Any run touching `Buf` in v1 | `asm:scope: run <name>: Buf` |
| `Muro.Emit.Haskell` | Any run touching `Buf` in v1 (under `Safe`) | `haskell: unsupported Buf in <name>` |
| `Muro.Emit.Bend` | Any run touching `Buf` in v1 | `bend: unsupported Buf in <name>` |
| `Muro.Emit.Mbi` | Any run touching `Buf` in v1 | `mbi:buf` (or existing unsupported term refusal naming the run) |
| `Muro.Emit.Wgsl` | Any run touching `Buf` | Comment `Buf is outside the U32 fragment` |

## 10. Worked Levenshtein example in the proposed syntax

### 10.1 Full Wagner-Fischer edit distance (v1 proposal: `Buf U32` + `withBuf`)

```muro
-- Design sketch. The checked book is examples/levenshtein_buf.muro.
-- That book names put-init, cell-write, cell-up, and step-row-go so each
-- lambda stays data. C lowers the checked book. The other execution
-- backends refuse a buffer term.

unboxed data InitState : Type where
  ist : Π (+ j : U64) → Π (row : Buf U32) → InitState

unboxed data RowState : Type where
  rs : Π (+ j : U64) → Π (+ diag : U32) → Π (+ left : U32) → Π (row : Buf U32) → RowState

unboxed data OuterState : Type where
  os : Π (+ i : U32) → Π (row : Buf U32) → OuterState

def min2 : run internal Π (+ x : U32) → Π (+ y : U32) → U32 :=
  λ (+ x : U32) → λ (+ y : U32) →
    match (lti x y) motive (λ _ → U32)
      | wtrue => x
      | wfalse => y

def min3 : run internal Π (+ a : U32) → Π (+ b : U32) → Π (+ c : U32) → U32 :=
  λ (+ a : U32) → λ (+ b : U32) → λ (+ c : U32) → min2 a (min2 b c)

def cost : run internal Π (+ a : U8) → Π (+ b : U8) → U32 :=
  λ (+ a : U8) → λ (+ b : U8) →
    match (eqi a b) motive (λ _ → U32)
      | wtrue => toU32 0
      | wfalse => toU32 1

-- Initialize row[j] = j + 1 for j = 0 .. len(b) - 1.
def init-row : run internal Π (+ b : Slice) → Π (row : Buf U32) → Buf U32 :=
  λ (+ b : Slice) → λ (row : Buf U32) →
    match (sliceFold InitState (ist (toU64 0) row)
            (λ (_ : U8) → λ (_ : Slice) → λ (st : InitState) →
              match st motive (λ _ → InitState)
                | ist j r =>
                    (λ (+ j1 : U64) → ist j1 (bufSet r j (asU32 j1)))
                      (addi j (toU64 1)))
            b)
    motive (λ _ → Buf U32)
      | ist _ r => r

-- One DP cell: read row[j], compute min3, write row[j] in place.
def step-cell : run internal Π (+ c : U8) → Π (+ d : U8) → Π (st : RowState) → RowState :=
  λ (+ c : U8) → λ (+ d : U8) → λ (st : RowState) →
    match st motive (λ _ → RowState)
      | rs j diag left row =>
          let (optUp, row1) = bufGet row j in
          (match optUp motive (λ _ → RowState)
            | wsome up =>
                (λ (+ upv : U32) →
                  (λ (+ cur : U32) →
                    rs (addi j (toU64 1)) upv cur (bufSet row1 j cur))
                    (min3 (addi upv (toU32 1)) (addi left (toU32 1)) (addi diag (cost c d))))
                  up
            | wnone =>
                rs (addi j (toU64 1)) diag left row1)

-- One outer DP row for character c of a across all characters of b.
def step-row : run internal Π (+ c : U8) → Π (+ b : Slice) → Π (st : OuterState) → OuterState :=
  λ (+ c : U8) → λ (+ b : Slice) → λ (st : OuterState) →
    match st motive (λ _ → OuterState)
      | os i row =>
          (λ (+ nextI : U32) →
            match (sliceFold RowState (rs (toU64 0) i nextI row)
                    (λ (d : U8) → λ (_ : Slice) → λ (rst : RowState) → step-cell c d rst)
                    b)
            motive (λ _ → OuterState)
              | rs _ _ _ row2 => os nextI row2)
            (addi i (toU32 1))

def levenshtein : run Π (+ a : Slice) → Π (+ b : Slice) → U32 :=
  λ (+ a : Slice) → λ (+ b : Slice) →
    match (eqi (sliceLen a) (toU64 0)) motive (λ _ → U32)
      | wtrue => asU32 (sliceLen b)
      | wfalse =>
          (match (eqi (sliceLen b) (toU64 0)) motive (λ _ → U32)
            | wtrue => asU32 (sliceLen a)
            | wfalse =>
                withBuf U32 (sliceLen b) (toU32 0) U32 (λ (row0 : Buf U32) →
                  match (sliceFold OuterState (os (toU32 0) (init-row b row0))
                          (λ (c : U8) → λ (_ : Slice) → λ (ost : OuterState) → step-row c b ost)
                          a)
                  motive (λ _ → U32)
                    | os _ rowN =>
                        let (optAns, _rowDone) = bufGet rowN (subi (sliceLen b) (toU64 1)) in
                        (match optAns motive (λ _ → U32)
                          | wsome ans => ans
                          | wnone => toU32 0)))

def lev-kitten : evidence {levenshtein b"kitten" b"sitting" ≡ toU32 3 : U32} := refl
def lev-empty  : evidence {levenshtein b"" b"abc" ≡ toU32 3 : U32} := refl
def lev-same   : evidence {levenshtein b"muro" b"muro" ≡ toU32 0 : U32} := refl
```

Notes on why this checks under the proposed rules:
- `InitState`, `RowState`, and `OuterState` are `unboxed data` holding `Buf U32`. Under tightened `is_data` (Section 4.3), none of them is copyable; every binder holding one (`st`, `rst`, `ost`) is affine and used once.
- Every variable captured across a `sliceFold` step (`c : U8` in `step-row`, `b : Slice` in `levenshtein`) is `+` copyable `Data`; the buffer `row` is threaded through the accumulator and never captured free.
- `withBuf` returns `U32`, which is `Data` (`Buf`-free), so `row0` cannot escape and is freed once when `withBuf` finishes.
- There is no recursion anywhere in the book, so termination is immediate without modifying `Muro.Descent`.

### 10.2 Sketch of the lowered C inner loop

With `Muro.IR.Loop`, `inout` (`muro__io_N`), `always_inline`, and `letp`-fusion for `bufGet`, `step-row` lowers to the following shape in C:

```c
RowState acc = rs(0, i, nextI, row);
muro__slice cur = b;
while (cur.n > 0) {
  uint8_t d = cur.p[0];
  muro__slice rv = (muro__slice){cur.p + 1, cur.n - 1};
  /* inlined muro__io_step_cell(c, d, &acc): */
  uint64_t j = acc.muro__as.rs.muro__f_0;
  uint32_t diag = acc.muro__as.rs.muro__f_1;
  uint32_t left = acc.muro__as.rs.muro__f_2;
  muro__buf_u32 row1 = acc.muro__as.rs.muro__f_3;
  muro__opt_u32 optUp = (j < row1.n)
    ? (muro__opt_u32){1, row1.p[j]}
    : (muro__opt_u32){0, 0};
  if (optUp.tag == 1) {
    uint32_t upv = optUp.val;
    uint32_t cur_v = min3(upv + 1u, left + 1u, diag + (c == d ? 0u : 1u));
    if (j < row1.n) row1.p[j] = cur_v;
    acc = rs(j + 1, upv, cur_v, row1);
  } else {
    acc = rs(j + 1, diag, left, row1);
  }
  cur = rv;
}
```

Every iteration performs zero heap allocations, keeps `j`, `diag`, `left`, `row1.p`, and `row1.n` in registers, and reads/writes `row1.p[j]` in place (and under `-O2`/`-O3`, the second `j < row1.n` check is dominated by `optUp.tag == 1` and eliminated).

The sketch is the shape the inner step aims at: a fused `bufGet`, an in-range write, and no allocation inside the cell. Phase 1 frees the row when `withBuf` returns. The checked book is `examples/levenshtein_buf.muro`, and its C image is the text `Muro.Emit.C` writes for that file. When the accumulator is unboxed data, `sliceFold` may stay a call.

### 10.3 Comparison: inner step under Option 2 (length-indexed `Buf U32 n` + `Idx n` + `forIdx`)

For comparison, if the maintainer chooses Option 2 (Section 5), `step-cell` eliminates `Opt U32` and the `wnone` branch:

```muro
-- Option 2 sketch: static bounds via Buf U32 n and Idx n (not v1 default).
def step-cell-idx :
  run internal Π (-n : Nat) → Π (+ c : U8) → Π (+ d : U8) → Π (+ j : Idx n) →
               Π (st : RowStateIdx n) → RowStateIdx n :=
  λ (-n : Nat) → λ (+ c : U8) → λ (+ d : U8) → λ (+ j : Idx n) → λ (st : RowStateIdx n) →
    match st motive (λ _ → RowStateIdx n)
      | rsi diag left row =>
          let (up, row1) = bufGet row j in
          (λ (+ upv : U32) →
            (λ (+ cur : U32) →
              rsi upv cur (bufSet row1 j cur))
              (min3 (addi upv (toU32 1)) (addi left (toU32 1)) (addi diag (cost c d))))
            up
```

Notice that `RowStateIdx n` is indexed by `n : Nat`, which currently violates `unboxed data is indexed` (`lib/muro/check.ex:7614`) unless `unboxed data` is also relaxed to allow erased `Nat` indices (or `RowState` is packed into a non-indexed struct). That interaction is another concrete trade-off between Option 1 and Option 2.

## 11. Decided v1 design

The maintainer approved these choices for v1. Phase 1 follows them.

1. **Bounds.** Unindexed `Buf E` with `U64` indices. `bufGet` returns `Opt E`. An out-of-bounds `bufSet` is a no-op. There is no length-indexed `Buf E n`, no `Idx n`, and no `forIdx`.
2. **Lifetime.** Scoped `withBuf` only. It allocates, passes the buffer to the callback, frees it when the callback returns, and requires the callback result to be plain `Data` so the buffer cannot escape. There is no first-class `bufNew` or `bufFree`, and no `bufToBytes`.
3. **Aliasing.** `is_data` requires every live constructor field to be `Data`. That also closes the pre-existing hole of a `Stream` stored in `data`. `sliceFold`, `bytesFold`, and `unfold` refuse only a capture that contains a `Buf`. `scale_omega` is not applied to every step capture. Checked with its parameters left open, `examples/cshrl/lib/synth.muro` already refused `+` on the abstract parameters `Feature` and `Carrier`. The field walk also refuses `+` on `PredProg` and on data that stores it, including `VersionSpace`, because `feat` stores a `Feature`. `examples/cshrl/envs/synth_bit.muro` supplies those parameters as data and still checks.
4. **Agda.** `agda/Muro/Buf.agda` stands outside `Tm`, the same way `Bytes` and `String` are modelled. `agda/Muro/Syntax.agda` has no `Buf` constructors. That file does not prove that the C image mutates in place.
5. **Elements.** Fixed-length `U8`, `U32`, `U64`, and `I64` only. No `F32`, no `unboxed data` elements, and no growable `bufPush`.
6. **Loops.** `sliceFold` and tail-recursive `Nat` functions. There is no built-in `forU64`.
7. **C representation.** A two-word fat pointer `{ T *p; size_t n; }`, matching `muro__slice`. `p` is not const.

## 12. Proposed phased implementation plan (after sign-off)

C and Rust lower buffers today. The other execution backends refuse a buffer term by name. Zig, Go, V, JavaScript, Elixir, Python, and Lean lowering remain Phase 2.

1. **Phase 1 (Core + C + Rust):**
   - Close the `is_data`, fold-capture, and `Muro.IR.Share` invariants with dedicated negative tests.
   - Add `agda/Muro/Buf.agda` (or `Tm` rules if Path B is chosen) and verify `make agda`.
   - Implement parser, AST, `Muro.Check`, `Muro.Grade`, `Muro.IR`, `Muro.IR.Check`, `Muro.IR.Eval`, `Muro.IR.Anf`, `Muro.IR.Rep`, `Muro.IR.Loop`, `Muro.Emit.C` (with `muro__FREE` and `letp` fusion), and `Muro.Emit.Rust` (`Vec<T>`, zero `unsafe`, move-only ownership, and `letp` fusion).
   - Add explicit refusal clauses on all other backends so no backend crashes on `{:buf, _}`.
   - Add `examples/levenshtein_buf.muro` (or test fixture), differential tests (`normalize` vs `Muro.IR.Eval` vs compiled C/Rust), and benchmark against the linked-list `Row` baseline from #496.
2. **Phase 2 (Remaining execution backends):**
   - Implement contiguous lowering on Zig (`[]T` + `defer free`), Go (`[]T`), V (`[]T`), JavaScript (TypedArrays), Elixir, Python, and Lean 4 (`Array`), with cross-backend differential tests.
3. **Phase 3 (Static bounds / extensions, if requested):**
   - Add `Buf E n` + `Idx n` + `forIdx` (if deferred from Phase 1), `F32` elements, and the Agda `Muro.IR` store-simulation proof connecting affine IR to `Muro.Own`.
