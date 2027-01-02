---
title: GPU
slug: gpu
order: 16
summary: std:gpu.muro is Fin, Vec, the combinators, U32 and U8 monoids, and a device session. std:kernel.muro adds spaces, ranks, and the same combinators except gfold2. --backend wgsl emits U32, U8, F32 element and gfold2 kernels, plus structured gmap/gzip/ggen kernels with U64/I64, single-constructor data structs, nullary enums, Opt, pairs, helper calls, and bounded tail-recursive Nat loops as WGSL and a wgpu crate; C, Rust, Zig, JavaScript, Go, and Elixir also lower gfold2 to nested CPU loops. A run outside the fragment is a comment.
---

# GPU

In brief: `std:gpu.muro` defines `Fin`, `Vec`, the combinators `gmap`, `gzip`, `ggen`, `ggather`, `ggatherf`, `gfold2`, `greduce`, `gscan`, and `gscan8`, the `U32` and `U8` monoids, and the device session. `std:kernel.muro` names those combinators again, except `gfold2`, and adds `Space`, `Rank`, `Div`, and `Cell`. `--backend wgsl` emits scalar `U32` or `U8` combinator kernels, `F32` bodies of `gmap`, `gzip`, `ggen`, `ggatherf`, and `gfold2`, and structured `gmap`/`gzip`/`ggen` kernels carrying `U64`/`I64` (emulated as 4-byte-aligned `MuroU64` limb pairs), single-constructor `data` structs, nullary enums, `Opt`, pairs, first-order helper functions, and bounded self-tail-recursive `Nat` countdown loops as WGSL compute kernels. With `--out DIR` it writes the kernels and a wgpu crate. The C, Rust, Zig, JavaScript, Go, and Elixir backends also lower `gfold2` to plain nested loops with the same `j` order so books using `gfold2` stay portable across CPU and GPU. A run outside the fragment is named in a comment. It is not approximated. `gscatter` is not in the library.

## The library

Import `std:gpu.muro`. `Fin n` and `Vec A n` are indexed data. `Monoid A` carries an operation, an identity, and erased associativity and left and right identity. `add32`, `mul32`, `and32`, `or32`, and `xor32` cite `wlaw` for those laws at `U32`. `add8`, `mul8`, `and8`, `or8`, and `xor8` cite the same laws at `U8`. See [Library](library.md#gpumuro) and [Limits](limits.md).

`gmap`, `gzip`, `ggen`, and `greduce` are structural recursion and stay polymorphic. `ggather` and `gscan` copy a `U32`. `ggatherf` copies an `F32`. `gscan8` copies a `U8`. `gfold2` copies an `F32`: every output lane reads every lane of both vectors. An abstract element is not copyable, so those five name the element. `gscatter` is absent: an injective `Fin n → Fin m` does not write every output slot when `n` is smaller than `m`.

The device session is `device`:

```
session device := send Nat (send Nat (send Unit (recv Unit (recv Nat (send Unit end)))))
```

That is alloc, copy in, launch, wait, read back, and free.

`examples/gpu_kernels.muro` is a zip (`saxpy`), a map (`shift1`), a gather (`ident`), a reduce (`sum32`), a scan (`prefixes`), and a generate (`iota`). The monoid is `add32`. The same file adds capture tests (`capMap`, `capLet`, `capGather`, `capReduce`, `capScan`, `capFree`, `capFreeAdd`), a `U8` map, reduce, and scan (`inc8`, `sum8`, `prefixes8`), `mul32` and `and32` (`prod32`, `mask32`), and shift helpers inlined into map, reduce, and scan (`mapShr`, `mapShl`, `mapShr8`, `sumShr`, `prefixesShr`, `sumShl`, `prefixesShl`). `capFree` inlines a helper whose body names `seven` while the caller scalar uses that spelling for a different value. `foldnz` and `scannz` are the sequential last-nonzero reference. They are not kernels.

## The fragment

A kernel is a `run` whose body is a call of `gmap`, `gzip`, `ggen`, `ggather`, `gfold2`, `greduce`, `gscan`, or `gscan8`, and whose scalar body stays in this fragment:

- word literals, and `toU32` or `toU8` of a closed numeral
- `addi`, `subi`, `muli`, `andi`, `ori`, `xori`, `noti`, `shli`, `shri`, `eqi`, `lti`, `lei`
- `let` of a pair, and `match` on `WBool`
- a call of a non-recursive definition in the same fragment
- `fin32` of the index, read as the dispatch id

`U32` is WGSL `u32`. Wrapping arithmetic is modulo 2^32 on both sides. `U8` is stored as `u32` and masked with `& 255u` on every load and at every combine, including the workgroup tree, the padding lanes, each scan phase, and the carry across workgroups. The identity is an identity of that masked operation: `0` for `addi`, `ori`, and `xori`, `1` for `muli`, and `255` for `andi`. A shift at or past the width is the guarded value on Muro, which for these unsigned shifts is zero. WGSL masks the shift amount, so the kernel writes the Muro test: if the amount is at least the width, the result is zero. Inlining a helper computes that use from the expanded body, so a shift hidden in a definition still splices the helper into the map, the reduce, the scan tile, and `scan_add`. Each binder of the cloned helper gets a fresh name, and only the uses that binder owns are rewritten. A free name stays the definition it named where the helper was written, even when the caller binds the same spelling. The inline is refused when that free name is not a definition and the caller uses the spelling (`capture is outside the U32 fragment`). A storage buffer whose name is a WGSL keyword is prefixed with `buf_`. `xs` stays `xs`. `as` is emitted as `buf_as`. A prefixed spelling that is already a storage binding, or a name the shader declares (`out`, `params`, `main`), gets a fresh suffix, so `as` beside `buf_as` is `buf_as` and `buf_as_1`. A storage name that is a predeclared WGSL name (`min`, `storage`, `read`, and the rest of that set) is freshened the same way, so the binding does not hide a call or a type the shader writes. The host function keeps each source parameter name and uploads it at the binding of that spelling, except that duplicate, colliding, underscore, or Rust-reserved parameter names are freshened. The same source name used for both inputs is one binding. A scalar uniform is the field `s_` plus the parameter's WGSL spelling, after `n` and before the padding. Fields that would share a name, including a keyword scalar beside `s` or beside another keyword, are freshened in source order against each other and against `n` and the padding names. The host uploads that same order, and each read uses its own field.

The kernel does not check data bounds. The length guard is `muro_ix >= params.n`. The linear index is `muro_g * 64 + lid.x`. `muro_g` is `group.y * 65535 + group.x`. A group id at or past the group count returns before that multiply, so the product does not wrap in `u32`. The workgroup size is 64. A dispatch wider than 65535 workgroups uses two dimensions. The host reconstructs the same linear group id. Reduce and scan keep their cross-workgroup order under that shape, because the group id is still the tile index.

Anything else outside both the scalar combinator fragment and the structured element-kernel fragment below is refused by name, in a comment, and is not written as a shader:

- `I64 is outside the U32 fragment` (for scalar combinators outside structured `gmap`/`gzip`/`ggen`, such as `greduce`/`gscan` or standalone helpers)
- `U64 is outside the U32 fragment` (same)
- `F32 is outside the U32 fragment`, for a body that is not an F32 element kernel
- `recursion is outside the U32 fragment` (when not a bounded self-tail-recursive `Nat` countdown loop inside structured `gmap`/`gzip`/`ggen`)
- `non-scalar body is outside the U32 fragment`
- `capture is outside the U32 fragment`
- `not a combinator kernel`
- `divi`, `remi`, `addc`, `subc`, `mulc`, `toNat`, `wlink`, and `wlaw`, each named as outside the scalar U32 fragment (`divi` and `remi` are supported inside structured `gmap`/`gzip`/`ggen` via `Opt`)

`wlaw` and `wlink` are evidence. A checked `run` cannot contain them (`no promotion: wlaw in run mode`, `no promotion: wlink in run mode`). The emitter still names them if a body is that operator.

## Structured element kernels and wide integers

When a `gmap`, `gzip`, or `ggen` kernel uses single-constructor data structs, nullary enums, pairs, `Opt`, `U64`, `I64`, `divi`, `remi`, helper functions, or bounded self-tail-recursive `Nat` countdown loops (such as multi-limb fixed-point arithmetic from `std:wide.muro` or physics rollouts like `examples/rl_halfcheetah_gpu.muro`), `--backend wgsl` lowers it through `Muro.Emit.Wgsl.Structured`:

- **4-byte-aligned storage layout:** every WGSL storage struct uses 4-byte-aligned (`u32` or `f32`) fields only. `U64` and `I64` are lowered to `struct MuroU64 { lo: u32, hi: u32 }` with exact 64-bit add, sub, mul, signed/unsigned compare, shifts, `divi`, and `remi` helpers (returning `Opt` with tag + payload, producing `wnone` on division by zero or `I64_MIN / -1`). The generated Rust wgpu host crate emits matching Rust structs (`#[derive(Clone, Copy, Debug, PartialEq, Eq)]`, omitting `Eq` whenever a struct transitively contains an `F32` field, and deduplicating colliding sanitized field names), `Option<T>` for `Opt`, tuples for pairs, `bool` for `WBool`, and flat little-endian `u32` serialization/deserialization with zero `unsafe`.
- **Flat algebraic data, `Opt`, and pairs:** single-constructor structs (including `unboxed data`, dropping erased fields by constructor quantity), nullary enums (`u32` tags), built-in `Opt` (`MuroOptU32` / `MuroOptU64`), and pairs lower to WGSL types. Multi-constructor data types with payload fields are refused. `Nat` scalar uniform parameters (such as rollout horizons) pass as `u32` uniforms; standard `pred`/`plus`/`minus`/`times` are resolved by pinned definition identity (`Muro.Emit.NatPrim`), user redefinitions compile as written, and `Nat` arithmetic (`suc`, `plus`, `times`) is accepted only when statically bounded below `2^32` so overflow is never silent.
- **First-order helpers and bounded tail loops:** non-recursive `run` helpers emit as WGSL `fn` definitions. A self-tail-recursive `run` that structurally matches a `Nat` countdown parameter (`0 => base`, `suc k => self k ...`) lowers to a WGSL `loop` with `var` state updates and `break`. Loop-invariant parameters stay read-only `let` bindings, return-position branches write directly to a single result slot, medium structs (`8..23` `u32` words) pass by `ptr<function, T>` whenever WGSL's root-identifier aliasing rule is satisfied, and large structs (`>= 24` `u32` words) live in a statically bounded per-thread read-write storage arena (`MURO_ARENA_WORDS`, bound by `WgslHost` and `GpuRollout`) with alias-checked in-place accumulator/mutator lowering, keeping GPU shader compilation memory and register pressure bounded on large state structs.
- **Refusals:** multi-constructor payload data types, recursive data types, mutual recursion, non-tail recursion, unbounded dynamic `Nat` arithmetic, higher-order function arguments inside helpers, `Bytes`/`Slice`/`String`, sessions inside kernel bodies, and `greduce`/`gscan` over structured data stay refused by comment.
- **Wide-integer standard library (`std:wide.muro`):** defines exact `U64Limbs`, `U128`, `U256`, and `I128` arithmetic and Q40 fixed-point helpers once in Muro from `U32` limbs so the checker, Elixir, C, Rust, Zig, Go, and WGSL agree bit for bit. Live GPU tests (`test/muro_wide_gpu_test.exs`, `test/muro_rl_halfcheetah_gpu_test.exs`) compare GPU readback bit-for-bit against emitted Elixir; `agda/Muro/Gpu.agda` does not model structured lowering, and there is no verified compilation of WGSL shaders.

## F32 element kernels

`gmap`, `gzip`, `ggen`, a simple `ggatherf`, and `gfold2` may carry `F32`. `examples/gpu_f32_kernels.muro` is the element book. `gfold2` is the sequential fold below.

- Storage is `array<f32>`.
- `fadd`, `fsub`, `fmul`, and `fdiv` are `+`, `-`, `*`, and `/`. `fneg` is unary minus. `frsqrt` is `inverseSqrt`. `fmin` and `fmax` are `min` and `max`.
- `flt` and `fle` are `<` and `<=`. The existing `WBool` path emits `select`. WGSL `select` takes the false branch, then the true branch, then the condition.
- A literal is `bitcast<f32>(0x........u)` of the stored bits. The surface decimal is not what the shader contains.
- `ggatherf` is accepted when the index is the existing `Fin` fragment (`fzero`, `fsuc`, `fin32`, `index`) and the kernel copies the `f32`. A float operation in the index is `non-scalar body is outside the U32 fragment`.
- `greduce` of `F32` is the comment `greduce is outside the F32 fragment`. `gscan` of `F32` is `gscan is outside the F32 fragment`. `gscan8` stays `U8`. There is no float monoid. Float add is not associative, and the tree schedule would be the wrong schedule.
- The host crate types an `F32` vector as `Vec<f32>` and `&[f32]`. Upload is `f32::to_le_bytes` into the existing byte buffer. Readback is `f32::from_le_bytes`. The byte length is `4 * n`. There is no `unsafe`.

`agda/Muro/Gpu.agda` is unchanged. It does not model these operators. The kernels are tested, not extracted. This is not verified compilation of floats.

## A sequential fold

`gfold2` writes one `F32` per lane. Lane `i` starts at `zero` and applies `step(xs[i], ys[i], xs[j], ys[j], acc)` for `j` from 0 through `n - 1`, in that order. `n` is erased. The host reads the length from the first buffer. The bindings are the element-kernel bindings. The body is a loop on `muro_j`. After the loop the lane writes `out[muro_ix]` and no other slot.

This is not a monoid and not a tree. Float add is not reassociated, which is why `greduce` of `F32` stays refused. The reference in `std:gpu.muro` is `gfold2-row` and `gfold2-acc`, ordinary structural recursion. The emitter recognises the name `gfold2` and does not compile that reference.

A lambda applied to values in the step, including a fully applied curried lambda, and a pair `let` in the step, become WGSL `let`s. A lambda or a pair `let` nested under an operator is the same let. Each argument of a curried lambda is compiled in the environment outside that spine, and the body is compiled after those lets are installed. A later argument that mentions a name an earlier binder shadows reads the outer binding. A named helper applied to those same arguments reads that binding. A continuation, where the later argument sits inside the earlier lambda, is a different term and reads the let. A lambda in `zero` is refused: the initial value is an expression of the element fragment, and a raw lambda there is not a fold let. Binders that would print one WGSL name get distinct names. A binder that would hide a predeclared WGSL name, such as `min`, `max`, `select`, `bitcast`, or `inverseSqrt`, or a WGSL reserved word, is freshened the same way, and each use reads the let that binder owns. The right hand side is computed once, so `frsqrt` of a shared distance is one `inverseSqrt`. An element kernel still inlines a pair `let`. The two vectors may be one parameter. The shader binds that buffer once. The step's own binders are affine in the library type. A reusable `F32` inside the step is a lambda marked `+`, which is how a distance can be squared and also multiplied into the force.

The kernel does not check data bounds. `muro_ix >= params.n` returns before the index is used, and `muro_j >= params.n` ends the loop. Those tests are the same trusted emitter pattern as the other kernels. `agda/Muro/Gpu.agda` does not model this loop or `F32`. There is no proof that the shader text matches the reference, and no proof of the step's arithmetic. `F32` operators are uninterpreted. The checker refuses an identity at `F32`.

The C (`--backend c`), Rust (`--backend rust`), Zig (`--backend zig`), JavaScript (`--backend js`), Go (`--backend go`), and Elixir (default) backends also lower a `gfold2` run into nested loops over `i` and `j` from 0 through `n - 1` in that same order. Each emits binary32 helpers matching the `Muro.F32` bit reference (canonical NaN `0x7FC00000`, bit-level `fneg`, IEEE `fmin` and `fmax` with signed-zero ordering, and binary64-rounded `frsqrt`; C computes that square root in standalone C11 without `<math.h>` or `-lm`). Non-recursive `run internal` scalar helpers used only by `gfold2` runs are inlined and omitted from standalone output. Exported non-`gfold2` `F32` runs keep each backend's existing refusal or comment behavior. Backends without CPU `gfold2` lowering (`haskell`, `v`, `lean`, `rattle`, `cobol`, `nif`, `python`, `bend`, `asm`, and `mbi`) continue to refuse with their existing messages. See [Machine numbers](machine.md#f32-and-tensor).

## Reduce and scan

Reduction is a workgroup tree. Each step is `op(left, right)`, the same order as `foldr`: the earlier element is the left operand. Out-of-range lanes are the identity. A length past one workgroup is another pass over the partials, until one group remains. Length 0 returns the identity on the host and does not launch.

Scan is inclusive and left-associated. One workgroup is a Hillis-Steele scan. A larger length scans the tile sums and adds those exclusive prefixes back in a second shader, `scan_add`. Length 0 returns the empty vector.

## Soundness

`agda/Muro/Gpu.agda` is checked under `--safe --without-K`. It models the schedules, not the WGSL text. The emitted WGSL and the wgpu crate are trusted generated code, covered by emit tests. There is no verified compilation.

- `reduce-fold` and `reduceSch` say the tree reduction equals `foldr` for any monoid, using associativity and the two identity laws.
- `scan-fold`, `scanSch`, and `scan-length` say the scan schedule equals the sequential prefix fold, and that the result has the input's length.
- `identity-exactly-one` says that under the identity write map each output slot is written by exactly one thread.
- `injective-at-most-one` says an injective write map hits each slot at most once. `image-exactly-one` says a slot in the image is written exactly once. An unwritten slot is not claimed.

The result of an identity map, and of an injective map on its image, does not depend on thread order.

WordLaw proves those residue laws. The Elixir `wlaw` check matches the same shapes and is not that proof. The five `U32` monoids and the five `U8` monoids are built from those statements. The shader masks a `U8` combine so the residue stays in range. The schedule proof is the same tree. A non-commutative operation such as "last nonzero" (`op a b` is `a` when `b` is zero and `b` otherwise, identity zero) is associative, and `eqi` does not reduce on open terms, so the checker cannot accept it as `wlaw` and the library does not declare it. The generated crate contains `last_nonzero_for_test`, a schedule probe used by the tests. It is not a language kernel. The tree writes `op(left, right)`. A swapped tree would return the first nonzero of `[1, 0, 5]` instead of `5`.

## Kernel logic

`std:kernel.muro` imports `std:gpu.muro`. `kmap`, `kzip`, `kgen`, `kgather`, `kgatherf`, `kreduce`, `kscan`, and `kscan8` are those combinators. A body that is one of them is the fragment above. `Place` and `View` are refused as `not a combinator kernel`. `global` is the storage buffer that fragment writes. `shared` and `reg` are not allocated from a `Place`. Reduce and scan already use `var<workgroup> smem`. This book does not send a `Place` there.

`Below` is `Unit` when the inner rank sits strictly inside the outer one, along `lane` inside `subgroup` inside `block` inside `grid`. The six witnesses are `tt`. `rank-irrefl` says a rank is not below itself. `Resident` is `Unit` for `global` at `grid`, `shared` at `block`, and `reg` at `lane`. `subgroup-unplaced` says a subgroup is resident in none of the three spaces. A subgroup has no numeric width.

`block-lanes` is `64`, by `refl`. Accepted shaders print `@workgroup_size(64)`. That is the numeral and the shader text. It is not a proof about WGSL syntax. `Div w n` is `dzero` at length `0` and `dstep`, which adds one tile of width `w`. `div-block-0`, `div-block-1`, `div-block-2`, and `div-block-4` are `Div 64` of `0`, `64`, `128`, and `256`. `kreduce-aligned` takes the witness erased. The monoid stays abstract, so the run is `non-scalar body is outside the U32 fragment`. An erased argument is dropped, so the witness is not a premise of a shader.

`Cell w q` pairs a tile `Fin q` with an offset `Fin w`. `cell-offset-inj` and `cell-tile-inj` say equal cells have the same offset and the same tile. The book does not give a bijection with `Fin` of the product. `writes n i` is `i`. `writes-covers` and `writes-at-most-one` are that identity: lane `i` writes slot `i`. This is checker evidence on the write map the element kernels and the scan use. `agda/Muro/Gpu.agda` is unchanged. There is no verified compilation.

`ksum` is `kreduce` on `add32`. `kprod` is `kzip` of `muli`. `kdot` is `ksum` of that product, and `kdot-split` is `refl`. The nested call is `non-scalar body is outside the U32 fragment`. `kmatvec2` is one zip of width 2, `addi` of `muli a x0` and `muli b x1`, and `kmatvec2-zip` is `refl`. It is not a shared-memory tile. `sq32` squares a reusable `U32`. `ksq` maps an affine call of `sq32`, and the shader inlines `(xs[muro_ix] * xs[muro_ix])`. `sq32` itself is `not a combinator kernel`. `kscale` maps `muli x inv`. `krms` is those two maps and is `non-scalar body is outside the U32 fragment`. `kpipe` keeps both functions as parameters and is the same refusal. `kswiglu` is `kzip` of `muli`. `kprefixes` is `kscan` on `add32`. `kmap-is-gmap`, `ksum-is-greduce`, `kprefixes-is-gscan`, and `kswiglu-zip` are `refl`.

`examples/gpu_kernel_logic.muro` is the showcase.

- `matvec-11` is `kmatvec2` of `(2, 1)` on `[3, 4]` and `[5, 6]`, equal to `[11, 14]`.
- `dot-23` is `kdot` of `[2, 3]` and `[4, 5]`, equal to `23`.
- `swiglu-8` is `kswiglu` of those vectors, equal to `[8, 15]`.
- `prefixes-1` is `kprefixes` of `[1, 2]`, equal to `[1, 3]`. The scan is inclusive and the identity is `0`.
- `lane0` and `lane1` read those lanes of `[3, 4]`. `write0` and `write1` are `writes` there. `cell-lane0` and `cell-lane1` are the offsets of the two cells of `Cell 2 1`.
- `sumBlocks` is that `U32` sum under an erased `Div 64` witness. `sumBlocks-is-ksum` is `refl` for every length that has a witness. `sum-empty` is the empty vector at `div-block-0`, equal to `0`.
- `sq-all` says `ksq` equals the sequential `refSq` for every length and every vector. `refSq` is `recursion is outside the U32 fragment`.
- `fuse-eq` says `fusedRms` equals `krms` for every scale and every vector. `fusedRms` is one map, `muli` of the square and the scale, and the shader is `((xs[muro_ix] * xs[muro_ix]) * params.s_inv)`. `krms` does not emit. `fuse-18` is scale `2` on `[3]`, equal to `[18]`. `rms-ref` is `krms` equal to `kscale` of `refSq`.

`rmsSquare`, `rmsScale`, and `swiglu` are the `F32` element kernels: `fmul` of a lane with itself, `fmul` of a lane with a scale, and `fmul` of a gate lane with an up lane. They emit as `array<f32>`. They are not equated. The checker refuses an identity at `F32`. There is no `F32` reduce and no `exp`. The mean of the squares, and `frsqrt` of a reduction, are not device kernels. `swiglu` is that product. The gate is a host vector. `fsq` is the reusable square and is `F32 is outside the U32 fragment`. `rmsSquare` inlines it.

naga validates the emitted shaders in the default test suite. The live dispatch of this book is tagged `:gpu`. Lengths `0`, `2`, `64`, and `65` are compared with the wrapping sequential `U32` reading and with `Muro.F32` for the three float kernels. `kmatvec2` of the closed pair is `[11, 14]`. A missing adapter prints `skipped: no adapter found` and the test passes. `Muro.F32` is the bit reference. It is not an equation of the type theory.

## The host crate

```
mix muro.emit examples/gpu_kernels.muro --backend wgsl --out DIR
```

That writes `DIR/kernels/<name>.wgsl` and, for a scan, `DIR/kernels/<name>_add.wgsl`, plus `DIR/Cargo.toml` and `DIR/src/lib.rs`. The shaders are embedded with `include_str!`. Each accepted kernel is a typed function. Refused runs are comments only.

The device protocol is `pub mod muro__sessions`, generated by the same session emitter Rust uses (`Muro.IR.Session` and `Muro.Emit.Rust.Session`). The crate walks that machine. It does not copy the transition graph by hand. The wrapper binds the steps to wgpu: create the buffers, `queue.write_buffer`, one compute pass per dispatch, `device.poll` until the submission is done, a mapped read, and drop on free. The pipeline layout lists every declared binding. A derived layout drops a buffer the inlined body does not read, and the bind group would then disagree with the host. `queue.submit`, `device.poll`, and the map callback return `Result`. A failure is `GpuError` to the caller. The wait polls in steps of 200 milliseconds and gives up after 30 seconds. It does not report success when the queue cannot be waited on, and it does not wait forever. There is no `unsafe`.

The states are alloc, copy in, launch, wait, read, and free. `read` is not a method of the state after launch. `free` consumes the state after read, and that state has no second `free` and no `read`. Three doctests, `read_before_wait`, `double_free`, and `use_after_free`, are `compile_fail` and do not need a GPU.

wgpu is pinned to 31.0.1. The crate's `rust-version` is 1.87. `cargo build` and `cargo clippy -- -D warnings` are the bar. `--out` with any other backend is `--out is only valid with --backend wgsl`. Without `--out`, `--backend wgsl` prints the kernels and the session image.

## Running the live test

The live test is excluded by default.

```
mix test --warnings-as-errors --only gpu
```

It builds the crate from `examples/gpu_kernels.muro` and runs each kernel on an adapter, for lengths 0, 1, 63, 64, 65, 255, 256, 257, 4096, and 100000, including a wrapping input `0xFFFFFFFF + 1`. It compares the words with the Elixir reading. It also compares them with `Muro.IR.Eval`, except lengths 4096 and 100000, which are reading-only: the structural evaluator is not in tail position, and a stack crash is not fuel. The same lengths run `examples/gpu_f32_kernels.muro`. `+`, `-`, `*`, `/`, `min`, `max`, and `neg` on finite inputs with finite results are compared as bits with `Muro.IR.Eval` on the sizes that are not reading-only, and with `Muro.F32` on every size. `clamp` does not pass `-0`: WGSL `min` and `max` of two subnormals may return either input, and `-0` with `+0` is that case. `inverseSqrt` is positive and finite, and it may differ by at most 4 ulp. That bound is a test bound. WGSL does not require `inverseSqrt` to be correctly rounded, and the bound is not a proved error. An evaluator disagreement fails. An out-of-fuel result fails unless the pair is in `@fuel_allowlist`. That list starts empty. A pair on it must run out of fuel, and a pair that runs out of fuel must be on it. A timeout fails. If wgpu finds no adapter the test prints `skipped: no adapter found` and passes. The same command also runs `test/muro_kernel_logic_gpu_test.exs`, the dispatch named under Kernel logic.

On success it prints three lines: `adapter:`, `device_type:`, and `backend:` (Vulkan, Metal, or another wgpu backend).

CI installs `mesa-vulkan-drivers` and runs the same test with `WGPU_BACKEND=vulkan`, so the software Vulkan device is the adapter there. A log line `skipped: no adapter` fails that job. naga validation of every emitted kernel runs in the default `mix test`, with warnings as errors, and does not need an adapter.

`last_nonzero_for_test` and `last_nonzero_scan_for_test` run in that same live test, across sizes around one workgroup, its multiples, and more than one dispatch of the partials tree. They are the argument-order probe, not kernels from the book. The identity literal is baked into those shaders. A value that is not a `u32` literal is refused.
