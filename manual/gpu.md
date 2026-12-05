---
title: GPU
slug: gpu
order: 16
summary: std:gpu.muro is Fin, Vec, the combinators, U32 monoids, and a device session. --backend wgsl emits that U32 fragment as WGSL compute kernels and a wgpu crate. A run outside the fragment is a comment.
---

# GPU

In brief: `std:gpu.muro` defines `Fin`, `Vec`, the combinators `gmap`, `gzip`, `ggen`, `ggather`, `greduce`, and `gscan`, the `U32` monoids, and the device session. `--backend wgsl` emits a scalar `U32` body of those combinators as a WGSL compute kernel. With `--out DIR` it writes the kernels and a wgpu crate. A run outside the fragment is named in a comment. It is not approximated. `gscatter` is not in the library.

## The library

Import `std:gpu.muro`. `Fin n` and `Vec A n` are indexed data. `Monoid A` carries an operation, an identity, and erased associativity and left and right identity. `add32`, `mul32`, `and32`, `or32`, and `xor32` cite `wlaw` for those laws at `U32`. See [Library](library.md#gpumuro) and [Limits](limits.md).

`gmap`, `gzip`, `ggen`, and `greduce` are structural recursion and stay polymorphic. `ggather` and `gscan` copy an element, so both are stated at `U32`. `gscatter` is absent: an injective `Fin n → Fin m` does not write every output slot when `n` is smaller than `m`.

The device session is `device`:

```
session device := send Nat (send Nat (send Unit (recv Unit (recv Nat (send Unit end)))))
```

That is alloc, copy in, launch, wait, read back, and free.

`examples/gpu_kernels.muro` is a zip (`saxpy`), a map (`shift1`), a gather (`ident`), a reduce (`sum32`), a scan (`prefixes`), and a generate (`iota`). The monoid is `add32`.

## The fragment

A kernel is a `run` whose body is a call of `gmap`, `gzip`, `ggen`, `ggather`, `greduce`, or `gscan`, and whose scalar body stays in this fragment:

- word literals, and `toU32` or `toU8` of a closed numeral
- `addi`, `subi`, `muli`, `andi`, `ori`, `xori`, `noti`, `shli`, `shri`, `eqi`, `lti`, `lei`
- `let` of a pair, and `match` on `WBool`
- a call of a non-recursive definition in the same fragment
- `fin32` of the index, read as the dispatch id

`U32` is WGSL `u32`. Wrapping arithmetic is modulo 2^32 on both sides. `U8` is stored as `u32` and masked to eight bits. A shift at or past the width is the guarded value on Muro, which for these unsigned shifts is zero. WGSL masks the shift amount, so the kernel writes the Muro test: if the amount is at least the width, the result is zero.

The kernel does not check data bounds. The only comparison against the length is the dispatch guard `gid.x >= params.n`. The workgroup size is 64.

Anything else is refused by name, in a comment, and is not written as a shader:

- `I64 is outside the U32 fragment`
- `U64 is outside the U32 fragment`
- `F32 is outside the U32 fragment`
- `recursion is outside the U32 fragment`
- `non-scalar body is outside the U32 fragment`
- `not a combinator kernel`
- `divi`, `remi`, `addc`, `subc`, `mulc`, `toNat`, `wlink`, and `wlaw`, each named as outside the fragment

`wlaw` and `wlink` are evidence. A checked `run` cannot contain them (`no promotion: wlaw in run mode`, `no promotion: wlink in run mode`). The emitter still names them if a body is that operator.

## Reduce and scan

Reduction is a workgroup tree. Each step is `op(left, right)`, the same order as `foldr`: the earlier element is the left operand. Out-of-range lanes are the identity. A length past one workgroup is another pass over the partials, until one group remains. Length 0 returns the identity on the host and does not launch.

Scan is inclusive and left-associated. One workgroup is a Hillis-Steele scan. A larger length scans the tile sums and adds those exclusive prefixes back in a second shader, `scan_add`. Length 0 returns the empty vector.

## Soundness

`agda/Muro/Gpu.agda` is checked under `--safe`. It models the schedules, not the WGSL text.

- `reduce-fold` and `reduceSch` say the tree reduction equals `foldr` for any monoid, using associativity and the two identity laws.
- `scan-fold`, `scanSch`, and `scan-length` say the scan schedule equals the sequential prefix fold, and that the result has the input's length.
- `identity-exactly-one` says that under the identity write map each output slot is written by exactly one thread.
- `injective-at-most-one` says an injective write map hits each slot at most once. `image-exactly-one` says a slot in the image is written exactly once. An unwritten slot is not claimed.

The result of an identity map, and of an injective map on its image, does not depend on thread order.

`agda/Muro/WordLaw.agda` proves every statement `wlaw` accepts. The five `U32` monoids are built from those statements. A non-commutative operation such as "last nonzero" (`op a b` is `a` when `b` is zero and `b` otherwise, identity zero) is associative, and `eqi` does not reduce on open terms, so the checker cannot accept it as `wlaw` and the library does not declare it. The generated crate contains `last_nonzero_for_test`, a schedule probe used by the tests. It is not a language kernel. The tree writes `op(left, right)`. A swapped tree would return the first nonzero of `[1, 0, 5]` instead of `5`.

## The host crate

```
mix muro.emit examples/gpu_kernels.muro --backend wgsl --out DIR
```

That writes `DIR/kernels/<name>.wgsl` and, for a scan, `DIR/kernels/<name>_add.wgsl`, plus `DIR/Cargo.toml` and `DIR/src/lib.rs`. The shaders are embedded with `include_str!`. Each accepted kernel is a typed function. Refused runs are comments only.

The device protocol is `pub mod muro__sessions`, generated by the same session emitter Rust uses (`Muro.IR.Session` and `Muro.Emit.Rust.Session`). The crate walks that machine. It does not copy the transition graph by hand. The wrapper binds the steps to wgpu: create the buffers, `queue.write_buffer`, one compute pass per dispatch, `device.poll` until the submission is done, a mapped read, and drop on free. There is no `unsafe`.

The states are alloc, copy in, launch, wait, read, and free. `read` is not a method of the state after launch. `free` consumes the state after read, and that state has no second `free` and no `read`. Three doctests, `read_before_wait`, `double_free`, and `use_after_free`, are `compile_fail` and do not need a GPU.

wgpu is pinned to 31.0.1. The crate's `rust-version` is 1.87. `cargo build` and `cargo clippy -- -D warnings` are the bar. `--out` with any other backend is `--out is only valid with --backend wgsl`. Without `--out`, `--backend wgsl` prints the kernels and the session image.

## Running the live test

The live test is excluded by default.

```
mix test --warnings-as-errors --only gpu
```

It builds the crate from `examples/gpu_kernels.muro` and runs each kernel on an adapter, for lengths 0, 1, 63, 64, 65, 255, 256, 257, 4096, and 100000, including a wrapping input `0xFFFFFFFF + 1`. It compares the words with the reference and, where the evaluator finishes, with `Muro.IR.Eval`. If wgpu finds no adapter the test prints `skipped: no adapter found` and passes.

On success it prints three lines: `adapter:`, `device_type:`, and `backend:` (Vulkan, Metal, or another wgpu backend).

CI installs `mesa-vulkan-drivers` and runs the same test with `WGPU_BACKEND=vulkan`, so the software Vulkan device is the adapter there. A log line `skipped: no adapter` fails that job. naga validation of every emitted kernel runs in the default `mix test`, with warnings as errors, and does not need an adapter.

`last_nonzero_for_test` runs in that same live test. It is the argument-order probe, not a kernel from the book.
