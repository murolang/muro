# Changelog

## 0.29.67

Adds multi-limb wide fixed-width integer arithmetic (`std:wide.muro`), structured WGSL lowering (`lib/muro/emit/wgsl/structured.ex`) with a per-thread storage arena and in-place accumulator lowering enabling bounded-memory GPU-batched Q40 HalfCheetah rollouts (`examples/rl_halfcheetah_wide.muro`, `examples/rl_halfcheetah_gpu.muro`), Muro-native GPU-batched CEGIS + CEGAR rollout synthesis (`lib/muro/synth/numeric/gpu_rollout.ex`, `examples/rl_halfcheetah_synth_policy.muro`), and regression tests (`test/muro_wide_gpu_test.exs`, `test/muro_rl_halfcheetah_gpu_test.exs`, `test/muro_rl_halfcheetah_synth_test.exs`, `test/muro_emit_wgsl_test.exs`), while recording why global [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) `CoindHomo` / box-CEGAR policy certification is not claimed without simplifying the physics or weakening the abstraction.

- **Wide fixed-width integers and structured WGSL backend (`lib/muro/std/wide.muro`, `lib/muro/std.ex`, `lib/muro/emit/wgsl/structured.ex`, `lib/muro/emit/wgsl.ex`, `lib/muro/emit/wgsl_host.ex`, `lib/muro/ir/share.ex`, `lib/muro/emit/asm.ex`, `lib/muro/emit/asm_proto.ex`, `lib/muro/emit/asm_sel.ex`, `lib/muro/emit/asm_alloc.ex`).** Adds `std:wide.muro` defining unboxed multi-limb `U64Limbs`, `U128`, `U256`, and `I128` arithmetic (including 5-stage barrel shifts, 64x64->128 and looped schoolbook 128x128->256 products, exact hardware-div 128-bit division in at most 11 chunks, signed truncation toward zero, and exact Q40 multiply/divide helpers) from `U32` limbs once in Muro so the checker, Elixir, C, Rust, Zig, Go, and WGSL agree bit for bit. Extends `--backend wgsl` (`Muro.Emit.Wgsl.Structured` and `Muro.Emit.WgslHost`) so `gmap`, `gzip`, and `ggen` kernels support 4-byte-aligned `U64`/`I64` (`MuroU64`), `divi`/`remi`/`Opt`, single-constructor algebraic data structs (dropping erased constructor fields by quantity, deriving `Eq` only when fields transitively support it, and deduplicating colliding sanitized or runtime-reserved struct names in WGSL and Rust), nullary enums, `WBool`, and pairs (with matching Rust host types `Option<T>`, tuples, `bool`, and structs), positional-id vector and `ggen` length resolution (refusing non-parameter `ggen` lengths, non-fixed-width dead `Vec` parameters, empty data types, and closed shift amounts above `2^32 - 1` consistently across both element and structured emitters), first-order helper functions (respecting canonical active-parameter and pattern-binder shadowing across get/update/mutator/wrapper/loop analyses), bounded self-tail-recursive `Nat` countdown loops with loop-safe `Nat` dispatch, pinned-identity standard `Nat` primitives with static `< 2^32` overflow checking, loop-invariant parameter elision, return-position branch lowering, `ptr<function, T>` pass-by-pointer for medium structs under WGSL aliasing rules, and a statically bounded per-thread storage arena (`MURO_ARENA_WORDS`, `muro_arena` binding) with post-emission scheduled WGSL peak/liveness verification (`verify_arena_lines/3`), 5-phase topological read-before-write tail-loop scheduling with provenance-driven staging, path-prefix alias provenance tracking across `let`/`mdata`/`letp`/lazy fields/helper returns (with unique scope tags and fail-closed handling of empty or unknown provenance, plus pointer-dereferencing medium-struct arena setters), bounds-checked WGSL arena helpers (`muro_sp_base`, `muro_sp_end`, `arrayLength(&muro_arena) / MURO_ARENA_WORDS`, and overlap-safe `muro_a_copy`), checked `n * arena_words` `u32` allocation arithmetic in `WgslHost` and `GpuRollout`, and `PowerPreference::HighPerformance` adapter selection in `WgslHost` so Vulkan shader compilation stays within bounded host memory, while keeping multi-constructor payload data, recursive data, non-tail recursion, unbounded dynamic `Nat` arithmetic, and structured `greduce`/`gscan` refused by comment. Extends `Muro.IR.Share` specialization to clear irrelevant caller facts in `splice/8` using `free_vars/1`, eliminates quadratic slot/regex work in `Muro.Emit.AsmAlloc` on large first-order wide-integer books, and runs an AST-level `AsmProto.check_funs_scope/2` pre-check before ASM lowering and register allocation so scope refusals (such as non-closed shift amounts) fail fast without altering supported assembly output.
- **GPU-capable HalfCheetah and Muro-native GPU-batched policy synthesis (`examples/rl_halfcheetah_wide.muro`, `examples/rl_halfcheetah_gpu.muro`, `examples/rl_halfcheetah_synth_policy.muro`, `lib/muro/synth/numeric/gpu_rollout.ex`, `lib/muro/synth/numeric/host.ex`, `lib/muro/synth/numeric/cegis.ex`, `lib/muro/cli/synth.ex`).** Adds the exact fixed-width `I128` Q40 HalfCheetah-v5 step (`rl_halfcheetah_wide.muro`, emitting to Elixir, C, Rust, Zig, and Go) and its four `naga`-validated WGSL compute kernels (`batchStepHCW`, `batchStepContHCW`, `batchRolloutPhaseHCW`, `batchRolloutFeedbackHCW` in `rl_halfcheetah_gpu.muro`), verified bit-exact (0 mismatches) against emitted Elixir of `examples/rl_halfcheetah.muro` across 5,000 GPU transitions (95,000 Q40 outputs) and across all six backends on 200-step rollouts (`424554766079460` Q40). Extends `mix muro.synth --on numeric` with `Muro.Synth.Numeric.GpuRollout` (forwarding `--fuel` to `Muro.emit_wgsl/2`, binding `MURO_ARENA_WORDS` scratch buffers when present, and checking kernel-erased grades via `Muro.Grade.kernel_qty/1`) to run unseeded GPU-batched CEGIS + CEGAR policy search exclusively on Muro's own emitted WGSL shaders over phase-clock (`P in {2, 4, 6, 8}`) and phase-indexed state-feedback families (zero outside simulators, Python, or RL libraries in the loop). Running `mix muro.synth examples/rl_halfcheetah_gpu.muro --on numeric --out examples/rl_halfcheetah_synth_policy.muro` evaluates 38,209 candidates (24,695,440 GPU env steps, 2 CEGAR rounds) and writes the checked `PolicyProg` book `examples/rl_halfcheetah_synth_policy.muro` (`P = 4`, `offs = [0, 1, 0, 0, 0, 0]`, `wids = [3, 2, 3, 3, 2, 2]`, `lo = [1, 1, 1, -1, -1, 0]`, `hi = [-1, -1, -1, 1, 1, -1]`, Muro Q40 20-start x 1000-step mean return `4425.526`, min `4276.426`, `20/20` upright, mean `vx = 4.976 m/s`; post-search real MuJoCo 4.2.0 20-seed check: mean return `4425.193`, min `4327.763`, `20/20` upright, mean `vx = 4.975 m/s`), exiting 1 honestly because global [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) `CoindHomo` / `CoinductiveHomomorphism` optimality is not proved (17D Jacobian reaches `||J_1||_inf = 665.07` at steady-state `phi = 2`, and evaluating all 729 discrete actions at steady state shows `405`, `214`, `421`, and `649` alternatives beat `pi` on 1-step reward `r1` across phases `0..3` and `18/728` beat `pi(2)` on 19-step/20-step return).
- **Tests, CI, docs, emitter fixes, pins, and digest (`lib/muro/emit/haskell.ex`, `lib/muro/ir/eval.ex`, `lib/muro/ir/eval/ref.ex`, `test/ir_diff_helper.exs`, `test/muro_ir_diff_test.exs`, `test/muro_ir_eval_test.exs`, `test/test_helper.exs`, `test/muro_cli_test.exs`, `.github/workflows/ci.yml`, `test/muro_wide_gpu_test.exs`, `test/muro_rl_halfcheetah_gpu_test.exs`, `test/muro_rl_halfcheetah_synth_test.exs`, `test/muro_emit_wgsl_test.exs`, `test/support/arena_regression_fixture.ex`, `test/muro_emit_haskell_test.exs`, `test/muro_emit_asm_scope_test.exs`, `test/muro_emit_fsm_test.exs`, `test/muro_std_test.exs`, `test/muro_emit_bend_live_test.exs`, `manual/gpu.md`, `manual/synth.md`, `manual/library.md`, `manual/examples.md`, `manual/language.md`, `manual/for-agents.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Fixes `Muro.Emit.Haskell` word layout inference so bitwise `:and`/`:or`/`:xor`/`:not` on word kinds keep their word layout rather than `:wbool` (avoiding spurious `muro__abort` in match arms), names `Muro.Emit.WgslHost`'s `Gpu` accessors `wgpu_device`/`wgpu_queue` to avoid colliding with `std:gpu.muro`'s `device` session name, adds wide-integer GPU, HalfCheetah GPU bit-exactness, synthesized policy short-horizon and fuel-forwarding, structured WGSL host/grade/shadowing/struct-deduplication/loop-safe-Nat/storage-arena-regression (non-GPU structural, provenance-lattice, verifier-refusal, host-overflow, shift-guard, and 36-kernel live GPU bit-exact), ASM fast scope-refusal, Haskell bitwise-arm (`U8`/`U32`/`U64`/`I64`), and `std:wide.muro` tests, adds semantics-preserving `Muro.IR.Eval.compile/1`, precomputed constructor-table support in `Muro.IR.Eval.Ref`, and short-lived heap-bounded reference evaluation in `Muro.IRDiff` (one fresh process per evaluation with hard `max_heap_size` failing loudly by default, instant kill on timeout or caller exit, and full crash propagation, with regression tests), splits `test/muro_ir_diff_test.exs` into 3 plain default corpus modules and 3 plain `:slow` HalfCheetah modules (2 sequential halves per book, preserving all books, runs, generated inputs, `@untied`, and corpus-wide agreement assertions), moves `--only slow` to a parallel `Elixir slow` CI job (`--max-cases 3` on the self-hosted runner, required before `Hex and tag`), updates `manual/gpu.md`, `manual/synth.md`, `manual/library.md`, `manual/examples.md`, `manual/language.md`, and `manual/for-agents.md`, records Bend refusal and IR-diff entries, bumps package pins to `0.29.67` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.67`), and regenerates `emit-examples.digest`.
- **Compact bytecode VM lowering for large structured WGSL kernels (`lib/muro/emit/wgsl/structured_vm.ex`, `lib/muro/emit/wgsl/structured.ex`, `lib/muro/emit/wgsl.ex`, `lib/muro/emit/wgsl_host.ex`, `lib/muro.ex`, `lib/muro/synth/numeric/gpu_rollout.ex`, `test/muro_emit_wgsl_vm_test.exs`, `test/muro_rl_halfcheetah_gpu_test.exs`, `test/fixtures/emit-examples.digest`).** Fixes `Muro.RlHalfcheetahGpuTest` timeouts on software Vulkan (`llvmpipe`) and OpenGL caused by shader compilers exhaustively inlining deep structured WGSL helper call graphs into `main()` (expanding ~5k-line HalfCheetah shaders into >55k lines and >170k SPIR-V instructions). When `Muro.Emit.Wgsl.Structured.estimate_inlined_lines/2` exceeds the direct-inlining threshold (`6,000` lines), `Muro.Emit.Wgsl` emits both the native WGSL kernel (`<name>.wgsl`, used on hardware Vulkan/Metal/DX12 adapters) and a compact resumable bytecode VM kernel (`<name>_vm.wgsl` plus `<name>.bc`, selected automatically on `Cpu` and `Gl` adapters or when `force_vm: true` / `MURO_WGSL_USE_VM=1` is set) backed by a read-only storage buffer (`var<storage, read> muro_bc`), a bounded set of sp-free promoted native WGSL leaf functions (including `MuroPair_` struct dependencies) dispatched through a single `muro_vm_leaf` site, bounded per-submission VM step budgets (`muro_vm_status`) in `WgslHost` and `GpuRollout`, fail-closed arena alias provenance tracking and single-mutator tail-call staging, and statically verified `MURO_ARENA_WORDS`, `MURO_VM_STATE_WORDS`, and `MURO_MAX_CALL_DEPTH` bounds, covered by unit and live GPU regression tests in `test/muro_emit_wgsl_vm_test.exs` and `test/muro_rl_halfcheetah_gpu_test.exs`.

## 0.29.66

Adds a cross-backend hello world demo (`examples/cross_backend_hello.muro`, `scripts/cross_backend_hello.exs`, `scripts/cross_backend_hello/`) that runs one checked Muro book end to end from the BEAM across Muro's existing Elixir, C, Rust, and WGSL (GPU via `wgpu`) emitters with per-hop reference checks, first-order wire encode/decode round-trip checks, and tamper tests (tested, not certified; certification through implementation towers is tracked in #679 after #673).

- **Cross-backend hello world book (`examples/cross_backend_hello.muro`).** Defines a small greeting, counter, and 4-phase cycle machine (`Phase`: `pGreet`, `pCount`, `pRelay`, `pReturn`; `MachineState` carrying `step`, `phase`, and running `checksum`) whose `stepVec` run uses `std:gpu.muro`'s `gfold2` over a 3-lane vector `[step, phaseCode, checksum]` with lane selectors `[0.0, 1.0, 2.0]` so Muro's existing Elixir, C, Rust, and WGSL emitters compile the same step function directly. Also exports `helloWord`, `phaseName`, `phaseCode`, `phaseOfCode`, `nextPhase`, `stepWord`, and `stepAt` (runnable with `mix muro.run`), with zero-axiom, zero-hole internal evidence (`phase-roundtrip`, `phase-cycle-4`, and closed trajectory checks `stepAt-1` through `stepAt-5`) formally proved by `mix muro.check`.
- **BEAM controller and minimal target boundary glue (`scripts/cross_backend_hello.exs`, `scripts/cross_backend_hello/tour.ex`, `scripts/cross_backend_hello/c_hop.c`, `scripts/cross_backend_hello/rust_hop.rs`, `scripts/cross_backend_hello/gpu_hop.rs`).** Runs `BEAM (Elixir) -> C -> Rust -> GPU (WGSL) -> BEAM` via one command (`mix run scripts/cross_backend_hello.exs`, falling back to `BEAM -> C -> Rust -> BEAM` when no GPU adapter is found or `--no-gpu` is passed, and failing with nonzero status when `--gpu` is passed without an available adapter). Target glue contains no step logic and handles only compiling/invoking the emitted code, encoding and decoding the 20-byte little-endian first-order wire state (`MCH1`, version 1, `step`, `phase`, `checksum`), verifying receiver decode round-trips, and printing each hop line using emitted greeting text. The controller computes initial and final phase labels via emitted `phaseName(phaseOfCode(...))`, cross-checks external hop display text against emitted `helloWord`/`phaseName`, and compares every step on every hop against `Muro.IR.Eval` (`stepVec` and `stepWord`).
- **Tests, docs, pins, and digest (`test/muro_cross_backend_hello_test.exs`, `test/muro_emit_fsm_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `README.md`, `manual/examples.md`, `mix.exs`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds end-to-end CPU and `:gpu` live tour tests, `naga` WGSL validation, `mix muro.run` and `Muro.IR.Eval` per-hop agreement tests, wire and `F32` encode/decode round-trip tests, custom-book emitted `helloWord`/`phaseName` tests, strict GPU skip-detection and explicit `--gpu` unavailable-adapter error tests, and negative tamper checks (corrupted wire frames on BEAM/C/Rust/GPU, receiver decode mismatch, wrong hop result, display-text mismatch, and final-state mismatch), handles `examples/cross_backend_hello.muro` alongside `examples/gpu_kernels.muro` in `test/muro_emit_fsm_test.exs` while testing warning-free compilation with `Muro.F32` available, clearly labels the demo as tested and not certified (tracked in #679 after #673), bumps package pins to `0.29.64` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.64`), and regenerates `test/fixtures/emit-examples.digest`.

## 0.29.65

`Buf E` is a fixed-length buffer of `U8`, `U32`, `U64`, or `I64`, indexed by `U64`, not by a length index. `withBuf` allocates the buffer, passes it to the callback (including local and partially applied `%1` linear callbacks), and frees it when the callback returns. The callback result must be plain `Data`. `bufGet` returns `Opt E`. An index past the end on `bufSet` or `bufSwap` does not write. `sliceFold`, `bytesFold`, and stream `unfold` refuse a repeated step that captures a buffer or any non-`Data` affine or linear value (including type variables, closures, and wrappers over them), and a reusable `+` seed binder on `unfold` scales non-`Data` seed captures to reusable uses. Phase 1 has no length-indexed `Buf E n`, no `Idx n`, no `forIdx`, no `forU64`, no `F32` elements, and no `bufPush`, `bufNew`, `bufFree`, or `bufToBytes`. A data type counts as `Data` only when every live constructor field is `Data` or a `+` reusable field of a copyable type. An affine field whose type is a function is not `Data`, so `+` on a wrapper of that field is refused, while a `+` reusable function field (as in `Real`) is accepted because construction already scales its captures to reusable. A declaration that stores a `Stream` is accepted. Using that type where `Data` is required (`+`, a `:reuse` binder, or `Opt`) is refused.

C lowers a buffer to `{ T *p; size_t n; }` and frees that allocation with `muro__FREE` when `withBuf` returns. C emission gates on `Muro.IR.Check`, `Muro.Grade.erase/1` keeps reusable grade pairs as `:reuse` so graded reusable runs pass `Muro.IR.Check` and emit valid C, and `Muro.IR.Loop` declines fusion when a loop reaches a buffer operation directly or through helper calls. A `Buf` stored in or read from a polymorphic slot (including across `let`, `WBool`/`Opt`/`Atom` matches, `withBuf`, and nested or spec-aliased polymorphic wrappers such as `Box (Box (Buf U32))`) is refused with `c:unboxed: run <name>: buffer in a polymorphic slot`. An unboxed struct stored in or read from a polymorphic slot is the same refusal when one of its fields holds a buffer, and `c:unboxed: run <name>: unboxed value in a polymorphic slot` when it does not. Putting an `Opt` struct in or matching one out of a polymorphic slot, putting one in a pair, crossing mismatched `Opt` layouts, or using `Opt` with a polymorphic payload is refused in C (while preserving monomorphic `spec`-aliased `Opt` wrappers); `Opt` typedefs validate payloads recursively while emitting only referenced `Opt` structs, deduplicate by C type name while refusing conflicting definitions, encode data names with `Muro.Emit.Name.encode/1`, keep data-naming `Opt` typedefs unguarded, and emit `atom_enum` and `stream_typedef` before `Opt` typedefs (declaring `muro__atom` and `muro__stream` whenever signatures, data fields, or emitted `Opt` payloads reference them). A monomorphic `Buf` or buffer-bearing data field (including through `spec` type aliases) emits its resolved C layout, and stream `spec` aliases unfold to refuse buffer-carrying streams. A boxed struct that holds a buffer still passes the pointer. Non-buffer C headers mark the default `muro__ALLOC` with `muro__ALLOC_DEFAULT` (without declaring `muro__FREE`), so including a non-buffer header before a buffer header in one translation unit still pairs `malloc` with `free`, while a host-defined bump arena `muro__ALLOC` gets a no-op `muro__FREE`. Rust, Rattle, Zig, JavaScript, Go, Python, Lean, V, Haskell, Bend, COBOL, Verilog, Elixir, `mix muro.run`, assembly, and the MBI image (and backend `outline` entry points) refuse a buffer term by name, including through `spec` type aliases and data indices. WGSL prints `Buf is outside the U32 fragment`. `examples/levenshtein_buf.muro` is Wagner-Fischer edit distance on one `Buf U32` row. The pages are [Terms](manual/language.md#buffers) and [C](manual/c.md).

`examples/cshrl/lib/synth.muro` checked with its parameters left open already refused `+` on the abstract parameters `Feature` and `Carrier`. A live field of `PredProg` stores a `Feature`, so that check also refuses `+` on `PredProg` and on data that stores it, including `VersionSpace`. `examples/cshrl/envs/synth_bit.muro` supplies those parameters as data and still checks. The exunit picture in `test/fixtures/emit-examples.digest` records the longer diagnostic, and the recorded C header fixtures and `test/fixtures/emit-examples.digest` are regenerated for 0.29.64.

## 0.29.64

Fixes lookahead span preservation for parameterized `quotient` declarations, upfront grade-pair validation on Form B algebraic quotients, session `case` scrutinee/arm traversal in `Muro.Emit.QuotientRaw`, and contextual `quotient` boundary documentation.

- **Span-safe `quotient_entry?/1` lookahead (`lib/muro/parser.ex`, `test/muro_quotient_sugar_test.exs`).** Wraps `parse_param_binders/1` inside `without_span/1` during `quotient_entry?/1` lookahead so a `def` immediately followed by a parameterized Form A or Form B `quotient` declaration (such as `mod2Step-invol` before `quotient BagH (B : Type) : Type where` in `examples/quotient_algebra.muro`) preserves its `body_span`, keeping LSP local-binder hover and `Muro.Explore` body dependency edge locations intact.
- **Upfront Form B grade-pair validation (`lib/muro/quotient.ex`, `test/muro_quotient_sugar_test.exs`).** Validates Form B header `Type` parameters and non-recursive constructor/equation binders during desugaring, rejecting reusable or bounded-type-grade `Type` parameters and rejecting non-recursive grade-pair binders whose computational or type grade does not cover every generated declaration's use count (such as `(0, ω)`, `(2, ω)`, `(0, 1)`, or `([0, 1], [0, ω])` on a recursive constructor) at the declaration site instead of surfacing grade errors across generated internal helpers, while keeping grade pairs that cover every generated declaration's uses (such as `(ω, ω)`, `([0, ω], [0, ω])`, `([1, ω], [0, ω])` on recursive constructors and equations, and `([0, 1], [0, ω])` on non-recursive constructors) accepted alongside unmarked affine, `-`, and `+` binders.
- **Session `case` traversal in `Muro.Emit.QuotientRaw`, manual docs, pins, and digest (`lib/muro/emit/quotient_raw.ex`, `manual/limits.md`, `manual/grammar.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Walks session `case` scrutinees (`:name`, 1-arg `:run`, multi-arg `:run`, raising on unhandled shapes) and binary arm labels in `Muro.Emit.QuotientRaw.walk_session_proto/3`, aligns `manual/limits.md` and `manual/grammar.md` with contextual `quotient <name> ... :` / `:=` entry boundaries, bumps package pins to `0.29.64` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.64`), and regenerates `test/fixtures/emit-examples.digest`.

## 0.29.63

Adds surface `quotient` declarations (`quotient Q ... := Carrier / Rel` and `quotient Q ... : Type where ...`), desugaring deterministically in Elixir into walled `spec` and `evidence` definitions over `Quot` without extending the kernel `Tm` AST or Trusted Computing Base (`agda/` unchanged, full `make agda-agree` parity).

- **Form A and Form B surface `quotient` desugaring (`lib/muro/quotient.ex`, `lib/muro/parser.ex`, `lib/muro/load.ex`, `lib/muro/ast.ex`, `lib/muro/ast/visibility.ex`, `lib/muro/check.ex`, `lib/muro/emit/quotient_raw.ex`, `lib/muro/emit/f32_refuse.ex`, `lib/muro/emit/js.ex`, `lib/muro/emit/c.ex`, `lib/muro/emit/rust.ex`, `lib/muro/emit/rattle.ex`, `lib/muro/emit/asm.ex`, `lib/muro/emit/csharp_test.ex`, `lib/muro/emit/fsharp_test.ex`, `lib/muro/words.ex`, `lib/muro/doc.ex`).** Adds `"quotient"` as a contextual declaration keyword (via `quotient_entry?/1` lookahead, keeping `quotient` usable as a term, constructor, and session-payload identifier across lines) and `"/"` as a symbolic operator in `Muro.Words`. Form A (`quotient Q (p1 : P1) ... := Carrier / Rel`) expands to `Q : spec ... := Quot Carrier Rel` and self-contained `evidence` definitions `Q-cls`, `Q-eq`, `Q-pathIsProp`, `Q-isSet`, `Q-rec`, `Q-ind`, `Q-indPath`, `Q-map`, and `Q-map2` using only kernel primitives (`Quot`, `qcls`, `qeq`, `qsquash`, `qind`, `hcom`, `I`, `i0`, `i1`, `PathP`), working standalone without `import "std:path.muro"` while remaining definitionally compatible with `std:path.muro`'s `isSet` and `hasPropPaths`. Form B (`quotient Q (p1 : Type) ... : Type where ...`) validates `Type` parameters, rejects wildcard `_` parameters, non-affine recursive `Q` binders, linear (`%1` / grade-1) non-recursive binders, and collisions with internal or raw generated names upfront, performs capture-avoiding sequential telescope renaming across dependent constructors and equations (using `{:def, ...}` references for generated definitions to prevent binder capture, and internal `evidence` raw-constructor wrappers for repeated polymorphic equation variables such as `FinSet`), and generates a raw carrier `data Q-raw`, one-step congruence relation `Q-rel`, and raw-carrier helpers `Q-cls`, `Q-eq`, `Q-ind`, and `Q-indPath` marked `quotient_internal: true` so they stay confined to the defining file while importers use `Q-rec`, `Q-elimPath`, `Q-pathIsProp`, `Q-isSet`, and the lifted point and equation constructors. Enforces cross-file hiding through one central exhaustive AST checker (`Muro.Ast.Visibility`, invoked by `Muro.Ast.book_to_db/2`, `Muro.Check`, and `Muro.Doc.failures_at/1` with per-declaration diagnostic isolation) covering every declaration kind, `match` pattern constructor, session `case` scrutinee atoms, protocol, `repr`, temporal formula, relay, and `doc` clause, raising on any unhandled AST form. Prunes unreachable `quotient_raw: true` data declarations per backend after each backend's own grade erasure and IR elaboration via `Muro.Emit.QuotientRaw` (keeping `lib/muro/prelude.ex` unchanged, leaving Elixir and `Muro.Run.eval` free of premature carrier dropping on `(0, ω)` arguments, respecting Bend's kernel-grade erasure, conservatively retaining carriers referenced by higher-kinded or open cyclic `spec` families, excluding internal `quotient_raw: true` declarations from `Muro.Emit.F32Refuse` carriers, running `Muro.Emit.JS` identifier clash checks after pruning, propagating pruned books through `Muro.Emit.Asm` skip-unsupported mode and Rust/Rattle choreography payload tables, aligning `Rust.glossary/1` and `Rattle.glossary/1` with `F32Refuse.prepare/2`, pruning unused `quotient_raw` carriers in `CSharpTest.glossary/1` and `FSharpTest.glossary/1`, and encoding hyphenated data payload names in `Muro.Emit.C` `Opt` typedefs). Includes `kind` and `name` in `Muro.Load.origin/1` so cross-file and diamond imports preserve all generated quotient declarations while still deduplicating repeated imports, and enforces single-doc uniqueness across inline constructor docs and top-level `doc` clauses in `Muro.Doc`.
- **LSP, Explorer, `muro check --json`, example book, tests, docs, pins, and digest (`lib/muro/lsp/analyze.ex`, `lib/muro/explore.ex`, `lib/muro/check/report.ex`, `examples/quotient_algebra.muro`, `test/muro_quotient_sugar_test.exs`, `manual/grammar.md`, `manual/library.md`, `manual/examples.md`, `manual/limits.md`, `manual/for-agents.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Integrates `quotient` declarations with `Muro.Lsp.Analyze` (top-level symbol outline with exact `extent`-based Form B constructor/equation child ranges, parameter binder resolution, inline constructor `doc` hover preserving user binder names, go-to-definition including Form A `Q-rec`, and cross-file hiding of internal quotient declarations), `Muro.Explore` (omitting `quotient_internal` helper nodes while preserving public quotient dependency edges), and `Muro.Check.Report` (omitting internal `Q-raw` / `Q--*` helpers from `definitions` while keeping user-facing generated definitions and routing any internal refusal to `diagnostics`). Adds `examples/quotient_algebra.muro` demonstrating Form A (`Mod2 := Nat / SameParity`), parameterized Form B (`BagH (B : Type)`), binary-recursive Form B (`CMon` with `CMon-rec` `refl` beta and `addM-zeroR` formally proved via `CMon-elimPath`), and an erased `CMon` reordering witness consumed by `batchSum`, adds `test/muro_quotient_sugar_test.exs` (with guarded `Muro.Agree` checks, cross-file and diamond import and carrier-hiding tests, dependent-binder and hygiene tests, polymorphic `FinSet` tests, `Q-ind` tests, `quotient` identifier compatibility tests, erased `Q-raw` multi-backend emission tests, timeout-guarded cyclic/helper/beta-redex/compound-proof combined stress tests, and LSP/Explorer/Report tests), updates the manual pages, bumps package pins to `0.29.63` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.63`), and regenerates `test/fixtures/emit-examples.digest`.

- **Checker, substitution, and stdlib parse performance (`lib/muro/subst.ex`, `lib/muro/check.ex`, `lib/muro/std.ex`, `lib/muro/load.ex`, `test/muro_std_clifford_test.exs`, `test/muro_check_index_memo_test.exs`, `test/muro_load_cache_test.exs`).** Replaces closure-chained `lift`/`lifts` weakening in `Muro.Subst` with a single depth-indexed traversal (`walk/3` and direct `inst`/`inst2`/`inst_n`/multi-step weakening paths), skips the duplicate `choose_positions/5` pass in `Muro.Check.check_body/3` for unique non-mutual definitions, skips `reused?/1` scans in `Muro.Check.whnf_app/6` for WHNF-inert arguments and removes closure allocations from `var_uses/3`, caches parsed embedded `std:` books once per VM in `Muro.Std.book/1` via `:persistent_term`, removes redundant duplicate `check_file` calls in `test/muro_std_clifford_test.exs` where `Load.file`/`emit_file`/`emit_wgsl` already check the book and record `Muro.Check.axiom_lines/0`, and splits the independent `examples/clifford.muro` backend emit and refusal tests so every Clifford test finishes well under the default timeout even under concurrent CI load.

## 0.29.62

Factors a standalone sequential Core Erlang kernel book (`core-erlang/kernel.muro`) with separate syntax categories, canonical arbitrary-precision signed integers, and canonical value-sequence outcomes disjoint from tuple values, formally proves target fuel monotonicity (`ceval_mono`) and determinism (`ceval_agree`) in Muro with zero axioms and zero holes, and layers the BEAM lowering semantics (`core-erlang/semantics.muro`) and single-mailbox `gen_server` step on top of that shared AST and evaluator (milestone 0 of #673, shared with #548).

- **Sequential Core Erlang kernel and `ceval_mono` (`core-erlang/kernel.muro`).** Factors `core-erlang/kernel.muro` (importing only `std:ord.muro` and `std:word.muro`, with no dependency on `lib/muro/beam/runtime.muro`) into separate inductive syntax categories for canonical arbitrary-precision integers (`CInt`: `ci_pos` and `ci_neg1`, with no negative zero inhabitant and `NatPrim`-accelerated closed arithmetic), patterns (`CPat`, `CPats`, `CPatKVs`), expressions (`CExpr`, `CExprs`, `CMapOp`, `CMapExprs`), clauses (`CClause`, `CClauses`), functions (`CFun`, `CFuns`), and modules (`CMod`), error-free basic runtime values (`CVal`, `CEnv`), canonical value sequences (`CVals`, `CValsOpt`, `CMultiVals`: `cmv_zero` for `<>` and `cmv_two` for `<v_1, v_2, ...>`), explicit outcomes (`COut`: `co_val`, `co_vals`, `co_err`, `co_fuel`, keeping degree-1 values `co_val v` and tuple values `co_val (cv_tuple xs)` disjoint from 0-value and multi-value sequences `co_vals mv`), core `:erlang` (including `erlang:is_map_key/2` and `badarg` on non-integer `erlang:abs/1`) and `:maps` BIFs, and an extension hook `ExtBif`. Formally proves canonical integer laws and non-negative `Nat` homomorphisms (`ci_opp_invol`, `ci_cmp_refl`, `ci_eq_refl`, `ci_eq_sound`, `ci_add_comm`, `ci_add_pos_hom`, `ci_mul_pos_hom`, `ci_div_pos_hom`, `ci_rem_pos_hom`, `ci_cmp_pos_hom`, `ci_sub_pos_ge_hom`, `ci_div_zero`, `ci_rem_zero`), uniform `Le`-form target fuel monotonicity across all seven mutual evaluator functions and module calls (`ceval_mono`, `ceval_exprs_mono`, `ceval_map_entries_mono`, `try_clauses_mono`, `pmatch_mono`, `pmatch_pats_mono`, `pmatch_kvs_mono`, `ceval_call_mono`), stacked corollaries with explicit implication lemmas (`mono_implies_val`, `mono_implies_vals`, `mono_implies_err`, `mono_implies_fuel_down`, `mono_implies_agree`, `ceval_mono_val`, `ceval_mono_vals`, `ceval_mono_err`, `ceval_fuel_down`, `ceval_agree`, `ceval_agree_val`, `ceval_agree_vals`, `ceval_no_spurious_err`, `ceval_no_spurious_vals_err`, `ceval_no_spurious_val_vals`, `ceval_call_agree`), and canonical value-sequence bijection and `let` arity laws (`cvals_out_roundtrip`, `out_cvals_roundtrip`, `roundtrip_implies_out_of_cvals_inj`, `out_of_cvals_inj`, `cvals_multi_nonunary`, `co_val_ne_vals`, `val_ne_vals_implies_tuple_ne_values`, `tuple_ne_values`, `ceval_letn_1_eq_let`, `ceval_letn_0_empty`, `ceval_letn_0_tuple_err`, `ceval_letn_2plus_tuple_err`), plus closed `2^200` arithmetic, BIF, value-sequence, and mutual-recursion checks.
- **Layered BEAM lowering semantics (`core-erlang/semantics.muro`, `core-erlang/fragment.muro`, `lib/muro/beam/runtime.muro`, `lib/muro/beam/lower.ex`).** Layers `core-erlang/semantics.muro` directly on top of `core-erlang/kernel.muro`'s syntax categories and `ceval` via `beam_ext_bif : ExtBif` (handling `Elixir.Map` and `lists:append/2` via `cval_list_append` natively at arbitrary precision and bridging the remaining `:lists` and `Elixir.Enum` BIFs totally to `lib/muro/beam/runtime.muro`'s arbitrary-precision `BInt` via `cint_to_bint`, `bint_to_cint`, `bint_cint_roundtrip`, and `cval_to_bval`), imports `std:ord.muro` and `std:word.muro` from `lib/muro/beam/runtime.muro` while `Muro.Beam.Lower` inlines the pinned `Nat` prelude into standalone `--print-muro` output, preserves `lower_agrees` and all existing `#548` closed checks, and formally proves `sem_eval_mono`, `sem_eval_mono_val`, `sem_eval_mono_vals`, `sem_eval_mono_err`, `sem_eval_fuel_down`, `sem_eval_agree`, `gs_init_mono`, and `gs_step_mono`.
- **Differential and regression tests, docs, pins, and digest (`test/muro_core_erlang_test.exs`, `manual/core-erlang.md`, `manual/beam.md`, `manual/for-agents.md`, `llms.txt`, `mix.exs`, `README.md`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds standalone kernel verification and live OTP `:from_core` differential and regression tests across `2^200` integers, signed 64-bit boundaries, zero-division guard traps, pattern aliases, maps, `erlang:is_map_key/2` vs `erlang:is_key/2`, `erlang:abs/1` `badarg`, `lists:append/2`, `ce_values`/`ce_letn` arities `0`, `1`, and `>= 2` and tuple/value-sequence separation, mutual recursion, and fuel sweeps in `test/muro_core_erlang_test.exs`, updates `manual/core-erlang.md`, bumps package pins to `0.29.62` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.62`), and regenerates `test/fixtures/emit-examples.digest`.

## 0.29.61

Adds arbitrary-precision integer lowering (`BInt` over pinned `Nat` primitives), unbounded client turns (`{:repeat, steps}` and `{:loop, steps}`), and sound client symmetry and partial-order state-space reduction (`--reduction auto|symmetry|por|none`) to `muro lower --from beam` (#551, #553).

- **Arbitrary-precision BEAM integers (`lib/muro/beam/runtime.muro`, `lib/muro/beam/lower.ex`, `lib/muro/beam/reader.ex`, `lib/muro/beam/spec.ex`, `lib/muro/beam/world.ex`, `core-erlang/fragment.muro`, `core-erlang/semantics.muro`, `manual/core-erlang.md`, `test/muro_beam_bigint_test.exs`).** Replaces signed 64-bit `I64` BEAM integer lowering with canonical sign-magnitude arbitrary-precision `BInt` (`bi_pos` / `bi_neg` over Muro `Nat`), embedding the pinned `Nat` primitive definitions (`pred`, `plus`, `minus`, `compare`, `times`, `quot`, `rem`) matching `Muro.Emit.NatPrim` (whose equivalence to Peano `Nat` is formally proved in `agda/Muro/NatPrim.agda`) so `Muro.Check` evaluates closed arithmetic and comparisons directly in BEAM arbitrary-precision integer arithmetic without unary Peano expansion on the hot path. Covers literals, guards, arithmetic, comparisons, patterns, maps, lists, `Enum`, returned values, and Elixir term decoding; truncating `div` and `rem` by zero keep BEAM-compatible `b_err "badarith"` (and evaluate to `false` inside guards). Updates the Muro `core-erlang/` model and `manual/core-erlang.md` to `BInt` while keeping `lower_agrees` checked with zero axioms and zero holes. Adds differential tests against live Erlang and Elixir across signs, signed 64-bit boundaries, values far beyond them (`2^200`), and mixed operations. Measured on Elixir 1.20.4 / OTP 29 (`schedulers=2`, median of 5 runs after 1 warmup, `--reduction none`, identical state and transition counts): unreduced exploration on existing fixtures is 32% to 47% faster (`stock_ok` 2.02 ms -> 1.12 ms, `counter_ok` 13.79 ms -> 8.62 ms, `counter_bug` 7.72 ms -> 4.07 ms, `record_stock` 28.32 ms -> 16.35 ms, `pure_ops_2c` 784.14 ms -> 428.47 ms, `inventory_picker` 20.20 ms -> 13.73 ms; `stock_bug` 1.76 ms -> 1.85 ms), and `pure_ops` `sum` of 10 `2^200`-scaled integers runs at 3.281 ms/call versus 3.490 ms/call on small integers.
- **Unbounded client turns and sound state-space reduction (`lib/muro/beam/reduction.ex`, `lib/muro/beam/spec.ex`, `lib/muro/beam/explorer.ex`, `lib/muro/beam/world.ex`, `lib/muro/cli/lower.ex`, `lib/mix/tasks/muro.lower.ex`, `test/muro_beam_unbounded_reduction_test.exs`).** Adds `{:repeat, steps}` (0-or-more iterations, client may stop between turns) and `{:loop, steps}` (non-stopping repetition) to BEAM client specs while preserving finite scripts unchanged. Explores the reachable state graph until closed using the visited-state cache, checking `invariant`, `expect`/`expect_exit`, callback errors, and deadlocks on every reachable state and `ensures` on every complete run whenever clients can stop; hitting `--max-states` or `--fuel` (including for unbounded growing states) exits 1 and is never acceptance. Adds client symmetry reduction across structurally identical clients plus sound partial-order reduction (immediate server dispatch for non-upgrade pure single-server `Explorer` and BFS cycle-proviso `:loop` unfold), selectable via `--reduction auto|symmetry|por|none` (default `auto`). Automatically falls back to full unreduced client handling whenever client identity is observable (`From` PIDs, monitors on `From`, `:exit_signal`, or opaque PID/ref literals in specs) and keeps BFS queue entries concrete so every counterexample trace is concrete and replayable against unreduced OTP semantics. On 4 identical clients (`stock_ok`, `init: 4`, 2 `:reserve` calls each), `--reduction auto` cuts the search from 1,689 states / 3,216 transitions (6.26 ms) to 35 states / 40 transitions (3.02 ms). Both `Explorer` and `World` remain finite model checking in Elixir rather than formal proofs.
- **Docs, tests, pins, and digest (`manual/beam.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Documents arbitrary-precision integers, unbounded turns and acceptance semantics, state-space reduction and soundness fallback, measured costs, and remaining limits in `manual/beam.md`, bumps package pins to `0.29.61` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.61`), and regenerates `test/fixtures/emit-examples.digest`.

## 0.29.60

Adds a formally proved `Cl(3,0)` Clifford algebra book in the standard library (`lib/muro/std/clifford.muro`, registered as `std:clifford.muro`), runnable quotient-tower and WGSL GPU kernel examples (`examples/clifford.muro`, `examples/clifford_wgsl.muro`), documentation (`manual/library.md`, `manual/language.md`, `manual/examples.md`), and end-to-end tests (`test/muro_std_clifford_test.exs`, `test/muro_std_test.exs`), with zero axioms, zero holes, and zero kernel `Tm` changes.

- **Formally proved `Cl(3,0)` standard library book (`lib/muro/std/clifford.muro`, `lib/muro/std.ex`).** Builds `Cl(3,0)` over self-contained first-order exact signed rationals `Rat` (`rat +p +n +d` representing `(p - n) / (suc d)`) and 3D vectors `Vec3` with Euclidean quadratic form `vecQuadForm v = x^2 + y^2 + z^2`. Defines the algebra specification `Cl3 := Quot ClExpr ClRel` as a walled set-quotient using Muro's existing `Quot`/`qcls`/`qeq`/`qsquash`/`qind` machinery from `std:path.muro` (note: current Muro does not have primitive user-declared general higher inductive types, so `Cl3` is a walled set-quotient over expression syntax rather than a primitive HIT), with point constructors `clIota`, `clScal`, `clAdd`, `clMul`, cubical path constructors for all algebra laws and `clSq : ∀ v → clMul (clIota v) (clIota v) ≡ clScal (vecQuadForm v)`, set truncation `cl3IsSet`, dependent induction `cl3Ind`, eliminator `cl3Rec` with computation rules, and the stacked universal property `Cl3UniversalSpec` / `cl3Universal` including pointwise and funext uniqueness (`cl3Rec-unique`, `cl3Rec-unique-funext`). Implements concrete 8-blade multivectors `MV` (`b0` through `b7`, geometric product `mvMul` using `bladeXor` and `bladeNeg` swap-count parity) and quotiented blades `MVQ := Quot MV MVRel`, formally proves all 64 basis products, full associativity, distributivity, unit/scalar laws, and `mv-sq` / `mvqSq`, constructs both maps `clToBlade : Cl3 → MVQ` (via `cl3Rec`) and `bladeToCl : MVQ → Cl3` (sending each basis blade to the ordered generator product), formally proves both two-sided inverses (`clToBlade-bladeToCl`, `bladeToCl-clToBlade`), stacked equivalence `Cl3EquivSpec` / `cl3Equiv`, predicate and equality transport theorems (`transportPredCl3ToMVQ`, `transportPredMVQToCl3`, `transportEqCl3ToMVQ`, `transportEqMVQToCl3`), and quotient-tower agreement with concrete `run` operations (`cl3RunAddAgree`, `cl3RunMulAgree`, `cl3RunScaleAgree`, `cl3RunIterMulAgree`). Formally proves sanity lemmas on both `Cl3` and `MVQ`: grade involution (`clGradeInv`, `Cl3GradeInvSpec`, `mvqGradeInv-invol/add/mul`), reversion (`clRev`, `Cl3RevSpec`, `mvqRev-invol/add/mul`), anticommutation (`clPolarization`, `clBasis-anticomm`, `mvqBasis-anticomm`), and vector norm (`clVec-sq-norm`, `clVec-rev-mul-norm`, `mvVecNormSq-eq-quadForm`, `mvVecNormSq-nonneg`, `mvVecNormSq-zero-to-vecZero`, `Cl3VecNormSpec`). Checks at default fuel with zero axioms and zero holes; all `spec` and `evidence` definitions erase cleanly before emit, and the `run` layer emits cleanly across Elixir, C, Rust, Zig, Go, JS, Python, Lean, Haskell, V, Bend, COBOL, Rattle, Assembly, and all test backends.
- **Examples, WGSL compute kernels, docs, tests, pins, and digest (`examples/clifford.muro`, `examples/clifford_wgsl.muro`, `manual/library.md`, `manual/language.md`, `manual/examples.md`, `test/muro_std_clifford_test.exs`, `test/muro_std_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds `examples/clifford.muro` (demonstrating the quotient-tower boundary `certifiedCl3Mul` with erased `Cl3` proof across the wall and kernel-checked `refl` equations) and `examples/clifford_wgsl.muro` (emitting 8 `F32`/`U32` WGSL compute kernels `bladeXorTable`, `bladeNegTable`, `cl3MulF32`, `cl3GradeInvF32`, `cl3RevF32`, `cl3AddF32`, `cl3ScaleF32`, and `cl3MulU32`, with formal `refl` proofs linking the GPU `U32` bitmask formulas and 8-lane product to `std:clifford.muro` on all 64 basis pairs). Documents `std:clifford.muro` and both examples, adds unit, multi-backend emit, WGSL scaffold, and wall-refusal tests, updates Bend refusal and IR-diff entries, bumps package pins to `0.29.60` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.60`), and regenerates `test/fixtures/emit-examples.digest`.

## 0.29.59

Extends `mix muro.synth --on numeric` with GPU-batched multi-period CEGIS/CEGAR search exclusively through Muro-emitted WGSL compute shaders (`lib/muro/synth/numeric/gpu_eval.ex`, `lib/muro/synth/numeric/gpu_eval_kernels.muro`, `lib/muro/synth/numeric/cegis.ex`, `lib/muro/synth/numeric/cegar.ex`, `lib/muro/cli/synth.ex`) with bit-exact Elixir CPU fallback, synthesizing an unseeded period-30 Swimmer traveling-wave gait (`examples/rl_swimmer_synth_policy.muro`) that preserves formally proved infinite-horizon safety over `init-box` while raising the formally certified forward speed floor from `+0.1060 m/s` (`65753/1`) to `+0.1660 m/s` (`65876/1`, net of control cost, conservatively bounding physical `vx` via `vx-offset-ge-reward`), and refines `BookGradedFaithful` off-tube abstraction inside `safe-box` from 1 coarse tier to 5 contracting concrete shells (36 abstract states, 7 quotient tiers) with genuine multi-step Bellman value iteration and zero-axiom [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) coinductive homomorphism and abstract optimality proofs.

- **GPU-batched multi-period CEGIS/CEGAR search via Muro-emitted WGSL (`lib/muro/synth/numeric/gpu_eval.ex`, `lib/muro/synth/numeric/gpu_eval_kernels.muro`, `lib/muro/synth/numeric/cegis.ex`, `lib/muro/synth/numeric/cegar.ex`, `lib/muro/cli/synth.ex`, `examples/rl_swimmer_synth_policy.muro`).** Extends `Muro.Synth.Numeric.Cegis` to sweep periodic oscillator gaits across periods `4..32` in two-pass phase-canonical and phase-rotation rounds (forwarding `:max_period` and `:gpu` hooks from `Muro.CLI.Synth`). Adds `Muro.Synth.Numeric.GpuEval` and the checked Muro kernel book `lib/muro/synth/numeric/gpu_eval_kernels.muro` (zero axioms, zero holes) to evaluate candidate rollouts in parallel GPU batches exclusively through Muro-emitted WGSL shaders via `Muro.Emit.Wgsl.write/3` (extracting the 14 environment `U32` SoA physics/reward shaders generically from `BatchState` / `batchStep` / `batchStepReward` alongside 8 checked rollout control, safe-box bounds-checking, and widened 64-bit reward-accumulation shaders, with zero hand-written WGSL, file-locked atomic runner publication, cold-cache pre-probe skip, and bit-exact Elixir CPU fallback). Improves `Muro.Synth.Numeric.Cegar` with cycle-preserved dimension refinement and faster forward-tube KD-tree construction. Without seeding any gait, `mix muro.synth examples/rl_swimmer_numeric.muro --on numeric --out examples/rl_swimmer_synth_policy.muro` discovers a 30-step periodic traveling-wave gait (`axis0`: `if ((phi + 12) mod 30) < 15 then tNeg else tPos`; `axis1`: `if ((phi + 6) mod 30) < 15 then tNeg else tPos`), raising steady-state net reward rate from `+251.0` to `+382.53` Q11/step (`+0.1226` to `+0.1868 m/s` net of control cost; raw physical `vx` rises from `+253.0` to `+384.53` Q11/step, i.e., `+0.1235` to `+0.1878 m/s`), certified across 293 reachable safe leaves (210 refinements) with net speed floor `65876/1` (`+340` Q11/step = `+0.1660 m/s`), `cert-phi-max = 29436`, strictly positive net return after 3 periods (90 steps), and 1000-step formally proved lower bound `65846564` (net `+310564` Q11; 4,096-lane 1,000-step Vulkan rollout runs bit-exact in 275 ms at 14.9M environment-steps/sec with 4096/4096 safe lanes and `+7.379 m` to `+7.442 m` world-x displacement).
- **Refined 5-shell walled-quotient [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) abstraction (`lib/muro/synth/numeric/book_graded_faithful.ex`, `examples/rl_swimmer_synth_policy.muro`).** Refines the 3-tier off-tube abstraction inside `safe-box` by partitioning off-tube states into a nested chain of 5 concrete contracting shells `safe-shell-0..4` derived automatically by iterating concrete `step-box` under `(mkAct tZero tZero)`, giving a 36-state, 7-tier walled set-quotient abstraction (`QState := Quot AbsState AbsEquiv`, `QNat := Quot Nat NatEq` via `Quot`, `qcls`, `qeq`, `qrec`, `quotIndPath`, `quotIndPath2` from `std:path.muro`) with strictly ordered concrete shell lower bounds (`65229 > 63207 > 53193 > 50204 > 45528`), `c-core-coast-ub-lt-cert` (`65843 < 65876`), concrete transition soundness `abs-move-sound` across all `36 x 9 = 324` pairs via `classify-box` / `c-classify-box-sound`, `abs-shell-all-actions-safe` formally proving all 9 actions stay inside `safe-box` on `absSafe-0..3`, `abs-shell-recovery-witness` witnessing multi-step inward coasting recovery (`absSafe-4 -> absSafe-3 -> absSafe-2`), `safe-corner-exit-witness` on `safe-box`, `abs-shell-reward-sound-0..4` and `abs-shell-action-reward-lo/hi-0..4`, genuine multi-step Bellman value iteration (`qTierSolve`, `absSolve`, `tierIter`, `c-qSolve-gate`, `c-qBestMove-gate`), `abs-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-cshrl-optimal`, `abs-policy-dominates-all-policies`, and strict concrete 1000-step horizon return dominance over all 9 constant actions from `init-box` (`concrete-const-return-ub`, `concrete-init-beats-all-const-actions`). Validated with `mix muro.mutate --evidence`: `cert-rate-num` (`65876 -> 0`) breaks 7 direct theorems (`c-tier-safe-le-tube`, `c-core-coast-ub-lt-cert`, `const-cap-lt-cert`, plus 4 scalar checks) and 28 quotient Bellman, homomorphism, optimality, and constant-action dominance theorems transitively; `policy-at` (4/4 killed), `step` (1/1 killed), `absPolicy` (74/74 non-absorbing mutants killed; 5 surviving solely on the absorbing `qtOut` arm, 21 equivalent on unused state coordinates), `classify-box` (100/100 killed), `absShellReward-0` (4/4 killed), `absShellReward-4` (4/4 killed), `absReward` (100/100 sampled killed), `reward-box-lo` (7/7 valid killed), and `reward-box-hi` (7/7 valid killed) all break the dependent safety, quotient, and optimality theorems. Optimality holds on the 36-state abstraction; global concrete optimality over arbitrary longer-period (> 32), non-periodic, or state-dependent concrete policies and continuous-time float64 MuJoCo dynamics is explicitly not claimed.
- **Tests, docs, pins, and digest (`test/muro_synth_numeric_test.exs`, `test/muro_synth_swimmer_gpu_test.exs`, `test/support/gpu_eval_fixture.ex`, `manual/synth.md`, `manual/examples.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Updates Swimmer synthesis, GPU rollout, tamper-refusal, non-`:gpu` `GpuEval` cold-cache/DAG/locking/`naga` tests, and `:gpu` live `GpuEval` bit-exact parity tests (Swimmer, generic 2D wide-reward > `2^32` book, and end-to-end GPU-batched Swimmer synthesis), splits Swimmer regeneration, WGSL/Elixir emission, and tamper tests so every test stays within timeout on a cold cache under CPU-only CI, updates `manual/synth.md` and `manual/examples.md`, bumps package pins to `0.29.59` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.59`), and regenerates `test/fixtures/emit-examples.digest`.

## 0.29.58

Extends `examples/dijkstra.muro` with first-order predecessor tracking and single-pass route reconstruction (`dijkstraRoutes`, `routeDistOf`, `routePredOf`, `routeOf`, `shortestRoute`, `routeResultDist`, `routeResultPath`, `routeEntryNode`, `routeEntryDist`, `routeEntryPred`, and `RouteResult` = `noRoute | routeFound dist edges`) while preserving all existing public runs and theorems, adds zero-axiom, zero-hole formal proofs that returned routes are valid shortest paths matching `shortestDist` and `dijkstra-optimal`, and adds a reproducible 9th DIMACS Implementation Challenge road-network benchmark (`scripts/dijkstra_bench.py`, `scripts/dijkstra_bench/`) comparing Muro-emitted Rust and C against hand-written binary-heap Dijkstra baselines.

- **Predecessor tracking, route reconstruction, and formally proved optimality (`examples/dijkstra.muro`).** Adds `PredEdge`, `QueueNode`, `RouteEntry`, `RouteStepRes`, and `RouteResult` alongside `dijkstraRoutes`, `routeOf`, and `shortestRoute`. Formally proves distance agreement via the structural homomorphism `dijkstraRoutes-strip` / `dijkstraRoutes-dist-eq`, the reverse-settlement predecessor invariant `dijkstraRoutes-pred-inv`, the stacked specification `ShortestRouteSpec` / `shortestRoute-spec` (stacking `IsPath`, `pathWeight route = d`, `routeDistOf = just d`, `shortestDist = just d`, `just (pathWeight route) = shortestDist`, `RouteOptimal` combined with `dijkstra-optimal-le`, `Le d (pathWeight p)`, and `HasPath` on `routeFound`, plus `routeDistOf = nothing`, `shortestDist = nothing`, and `NoPathBetween` on `noRoute`), projection theorems (`shortestRoute-valid-path`, `shortestRoute-weight-eq`, `shortestRoute-dist-eq`, `shortestRoute-weight-eq-computed`, `shortestRoute-optimal`, `shortestRoute-unreachable`, `shortestRoute-reachable-found`, `shortestRoute-resultDist-eq`, `shortestRoute-src`), explicit stacked-property implication lemmas (`route-weight-dist-implies-computed`, `route-valid-weight-implies-hasPath`, `route-dist-opt-implies-route-optimal`, `route-computed-dist-implies-optimal`, `route-optimal-and-valid-imply-computed-dist`, `route-unreach-dist-implies-no-path`, `route-no-path-implies-unreach-dist`), and closed computational route equations (`sample-route-0` through `sample-route-4`, `sample-route-5-unreach`, `emptyGraph-route-src`, `emptyGraph-route-other`).
- **Reproducible DIMACS road-network benchmark (`scripts/dijkstra_bench.py`, `scripts/dijkstra_bench/bench_rust.rs`, `scripts/dijkstra_bench/bench_c.c`, `scripts/dijkstra_bench/bench_alloc.h`, `manual/examples.md`).** Emits `examples/dijkstra.muro` unmodified to Rust and C, compiles with explicit `-O3` flags (and a 1024 MiB bounded resettable C bump arena via `muro__ALLOC`), downloads and verifies SHA-256 checksums of 9th DIMACS Challenge `USA-road-d.NY` (264,346 nodes, 733,846 arcs) and `USA-road-d.CAL` (1,890,815 nodes, 4,657,742 arcs) outside the repository, separates parsing and Muro `List Edge` conversion from algorithm time, and reports measured results on Apple M4 Pro / macOS 15.7.4: hand-written CSR binary-heap baselines match 200/200 pairs per full graph (13.03 ms / 13.87 ms Rust and 16.00 ms / 16.11 ms C on `NY`; 106.44 ms / 111.40 ms Rust and 124.65 ms / 124.79 ms C on `CAL`), while unmodified list-based Muro-emitted Rust and C overflow the default 8 MiB stack on the full graphs (`SIGABRT` / `SIGSEGV`) and match 500/500 pairs and 500/500 verified routes across clearly labeled `USA-road-d.NY` BFS-induced subgraphs (`N = 100` to `2000`), exhibiting quadratic `O(|V| * |E|)` scaling without flat indexed buffers (69.8 ms C / 647.0 ms Rust `dijkstra` and 70.2 ms C / 570.6 ms Rust `dijkstraRoutes` at `N = 2000` vs 0.0265 ms to 0.0315 ms for the CSR baselines).
- **Tests, docs, pins, and digest (`test/muro_dijkstra_test.exs`, `manual/examples.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Extends `test/muro_dijkstra_test.exs` with route tests covering ties, unreachable targets, zero-weight edges and cycles, self-loops, parallel edges, trivial `src == target`, downstream route-theorem consumption, refusal cases, and live compilation and execution of emitted Rust and C route drivers; updates [Examples](manual/examples.md#dijkstramuro); bumps package pins to `0.29.58` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.58`); and regenerates `test/fixtures/emit-examples.digest`.

## 0.29.57

Adds computable Cauchy reals and walled dyadic/real set-quotients (`std:real-comp.muro`), classical Dedekind/Cauchy-complete reals with an erased bridge (`std:real-class.muro`), the hybrid computable/classical real example (`examples/real_hybrid.muro`), and the `--safe --without-K` Agda mirror (`agda/Muro/RealBridge.agda`), with zero kernel `Tm` changes and zero changes to existing `F32`-projection and rational-enclosure real books (`examples/real_proj.muro`, `examples/real_proj_nx.muro`, `examples/exact_reals.muro`, `examples/ramanujan.muro`).

- **Computable Cauchy reals and walled `QDyad` / `QReal` quotients (`lib/muro/std/real-comp.muro`, `lib/muro/std.ex`).** Adds `std:real-comp.muro` (importing `le.muro` and `path.muro`, zero axioms, accepted directly by `make agda-agree` via compiled `Muro.Check.checkSig`): signed integers `Int` (`mkInt pos neg`), signed dyadics `Dyadic` (`dyadic num exp`, denoting `(pos - neg) / 2^exp`), first-order `run` arithmetic (`dNeg`, `dAbs`, `dAdd`, `dSub`, `dMul`, `dAbsDiff`), constructive triangle inequalities (`dAbsDiff-tri`, `dAbsDiff-add`), discrete Archimedean squeeze (`leDyad-from-slack`), and the walled set-quotient `QDyad := Quot Dyadic EqDyad` with zero-axiom cubical `PathP` commutative-ring theorems (`qdNeg-invol`, `qdAdd-comm`, `qdAdd-assoc`, `qdAdd-zero-l`, `qdAdd-neg-l`, `qdMul-comm`, `qdMul-one-l`). Defines computable `Real` (`mk seq mod` with reusable function fields), `ofDyadic`, `zeroR`, `oneR`, `regReal`, `neg`, `add`, `sub`, `doubleReal`, `boundExp`, `mul` (storing a modulus from `boundExp`; `mul-cauchy` is not proved), `Near` (`lt`, `gt`, `close`), `compare`, `Cauchy`, `EqReal` (`eqReal-refl`, `eqReal-sym`, and `eqReal-trans` on Cauchy reals), `Nonneg`, total `sqrt` taking an erased constructive `Nonneg` witness and storing a modulus computed from the input modulus (`sqrt-cauchy` is not proved), and the walled set-quotient `QReal := Quot Real EqReal` (`qrOfDyadic`, `qrFromQDyad`, `qrNeg`, `qrAdd`, `qrReg-eq`, `qrNeg-invol`, `qrAdd-comm`, `qrAdd-neg-l`, `qrAdd-agree`, `qrAdd-cong-cls`).
- **Classical reals, irrational-power theorem, erased bridge, hybrid example, and safe Agda mirror (`lib/muro/std/real-class.muro`, `examples/real_hybrid.muro`, `agda/Muro/RealBridge.agda`, `agda/Muro.agda`, `Makefile`).** Adds `std:real-class.muro` (importing `classical.muro` and `real-comp.muro`), declaring `evidence` axioms for `CReal`, ordered-field operations and laws, elimination-form least-upper-bound completeness (`lub`, `lub_upper`, `lub_least`), `cpow` (`cpow_two`, `cpow_mul`), `RatProp` (`rat_to`, `rat_from`), and the one-way erased bridge (`embed`, `embed_ofDyadic_zero`, `embed_ofDyadic_one`, `Cauchy`-guarded `add-agree` and `mul-agree`, `neg-agree`, `embed_eqReal`, `cRealHasPropPaths`). Defines `csqrt2` via `lub` and proves `sqrt2_bnd`, `csqrt2_nonneg`, `csqrt2_sq` (`cmul csqrt2 csqrt2 = ctwo`), `cint_sq_abs`, and `cnat_times_two_sq` directly from the ordered-field and `lub` axioms, proves `no_sqrt2_nat` constructively by 2-adic parity descent on `Nat` to derive `csqrt2_irrational` without postulating `sqrt(2)`'s square or irrationality, proves `irrational_power` via `LEM`, derives `cRealIsSet`, `sub-agree`, and `double-agree`, and lifts `embed` across `QReal` (`embedQReal`, `embedQReal-beta`, `embedQReal-neg`). Adds `examples/real_hybrid.muro` combining `sqrt` of `2`, `compare` bracketing `(5/4, 3/2)` as `(lt, gt)`, and `verifiedSumSample` (taking an erased constructive `QReal` path witness across the wall) with erased classical agreement theorems and `classical-irrational-power`, and adds `agda/Muro/RealBridge.agda` on `make agda-safe` (`--safe --without-K`, zero postulates, parameterized over `ClassicalReals` and `LEM`, with `csqrt2-sq` and `csqrt2-irrat` as fields rather than a recheck of the Muro proofs, and with no `mul`, `sqrt`, `compare`, or quotients).
- **Tests, docs, quotient-tower polish, pins, and digest (`test/muro_reals_test.exs`, `test/muro_path_test.exs`, `test/muro_std_test.exs`, `test/muro_ir_diff_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_agda_plan_test.exs`, `agda/Muro/Tower/Quot.agda`, `examples/path_quot_tower.muro`, `manual/reals.md`, `manual/library.md`, `manual/language.md`, `manual/limits.md`, `manual/examples.md`, `manual/index.md`, `manual/manifest.yml`, `manual/for-agents.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds wall-refusal (including direct `lub`), non-constant varying Cauchy runtime arithmetic/`sqrt`/`compare`, `QDyad`/`QReal` quotient, hybrid-example multi-backend emit and first-order refusal, non-interference, and Agda-agreement tests in `test/muro_reals_test.exs`, removes the unused private `liftQuotPathWeak` helper in `agda/Muro/Tower/Quot.agda`, adds `quotActionMap` / `quotIterComm` witnesses in `examples/path_quot_tower.muro` and erasure checks in `test/muro_path_test.exs`, adds `path_quot_tower.muro` to `manual/examples.md`, updates the 15-book `std:` lists and manual pages, bumps package pins to `0.29.57` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.57`), and regenerates `emit-examples.digest`.

## 0.29.56

Follow-up fixes for PR #661: restores `Muro.IR.Check` reuse-capture soundness on applied parameterized datatypes and `Atom` (correcting the `0.29.55` changelog claim that `Muro.IR.Check` matched `Muro.Check.is_data/3` on applied parameterized datatypes), enforces `max_tree_depth` across `HopperCegis` mutation, fixes `HopperCegis` pruning to preserve `mean_steps`, `mean_return_q40`, and signed 1% return tolerances on `verify_starts`, hardens `HopperRunner` against empty `starts` and concurrent first-compile races, aligns `examples/rl_hopper_synth_policy.muro` with `HopperCegis.render_policy_book/5` while preserving the synthesized policy and all 12 formally proved `evidence` definitions, and speeds up and shards `test/muro_emit_examples_test.exs`.

- **`Muro.IR.Check` reuse-capture soundness (`lib/muro/ir/check.ex`, `test/muro_ir_check_test.exs`).** Separates constructor field layout agreement (`type_lay/3`) from `Data` capture checking (`ast_is_data?/4` and `data_lay?/2`), correcting the `0.29.55` regression where applied parameterized datatypes dropped their type arguments and were unconditionally treated as `Data` in `:reuse` (`+`) fields. Now mirrors `Muro.Check.is_data/3`: an applied parameterized datatype is `Data` only when all `length(d.params)` parameter arguments are `Data`, rejecting linear and affine captures in `+` fields and `{:data, name, args}` reuse positions for non-`Data` arguments such as `Box (Nat -> Nat)`, `Vec (Nat -> Nat) n`, `Opt (Box (Nat -> Nat))`, and polymorphic `Box A`, while keeping valid `Data` arguments (`Box Nat`, `Box (Box Nat)`, `Vec Nat n`, `Vec F32 n`) accepted and preserving layout agreement. Also excludes `Atom` from `Data` in reuse-capture checking (`ast_is_data?/4` and `data_lay?/2`) while keeping `{:data, "Atom"}` layout agreement intact.
- **`HopperCegis` depth bounds and pruning (`lib/muro/synth/numeric/hopper_cegis.ex`, `test/muro_rl_hopper_test.exs`).** Threads current tree depth through `rand_mutate_axis/7` and `mutate_axis/8` so leaf splits require `cur_depth < state.max_tree_depth` and depth-2 deadbands require `cur_depth + 2 <= state.max_tree_depth`, enforcing `max_depth: 1` and default `max_depth: 2` across all mutation paths. Fixes `do_prune/5` to evaluate simplifications on `state.verify_starts` (matching winner selection), enforce non-decreasing `min_steps` and `mean_steps`, apply sign-safe 1% return floors (`ret - div(abs(ret), 100)`) to both `min_return_q40` and `mean_return_q40` against both the original and current policies, and break ties on `policy_size`, survival, and return.
- **`HopperRunner` empty starts and atomic first compile (`lib/muro/synth/numeric/hopper_runner.ex`, `test/muro_rl_hopper_test.exs`).** Returns `{:error, "eval_batch requires at least one start state"}` when `eval_batch/4` receives `[]` (avoiding division-by-zero in the Rust worker, which also asserts `n_starts > 0`) and compiles `muro_env.rs` and `driver.rs` inside a per-build unique temporary subdirectory under the cache directory before atomically renaming the compiled binary into place and cleaning up the temporary directory.
- **Policy book and renderer alignment (`examples/rl_hopper_synth_policy.muro`, `manual/examples.md`, `test/muro_rl_hopper_test.exs`).** Aligns `examples/rl_hopper_synth_policy.muro` byte-for-byte with `HopperCegis.render_policy_book/5` (`synthAxis0Prog`, `synthAxis1Prog`, `synthAxis2Prog`, `closedLoop-eq-step`, `stepWitnessState`, `witness-step1-summary-eq`) while preserving the exact existing synthesized 7-weight 3-axis policy and all 12 formally proved `evidence` definitions (zero axioms, zero holes at default fuel; `mix muro.mutate examples/rl_hopper_synth_policy.muro --only synthAxis0Prog --only synthAxis1Prog --only synthAxis2Prog` kills 9/9 mutants with 0 survivors) and adding a byte-equality test against `HopperCegis.render_policy_book/5`.
- **Emit examples speed, pins, and digest (`test/emit_examples.exs`, `test/muro_emit_examples_test.exs`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Avoids duplicate `Muro.Load.file` loading for closed books in `test/emit_examples.exs`, schedules largest import trees first, and partitions `test/muro_emit_examples_test.exs` into 4 deterministic shards with an exhaustive digest path-list check (preserving full coverage and the 180 s per-test timeout), bumps package pins to `0.29.56` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.56`), and regenerates `test/fixtures/emit-examples.digest`.

## 0.29.55

Adds a MuJoCo-faithful Gymnasium `Hopper-v5` (Gymnasium 1.4.0, MuJoCo 4.2.0) dynamics book in unboxed Q40 `U64` signed fixed-point Muro (`examples/rl_hopper.muro`) with zero axioms and zero holes, a numeric synthesis wrapper (`examples/rl_hopper_numeric.muro`), a book-driven Muro-only Rust-backed CEGIS numeric synthesizer for Q40 books (`lib/muro/synth/numeric/host.ex`, `lib/muro/synth/numeric/cegis.ex`, `lib/muro/synth/numeric/hopper_runner.ex`, `lib/muro/synth/numeric/hopper_cegis.ex`, `lib/muro/synth/procedure/numeric.ex`, `lib/muro/cli/synth.ex`), a synthesized state-feedback policy book (`examples/rl_hopper_synth_policy.muro`), a `Muro.IR.Share` emission speedup (`lib/muro/ir/share.ex`), a reproducible MuJoCo fidelity and diagnostics harness (`scripts/hopper_fidelity.py`), and regression tests (`test/muro_rl_hopper_test.exs`), and documents why direct [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) global box-CEGAR / `CoindHomo` certification and WGSL GPU emission do not apply without simplifying the physics.

- **MuJoCo-faithful Q40 Hopper-v5 model, Muro-only CEGIS synthesis, and fidelity verification (`examples/rl_hopper.muro`, `examples/rl_hopper_numeric.muro`, `examples/rl_hopper_synth_policy.muro`, `lib/muro/synth/numeric/host.ex`, `lib/muro/synth/numeric/cegis.ex`, `lib/muro/synth/numeric/hopper_runner.ex`, `lib/muro/synth/numeric/hopper_cegis.ex`, `lib/muro/synth/procedure/numeric.ex`, `lib/muro/cli/synth.ex`, `lib/muro/ir/share.ex`, `scripts/hopper_fidelity.py`, `test/muro_rl_hopper_test.exs`).** Implements the exact 2D planar reduction of `hopper.xml` in closure-free unboxed Q40 `U64` signed fixed-point Muro (`S = 2^40`, 3-limb base-`2^20` multiplication, peak 59-bit unsigned intermediates, emitting cleanly to Elixir, Rust, C, Zig, Go, and Python): 4 moving bodies totaling `15.820013405927004 kg`, exact masses/COMs/inertias/non-zero joint anchors, `-Y` leg hinges with damping `1.0` and armature `1.0`, joint limits `[-150 deg, 0 deg]` / `[-45 deg, 45 deg]` with MuJoCo default `solimp = (0.9, 0.95, 0.001, 0.5, 2.0)`, floor-capsule contacts (`condim = 3`, `includemargin = 0.002`, `mu = 1.0` / `2.0`, XML-overridden constant `solimp = (0.8, 0.8, 0.01, 0.5, 2.0)`), all three non-adjacent frictionless capsule-capsule self-collision pairs `(torso, leg)`, `(torso, foot)`, and `(thigh, foot)` (emitting at most 1 contact per pair in the measure-zero exact-parallel dual-contact corner case), primal Newton QP with sqrt-free 6x6 `LDL^T`, classical 4-step RK4 (`timestep = 0.002 s`, `frame_skip = 4`), exact Gymnasium strict health predicate (`z > 0.7`, `|rooty| < 0.2`, `|s[2:]| < 100`), and exact Gymnasium reward (with `obsAt` reading raw unclipped `qvel` rather than Gymnasium `_get_obs()` `[-10, 10]` clipping). Emitted Elixir matches Python Q40 to 0 ULP across all 6,816 compared env steps (50 rollouts = 27,264 RK4 substeps, 0 health mismatches) and matches real MuJoCo 4.2.0 to `2.00e-11` max 1-step `|dq|` (`5.55e-12` mean) and `6.38e-9` 100-step max `|dq|` (float64 reference `4.441e-16` 1-step, MuJoCo `+1e-15` Lyapunov baseline `3.975e-14` at 100 steps); emitted Rust matches Elixir to 0 ULP. Extends `mix muro.synth --on numeric` with a book-driven Q40 host (`Host.open/2`), 0-ULP-verified Muro-emitted Rust batch runner (`HopperRunner` calling the passed numeric book's own `obsAt`, `evalPolicy`, and `step`), and beam-plus-refinement CEGIS synthesizer (`HopperCegis`, checking emitted policy books through `Muro.Synth.Book.check/3`) over generic [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) linear half-space decision trees (1,193,289 Muro env steps in 405.31 s at 2,954 steps/sec on 2 threads, 4 counterexamples fed back, zero Python/MuJoCo/RL libraries in the search loop), producing a 7-weight 3-axis state-feedback policy (`examples/rl_hopper_synth_policy.muro`) that achieves 32-start Muro Q40 `mean_return = 2063.04` (`963.28/1000` healthy steps, `mean_dx = 8.818 m`) and transfers zero-shot to real MuJoCo 4.2.0 `Hopper-v5` (20 seeds x 1000 steps) at mean return `2043.48` (min `1462.21`, max `2646.50`), `96.80%` healthy steps (`18/20` full 1000-step episodes), and `1.129 m/s` mean forward speed (`mean_dx = 8.623 m`). Formally proves 35 `evidence` definitions in `rl_hopper.muro`, 7 in `rl_hopper_numeric.muro` (4 closed origin witnesses `obsAt-init-*` and 3 universally quantified `stepWithProg-*` lifting laws), and 12 in `rl_hopper_synth_policy.muro` at default fuel with zero axioms and zero holes (killing 9/9 mutants of `synthThighProg`, `synthLegProg`, and `synthFootProg` under `mix muro.mutate`), avoids redundant speculative `shrink_here?` expansion in `Muro.IR.Share` when no call argument carries a known value or active fact (cutting Hopper C/Rust/Zig emit from ~188 s to ~2.3 s while preserving emitted IR semantics and lowering fresh hoist variable indices in five existing examples), and honestly documents and reproduces in `scripts/hopper_fidelity.py --phase2-diagnostics` why global 11D box-CEGAR invariants, global [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) `CoindHomo` optimality over all 27 actions, and WGSL GPU emission are not claimed.
- **Tests, docs, IR check, pins, and digest (`lib/muro/ir/check.ex`, `test/muro_ir_check_test.exs`, `test/muro_rl_hopper_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `manual/examples.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Fixes `Muro.IR.Check` constructor field layout resolution for named AST data references (`{:var, name}`, `{:def, name}`, applied data heads, and products, with data-parameter and `Π`-binder shadowing) so reusable (`+`) value-type constructor fields match `Muro.Check.is_data/3`, parallelizes the corpus IR-check test, adds recorded real-MuJoCo-4.2.0 fidelity (including out-of-range continuous action clamping with unclamped control cost, wrapped angles beyond `+-pi`, and all three Hopper capsule-capsule self-collision pairs), proof-erasure, physics-sanity, Q40 synthesis, Python/Go/Rust-emit, and WGSL-fragment tests for Hopper, records Hopper Bend refusal and IR-diff fuel entries, bumps package pins to `0.29.55` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.55`), and regenerates `emit-examples.digest`.

## 0.29.54

Adds Quotient Towers (`agda/Muro/Tower/Quot.agda`, walled quotient-tower combinators in `std:path.muro`, and `examples/path_quot_tower.muro`), joining Muro's `Tower` refinement spans (`Muro.Tower`, `Muro.Tower.Migrate`, `Muro.Tower.Control`, `Muro.Tower.Skew`) with set-quotient abstractions under `--safe --without-K` with zero postulates and zero kernel `Tm` changes.

- **Agda Quotient Towers (`agda/Muro/Tower/Quot.agda`, `agda/Muro.agda`, `Makefile`).** Defines state equivalences and set-quotient transition systems (`StateEqv`, `QuotSpec`, `QuotEffective`, `ForwardCong`, stutter-tolerant `WeakCong`, `QuotSys`, `quotProjMor`, `quotSpan`), proving unconditional `ReflectsReach`, `ForwardSim⁺`, `WeakSim`, `Observable`, `Enter`, `Always` safety transfer (`quot-transfer-always`, `quot-stack-transfer-always`, `quot-stack-transfer-always-weak`), and vertical span composition (`quot-stack-*`), plus `Complete` under `WeakCong` and `QuotEffective` (`quotSpan-complete-weak`, `quotSpan-complete`) paired with negative counterexample `NonCongCounterexample` (`nonCong-not-weakCong`, `nonCong-not-complete`). Proves universal morphism factoring (`quotFactorMor`, `quotFactor-state`), quotient-mediated horizontal migration (`quotMigrateObs`, `quotMigrateWeak`, `quotMigrate-resume-obs`, `quotMigrate-resume-weak`), skew quotient embeddings (`quotSkewSpan`, `quotSkew-observable`, `quotSkew-splitInterpretability`, `stackQuotSkew-*`), control-plane server quotients preserving capability token non-forgery (`BackCong`, `QuotBack`, `quotCoupledSpan`, `quotCoupled-complete`, `quotCoupled-no-forgery`), and the closed two-implementation witness `TwoImplSumQuot` (`posWork-not-forwardCong` vs `posWork-weakCong` / `posWork-complete` / `posWork-sum-mono` and bidirectional migration with `AccSys` via `listToAcc-migrate`, `accToList-migrate`, and `listToAcc-resume`).
- **Walled `std:path.muro` combinators and runnable example (`lib/muro/std/path.muro`, `examples/path_quot_tower.muro`).** Adds `quotIdMap`, `quotComposeMap`, `quotActionMap`, `iterStep`, `quotIterComm`, `quotSpanIterStep`, `quotSpanIterAgree`, and `quotSpanObsAgree` to `std:path.muro` (strictly `evidence`, zero new imports, erased before runtime). Adds `examples/path_quot_tower.muro`, factoring two first-order `run` implementations (`runWorkQueue` over `List Nat` with adjacent-swap reordering and compacted `runAcc` over `Nat`) through `LoadQuot := Quot (List Nat) SameLoad` with untruncated observable `qLoad : LoadQuot → Nat` (`natIsSet`), proving `qStep-id-law`, `qStep-comp-law`, `workQueue-acc-quot-agree`, and `workQueue-acc-load-agree`, and passing the erased proof across the wall into `migratedTotalLoad` (emitting cleanly across runtime backends with zero proof residue).
- **Tests, docs, pins, and digest (`test/muro_path_test.exs`, `test/muro_agda_plan_test.exs`, `manual/library.md`, `manual/proofs.md`, `manual/extending.md`, `manual/for-agents.md`, `manual/limits.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Extends Agda plan, Agda agreement, erasure, and multi-backend emit tests for `Muro.Tower.Quot`, `std:path.muro`, and `examples/path_quot_tower.muro`, updates manuals, bumps package pins to `0.29.54` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.54`), and regenerates `emit-examples.digest`.

## 0.29.53

Preserves the formally proved Swimmer infinite-horizon safety invariant and `+0.1060 m/s` forward speed floor while replacing the near-vacuous 2-state fiat abstraction in `examples/rl_swimmer_synth_policy.muro` (and `mix muro.synth --on numeric` graded certificate generation) with a faithful 3-tier walled-quotient [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) abstraction built with `Quot`, `qcls`, and `qind`, backed by concrete 9-action transition soundness, concrete reward lower and upper bounds (`reward-box-lo`, `reward-box-hi`), and strict concrete 1000-step horizon dominance over all 9 constant actions from `init-box`.

- **Concrete reward upper bounds (`examples/rl_swimmer_numeric.muro`, `lib/muro/synth/numeric/host.ex`).** Adds the O(1)-reducing 5D interval reward upper-bound transformer `reward-box-hi` (`sw-reward-hi-clamped`) and its zero-axiom proof `reward-box-hi-sound` over `safe-box` to `examples/rl_swimmer_numeric.muro`, and detects optional `reward-box-hi` / `reward-box-hi-sound` pairs in `Muro.Synth.Numeric.Host`.
- **Faithful 3-tier walled-quotient [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) certificate generator (`lib/muro/synth/numeric/book_graded_faithful.ex`, `lib/muro/synth/numeric/book_graded.ex`, `examples/rl_swimmer_synth_policy.muro`).** Replaces the 2-state fiat failure abstraction for eligible phase-pure graded books (including Swimmer) with a 14-state 3-tier abstraction (`absPhase-0..11`, `absSafe`, `absOut`) quotiented via Muro's walled set-quotients (`QState := Quot AbsState AbsEquiv`, `QNat := Quot Nat NatEq` using `Quot`, `qcls`, `qeq`, `qrec`, `qind` from `std:path.muro`). Every action in `{-1, 0, +1}^2` keeps real concrete `step` / `step-box` transitions (`abs-move-sound` over all 126 `(AbsState, Action)` pairs, plus explicit `safe-corner-exit-witness` for all 8 non-safe-keeping actions on `safe-box`) and real concrete reward bounds (`abs-safe-reward-sound` with `absSafeReward := reward-box-lo safe-box (mkAct tZero tZero) = 45528 <= cert-rate-num = 65753` via `c-tier-safe-le-tube`, `abs-phase-action-reward-lo/hi`, `abs-safe-action-reward-lo/hi`). `absPolicy` delegates directly to deployed `policy-at` on tube states and `(mkAct tZero tZero)` on `absSafe`, `absMove` calls concrete `step` and `step-box`, and `absActToQ` is derived solely from `absMove` without referencing `absPolicy`. Proves the quotient homomorphism (`abs-homo-trans`, `abs-homo-reward`, `abs-homo-policy-correct`, `abs-homo-solve-eq`, `abs-homo-actionAt-eq`, `abs-homo-actionValue-bisim`, `q-coindHomo`, `lift-quotient-coindHomo`, `abs-coindHomo`, `abs-coinductiveHomomorphism`) and abstract optimality (`abs-policy-is-top`, `abs-policy-cshrl-optimal`, `abs-policy-subsumes-partial-sum`, `abs-policy-dominates-all-policies`, `abs-policy-dominates-returns-sum`) for all 9 actions, plus strict concrete 1000-step horizon return dominance over every constant-action policy from `init-box` (`concrete-const-return-ub`, `concrete-init-beats-all-const-actions`) using contracting invariant box chains. Validated with `mix muro.mutate --evidence`: setting `cert-rate-num` to `0` now breaks `c-tier-safe-le-tube`, `const-cap-lt-cert`, and all 25 dependent quotient Bellman, homomorphism, optimality, and constant-action dominance theorems (up from 0/18 on 0.29.49); mutating `policy-at` (4/4 killed), `step` (1/1 killed), and `absPolicy` (36/36 non-absorbing valid mutants killed, with the 5 surviving mutants solely on the absorbing `qtOut` arm where all 9 actions tie at reward 0) now breaks `abs-homo-policy-correct`, `abs-policy-is-top`, `abs-policy-cshrl-optimal`, `abs-policy-dominates-all-policies`, and `abs-coindHomo`. Global concrete optimality over arbitrary longer-period or state-dependent concrete policies is explicitly not claimed (longer-period gaits such as period 30 earn more than period 12 on the concrete Q11 model).
- **Tests, docs, pins, and digest (`test/muro_synth_numeric_test.exs`, `test/muro_ir_diff_test.exs`, `manual/synth.md`, `manual/examples.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds faithful-theorem, walled-quotient structure, proof-erasure, and `cert-rate-num=0` / `absPolicy` tamper-refusal tests to `test/muro_synth_numeric_test.exs`, updates `test/muro_ir_diff_test.exs`, `manual/synth.md`, and `manual/examples.md`, bumps package pins to `0.29.53` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.53`), and regenerates `emit-examples.digest`.

## 0.29.52

Adds a MuJoCo-faithful Gymnasium `HalfCheetah-v5` (Gymnasium 1.4.0, MuJoCo 4.2.0) dynamics book in Q40 signed fixed-point Muro (`examples/rl_halfcheetah.muro`) with zero axioms and zero holes, a reproducible MuJoCo fidelity harness (`scripts/halfcheetah_fidelity.py`), and regression tests (`test/muro_rl_halfcheetah_test.exs`), and documents why direct [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) box-CEGAR policy certification and WGSL GPU emission do not apply to the unsimplified 17D model.

- **MuJoCo-faithful Q40 HalfCheetah-v5 model (`examples/rl_halfcheetah.muro`).** Implements the exact 2D planar reduction of `half_cheetah.xml` (7 moving rigid bodies totaling 14.0 kg, exact body masses, COM offsets, principal Y-axis inertias, 8 collision capsules of radius `0.046 m` colliding only with the `z = 0` plane, 9x9 Composite Rigid Body mass matrix `M(q)` plus `0.1` joint armature, Recursive Newton-Euler gravity `-9.81 m/s^2` and Coriolis/centrifugal bias vector, passive joint stiffness and damping, joint limits, clamped motor actuator gears `120, 90, 60, 120, 60, 30` on `[-1, 1]^6`, exact MuJoCo `solref = (0.02, 1.0)` and piecewise-quadratic `solimp = (0.0 clamped to 1e-4, 0.8, 0.01, 0.5, 2.0)` for geoms and `solimplimit = (0.0 clamped to 1e-4, 0.8, 0.03, 0.5, 2.0)` for joints with exact `body_invweight0` and `dof_invweight0`, pyramidal friction cone with `mu = 0.4` and `impratio = 1.0`, primal Newton QP solver using sqrt-free 9x9 `LDL^T`, semi-implicit Euler integrator with implicit diagonal damping `(M + h*diag(damping))`, `timestep = 0.01 s`, `frame_skip = 5`, and exact Gymnasium reward `1.0 * (x_after - x_before)/0.05 - 0.1 * sum(a_i^2)`). Uses Q40 signed fixed-point `SInt` (`S = 2^40 = 1099511627776`, truncation toward zero, arbitrary-precision `Nat` magnitude, zero overflow), degree-11/10 Taylor `sin`/`cos` after exact quadrant reduction (`< 1e-11 rad` error), and primal Newton QP solver bounds (cold-started from `qacc_smooth` with gradient tolerance `2/2^40`, safeguarded 1D line search bracketing `alpha` in `[0, 1]`, and fixed caps of 10 outer and 10 line-search iterations), checking at default fuel (`2000`) with strict evaluation combinators (`withNat`, `withSInt`, `withVec9`, `withMat9`) and zero axioms or holes. Formally proves 29 `evidence` definitions covering actuator clamping (`clampUnitS-le-scale`), control-cost non-negativity (`ctrlCostVec6-nonneg`, `ctrlCostVec6-zero`), exact symbolic Gymnasium reward decomposition and step-counter increment (`stepCont-reward-eq`, `stepDiscrete-reward-eq`, `stepDiscrete-eq-stepCont`, `stepCont-step-inc`, `stepDiscrete-step-inc`), and closed kernel checks on Q40 trig, `solimp` impedance, identity and coupled 9x9 `LDL^T`, and rest forward kinematics (`sincos-zero-eq`, `sincos-halfpi-eq`, `imp-zero-eq`, `imp-full-eq`, `imp-mid-eq`, `ldlt-ident-eq`, `ldlt-coupled-eq`, `fk-origin-torso-z-eq`).
- **Fidelity verification against MuJoCo 4.2.0 and certification/GPU diagnostics (`scripts/halfcheetah_fidelity.py`, `test/muro_rl_halfcheetah_test.exs`, `manual/examples.md`).** Verifies the float64 formulation matches MuJoCo 4.2.0 to `2.65e-14` max 1-step `qpos` error (`6.59e-16` mean), runs a MuJoCo `+1e-15` initial-`qpos` Lyapunov sensitivity baseline (always-on by default and via `--lyapunov`: 20/50/100-step max `|dq| = 1.99e-11` / `2.13e-6` / `8.46e-2`), sweeps Q16 through Q40 precision (`--sweep`), and compares Muro-emitted Elixir from `examples/rl_halfcheetah.muro` against real MuJoCo 4.2.0 over 35 rollouts x 100 steps (0 ULP vs. Python Q40 across all 7000 compared env steps = 3500 1-step transitions and 3500 accumulated rollout steps = 35000 substeps; continuous random `[-1, 1]^6` 1-step max `|dq| = 1.01e-9`, mean `4.93e-11`, max `|dr| = 1.35e-9`, 20-step max `|dq| = 6.47e-7`; discrete random `{-1, 0, +1}^6` 1-step max `|dq| = 4.56e-10`; periodic gait `P4-upright` 1-step max `|dq| = 2.41e-9`). Reproduces via `--phase2-diagnostics` why direct [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) box-CEGAR safety and forward-speed policy certification and WGSL GPU emission stop cleanly on the unsimplified 17D MuJoCo-faithful model (direct interval 9x9 `LDL^T` crosses zero on substep 1 at `rad >= 0.01` even in free space and expands velocity width by `1.37e6x` over 5 substeps from `rad = 1e-6`, true single-step Jacobian norms reach `||J_1||_inf = 2790` on upright running gaits, and Q40 80-bit products plus 9x9 `LDL^T` / Newton QP loops sit outside Muro's `U32`/`F32` WGSL combinator fragment).
- **Tests, docs, pins, and digest (`test/muro_rl_halfcheetah_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `manual/examples.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds recorded real-MuJoCo-4.2.0 fidelity (including out-of-range continuous action clamping with unclamped control cost and wrapped angles beyond `+-pi`), proof-erasure, physics-sanity, Python-emit, and WGSL-fragment tests for `examples/rl_halfcheetah.muro`, records Bend refusal and IR-diff Peano-fuel entries, bumps package pins to `0.29.52` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.52`), and regenerates `emit-examples.digest`.

## 0.29.51

Adds a synthesizable combinational Verilog-2001 backend (`--backend verilog`, `muro emit path.muro --backend verilog`, `mix muro.emit path.muro --backend verilog`, and `Muro.emit_verilog/2`) emitting `<stem>.v` beside the book (`wire` and `assign` only, wrapped in `` `default_nettype none `` / `` `default_nettype wire ``) for exported `run` definitions in a closed combinational hardware fragment. Spec, evidence, doc strings, and erased parameters and fields are omitted.

- **Types and packed layout (`lib/muro/emit/verilog.ex`, `lib/muro/emit/verilog_scope.ex`).** Supports parameters and results over `WBool`, `U8`, `U32`, `U64`, `I64`, all-nullary `data` (including constructors whose fields are all erased or zero-grade, encoded as a declaration-order tag in `max(1, ceil(log2(k)))` bits), `Opt` (`{valid, payload}` with MSB valid bit and all-zero `wnone`), pairs (`{a, b}`), non-recursive single-constructor records and `unboxed data` (live fields concatenated MSB-first), and statically sized inductive vectors (`Vec A N` for closed `Nat` `N`, flattened MSB-first).
- **Combinational operations and folds (`lib/muro/emit/verilog.ex`).** Lowers wrapping `addi`/`subi`/`muli`, bitwise `andi`/`ori`/`xori`/`noti`, casts (`asU8`/`asU32`/`asU64`/`asI64`), checked `addc`/`subc`/`mulc` returning `Opt`, unsigned and signed (`$signed`) comparisons (`eqi`/`lti`/`lei`), total guarded `shli`/`shri` (preserving out-of-range zero and signed arithmetic shift semantics rather than Verilog native shift rules), `match` over `WBool`/`Opt`/all-nullary data/records/static vectors as combinational multiplexers, exported calls via submodule instantiation in topological dependency order, `run internal`/imported calls via inlining, and fully unrolled structural folds over statically sized vectors (including `std:gpu.muro` `greduce`, `gmap`, `gzip`, and `gscan8`). Closed `divi` and `remi` of two word literals of the same kind fold to an `Opt` constant (`wnone` for a zero divisor and for `I64` minimum divided by `-1`); no divider is emitted.
- **Named refusals and `--explain` (`lib/muro/cli/emit.ex`, `lib/mix/tasks/muro.emit.ex`, `lib/muro.ex`, `lib/muro/cli.ex`, `lib/muro/skills.ex`).** Refuses everything outside the combinational fragment (`F32`, `Tensor`, `String`, `Bytes`, dynamic `Slice`, `Nat`, `Unit`, `Atom`, `Empty`, `Stream`, runtime `toNat` outside shifts, recursive or multi-constructor payload data, indexed data outside uniform static vectors, closures, unbounded/mutual/data-dependent recursion, non-static vector lengths, `divi`/`remi` unless both operands are closed word literals of the same kind, books with no exported run, and `may fail`) by name (`verilog:scope: run <name>: <reason>`, or `c:mayfail`) and writes nothing. `--explain` lists every refused exported run in book order.
- **IR evaluator `letp` layout tuple (`lib/muro/ir/eval.ex`, `test/muro_ir_eval_test.exs`).** Accepts the 6-tuple `{:letp, a, b, lay, e, body}` produced by `Muro.IR.elaborate/2` when `type_params: true` or `match_args: true` is set, matching the existing 5-tuple `{:letp, a, b, e, body}` clause.
- **Trust, example, docs, tests, CI, pins, and digest (`examples/verilog_alu.muro`, `manual/verilog.md`, `test/fixtures/verilog/`, `test/muro_emit_verilog_test.exs`, `.github/workflows/ci.yml`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** The Verilog backend is trusted generated code, covered by emit tests; there is no verified compilation. Adds `examples/verilog_alu.muro`, `manual/verilog.md`, golden fixtures, and `test/muro_emit_verilog_test.exs`; installs `iverilog`, `verilator`, and `yosys` and sets `MURO_REQUIRE_VERILOG` in the Elixir CI job so simulation, lint, and synthesis checks run in CI; updates package pins to 0.29.51 (keeping `muro_visor` at 0.5.2 with `muro ~> 0.29.51`); and regenerates `emit-examples.digest`.

## 0.29.50

Adds walled discrete `Nat` path disjointness (`pdiscr`), single-arm `Unit` match surface syntax (`match u motive ... | tt => body`), polymorphic Kraus-Hedberg `isSet` theorems in `std:path.muro`, and untruncated `Nat` eliminators and discrete `isSet` proofs in `examples/path_quot_bag.muro`, strictly walled to `spec`/`evidence` and erased before runtime code emission.

- **Agda kernel, metatheory, and wall (`agda/Muro/*`).** Adds `pdiscr b p : Empty` (with `b : Nat` checked in `spec`, `p : {0 ≡ suc b : (_ : I) → Nat}` checked in the enclosing `spec`/`evidence` mode, and `run` refused via `no-run-pdiscr`) across syntax, substitution, conversion, parallel reduction, typing, checker, soundness, positivity, descent, productivity, beam/IR erasure, and Agda agreement under `--safe --without-K`. Keeps `Empty-nf`, `Empty-nf⊨`, `preservation-σ`, `preservation`, `Empty-evid-fromσ`, and `Empty-evid-from` unchanged while defining `NatClash σ` / `ClashFree σ` (and `NatClash⊨` / `ClashFree⊨`), proving unconditional `progress-raw⇐` (`Prog e ⊎ NatClash σ`), `progress-⇐` under `ClashFree σ`, and `Empty⊨→NatClash⊨`.
- **Elixir mirror, `Unit` match syntax, and tooling (`lib/muro/*`).** Mirrors `:pdiscr` across `Words`, `Parser`, `Ast`, `Print`, `Subst`, `Check`, `Grade`, `Agree`, `Emit.Mbi`, `Emit.Wgsl` (`@open_tags`), `Fill`, `Fill.Enum`, `Lsp.Analyze`, `Mutate`, and `Repr`. Adds simultaneous capture-avoiding named substitution (`Ast.subst_named/2,3`) used by `Lsp.Analyze`, `Mutate`, and `Emit.JS`. Parses single-arm `match u motive (λ x → P) | tt => body` as `:munit` while keeping multi-arm data matches and `tt` arms with field binders as `:mdata`, and completes `:munit` and binder-shadowing handling across `Mutate` (`mentions_any?`, skipping the `:munit` motive type, and checking structural equivalence), `Fill` and `Fill.Enum` (`open_binders`, `show`, `show_branch`, `subst`, `refers?`), `Emit.JS` (`session_use` motive and `:nu` shadowing, capture-avoiding `subst_field` and `mark_params`, `boundary_parts`/`refine_boundary`/`field_form`/`rough_form`/`field_lays`/`small_layout` `Π`/`ν` global- and parameter-shadowing parity and graded erasure, `db_term?` desugared-form detection, and named/de Bruijn match/`letp` constructor-field reduction), `Emit.Haskell` (linear `Unit` pattern matching under `--haskell-linear`), `IR` (`free_names` for `:nu`), `Run` (`unfold_type` and `dependent_codomain?`), and `Repr` (normalization and unsupported-match refusal).
- **Standard library, example, manual, tests, pins, and digest (`lib/muro/std/path.muro`, `examples/path_quot_bag.muro`, `manual/`, `test/muro_path_test.exs`, `test/muro_ir_test.exs`, `test/muro_emit_wgsl_test.exs`, `test/muro_emit_js_session_test.exs`, `test/muro_emit_haskell_test.exs`, `test/muro_emit_haskell_live_test.exs`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds `unitIsProp`, `unitIsSet`, `liveDecodeIsSet` (`applyEncode`, `applyCProp`, `applyDecode`), `natZeroNeqSuc`, `natSucNeqZero`, `natPred`, `natInjSucPath`, `NatCode`, `natCodeIsProp`, `natEncode`, `natDecode`, `natIsSet`, `retractPath`, `retractPathConst`, and `retractIsSet` to `std:path.muro`; adds untruncated `bagLength`, `bagCountKey`, priority-queue multiset `Nat` homomorphisms, `boolIsSet`, and `listNatIsSet` (with proof helpers kept in `evidence` so they erase cleanly) to `examples/path_quot_bag.muro`; updates grammar (including the single-arm nullary `tt` note), library, limits, wall, proofs, and extending manuals; cites `progress-raw⇐` for every signature and `progress-⇐` only under `ClashFree` in `README.md`, `llms.txt`, and `manual/for-agents.md`; extends path, IR, agreement, WGSL, JS session, linear Haskell, and `:munit` tooling tests; bumps version pins to 0.29.50; and regenerates `emit-examples.digest`.

## 0.29.49

Extends `mix muro.mutate` (and `muro mutate`) to mutate `evidence` definitions that act as computational models or specifications via `--evidence`, adds numeric literal perturbation (`perturb_num`) and transition-target redirection (`redirect_target`), adds per-definition theorem survival/breakage reporting to flag potentially vacuous theorems, and adds a deterministic per-run mutation cap (`--max-mutants`) and per-mutant wall-clock timeout (`--timeout-ms`), while preserving existing default behavior for `run` definitions.

- **Evidence model mutation (`lib/muro/mutate.ex`, `lib/muro/cli/mutate.ex`, `lib/mix/tasks/muro.mutate.ex`).** Adds `--evidence` to mutate `evidence` definitions whose codomain (after peeling `Pi` binders and resolving `spec` type aliases) is a computational value type (including `Nat`, machine words, `Atom`, `String`, `Bytes`, `Slice`, non-propositional `data` types including indexed value containers such as `Vec` and match-indexed value `data`, products of value types, and `Stream` of a value type), skipping axioms, params, and propositional theorems/proofs (including transitive proposition-carrying `data`, polymorphic wrappers over propositions, and indexed inductive predicates via fixed-point classification). With `--only`, `--evidence` accepts both `run` definitions and model/specification `evidence` definitions while refusing theorem/proof names; without `--evidence`, default `run`-only behavior, operators, text output, and compact JSON stay unchanged.
- **New mutation operators (`lib/muro/mutate.ex`).** Adds `perturb_num` (enabled under `--evidence`: perturbing positive `Nat` literals to `n - 1`, `n + 1`, and `0`, non-result `0` arguments to `1`, unsigned word and two's-complement signed `I64` literals within type bounds, and `F32` literals to `0.0` and `1.0`) and `redirect_target` (enabled under `--evidence`: redirecting `match` arms to another arm's direct target when the motive converts and binders stay in scope, and redirecting non-constructor state-transition calls including `pair` and `unfold` next-state expressions to in-scope state variables or nullary state constructors). Expands `spec` `Pi` type aliases when walking lambda bodies, extends `replace_ctor` under `--evidence` to descend through `spec` type aliases, pair results, and constructor arguments inside constructor results, extends `replace_call` on `evidence` definitions to consider earlier `run` and model `evidence` definitions, and deduplicates candidate bodies per definition.
- **Per-definition theorem reporting, streaming progress, timeouts, and deterministic caps (`lib/muro/mutate.ex`, `lib/muro/cli/mutate.ex`).** Re-checks only transitive dependents of each mutated definition (precomputing dependency mentions once per run, deferring de Bruijn conversion until after cap selection, and streaming `on_mutant` stderr progress lazily as each mutant completes). Under `--evidence`, reports per mutated definition which dependent theorems break directly, which break transitively via a broken upstream lemma (using fixed-point transitive closure across mutual theorem blocks), and which still check cleanly on every valid non-equivalent mutant (flagging potential vacuity), while clearly separating invalid/discarded mutants (`type` and `termination`), `out_of_fuel`, and wall-clock `timeout` (`--timeout-ms`, default `30000` under `--evidence`) from genuine theorem kills and survivors. Adds a per-run cap (`--max-mutants`, default `200` under `--evidence`) without hidden 512 or per-site ceilings, distributing per-run quotas deterministically across definitions before applying two-level operator/location stratification per definition under `--evidence`, and reporting exact candidate totals, truncation, and `"timeout"` consistently across extended text and JSON output.
- **Tests, fixture, docs, pins, and digest (`test/fixtures/mutate/evidence_vacuity.muro`, `test/muro_mutate_test.exs`, `test/muro_cli_test.exs`, `test/muro_cli_help_test.exs`, `manual/mutate.md`, `manual/manifest.yml`, `manual/for-agents.md`, `AGENTS.md`, `README.md`, `llms.txt`, `mix.exs`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds a checked vacuity fixture (`evidence_vacuity.muro`) pairing deliberately vacuous theorems with meaningful direct and transitive theorems, adds unit and CLI parity tests covering evidence mode, all new operators, invalid vs timeout vs kill separation, deterministic cap truncation, and default `run`-mode compatibility, updates `manual/mutate.md`, bumps package pins to `0.29.49` (keeping `muro_visor` at `0.5.2` with `muro ~> 0.29.49`), and regenerates `emit-examples.digest`.

## 0.29.48

Extends `mix muro.synth --on numeric` with factored multi-actuator actions, periodic square-wave oscillator feature templates, and Bellman-Ford potential CEGAR for graded average-reward certification under [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1), and adds a MuJoCo Swimmer-v5-style 3-link planar viscous swimmer environment (`examples/rl_swimmer.muro`, `examples/rl_swimmer_numeric.muro`) with its unseeded synthesized and formally proved periodic traveling-wave policy book (`examples/rl_swimmer_synth_policy.muro`) emitting 19 SoA WGSL compute kernels.

- **Factored, periodic, and graded-reward numeric synthesis (`lib/muro/synth/numeric/host.ex`, `lib/muro/synth/numeric/features.ex`, `lib/muro/synth/numeric/cegar.ex`, `lib/muro/synth/numeric/cegis.ex`, `lib/muro/synth/numeric/book.ex`, `lib/muro/synth/numeric/book_graded.ex`, `lib/muro/synth/procedure/numeric.ex`, `lib/muro/cli/synth.ex`).** Extends the domain-independent `--on numeric` synthesizer to parse factored product `Action` types (single constructor over finite nullary axis enums) and graded average-reward environment books (`reward-offset`, `target-rate-num`, `target-rate-den`, `reward-box-lo`, `reward-box-lo-sound`, and optional `step-box-moves`) while preserving `--on traces` and existing survival-mode synthesis (CartPole, Stabilizer, TriAction) unchanged. Adds generic periodic square-wave oscillator features (`oscFeat(off, wid, per)`), factored per-axis `PolicyProg` search over both static linear feedback and periodic oscillator gaits, phase-indexed forward-tube KD-tree CEGAR with exact integer Bellman-Ford potential solving, cycle-preserved dimension splitting, and binary-search rate tightening (`Cegar.verify_graded/3`), and graded certificate generation (`BookGraded`) deploying concrete per-axis `PolicyProg<AxisType>` trees, `next-phase`, and optional `batchSynthPolicy` / `batchNextPhase` WGSL kernels while keeping all CEGAR tree checks and [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) proofs as erased `evidence` with zero axioms and zero holes.
- **Fixed-point Q11 Swimmer environment and synthesized policy (`examples/rl_swimmer.muro`, `examples/rl_swimmer_numeric.muro`, `examples/rl_swimmer_synth_policy.muro`).** Models a 3-link planar viscous swimmer (`L = 1.0 m`, `dt = 0.04 s`, Q11 biased `U32` with `S = 2048` and `BIAS = 1048576`, discrete torque grid `{-1, 0, +1}^2` via `JointTorque` and `Action = mkAct u1 u2`, `reward-offset = 65536`, control cost `1/2048` per active joint), honestly documenting all simplifications relative to continuous MuJoCo Swimmer-v5 (decoupled second-order viscous-compliant joint dynamics, leading-order 3-link Resistive Force Theory hydrodynamics conserving mean heading `thBar`, Q11 polynomial trig matching a full nonlinear 3x3 integral RFT solver within 2.1% over 1000 steps on the committed period-12 gait (4.908 m vs. 4.811 m), discrete 9-action torques, and Q11 rounding), and proves `U32` no-overflow via `wlink`, per-lane kernel agreement (`batch-step-lane`, `batch-step-reward-lane`), and sound O(1)-reducing 5D box transformers (`step-box-moves`, `step-box-sound`, `reward-box-lo-sound`) on MuJoCo's `[-0.1, 0.1]^5` reset box (`[-205, 205]^5`). Without seeding any gait, `mix muro.synth examples/rl_swimmer_numeric.muro --on numeric --out examples/rl_swimmer_synth_policy.muro` synthesizes a 12-step 90-degree traveling-wave policy (`axis0`: `if ((phi + 11) mod 12) < 6 then tNeg else tPos`; `axis1`: `if ((phi + 8) mod 12) < 6 then tNeg else tPos`), refines 12 phase-indexed KD-trees (84 splits, 375 reachable safe leaves, certified rate `65753/1` = net `+217` Q11/step = `+0.1060 m/s`, `cert-phi-max = 22900`), emits 19 `naga`-validated WGSL compute kernels (13.1M to 14.1M environment-steps/sec over 4096 parallel lanes for 1000 steps = 4,096,000 environment-steps on Vulkan, bit-exact with both Rust CPU and Muro-emitted Elixir, 4096/4096 safe lanes, 4096/4096 lanes beating the proved lower bound, 4.875 m to 4.918 m forward displacement), and formally proves `concrete-inv-safe`, `concrete-inv-step`, `concrete-inv-step-progress`, `concrete-inv-pot-le-max`, `concrete-inv-forever`, `concrete-init-in-inv`, `concrete-init-survives`, `concrete-inv-progress-bound`, `concrete-init-return-bound`, `concrete-init-period-progress`, `concrete-cert-rate-exceeds-target`, `concrete-cert-rate-positive-net`, `concrete-init-horizon-net-progress`, `concrete-init-horizon-strictly-positive`, `concrete-init-min-periods-positive`, `abs-section`, `policy-factors-through-abs`, `abs-homo-trans`, `abs-homo-reward`, `abs-homo-policy-correct`, `abs-homo-solve-eq`, `abs-homo-actionAt-eq`, `abs-homo-actionValue-bisim`, `q-coindHomo`, `lift-quotient-coindHomo`, `abs-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-is-top`, `abs-policy-cshrl-optimal`, `abs-policy-subsumes-partial-sum`, `abs-policy-dominates-all-policies`, `abs-policy-dominates-returns-sum`, `concrete-init-proj-safe`, `concrete-init-tracks-abs-return`, `next-phase-u32-agrees-all-phases`, `batch-next-phase-lane`, `synth-policy-u32-agrees-all-phases`, `batch-synth-policy-witness-agrees`, and `batch-synth-policy-lane`. Global concrete optimality over arbitrary concrete policies and continuous-time float64 MuJoCo Swimmer-v5 dynamics are outside the fixed-point Q11 RFT proof scope.
- **Generality fixture, GPU test, docs, pins, and digest (`test/fixtures/numeric_oscillator.muro`, `test/muro_synth_numeric_test.exs`, `test/muro_synth_swimmer_gpu_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `manual/synth.md`, `manual/examples.md`, `mix.exs`, `README.md`, `AGENTS.md`, `llms.txt`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds an independent 2D factored graded-reward peristaltic crawler fixture (`test/fixtures/numeric_oscillator.muro`), end-to-end Swimmer and oscillator synthesis, regeneration, proof-erasure, tampering, `naga` validation, and 4096-lane live GPU rollout tests, updates documentation and package pins to 0.29.48 (keeping `muro_visor` at 0.5.2 with `muro ~> 0.29.48`), and regenerates `emit-examples.digest`.

## 0.29.47

`muro lower --from beam` adds a pure `lists` and `Enum` allowlist (including higher-order calls with statically resolved pure callbacks) modeled in `lib/muro/beam/runtime.muro`, and makes recognition of compiler-generated Core Erlang shapes robust across Elixir and OTP versions (including Elixir 1.18 `badkey` and `badstruct` shapes).

- **Pure `lists` and `Enum` models (`lib/muro/beam/runtime.muro`, `lib/muro/beam/lower.ex`, `lib/muro/beam/world.ex`).** Models `:erlang` `++`/2 and `--`/2, first-order `:lists` (`reverse`/1, `reverse`/2, `member`/2, `append`/2, `sum`/1, `last`/1, `nth`/2, `max`/1, `min`/1, `delete`/2), higher-order `:lists` (`foldl`/3, `foldr`/3, `map`/2, `filter`/2, `any`/2, `all`/2), first-order `Enum` (`sum`/1, `reverse`/1, `reverse`/2, `member?`/2, `__in__`/2, `count`/1, `empty?`/1, `min`/1, `max`/1, `concat`/2, `at`/2, `at`/3, `any?`/1, `all?`/1), and higher-order `Enum` (`map`/2, `filter`/2, `reject`/2, `reduce`/2, `reduce`/3, `any?`/2, `all?`/2, `count`/2, `find`/2, `find`/3) in checked Muro. Matches Erlang and Elixir argument order, strict booleans vs Elixir truthiness, improper/empty list errors (including `function_clause` vs `badarg` in `lists:reverse/1` and `Enum.reverse/1`, and `Enum.concat/2` reducing non-list pairs through `Enumerable`), division by zero, and checked signed 64-bit overflow, and lowers pure `lists`/`Enum` calls across pure, effectful, and CPS (`GenServer.call` / `b_op`) paths. Returns `b_err "unsupported_enumerable"` for struct maps (`%{__struct__: mod}` with atom `mod`, keeping maps with non-atom `:__struct__` values as plain maps) and for order-dependent `Enum` operations on non-empty plain maps, keeping `"unsupported_enumerable"` (alongside `"overflow"`) as an immediate violation even under `may_crash: true`.
- **Static callback resolution and refusals (`lib/muro/beam/reader.ex`, `lib/muro/beam/lower.ex`).** Resolves function arguments of allowlisted higher-order `lists`/`Enum` calls statically (including local aliases) for local functions (`fun f/n`, `&f/n`), exported same-module functions (`&__MODULE__.f/n`), allowlisted pure remote functions (`erlang:make_fun/3` and external fun literals), and pure inline anonymous functions and closures (`fn ... -> ... end`, `&(&1 + 1)`, multi-clause `fn`) of the exact required arity. Refuses dynamic or unresolvable function arguments, non-allowlisted remote functions, unexported same-module remote funs, arity mismatches, unused or escaping funs (including references inside guards and unused `let`-bound funs inside higher-order arguments while respecting guard `let` shadowing), closures capturing variables shadowed before the call site, and callbacks that directly or transitively perform effects or world primitives.
- **Robust compiler-generated Core Erlang shape matching (`lib/muro/beam/reader.ex`).** Makes recognition of all seven compiler-generated shapes (function clause dispatch `case`, preserving 0-arity helpers whose body is an Erlang `if`; `match_fail` fallbacks; map update guard, collapsing only direct non-empty pure updates; guard error traps; guard short-circuit `case`; Elixir struct/map field access; and Elixir `badbool` / `cond_clause` / `badstruct` fallbacks) invariant to annotation placement (`:compiler_generated` or `{:eval_failure, _}`), single-element `values` wrappers, harmless disjoint clause order, and strictly pure intermediate `let` bindings without ever inlining or discarding impure bindings. Accepts Elixir 1.17-1.19 two-clause `no_parens_remote` and direct `badkey` field-read shapes as well as Elixir 1.18 `badstruct` struct-update fallbacks alongside Elixir 1.20 shapes, while continuing to refuse shapes whose semantics differ from the supported subset.
- **Core Erlang semantics (`core-erlang/fragment.muro`, `core-erlang/semantics.muro`, `manual/core-erlang.md`, `test/muro_core_erlang_test.exs`).** Extends `UOp`, `BOp`, `TOp`, and `lower_agrees` with all new first-order `:erlang`, `:lists`, and `Enum` allowlist operations, adds closed `refl` checks (including `Enum.at/3`, improper-list `lists:reverse/1`, `Enum.concat/2`, struct vs non-atom `:__struct__` maps in `Enum.count/1`, and `badstruct`), and updates `manual/core-erlang.md`.
- **Tests, CI, manual, pins, and digest (`test/muro_beam_lists_enum_test.exs`, `test/muro_beam_compiler_shapes_test.exs`, `test/fixtures/beam/`, `.github/workflows/ci.yml`, `manual/beam.md`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds Erlang and Elixir BEAM VM agreement, interleaving, counterexample, and refusal tests for `lists`/`Enum` and synthetic and multi-version compiler-shape tests with recorded Core Erlang fixtures from Elixir 1.18.4/OTP 28.1, Elixir 1.20.4/OTP 28.1, and Elixir 1.20.4/OTP 29.1; runs `test/muro_beam_compiler_shapes_test.exs` on the `muro_visor` CI matrix (Elixir 1.18.4/OTP 27.2 and Elixir 1.20.4/OTP 28.1); updates `manual/beam.md`; bumps version pins to 0.29.39; and regenerates `emit-examples.digest`.

## 0.29.46

Follows up #645 by scaling domain uses under reusable `Π` in `checkKan` (`coePiDomUses` / `coe_pi_dom_uses`), scaling captured domain uses for reusable binders and `coeFillDom` copies in `Muro.Grade.walk_kan`, preserving lower bounds in `kan_pi_grade`, ordering CI's `Hex and tag` (`publish`) job before Agda on `main`, and updating tests, docs, pins, and `emit-examples.digest`.

- **Agda kernel and judgement (`agda/Muro/Env.agda`, `agda/Muro/Check.agda`, `agda/Muro/Judgement.agda`).** Adds `coePiDomUses` (with formally proved `scaleω-u0s`, `coePiDomUses-u0s`, `addUse-scaleUse`, and `addUses-scaleω` lemmas under `--safe --without-K`) in `Muro.Env` and applies it in `checkKan` and `kan⊢-pi` so domain uses `uB` under `pi reuse B C` are scaled by `scaleω`, closing affine/linear outer-variable duplication and drop smuggling through `coePi` while leaving `Data` domains (`u0s`), affine/linear domains, and `spec` mode unchanged.
- **Elixir mirror and grade checker (`lib/muro/check.ex`, `lib/muro/grade.ex`).** Mirrors `coe_pi_dom_uses/2` in `Muro.Check.check_kan/6` for `:reuse` kernel quantities (including `+`, `(ω, _)`, `([lo, ω], _)`, and finite reusable grades); adds `scale_kan_pi_dom/3` in `Muro.Grade.walk_kan/2` to scale non-empty domain uses to `:w` for reusable `Π` binders and by `1 + comp` for non-reusable binders across `coeFillDom` copies; and simplifies `kan_pi_grade/1` to return `{:grade, _, _}` directly so `match` predecessors preserve lower bounds uniformly.
- **CI publish ordering.** CI runs the `Hex and tag` (`publish`) job before Agda on `main` by adding `publish` to `agda`'s `needs` list while keeping `!cancelled()`, so Hex publishing and tagging take the runner first without skipping Agda on pull requests, manual runs, or failed `changes`, `elixir`, or `publish` jobs (`.github/workflows/ci.yml`, `test/muro_cli_test.exs`).
- **Tests, docs, pins, and digest (`test/muro_path_test.exs`, `test/muro_grade_test.exs`, `manual/limits.md`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds regression and positive coverage for outer affine, linear `%1`, `(1, ω)`, and finite reusable variables captured in reusable vs. affine/linear `Π` domains (including product domains, function variables, dependent codomains, and Agda-agreement refusal cases), reusable endpoint uses of affine/linear `Π` binders, finite-grade `(1, ω)` / `([0, 1], ω)` duplication and non-dependent `(2, 0)` / `([0, 2], 0)` coercion acceptance, and independent `kan_pi_grade` match-predecessor checks (`0` and `4` uses on grade `2` and `0` uses on `[1, ω]`); updates `manual/limits.md`, bumps package pins to 0.29.46, and regenerates `emit-examples.digest`.

## 0.29.45

Adds a general CEGAR/CEGIS synthesis procedure (`--on numeric`) to `mix muro.synth` (`lib/muro/synth/procedure/numeric.ex`, `lib/muro/synth/numeric/`) for environments with numeric states, guided by the [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) Feature Template Language, alongside a numeric CartPole box-abstraction book (`examples/rl_cartpole_numeric.muro`) and its unseeded synthesized and formally proved policy book (`examples/rl_cartpole_synth_policy.muro`) emitting a batched WGSL GPU policy kernel (`batchSynthPolicy.wgsl`).

- **General numeric CEGAR/CEGIS synthesis (`lib/muro/synth/procedure/numeric.ex`, `lib/muro/synth/numeric/`, `lib/muro/synth/procedure.ex`, `lib/muro/cli/synth.ex`, `lib/mix/tasks/muro.synth.ex`).** Adds `numeric` alongside `traces` under `--on` (auto-selected when an environment book provides `step`, `step-box`, `init-box`, `safe-box`, `num-dims`, and `get-dim`, while keeping `--on traces` unchanged for finite-state books). Validates the full numeric host interface including `InBoxAt`, generates normalized linear half-space comparisons over biased `Nat` state coordinates from generic templates (`Features`) with zero benchmark-specific logic or seeded rules, searches smallest `PredProg` and multi-action `PolicyProg` decision trees with concrete rollout counterexample feedback (`Cegis`), and verifies candidates via coarse-to-fine hyperplane-tightened KD-tree abstraction refinement (`Cegar`) using the environment's emitted `step` and `step-box` (`Host`) with branch-aware witness search and clean storage error handling via `Muro.Synth.Book.check/3`. Emits checked `.muro` policy books (`Book`) that deploy `eval survivor` / `eval-policy policy-prog` as `policy` (supporting proper subsets of declared actions via per-witnessed-action `AbsState` classes with `policy-factors-through-abs` rather than collapsing `absPolicy`, plus `synthPolicyU32` and `batchSynthPolicy` respecting `actToU32` when `std:gpu.muro` is imported) while marking all CEGAR tree-checking helpers and [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) abstraction/homomorphism proofs as erased `evidence` with zero axioms, zero holes, and zero `believe`.
- **CartPole numeric environment and synthesized policy (`examples/rl_cartpole_numeric.muro`, `examples/rl_cartpole_synth_policy.muro`).** Wraps the verbatim Q11 fixed-point CartPole dynamics from `examples/rl_cartpole.muro` on the 2D pole subsystem (`|theta| <= 429/2048` rad, `|theta_dot| <= 2200/2048` rad/s, normal Gymnasium pole reset range `[-102, 102]^2`) and formally proves `step-box-sound`, `safe-reward`, and `reward-le-max` with zero axioms. Without seeding `2*theta + theta_dot < 0`, `mix muro.synth examples/rl_cartpole_numeric.muro --on numeric --out examples/rl_cartpole_synth_policy.muro` synthesizes `if 2*x0 + x1 < 0 then actLeft else actRight`, builds a 176-leaf safe invariant KD-tree (210 refinements), deploys `eval survivor` as `policy`, emits `batchSynthPolicy.wgsl` respecting `actToU32` (validated with `naga`; 3,583,233 environment-steps/sec over 4096 parallel lanes for 500 steps on Vulkan, bit-exact with the Q11 CPU reference), and formally proves `policy-eq-eval-policy`, `cegar-init-covered`, `cegar-tree-valid`, `concrete-inv-safe`, `concrete-inv-step`, `concrete-inv-forever`, `concrete-init-survives`, `concrete-inv-return`, `concrete-init-return`, `concrete-init-horizon-return`, `concrete-init-dominates-all`, `concrete-init-dominates-sum`, `abs-section`, `policy-factors-through-abs`, `abs-reward-preserves`, `abs-homo-trans`, `abs-homo-reward`, `abs-homo-policy-correct`, `abs-homo-solve-eq`, `abs-homo-actionAt-eq`, `abs-homo-actionValue-bisim`, `q-coindHomo`, `lift-quotient-coindHomo`, `abs-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-is-top`, `abs-policy-cshrl-optimal`, `abs-policy-subsumes-partial-sum`, `abs-policy-dominates-all-policies`, `abs-policy-dominates-returns-sum`, `concrete-init-proj-safe`, `concrete-init-reward-matches-abs`, `synth-policy-nat-agrees`, `synth-policy-u32-no-overflow`, `synth-policy-u32-witness-agrees`, `batch-synth-policy-witness-agrees`, and `batch-synth-policy-lane`. Full 4D cart position boundedness (`|x| <= 4915/2048`) over `[-102, 102]^4` (empirically 2048/2048 Gymnasium 4D starts survive 500 steps on GPU), symbolic wrapping-U32-to-checked-U32 equivalence, and continuous-time float64 CartPole-v1 physics are outside the fixed-point Q11 proof scope.
- **Generality fixtures, tests, docs, pins, and digest (`test/fixtures/numeric_stabilizer.muro`, `test/fixtures/numeric_tri_action.muro`, `test/muro_synth_numeric_test.exs`, `test/muro_synth_numeric_gpu_test.exs`, `test/muro_synth_procedure_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `test/muro_cli_help_test.exs`, `test/emit_examples.exs`, `manual/synth.md`, `manual/examples.md`, `manual/for-agents.md`, `AGENTS.md`, `README.md`, `llms.txt`, `mix.exs`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds a 2D double-integrator stabilizer fixture and a 1D 3-action unstable regulator fixture (requiring all three actions via multi-action `PolicyProg`), end-to-end synthesis, proof-erasure, CartPole regeneration, `naga` validation, and live GPU rollout tests, parallelizes `Muro.EmitExamples.lines/1` for bit-exact digest checks within timeout, updates documentation and package pins to 0.29.43 (keeping `muro_visor` at 0.5.2 with `muro ~> 0.29.43`), and regenerates `emit-examples.digest`.

## 0.29.44

Routes `muro trace` (`lib/muro/trace.ex`) session conformance through protocol derivatives (`Muro.Deriv`), adds an incremental resumable Elixir API with safe validated JSON state persistence (`muro.trace.state/v1`), adds live line-by-line checking on standard input (`muro trace --live`), and adds a newcomer-friendly dependent-window worked example (`examples/window-trace.muro`).

- **Protocol-derivative session trace checking (`lib/muro/trace.ex`).** Replaces separate session-stepping logic in `Muro.Trace` with `Muro.Deriv` following `lib/muro/prefix.ex`'s three-way dispatch: finite protocols use `Muro.Deriv.delta/3`, closed guarded recursive protocols in the `DerivRec` fragment compile with `Muro.Deriv.elab_c/2` and `Muro.Deriv.load/1` and step with `Muro.Deriv.delta_rec/4`, and surface extensions (named continuations, parameterised session jumps, and guarded `rec` combined with dependent, evidence, indexed, or `case` heads) use `Muro.Deriv.expose_ext/6` and `Muro.Deriv.delta_ext/4` with lexical mu-frame restoration. Keeps affine `stop`, omitted optional NDJSON payloads on non-evidence/non-selecting actions, and choreographies (`Muro.Choreo.advance/2`) as explicit non-`Muro.Deriv` paths with no silent fallback after a derivative refusal. Reuses the same incremental derivative stepper for batch checking, live checking, and trace generation (`--generate`). Fixes three disagreements with the formally proved Agda model (`Muro.Prefix`, `Muro.Deriv`, `Muro.DerivRec`, `Muro.DerivAdeq`): evidence bounds `{w ≤ w}` resolve against the outer enclosing binder instead of self-shadowing, leading repeated `rec` binders (`rec X. rec X. send Nat X`) elaborate to a single guarded loop instead of failing with an unguarded-call error, and shadowed `rec` variables (`shadowS`) restore the binder's lexical mu-frame instead of leaking an inner binding. Also validates structured JSON payloads (`Vec`, pairs, records, and declared data constructors including bounded constructor fields) strictly through `Muro.Deriv` without swallowing decode errors or fabricating open vector witnesses, enforces canonical numeric and written arm labels, handles CRLF traces across batch and live modes, and formats completed `rec X. end` protocols as `end`.
- **Incremental resumable API, live mode, and validated state (`lib/muro/trace.ex`, `lib/muro/cli/trace.ex`, `lib/mix/tasks/muro.trace.ex`, `lib/muro/cli.ex`).** Extends `Muro.Trace` with `start/2`, `step/3`, `step_line/2`, `expected/2`, `remaining/2`, `done?/2`, `report/2`, `save/1`, `save_file/2`, `restore/3`, `restore_file/3`, `live/2`, and `state_schema/0`. Refusals and malformed lines leave checker state unchanged. Adds `muro trace SPEC.muro --live` (plain text and `--json` NDJSON) to read incoming messages from standard input, report each verdict and remaining protocol immediately, and flush before waiting for the next line, with `--complete`, coverage flags, and multiple interleaved instance ids. Adds `--save-state FILE` and `--load-state FILE` for both batch and live checking using the pure JSON schema `muro.trace.state/v1` (no unsafe deserialization), bound to the protocol by name, kind, and SHA-256 fingerprint and validated on restore by replaying every recorded event through the same stepper and cross-checking each instance snapshot.
- **Worked example, docs, tests, pins, and digest (`examples/window-trace.muro`, `manual/trace.md`, `manual/sessions.md`, `manual/examples.md`, `manual/fsm.md`, `manual/proofs.md`, `manual/limits.md`, `manual/for-agents.md`, `README.md`, `AGENTS.md`, `llms.txt`, `test/muro_trace_test.exs`, `test/muro_trace_deriv_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `test/fixtures/emit-examples.digest`).** Adds `examples/window-trace.muro` and a step-by-step dependent-window guide in `manual/trace.md` covering legal exchanges, refusals, saving and resuming, live mode, the incremental Elixir API, and the relation to emitted session steppers and `Muro.IR.Session.Migrate` (`muro.session.checkpoint/v1`), linked from `manual/sessions.md`, `manual/examples.md`, `manual/fsm.md`, and `README.md`. Adds comprehensive tests including real OS pipe live-flushing verification, split-save-restore equivalence at every split point across all engines, state validation rejections, and worked-example checks; records `examples/window-trace.muro` in the Bend refusal and IR-diff no-run lists; bumps package pins to 0.29.44 (keeping `muro_visor` at 0.5.2 with `muro ~> 0.29.44`); and regenerates `emit-examples.digest`.

## 0.29.43

Improves generated GnuCOBOL runtime speed and code size across delimiter scanning, TCO arena management, direct output-buffer concatenations, and packed paragraph calls in `lib/muro/emit/cobol.ex`. These emitter changes are verified by unit tests, generated-C inspections, differential `Muro.Run` and `cobc` execution tests, and an examples compile sweep, not formally proved.

- **Single-pass early-exit unrolled delimiter scanning (`lib/muro/emit/cobol.ex`).** Replaces the 4-byte unrolled `PERFORM UNTIL ... OR ...` loop followed by a re-scanning 1-byte tail loop in `memchr_lines` and `split_loop_views` with a shared single-pass `PERFORM FOREVER` / `EXIT PERFORM` 4-byte unrolled scanner (`view_scan_lines/4`) that advances directly to the matching byte on hit without re-testing already-checked bytes, while keeping exact bounds checks, short-slice handling (`< 4` bytes), first-match semantics, and scan reuse intact.
- **Skip TCO arena-GC compaction when only loop-exit paths allocate (`lib/muro/emit/cobol.ex`).** Adds `term_loop_alloc/7` in `analyze_arena/4` to distinguish allocations reachable on self-tail or mutual-tail recursive paths from exit-only allocations that run at most once per loop entry; omits `MK-GC-BUF`, mark/threshold variables, and `gc_compact_lines` when no looping path allocates, while preserving exact `scc_exit` and `scc_peak` arena bounds for the component and outer callers.
- **Deduplicate direct concatenation fallback and share caller output through tail helpers (`lib/muro/emit/cobol.ex`).** Replaces the duplicated `MK-ARENA` alias-fallback copy block in `bin_cat_direct_parts` with a single `copy_items_to_buf` sequence targeting `MK-VB` (bound to `MK-RET-P` when unaliased or a 4096-byte `MK-OUT-TMP` scratch buffer when aliased, copied back to the output buffer only when `MK-F` is non-zero). Propagates caller return buffers through closed tail-call subcomponents returning `Bytes`, `Slice`, or `String` via `BASED` linkage records (`MK-OUT-S` and `MK-OUT-T`), so multi-hop `:plain`, `:tco`, and `:mutual_tco` helpers write directly into the caller's external buffer without intermediate copies, while keeping non-tail callers and `outside_called` entries safe.
- **Direct `GO TO` calls and cascade inlining guards (`lib/muro/emit/cobol.ex`).** Plans direct `GO TO` transitions (`compute_packed_call_plan/10` with shared `packed_call_info/1` ignoring replaced `ws_trim` IR bodies) for closed `direct_out` tail chains (ending in `GOBACK`), non-internally-called packed entry points, and single-caller tail-only internal paragraphs (returning straight to the root caller's `P-F<root>-X` exit paragraph, upgrading `:plain` `PERFORM` roots to `PERFORM THRU`), reducing GnuCOBOL `PERFORM` indirect return jumps. Threads running caller size `csz` through `inline_term`/`inline_list`, weights multi-part concatenations and delimiter scans in `ir_size`, and caps multi-caller medium-helper expansion (`@inline_multi_budget 180`) to avoid cascade `.text` bloat across multi-arm callers.
- **32-bit scalar-count scratch and emitter cleanups (`lib/muro/emit/cobol.ex`).** Accumulates `String` Unicode scalar counts in a 32-bit `MK-C` (`BINARY-LONG UNSIGNED`) scratch register across `bin_cat_direct_parts`, `bin_cat_parts`, `bin_cat_lit_and_view`, and `bin_cat_two_views` to eliminate `cob_move` on scalar-count stores, removes unnecessary `need_views`/`need_arena` mutations in the static `const_len > 4096` trap branch of `bin_cat_parts`, and passes `tail: false` (restoring `tail`) in the multiply-by-1 fast paths of `comp_small_mul_lit` and `comp_u64_mul_lit`.
- **Tests, pins, and digest (`test/muro_emit_cobol_test.exs`, `test/muro_emit_cobol_live_test.exs`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds unit, `cobc -C`, and live differential `cobc` (`-O2`, `-O2 -fstatic-call`, and `-debug`) tests for all changes (including 5000-iteration GC compaction stress, multi-entry aliased `MK-OUT-S`/`MK-OUT-T`, UTF-8 scalar counts, `by_ptr` tail `GO TO`, `PERFORM THRU` single-caller returns, `ws_trim` single-paragraph `PERFORM`, and guarded multi-arm shared helpers); updates package pins to 0.29.42 (keeping `muro_visor` at 0.5.2 with `muro ~> 0.29.42`); and regenerates `emit-examples.digest`.

## 0.29.42

Proves a Rust lowering core in Muro and emits the verified translator (`Muro.Lower.RustVerified`). `examples/lower-rust-verified/rust-core.muro` proves that evaluating the integer and `Option` Rust subset and evaluating the translated Muro term agree, while `muro lower --from rust` continues to use the existing Elixir Rust lowerer. The committed emitted module (`lib/muro/lower/rust_verified/rust_core.ex`) matches a fresh emit of `rust-core.muro`.

- **Verified Rust lowering core and adapter (`examples/lower-rust-verified/rust-core.muro`, `lib/muro/lower/rust_verified.ex`, `lib/muro/lower/rust_verified/rust_core.ex`, `manual/lower-rust-verified.md`).** Implements fuel-free big-step evaluators (`eval-rust`, `eval-target`), the syntax-tree translator (`translate-expr`, `translate-fn`, `lower-pprog`), and formally proved semantic preservation evidence (`preserve-expr`, `rust-lowering-preserves-semantics`, `preserve-fn`, `lower-pexpr-preserves-semantics`). Tracks a parallel `TyEnv` during adaptation and resolves `let` bindings and `match` scrutinees through `RustCore.resolve_pexpr/3` and `RustCore.infer_rust/2`, failing closed when a scrutinee type cannot be determined so every arm, nested or-pattern alternative, and `Option` sub-pattern is validated (suffix, sign, width range, shape, and no binding or-patterns including `Some(None)`) before any arm or alternative is dropped, while keeping `bool` and `()` scrutinee match rejection. Adds `pCheckArm` to `PExpr` in `rust-core.muro` so every live integer match arm not emitted into `pMatchInt` (dropped uncovered literal arms and dropped default arms after nested wildcard-or flattening) and every extra `Option` arm not emitted into `pMatchOpt`/`pMatchOptRev` remain inside `PProg` and are verified by `RustCore.lower_pprog/1` before dead-arm erasure, with bidirectional expected-type propagation, shadowed `None` local-variable resolution, and fail-closed adapter catch-alls. Flattens wildcard-or catch-alls (`_ | 0`, `0 | _`) without type-checking unreachable later arms while skipping later integer arms already covered by a one-level or expansion (`(0 | _) | 1`). Promotes trailing `return expr;` statements across function bodies, `if` branches, and `match` arms while rejecting ill-typed and non-tail `return` expressions; enforces unit typing on `let () = rhs;` bindings in both the adapter and `RustCore` while preserving block scrutinee type recovery; and infers unsuffixed integer literal receivers on `wrapping_*` and `checked_*` from the method argument across unannotated `let` bindings, expression statements, and `match` scrutinees.
- **Go data names in source order (`lib/muro/emit/go_pure.ex`, `lib/muro/emit/go_repr.ex`).** Walks data declarations in source order when claiming Go identifiers so a data type and constructor that camel-case to the same name keep stable suffixes across OTP versions.
- **Tests, docs, pins, and digest (`test/muro_lower_rust_verified_test.exs`, `test/support/rust_544_reference.ex`, `test/muro_emit_bend_live_test.exs`, `manual/examples.md`, `manual/index.md`, `manual/manifest.yml`, `llms.txt`, `mix.exs`, `README.md`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Verifies `rust-core.muro`, fresh emit parity against the committed Elixir module, and agreement with the reference Rust lowerer; updates package pins to 0.29.42 and regenerates `emit-examples.digest`.

## 0.29.41

Adds walled set-quotients (`Quot A R`, `qcls`, `qeq`, `qsquash`, `qind`) to the `spec` and `evidence` kernel with full `--safe --without-K` Agda metatheory and Elixir mirror, standard-library quotient combinators in `lib/muro/std/path.muro`, and an axiom-free finite-multiset priority-queue example (`examples/path_quot_bag.muro`).

- **Agda kernel, soundness, wall, consistency, and positivity (`agda/Muro/`).** Adds `quot`, `qcls`, `qeq`, `qsquash`, and `qind` across `Syntax`, `Subst`, `SubstLemmas`, `Reduction`, `Convert`, `Judgement`, `Typing`, `Wall`, `Wall.Mode`, `Wall.Frag`, `Consistency`, `Pos`, `Frag`, `Productive`, `Productive.Whnf`, `Check`, `Soundness`, `Soundness.Cubical`, `Soundness.Conv`, `Soundness.Views`, `IR/*`, `Beam`, `Agree`, `Descent*`, `Spine`, `Tag`, `WfData`, and `WordLink` (all `--safe --without-K`). Enforces the mode wall (`Quot A R` in `spec` only; `qcls`, `qeq`, `qsquash`, and `qind` refused in `run`), excludes `Quot` from `Kan` (`coe` across `Quot` refused), requires absence of recursive data types in both `A` and `R` under positivity checking, normalizes the path line with `viewQuot` before strengthening in `⇐-qsquash`, projects `qeq` and `qsquash` endpoints in `Check.bdry` (`bdryQeq-sound`, `bdryQsquash-sound`), and proves parallel-reduction confluence, preservation, progress, and mode-wall and soundness theorems.
- **Elixir checker, grade walker, parser, tools, and emitters (`lib/muro/`).** Mirrors `Quot`, `qcls`, `qeq`, `qsquash`, and `qind` across `ast.ex`, `parser.ex`, `words.ex`, `subst.ex`, `check.ex`, `grade.ex`, `agree.ex`, `ir.ex`, `repr.ex`, `print.ex`, `fill.ex`, `fill/enum.ex`, `mutate.ex`, `lsp/analyze.ex`, `emit/mbi.ex`, and `emit/wgsl.ex`, preserving erased quotient arguments across emission and refusing un-erased quotient terms in MBI.
- **Standard library, worked example, docs, tests, pins, and digest (`lib/muro/std/path.muro`, `examples/path_quot_bag.muro`, `manual/`, `test/`, `mix.exs`, `ui/`, `README.md`, `llms.txt`, `AGENTS.md`, `test/fixtures/emit-examples.digest`).** Extends `std:path.muro` with `hasPropPaths`, `propPathsIsSet`, `propPathsPathIsSet`, `applyIsSet`, `quotEqPath`, `quotPathIsProp`, `quotIsSet`, `qrec`, `qrec_path`, `qrec_qeq`, `quotMap`, `quotMap2`, `quotIndPath`, and `quotIndPath2` (constructing dependent path squares via Cartesian `hcom` without requiring `coe` on `Quot`). Adds `examples/path_quot_bag.muro` defining finite multisets `Bag B := Quot (List B) (Perm B)` with `bagCons`, `bagTruncLength`, `bagAppend`, dependent `qind` laws (`bagAppend-nil-r`, `bagAppend-assoc`, `bagAppend-comm`), and priority-queue multiset homomorphisms (`pq-insert-bag`, `pq-merge-bag`, `pq-merge-bag-comm`). Updates manual documentation (`manual/grammar.md`, `manual/library.md`, `manual/limits.md`, `manual/proofs.md`, `manual/wall.md`, `manual/extending.md`), adds unit, grade, tooling, and compiled-Agda agreement tests in `test/muro_path_test.exs`, records the Bend refusal for `examples/path_quot_bag.muro` in `test/muro_emit_bend_live_test.exs`, updates package pins to 0.29.41 (keeping `muro_visor` at 0.5.2 with `muro ~> 0.29.41`), and regenerates `emit-examples.digest`.

## 0.29.40

Adds a batched GPU InvertedPendulum environment modeled on MuJoCo / Gymnasium InvertedPendulum-v5 (`examples/rl_inverted_pendulum.muro`), a [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) optimality proof book for the published Synthex 3-bit policy (`examples/rl_inverted_pendulum_policy.muro`), and a constructive Reals and F32/Q11 error-bound layer (`examples/rl_inverted_pendulum_reals.muro`), emitting 44 SoA WGSL compute kernels (35 `U32`-output environment, reward-code, and policy kernels, 2 `F32`-output reward kernels, and 7 `F32` Synthex policy kernels) with zero axioms, zero postulates, zero holes, zero `F32` identity, and structural recursion plus productive guarded coinduction only.

- **Batched GPU fixed-point InvertedPendulum (`examples/rl_inverted_pendulum.muro`, `manual/examples.md`).** Models the MuJoCo `inverted_pendulum.xml` / Gymnasium InvertedPendulum-v5 cart-pole parameters (cart capsule mass 10.47197551 kg, pole capsule mass 5.01858536 kg, half pole length 0.3 m, pole transverse inertia 0.18874907 kg*m^2, gravity 9.81 m/s^2, joint damping 1.0 N*s/m and 1.0 N*m*s/rad, motor gear 100, control force in `[-3, 3]`, slider rail `[-1, 1]` m, `dt = 0.02` s, `frame_skip = 2`, conservative angle threshold `TH_TH = 409/2048 ~= 0.199707 rad <= 0.2 rad`, horizon 1000 steps) in Q11 biased `U32` fixed-point arithmetic (`S = 2048`, `BIAS = 1048576`) using division-free Taylor2 integration and 1-step Neumann inertia-matrix reciprocal. Documents all deviations from MuJoCo (fixed-point Q11, Taylor2 vs. float64 RK4 with empirical 1-step residuals `< 1.2e-3 m` position and `< 2.3e-3 rad` angle over `|x| <= 0.5, |theta| <= 0.18, |x_dot| <= 2, |theta_dot| <= 2`, symmetric pole capsule omitting the 0.001 m lateral offset, rigid rail clamp with outward velocity zeroing vs. soft contact constraints, conservative `409/2048` angle bound, deterministic origin reset with external reset noise, and both active state reward `stepRewardExact` / `batchRewards` and Gymnasium v5 post-step healthy reward `stepRewardV5Exact` / `batchHealthyRewards`) and out-of-range action behavior (discrete GPU action codes `a >= 8` apply zero force `BIAS`; continuous force inputs outside `[-3, 3]` clamp to `[-6144, +6144]`). Emits 37 SoA WGSL compute kernels (35 `U32`-output and 2 `F32`-output reward kernels) and formally proves with zero axioms: Taylor and reciprocal bounds (`sin-mag-bounded`, `cos-mag-bounded`, `denom-positive`, `denom-nonzero`, `inv-ratio-bounded`, `cos-taylor-rem-bound`, `sin-taylor-rem-bound`, `inv-ratio-rem-bound`), state bounds preserved or episode terminates (`step-survive-valid`, `step-preserves-bounds-or-done`, `step-next-in-envelope`, `done-absorbing-exact`), absence of `U32`/`U64` overflow and underflow via `wlink` on `addc`/`subc`/`mulc` across `fpAdd`, `fpSub`, `fpFromSignMag`, trig/reciprocal ops, all 24 active substep 1/2 multiplications, and all 14 `policyU32` operations including all `subi` ops (`biased-add-no-overflow`, `biased-sub-no-overflow`, `fp-from-sign-mag-no-overflow`, `sin-corr-le-m`, `trig-ops-no-overflow-u32`, `step-muls-no-overflow-u32`, `policy-sums-no-overflow-u32`, `thd-sq-no-overflow-u32`, `thd-sq-no-overflow-u64`), binary done and bounded rewards (`step-done-binary-exact`, `step-done-binary-u32`, `step-reward-bounded-exact`, `step-reward-v5-bounded-exact`, `v5-reward-eq-active-when-upright`), termination within 1000 steps under every policy (`horizon-terminates`, `horizon-1000-done`), and per-lane agreement of every batched `U32` WGSL kernel and composed batch step with the single-environment functions (`batch-reset-lane`, `batch-policy-lane`, `batch-step-lane`, `batch-closed-loop-lane`, `batch-reward-code-lane`, `batch-healthy-reward-code-lane`, `batch-reward-exact-lane`, using length-synchronizing `vecSync` formally proved equal to identity by `vecSync-id`).
- **Formally proved [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) optimal Synthex 3-bit policy (`examples/rl_inverted_pendulum_policy.muro`, `manual/examples.md`).** Encodes the exact published Synthex 3-bit InvertedPendulum-v5 policy (`https://synthex.fit/showcase`, strict `< 0` comparisons with ties going to bit 0; empirical float64 showcase score 1000/1000) directly without using the Finder and formally proves with zero axioms: exact biased-`Nat` (`sVal`/`ltNatBool`) policy correspondence and tie-breaking (`policy-origin-act0`, `bit0-tie-zero`, `bit1a-tie-zero`, `bit1b-tie-zero`, `bit2-tie-zero`, `bit0-biased-exact`, `bit1a-biased-exact`, `bit1b-biased-exact`, `bit2-biased-exact`, `policy-biased-exact` equating `policyExact` to the biased `Nat` formulas mirrored by `policyU32` on `|x| <= 65536, |th| <= 32768, |xd| <= 262144, |thd| <= 65536`, and `batch-policy-agrees-exact` equating GPU `batchPolicy` to `policyU32` at `U32`), symbolic infinite-horizon zero-drift 4D invariance across both Phase A and Phase B of `ZeroDriftOrbit4D` (50,904 concrete start states: `zero-drift-step2-A/B`, `zero-drift-never-falls-phaseA`, `zero-drift-never-falls-phaseB`, `zero-drift-never-falls`, `zero-drift-survives-1000`) and 1000-step 4D survival plus concrete coinductive trajectory dominance over every concrete policy on `OrbitRegion4D` (56,600 concrete start states) under both active and Gymnasium v5 healthy rewards (`orbit-4d-survives-1000`, `concrete-zero-drift-return-1000`, `concrete-zero-drift-dominates-all`, `concrete-orbit-return-1000`, `concrete-orbit-dominates-all`, `concrete-orbit-v5-return-1000`, `concrete-orbit-v5-dominates-all`), direct checked 1000-step `U32` rollouts from the origin and four extreme `+-0.01` Gymnasium reset corners certifying `done = 0` at step 999, `done = 1` and `physFailedU32 = 0` (upright) at step 1000, and `U32` done persistence (`stepPolicyU32-done-persists`, `rolloutU32N-done-persists`, `u32-done-zero-prefix`, `u32-origin-survives-999`, `u32-origin-1000-done`, `u32-corner-pppp/mmmm/pmpm/mpmp-survives-999`), a 144-state finite 4D abstraction `AbsState` mirroring `CSHRL.Core.Abstraction` (`StateAbstraction`, `abs-section`, `policy-factors-through-abs`, `abs-reward-preserves`), [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) coinductive homomorphism and survival optimality over all 8 actions through the quotient survival MDP `QState` (`q-coindHomo`, `abs-homo-trans`, `abs-homo-reward`, `abs-homo-solve-eq`, `abs-homo-value-bisim`, `abs-homo-actionValue-bisim`, `lift-quotient-coindHomo`, `abs-coindHomo`, `abs-restricted-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-cshrl-optimal`, `abs-policy-dominates-all-policies`, `abs-policy-1000-return`), and sound concrete transfer (`concrete-zero-drift-proj-qsafe`, `concrete-orbit-proj-qsafe`, `concrete-orbit-reward-matches-abs`, `concrete-orbit-v5-reward-matches-abs`).
- **Constructive Reals and F32/Q11 error bounds for InvertedPendulum (`examples/rl_inverted_pendulum_reals.muro`, `manual/examples.md`).** Defines signed rationals `QR`, signed constructive Cauchy reals (`CauchyS`, `EvSReal`, `NearS`, `AbsLeS`, `proj_ok_s`, `holdF32`), and 7 runnable `F32` Synthex 3-bit policy WGSL kernels (`batchF32ThM2Thd`, `batchF32Bit0`, `batchF32XdM2Thd`, `batchF32Bit1a`, `batchF32Bit1b`, `batchF32EightThPThd`, `batchF32Bit2`, composed into `batchPolicyF32` and formally proved per-lane at `U32` via `batch-policy-f32-lane` with zero `F32` identity). Formally proves with zero axioms: error propagation across all 4 Synthex linear forms (`dist-l0`, `dist-l1a`, `dist-l1b`, `dist-l2`, `absle-l0/l1a/l1b/l2-s`), Real+F32 policy margin lemmas (`real-f32-policy-margin-l0/l1a/l1b/l2-lt/gt`), Real+Q11 policy margin lemmas (`policy-margin-bit0/bit1a/bit1b/bit2-lt/gt`, `policy-margin-3bit`, `policy-margin-q11-quant` with margins `8/4096`, `9/4096`, `10/4096`, `10/4096`, `policy-margin-obs-3bit`), honest deadzone witnesses (`deadzone-b0/b1/b2-disagree`, `deadzone-agree-origin`), exact rounding bounds for all 12 Q11 physics constants and 8 action forces (`err-const-*`, `err-action-force`), trig and Neumann reciprocal error bounds (`sin-q11-err`, `cos-q11-err`, `invRatio-q11-err`), interior no-rail-hit discharge for 1 substep on `|xQ| <= 1800/2048` (`no-rail-hit-of-interior`) and for a full 2-substep step on `|xQ| <= 1638/2048` when both substep states lie in `OpBoxQ11` (`no-rail-hit-step-of-interior`), perturbed and same-state 1-step (`frame_skip = 2`) error bounds against the stated Real Taylor2 model (`substep-err-perturbed`, `substep-err-same-state`, `step-err-perturbed`, `step-err-same-state`: `|dx'| <= 1271e-6 m`, `|dth'| <= 1409e-6 rad`, `|dxd'| <= 4144e-6 m/s`, `|dthd'| <= 11535e-6 rad/s`), multi-step tracking recurrence outside the deadzone (`errStepIP`, `errAfter`, `multistep-tracking-step`, `multistep-tracking-err`), and the per-lane GPU batch summary link (`batch-ip-reals-link` linking `batchPolicyF32` to `policyF32`, `batchPolicy` to `policyU32`, and `batchClosedLoopStep` to `stepStateU32` with `policyU32`). Continuous-time MuJoCo RK4 physics, soft contact constraints, the 0.001 m lateral pole offset, symbolic 1000-step survival over all of `[-0.01, 0.01]^4` outside `OrbitRegion4D` and the 5 checked U32 rollouts, and tight 1000-step Real tracking across deadzone crossings are explicitly not formally proved; the showcase score of 1000/1000 is an empirical float64 result.
- **Tests, pins, and digest (`test/muro_rl_inverted_pendulum_test.exs`, `test/muro_rl_inverted_pendulum_reals_test.exs`, `test/muro_rl_inverted_pendulum_gpu_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `test/fixtures/emit-examples.digest`).** Checks all three books with zero axioms, validates all 44 emitted WGSL shaders with naga, verifies `Muro.IR.Eval` CPU reference agreement, float64 RK4 1-step residuals, out-of-range actions, proof erasure on emitted code, and live GPU (`wgpu` / Vulkan) execution across 4096 parallel environments for 1000 steps (4,096,000 environment-steps) matching the Q11 CPU reference bit-for-bit alongside all 7 `F32` policy kernels, updates package pins to 0.29.40, and regenerates `emit-examples.digest`.

## 0.29.39

Improves generated GnuCOBOL code speed and fixes a cached-scan invalidation bug across plain internal `PERFORM` calls in `lib/muro/emit/cobol.ex`. These emitter changes are verified by unit tests, differential `Muro.Run` and before/after `cobc` execution tests, and generated-C inspections, not formally proved.

- **Direct constant-length literal copies in `bin_cat_parts` (`lib/muro/emit/cobol.ex`).** Copies non-empty compile-time byte and string literals directly into `MK-ARENA` (and into fixed destination buffers in recursive programs) with constant-length `MOVE` statements instead of materializing runtime slice views and variable-length `memcpy` calls, while keeping compile-time literal bounds, 4096-byte runtime capacity traps, empty-part handling, and UTF-8 scalar count tracking intact.
- **4-byte unrolled delimiter scanning in `memchr_lines` and `split_loop_views` (`lib/muro/emit/cobol.ex`).** Scans 4 bytes per iteration when the remaining slice length is at least 4 (guarded to avoid unsigned underflow and out-of-bounds reads), followed by the existing 1-byte tail loop so the first matching delimiter is always returned and slices ending at or near buffer boundaries remain in bounds under `cobc -debug`.
- **Direct export into return buffers for top-level `bytesCat` and `strCat` (`lib/muro/emit/cobol.ex`).** For standalone and unshared packed exported runs returning `Bytes`, `Slice`, or `String` with a tail concatenation, copies pieces directly into `RET-B` (or the packed linkage return slot) instead of building in `MK-ARENA` and copying a second time in `export_abi_lines`; when the run has slice-bearing parameters, guards against caller-side buffer aliasing using `MK-RET-P`/`MK-RET-PR` with a fallback through `MK-ARENA`.
- **Zero `cob_move` in `comp_bsub` and `U64` arithmetic (`lib/muro/emit/cobol.ex`).** Overlays `MK-U-R` (`MK-U-LO` and `MK-U-HI`) on `MK-U` so values already bounded below 2^32 (or 2^31 for `cob_add_u64`/`cob_sub_u64`) extract or add/subtract their low 32 bits as `MK-U-LO + MK-U-HI` without calling `cob_move`, preserving exact behavior on both little-endian and big-endian hosts.
- **Caller-owned scan offsets and `forget_param_scans` on every `PERFORM` (`lib/muro/emit/cobol.ex`).** Invalidates callee parameter slots and non-caller-owned cached scans on every internal `PERFORM` (including `:plain` paragraphs) and stores reused `:til` scan offsets written to callee parameter slots in caller-owned `U32` temps, preventing transitive callees from clobbering cached `sliceUntil` lengths before a later `sliceAfter`.
- **`U32` and `U8` shift-add literal multiplication (`lib/muro/emit/cobol.ex`).** Lowers literal `U32` and `U8` multiplications (and constant-folds two-literal unsigned multiplications) to inline `MK-I`/`MK-J` and `MK-Q`/`MK-W` addition chains with exact modulo 2^32 and 2^8 wrapping and no `cob_mul` calls, while preserving strict evaluation of potentially trapping operands multiplied by 0.
- **Tests, pins, and digest (`test/muro_emit_cobol_test.exs`, `test/muro_emit_cobol_live_test.exs`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds unit, `cobc -C` codegen, and live differential `cobc` (`-O2`, `-O2 -fstatic-call`, and `-debug`) tests covering all six improvements, caller buffer aliasing, boundary lengths, numeric boundaries, and a `forget_param_scans` regression test; updates package pins to 0.29.39 (keeping `muro_visor` at 0.5.2 with `muro ~> 0.29.39`); and regenerates `emit-examples.digest`.

## 0.29.38

Makes the running Elixir checker compute the same protocol derivatives formally proved in Agda (`Muro.Deriv` and `Muro.DerivRec`), uses them to decide `prefix` evidence in `lib/muro/prefix.ex`, and cross-checks the Elixir implementation against the compiled Agda reference in CI (`make agda-agree`).

- **Elixir protocol derivative mirror and `prefix` checker (`lib/muro/deriv.ex`, `lib/muro/prefix.ex`).** Adds `Muro.Deriv` mirroring `agda/Muro/Prefix.agda` and `agda/Muro/Deriv.agda` across all 12 finite `Proto` constructors (`end`, `send`, `recv`, `choose`, `branch`, `dsend`, `drecv`, `esend`, `erecv`, `isend`, `irecv`, and `pcase`, including index substitution into vector lengths and evidence bounds with lexical shadowing, `fits?` over declared data and bounded constructor fields, immediate `pcase (byVal y)` resolution, duality, and syntactic positions) and mirroring `agda/Muro/Rec.agda` and `agda/Muro/DerivRec.agda` for guarded recursive protocols (`elab_c`, `compile_c`, `load`, `load_s`, `delta_rec`, `delta_rec_star`, `accept_rec?`, `closure_rec`, and `dual_table`). Routes `Muro.Prefix` through `Muro.Deriv.delta/3` on finite protocols, `Muro.Deriv.load/1` + `Muro.Deriv.delta_rec/4` on closed guarded recursive protocols in the `DerivRec` fragment, and `Muro.Deriv.expose_ext/6` + `Muro.Deriv.delta_ext/4` with lexical mu-frame restoration on extended surface protocols (named continuations, numeric `--backend c` positions, and guarded `rec` combined with dependent, evidence, indexed, or `case` heads). Fixes four demonstrated disagreements with the formally proved Agda model: received `Nat` values now instantiate later evidence bounds and `Vec` lengths, immediate `case` on `Bit` and evidence-bounded `Nat` resolves, shadowed `rec` variables restore the binder's lexical mu-frame, and prefix move values are checked as closed values. Preserves refusal diagnostics and existing behavior for uninstantiated variable bounds, `byRun`/`bySplit` resting continuations, named continuations, and numeric positions.
- **Compiled-Agda cross-check in CI (`agda/Muro/Agree/Deriv.agda`, `agda/Muro/Agree/DerivRec.agda`, `scripts/agda-agree/Main.agda`, `lib/muro/agree/deriv.ex`, `lib/mix/tasks/muro.agree.ex`, `Makefile`).** Adds `--safe --without-K` S-expression harnesses `Muro.Agree.Deriv` (no `--guardedness`, with general theorems `onDeriv-just`, `onDeriv-nothing`, `onDeriv-leg`, `onDeriv-refuse`) and `Muro.Agree.DerivRec` (`--guardedness`, with `onDerivRec-ill`, `onDerivRec-ok`, `onDerivRec-none`, `onDerivRec-leg`, `onDerivRec-refuse`). Extends the single `agda/_build/agree/Main` binary with `--deriv` and `--deriv-rec` modes so CI reuses the existing `agda-agree` build without adding redundant Agda builds. Adds `mix muro.agree --deriv` (invoked by `make agda-agree`), cross-checking 4,155 finite queries (exhaustive core enumeration up to size 4, multi-step words, all 12 `Proto` constructors, composite payloads, shadowing, illegal moves, and duals), 1,372 recursive queries (exhaustive `SExp` up to size 3, size-4 `mu`-rooted loops, multi-round loops, shadowing, inert slots, ill-formed unguarded/free terms, and duals), and 11 end-to-end surface `.muro` prefix books, comparing exact canonical residuals, compiled slot tables, and acceptance verdicts.
- **Docs, tests, pins, and digest (`manual/sessions.md`, `manual/limits.md`, `manual/proofs.md`, `manual/extending.md`, `manual/for-agents.md`, `manual/examples.md`, `README.md`, `test/muro_deriv_test.exs`, `test/muro_prefix_test.exs`, `test/muro_agree_deriv_test.exs`, `test/muro_agda_plan_test.exs`, `test/fixtures/emit-examples.digest`).** Updates manual pages and `README.md` to state what is formally proved in Agda, what is implemented in Elixir and cross-checked in CI, and what remains open (guarded `rec` combined with dependent, evidence, indexed, or `case` heads in `Muro.DerivRec`, named continuations, evaluation of `byRun`/`bySplit`, numeric positions, and formal proof/extraction of the Elixir mirror); updates package pins to 0.29.38 (keeping `muro_visor` at 0.5.2 with `muro ~> 0.29.38`); and regenerates `emit-examples.digest`.

## 0.29.37

Closes an affine/linear binder duplication hole in `checkKan` across `coe` over `Π` types (`coePiUse` / `coe_pi_use`), enforces finite computational grade upper bounds on `Π` binders inside `Muro.Grade.walk_kan`, and updates tests, pins, and `emit-examples.digest`.

- **Agda kernel and soundness (`agda/Muro/Env.agda`, `agda/Muro/Check.agda`, `agda/Muro/Judgement.agda`, `agda/Muro/Soundness/Cubical.agda`, `agda/Muro/Typing.agda`, `agda/Muro/Reduction.agda`).** Adds `coePiUse` in `Muro.Env` and threads it through `checkKan`, `kan⊢-pi`, `kan-pi-sound`, `kan⊢→Kan`, and `forget-kan` (`--safe --without-K`) so `coePi`'s call use of the `Π` binder combines with any computational use in the codomain's `PathP` endpoints before `checkBound`, refusing affine binder duplication under `coe` over `Π`; cleans up extraneous parentheses in `coeDevView` in `Muro.Reduction`.
- **Elixir mirror and grade checker (`lib/muro/check.ex`, `lib/muro/grade.ex`).** Mirrors `coe_pi_use/3` in `check_kan/6` so non-dependent linear (`%1`) and grade-1 `Π` types are accepted natively via `check_bound` while affine and linear binder duplication in `PathP` endpoints under `coe` over `Π` is refused; adds `constrain_kan_pi/2` and tightens `kan_pi_grade/1` in `Muro.Grade` so finite computational grade upper bounds on `Π` binders under `coe` cannot be exceeded by `PathP` endpoint uses or leak `ω` into `match` predecessors.
- **Tests, pins, and digest (`test/muro_path_test.exs`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Adds regression coverage for affine/linear `Π` binder duplication under `coe` (including an Agda-agreement refusal case), reusable and `spec` dependent `Π` coercions, and finite vs. unbounded computational grades on `Π` binders under `coe`; bumps package pins to 0.29.37 and regenerates `emit-examples.digest`.

## 0.29.36

Adds constructive trigonometry (`examples/real_trig.muro`) and a constructive Reals and F32/Q11 error-bound layer for CartPole (`examples/rl_cartpole_reals.muro`) on top of `examples/rl_cartpole.muro` and `examples/rl_cartpole_policy.muro`, emitting 18 SoA WGSL compute kernels with explicit absolute error bounds, rational enclosures, and `<` comparisons with zero `F32` identity, zero axioms, zero postulates, zero holes, and structural recursion only.

- **Constructive trigonometry (`examples/real_trig.muro`, `manual/examples.md`).** Imports `examples/exact_reals.muro` (reusing `real_proj.muro`, `Q`, `Near`, `EvReal`, `proj_ok`, `Rq`, and `Iv`) and constructs alternating Taylor `cos`/`sin` on `|x| <= 1` (`cosSum`, `sinSum`) with proved Lagrange remainder brackets (`alt-trap`, `cos-taylor2-bracket`, `sin-taylor3-bracket`, `cos-taylor2-rem-scale`, `sin-taylor3-rem-scale`), refinable `Rq`/`Iv` enclosures (`cosAt`, `sinAt`) with ordering, nesting, and shrinking dyadic width bounds (`cos-bracket-ordered`, `cos-bracket-nested`, `cos-bracket-width`, `cos-tail-in-bracket`, and `sin-*`), dyadic Cauchy witnesses (`cosEvReal`, `sinEvReal`), and erased `F32` projections (`cos-proj-ok`, `sin-proj-ok`, `holdCosF32`, `holdSinF32`).
- **Constructive Reals and F32/Q11 error bounds for CartPole (`examples/rl_cartpole_reals.muro`, `manual/examples.md`).** Imports `examples/rl_cartpole_policy.muro`, defines signed rationals `QR`, signed constructive Cauchy reals (`CauchyS`, `EvSReal`, `NearS`, `AbsLeS`, `proj_ok_s`, `holdF32`), and the 18th WGSL kernel `batchPolicyF32` (`policyF32`, proved per-lane at `U32` via `batch-policy-f32-lane` with zero `F32` identity), and proves with zero axioms: per-operation error propagation and Lipschitz bounds (`dist-add`, `dist-sub`, `dist-lincomb-2-1`, `abs-mul-bound`, `dist-mul`, `dist-sq`, `dist-recip`, `neumann-recip-err`, `sin-poly-lipschitz`, `cos-poly-lipschitz`), Policy Margin Lemmas for Real+F32 (`real-f32-policy-margin-lt/gt` on the rational reading `qsig` carried beside erased `F32`) and Real+Q11 (`policy-margin-lt/gt`, `policy-margin-q11-quant` with `eps = 3/4096`, `policy-margin-biased-u32-lt/gt`, `policy-margin-obs-lt/gt`), deadzone witnesses (`deadzone-disagree-neg`, `deadzone-disagree-zero`, `deadzone-agree-origin`), exact rounding bounds for all 9 Q11 constants (`err-const-*`) and trig/reciprocal errors (`sin/cos/invD-q11-err-pole/valid`), 1-step perturbed and same-state CartPole-v1 error bounds (`step-err-perturbed-pole`, `step-err-same-state-pole`, `step-err-same-state-pole-full`, `step-err-same-state-valid`), multi-step tracking recurrence outside the deadzone (`errStepPole`, `errAfter`, `multistep-tracking-step`, `multistep-tracking-err`), the deadzone-robust infinite-horizon Real pole invariant `RealPoleInv` (`|theta| <= 25/128 ~= 11.19 deg < 12 deg`, `|2*theta + theta_dot| <= 25/64`, `real-pole-inv-step`, `real-pole-inv-forever`, `q11-policy-satisfies-deadzone`, `real-gym-reset-in-pole-inv`), the uniform infinite-horizon closed-loop pole tube (`closed-loop-pole-tube-forever`), and the GPU batch bridge (`batch-cartpole-reals-link`).
- **Visor cluster-shift and layout test speedups (`ui/lib/muro_visor/draw.ex`, `ui/lib/muro_visor/pack.ex`, `ui/test/layout_test.exs`).** Defers the cluster title-band vertical offset to `Pack.arrange/3` so cluster edges shift once, skips `occupied/1` when there are no cross-cluster edges, and uses a single-pass sorted sweep, cached layer range boxes, largest-first scheduling, and parallel determinism checks for large books in `MuroVisor.LayoutTest` while keeping bit-for-bit identical layouts.
- **Tests, pins, and digest (`test/muro_real_trig_test.exs`, `test/muro_rl_cartpole_reals_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `test/fixtures/emit-examples.digest`).** Checks both new books with zero axioms, validates all 18 emitted WGSL shaders with naga and WGSL identifier checks (including `batchPolicyF32`), updates package pins to 0.29.36, and regenerates `emit-examples.digest`.

## 0.29.35

Completes Cartesian `Kan` fibrancy and `coe` reduction for dependent path types (`PathP`) and propositional truncations (`Trunc`), makes `checkKan` mode- and use-aware across `PathP` endpoints and `Π` binders, and proves `isSet` and Kraus-Hedberg theorems axiom-free in `std:path.muro`.

- **Agda formalization (`agda/Muro/`).** Extends `Kan` fibrancy (`kan-pathP`, `kan-trunc`) and `coe` reduction (`coePathP`, `coeTrunc`) with zero new `Tm` constructors across `Muro.Check`, `Muro.Consistency`, `Muro.Convert`, `Muro.Data`, `Muro.Frag`, `Muro.Judgement`, `Muro.Productive.Whnf`, `Muro.Reduction`, `Muro.Soundness`, `Muro.Soundness.Conv`, `Muro.Soundness.Cubical`, `Muro.Subst`, `Muro.SubstLemmas`, `Muro.Typing`, and `Muro.Wall` (`--safe --without-K`). Proves renaming/substitution/instantiation commutativity, complete-development confluence (`dev`), deterministic small-step reduction, progress, subject reduction (`pres-coe-pathP`, `pres-coe-trunc`, `pres-coe-pi`), and full checker soundness (`kan-sound`, `allKanEnds`). Makes `checkKan` mode- and use-aware: checks `PathP` endpoints in the enclosing mode (combining endpoint uses with `combineAlt`) and refuses erased `Π` binders `Π (-x : B) → C`, closing an erased-variable resurrection hole on `coe`.
- **Elixir mirror and grade checker (`lib/muro/subst.ex`, `lib/muro/check.ex`, `lib/muro/grade.ex`).** Mirrors `coe_pathp`, `trunc_prop_tm`, `coe_trunc`, `whnf_coe_opp`, and mode/use-aware `check_kan` in Elixir; treats linear (`%1`) and grade-1 `Π` binders as affine in `check_kan` so coercing non-dependent linear or grade-1 functions is accepted while reusable and duplicate uses in `PathP` endpoints remain refused; and extends `Muro.Grade` with a `walk_kan` pass (pushing `:absent` for `coe`'s interval binder in `under_kan` and inheriting `:reuse` and `:linear` kernel binders in `pred_grade`) so computational uses and `match` predecessors in `PathP` endpoints inside `coe` stay aligned with `gamma` alongside `:spec` type mentions.
- **Standard library, example, and manual (`lib/muro/std/path.muro`, `examples/path_funext.muro`, `manual/library.md`, `manual/limits.md`).** Adds axiom-free, strictly affine combinators polymorphic over `-A : Type` to `std:path.muro`: `transP_sym_r`, `shiftP`, `singlPath`, `shiftP_inv`, `pairPath`, `pairPath2`, `isContr`, `isSet`, `propIsSet`, `emptyIsSet`, `truncIsSet`, `constPathAt`, `constPathIsSet`, and `truncPathIsSet`; adds judgmental `coe` computations across `PathP`, `Trunc`, and nested `Trunc (PathP ...)` plus `truncIsSet` 2-paths to `examples/path_funext.muro`; and updates `manual/library.md` and `manual/limits.md`.
- **Tests, pins, and digest (`test/muro_path_test.exs`, `test/muro_grade_test.exs`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Covers forward and reverse (`coe i1 i0`) coercion on `PathP` and `Trunc`, genuinely dependent 2D `PathP` fibers, `coe` on `Trunc` applied to `tsquash` (closed and open), isolated erased-endpoint and mode/use/descent refusals in `check_kan`, linear `%1` and graded binders interacting with `coe` over `Π` and `PathP` (including `Nat` and `Opt` matches and nested binding forms inside `coe` `PathP` endpoints, plus reusable and linear kernel binder inheritance in `pred_grade`), and instantiations of the new `std:path.muro` combinators; updates package pins to 0.29.35 and regenerates `emit-examples.digest`.

## 0.29.34

Adds a batched GPU CartPole environment with Q11 biased fixed-point dynamics (`examples/rl_cartpole.muro`) and a policy proof book for the Synthex CSHRL Boolean policy (`examples/rl_cartpole_policy.muro`), both emitted to WGSL with the existing WGSL backend so batched policy selection and environment stepping run on the GPU.

- **Batched GPU fixed-point CartPole (`examples/rl_cartpole.muro`, `manual/examples.md`).** Implements the Barto, Sutton and Anderson (1983) / Gymnasium CartPole-v1 equations (gravity 9.8, cart mass 1.0, pole mass 0.1, half pole length 0.5, force 10.0, Euler step tau 0.02, thresholds |x| <= 2.4 and |theta| <= 12 deg, reward +1 per active step, 500-step horizon) in Q11 biased `U32` fixed-point arithmetic (scale `S = 2048`, `BIAS = 1048576`, zero at `1048576`, actions 0 = left -10 N, 1 = right +10 N, out-of-range actions `a >= 2` apply zero force 0 N) with polynomial approximations `sin(th) ~= th - th^3/6`, `cos(th) ~= 1 - th^2/2`, and 1-step Neumann reciprocal `1/denom(th) ~= (66/41)*(1 - (3/41)*(1 - cos^2(th)))` eliminating runtime division. Emits 17 SoA WGSL compute kernels (`batchInitConst`, `batchInitFpZero`, `batchInitZeroU32`, `batchPolicy`, `batchCentrifugal`, `batchTemp`, `batchThetaAcc`, `batchPoleReaction`, `batchXAcc`, `batchStepDelta`, `batchFpAdd`, `batchNextStep`, `batchPhysFailed`, `batchNextDone`, `batchOrDone`, `batchRewardCodes`, `batchRewards`). Proves with zero axioms, postulates, or holes: Taylor and reciprocal remainder bounds (`sin-mag-bounded`, `cos-mag-bounded`, `inv-denom-bounded`, `sin-taylor-rem-bound`, `cos-taylor-rem-bound`, `inv-denom-rem-bound`), nonzero denominator (`denom-positive`, `denom-nonzero`), state bounds preserved or episode terminates (`step-survive-valid`, `step-preserves-bounds-or-done`, `step-next-in-envelope`, `done-absorbing-exact`), no overflow under the active envelope (`biased-add-no-overflow`, `step-muls-no-overflow-u32`, `policy-sum-no-overflow-u32`, `thd-sq-no-overflow-u64` via `wlink`), termination within 500 steps under every policy (`horizon-terminates`, `horizon-500-done`), and per-lane agreement of every batched WGSL kernel with the single-environment `U32` step and policy (`batch-reset-lane`, `batch-policy-lane`, `batch-step-lane`, `batch-reward-code-lane`, `batch-reward-exact-lane`). F32-level lane equality for `batchRewards` (`Vec F32 n`) is not proved because Muro's kernel does not define identity on `F32`; symbolic no-overflow proofs connect checked `addc`/`subc`/`mulc` via `wlink`, while WGSL kernels use the matching wrapping `U32` formulas tied by closed-point `refl` equations and CPU/GPU tests.
- **CSH-RL Synthex Boolean policy proofs (`examples/rl_cartpole_policy.muro`).** Encodes the exact Synthex CSHRL Boolean policy (`2 * theta + theta_dot < 0 ? 0 (Left) : 1 (Right)`, tie at 0 going to 1 Right; exact on the Q11 lattice and matching the real-valued predicate everywhere outside `|2*theta_r + theta_dot_r| <= 3/4096`) and proves with zero axioms: exact policy characterization (`policy-tie-right`, `policy-zero-surface-right`, `policy-biased-exact`, `batch-policy-agrees-exact`), a symbolic infinite-horizon pole invariant `PoleInv` (`|theta| <= 380/2048 ~= 10.63 deg`, `|2*theta + theta_dot| <= 750/2048`) covering the full Gymnasium `[-0.05, 0.05]` pole reset range (`pole-invariant-step`, `pole-invariant-forever`, `pole-invariant-no-angle-fail`, `gym-reset-in-pole-inv`), full 4D 500-step survival and concrete closed-loop coinductive trajectory dominance over every concrete policy on `OrbitRegion4D` (4,664,800 concrete 4D start states) and `ZeroDriftSlice4D` (9,823 zero-drift start states) (`orbit-4d-survives-500`, `concrete-orbit-return-500`, `concrete-orbit-dominates-all`, `zero-drift-step2`, `zero-drift-survives-500`, `concrete-zero-drift-dominates-all`), direct checked 500-step `U32` rollouts from the origin and four extreme `+-0.05` Gymnasium reset corners (`u32-origin-survives-499`, `u32-origin-500-done`, `u32-corner-*-survives-499`), a 512-state finite 4D bin abstraction `AbsState` mirroring `CSHRL.Core.Abstraction` (`StateAbstraction`, `project`, `embed`, `abs-section`, `policy-factors-through-abs`, `abs-reward-preserves`), CSH-RL homomorphism and coinductive survival optimality through the quotient survival MDP `QState` (`q-coindHomo`, `abs-homo-trans`, `abs-homo-reward`, `lift-quotient-coindHomo`, `abs-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-cshrl-optimal`, `abs-policy-dominates-all-policies`, `abs-policy-500-return`), and sound concrete transfer (`concrete-pole-proj-safe`, `concrete-orbit-proj-qsafe`, `concrete-orbit-reward-matches-abs`). Cart-position boundedness across the full `[-0.05, 0.05]^4` reset box and outside `OrbitRegion4D`/`ZeroDriftSlice4D`/checked corners remains unproved symbolically; the 500/500 Gymnasium CartPole-v1 score of the Synthex showcase is an empirical float64 result, while the Muro proofs apply to the fixed-point Q11 environment.
- **Visor layered layout performance (`ui/lib/muro_visor/draw.ex`, `ui/lib/muro_visor/pack.ex`, `ui/test/layout_test.exs`, `ui/test/rank_shift_test.exs`).** Replaces the quadratic `disjoint_shift/2` difference-array double loop with a linear two-pointer sweep over merged forbidden intervals and merged port runs (preserving exact shift equivalence), removes quadratic dummy-layer list appends, `track_table/4` `Enum.at` lookups, and `port_at` scans, replaces repeated `Regex` SVG path parsing/shifting with direct binary scanners and O(1) endpoint extraction, computes track anchors directly from routed polylines with a single-pass bounding box in `lift/1`, and avoids redundant path re-parsing in `MuroVisor.LayoutTest` so `muro_visor` checks large books such as `examples/rl_cartpole_policy.muro` and `examples/bmssp.muro` well within the 180s test timeout with bit-for-bit identical layouts.
- **Tests, pins, and digest (`test/muro_rl_cartpole_test.exs`, `test/muro_rl_cartpole_gpu_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `test/fixtures/emit-examples.digest`).** Checks both books with zero axioms, validates all 17 emitted WGSL shaders with naga and WGSL identifier checks, verifies `Muro.IR.Eval` CPU reference agreement (including float64 1-step accuracy and out-of-range actions `a >= 2`), tests emitted Elixir 500-step rollouts while confirming zero `spec`/`evidence` leak, runs a live GPU (`wgpu` / Vulkan) test across 4096 parallel environments for 500 steps (2,048,000 environment-steps) verified bit-for-bit against the Q11 CPU reference, updates package pins to 0.29.34, and regenerates `emit-examples.digest`.

## 0.29.33

`muro lower --from beam` models process monitors, links, `trap_exit`, explicit exits, `terminate/2`, caller PIDs from `handle_call/3` `From`, client exits and crashes, and opt-in server crash propagation for both Erlang `gen_server` and Elixir `GenServer` modules. This is bounded model checking of the lowered terms, not a proof.

- **BEAM term universe and atomic world ops (`lib/muro/beam/runtime.muro`, `lib/muro/beam/lower.ex`).** Adds opaque `b_ref` and `b_pid` values to `BVal` (preserving Erlang term order `int < atom < ref < pid < tuple < map < nil < cons`, with `is_pid/1` and `is_reference/1` returning `true` and `is_tuple/1` returning `false`) and adds `b_op` to `BStep` so process primitives (`monitor`, `demonitor`, `link`, `unlink`, `process_flag`, `exit/1`, `exit/2`, `whereis`, `Process.whereis`, `is_process_alive`) lower through CPS continuations and run atomically inside the explorer without yielding a turn. Preserves accumulated `cast`, `send`, and `send_after` effects alongside `b_err` across `b_fx_pair`, `b_seq_fx`, `b_bind_step_fx`, `b_unpair_step`, and CPS error paths so effects executed before a runtime error are never dropped under `may_crash: true`. Adds `beam_terminate` lowering when `terminate/2` is defined, passes `caller_pid` to `beam_handle_call` when `handle_call/3` uses `From`, allows non-recursive helpers to call world primitives, and refuses `GenServer.call/2` inside `terminate/2` and world primitives inside recursive helpers or guards.
- **Core Erlang reader and `From` support (`lib/muro/beam/reader.ex`).** Accepts user-defined `terminate/2` while continuing to skip Elixir `use GenServer` boilerplate `terminate/2` and refusing `handle_continue/2` and `format_status/1,2`. Models only the caller PID from `handle_call/3` `From` (head or body `{Pid, _UnusedTag}` destructuring and `element(1, From)` / `elem(from, 0)`), while refusing any use of the reply tag, `gen_server:reply/2`, returning `From`, non-2-tuple destructuring, or other guard uses of `From`. Accepts `erlang:monitor/2`, `Process.monitor/1`, `demonitor/1,2`, `link/1`, `unlink/1`, `process_flag(:trap_exit, Bool)` / `Process.flag(:trap_exit, bool)`, `exit/1`, `exit/2` / `Process.exit/2`, `whereis/1`, `Process.whereis/1`, `is_process_alive/1`, `Process.alive?/1`, `is_pid/1`, and `is_reference/1`, while refusing `monitor/3`, `Process.monitor/2`, non-`:process` monitors, `process_flag/3`, non-`:trap_exit` flags, `make_ref/0`, `error/1`, and `throw/1`.
- **Explorer semantics and client specs (`lib/muro/beam/world.ex`, `lib/muro/beam/spec.ex`, `lib/muro/beam/explorer.ex`).** Adds `:exit`, `{:exit, reason}`, `:crash`, `{:crash, reason}` (refusing `:normal`), `{:exit_signal, reason}`, `{:exit_signal, server, reason}`, `expect_exit: pattern` on calls, Erlang term-order predicate comparisons (`<`, `<=`, `>`, `>=`, `min`, `max`) over opaque PIDs and references, and optional `may_crash: true` (default `false`) per server or at top level for single-server specs. Delivers `{:DOWN, ref, :process, obj, reason}` (including immediate `:noproc` on dead PIDs or dead/missing registered names, `{Name, :nonode@nohost}` for registered names, self-monitors, double monitors, and `demonitor` `[:flush]` / `[:info]`), models links and `trap_exit` (normal vs non-normal exits, cascading kills, `link(dead_pid)` `:noproc` behavior, `exit(:kill)` vs `exit(pid, :kill)`, `exit(self(), :normal)`), runs `terminate/2` on `{:stop, ...}`, `exit/1`, and `may_crash` crashes while skipping it on external `:kill` and untrapped link exits, skips `{:stop, reason, reply, state}` reply delivery when `terminate/2` is killed by an uncatchable exit signal while delivering it on caught `exit/1` and `may_crash` errors, exits `may_crash: true` server callers with `{:normal, {GenServer, :call, [target, msg]}}` when a called server stops `:normal` without replying so untrapped linked peers die, resolves callers blocked on killed or mid-resume servers cleanly, keeps callback errors as violations unless `may_crash: true` (with `"overflow"` always remaining a violation), refuses sending/calling/casting/timing client PIDs, and preserves `Muro.Beam.Explorer` for pure one-server modules and hot upgrades.
- **Core Erlang semantics (`core-erlang/fragment.muro`, `core-erlang/semantics.muro`, `manual/core-erlang.md`, `test/muro_core_erlang_test.exs`).** Extends `bind_cong` and all `BVal` pattern matches in the Core Erlang subset semantics with the `b_ref` and `b_pid` constructors, adds `u_is_pid` and `u_is_ref` to `UOp` and `apply_uop`, and adds closed `refl` checks for `b_pid` and `b_ref` predicates and `case` matching.
- **Tests, docs, pins, and digest (`test/muro_beam_monitors_test.exs`, `test/muro_beam_test.exs`, `test/muro_beam_upgrade_test.exs`, `manual/beam.md`, `lib/muro/cli/lower.ex`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Covers Erlang and Elixir passing cases, counterexamples, refusals, `--print-muro` round-trip checking, and live BEAM VM agreement tests; updates `manual/beam.md` and CLI help; bumps version pins to 0.29.33 and regenerates `emit-examples.digest`.

## 0.29.32

Adds a batched GPU reinforcement learning gridworld environment (`examples/rl_grid.muro`) and a policy book proved optimal under CSH-RL (`examples/rl_grid_policy.muro`), both emitted to WGSL with the existing WGSL backend so batched policy evaluation and environment stepping run on the GPU.

- **Batched GPU RL gridworld (`examples/rl_grid.muro`, `manual/examples.md`).** Implements a deterministic 4x4 gridworld MDP with walls (cells 1, 5, 11, 13), an absorbing goal (cell 15, reward 0), step reward -1, four actions (up, down, left, right, with out-of-range actions `a >= 4` leaving the state unchanged), a general `StepOut S R` pure step function extensible to continuous F32 state vectors, and length-typed batched GPU kernels (`batchNextStates`, `batchRewards` in `F32`, `batchRewardCodes` in `U32`, `batchDones`, `batchInitStart`) plus `batchRewardsExact` (`Vec Reward n`). Proves with zero axioms that valid states stay in bounds and outside walls for every valid `Action` (0 to 3) (`step-preserves-valid`, `batch-next-preserves-valid`), rewards stay bounded in `[-1, 0]` (`step-reward-bounded`), the goal is absorbing (`goal-absorbing-state`, `goal-absorbing-reward`, `goal-absorbing-done`, `goal-absorbing-step`), done flags are binary (`step-done-binary`), and batched lanes agree with the single-environment step and start state (`batch-next-lane`, `batch-done-lane`, `batch-reward-lane` at the `Reward` level, `batch-reward-code-lane` at the `U32` GPU kernel level via `step-reward-code-agrees`, and `batch-init-lane` via `ggen-lane`). F32-level lane equality for `batchRewards` (`Vec F32 n`) is not proved because Muro's kernel does not define identity on `F32`.
- **CSH-RL optimal GPU policy (`examples/rl_grid_policy.muro`).** Computes the policy table from `dijkstra` (`examples/dijkstra.muro`) over the 23-edge reversed transition graph and emits the batched GPU kernel `batchPolicy` proved bit-for-bit equal to the Dijkstra policy (`policy-u32-is-dijkstra`, `batch-policy-lane`). Mirrors CSH-RL's coinductive stream dominance, dominance equivalence between coinductive and pointwise dominance (`dom-to-pointwise`, `pointwise-to-dom`), `CoindHomo`, `CoinductiveHomomorphism`, and quotient MDP homomorphism in Muro with zero axioms, postulates, or holes: proves `q-coindHomo` and `q-value-is-neg-dist` on the distance-to-goal quotient MDP, proves transition preservation (`homo-trans`), reward preservation (`homo-reward`), value and action-value stream bisimulation (`homo-value-bisim`, `homo-actionValue-bisim`), and lifts `CoindHomo` through the homomorphism (`lift-quotient-coindHomo`, `grid-coindHomo`, `restricted-coindHomo`, `policy-cshrl-optimal`, `policy-subsumes-partial-sum`, `policy-dominates-all-policies`), plus `grid-value-is-neg-dist` and shortest-path optimality via `dijkstra-optimal-le` (`policy-reaches-goal`, `no-faster-policy`).
- **Tests, pins, and digest (`test/muro_rl_grid_test.exs`, `test/muro_rl_grid_gpu_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/muro_ir_diff_test.exs`, `test/fixtures/emit-examples.digest`).** Checks both books with zero axioms, validates all emitted WGSL shaders with naga and WGSL identifier checks, verifies CPU (`Muro.IR.Eval` and emitted Elixir exercising `envStep` and `stepRewardU32` while checking every `spec` and `evidence` declaration is omitted) and live GPU (`wgpu` / Vulkan across batch sizes up to 4096 parallel environments) rollouts reach the goal in exact shortest-path steps from every valid start state, covers out-of-range actions (`a >= 4`) on the batch kernels, updates package pins to 0.29.32, and regenerates `emit-examples.digest`.

## 0.29.31

Adds walled propositional truncation (`Trunc A`, `tinc a`, `tsquash x y r`, and `trec A B h f e`) inside `spec` and `evidence`, with no axioms and no leakage into `run` code. `Trunc A` is a `spec`-only type former whose inhabitants are squashed to propositions by `tsquash` and eliminated into any proposition `B` via `trec`; all four forms are refused in `run` mode and erased on emit.

- **Agda formalization (`agda/Muro/`).** Extends `Muro.Syntax`, `Muro.Subst`, `Muro.Reduction`, `Muro.Convert`, `Muro.Check`, `Muro.Typing`, `Muro.Wall`, `Muro.Wall.Mode`, `Muro.Wall.Frag`, `Muro.Consistency`, `Muro.Pos`, `Muro.Descent`, `Muro.DescentAccept`, `Muro.Productive`, `Muro.Beam`, `Muro.IR`, `Muro.IR.Closures`, and `Muro.Agree` (`--safe --without-K`) with `trunc`, `tinc`, `tsquash`, and `trec`. Proves confluence (`tri-tsquash`, `tri-trec`), `Trunc` injectivity (`≈-trunc-inj`), subject reduction (`pres⁰`), closed-evidence progress and consistency (`trec-canon`, `Empty-nf`, `Empty-nf⊨`), mode-wall separation (`no-run-tinc`, `no-run-tsquash`, `no-run-trec`, `sh-trunc`), Kan exclusion (refusing `coe` on `Trunc`), `isCopy`/`isData` exclusion, strict positivity checks (`absentD`), and Beam/IR erasure.
- **Elixir compiler, tooling, and agreement mirror (`lib/muro/`).** Mirrors `Trunc`, `tinc`, `tsquash`, and `trec` across lexer, parser, AST, substitution (`is_prop_ty/1`), checker, grade checker, printer (fixing parenthesization of `:arrow` and `:prod` under `:app`), `Muro.Agree` s-expression serializer, `Muro.IR`, `Muro.Repr`, `Muro.Emit.Mbi`, `Muro.Emit.Wgsl` (short-circuiting `{:trunc, _}` in `value_free/3` and `seal/3`), `Muro.Explore`, `Muro.Fill`, `Muro.Mutate`, and `Muro.Lsp`.
- **Standard library, example, and manual (`lib/muro/std/path.muro`, `examples/path_funext.muro`, `manual/`).** Adds `isProp`, `emptyIsProp`, `truncEmpty`, `truncIsProp`, `truncMap`, `truncBind`, `truncJoin`, and `truncPair` to `std:path.muro`; extends `examples/path_funext.muro` with `Trunc` functoriality and squashing examples; and documents propositional truncation in `manual/grammar.md`, `manual/limits.md`, `manual/library.md`, `manual/wall.md`, `manual/proofs.md`, and `manual/extending.md`.
- **Tests, pins, and digest (`test/muro_path_test.exs`, `mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`).** Covers judgmental computation, boundary projection under `λ (i : I) → ...`, `Print.term` round-trips, mode-wall/Kan/positivity/descent/copy/non-proposition/affinity refusals, graded binders, `repr` over erased `Trunc` fields, `Muro.IR`, `Muro.Emit`, `Muro.Emit.Mbi`, `Muro.Emit.Wgsl`, `Muro.Mutate`, `Muro.Fill`, `Muro.Explore`, `Muro.Lsp`, and compiled-Agda agreement; bumps package pins to 0.29.31 and regenerates `emit-examples.digest`.

## 0.29.30

`--backend wgsl` emits `gfold2`, a sequential per-lane fold of two `F32` vectors, and the C, Rust, Zig, JavaScript, Go, and Elixir CPU backends lower `gfold2` to plain nested loops with the same `j` order and `Muro.F32` bit semantics.

- **Fold (`lib/muro/std/gpu.muro`, `lib/muro/emit/wgsl.ex`).** `gfold2` starts each lane at `zero` and applies `step(xs[i], ys[i], xs[j], ys[j], acc)` for `j` from 0 through `n - 1`, in that order. The length is erased and the host reads it from the buffer. The shader keeps the element binding layout and writes only `out[muro_ix]`. A one-argument lambda in the step, including under an operator, and a pair `let` in the step, is a WGSL `let`, so the right hand side is computed once. Sibling lets take distinct names, and each use reads the let that binder owns. A binder that would hide a predeclared WGSL name or a reserved word is freshened, so the loop can still call `min`, `max`, `select`, `bitcast`, and `inverseSqrt`. A fully applied curried lambda is a sequence of lets. Each argument of that spine is compiled in the environment outside those binders, and the body is compiled inside them. A later argument that mentions a name an earlier binder shadows reads the outer binding, the same word a named helper receives. A continuation, where that argument sits inside the earlier lambda, is a different term and reads the let. A raw lambda in `zero` is refused. Element kernels still inline a pair `let`. This is not a monoid and not a tree. `greduce` and `gscan` of `F32` stay refused. A storage name that is a WGSL keyword, such as `as`, is emitted as `buf_as`. A plain name such as `xs` stays `xs`. A `buf_` spelling that collides with another storage binding is freshened (`as` beside `buf_as` is `buf_as` and `buf_as_1`). A storage name that is a predeclared WGSL name is freshened the same way. Scalar uniform fields that would share a spelling are freshened in source order against each other and against `n` and the padding names, and each scalar reads its own word. The host keeps source parameter names, except that duplicate, colliding, underscore, or Rust-reserved parameter names are freshened. Passing one vector as both inputs binds that buffer once. `agda/Muro/Gpu.agda` is unchanged. The fold is tested, not extracted.
- **Portable CPU lowering of `gfold2` (`lib/muro/emit/gfold2.ex`, `lib/muro/emit/f32_refuse.ex`, `lib/muro/ir.ex`, `lib/muro/ir/share.ex`, `lib/muro/ir/loop.ex`, `lib/muro/ir/rep.ex`, `lib/muro/ir/anf.ex`, `lib/muro/ir/check.ex`, `lib/muro/emit/rust.ex`, `lib/muro/emit/c.ex`, `lib/muro/emit/zig.ex`, `lib/muro/emit/js.ex`, `lib/muro/emit/go.ex`, `lib/muro/emit/go_pure.ex`, `lib/muro/emit.ex`, `test/muro_emit_gfold2_cpu_test.exs`).** Recognizes `gfold2` runs and lowers them on C, Rust, Zig, JavaScript, Go, and Elixir to nested loops over `i` and `j` from 0 through `n - 1` (with output length tags from `min(len(xs), len(ys))` across all six backends), inlining non-recursive scalar helpers, curried applied lambdas, pair `let` bindings, and `WBool` matches with capture-avoiding alpha-renaming. Each backend emits `F32` helpers matching the `Muro.F32` bit reference (canonical NaN `0x7FC00000`, bit-level `fneg`, signed-zero `fmin` and `fmax`, and binary64-rounded `frsqrt`; C uses a standalone integer binary64 square root with no `<math.h>` or `-lm`), reserves or freshens generated loop and helper identifiers against user names, drops unused `let` bindings and out-of-range shift operands consistently, and handles `{:gfold2, plan}` bodies across IR passes so non-`gfold2` runs can call `gfold2` runs. `run internal` helpers used only by `gfold2` runs are omitted from standalone output, while other F32 operator runs, type-only F32 runs, and backends without CPU `gfold2` lowering (`haskell`, `v`, `lean`, `rattle`, `cobol`, `nif`, `python`, `bend`, `asm`, and `mbi`) keep their existing refusals. Covers emit, native compilation and execution across all six CPU backends, bit-exact agreement with `Muro.IR.Eval` and `Muro.F32`, non-`gfold2` callers, word operations, identifier collisions, carried exported helpers, and refusal behavior.
- **Manual (`manual/gpu.md`, `manual/library.md`, `manual/machine.md`, `manual/rust.md`, `manual/c.md`, `manual/zig.md`, `manual/javascript.md`, `manual/elixir.md`, `manual/go.md`).** The combinator list, the F32 fragment, the `wgsl` and CPU backend rows, and the six CPU backend pages document `gfold2` lowering and the backends that continue to refuse it.
- **Pins and digest** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`). The package pin is 0.29.30. `emit-examples.digest` is regenerated for the headers carrying 0.29.30 and for the extra refused runs a book imports from `std:gpu.muro`.

## 0.29.29

Hardens kernel descent, constructor-telescope checking, and bare-stream productivity in `Muro.Check`, making `Muro.DescentWF`'s lexicographic call-graph well-foundedness theorems unconditional.

- **Non-leading `nextArg` clearing and unconditional `BlockCall` well-foundedness (`agda/Muro/Check.agda`, `agda/Muro/Agree/Fast.agda`, `agda/Muro/Soundness.agda`, `agda/Muro/Soundness/F32.agda`, `agda/Muro/Wall/Frag.agda`, `agda/Muro/Descent.agda`, `agda/Muro/DescentAccept.agda`, `agda/Muro/DescentWF.agda`, `lib/muro/check.ex`).** Clears `RecSt.nextArg` (`next_arg`) across every non-leading checked subterm (`clearNext` / `clear_next`) and uses `extRec rs false false` on inferred `λ` abstractions so only consecutive leading checked `λ` binders of a definition body step `nextArg` to bind `recOk`. Updates `Muro.Agree.Fast` (`allOkWith`, `checkAtWith`, `allOkWith-≡`) to mirror `check′` directly while preserving `checkSigFast-≡`. Removes `BlockLeadLams`, `leadLams`, and `hasLam` from `Muro.DescentWF`: `blockCall-lex<`, `blockCall-acc`, `blockCall-wf`, `accepted-block-wf`, `accepted-block-frag-wf`, `accepted-component-wf`, `accepted-component-frag-wf`, `accepted-single-wf`, and `accepted-single-frag-wf` now hold unconditionally, and `nonLeadLam-refused` and `boomSig-refused` verify that `checkSig!` rejects both the looping callback witness and the closed `Empty`-evidence callback exploit. Evaluation termination, head and strong normalisation, `Empty-evid`, `[self]` component derivation from non-mutuality, and tying descent into `checkSig-sound` remain unproved.
- **Syntactic constructor-telescope `Π` check (`lib/muro/check.ex`).** Aligns Elixir `check_tel_pos` with `check_ctor_fields`, `drop_pis`, `absent_tel?`, `pi_count`, and `wrap_tel` by requiring every constructor field binder to be a syntactic `Π` rather than unfolding `Π` binders hidden behind definition aliases, while continuing to unfold field domain types in `field_pos?` and non-`Π` target aliases at the end of the telescope.
- **Bare-stream productivity under `data` `match` arms (`lib/muro/check.ex`, `test/muro_check_test.exs`).** Extends `gamma` with instantiated constructor field telescopes in `seed_walk` on `:mdata` (`seed_data_arms`) and runs `seed_walk` once on the closed body in `check_nu` before `check_nu_body` peels leading binders, so bare-stream `unfold` expressions inside fieldful `data` `match` arms are type-inferred and checked by `bare_tail`.

## 0.29.28

`--backend v` preserves ground `Opt` payload layouts on direct match scrutinees, prevents fallback `wnone` placeholders from overwriting learned generic type parameters, and handles shadowed duplicate binders in pair opens (`let (x, x) = e in body`).

- **`Opt` match expectations and `wnone` fallback learning (`lib/muro/emit/v_pure.ex`, `lib/muro/ir.ex`).** Preserves ground `Opt` payload layouts on direct match scrutinees and infers concrete variable, call, and `wsome` arm layouts without letting fallback `wnone` placeholders override them; reports fallback `wnone` as `{:opt, :fallback}` so `learn_tparam/4` never overwrites a real `Opt` type parameter learned from another constructor argument; starts the second pass of `emit_con_parts/5` from the initial emitter state so discarded first-pass state does not leak; updates the `word_some_image/3` pair-payload comment in `lib/muro/ir.ex`.
- **Duplicate pair-open binders (`lib/muro/emit/v_pure.ex`).** Treats the shadowed first binder in `let (x, x) = e in body` as unused in `letp_scrut_expect/5`, nested `demand_lays/5`, and `emit_letp/7` so `fill_scrut_lay/3` fills the unused first half cleanly.
- **Tests, pins, and digest (`test/muro_emit_v_test.exs`, `test/muro_emit_v_live_test.exs`, `test/fixtures/emit-examples.digest`).** Adds regression coverage for `Opt` match expectations, `wnone` type-parameter learning, and duplicate pair-open binders, updates package pins to 0.29.28, and regenerates `emit-examples.digest`.

## 0.29.27

The Elixir backend compiles matches whose scrutinee is itself a `Nat` match (`case ... end`) without producing invalid `case case ... end do` syntax, and keeps `Nat` matching on integer predecessor subtraction when `FoldFast` lowers nested cases.

- **Parenthesized case scrutinees (`lib/muro/emit.ex`).** Wraps emitted `case ... end` scrutinees in parentheses across `mdata`, `matom`, `mwbool`, `mopt`, `mnat`, `ieq`, and unboxed-tail matches so matching directly on the result of a `Nat` match compiles cleanly as valid Elixir.
- **FoldFast nested cases and `Nat` matches (`lib/muro/emit/fold_fast.ex`).** Declines `:nat` matches (both tagged 4-tuple and untagged 3-tuple IR) so `Muro.Emit` emits integer matching with predecessor subtraction, and parenthesizes nested `case` scrutinees emitted by `FoldFast`.
- **Tests, pins, and digest (`test/muro_emit_nat_test.exs`, `test/muro_emit_fold_fast_test.exs`, `test/muro_run_test.exs`, `test/fixtures/emit-examples.digest`).** Covers matching on the result of a `Nat` match (including `muro run`, `ieq`, and `FoldFast` nested cases), updates package pins to 0.29.27, and regenerates `emit-examples.digest`.

## 0.29.26

`--backend asm` (Cortex-M0 Thumb) lowers multi-constructor and recursive boxed `data`, pairs (`A × B`), polymorphic 64-bit slots (`:opaque`), and pinned `Nat` library operations (`compare`, `max`, `min`, `minus`) in both the register-allocating (`AsmSel`) and slot-based (`AsmProto`) lowerings, enabling `examples/tsort.muro` (as well as `examples/list.muro`, `examples/maybe.muro`, `examples/pair.muro`, `examples/tree.muro`, and other boxed-data books) to emit, assemble with `arm-none-eabi-as`, and run under `qemu-system-arm`.

- **Zero-heap preservation.** Books whose runs stay in the zero-heap protocol fragment emit unchanged assembly with no arena and no `muro_alloc`. Books whose runs stay in the Peano `Nat` fragment emit unchanged assembly and keep the existing Peano arena: they emit no `muro_alloc` and no `arena_lim`. Under `--asm-skip-unsupported`, the emitter stays zero-heap whenever no kept source run requires heap mode. A run that fits the zero-heap image but not the heap image is skipped with the heap image's refusal, and a kept caller is refused with that same `asm:scope` text.
- **Arena-backed boxed data, pairs, and polymorphic slots.** When a book uses multi-constructor or recursive boxed `data`, pairs, or `:opaque` slots, every boxed `data` type (up to 256 constructors, all live fields) and every pair becomes a one-word pointer. Nullary boxed constructors live in static 4-byte `.rodata` `.word <tag>` labels (`muro_ctor_<Data>_<ctor>`). Fieldful constructors allocate `4 + 4 * field_words` bytes via `muro_alloc` (word 0 is the 0-based tag, live fields packed in sequential 32-bit words starting at offset 4). Pairs allocate 16 bytes for two 64-bit slots (`fst` at `+0..+7`, `snd` at `+8..+15`). Polymorphic `:opaque` slots use two words (zero-extending 1-word values, storing 2-word register values verbatim). When `muro_alloc` is referenced, the file emits a default 8 KiB `.bss` arena and exports `muro_alloc` (rounds sizes up to 4-byte alignment, lazily initializes on first use, traps via `muro_trap` on exhaustion or overflow), `muro_reset`, and `muro_arena_init(ptr, size)` (switches to a host-supplied 4-byte-aligned buffer; traps on null, misaligned `ptr`, or wrap). All three helpers preserve `r4` through `r11` and work with `--asm-prefix`.
- **Pinned `Nat` operations.** Pinned library `max`, `min`, `minus` (`std:le.muro`), and `compare` (`std:ord.muro`) lower to O(1) 64-bit Thumb sequences alongside `plus` and `times`, avoiding Peano recursion depth on 64-bit values and byte comparisons in `examples/tsort.muro`.
- **Refusals kept intact.** Unsupported constructs remain refused by name: `String` (`c:string`), `may fail` (`c:mayfail`), `Unit`, `Stream`, `Atom`, `F32`, `Tensor`, unapplied lambdas, multi-constructor `unboxed data`, `unboxed data` or `:mem` values in pairs or `:opaque` slots, boxed `data` with more than 256 constructors or erased fields, `Opt` of pairs or of heap-boxed `data`, `sliceUncons`, `bytesCat` on non-Bytes/Slice results, `toNat I64`, `addc U64`, `toI64` of open `Nat`, and open shift counts. Hosted OS CLI binaries (syscalls, file/stdio I/O, and unbounded OS heap growth) stay outside the bare-metal Cortex-M0 target.
- **Verification, pins, and fixtures.** `test/muro_emit_asm_tsort_test.exs` verifies `examples/tsort.muro` (14 differential cases against `Muro.IR.Eval`), `muro_arena_init` custom buffers, arena OOM/null/misaligned traps, `examples/list.muro`, `examples/pair.muro`, `examples/tree.muro`, 64-bit `NatPrim` boundary values, boxed data with memory fields and `sliceFold`, opaque `U8` slice operations and `bytesCat` with pairs (including sound static buffer bounds in `AsmBcat`), `--asm-prefix`, `--asm-skip-unsupported` (including a zero-heap `Opt` of a flat boxed type skipped beside a pair, with the heap-image refusal kept), and `mix muro.emit --backend asm` on `qemu-system-arm -M microbit` in both `:alloc` and `:slots`. Updates package pins to 0.29.26 and regenerates `test/fixtures/emit-examples.digest`. See [Cortex-M](manual/cortex-m.md).

## 0.29.25

`muro lower --from beam` checks `handle_info/2`, `send_after` timers, callback timeouts, and several named servers. This is bounded model checking of the lowered terms, not a proof.

- **Effects as data (`lib/muro/beam/lower.ex`, `lib/muro/beam/runtime.muro`, `lib/muro/beam/reader.ex`).** A lowered callback stays a pure Muro term checked by `Muro.Check.check_sig/2`. `gen_server` / `GenServer` cast and call, `send` / `!`, and `send_after` return as data (`b_step_fx` or `b_suspend` plus a continuation). `self/0` is a pid token for the server running the callback. `call/3` is accepted only with literal `infinity`. `send/3` and `send_after/4` options, monitors, `receive`, and `spawn` stay refused. User `handle_info/2` is kept. The injected `GenServer` default is still skipped. Timeout and stop return tuples are accepted. `{noreply, ...}` from `handle_call/3` and `{continue, ...}` stay refused.
- **Mailbox explorer (`lib/muro/beam/world.ex`, `lib/muro/beam/spec.ex`, `lib/muro/beam.ex`).** A spec may start several named servers. Client steps `{:info, msg}`, `{:info, server, msg}`, `{:call, server, msg}`, and `{:cast, server, msg}` enqueue on that server. A call inside a callback blocks the caller until the reply, so a call cycle is a shortest-trace violation `deadlock (...)`. A `send_after` message may arrive at any later point and is delivered before a run is complete. An integer timeout (including 0) is a `:timeout` info only while that mailbox is empty. `:hibernate` and `infinity` do not arm one. A negative time is `negative timeout`. A send to an unknown name is `no server registered as ...`. A send to a stopped server is `server NAME is down`. A cast or info already in the mailbox when that server stops is discarded. A call left in that mailbox is still `server NAME is down`. Pure one-server `init` / `handle_call` / `handle_cast` modules, including hot upgrade, stay on the previous explorer. Upgrade together with `handle_info`, timers, or several servers is refused.
- **Fixtures and manual (`test/fixtures/beam/`, `test/muro_beam_test.exs`, `manual/beam.md`).** A release timer that arms itself again drives the counter negative. Two servers that call each other deadlock. Two pickers that check stock and then reserve lose a unit. Passing variants cover a one-shot timer, a call that replies without calling back, and one atomic reserve. Pure `handle_info/2` returns are compared with the BEAM VM.
- **Call continuations (`lib/muro/beam/lower.ex`, `manual/beam.md`).** A `gen_server:call` or `GenServer.call` whose rest is not a closed term is lowered by putting every effect queued before the call on `b_suspend` and passing the continuation only the reply plus the values it uses. Effects after the reply run when that continuation resumes. `{:stop, ...}` is documented as marking the server down before the invariant check.
- **Pins** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`). The package pin is 0.29.25. `emit-examples.digest` is regenerated for the headers carrying 0.29.25.

## 0.29.24

`--backend v` emits recursive and mutually recursive `data` types in a form V accepts. Any constructor field that can reach its enclosing `data` type directly, mutually through other `data` types, or through a pair, `Opt`, stream, or generic type argument is stored as a single-element slice `[]T` boxed through a generated `muro__box[T]` helper and read at `[0]` on match, preserving V's structural equality (`==`) and string formatting (`str()`) for both monomorphic and generic recursive types. Single-constructor recursive types stay `struct` declarations (avoiding invalid V single-variant type-alias matches), sum-type constructor expressions are cast to their declared sum type so `match` and `if` branches type-check consistently across V 0.5.2 and V 0.5.3, and `emit_args`, `emit_let`, `emit_match`, `emit_bunc`, and `Opt` of data preserve expected type arguments. Non-recursive `data` declarations and non-recursive fields keep their unboxed emission. Non-regular generic recursion with growing type arguments along a cycle is refused with `v: non-regular recursive data in <name>`. The page is [V](manual/v.md).

A generic scrutinee keeps the instantiation of its own type when the match that consumes it asks for a different instantiation of the same data type, including a `Map` whose key and value types differ. A nullary constructor keeps that instantiation too, so `lnil` at `List U8` is `List[u8]` and `Lnil[u8]` when the consuming match returns `List Nat` and its arms do not name the element. An unused half of a pair open does not drop that instantiation, including when that half is built only from nullary `lnil`, so both arms of the generated `if` share one type. A constructor is not emitted as `List[T]` with `T` out of scope. An arm binder that shadows an outer binder, including one inside the pair-open body, still recovers the instantiation from a use that names it. `toNat` and `eqi` do not name the parameter; a kind argument that is already ground is kept, including when that binder is hidden, so `List U8` stays `List[u8]` and a `Map U8 Nat` key stays `Map[u8, u64]`.

- **Pins and digest** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`). The package pin is 0.29.24. `emit-examples.digest` is regenerated for the headers carrying 0.29.24.

## 0.29.23

The JavaScript host boundary reduces a spec alias before it classifies `U8` and `U32`. A spec function of any arity and a beta redex are included. A constructor field gets that reduction after its data parameters are substituted, so `Id A` at `Box U8` converts as `U8`. A spec alias or a beta redex whose weak-head form is `Stream` takes that same path, in both directions, and the declaration names the stream. A global spec spelled like the data parameter stays that global spec, so the parameter and the global stay distinct in the conversion and in the declaration. A type that does not reduce stays a host bigint. The `U8` and `U32` wrapper accepts a `Number` or a bigint, so the mask still runs when the two sides of one value do not arrive in the same representation.

- **Boundary reduction (`lib/muro/emit/js.ex`).** The checker's weak-head form (`Muro.Check.reduce/3`) resolves the type before the layout is read. A nullary spec alias, an alias of an alias, a spec function, and a beta redex that reduce to `U8` or `U32` use the same host conversion as a direct annotation. `.d.ts` and `.d.mts` name that reduced type `U8` or `U32`. Out of fuel, or a book that will not lower, keeps the bigint path. Word arithmetic on an alias-typed binder stays `c:unsupported` in `Muro.IR`, where that layout is shared by every backend.
- **Constructor parameter aliases (`lib/muro/emit/js.ex`).** Substitutes data parameters into constructor field types, then reduces spec aliases and beta redexes, before the `U8` and `U32` classification. The same walk names the reduced field in `.d.ts` and `.d.mts`, so `Id A` on `Box A` is the parameter `A`. Nested aliases, redexes, pairs, sums, and nested data such as `Box (Box U8)` use that conversion. A weak-head `Stream`, including the 2-tuple `ν` written for `Stream A`, is included, so a stream alias inside a constructor, a pair, a sum, a list, or a nested box converts in both directions. The declaration names `Stream<U8>`, `Stream<U32>`, or `Stream<A>`. The host value stays a bigint. A global spec that shares the parameter's spelling is unfolded as that global. The parameter stays a separate occurrence, so the pair is `Pair<U32, G32>` and the stream is `Stream<U32>`.
- **JavaScript backend note (`docs/js-backend.md`).** The host-boundary paragraph accepts a `Number` or a bigint on the way in, and reduces a spec alias before the `U8` and `U32` conversion.
- **Manual (`manual/javascript.md`).** The host-boundary paragraph says a spec alias is reduced first, and that a reduced `U8` or `U32` is declared `U8` or `U32`.
- **Tests and digest (`test/muro_emit_js_test.exs`, `test/fixtures/`).** Covers `Id U8`, `Id Byte`, `Id (Id U32)`, a redex alias, a nullary alias of an application, both directions of an `Id Byte` identity, masking `256n` through an `Id U8` identity, and the declaration text. The nullary alias identity masks `256n`, `257n`, and `-1n`. A constructor field `Id A` at `Box U8` masks a host bigint, including a value the host builds, and the declaration names the parameter. A spec alias and a beta redex of `Stream` keep a host bigint inside a constructor, mask a host bigint on the way in, and name that stream in the declaration. A global spec spelled like the data parameter is covered for a pair and for a stream, at runtime and in the declaration. `emit-examples.digest` is regenerated for the wrapper text and the 0.29.23 headers.
- **Pins** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`). The package pin is 0.29.23.

## 0.29.22

`examples/two-nodes.muro` is a buyer and a seller. One generated GenServer runs each role, on one BEAM node or on two. The choreography monitor checks the trace you record.

- **OTP (`lib/muro/emit/otp.ex`).** A book with a choreography, a place, and a process gives each process `open/0`, and the parent `introduce/2` and `go/1`. `open/0` starts the process with no peer. `introduce/2` names the peer pid, which may be a pid on another node. `go/1` monitors the process and sends `:muro_go`. Introduce both roles before either runs. Any other book keeps `start/1` only.
- **Example and manual (`examples/two-nodes.muro`, `manual/two-nodes.md`).** The buyer sends a catalog number, the seller answers a price, and the buyer accepts. The walkthrough emits the OTP module, starts two named shells, connects them, runs one role on each node, and checks the trace with `TwoNodes.Quote.check_trace/2`.
- **Tests (`test/muro_two_node_test.exs`).** One node runs both roles. A second node, started with `:peer` when distribution is available, runs the seller. Both finish `:normal`, and the monitor accepts the trace. The test is skipped when distribution cannot start.
- **Pins and digest** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`). The package pin is 0.29.22. `emit-examples.digest` is regenerated for the new example and the headers carrying this version.

## 0.29.21

Adds `examples/bmssp.muro`, proved pieces of deterministic single-source shortest paths beyond Dijkstra on the directed graphs with `Nat` edge weights from `examples/dijkstra.muro` (following Duan, Mao, Mao, Shu and Yin, STOC 2025, arXiv:2504.17033), covering path labels, the partial-sorting block structure, and a ghost optimal-label table checked against Dijkstra with no axioms and no holes.

- **Partial-sorting structure and optimal label evidence (`examples/bmssp.muro`, `manual/examples.md`).** Defines canonical path labels, extended bounds, backward paths, and public runs `dsInit`, `dsBound`, `dsBlockCap`, `dsToList`, `dsIsEmpty`, `dsSize`, `dsLookup`, `dsInsert`, `dsBatchPrepend`, `dsPull`, and `dsRemoveKeys`, proving `PartDSInv` preservation across all mutators. Defines the ghost table `optTable`, `optLabel`, and `optDist` (erased on emit), proving real-path realizability, `LabelLe` optimality against every path, `initLabel` at the source, unreachability for absent vertices, agreement with `distOf v (dijkstra g src)`, `EstInv`, and `OptChain`, along with closed equations on `sparsePath`, `denseQuad`, `zeroWeight`, `sampleGraph`, and the empty graph. See [Examples](manual/examples.md#bmsspmuro).
- **Tests, agreement checker speedup, pins, and digest (`test/muro_bmssp_test.exs`, `test/muro_emit_bend_live_test.exs`, `agda/Muro/Agree/Fast.agda`, `agda/Muro/Agree.agda`, `lib/muro/agree.ex`, `Makefile`, `test/fixtures/emit-examples.digest`).** Verifies axiom-free checking, emitted Elixir runs, ExUnit closed equations, downstream proof consumption, refusal cases, and corpus-scan timeouts across the example suite; adds `Muro.Agree.Fast` with a `--safe --without-K` proved-equivalent (`checkSigFast k σ ≡ checkSig k σ`) worklist DFS reachability table for `Muro.Agree` so large DAG books check in linear time per definition instead of enumerating paths; removes head-of-line blocking in `Muro.Agree` (`ordered: false` in `Task.Supervisor.async_stream_nolink` while preserving index-sorted path order) and runs `make agda-agree` with `--jobs 3`; updates package pins to 0.29.21 and regenerates `emit-examples.digest` to include `examples/bmssp.muro`.

## 0.29.20

Adds `std:ct.muro` (branch-free compare-exchange on `U8`, `U32`, `U64`, and `I64`, and Batcher odd-even mergesort of 2, 4, and 8 `U32` lanes) and lowers closed word shifts below the bit width directly to host shift operators in C, Rust, and Zig.

- **Closed word shifts in C, Rust, and Zig (`lib/muro/emit/c.ex`, `lib/muro/emit/rust.ex`, `lib/muro/emit/zig.ex`, `manual/emit.md`, `manual/machine.md`).** A shift by a closed numeral strictly below the width emits the host operator without a width test; open shift amounts and amounts at or above the width keep the width test. A constant `I64` `shri` in C evaluates its operand once into a `uint64_t` temporary and performs a branch-free arithmetic shift with unsigned shifts and a sign mask. An `i64` left shift in Zig operates on the unsigned bit pattern. A constant `I64` `divi` or `remi` in C binds both operands to locals before `/` or `%` so a guarded `INT64_MIN / -1` is not an integer constant expression.
- **Standard library `std:ct.muro` (`lib/muro/std/ct.muro`, `lib/muro/std.ex`, `manual/library.md`, `manual/language.md`).** Provides first-order, axiom-free `ctGtBit`, `ctMask`, `ctSelect`, `ctMin`, `ctMax`, and `ctCswap` over `U8`, `U32`, `U64`, and `I64` (using arithmetic and bitwise operations with no `WBool` matches) and Batcher odd-even mergesort networks `sort2`, `sort4`, and `sort8` over unboxed `SwapU*`, `V4`, and `V8` records, with checked `sort2-is-cswap`, exhaustive 0-1 input equations (`sort2-01-*`, `sort4-01-*`, `sort8-01-*`), and boundary/non-boolean closed equations. See [Library](manual/library.md#ctmuro).
- **Tests, pins, and digest (`test/muro_emit_ct_test.exs`, `test/muro_emit_shift_const_test.exs`, `test/muro_std_test.exs`, `test/fixtures/emit-examples.digest`).** Scans emitted C, Rust, Zig, and assembly for data branches, tests value agreement against ordinary host ordering across C, Rust, Zig, and QEMU assembly samples, updates package pins to 0.29.20, and regenerates `emit-examples.digest`.

## 0.29.19

`--backend rust` avoids `Arc` allocation on recursive boxed data types that are never shared or cloned in the book.

- **Unshared recursive representation (`lib/muro/emit/rust.ex`, `manual/rust.md`).** A strongly connected component of recursive boxed data types whose values are never cloned by any run (including through containers, pairs, stream seeds/captures, non-borrowed `sliceFold` captures, or cloned erased values) is emitted as `Option<Box<muro__node_<T>>>` instead of `Arc<muro__node_<T>>`, keeping `Send + Sync + 'static` and zero `unsafe`. When such a type has a unique fieldless constructor (such as `nil` or `leaf`), that constructor collapses to `None` with zero heap allocations. Recursive types that are shared or cloned stay on `Arc`. See [Rust](manual/rust.md).
- **In-place `Box` reuse and pair moves (`lib/muro/emit/rust.ex`).** Pattern matching on an unshared recursive value moves out of the `Box` and reuses its allocation in place for at most one rebuilt constructor of the same type on each mutually exclusive execution path, using a `muro__hole` sentinel only on types where reuse occurs. Pair destructuring (`let (a, b) = p in ...`) moves both components out of `muro__Pair` so uniquely owned values unwrap without cloning.
- **Iterative stack-safe traits (`lib/muro/emit/rust.ex`).** Unshared recursive types emit iterative `Drop`, `Clone`, `PartialEq`, and `Debug` implementations (with `PartialEq` and `Debug` borrowing nodes directly without cloning and single-child linear lists dropping and comparing without allocating a work stack), preserving exact equality and 1024-byte capped `Debug` formatting on deep values.
- **Tests, pins, and digest (`test/muro_emit_rust_owned_cyclic_test.exs`, `test/muro_emit_rust_arc_send_sync_test.exs`, `test/muro_emit_rust_test_suite_test.exs`, `test/fixtures/emit-examples.digest`).** Covers zero-allocation `nil`, in-place and nested match reuse, zero leaks, 100,000-node iterative `Clone`/`PartialEq`/`Debug`/`Drop` on a 256 KB stack, shared `Arc` DAGs, transitive container/erasure sharing, `sliceFold` capture sharing, two fieldless constructors, mutual recursion with pairs, `--runtime-module` compatibility, and `rust-test`; updates package pins to 0.29.19 and regenerates `emit-examples.digest`.

## 0.29.18

`--backend js` represents `U8` and `U32` values internally as unsigned JavaScript `Number` residues (`& 255`, `>>> 0`, `Math.imul`, and direct `<`, `<=`, `===` comparisons) instead of `BigInt`, while keeping `BigInt` for `U64`, `I64`, and `Nat` and preserving the `BigInt` host boundary contract (and identical `.d.ts` / `.d.mts` declarations).

- **Arithmetic, shifts, comparisons, and mixed-width casts (`lib/muro/emit/js.ex`).** `U8` and `U32` wrapping arithmetic, bitwise ops, comparisons, constant-amount shifts, and known-source casts emit inline `Number` operations; dynamic shifts, checked arithmetic, division, remainder, and unknown-source casts use dedicated `Number` runtime helpers (`muro__shl8`, `muro__shr8`, `muro__shl32`, `muro__shr32`, `muro__cadd8`, `muro__cmul8`, `muro__cadd32`, `muro__cmul32`, `muro__csubu`, `muro__divu`, `muro__remu`, `muro__cast8`, `muro__cast32`, `muro__cast64`). 64-bit `U64` / `I64` helpers also switch from modulo division to `BigInt.asUintN(64, ...)`.
- **Byte indexing and host boundaries (`lib/muro/emit/js.ex`, `manual/javascript.md`, `docs/js-backend.md`).** `muro__bget`, `muro__bunc`, and `sliceFold` produce `U8` octets directly as `Number` without per-byte `BigInt` boxing, and `muro__bget` / `muro__bsub` avoid allocating `BigInt(s.length)` on bounds checks. Exported functions convert `U8` and `U32` between `BigInt` and `Number` at the module boundary (including inside `Opt`, pairs, data constructors, closures, and streams), keeping `name__js` wrappers and all existing host callers unchanged. See [JavaScript](manual/javascript.md) and [JavaScript backend](docs/js-backend.md).
- **Tests, fixtures, pins, and digest (`test/muro_emit_js_test.exs`, `test/fixtures/`).** Covers U8/U32 wraparound, shifts, checked arithmetic, division/remainder, mixed-width casts, and composite boundaries (data, closures, streams, byte indexing); regenerates the five JS golden `.mjs` fixtures (`test/fixtures/js-main/half_ok.mjs` and `test/fixtures/native-main/{ping,bytes,half_ok,fnv_slice}/*.mjs`) and `test/fixtures/emit-examples.digest` for the updated JS output and 0.29.18 headers.

## 0.29.17

`--backend bend` emits pair-opens of computed `match` expressions whose arms contain value lambdas or polymorphic constructors (such as `nil` inside `Nat × (Nat → List B)`).

- **Pair-layout preservation in IR (`lib/muro/ir.ex`).** Under `type_params: true`, records the scrutinee pair layout on `:letp` (`{:letp, a, b, lay, e, body}`) and preserves the motive layout on `:munit`. Default and `closures: true` IR images keep the 5-tuple `:letp` unchanged.
- **Bend pair-open propagation and lowering (`lib/muro/emit/bend.ex`, `manual/bend.md`).** Carries the pair layout through checking, type-parameter kind inference, `Data` argument checks, floating, and lifted pair-open helpers; pushes component layouts into floated `match`, `let`, and nested `letp` scrutinees; reduces literal pair scrutinees into typed `let` bindings with capture avoidance; and allows matches in the body of a `letp` while continuing to refuse matches in the scrutinee position.
- **Tests and digest (`test/muro_ir_test.exs`, `test/muro_emit_bend_test.exs`, `test/muro_emit_bend_live_test.exs`, `test/fixtures/emit-examples.digest`).** Covers unused and called value lambdas, `Or A B`, direct `nil`, `fst`, `WBool` and `Data` matches, nested pair-opens, `let`/`letp` scrutinees, follow-up matches on pair components, outer binder shadowing, updates `examples/dijkstra.muro`'s expected Bend refusal to `bend: recursion in distOf is not structural`, and regenerates `emit-examples.digest` for the headers carrying 0.29.17.

## 0.29.16

The Elixir outline follows the module `emit_module/3` writes for a FoldFast book.

- **Outline (`lib/muro/emit.ex`).** `Muro.Emit.outline(:elixir, book, path)` builds the class-attribute block and the load-time pattern helpers from `active_class_plans/2`, the same list `emit_module/3` passes to `class_attr_block/1` and `extras_source/1`. A hot, needle, or class scan outlines. `drop_folded_internals/5` removes a folded-away internal run from `outline.clauses`, so those clauses are the clauses the module defines.
- **Manual (`manual/machine.md`, `manual/emit.md`).** A closed unsigned operation is the integer it computes. A closed unsigned `addc`, `subc`, `mulc`, `divi`, or `remi` is `:none` or `{:some, n}`. A closed unsigned `shli` or `shri` is that integer. An open unsigned value shifted by a constant amount from 1 to one less than the width is `Bitwise.bsl` or `Bitwise.bsr`, masked again when the result can leave the width. A shift by 0 is the value. `I64`, a checked operation that is not a closed unsigned fold, and any other shift stay calls to `Muro.Word`. A class-scan pattern is compiled in `@on_load` when the module loads.
- **Tests (`test/muro_emit_elixir_perf_test.exs`).** The outline of a hot scan, a needle and class scan, and a folded internal run succeeds, and its clauses are the clauses of the emitted module. Closed `remi`, `addc`, `subc`, and `mulc` fold, including `:none` on overflow, and a closed `I64` operation stays a `Muro.Word` call.
- **Pins and digest** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`). The package pin is 0.29.16. `emit-examples.digest` is regenerated for the headers carrying 0.29.16.

## 0.29.15

Adds `examples/dijkstra.muro`, a proved implementation of Dijkstra's shortest-path algorithm on directed graphs with `Nat` edge weights (`List Edge`), using the pairing-heap priority queue in `std:pq.muro`. The public `run` operations are `dijkstra`, `shortestDist`, `distOf`, `pathWeight`, `edgeFrom`, `edgeTo`, `edgeWeight`, and `sampleGraph`, all first-order and structurally recursive with no axioms.

- **Checked reachability and optimality evidence (`examples/dijkstra.muro`).** For any graph `g` and source `src`, proves reachability (`dijkstra-reach`, `dijkstra-reach-spec`: every finite computed distance `just d` is witnessed by a valid directed path `p` from `src` in `g` with `pathWeight p ≡ d`), optimality (`dijkstra-optimal`, `dijkstra-optimal-le`: for every valid path `p` from `src` to `t`, `distOf t (dijkstra g src)` is finite and satisfies `Le d (pathWeight p)`), and corollaries `dijkstra-unreachable` and `dijkstra-src-zero`, together with closed equations (`sample-dist-0` through `sample-dist-4`, `sample-dist-5-unreach`, `emptyGraph-dist-src`, and `emptyGraph-dist-other`).
- **Tests, documentation, and digest (`test/muro_dijkstra_test.exs`, `test/muro_emit_bend_live_test.exs`, `manual/examples.md`, `test/fixtures/emit-examples.digest`).** Covers ties, unreachable nodes, zero-weight edges and cycles, self-loops, parallel edges, large weights, randomized small graphs checked against Bellman-Ford, downstream proof consumption, refusal cases, and C/Rust/ExUnit emission; documents the example in [Examples](manual/examples.md#dijkstramuro); and regenerates `emit-examples.digest` to include `examples/dijkstra.muro` and the headers carrying 0.29.15.

## 0.29.14

The Elixir emitter caches compiled `:binary` patterns at module load time, folds closed unsigned word operations at emit time, and drops provably redundant 64-bit masks while preserving exact unsigned wrap-around semantics (#537).

- **Precompiled binary patterns (`lib/muro/emit.ex`, `lib/muro/emit/fold_fast.ex`, `lib/muro/emit/helpers.ex`).** Needle scans (`Muro.Emit.FoldFast` border automata such as `crlfFold`), class scans (`muro_cls_pat_*`, alongside the short-input `muro_cls_scan_*` guard scanner), and hot-byte skips (`muro_hot_pat_*`) compile their `:binary.compile_pattern/1` terms once in an `@on_load :muro_init_pats` hook into `:persistent_term` and read them through `@compile {:inline, ...}` helpers (`muro_needle_pat_*`, `muro_cls_pat_*`, `muro_hot_pat_*`). Duplicate needle patterns within a module share one entry. `Muro.Emit.Helpers` reserves `muro_init_pats` and `muro_needle_pat_N` against colliding run names.
- **Constant folding of unsigned words (`lib/muro/emit.ex`).** Closed `U8`, `U32`, and `U64` arithmetic, bitwise (`noti`, `andi`, `ori`, `xori`), shift (`shli`, `shri`), cast, comparison, division/remainder, and checked operations (including through nullary constant `run` definitions such as `noti leadStop`) fold at emit time using `Muro.Word`. Unused `run internal` nullary constants whose call sites were all folded away are omitted so emitted modules compile cleanly under `--warnings-as-errors`.
- **Reduced 64-bit bignum masks and digest (`lib/muro/emit.ex`, `test/muro_emit_elixir_perf_test.exs`, `test/muro_emit_fold_fast_test.exs`, `test/fixtures/emit-examples.digest`).** `andi` drops the left mask whenever either operand is already proven within `0..2^w - 1`. Range analysis tracks constant word folds, `FoldFast` needle and class scan results (`{0, 2^64 - 1}`), constant-amount `shli`/`shri`, and inductive in-range accumulators in lifted byte folds. Regenerates `test/fixtures/emit-examples.digest` for the updated Elixir outputs and 0.29.14 headers.

## 0.29.13

`agda/Muro/DescentWF.agda` (`--safe --without-K`, zero postulates, zero `TERMINATING` pragmas) proves mutual-component and earlier-index descent for the existing `Muro.Check` recursion check and proves that accepted `InWalk` descent under leading `λ` binders induces a well-founded inter-definition call relation (#420):

- **Earlier-index leaf descent (`agda/Muro/DescentWF.agda`).** Lifts the `NoEarlier` premise of `Muro.Descent.checkRecGo-small`: `checkRecGo-descend` proves `checkRecGo rs t ≡ ok tt → DescHead rs (apps t)`, where `DescArg` distinguishes a smaller variable (`da-small`) from an unchanged `recOk` variable passed to a strictly earlier block member `i < self` (`da-early`, `argVar-ix`, `earlier-<`), with `descHead-small` recovering `SmallHead` under `NoEarlier` and `descHead⇒Head` mapping back to `HeadOk`. `BlockCallsD` and `BlockCallsA` (`blockCallsA`, `member-descends`) lift `DescHead` across every `Descends` / `At` walk with `RecSt.coind rs ≡ false`.
- **Mutual strongly connected components (`agda/Muro/DescentWF.agda`).** Proves `Check.reaches` transitive (`reaches-trans`, via loop-free `SimplePath` trimming `sp-trim` and `Acc` irrelevance), proves `component σ i` duplicate-free and equal across all members of an SCC (`component-nodup`, `component-eq`), and proves `findPos-ok`, `allOk-elem`, `sharedArgs-aligned`, `aligned-posOf`, and `argsOf-nonErased`. `accepted-block`, `accepted-block-frag`, `accepted-component`, and `accepted-component-frag` produce `MemberCert` (`DefDescends`, `BlockCallsA`, `component σ j ≡ blk`) and `SharedPosCert` for every member of an accepted `InWalk` block or `component σ i₀`.
- **Lexicographic measure and well-founded call relation (`agda/Muro/DescentWF.agda`, `Makefile`, `agda/Muro.agda`, `test/muro_agda_plan_test.exs`, `manual/`).** Defines `callMeasure (callAt i a) = (tmSize a , i)` (`tmSize`, `tmSize-su-<`, `tmSize-appsFrom-<`), proves `Lex<` accessible and well-founded (`lex-acc`, `lex-wf`), defines syntactic inter-definition call extraction `BlockCall` across `BlockWalks`, and under `BlockLeadLams` (`leadLams`) proves `blockCall-lex<`, `blockCall-acc`, and `blockCall-wf` (`accepted-block-wf`, `accepted-block-frag-wf`, `accepted-component-wf`, `accepted-component-frag-wf`, `accepted-single-wf`, `accepted-single-frag-wf`), with closed non-vacuous mutual and single witnesses `step-component-wf`, `box-component-wf`, and `wbool-single-wf`, plus the closed loop witness `nonLeadLam-loops` showing why leading `λ`s are required by `Muro.Check`. Updates the Agda plan count to 115 modules. Evaluation termination, head and strong normalisation, `Empty-evid`, `[self]` component derivation from non-mutuality, and tying descent into `checkSig-sound` remain unproved.
- **Pins and digest** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`). The package pin is 0.29.13. `emit-examples.digest` is regenerated for the headers carrying 0.29.13.

## 0.29.12

`agda/Muro/Descent.agda` and `agda/Muro/DescentAccept.agda` (`--safe --without-K`) add nullary `WBool` (`word wbool []`, `d-wbool`, `iw-wbool`) to the `Descends` and `InWalk` descent walks, extending `dh`, `CallsD`, `callsD`, `CallBelowD`, `callBelowD`, `inWalk-Frag`, `hasMData`, `checkTy-elab`, `fromInf` (`wbool-done`), `fromAt`, `fromTy`, `fromCtorSpine`, and `fromArmPi` over it, with closed acceptance certificates `wbool-rec-accepted`, `wbool-rec-accepted-frag`, and `wbool-tyfam-accepted`. `InWalk` now covers every inductive former of `Muro.Frag` except the `F32` scalars (`f-f32ty`, `f-f32`) and path, Kan, and interval terms (`f-ivl`, `f-i0`, `f-i1`, `f-pathP`, `f-plam`, `f-papp`, `f-coe`, `f-hcom`), with `hasMData iw-wbool ≡ false` so both `accepted-single` and `accepted-single-frag` cover bodies and types mentioning nullary `WBool`. Coinductive forms (`ν`, `unfold`, `uncons`) stay with `Muro.Productive`; path, Kan, and interval terms, other machine words, `I64`, `F32` scalars, and `Tensor` stay outside `InWalk`. Descent-implies-termination, mutual blocks, `[self]` component derivation, evaluation termination, normalisation, and `Empty-evid` remain open.

- **Pins and digest** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`). The package pin is 0.29.12. `emit-examples.digest` is regenerated for the headers carrying 0.29.12.

## 0.29.11

Accepts `wsome <literal>` and `wnone` literal arguments for `Opt A` parameters in `muro run` (and `mix muro.run`), including word `Opt`, general `Opt`, and nested forms such as `wsome (wsome 3)` and `wsome wnone` (#541).

- **Argument parsing and dependent-type unfolding (`lib/muro/run.ex`, `lib/muro/cli/run.ex`, `manual/run.md`).** Extends `parse_literal/5` with `parse_opt_literal/6`, `split_opt_literal/2`, and quote-aware balanced parenthesis unwrapping (`unwrap_parens/1`) so inner literals go through the same range and format checks as direct arguments of type `A`. Collects atoms nested inside `wsome` values for dependent parameters and formatting (`collect_atoms/2`), reduces `{:mopt, ...}` matches in `unfold_type/3` on known `wsome`/`wnone` scrutinees, and updates `muro help run` and [Run](manual/run.md).
- **Tests and digest (`test/muro_run_test.exs`, `test/fixtures/emit-examples.digest`).** Covers word and general `Opt`, 2- and 3-level nesting, spec aliases, dependent parameter types over `Opt`, inner literal types (`Nat`, `U8`, `I64`, `WBool`, `Unit`, `Atom`, `String`, `Bytes`, `Bool`, `List`, `Rq`, `Iv`), malformed and out-of-range refusals, and regenerates `emit-examples.digest` for the headers carrying 0.29.11.

## 0.29.10

The finite protocol derivative in `Muro.Prefix`, `Muro.Deriv`, and `Muro.DerivAdeq` covers every constructor of `Proto`, including dependent payloads (`dsend`, `drecv`), evidence bounds (`esend`, `erecv`), indexed bits (`isend`, `irecv`), and `pcase`, under `--safe --without-K` (with `--guardedness` on `Muro.DerivAdeq`):

- **Finite prefix specification and Brzozowski derivative** (`agda/Muro/Prefix.agda`, `agda/Muro/Deriv.agda`). `Leg`, `accept` (`accept-sound`, `accept-complete`), `accept-δ*`, `δ-sound`, `δ-complete`, `legal⇔residual`, word concatenation and prefix closure (`δ*-++`, `leg-prefix`), and single-step and word-level duality (`δ-dual`, `δ*-dual`, `accept-dual`, `leg-dual`, `leg-dual⇔`) hold across all 12 `Proto` constructors. A dependent `Nat` instantiates later vector lengths and evidence bounds that name it (with lexical shadowing under inner binders). An evidence step requires a closed numeral bound and a value at most that bound; an unresolved variable bound allows no move. An indexed bit steps on `b0` to the left arm and on `b1` to the right arm. An immediate `pcase (byVal y)` resolves to the arm named by the exchanged constructor, bit, or bounded numeral when `y` is the binder just exchanged and that label appears in the arm list. Any other `pcase` continuation (`byRun`, `bySplit`, another name, or a missing arm) is a resting protocol: the empty tail stops there, and no further move steps a `pcase` head. Each one-step residual is an index instantiation of a strict syntactic position (`δ-pos`, `δ-smaller`), `positions S` has length at most `size S` (`residual-len`), and `δ*-closed` proves every word residual is `subProto ρ P` for one position `P ∈ positions S`.
- **Full coinductive embedding and end-to-end table adequacy** (`agda/Muro/DerivAdeq.agda`). `embed` (with `embedArms`) embeds every constructor of `Proto` directly into `Muro.Rec.∞Proto` (`dual∞-embed`), `sub∞` and `Resolves∞` lift index instantiation and `byVal` case resolution coinductively, `leg∞-~` (`leg∞-⇔~`) proves `Leg∞` is invariant under `_~_`, and `prefix⇔∞` proves `Muro.Prefix.Leg ms S ⇔ Leg∞ ms (embed S)` unconditionally for every finite `S`. `compiled-leg⇔∞` and `compiled-accept⇔∞` compose `closed-load`, `compiled`, `leg⇔∞`, `accept⇔∞`, and `leg∞-⇔~` end to end for every closed recursive protocol in `LiveC`.
- **Boundaries** (`lib/muro/prefix.ex`, `manual/`). Guarded `rec` together with dependent, evidence, indexed, or `case` heads (`Muro.DerivRec` still treats them as one inert slot; `inert-not-unfold`), evaluation of `byRun` and `bySplit`, named continuations, the numeric positions of `--backend c`, and `Muro.IR.Session` (which stays `end`, `send`, `recv`, `choose`, `branch`) remain outside this theorem. The Elixir checker (`lib/muro/prefix.ex`) does not compute `δ` and still refuses a name used as an evidence bound, including a name received earlier (`bound n is not known at start`). Nothing is added to `Tm`. See [Sessions](manual/sessions.md#a-legal-prefix), [How we know the checker is right](manual/proofs.md), and [Limits](manual/limits.md).
- **Pins and digest** (`mix.exs`, `README.md`, `llms.txt`, `AGENTS.md`, `manual/`, `ui/`, `test/fixtures/emit-examples.digest`). The package pin is 0.29.10. `emit-examples.digest` is regenerated for the headers carrying 0.29.10.

## 0.29.9

Scopes the `F32` operator refusal and in-process Elixir emit in `muro run` (and `mix muro.run`) to the requested `run` definition and its transitive `run` dependencies (#542).

- **Scoped `muro run` emission and F32 check (`lib/muro/run.ex`, `lib/muro/emit/f32_refuse.ex`, `manual/run.md`).** Computes reachable `run` definitions from the requested entry point via `Muro.Emit.F32Refuse.refs/1`, keeping `data`, `axiom`, `spec`, `evidence`, and reachable `run` declarations while omitting unrelated `run` definitions and protocol declarations. Evaluating a non-`F32` definition now succeeds when unrelated `F32` operator runs or callers exist elsewhere in the book or its imports (such as `examples/gpu_f32_kernels.muro`), while requesting an `F32` operator run or any definition that directly or transitively calls one (including through `run internal` helpers) is still refused naming the offending definition and operator.
- **Tests and digest (`test/muro_run_test.exs`, `test/fixtures/emit-examples.digest`).** Covers unrelated `F32` operators/callers, session-referenced runs, imported `F32` books, direct and transitive callers, non-`F32`-returning callers, and regenerates `emit-examples.digest` for the headers carrying 0.29.9.

## 0.29.8

Unloads emitted child order-check modules and transient compiler modules after in-process `muro run` / `Muro.Run.eval` evaluation so repeated runs on books with sessions, choreographies, or keyed families do not leak loaded BEAM modules (#546).

- **Evaluator cleanup (`lib/muro/run.ex`).** Tracks every module returned by `Code.compile_string/1`, unloads child modules before the parent in `eval_compiled/7`, sweeps any remaining loaded modules under the temporary parent prefix (`unload_loaded_under/1`, deepest children first) even when compilation fails mid-way, and calls `Code.purge_compiler_modules/0` in `compile_and_eval/7`.
- **Tests and digest (`test/muro_run_test.exs`, `test/fixtures/emit-examples.digest`).** Adds regression coverage verifying that parent and child session, choreography, choreography-family, and keyed-family modules are unloaded on both success and error paths with no growth in `:code.all_loaded/0`, and regenerates `emit-examples.digest` for the headers carrying 0.29.8.

## 0.29.7

Session progress proofs in Agda (`--safe --without-K`, with `--guardedness` only on the two coinductive modules and no `TERMINATING` pragmas) cover guarded coinductive recursive rendezvous progress, direct crash-stop checking and progress without erasure, and guarded recursive choreographies:

- **Guarded coinductive progress for recursive meetings** (`agda/Muro/RecStep.agda`, `--safe --without-K --guardedness`). `Progress∞` is a guarded coinductive progress witness over `∞Conf`: one observation (`out∞`) is either `fin∞` (`Finished∞`) or `go∞`, exhibiting a `_⇄∞_` step and continuing coinductively across every outgoing `_⇄∞_` step. `progress∞` constructs `Progress∞` from `Meets∞`, `progress∞-now` and `progress∞-step` step the witness, and `progress∞-reach` reads finite-chain progress off it. `Channel∞` (`channel-progress∞`) packages a `Meets∞` meeting with dual `Conforms∞` endpoints, and `dual-conforms-meets∞` / `dual-conforms-channel∞` / `dual-conforms-progress∞` derive `Meets∞`, `Channel∞`, and `Progress∞` directly from dual conformance (`Conforms∞` and `dual∞ s ~ s′`) on the variable-vector-free, non-abandoning, closed-call fragment (`PlainProto∞` and `LiveProc∞`), with concrete witnesses `forever-dual-progress∞`, `wire-dual-progress∞` (`wire-dual-ends`), and `stream-dual-progress∞`.
- **Direct crash-stop decision and progress without erasure** (`agda/Muro/FailDirect.agda` and `agda/Muro/AsyncFailDirect.agda`, both `--safe --without-K` without `--guardedness`). In `Muro.FailDirect`, `decideFN`, `decideFρ`, and `decideF` decide `MeetsF` directly over `FProc` by structural recursion on `fsize P + fsize Q` (`farmPick`, `fpicks-sound`, `fpicks-complete`), `decideFρ-agrees` and `decideF-agrees` prove exact verdict agreement with `Muro.Meet.decideρ` / `decide` on `(erase P, erase Q)`, and `checkMeetF`, `acceptMeetF`, and `accept-meet-fail-direct` prove rendezvous `_↣_` crash-stop progress directly on `FProc` and `SConf` without `erase`. `Muro.AsyncFailDirect` explores buffered crash-stop configurations directly on `FConf` (`checkF`, `reactLF`, `reactRF`, `classifyF`, `explore-soundF`, `explore-completeF`, `side-⟶ᶠ`), proves exact agreement with `Muro.Async.check` on `eraseC` (`kindF-erase`, `acceptAsyncF-agrees`, `refuse-stuck-live`), proves preservation and progress over `OkFD` (`preserveFD`, `progressFD`), and proves `fail-direct`, `accept-fail-direct` (`acceptAsyncF`), `accept-final-empty-direct`, `fail-noreception-direct`, and `unrestricted-noreception-direct-false` directly over `FProc` and `FConf` without `erase` or `eraseC`. `rec` on a `may fail` meeting and reason payloads remain outside.
- **Deadlock freedom for guarded recursive choreographies** (`agda/Muro/ChoreoRec.agda`, `--safe --without-K`, and `agda/Muro/ChoreoRecLive.agda`, `--safe --without-K --guardedness`). `RGType` extends `GType` with `rmuG` and `rvarG`, and `embedG` / `embedSys` are proved a conservative extension of finite `GType` and `Muro.ChoreoLive.System` (`projectBinR-embedG`, `localR-embedG`, `wfR-ok-embedG`, `wf-to-wfR`, `wfR-to-wf`, `embedG-step`, `embedG-unstep`, `embedSys-build`, `embedSys-allEnd`, `unembedSys-allEnd`, `embedSys-step`, `embedSys-unstep`, `embedG-progress∞`). `projectBinR` and `projectR` project each ordered pair of distinct roles (`make-bmu` collapses idle `μX. X` loops to `rbend`, `projectBinR-clean`), `pairwise-dualR` and `pairwise-dual-SExp` prove syntactic pairwise duality, `projectSExp-elab` and `pairwise-dual-∞Proto` prove elaboration via `Muro.Rec.elabC` and coinductive `Muro.Rec.∞Proto` duality (`dual∞ (unfoldC cS) ~ unfoldC cT`), `localR` projects each role (`make-lmu` collapses idle loops to `endL`), and `restrict-agreesR` proves restricting `localR g r` to any peer `s ≠ r` equals `projectBinR g r s`. `WellFormedR` (`wfR?`) checks role distinctness, coverage, no self-interaction, valid choices, guarded closed recursion (`guardedG []`), and defined pairwise projections under syntactic plain merge (`rbin-eq`), and is preserved by `_─[_]→ᵍʳ_` (`g-msg`, `g-pick`, `g-under`, `g-mu`; `wfR-unfold`, `wfR-step`). `denoteL` unfolds `RLocal` coinductively to `∞Local` via `headL` (`unfold-obs`), `proj-step∞` and `proj-unstep∞` establish operational correspondence with `_─[_]→ˢ∞_` up to pointwise bisimulation `_≈ˢ_`, and `ChoreoProgress∞` (`choreo-progress∞`, `choreo-progress-now∞`, `choreo-progress-step∞`, `choreo-progress-reach∞`, `choreo-progressR`) proves guarded coinductive deadlock freedom for every `WellFormedR` choreography. Surface `.muro` `choreography` declarations remain finite. See [How we know the checker is right](manual/proofs.md) and [Limits](manual/limits.md).

## 0.29.6

Speeds up checking `evidence Le` when a side unfolds a user-defined recursive `run`, such as an accumulator `sum` (#628).

- **Checker (`lib/muro/check.ex`).** Since fuel-free `Le`, `close_nat` walked the successor spine of a user `run` and missed its unreduced tail, and every peel of `Le` repeated that walk, so the check was quadratic in the numeral. The `Le` walk now takes one weak-head step of a call that is not a pinned Nat run and closes the result, so the spine is closed once and the first `Le` step is a numeral comparison. `nat_fast` reports a pinned Nat run whose argument does not close as `:pinned_miss`, and the `Le` walk does not step it, so `plus` and the other library Nat runs keep their earlier cost, including on open arguments. A fuel miss inside the walk is still a miss, a false `Le` is still rejected, and an open or shadowed `Le` does not take the fast path. Warm check with `--fuel 400000`: `thousand-times 1` drops from 3122 ms to 58 ms, and `thousand-times 5` from 15387 ms to 248 ms.
- **Tests and digest (`test/muro_le_fast_test.exs`, `test/fixtures/emit-examples.digest`).** Adds checks for the one-walk close, false `Le` on user runs, fuel misses, open pinned Nat runs, and the `times`, `quot`, and `rem` zero short circuit, and regenerates `emit-examples.digest` for the headers carrying 0.29.6.

## 0.29.5

Adds walled Cartesian Kan coercion (`coe`) and 1-axis binary homogeneous composition (`hcom`) over the interval `I` and Kan combinators in `std:path.muro`, proved sound under `--safe --without-K` across the Agda kernel and mirrored in Elixir.

- **Agda kernel and metatheory (`agda/Muro/`, `agda/Muro/Soundness/Cubical.agda`).** Extends `Tm` and `Frag` with `coe` (`coe r s (λ i → A) e`) over `Kan` small fibers (`Nat`, `Unit`, `Empty`, `F32`, `WBool`, `dty`, `prod`, and `pi` with `copyOk` when `q = reuse`, excluding `idt` to preserve `rfl` canonicity in `Muro.Consistency` and `pathP` to keep `spec` endpoints out of `evid`) and 1-axis binary `hcom` (`hcom r s (λ j → A) x (λ k → u0) (λ k → u1) (λ j → c)`) over any small `Type` fiber. Proves parallel-reduction confluence (`tri`), call-by-name weak-head determinism and adequacy (`Convert.det`, `⟶→≈`), mode-wall and runtime-erasure refusals (`Wall.no-run-coe`, `no-run-hcom`, `Beam.erase`, `IR.layoutOf`), directed boundary equivalence (`≈ᵇ-coe*`, `≈ᵇ-hcom*`, `sub-consI`) with head-blocked `bdryHcom` deep `consσ` face projection in `Check.bdry`, subject reduction (`pres⁰` including dependent `ι-coe-pi`), closed-evidence progress and consistency, descent, productivity, and checker soundness (`Muro.Soundness.Cubical`, `Muro.Soundness`, `Muro.SigWf`).
- **Elixir mirror (`lib/muro/`).** Parses, prints, substitutes, grades, lowers, and checks `coe` and `hcom` (`check_kan`, `whnf`, `conv`, `bdry`), extends `Muro.Agree` S-expression serialization, refuses `coe` and `hcom` in `Muro.IR` and JS/WGSL/MBI emitters while tracking their FOAS binders, and updates LSP binder analysis, `Muro.Explore`, `Muro.Fill`, `Muro.Mutate`, `Muro.Repr`, and `Muro.Words`.
- **Standard library, example, tests, and manual (`lib/muro/std/path.muro`, `examples/path_funext.muro`, `test/muro_path_test.exs`, `test/muro_agda_plan_test.exs`, `test/muro_emit_wgsl_test.exs`, `manual/`, `test/fixtures/emit-examples.digest`).** Adds `symP`, `transP`, `symP_refl`, `transP_refl_r`, `symP2`, and `transP2` to `std:path.muro` with zero axioms, extends `examples/path_funext.muro` and `test/muro_path_test.exs` (including compiled-Agda agreement and negative boundary/Kan/wall refusals), updates the manual and Agda plan count to 112 modules, and refreshes `emit-examples.digest` for `0.29.5`.

## 0.29.4

- The emitted `muro_u64/1` guard compares with `< 2^59 - 1` (`576_460_752_303_423_487`). The helper is inlined. Where its result is used further, `<=` compiles to a test against `2^59`, a bignum, so the BEAM leaves the small-integer path. `<` keeps that comparison on small integers in both forms. The one value that leaves the fast clause, `2^59 - 1`, goes to `Bitwise.band` with `2^64 - 1`, which returns it unchanged.
- `test/fixtures/native-main/bytes/bytes.ex.golden` records the new guard. `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.29.4 and for the guard in the Elixir images of `bytes.muro`, `lower-rust/int_list.muro`, `lower-rust/point.muro`, `unboxed.muro`, and `word_kind.muro`.

## 0.29.3

Adds skew implementation towers, common-future cospan composition, exact path interpretability, skew liveness, and the 3D reflective de-fuse / hot-upgrade / re-fuse control-plane seam in `Muro.Tower.Skew` (`--safe --without-K`).

- **Skew implementation towers and common-future cospan composition (`agda/Muro/Tower/Skew.agda`, `agda/Muro.agda`, `Makefile`).** Generalizes straight `Muro.Tower` spans (`fromTowerSpan`) with separate realization and observation crossing points (`SkewSpan`), `Bridge` / `converseBridge` journey duality (`Returnability` instantiating both `Observability` and `Realizability`), common-future cospan composition (`cospanBridge`, `stackSkew`, composing `observabilityCompose` without lower completeness, witnessed non-vacuously by `IncompleteLowerWitness` alongside `obsCounterexample-skew` showing inhabited `ObservePt` where straight `Sync` and `RealizePt` are empty), exact path-level interpretability and lift agreement (`SplitInterpretability`, `interpretRun-unique`, `stackSplitInterpretability`), skew liveness (`BoundedLiveness`, `UniformLiveness`, `stackBoundedLiveness`, `stackUniformLiveness`), stored continuations (`Store`), 3-layer associativity (`Regroup`), and disjoint odd/even crossing points (`ParityExample`: `parity-straight-stuck` vs `parity-skew-witness-past-zero`, `parity-skew-boundedLive`, `parity-skew-observable`, `parity-skew-realizable`).
- **3D reflective de-fusion, mid-flight hot-upgrade, and re-fusion (`ReflectiveControl` in `agda/Muro/Tower/Skew.agda`).** Connects `Muro.Tower.Control` (`FusedSys`, `CoupledSys`, `fusionSpan`, `UpgradeSys`, `drainQueue`, `BackAuthority`, `OneShotCap`) to `SkewSpan`: proves `fused-splitInterpretability`, `fusionSkew-realizability` and `fusionSkew-not-observable` (via `NonFusableCounterexample`), `upgradeSkew-observability` and `upgradeSkew-realizability`, and `quiescentUpgradeSkew` (`reflective-drain-trip` paying bounded `length qMid` mailbox-drain slack). Splices pre-upgrade fused `B₁` execution, asynchronous mid-flight `UpgradeSys` hot-swap with queued messages, bounded mailbox draining, and re-fused `B₂` execution via `reflective-defuse-upgrade-refuse` into an `endSt`-indexed `ReflectiveOutcome` carrying `apexRun`, `apexSplit`, `preConcreteAccount`, `postSwapConcreteAccount`, and `concreteAccount`, while preserving capability token non-forgery (`reflective-no-forgery`) and one-shot capability non-resurrection (`reflective-outcome-cap-stays-spent`, `reflective-cap-stays-spent`).
- **Manual, plan test, and digest (`manual/proofs.md`, `manual/limits.md`, `manual/for-agents.md`, `manual/extending.md`, `test/muro_agda_plan_test.exs`, `test/fixtures/emit-examples.digest`).** Documents `Muro.Tower.Skew`, updates the Agda build plan test to 111 modules, and refreshes `emit-examples.digest` for `0.29.3`.

## 0.29.2

Unifies `muro lower --from` across the Rust and BEAM fronts behind one shared option parser, one lowered-book output path (standard output or `-o`/`--out`), one refusal exit status and message layout, and one shared help surface.

- **Shared front registry and lowering API (`lib/muro/lower.ex`).** `Muro.Lower.frontends/0` lists `beam` and `rust`. `Muro.Lower.check_from/1` is shared by the library and the CLI, and treats both a missing `--from` and an empty `--from` as `missing --from (supported: beam, rust)`. `Muro.Lower.lower_file/2` and `Muro.Lower.lower_files/2` dispatch `--from beam` (one or more `.beam` files, with `:spec` and `:fuel`) and `--from rust` (one `.rs` file, with `:laws`).
- **Common option parsing, book output, and refusal layout (`lib/muro/cli/lower.ex`).** `-o`/`--out` writes the lowered book for both fronts, including `--from beam` with `--print-muro` or with `-o` alone. `-o`/`--out` does not combine with `--check`, with check-mode `--spec` unless `--print-muro` is also passed, or with `--to`. An empty `-o ""` is refused, and a refusal never creates or overwrites `-o`. Front-specific option refusals use `--<flag> is only valid with --from <front>`, and `--from` is validated before front-specific options. The BEAM hot-upgrade flag `--to` from 0.29.1 stays a BEAM-only check option and still does not combine with `--print-muro`.
- **Shared help text and documentation (`lib/muro/cli/lower.ex`, `lib/mix/tasks/muro.lower.ex`, `lib/muro/cli.ex`, `AGENTS.md`, `manual/binary.md`, `manual/beam.md`, `manual/lower-rust.md`).** Help and manuals describe the shared `--from` interface, lowered-book output, and the `--to` hot-upgrade check.
- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.29.2.

## 0.29.1

Adds front/back control-plane spans and live server hot-swap theorems in `Muro.Tower.Control` (`--safe --without-K`) and OTP `code_change/3` hot-upgrade lowering and exploration in `muro lower --from beam`.

- **Control-plane spans, separated authority, handler fusion, and live hot-swap (`agda/Muro/Tower/Control.agda`, `agda/Muro.agda`, `Makefile`).** Models a `Front` client environment coupled to a `Back` server handler over an asynchronous FIFO mailbox (`CoupledSys`, local steps, `cast`, and blocking `call`/`reply`), proving separated-authority back-state isolation and capability token non-forgery (`frontPath-backSt`, `frontPath-mailbox-append`, `FrontUnforgeable`, `BackAuthority`, `separated-authority-no-forgery`), zero-IPC direct handler fusion (`FusedSys`, `fusedToCoupledSpan`, `fusedToCoupled-forwardSim⁺`, `fused-transfer-always`, `fusionSpan`, `fusion-complete`, in-flight queue draining `drainQueue`, and counterexample `NonFusableCounterexample.fusion-not-reflectsReach`), and quiescent live `code_change` server hot-swap preserving pending FIFO mailboxes and waiting callers (`BackSim`, `CodeChangeCoh`, `UpgradeSys`, `upgradeSpan`, `upgrade-forwardSim⁺`, `upgrade-complete`, `upgrade-transfer-always`, `upgrade-cap-stays-spent`, `upgrade-no-cap-reuse`, vertical composition `nonQuiescentUpgradeTower` / `nonQuiescentUpgrade-weakSim` / `nonQuiescentUpgrade-rankBound` / `nonQuiescentUpgrade-transfer-always`, and closed witness/counterexample `ReservationUpgrade`).
- **BEAM `code_change/3` lowering and hot-upgrade exploration (`lib/muro/beam/reader.ex`, `lib/muro/beam/lower.ex`, `lib/muro/beam/spec.ex`, `lib/muro/beam/explorer.ex`, `lib/muro/beam.ex`, `lib/muro/cli/lower.ex`, `test/muro_beam_upgrade_test.exs`).** Accepts pure exported `code_change/3` returning `{ok, State}` (and Elixir `use GenServer` default `code_change/3` on upgrade targets while refusing missing `code_change/3` on Erlang targets), lowers it to `beam_code_change` evaluated via `Muro.Check.normalize/3`, adds `--to V2.beam` and `upgrade: %{module, old_vsn, extra, migrates, invariant, ensures}` specs, explores `code_change/3` transitions at every reachable quiescent server configuration with in-flight mailboxes and waiting callers. A defined `code_change/3` is subset-checked on every `--from beam` lower, not only with `--to`. Tests lowered evaluation against live OTP `sys:suspend` / `code:load_binary` / `sys:change_code` / `sys:resume`.
- **Manual and digest (`manual/beam.md`, `manual/proofs.md`, `manual/limits.md`, `manual/for-agents.md`, `AGENTS.md`, `llms.txt`, `test/fixtures/emit-examples.digest`).** Documents the `Muro.Tower.Control` proofs, `muro lower --from beam --to` hot-upgrade checks, and the trust boundary between Agda `Sys`/`Span` theorems and Elixir BEAM model checking, and refreshes `emit-examples.digest` for `0.29.1`.

## 0.29.0

**Breaking:** `--backend fsm` and `kind: :fsm` are removed. 0.28.12 kept them as a deprecated alias of the default Elixir emit and said they would be removed in the next release. `muro emit`, `mix muro.emit`, `Muro.emit_file/3`, and `muro gen` `:elixir` entries still write order checks into the same module as the `run` functions. `Muro.emit_fsm/3` and `outline(:fsm, ...)` are gone. A caller that still passes `--backend fsm` or `kind: :fsm` gets `unknown backend: fsm` or `unknown kind: fsm`.

- Module names stay `<Stem>`, not `<Stem>Fsm`. Order-check functions keep the names documented in 0.28.12 (`init/2`, `step/4`, ...). Private helpers use the `muro_order_` prefix and stay reserved in `Muro.Emit.Helpers.runs/0`.
- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.29.0.

## 0.28.41

Adds walled dependent path types `{a ≡ b : (i : I) → A}` over the interval sort `I` and axiom-free function extensionality (`std:path.muro`), verified under `--safe --without-K` across the Agda kernel and mirrored in Elixir.

- **Cartesian interval sort and dependent paths in the Agda kernel (`agda/Muro/Syntax.agda`, `agda/Muro/Subst.agda`, `agda/Muro/Reduction.agda`, `agda/Muro/Convert.agda`, `agda/Muro/Check.agda`, `agda/Muro/Judgement.agda`, `agda/Muro/Wall*.agda`, `agda/Muro/Typing.agda`, `agda/Muro/Consistency.agda`, `agda/Muro/Soundness*.agda`, `agda/Muro/Productive*.agda`, `agda/Muro/Agree.agda`, `agda/Muro/Beam.agda`, `agda/Muro/IR*.agda`).** Adds `ivl`, `i0`, `i1`, `pathP` (with small fiber `A : Type`), `plam`, and `papp` to `Tm` and `Frag`, proves confluence (`tri`, `confluence`), conversion injectivity (`≈-pathP-inj`), mode-wall exclusion (`specHead ivl = true`, `specHead (pathP _ _ _) = true`, `no-run-plam`, `no-run-papp`, `no-run-i0`, `no-run-i1`), interval-sort regularity (`no-lam-ivl`, `no-pair-ivl-l`, `no-pair-ivl-r`, `no-pathP-typ`, plus `I : Type`, `Π (i : I) → A`, ordinary `λ` over `I`, identity/path over `I`, and `I`-typed data fields refused), directed boundary equivalence `≈ᵇ` / `≈ᵇ⊨` with `Check.bdry` soundness (`bdry-sound`), subject reduction (`pres⁰`), closed-evidence progress and consistency (`progress-⇐`, `Empty-nf`, `Empty-nf⊨`), checker soundness (`infer-sound`, `check-sound`), and productivity (`accepted-productive`). Propositional identity `{a ≡ b : A}` and `rewrite` remain unchanged.
- **Elixir mirror and surface syntax (`lib/muro/ast.ex`, `lib/muro/words.ex`, `lib/muro/parser.ex`, `lib/muro/print.ex`, `lib/muro/subst.ex`, `lib/muro/check.ex`, `lib/muro/grade.ex`, `lib/muro/agree.ex`, `lib/muro/ir.ex`, `lib/muro/emit/mbi.ex`).** Parses `{a ≡ b : (i : I) → A}`, `λ (i : I) → t`, and `p @ r` (while keeping declared constructors named `I`, bound variables `i0`/`i1`, and stream bisimulation `s ~ t` compatible), implements `whnf`, conversion, boundary projection `bdry`, mode-wall refusals, grade checking, and `Muro.Agree` serialization. Runtime IR and all code emitters stay untouched.
- **Standard library `std:path.muro`, example, tests, and manual (`lib/muro/std/path.muro`, `lib/muro/std.ex`, `examples/path_funext.muro`, `test/muro_path_test.exs`, `manual/`).** Ships `reflP`, `congP`, `idToPath`, `funext`, `funextD`, `happly`, `happlyD`, `congP2`, and `funext2` with zero axioms, adds `examples/path_funext.muro` proving extensional equality between two `run` implementations of doubling on `Nat`, and documents the grammar, mode wall, limits, and proof coverage.

## 0.28.40

- A COBOL check that a slice starts with a byte literal is one length test and one compare. The literal is not copied into its own slice first.

## 0.28.39

- `mix muro.agree` judges books on `--jobs N` workers. N is a positive integer and the default is 2. `--jobs 1` is the sequential run. The report stays in the same order. CI runs `make agda-agree` with `--jobs 2`.
- A pull request skips Agda agreement when every changed file is an emitter under `lib/muro/emit/` other than `lib/muro/emit/nat_prim.ex` and paths under `lib/muro/emit/nat_prim/` (the checker calls that module), a test that is not a `.muro` book, documentation, or a workflow other than `.github/workflows/ci.yml`. `mix.exs`, `ui/mix.exs`, and `ui/test/package_test.exs` also skip when their diff against the pull request base changes only the version pin (`version: "..."` or `@version "..."` in `mix.exs`, and the `{:muro, "~> ..."}` requirement in the other two). Any other hunk in those files, or a copy that was added, deleted, or renamed, runs agreement. Pushes to main and manual runs still run it.
- A change to a workflow other than `.github/workflows/ci.yml` does not run Agda 2.8.0 or Agda agreement.
- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.39.

## 0.28.38

- Scan a COBOL slice for a literal delimiter with memchr, and reuse that scan when the same slice and delimiter are split again.
- Trim leading and trailing spaces, tabs, and carriage returns in one pass.
- Compare a COBOL slice to a literal without regard to ASCII letter case, folding only A-Z.
- Compile COBOL runs that call one another as paragraphs of one program, so the call is a PERFORM. Two runs that only share an internal helper stay separate programs.

## 0.28.37

- Separate non-mutually-recursive exported COBOL runs into distinct `PROGRAM-ID` programs instead of packing them into one `PROCEDURE DIVISION`, cloning non-recursive internal helpers shared across multiple exported callers so hot entry points stay compact and isolated while preserving mutual-TCO packing and standalone `IS RECURSIVE` helpers.
- Compile literal byte-prefix tests (both direct prefix-helper calls and inlined `sliceEq (slice s 0 (sliceLen lit)) lit`) to a single length guard and `MK-VA(o:len) = lit` compare, handling empty byte literals without interning zero-length storage.

## 0.28.36

- Optimize the COBOL backend (`--backend cobol`) with zero-copy slice views (`BASED` views backed by literals, linkage buffers, and a compacting arena), small-helper inlining, `PERFORM` packing into shared paragraphs, mutual tail-call optimization, and native fixed-width integer arithmetic.
- Fix COBOL emitter correctness issues found during review: exact arena compaction bounds, `simplify_ir` shadowing capture, mutual-TCO self-call argument aliasing, `tail` flag leakage across `isolate/3` and single-constructor `match_on` arms, and empty or out-of-range slice views leaving a null `BASED` pointer under `cobc -debug` in `sliceUntil`/`sliceAfter`.
- Fix packed COBOL programs on GnuCOBOL 3.1.2 (Ubuntu 24.04): every `ENTRY` of a packed program, including the host `PROCEDURE DIVISION`, now receives its arguments in the same leading linkage slots `S1..Sk`, each a `PIC X` area sized to the smallest layout at that position with one `REDEFINES` view per layout. GnuCOBOL 3.1.2 keeps the linkage items of all entries in one list and clears items past the current call's argument count, so secondary `ENTRY` items declared after the host's items were null and calls through the exported wrappers crashed with SIGSEGV. The external `PROGRAM-ID` ABI is unchanged.

## 0.28.35

- **Windows x86_64 release binary (`mix.exs`, `.github/workflows/release.yml`, `scripts/release-windows-smoke.ps1`).** Adds the `windows_x86_64` Burrito target (`include_executables_for: [:unix, :windows]`), installs 7-Zip (`7zip` / `p7zip-full`) in the release workflow to unpack the Windows ERTS, and publishes `muro-<version>-windows-x86_64.exe` with its `.sha256` checksum as a raw executable. Splits publishing behind a `windows-latest` smoke job (`scripts/release-windows-smoke.ps1`) that verifies the checksum, `--version`, built-in `check`, `examples/half_ok.muro`, `std:bool.muro`, and `emit --backend rust` before any GitHub release assets are attached, and runs the build and both smokes (without publishing) on pull requests that touch release build inputs.
- **Windows update check, CRLF parsing, and path portability (`lib/muro/update_check.ex`, `lib/muro/parser.ex`, `lib/muro/emit/fsm.ex`, `lib/muro/emit/equations.ex`, `lib/muro/load.ex`, `manual/binary.md`).** Maps 64-bit Windows (`{:win32, _}` with `x86_64`/`amd64` or 64-bit `win32`) to `muro-<version>-windows-x86_64.exe`, adds `LOCALAPPDATA` and `USERPROFILE` cache fallbacks with CRLF tolerance in `Muro.UpdateCheck`, fixes an infinite recursion in `Muro.Parser.ident_char?/1` when a keyword is immediately followed by `\r\n` (CRLF) or a multi-byte UTF-8 grapheme, treats Windows drive-letter paths as absolute in FSM and equation display labels, recognizes backslash `muro_deps` paths in `Muro.Load`, and documents Windows download, checksum verification, `PATH` setup, and update-check behavior in `manual/binary.md`.
- **CI path filters and architecture-scoped Mix cache (`.github/workflows/ci.yml`, `test/muro_cli_test.exs`).** Narrows the `agda` and `dotnet` path filters from any file under `.github/workflows/` to `.github/workflows/ci.yml`, so a pull request that only edits `release.yml` or another non-CI workflow no longer runs Agda or .NET, and adds `${{ runner.arch }}` to the Mix cache key and restore prefix in the Elixir, Docs, and .NET jobs so arm64 self-hosted runners and x86_64 `ubuntu-latest` do not share `_build` caches.

## 0.28.34

- CI runs the live C# and F# tests, including CSharpier and Fantomas, on a .NET 8 runner. `MURO_REQUIRE_DOTNET=1` fails those tests when `dotnet` or a formatter is missing. Without that variable, a machine without them still skips those tests.

Follow-ups to #608 for C# (`--backend csharp-test`) and F# (`--backend fsharp-test`) namespace overrides, manifest schema validation, and integration docs.

- **C# `--namespace` override and manifest schema (`lib/muro/emit/csharp_test.ex`, `lib/muro/cli/emit.ex`, `lib/muro/manifest.ex`, `lib/muro/toml.ex`, `lib/muro/gen.ex`).** Adds optional `--namespace NAME` (`namespace:` in `Muro.emit_csharp_test/2` and `muro.exs`, `namespace = "NAME"` in `muro.toml`) to wrap emitted C# test classes in a file-scoped `namespace NAME;` declaration after `// <auto-generated/>` and `#pragma warning disable 1591`, preventing `CS0101` collisions when books with the same stem live in different folders of one `.csproj`. Validates dot-separated C# identifiers (including `@keyword` segments), keeps default output byte-for-byte unchanged, stays CSharpier-clean and `dotnet format --severity info`-clean, and refuses `module` on `:csharp_test` manifest entries instead of silently ignoring it.
- **F# `--namespace` override and manifest schema (`lib/muro/emit/fsharp_test.ex`, `lib/muro/cli/emit.ex`, `lib/muro/manifest.ex`, `lib/muro/toml.ex`, `lib/muro/gen.ex`).** Extends the same `--namespace NAME` flag and `namespace` manifest option to `--backend fsharp-test` so the top-level module declaration becomes `module NAME.<stem>Tests`, preventing `FS0247` collisions across subdirectories or same-fold stems (`word-kind.muro` vs `word_kind.muro`). Validates dot-separated F# identifiers (including double-backticked keywords), keeps default output byte-for-byte unchanged, stays default Fantomas 6 and 7 clean, and refuses `module` on `:fsharp_test` manifest entries instead of silently ignoring it.
- **Provenance header wording and SharpLSP integration docs (`manual/gen.md`, `manual/binary.md`, `manual/check-json.md`, `manual/csharp-test.md`, `manual/fsharp-test.md`).** Documents that `Muro.Gen`'s second provenance line keeps `mix muro.gen.` across `muro.exs` and `muro.toml` projects for header compatibility (while standalone binary users run `muro gen`), and adds editor and test-runner integration notes for SharpLSP covering UTF-8 byte vs UTF-16 columns, exit-0 axiom `unknown` status, `MissingEvidence` detection from `definitions`, right-to-left `DisplayName` parsing, and F# xUnit v2 `.fsproj` compilation order (`FS0988`).

Redesigns the F# (`--backend fsharp-test`) and C# (`--backend csharp-test`) `--impl` host interop contracts so idiomatic F# and C# host code works beyond primitives.

- **F# `--impl` host interop redesign (`lib/muro/emit/fsharp_test.ex`, `manual/fsharp-test.md`).**
  - Maps `Unit` (`tt`) to `()` (`unit`), `Opt T` to `'T option` (`None` in host-call facts, `Option<obj>.None` in standalone oracle facts, and `Some(...)`), `Bytes` to `byte[]` via `MuroValues.MuroBytes("hex")` (`global.System.Convert.FromHexString(hex)`) with `global.Xunit.Assert.Equal<byte[]>` for top-level byte assertions, and `Atom` to `string`, removing `MuroValues.Unit`, `MuroNone`, `MuroSome`, and `MuroAtom` wrapper unions.
  - Emits idiomatic curried F# calls (`global.MyApp.Pricing.add_u64 2UL 3UL`, `global.MyApp.Pricing.is_zero 0UL`, `global.MyApp.Pricing.unit ()`). **Breaking change for existing F# `--impl` users:** functions of two or more arguments are now called curried instead of tupled (`f a b` instead of `f (a, b)`); 0-arg and 1-arg functions are unchanged, and legacy tupled functions can be wrapped with a one-line curried adapter (`let f a b = Legacy.f (a, b)`).
  - Respects F#'s top-to-bottom `.fsproj` compile order for `data` types: facts that call a host module (`--impl` or a `param`/unreduced call of the file stem) construct data values using the host module's own discriminated union cases (`global.<impl>.<DataType>.<Ctor>` / `global.<impl>.<DataType>.<Ctor>(...)`), supporting single-constructor, multi-constructor, `[<RequireQualifiedAccess>]`, recursive polymorphic (`List<'A>`, `Tree<'A>`), and type-abbreviated DUs compiled before `<stem>Tests.fs`. Standalone oracle facts keep per-constructor single-case DUs in `module MuroValues`.
  - Reserves `None`, `Some`, and `Option` on test bindings and maintains byte-identical Fantomas 6 and 7 formatting across oracle and `--impl` modes.
- **C# `--impl` ergonomics (`lib/muro/emit/csharp_test.ex`, `lib/muro/cli/emit.ex`, `manual/csharp-test.md`).**
  - Maps `WBool` to plain C# `bool` (`true` / `false`), emitting `global::Xunit.Assert.True(...)` and `global::Xunit.Assert.False(...)` for literal `WBool` facts (and `Assert.Equal` when both sides are calls) and removing `MuroValues.MuroWBool`. **Breaking change for existing C# `--impl` users:** host methods for `WBool` now take and return `bool` instead of `MuroValues.MuroWBool`.
  - Emits marker interfaces `IMuroOpt` (implemented by `MuroNone` and `MuroSome<T0>`) and `IMuro<Data>` (implemented by the constructor structs of each multi-constructor `data` declaration) in `MuroValues` when used, and uses those marker interfaces for nested generic constructor type arguments so recursive ADTs (`List`, `Tree`) and nested `Opt` values have a single uniform runtime type.
  - Accepts an optional leading `global::` prefix on `--impl` / `impl:` (for example `--impl global::MyApp.Math`) while continuing to refuse malformed names and avoiding duplicate `global::` qualification.
## 0.28.33

Fixes C# (`--backend csharp-test`), F# (`--backend fsharp-test`), and shared manifest/CLI/JSON audit findings (slotted after #582 / 0.28.32).

- **C# formatter, analyzer, and edit-detection safety (`lib/muro/emit/csharp_test.ex`, `test/muro_emit_csharp_format_test.exs`).** Emits `// <auto-generated/>` and `#pragma warning disable 1591` at the start of the body (line 1 of `muro emit`, line 3 of `muro gen` right after Muro's provenance lines), so `dotnet format --severity info` (including Microsoft's default CRLF `.editorconfig` and xUnit1004 `Skip` preservation), CSharpier, and strict Roslyn builds (`AnalysisLevel=latest-all`, `EnforceCodeStyleInBuild=true`, `GenerateDocumentationFile=true`, `TreatWarningsAsErrors=true`) pass with zero changes, zero warnings, and `muro gen --check` intact.
- **Fantomas-clean F# emission (`lib/muro/emit/fsharp_test.ex`, `test/muro_emit_fantomas_test.exs`).** Emits output matching default Fantomas 6 and 7 formatting (blank line after `module`, payload single-case discriminated unions without leading `|` while nullary unions keep `|`, space before `(` on lowercase, leading-underscore, and backticked calls, single-line short and skipped facts, and 120-column wrapping for `Assert.Equal`, nested expressions, and `[<global.Xunit.Fact(...)>]`), keeping `muro gen --check` passing after running `fantomas`.
- **C# and F# codegen correctness (`lib/muro/emit/csharp_test.ex`, `lib/muro/emit/fsharp_test.ex`, `lib/muro/emit/equations.ex`).**
  - Escapes C# Unicode line terminators (`U+0085`, `U+2028`, `U+2029`) in `cs_char/1` and `one_line/1` (preventing CS1010).
  - Eliminates all C# identifier and scope collisions: `global::`-qualifies `Xunit.Fact`, `Xunit.Assert.Equal`, `System.Numerics.BigInteger`, `System.Globalization.*`, and every `--impl` call (removing `using` directives); adds `ReferenceEquals` to `@object_methods`; reserves `<stem>Tests` on test methods; suffixes constructors colliding with `object` or synthesized `record struct` members (`Equals`, `ReferenceEquals`, `GetHashCode`, `GetType`, `ToString`, `Finalize`, `MemberwiseClone`, `PrintMembers`, `Deconstruct`); and avoids `T0`/`F0` type-parameter and field collisions (`MT`/`MF`).
  - Eliminates F# shadowing and keyword compile errors: `global.`-qualifies `Xunit.Fact`, `Xunit.Assert.Equal`, `System.Int64.MinValue`, `System.Globalization.*`, and every `--impl` call (removing `open Xunit` and `open System.Globalization`), and adds `params`, `__LINE__`, `__SOURCE_FILE__`, and `__SOURCE_DIRECTORY__` to `@keywords`.
  - Adds machine word types (`U8`, `U32`, `U64`, `I64`, `WBool`, `Opt`) to `Muro.Emit.Equations.type_class/2` for word-capable test suites so word-typed `param` equations emit runnable facts.
  - Computes used `MuroValues` helpers purely from retained facts so oracle mode and skipped equations no longer emit unused helper declarations.
- **Shared manifest, CLI, and `check --json` fixes (`lib/muro/init.ex`, `lib/muro/emit/equations.ex`, `lib/muro/cli.ex`, `lib/muro/cli/emit.ex`, `lib/muro/check/report.ex`, `lib/muro/gen.ex`).**
  - Hyphenates backends (`csharp-test`, `fsharp-test`, `rust-test`) in `Muro.Init.toml_source/2` and `cargo_block/2` so generated `muro.toml` and `Cargo.toml` metadata load cleanly in `muro gen` and `muro skills add`.
  - Canonicalizes paths and handles `..` in `Muro.Emit.Equations.display_book/2` (fixing macOS symlink and sibling-CWD `DisplayName` paths while keeping relative paths under CWD).
  - Fixes duplicate trailing newlines (`\n\n`) on stdout in `Muro.CLI.Emit` for `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test`.
  - Exempts `--json` CLI invocations from `Muro.UpdateCheck.notify/0`, preserves source order of `param` declarations in `Muro.Check.Report`, and classifies `--max-states` exhaustion as `"unknown"` instead of `"failed"`.
  - Reports explicit CRLF line-ending and UTF-8 BOM diagnostics in `Muro.Gen.classify/7` instead of a generic mismatch message.
  - Updates `manual/csharp-test.md`, `manual/fsharp-test.md`, `manual/gen.md`, `manual/check-json.md`, `manual/binary.md`, CLI help pages, and regenerates `test/fixtures/emit-examples.digest` for 0.28.33.

## 0.28.32

Adds a Muro semantics for the Core Erlang subset accepted by `muro lower --from beam` under `core-erlang/` (`core-erlang/book.muro`), checked by `mix muro.check core-erlang/book.muro` with no axioms and no holes (first cut of #548). The manual page is [Core Erlang semantics](manual/core-erlang.md).

- **Pure-fragment lowering agreement (`core-erlang/value.muro`, `core-erlang/fragment.muro`).** Imports `BVal` from `lib/muro/beam/runtime.muro`, defines environments (`Env`, `env_get`), models the pure expression fragment (`SExpr`, including literals, variables, cons, tuples, empty map, one-variable `let`, `seq`, guard `try`, and the full unary/binary/ternary BIF allowlist including `erlang:is_record/2,3` and `Elixir.Map` argument reordering), and proves `lower_agrees : Π (e : SExpr) → Π (+ env : Env) → {seval e env ≡ sinterp (slower e) env : BVal}` via `bind_cong`.
- **Fuel-bounded subset evaluator and mailbox step (`core-erlang/semantics.muro`).** Models `CTerm`, `Mod`, pattern matching (`pmatch`, `pmatch_spine`, `pmatch_kvs` with subset map lookup, aliases, and uniform `b_err` propagation), guards (`guard_of` and `catch_guard` preserving both `b_err "overflow"` and `b_err "out of fuel"` so later clauses cannot succeed after overflow or fuel exhaustion), single- and multi-value `case` / `let`, `c_if`, `c_fail`, `c_field`, local calls (`c_apply`), and single-mailbox `gen_server` steps (`gs_init`, `gs_step`, `gs_cont`), checked by closed `refl` equations including tuple-record `is_record/2,3`, `badrecord`, and fuel-bound guard preservation.
- **Docs & test (`manual/core-erlang.md`, `manual/beam.md`, `manual/manifest.yml`, `AGENTS.md`, `llms.txt`, `test/muro_core_erlang_test.exs`).** Documents what is proved versus unchecked (the correspondence with Elixir's `Muro.Beam.Lower` and with ELTE remains unchecked) and checks `core-erlang/book.muro` with zero axioms in ExUnit.

## 0.28.31

Extends `muro lower --from beam` to accept Erlang tuple records (`-record(name, {...}).`) across field access, single- and multi-field record updates, patterns, and `erlang:is_record/2,3`, while continuing to refuse OTP 29 native records (`-record #name{...}.`) with clear record-specific diagnostics (#549).

- **Tuple-record reads, updates, and `badrecord` fallbacks (`lib/muro/beam/reader.ex`).** Accepts compiler-generated `primop 'match_fail'({'badrecord', _})` fallbacks inside `case` (matching `case_clause` and `badmap`) and lowers them to `b_err "badrecord"`, while continuing to refuse non-compiler-generated `badrecord` `match_fail` primops. Field access (`S#st.stock`), record updates (`S#st{stock = V}` via `setelement`), record defaults, zero-field records, nested record reads/updates, and disjunctive record guards are lowered and checked against live BEAM execution.
- **`erlang:is_record/2` and `erlang:is_record/3` (`lib/muro/beam/reader.ex`, `lib/muro/beam/lower.ex`, `lib/muro/beam/runtime.muro`).** Adds `{:is_record, 2}` and `{:is_record, 3}` to the pure expression and guard BIF allowlists and lowers them to `b_is_record2` / `b_is_record3` in `lib/muro/beam/runtime.muro` (strict left-to-right evaluation, non-atom tag `badarg`, size `<= 0` returning `false`, atom size matching OTP 29 native-record queries as `false` for every lowered `BVal`, and any other size yielding `badarg`).
- **Native-record refusals (`lib/muro/beam/reader.ex`, `manual/beam.md`).** Refuses OTP 29 native-record expressions, patterns, literals, `record_field` primops (in bodies and guards), `erlang:is_record/1`, `is_native_record`, and `is_record_accessible` with messages naming Erlang native records.
- **Verification (`test/muro_beam_test.exs`, `test/fixtures/beam/`).** Replaces the old `refuse_record_field.erl` / `refuse_record_update.erl` fixtures with `record_ops.erl`, `record_stock.erl` / `record_stock.exs`, `record_native_query.erl`, and `refuse/refuse_native_{record,field,pat,update}.erl`, verifying live BEAM agreement on tuple-record operations, faults, guards, nested updates, `--print-muro` round-trip checking, and interleaving exploration.

## 0.28.30

Extends `Muro.Tower` (`--safe --without-K`) with a horizontal cross-implementation migration kernel (`agda/Muro/Tower/Migrate.agda`), cross-VM mid-application migration between two distinct call-by-value virtual machines with one-shot capability non-resurrection (`agda/Muro/Tower/Migrate/VM.agda`), bidirectional protocol migration between `ZeroHeapMicroSys` and `MachineImgSys` (`agda/Muro/Tower/Protocol.agda`), and validated Elixir session checkpointing and cross-engine migration (`lib/muro/ir/session/migrate.ex`).

- **Cross-implementation migration kernel (`agda/Muro/Tower/Migrate.agda`).** Defines safe-point seeding (`EnterOn`, `Enter`, `id-enter`, `enter-comp`, `enterOn-comp`, and reachability-derived `enterViaComplete`), interrupt-and-seed records (`Migrated`, `resumeState`, `migrateObsOn`, `migrateObs`, `migrateWeakOn`, `migrateWeak`, and bounded interrupt recovery `migrateWeakOn-recBound` / `migrateWeak-recBound`), post-migration trace splicing and continuation completeness (`spliceAbs`, `migrate-resume-obs`, `migrate-resume-weak`, `migrate-complete`), multi-hop migration chains (`MigChain`, `migChain-path`, `migChain-always`), composition of vertical multi-layer spans with horizontal migration (`MigratePlan`, `FullImpl`, `fullImpl-comp`, `fullImpl-migratePlan`, `migratePlan-tower`), and monotonic one-shot capability non-resurrection (`Irreversible`, `OneShotCap`, `PathUsesCap`, `no-second-cap-use`, `migrate-cap-stays-spent`, `migrate-no-cap-reuse`, plus counterexample `UnfaithfulSeedCounterexample.unfaithful-allows-double-fire` when `cohState` is dropped).
- **Cross-VM and protocol migration (`agda/Muro/Tower/Migrate/VM.agda`, `agda/Muro/Tower/Protocol.agda`).** Models small-step call-by-value `CBVSys` (`BTm`, `cbvStep-det`, `cbvOneShotCap`) alongside two concrete machines: `CEKSys` (lexical closures `CVal` / `CEnv` and continuation frames `Frame`, delayed variable lookup, `cekSpan`, `cek-fullImpl`, `cek-weakSim`) and `SubstZipSys` (environment-free closed-term zipper `ZFrame`, eager de Bruijn `binst`, and two-phase `szBetaLatch` / `szWriteLatch`, `substZipSpan`, `substZip-fullImpl`, `substZip-weakSim`). Derives `cekToSubstPlan` and `substToCekPlan`, proves closed witnesses `ex-vm-mid-app` (interrupting `CEKSys` at a non-safe administrative mid-application state after a capability write, recovering in 3 focus steps, and finishing on `SubstZipSys`), `ex-vm-roundtrip` (`CEKSys → SubstZipSys` mid-latch `→ CEKSys`), `ex-vm-cap-stays-spent`, and `ex-vm-second-write-stuck`, and proves bidirectional protocol migration (`zhToMach-migrate`, `zhToMach-recBound`, `zhToMach-resume-Leg`, `machToZh-migrate`, `machToZh-resume-Leg`) between `ZeroHeapMicroSys` and `MachineImgSys`. `Muro.Tower.Migrate.VM` models a standalone unary CBV λ-calculus with `Nat` and `bwrite`, not `Muro.Syntax.Tm` or `Muro.Grade.GTm`.
- **Validated Elixir session checkpointing and cross-engine migration (`lib/muro/ir/session/migrate.ex`, `test/muro_tower_migrate_test.exs`).** Adds `Muro.IR.Session.Migrate` (`prepare/3`, `prepare_file/2`, `checkpoint/3`, `resume/3`, `migrate/4`, plus `Machine` and two-phase `:ready` / `{:latch, …}` `Micro` steppers) bridging emitted `:elixir` session states, compiled `Muro.IR.Session.Machine` states, and two-phase `:micro` states under `"muro.session.checkpoint/v1"` maps without altering emitted session logic. Validates reachable state ids, step labels, incoming binder scopes, payload types (string-keyed records, single-pass host-to-wire constructor normalization, and weakening `Vec` length indices whose binder is later shadowed), and disjunctive per-path `esend`/`erecv` evidence bounds on export and resume, refuses dead jumps, `:stuck` transitions, and unknown `env` keys without interning dynamic atoms, and refuses sessions with a `case` on a `run` or a `repr` payload.

## 0.28.29

Adds `--backend cobol` (`Muro.emit_cobol/2`, `mix muro.emit`, `muro gen` with `kind: :cobol`, and `muro init --backend cobol`). The image is one free-format GnuCOBOL file, `<stem>.cob`. The page is [COBOL](manual/cobol.md). There is no verified compilation.

- Each reachable `run` is a subprogram. A recursive run is `IS RECURSIVE` with `LOCAL-STORAGE`. A non-recursive run, and a self-tail-recursive run, use `WORKING-STORAGE`. That storage is single-threaded within one OS process. A self-tail call is `GO TO MURO-LOOP`.
- `Nat` is a checked 64-bit word. A closed numeral above 2^64−1 is refused (`cobol: nat literal`), and `suc` traps at 2^64−1. `U8`, `U32`, `U64`, `I64`, and `WBool` are native binary. Word arithmetic is binary `ADD`, `SUBTRACT`, `MULTIPLY`, and `DIVIDE ... REMAINDER`.
- A slice or a string is a length plus a fixed `PIC X` buffer of 4096 octets. A closed literal longer than that is refused at emit time (`cobol: slice literal exceeds 4096`). A concatenation past that stops the process with status 1 (`cobol: slice capacity` on the standard error stream, then `STOP RUN RETURNING 1`).
- A session, a choreography, a keyed family, a temporal formula, a stream, a lambda, a fold, an F32 operator, polymorphic data, indexed data, and recursive data are refused.
- A file that emits bitwise `and`, `or`, or `xor` defines `MURO-BITOP`. Linking two such files into one binary collides on that program id. The header comment is `*>`.
- CI installs GnuCOBOL and sets `MURO_REQUIRE_COBC` so the live tests compile with `cobc -free` and compare the program with `Muro.Run`.
- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.29.

## 0.28.28

- **`rustfmt`-clean Rust emission (`--backend rust-test`, `--backend rust`, and `rust-runtime`, #605).** `cargo fmt` with default settings (Rust editions 2021 and 2024) is now a no-op on generated `.rs` files, so running `cargo fmt` no longer causes `muro gen --check` to report hand-edited targets.
  - **`Muro.Emit.RustTest` (`lib/muro/emit/rust_test.ex`).** Formats `assert_eq!` assertions and nested expressions directly to match default `rustfmt` (`max_width = 100`, `fn_call_width = 60`, `array_width = 60`, `short_array_element_width_threshold = 10`, macro calls without trailing commas, and `overflow_delimited_expr`), hoisting long string literals, long byte slices, and calls whose flat form fits in `max_width` while the argument list exceeds `fn_call_width` into `let` bindings so emitted test suites are identical under `rustfmt` editions 2015, 2021, and 2024 with no `#[rustfmt::skip]`.
  - **`Muro.Emit.Rust` (`lib/muro/emit/rust.ex`).** Formats the inner `#![allow(...)]` attribute and `runtime_source/0` (shared and inline runtime) to match default `rustfmt` across editions 2021 and 2024, and attaches stable outer `#[rustfmt::skip]` to dynamically generated top-level book items (`atom_enum`, data declarations/impls, `run` functions, `pub mod muro__sessions`, and `pub mod muro__choreographies`), keeping `rustc -F unsafe_code -D warnings` clean across editions without edition-2021-vs-2024 formatting conflicts.
  - **Verification.** Adds `test/muro_emit_rustfmt_test.exs` verifying `rustfmt --edition 2021` / `2024` (and `2015` for `rust-test`) plus `muro gen` → `rustfmt` → `muro gen --check` on the #605 `box.muro` reproduction, torture cases, and example fixtures; updates the four `test/fixtures/native-main/*/*.rs` fixtures and regenerates `test/fixtures/emit-examples.digest`.

## 0.28.27

The Elixir backend emits faster pure-BEAM code for byte folds and case-insensitive header-name comparisons, with the same results as before.

- Compiled `:binary` patterns for literal needle scans are cached in `:persistent_term` through `muro_hot_pat_N/0`, so the pattern is compiled once per module instead of on every call.
- Hot-byte skip scans emit a named tail-recursive `muro_hot_loop_N` over sub-binaries instead of indexed reads.
- Short character-class scans (`muro_cls_scan_N`) walk binaries of at most 64 bytes with sub-binary clauses and byte guards, and fall back to `:binary.match` for longer inputs.
- Case-insensitive ASCII equality of two slices emits `muro_ieq/2`, and a comparison against a bytes literal is inlined as a clause with `Bitwise.bor(byte, 32)` guards.
- A `sliceFold` whose accumulator is a single-constructor `unboxed data` value with two or more fields, and whose step matches that accumulator and calls a helper on it, passes the fields as separate arguments to `muro_fold_N`, so the tuple is not rebuilt on every byte.

## 0.28.26

Formalizes `Muro.IR.Check` on the 14-constructor `Muro.IR.Term` / `Fun` image under `--safe --without-K`, upgrades `Muro.Tower` ANF lowering to layout- and grade-aware `anfTypedProg` with `Muro.IR.Check` preservation, adds a second verified IR pass (post-ANF within-scope pure-call common subexpression elimination, `cseProg`) composed into a 3-pass vertical lowering tower, and aligns `lib/muro/ir/check.ex` on four edge cases uncovered by the proof.

- **IR layout and grade checker (`agda/Muro/IR/Check.agda`).** Executable `--safe --without-K` model of `Muro.IR.Check` (`checkTm`, `checkFun`, `checkProg`) on the 14-constructor `Muro.IR.Term` / `Fun` language: live layout well-formedness (`liveLayOk`, `bookWf`), structural `layoutAgree` (`opaqueL` wildcard at nested positions), path-sensitive `linearG` / `affineG` / `reuseG` accounting across `liveP` and `deadP` (`Abort` and empty matches), `Data` vs non-`Data` `reuseCaptureOk`, `predGrade` on `Nat` and `Opt` scrutinees, constructor and call arities, layouts, and reuse-capture checks, stream step resolution and capture reuse-capture checks (`streamCapsOk`), and match exhaustiveness (`exhaustOk`), plus 24 closed `-- agree-ir-check:*` equations tested against Elixir in `test/muro_ir_tower_agree_test.exs`. Closures (`Lam`, `Appv`, `arg_grade_of`), loops/folds (`bfold`, `loop`, `inout`), strings, bytes/slices, `F32`, and `{:nat, n}` numerals remain Elixir-only.
- **Typed ANF and `Muro.IR.Check` preservation (`agda/Muro/Tower/IR/Check.agda`).** Defines `anfTypedTerm`, `anfTypedFun`, and `anfTypedProg` assigning inferred live layouts (`nonErased (inferLay …)`), `affineG` to lifted scrutinee temporaries, and `reuseG` / `linearG` to other lifted operand temporaries via `restrictedFree`. Proves `anfTyped-inTail`, `anfTypedProg-inTail`, same-fuel `ev` equivalence (`anfTyped-ev-closed` via `SameExec` to `Muro.Tower.IR.anfProg`), and `Muro.IR.Check` preservation (`checkProg-anfTyped` under `anfReuseSafeProg`, and `checkProg-anfTyped-dataReuse` when all `reuseG` sites have `Data` layouts), together with two closed sharpness counterexamples (`ex-anfTyped-floated-let-in-nondata-reuse`, `ex-anfTyped-floated-scrut-in-nondata-reuse`) showing that `noFloatedRestricted` (which rejects local `linearG`/`affineG` `Let`, `Letp`, and non-atomic `Match` scrutinees) is required on non-`Data` `reuseG` sites for local restricted `Let` and non-atomic `Match`. Unlike `lib/muro/ir/anf.ex`, `anfTypedProg` still renames every binder and positional `Stream` capture key to `%n`, maps unbound names to `"u"`, lifts every non-atom operand, and replaces erased-let RHSs with `Ze`.
- **Post-ANF pure-call CSE and 3-pass vertical Tower (`agda/Muro/Tower/IR/Share.agda`, `agda/Muro/Tower/IR.agda`).** Defines within-scope duplicate-call CSE (`cseTm`, `cseTerm`, `cseFun`, `cseProg`) sharing dominated `Let x₀ lay₀ reuseG (Call f args) body` bindings whose arguments are unrestricted atoms and invalidating entries on binder or argument shadowing (`killVar`). Proves `InTail` preservation (`cse-inTail`, `cseProg-inTail`), call-count non-increase (`callCount-cse-≤`) and closed strict reduction (`ex-cse-reduces-calls`, 2 → 1 calls), unconditional same-fuel `ev` equivalence (`ev-cse`, `cse-ev-closed`), unconditional `Muro.IR.Check` preservation (`checkProg-cse`), 2-pass multi-function and 3-pass vertical spans (`anfTypedSpan`, `cseSpan`, `anfToCseSpan` for any `prog : List Fun`, and `coreToCseSpan` with `coreToCse-assoc` at `prog = []`), and end-to-end checked 2-pass lowering (`lowerToCse-checked`, `lowerToCse-checked-dataReuse`). `lib/muro/ir/share.ex`'s cross-function inlining, fold-cost budget, stop discovery, dead-arm pruning, and `relax_fun/1` grade relaxation remain differential-tested Elixir passes outside the Agda theorem.
- **Elixir `Muro.IR.Check` alignments (`lib/muro/ir/check.ex`, `test/muro_ir_tower_agree_test.exs`).** Makes `layout_agree/4` delegate to structural `layouts_agree?/2` so `:unknown` and `:opaque` act as wildcards inside nested `:pair`, `:opt`, `:stream`, `:fn`, and `:data` layouts (including ANF of `(matchEmpty e …, 0)`); walks `:stream` captures before `seed` in `check_tm` and `tuple_children` (matching `Muro.IR.Eval`, `Muro.IR.Anf`, and `:bfold`); checks and drops match-arm binders innermost-first (`List.foldr`) and pads extra arm binders with `:unknown` in `bind_arm/4` so duplicate `:linear` arm binders `["x", "x"]` are rejected while duplicate `:affine` wildcards `["_", "_"]` still pass; and rejects direct or nested `:erased` inside compound layouts (`erased_in_lay?/1`) on function parameters, returns, live `let`s, word operations (`{:wrd, ...}`), closures `lam`s, typed matches, and loop binders.

## 0.28.25

- **`repr` match evidence on constructor-decoded fields (#593).** A `match` evidence field is checked at decode when the scrutinee is an earlier field whose value is a constructor Elixir, JavaScript, Go, and Python can tell apart: a `signed` number (including the `Nat` magnitude binder), `boolean`, an enum `repr`, `nullable` of each of those and of `Nat` or `String`, and a nested `match` on the payload. Decode refuses the value with the constraint error when the selected arm is `Empty` or does not hold. Encode drops the field. A `match` evidence field the repr cannot check, including a `match` on `Nat`, a nested `match` on the `Nat` payload of `Maybe Nat`, or a `Maybe Nat` or `Maybe String` `match` whose arms are not constraints, is refused with a message that names the field, instead of a field-count mismatch or, for an erased field, being silently accepted. On `signed decimal s rounded`, a negative host number that rounds to zero decodes as the non-negative constructor over 0, the same rule as negative zero.

## 0.28.24

`muro lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]` (and `mix muro.lower`) lowers a pure, total subset of Rust into a Muro book so laws stated as Muro `evidence` definitions can be checked by `muro check` and optionally emitted back as Rust tests with `--backend rust-test`. A hand-written Elixir lexer and parser (`Muro.Lower.Rust.Lexer`, `Muro.Lower.Rust.Parser`, `Muro.Lower.Rust.Lowerer`) supports `fn` with typed parameters and explicit return types, named/tuple/unit `struct`s, unit/tuple/named `enum`s, `const` items, `#[derive(Clone, Copy, Debug, PartialEq, Eq)]`, `bool`, `u8`, `u32`, `u64`, `i64`, `()`, tuples, `Box<T>` (with `Box::new` and `*b` unboxing for recursive algebraic data), `Option<T>` (for integers and declared structs/enums), immutable `let` bindings, blocks, `if`/`else`, exhaustive `match` (including nested, integer-literal, struct, tuple, enum, `Option`, and binding-free `|` patterns), field access, struct update syntax, tail `return`, boolean and bitwise operators, comparisons, and direct and mutual structural recursion. Integer arithmetic follows the explicit wrapping/checked policy: only `wrapping_add`, `wrapping_sub`, `wrapping_mul`, `wrapping_neg`, `checked_add`, `checked_sub`, `checked_mul`, `checked_div`, and `checked_rem` are lowered, while bare `+`, `-`, `*`, unary `-`, `/`, `%`, `<<`, `>>`, and `as` casts are refused with `line:col` messages. Out-of-subset constructs (`unsafe`, `mut`, assignment, references/borrows, non-`Box` dereference, loops, closures, generics, lifetimes, traits, `impl`, macros, `async`/`await`, `mod`/`use`, methods, `?`, floats, strings, slices/arrays, unsupported integer widths, and unsupported attributes) are refused with `line:col` messages naming the construct and exit 1 without writing `-o`. Five examples with laws (`traffic`, `point`, `lookup`, `int_list`, and `tree`) live under `examples/lower-rust/`, with behavioural round-trip tests (original Rust vs lowered-then-emitted Rust) and live `rustc --test` checks in `test/muro_lower_rust_roundtrip_test.exs`. The page is [Lowering Rust](manual/lower-rust.md).

## 0.28.23

`muro lower --from beam FILE.beam ... --spec SPEC.exs` (and `mix muro.lower`) lowers compiled Erlang `gen_server` and Elixir `GenServer` modules into Muro and checks a stated invariant, reply expectations, and a final condition over every interleaving of a bounded set of client scripts against one server (first slice of #543, part of #508; #547). The front reads the Core Erlang (`core_v1`) of each `.beam` through its `debug_info` backend and walks it with the OTP `:cerl` API, so one front covers Erlang compiled with `debug_info` and Elixir compiled with `debug_info: true`; a module without `core_v1` is refused. Core annotations keep source lines and files, so refusals and counterexample traces point back to the original `.erl` or `.ex` line. The subset is one server module whose `init/1` returns `{ok, State}`, `handle_call/3` returns `{reply, Reply, State}`, and `handle_cast/2` returns `{noreply, State}`, with integers, atoms, tuples, lists, maps with literal keys, and plain Elixir structs, plus patterns, guards, `case`, `let`, `if`/`cond`, local calls to pure helpers, and an allowlist of pure BIFs. Each callback is lowered to Muro terms over a `BVal` term universe, type-checked by the Muro checker, and evaluated by `Muro.Check.normalize/3`; `--print-muro` prints the lowered book. The client spec is an `.exs` map literal that is parsed, never evaluated, and gives the init argument, the client scripts of calls and casts, optional branches and reply-dependent steps, reply `expect` patterns, an `invariant`, and an `ensures` condition. A bounded breadth-first explorer walks server state, mailbox, and clients, with per-sender FIFO mailbox order and free scheduling between clients, and prints a shortest counterexample on a violation. Anything outside the subset, including `handle_info/2`, `terminate/2`, other return shapes, `send`, `receive`, `spawn`, ETS, I/O, and Erlang record field access or update, is refused with `<file>:<line>: <module>:<function>/<arity>: <reason>`, never approximated. Integers are lowered as checked signed 64-bit (`I64`): out-of-range literals are refused and overflow gives an error instead of wrapping. The explorer is finite model checking and the lowering is tested, not proved; the ELTE Core Erlang Formalization is the intended reference semantics, and no proof relates this lowering to it yet. The page is [BEAM lowering](manual/beam.md).

## 0.28.22

`agda/Muro/DescentAccept.agda` (`--safe --without-K`) extends `InWalk` (with `InWalkL` on branch lists) across every inductive former of `Muro.Frag` except nullary `WBool` (`f-wbool`) and the `F32` scalars (`f-f32ty`, `f-f32`): `match` on Unit and Empty, declared data types, constructors and constructor spines (`fromCtorSpine`), `match` on declared data (`fromMot`, `fromBrs`, `fromArm`, tracking recursive constructor fields in `RecSt.smaller`), products, pairs, `let` (`letp`), identity, and `rewrite`. `accepted-single` takes `GoodSig σ` (`FragSig σ` plus constructor telescopes `GoodSig.tel`, proved from `checkSig` and `FragSig` by `Muro.WfData.checkDatas-sound`), because `mData` needs constructor telescopes for `instParams` to agree with `instTel`, `clashes` to yield `Clash`, and `checkBr` to agree with `Arm` (`mData-needs-tel`). Outside `mData` (`hasMData iw ≡ false`, including constructor spines, pairs, `letp`, identity, `rewrite`, and the previously covered fragment), `accepted-single-frag` proves the same `DefDescends` and `CallsA` certificate from `FragSig σ` alone. Coinductive forms (`ν`, `unfold`, `uncons`) stay with `Muro.Productive`; nullary `WBool`, other machine words, `I64`, `F32`, and `Tensor` stay outside `InWalk`. Descent-implies-termination, mutual blocks, `[self]` component derivation, evaluation termination, normalisation, and `Empty-evid` remain open.

## 0.28.21

- **Erased evidence fields and convoy-match emission (#587).** `Muro.Repr` now checks erased evidence fields (`Π (- ord : Le (suc start) stop)`) in Elixir, JavaScript, Go, and Python decoders while keeping them omitted from runtime constructor slots and wire encodings. `Muro.IR` and `Muro.Emit` now lower convoy `match` expressions whose motive returns an erased `Π` (such as `match (compare a b) motive (λ (o : Ordering) → Π (- h : CompareAt a b o) → R) … (compare-sound a b)`) across Elixir (`Muro.Emit`, `Muro.Run`), Python, JavaScript, Go, C, Rust, Zig, and Rattle, so a `run` can construct an evidence-bearing value using `compare` and `compare-sound` without runtime proof overhead.
- **Fuel-free closed `Le` reduction (#588).** `Muro.Check` pins the structural `std:le.muro` `Le` definition in `spec_ops` and decides `Le m n` directly on closed `Nat` expressions (including large numerals, Unix timestamps, `plus`, `strLen`, and `Le 0 n`) in constant fuel during full unfolding, while leaving open terms and shadowed local `Le` definitions unchanged.
- **`repr` scales, nullable operands, disjunctions, and `String` text constraints (#589).** Adds `string` / `String` as a `repr` shape across Elixir, JavaScript, Go, and Python. Extends `Muro.Repr` evidence-field checking to: refuse `Le` between fields of mixed numeric scales (`decimal s1` vs `decimal s2`, `decimal s` vs `integer`, `timestamp` vs `timestamp minutes`) at `muro check`; check `match` constraints over earlier `Maybe` fields (directly or via `spec` helpers such as `StopAfter`); check structural `Or` / `Either` / `⊎` disjunctions (deciding left first); and check `String` constraints (`strLen` inside `Le`, `{a ≡ b : String}`, `{strEq a b ≡ wtrue|wfalse : WBool}`, `spec`-unfolded finite membership such as `Elem`, and byte-prefix `sliceEq (slice (strBytes s) …)` checks).
- **Machine-readable word list (`muro words` / `mix muro.words`, #590).** Adds `muro words [--json]` and `mix muro.words [--json]` backed directly by `Muro.Words` (no drift from the parser or lexer), printing one sorted word per line or a `muro.words/v1` JSON document with each word's grammar contexts, `lexer` flag, and lexer `kind` when classified (including parser-only contextual words `unboxed` and `init` with `"lexer": false`, and adding `match` to term words).
- **Named constraint refusals and argument locations (#591).** When a constructor argument's expected type reduces to `Empty` during checking, `Muro.Check` now names the constructor, field binder, unsubstituted constraint, and bound field values (for example `span field ord: Le (suc start) stop is false at start = 5, stop = 2 (cannot convert Unit ≁ Empty)`) and reports the exact `line:col` of the failing argument in both CLI output and `muro check --json`. Emitted `repr` decoders now include the constraint field's binder name (`String` or `nil`/`null`/`None`) alongside its index across Elixir (`{:constraint, ctor, index, name}`), JavaScript/TypeScript (`name: string | null`), Python (`"name": str | None`), and Go (`Args[2]`).

## 0.28.20

`--backend mbi` (`Muro.emit_mbi/2`, `Muro.Emit.Mbi.render/1,2`, `Muro.Emit.Mbi.erase/1,2`, and `Muro.Emit.Mbi.erase_in/4,5`) now follows type-directed erasure (`Muro.Beam.eraseIn`) on inline terms and extends it in Elixir to top-level `run` / `run internal` `(gref …)` calls (such as polymorphic `id Nat x`), numerals, `%1` (`:linear`), and `(c, t)` grade pairs, replacing the unread argument of an erased-`Π` application (`⇒-app-era`, including `-`, `(0, …)`, and `([0, 0], …)` after fuelled weak-head type reduction through definitions, annotations, `β`, and `Nat` matches) with `gze` (`(gapp f gze)`). When no `Π` is exposed (untyped raw terms or out-of-fuel types), Elixir erases the argument as a live `(gapp f a)` with a `nil` synthesized type. Unread erased arguments no longer fail with `mbi:typ`, `mbi:nat`, `mbi:data`, `mbi:id`, or `mbi:pair`, no longer pull uncalled `run internal` definitions into `(defs …)`, and preserve `.mbi` `boundary 1` de Bruijn binder slots and all existing `examples/images/*.mbi` files byte for byte.

- **Agda (`agda/Muro/Beam.agda`, `agda/Muro/Tower/Wall.agda`).** Adds fuelled call-by-name type weak-head reduction (`stepTy`, `whnfTy`, `viewPiTy`) and type-synthesizing erasure (`eraseTyped`, `eraseIn`, `eraseClosed`, `appPiOk`, failing with `"app"` when `whnfTy` exposes no `Π`, unlike Elixir's `nil`-typed live fallback) alongside context-free `erase`, proves `whnfTy-≈`, derivation-pinned `beam-decide-eraseIn-⇒`, `beam-decide-eraseIn-⇐`, `beam-decide-eraseIn-closed` (`eraseOf⇒` / `eraseOf⇐`), and `eraseIn-erased-arg-irrelevant` under `--safe --without-K` across all 12 constructors of `BeamEra⇒` / `BeamEra⇐` (including inline `be-app-era` at arbitrary `spec` arguments and `be-clam` under domain conversion, with closed examples `ex-erased-app-in`, `ex-erased-type-app-in`, `ex-poly-erased-in`, and `BeamAliasExample.ex-alias-erased-in`), and proves `eraseIn ≡ erase` and `showPure` agreement on live derivations whose callee types reduce to `Π` within fuel (`eraseIn-agrees-erase-⇒`, `eraseIn-agrees-erase-⇐`, `eraseIn-agrees-erase-closed`, `ex-live-agrees`; outside that fuel/fragment, byte-identical images rest on Elixir's `nil` fallback and the golden tests). Top-level `gref` calls, numerals, `%1`, and `(c, t)` grade pairs remain Elixir extensions outside the Agda theorem.

## 0.28.19

Adds a reusable `--safe --without-K` reachability span kernel (`agda/Muro/Tower.agda`) and three instantiations (`agda/Muro/Tower/IR.agda`, `agda/Muro/Tower/Wall.agda`, `agda/Muro/Tower/Protocol.agda`, no postulates, holes, `TERMINATING`, or cubical primitives), wired into `Makefile` (`agda-safe` and `scripts/agda_plan.py`), `agda/Muro.agda` (`Tower`, `Tower.IR`, `Tower.Wall`; `Tower.Protocol` stays unimported alongside `Muro.Family`), and `test/muro_agda_plan_test.exs`. New semantic results: `ev-anf`, `anf-inTail`/`anfFun-inTail`/`anfProg-inTail`, `beam-decide-erase-*`, `exec0-erase`/`auth-ghost-erasure`, and `zhMicro-complete`/`zhProto-climbUp-Leg`/`zhProto-complete-Leg`, alongside Tower-vocabulary restatements of existing theorems (`coreToAnfSpan`, `ownWallTower`, `cone-always-via-tower`, `nodePath⇒Leg`/`leg⇒nodePath`).

- **Span kernel (`agda/Muro/Tower.agda`).** Models transition systems as free path categories (`Sys`, `Path`, `Mor`) and implementation layers as spans of safe points (`Span C A`) with state-fibered vertical reachability composition (`_∘ₛ_`; trace fidelity relies on state-carried history). Proves composition for `ReflectsReach` (no section law), `ForwardSim` (requiring 1-step concrete successors of safe points to be safe points), stutter- and recovery-ranked `WeakSim` (`weakPath`, `weakSim-forwardSim-comp`, `RankBound`, `rankBound-comp`, `recLenBound`, bounding silent stuttering in `Apex S` and concrete recovery length `pathLen (relRec r) ≤ rank r` without requiring `ReflectsReach`, `Observable`, or `Complete`), `Complete`, and `Observable` (`observable-comp`, requiring lower `Complete`, with counterexample `ObsCounterexample.obs-alone-not-composable`), mutual apex-reachability and state-bijection span laws (`comp-idˡ`, `comp-idʳ`, `comp-assoc`), `climbUp` (carrying `(o , prec) ≡ obs c`), `transfer-always`, `transfer-always-weak` (establishing `PC c` at every reachable concrete state `c` via `Rel`), and `transfer-always-weak-rec`.
- **IR ANF lowering (`agda/Muro/Tower/IR.agda`).** Defines an ANF pass (`anfTerm`, `anfFun`, `anfProg`, `anfLowerProg`) over all 14 `Muro.IR.Term` constructors, proving structural normalization (`anf-inTail`, `anfFun-inTail`, `anfProg-inTail`) and unconditional same-fuel big-step `ev` equivalence across calls, constructors, matches, and word steps (`ev-anf`, `anf-ev-closed`; vacuous `nothing ≡ nothing` on `Stream`, `Uncons`, and `Abort`), and packages it over `AnfIRSys efuel (anfLowerProg [])` with `Core 0` elaboration as the single-step span `coreToAnfSpan`. Unlike `lib/muro/ir/anf.ex`, Agda renames every binder (and positional `Stream` capture keys) to `%n`, maps unbound names to `"u"` (targeting closed terms), assigns `opaqueL`/`affineG` to lifted temporaries, lifts every non-atom operand, and replaces erased-let RHSs with `Ze`; `Muro.IR.Check` layout/grade preservation, closures, and loops sit outside `Muro.Tower.IR`.
- **Wall erasure (`agda/Muro/Tower/Wall.agda`).** Proves `decide ∘ erase` (`beam-decide-erase-⇒`, `beam-decide-erase-⇐`, `beam-decide-erase-closed`, with 7 closed kernel instances in `BeamExamples` covering all 11 `Beam⇒`/`Beam⇐` rules) and spec-field irrelevance of `erase` (`erase-spec-irrelevant`, `showPure-spec-irrelevant`, by construction) on the live `Beam⇒`/`Beam⇐` `run` fragment of `Muro.Beam`, and exhibits `⇒-app-era` counterexamples (`ex-erased-app-refused`, `ex-erased-type-app-erase-fails`, `ex-erased-app-not-universal`) showing `decide ∘ erase` does not hold in general for erased applications under the current `Muro.Beam.erase`. On `Muro.Own`, proves `erase-noGhost`, `exec0-erase`, and `auth-ghost-erasure` and restates them alongside `erase-agrees` as the single-step span `ownWallTower = ghostStripSpan ∘ₛ authEraseSpan`.
- **Protocol spans and abstract two-phase refinement (`agda/Muro/Tower/Protocol.agda`, not imported by `agda/Muro.agda`).** Re-derives `Cone.cone-always-sound` (`coneSpan`, `cone-always-via-tower`), restates `Machine.run-sound`/`run-complete` on trace-carrying `NodeSys` (`machImgSpan`, `machRawToImgSpan`), and defines an abstract two-phase refinement of `MachineImgSys` filtered to `Nat` (unbounded `ℕ`), `Bit`, `Unit`, and parameter-free all-nullary `data` (`lowerZHTy`, `lowerZHTable`, `ZeroHeapMicroSys`, `zhMicroSpan`), composing `zhProtoTower = zhMicroSpan ∘ₛ machImgSpan` (`zhProto-reflectsReach`, `zhProto-complete` with load-bearing `zhToVal-valToZH`, `zhProto-observable`, unconditional `zhProto-weakSim` and `zhProto-rankBound`, `zhProto-transfer-always` across all reachable `zhReady` and `zhLatch` states, premise-free `zhProto-climbUp-Leg` with `pathLen pRec ≤ 1`, `zhProto-obs-climbUp`, and `zhProto-complete-Leg`; `ForwardSim` and `transfer-always` do not apply). No part of `lib/muro/emit/asm_session.ex` is modelled.

## 0.28.18

`muro lsp [--fuel N] [--debounce MS]` (and `mix muro.lsp`) starts a stdio Language Server Protocol server implemented in Elixir with `Content-Length` framed JSON-RPC 2.0 transport and no new dependencies, backed by `Muro.Parser`, `Muro.Load`, `Muro.Check`, and `Muro.Print`.

- **Diagnostics.** On `textDocument/didOpen`, `textDocument/didSave`, and debounced `textDocument/didChange`, checks in-memory buffers (including unsaved buffers and open imported files via `Muro.Load` `sources:` overlays) using the same path as `muro check`, publishing every failing declaration and parse error with UTF-16 (or negotiated UTF-8) ranges derived from `line:col` prefixes and declaration spans. Reports `out of fuel` as a warning (`severity: 2`, `code: "out-of-fuel"`) rather than a type error, reports unsolved holes (`?`) at the `?` span with expected type and context, and attaches `relatedInformation` for diverging `meet` parties, disagreeing `choreography` roles, duplicate declarations, axioms reached by a `run`, and imported or prelude errors.
- **Hover, symbols, and navigation.** Answers `textDocument/hover` (declared types of definitions, constructors, and local binders printed with `Muro.Print`, open hole obligations, `doc` strings, axiom dependencies, and refusal explanations), `textDocument/documentSymbol` (hierarchical declarations, data constructors, and family rules), and `textDocument/definition` (local binders, local and imported declarations, `std:*` library books, `prelude`, and `import` targets). Unparseable documents do not crash the server, and `shutdown` / `exit` follow LSP exit codes.
- **Documentation.** `muro help lsp` documents the command, and the manual adds [Language server](manual/lsp.md).

## 0.28.17

`--backend rattle` (`Muro.emit_rattle/2`, `muro gen` `kind: :rattle` / `backend = "rattle"`, and `kind: :rattle_runtime` / `backend = "rattle-runtime"`) emits a checked book as one Rattle (`.rt`) module mirroring `--backend rust`: data types, `run` and `run internal` functions, `Nat` as a checked `u64`, fixed-width words, `Bytes`/`Slice` (`muro__slice`), `String` (`muro__str`), pairs, guarded `run` streams, typed session steppers (`pub mod muro__sessions`), typed choreography role machines (`pub mod muro__choreographies`), and shared runtime modules (`--runtime-module PATH` and `--emit-runtime`). Even in default `.rt`, value/runtime/payload types derive or require `Drop`, protocol typestates omit `Drop` (making resting states linear in Rattle) and destructure `self` explicitly on every transition, and runtime and emitted expressions avoid unchecked arithmetic or shift operators, raw slice indexing, raw pointers, and narrowing or reinterpreting `as` casts.

Two opt-in flags select Rattle behaviors outside the Rust mirror: `--contracts` (`contracts: true`) extracts proved, axiom-free, hole-free `evidence` definitions, runs bounded witness search and interval/relational non-wrapping checks on the IR body, and attaches `#[total]` plus AnTT `requires` and `ensures` blocks (leaving the emitted bytes unchanged when no run gains a contract); `--out DIR` (`out: dir`) scaffolds a Bazel (`BUILD.bazel` with `rattle_library`) and AnTT (`specs/Lib.antt`, `proofs/Lib.antt`, `proofs/Invariants.antt`) crate around `src/lib.rt`. Rattle and AnTT checking the emitted files is Rattle's checker on the emitted text, not a proof that Muro emit is correct. The page is [Rattle](manual/rattle.md).

## 0.28.16

`decimal s rounded` reads a host number by rounding half to even to `s` decimal places. The value rounded is the real number the float64 holds. A tie chooses the even integer. An integer host value is scaled exactly. A decimal string stays exact, including `too_many_decimal_places` when the text states more places than the scale. NaN and the infinities stay `not_decimal`. Encode writes the rounded magnitude, so decode after encode is the identity and encode after decode is the rounded number. A magnitude that is not a float64 is still `not_exact_decimal` on encode, and so is a float that does not round back to that magnitude. `100000000000000000` at scale 18 and `76700000000000000` at scale 16 are that second case. `signed`, `wide`, and `to N` compose as they do with `decimal`. Exact `decimal s` is unchanged. Elixir, JavaScript, Go, and Python share the rule. The page is [Host representations](manual/repr.md#decimals-wide-integers-and-signs).

The Elixir module no longer writes a `run internal` that no exported run reaches, so a book that imports `std:word.muro` for `rem` compiles without an unused function warning. The emitted text decides: `rem` is a host operation, so `quot`, `quotGo`, `remGo`, `times`, and the worked amounts are left out with the prelude's `plus`. A book with a session or a choreography keeps every run, because its order checks call runs by name. Every codec helper calls `Kernel.div` and `Kernel.rem`, so a run named `div` or `rem` does not change how a float rounds, and a book that has one beside a `timestamp minutes` shape or a binary numeral name table emits a module that compiles.

## 0.28.15

`cup`, `lid`, `coffee`, `tip`, `tax`, and `subtotal` in `std:word.muro` are now `run internal`. Importing `std:word.muro` for `rem` or `quot` no longer exports those worked amounts as public functions in the generated module. Elixir emits them as `defp`. A backend that elaborates the run image drops an uncalled `run internal` closed word, so the JavaScript module and its `.d.ts` omit these six amounts (including their `__js` wrappers). The closed fit checks in `std:word.muro` (`cup-bound`, `cup-sum`, `line`, `line-nat`, `bill`, `bill-nat`) remain intact. Public runs from imported books stay exported, and prelude runs remain emitted only when called. See [Library](manual/library.md#wordmuro) and [Import](manual/language.md#import).

## 0.28.14

`std:pq.muro` adds a shared proved min-priority queue to the standard library, represented as a left-child right-sibling pairing heap (`PQ A`) over `Entry A` values pairing reusable `Nat` keys (ordered by `Le` and `compare` from `std:ord.muro`) with a polymorphic payload `A`. The `run` operations are `empty`, `isEmpty`, `merge`, `insert`, `findMin`, `deleteMin`, `popMin`, `size`, `toList`, `entryKey`, and `entryVal` (`pq-append`, `linkNodes`, and `mergePairs` are `run internal`), all first-order and structurally recursive with no axioms.

Checked evidence in `std:pq.muro` proves:

- Heap invariant preservation (`PQInv`): `empty-inv`, `linkNodes-inv`, `merge-inv`, `insert-inv`, `mergePairs-inv`, and `deleteMin-inv`.
- Minimum property (for a queue satisfying `PQInv`): `findMin-min`, `findMin-le`, `findMin-insert-le`, and `findMin-le-deleteMin` (the key returned by `findMin` is `Le` every entry key in the queue, `findMin` returns `nothing` only when empty, `findMin` after `insert` is `just minE` with key `Le` the inserted key and every key already in the queue, and every entry remaining after `deleteMin` has key at least the removed minimum).
- Permutation and multiset preservation (`Perm` and `countKey`): `perm-refl`, `perm-sym`, `perm-elem`, `perm-length`, `perm-countKey`, `linkNodes-perm`, `merge-perm`, `insert-perm`, `mergePairs-perm`, `deleteMin-perm`, `insert-deleteMin-perm`, `insert-deleteMin-countKey`, and `popMin-spec`.
- Size and emptiness: `size-toList`, `insert-size`, `merge-size`, `deleteMin-size`, `insert-deleteMin-size`, `isEmpty-empty`, `isEmpty-insert`, `isEmpty-spec`, `entryKey-entry`, and `entryVal-entry`.

The page is [Library](manual/library.md#pqmuro).

## 0.28.13

`--backend asm` lowers byte concatenation (`bytesCat`, `:bcat` in `Muro.IR`) into a caller-provided output buffer in the zero-heap Cortex-M0 protocol image (both the register-allocating `AsmSel` and slot-based `AsmProto` lowerings). The image stays free of heap allocation, libc, and semihosting, and runs that do not reach `bytesCat` keep their existing ABI unchanged.

- **ABI and overflow.** An exported `Bytes` or `Slice` run that reaches `bytesCat` (directly or through a call or `sliceFold` step) takes a hidden leading `(out_p, out_cap)` output slice in `r0`/`r1`, followed by its declared parameters per AAPCS starting at `r2`, and returns the resulting slice `(res_p, res_n)` in `r0`/`r1`. Each concatenation copies pieces left to right through `muro_bytes_put` (reading byte literals from weak COMDAT `.rodata` `muro_b_<sha256>` labels) and traps via `muro_trap` (`bkpt #0`, then a tight loop) when remaining capacity is exceeded. Internal runs and generated `sliceFold` steps share a stack-allocated two-word `{p, rem}` cursor pointer; exported builders called internally or recursively emit a non-exported `muro_buf_<label>` body behind the external wrapper.
- **Direct streaming and intermediate concatenations.** Direct-streaming builders write contiguously from `out_p` with zero scratch. Intermediate concatenations (bound in locals, narrowed with `slice` / `sliceUntil` / `sliceAfter`, inspected with `bytesLen` / `sliceEq` inside a `Bytes`- or `Slice`-returning run, passed as arguments to another builder, or accumulated in a `sliceFold` step) advance the same monotonic `{p, rem}` cursor so live slices never overlap. Exported runs whose result is not `Bytes` or `Slice` and that reach `bytesCat` are refused with `asm:scope: run <name>: bytesCat requires a Bytes or Slice result`.
- **Static buffer bounds.** `Muro.Emit.AsmBcat` computes sound static buffer and output upper bounds from byte literals, closed `U64` slice lengths, bounded views, single-constructor structs, non-recursive calls (depth up to 8), and `sliceFold` loops over bounded slices (up to 256 octets), writing `@ buffer <name>: at most ...` comments in the `.s` file and printing `asm: buffer <name>: ...` on standard error from `muro emit` / `mix muro.emit`.
- **Verification.** `test/muro_emit_asm_bcat_test.exs` checks nested concatenations, empty pieces, RAM-resident inputs, intermediate concatenations, exact-boundary `muro_trap` capacity overflow, static buffer bounds, refusals, `--asm-skip-unsupported`, and two `--asm-prefix` books linked together on QEMU (`qemu-system-arm -M microbit`) against `Muro.IR.Eval` in both `:alloc` and `:slots`, and verifies a vendored `http/render.muro` fixture (38 differential QEMU cases plus tight bound trapping) emits and assembles cleanly with `arm-none-eabi-as`. See [Cortex-M](manual/cortex-m.md#byte-concatenation-bytescat).
## 0.28.12

**Breaking:** The default Elixir emit (`muro emit`, `mix muro.emit`, `Muro.emit_file/3`, `Muro.Emit.emit_module/3`, and `muro gen` `:elixir` entries) now writes a book's order checks—session steppers, choreography monitors, choreography-family dispatchers, and keyed-family dispatchers—into the same emitted Elixir module as the `run` functions and `repr` codecs whenever the book has protocols the order checker can prepare. Because the output of the Elixir emit grows by those checks for protocol books (and books with a `may fail` meeting are now emitted with `down` instead of refusing with `c:mayfail` when the order checks prepare), committed Elixir targets for protocol books change on the next `muro gen`. Books without protocols, or whose protocols the order checker cannot prepare (such as `seen` of a talk), keep their prior Elixir output unchanged.

Callers migrating from `--backend fsm` to the default Elixir module rename:

- the module name from `<Stem>Fsm` to `<Stem>` (for example `MeetFsm.Ping` to `Meet.Ping`, `ReleasePlanFsm.Plan` to `ReleasePlan.Plan`, `ReleaseRolloutFsm.Rollout` to `ReleaseRollout.Rollout`, `KeyedSlotsFsm.Slots` to `KeyedSlots.Slots`);
- parent-module order-check functions by dropping the `muro_fsm_` prefix, keeping identical events, results, and refusals: `init/2`, `step/4`, `down/3` (only when a meeting marks a party `may fail`), `done?/2`, `expected/2`, `trace/4`, `g_init/1`, `g_step/3`, `g_done?/2`, `g_expected/2`, `g_trace/3`, `cf_init/1`, `cf_shared/3`, `cf_step/4`, `cf_expected_shared/2`, `cf_expected/3`, `cf_done?/3`, `cf_keys/2`, and `cf_trace/3`.

User `run` definitions keep their names (`Muro.Emit.elixir_names/1`). If a book's `run` functions, `repr` codecs, or module helpers already use one of the order-check function names, each active order-check function is claimed in the fixed order above and takes `_2`, `_3`, ... deterministically (`done_2?` for a `?` predicate); child modules keep their exact API and call the claimed parent function names. Private order-check helpers use the `muro_order_` prefix and are reserved in `Muro.Emit.Helpers.runs/0`.

`--backend fsm` is deprecated and kept for this release as an alias: it prints a deprecation notice to standard error and continues to print the legacy standalone `<Stem>Fsm` module with `muro_fsm_*` names on standard output, so existing callers do not break in this release. It will be removed in the next release.

Regenerated `test/fixtures/emit-examples.digest` (24 books changed hashes: the protocol books with emittable order checks, and gpu_kernels.muro and gpu_f32_kernels.muro, which import session device from lib/muro/std/gpu.muro), `test/fixtures/unmarked/{ping,meet,indexed}.ex.golden`, and `test/fixtures/native-main/ping/ping.ex.golden`. The pages are [Emit](manual/emit.md) and [State machines](manual/fsm.md).
## 0.28.11

`muro run path.muro DEF [ARGS...] [--decimal N] [--fuel N]` (and `mix muro.run`) checks a book first, refuses with the checker's diagnostics on failure, then evaluates one public `run` definition applied to literal arguments and prints its value. Evaluation compiles the emitted Elixir module in-process so pinned `Nat` operations use native arbitrary-precision integer arithmetic, and unloads the temporary module afterward. Supported literal argument forms are `Nat`, `U8`, `U32`, `U64`, `I64`, `WBool`, word `Opt` (`wnone`), `Unit`, `Atom`, `String`, `Bytes`/`Slice` (`b"..."`), nullary constructors of non-indexed data types (including `[]`/`nil` for `List`), rationals (`Rq`), and intervals (`Iv`). Values print in Muro syntax: decimal integers (signed for `I64`), `wtrue`/`wfalse`, `wnone`/`wsome`, `tt`, `:atom`, quoted strings and bytes, `(a, b)` pairs, `[a, b]` lists, constructor applications, reduced `p/q` (or `p`) for rationals (`Rq`, `Q`), and `[lo, hi]` for intervals (`Iv`). `--decimal N` formats rational results to `N` decimal places (round half to even) and interval results with outward rounding (lower bound down, upper bound up) using exact host integer arithmetic. `muro run examples/ramanujan.muro ramanujanAt 120 16 160 --decimal 40` prints both outward-rounded bounds. Unknown definitions, `spec`/`evidence`/`data`/`axiom`/protocol names, constructors, `run internal`, definitions with erased arguments, `F32` refusals, wrong arity, non-literal arguments, stream or function values that cannot be printed, evaluation failures, and `--decimal` on non-rational/non-interval results are refused. The page is [Run](manual/run.md).

## 0.28.10

`--backend bend` emits polymorphic `run` definitions whose erased parameters have type `Type` (`Π (-A : Type) → …`). `Muro.IR.elaborate/2` accepts an opt-in `type_params: true` mode (leaving the default and `closures: true` images unchanged) that preserves erased `Type` parameters and explicit call-site type arguments (`{:targ, lay}`) instead of collapsing them to `:opaque`. `Muro.Emit.Bend` emits each erased `Type` parameter as `-A: Type` (or `-A: Data` when `A` is copied, passed to a `Data` datatype or `Opt`, or forwarded to a callee requiring `Data`), forwards referenced type parameters through lifted match, pair-open, and lambda helpers, reorders parameters when nested matches inspect them out of Bend's binder order (keeping erased type parameters ahead of parameters that depend on them), substitutes data type parameters on pattern fields, and adds missing Bend Base names (including `Or`) to its reserved set. `examples/maybe.muro`, `examples/list.muro`, and `examples/second_field.muro` now emit, pass `bend --check-only`, and agree with `Muro.IR.Eval`. Polymorphic shapes Bend cannot accept remain refused: higher-rank polymorphism (`bend: unsupported higher-rank polymorphism in <run>`), non-`Data` type arguments for `Data` parameters (`bend: unsupported non-Data type argument in <run>`), conflicting unreachable branches on indexed data (`bend: unsupported indexed match in <run>`, as in `examples/vec.muro`), and opaque layouts such as `spec` type aliases or polymorphic constructors whose checked type is unavailable (`bend: unsupported opaque in <run>`). Other books that previously stopped at `unsupported opaque` now reach their remaining Bend gaps (`examples/tsort.muro` on mutual recursion, `examples/sort.muro` on non-structural recursion inside a computed-match helper, `examples/cshrl/std/list.muro` on reusing a function parameter, and `examples/cshrl/std/stream.muro` on streams). The page is [Bend](manual/bend.md).

## 0.28.9

`--backend c` and `--backend js` no longer refuse a book whose `run internal` closed word is folded away. Elaboration substitutes a `run internal` with no parameters whose body is a closed word at each call and drops it when nothing still calls it. The C and JavaScript emitters still listed the dropped run and refused the book with `c:unsupported`. They now skip a run that has no elaborated function. A book that imports such a run, for example a limits file of `run internal U64` constants, emits again. The folded run is not in the header or the source.
## 0.28.8

`agda/Muro/Family/Unified.agda` (`--safe --without-K`) proves rule-implied keyed-family safety lemmas over one unified step relation covering `arrive`, `open`, `meet`, `resolve`, `give-up`, `withdraw`, `revert` (both restamping and non-restamping), `close_keys`, `drop_key`/`drop_member`, `resolve_once`, `revert_once`, `redeliver`, and `stay`, for any number of keys, kinds, once steps, and instances, with or without `may revert` and `never reverted`. `reach-inv` preserves `UnifiedInv`, giving `fact-exact→`/`fact-exact←` (`FactExact`), `once-fact-exact→`/`once-fact-exact←` (`OnceFactExact`), Lemma 1 (`until-open`, `until-resolved`), Lemma 2 (`until-once-open`, `until-once-resolved`), and Lemma 4 (`once-every-obligation`, `once-every-open`, `once-every-resolved`). `muro check` matches those shapes directly from a family's hold rules (`Muro.Family.match_lemma/2`) and discharges them without building a family graph, printing `temporal <name>: holds by the hold rule (<lemma>)` and `<step>: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)`. All six declarations and the `for every key` obligation of the schema migration book in [Temporal](manual/temporal.md#a-smaller-model-for-each-formula) now check with zero family search, even under `--family-search full` and `--max-states 1`. Formulas matching no lemma stay on the search.

`agda/Muro/Family/Cone.agda` (`--safe --without-K`) proves soundness of the cone-of-influence smaller-model reduction over `Muro.Family.Unified`: `sim-init`, `sim-step`, and `sim-reach` establish a forward simulation `Sim` from every full run to a cone run (`cStep`, `cArriveHeld`, `cGhost`, `cSeal`) with `length (rows c) ≤ length (rows s)` (`sim-row-count`, `sim-shrink`), `sim-sat` shows every `ConeProp` agrees on related states, and `cone-always-sound` (`cone-always-sound-unbounded`) and `cone-obligation-sound` (`cone-obligation-sound-unbounded`) transfer `always` formulas and `for every key` obligations from the cone model to the full family. With that proof checked, `--family-search cone` is now the default for keyed-family `always` formulas. Every held `for every key` obligation is discharged by `once-every-obligation` without a search, under either `--family-search`. `eventually`, `leads_to`, `resolved k kind`, nested `always`, `member k` without a `for every key` step, and `in order`/`dense` families stay on the full search, and `--family-search full` selects the full search explicitly.

A searched keyed-family formula that holds on the fixed script with an unguarded positive-polarity universal `resolved k B` atom where some key of the script has fewer than two instances of `B` (such as `front-before-worker` in `examples/keyed-rollback.muro`, which fails on a 4-instance script with a second `front`) now prints `<name>: depends on script instance count (...)`, naming `B` and each such key with its count, instead of reporting the verdict as unconditional. `front-before-worker` is not discharged by a lemma and stays on the search. The pages are [Temporal](manual/temporal.md#the-hold-rule) and [Limits](manual/limits.md#a-keyed-family).


## 0.28.7

`examples/tsort.muro` reads a whitespace-separated list of tokens and returns a topological order. Space, tab, and newline separate tokens. A pair of equal tokens names a node and adds no edge. An odd token count is `badOdd`. On `sorted`, `tsort-perm` says each input token occurs once in the output and no other token occurs, and `tsort-ord` says each unequal input pair appears in that order. On `looped`, `tsort-cyc` says the reported nodes are a cycle of those pairs: each node is joined to the next by an input pair, and the last is joined to the first.

`examples/tsort_cli` is a Rust driver around that book. It reads standard input or one file. A missing file, a directory, and an extra operand are errors. A directory prints `read error: Is a directory`. It exits 0 on `sorted`, and 1 on `badOdd` or `looped`. A failed write to standard output prints `write error` and exits 1. A closed pipe is signal 13 and prints nothing when the driver writes to standard output. A cycle is reported on standard error in the same shape as GNU `tsort`, and standard output is empty. GNU `tsort` writes a broken order on standard output on a cycle, so a closed pipe there is signal 13. This driver writes nothing on standard output on a cycle, so a closed pipe does not raise the signal: it exits 1 and reports the cycle on standard error. The order on success is one token per line. A NUL ends a token before the book sees the bytes: the NUL and the bytes after it, up to the next space, tab, or newline, are dropped. The input `a`, NUL, `b`, space, `b` sorts as `a` then `b`. A token that starts with NUL is empty in GNU `tsort`, and this driver omits it. Lists are rebuilt cell by cell, so a large graph is slow.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.7, with one line for `examples/tsort.muro`.
- `muro_visor` depends on `{:muro, "~> 0.28.7"}`.
- Version 0.28.7.
## 0.28.6

`enclose` in `examples/exact_reals.muro` takes a precision. Precision 0 keeps the previous intervals: `sqrtE 2 0` is `[7/5, 3/2]`, the sum with the point `1` is `[12/5, 5/2]`, and `exp1` is `[2, 3]` at every precision. A positive precision encloses `sqrtE` by `sqrtAt`. `sqrt-width` says that width is `1/2^p`. `sqrt-sand` is the square sandwich. `sqrt-shrink` says `1/2^(p+1) ≤ 1/2^p`.

`expE` is `expBox` of the argument enclosure. `expAt` sums through `expCount`, the max of the requested count and `ceilDiv` of the ratio. On a positive denominator `ceilDiv` is the ceiling, by the pinned `quot`. A zero denominator is not a ratio, and `ceilDiv` is `0`. `exp-cover` says the numerator is at most `expCount * xd` for a positive denominator. That is the hypothesis of `loose-drop`, and `exp-loose-ready` is `loose-drop` at that index. On a nonnegative end the interval is the partial sum and the one-step loose tail at that count. A negative end is the reciprocal of the positive bracket. The geometric majorant of the tail is not a theorem. The count is the one that majorant asks for, and no extra step is added. At requested counts `0` and `1`, `x = 1` is `[2, 3]`, `x = 2` is stored as `[10/2, 18/2]` (the rationals `5` and `9`), and `x = -1` is `[1/3, 1/2]`. `exp-above` says a later partial sum is at least the starting sum. `piE` is `piAt`, the Machin bracket of the partial sums. `atan-above-0` and `atan-below-0` pin the first brackets. `refineCmp` scans a precision budget downward and returns the first separation. `pure-below` says a pure strict inequality is `belowS` at every budget. `denote` of `sqrtE`, `exp1`, `expE`, and `piE` stays `zeroR`.

`examples/ramanujan.muro` defines `ramanujanAt`. The test evaluates `ramanujanAt 120 16 160`. Both ends begin `262537412640768743.99999999999925`, and the high end is strictly below `262537412640768744`. The page is [Refinable enclosures](manual/reals.md#refinable-enclosures).

`--backend haskell` omits a `run internal`, a prelude run pulled in for emit, and a generated step that no exported run reaches. The graph is the emitted module. A pinned `pred`, `plus`, `times`, `max`, `min`, `minus`, `quot`, `rem`, or `compare` is the host operator, so a helper that operator's source still names, such as `quotGo` or `remGo`, is not a use. GHC `-Wunused-top-binds` rejects a top-level binding that is neither exported nor used. A term this backend refuses is still refused when nothing exported reaches it. A `run internal` that an exported run reaches is still compiled and left out of the export list. The page is [Haskell](manual/haskell.md).

`muro_visor` lays out a large book faster: the rank shift counts the blocked tracks on a difference array, and label placement looks up only the edge segments near the label. The layout is the same.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.6, and for `expCount` in `examples/exact_reals.muro` and `examples/ramanujan.muro`.
- `muro_visor` depends on `{:muro, "~> 0.28.6"}`.
- Version 0.28.6.

## 0.28.5

This is additive. A book that checked before still checks, and `muro check` without `--json` prints the same text. Every code backend emits the same code, apart from the book hash in the headers of the equation test backends.

A book may name a definition with `doc <name> "<one line>"`. The string is the constructor doc's string: one line, no interpolation. A line break is LF, CR, U+0085, U+2028, or U+2029, raw or as any `\u{…}` spelling. The name is a definition in scope. An import counts, and so does a prelude definition. A constructor is not a definition on its own. A missing name is `doc <name>: not a definition in scope`. A second clause for that name, in this book or anywhere in the import graph, is `doc <name>: this name already has a doc`, at both clauses. The clause is erased. The checker ignores it, and every code backend emits the same code as without it. Only the book hash in the header of the `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test` output differs. `def doc` is still a definition, and `send doc end` still sends the name `doc`.

`muro check --json` keeps the schema `muro.check/v1`. A definition may include `doc`, the text of a clause in this file that names it. The file includes `docs`. Each entry has `name`, `book`, and `text`, and names a definition from another file or from the prelude. `equation` is present when the type is `{f args ≡ c : T}` and the body is `refl`, `f` is a defined `run` function applied to one or more closed literals, and `c` is a closed literal. A natural is a JSON number. `true` and `false` are JSON true and false. A constructor applied to literals is `{"con": "<name>", "args": […]}`. Any other shape omits the key. `refutes` is true when the type has at least one arrow and ends at `Empty`, the status is `proved`, and the definition does not rely on an axiom. Otherwise that key is absent.

`muro check` prints every failure in book order, doc refusals included. This also fixes an older mistake: a `run` that reaches an axiom used to print after the failures of every later declaration, and now prints at its own declaration.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.5.
- `muro_visor` depends on `{:muro, "~> 0.28.5"}`.
- Version 0.28.5.

## 0.28.4

A keyed family's search stops at `--max-states` reachable states (default 1,000,000) and each temporal declaration over that family whose search hits the bound fails with `more than N reachable states; the search stopped before it ran out of memory`. When the family has a `for every key` obligation and the search that decides that obligation hits the bound, the family declaration fails with the same message. A formula whose own search hits the bound does not fail the family by itself; a family without a `for every key` obligation, such as `examples/keyed-release.muro` at `--max-states 5`, reports only its temporal declarations. Before, the search kept every state until the machine ran out of memory: the schema migration book in [Temporal](manual/temporal.md#a-smaller-model-for-each-formula), seven kinds and three once steps, has more than 1,000,000 reachable states, and with `--max-states 5000000` its search fills a 2.5 GB memory limit in about 11 seconds. At the default bound the check stops in about 5 seconds at about 1 GB. A family that checked under 1,000,000 states checks as before. `muro check --max-states N` raises or lowers the bound. The page is [Limits](manual/limits.md#a-keyed-family).

`muro check` and `mix muro.check` set `--max-states` and `--family-search` for that run only. An absent flag keeps the `:family_max_states` or `:family_search` application value, and the previous values come back when the run ends.

`muro check --family-search cone` decides each `always` formula over a keyed family, and each `for every key` obligation, on a smaller model that keeps the kinds and once steps it reads. A dropped instance's arrival stays as a step that makes its key a member. A formula that holds there holds on the full search by an argument written in `lib/muro/family/graph.ex` and tested against the full search. It is not an Agda proof. Its line is `holds in N reachable states of its smaller model, M transitions`. A formula that does not hold there is decided on the full search, and that verdict is printed. `eventually`, `leads_to`, `resolved k kind`, a nested `always`, and a family marked `in order` or `dense` use the full search. The default, `--family-search full`, prints what it printed before. One search is held in memory at a time, the last smaller model or the full search, so memory does not grow with the number of formulas. Once a formula of a family falls back to the full search and that search fits, the family's later formulas and its obligation are decided on it too. The schema migration book in that page, refused at 1,000,000 states by the full search, checks under `cone` in under a second at about 120 MB, each formula on at most 300 states. The page is [Temporal](manual/temporal.md#a-smaller-model-for-each-formula).

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.4.
- `muro_visor` depends on `{:muro, "~> 0.28.4"}`.
- Version 0.28.4.

## 0.28.3

This is additive. A book that checked before still checks, and `muro check` without `--json` prints the same text.

`muro check --json` writes one JSON document on standard output. The schema is `muro.check/v1`, in [Check JSON](manual/check-json.md). Each file has a status and each declaration has a status `proved`, `failed`, or `unknown`, with the source range the parser recorded. A hole and an axiom are `unknown`. Out of fuel is `unknown`. A declaration name is the name the checker recorded. A name may contain `'` or end in `-`. An accepted declaration that depends on an axiom is `unknown` when another declaration fails. A `run` that depends on an axiom is `failed` in that book. A meeting that diverges names both process declarations. A choreography whose branches disagree names the role tokens on the `roles` line, and a role name may contain `'`. Exit codes are unchanged. `--json` does not combine with `--expect-refused` or `--against`.

### Package

- `test/fixtures/check-json/` holds the books an external adapter can run.
- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.3.
- `muro_visor` depends on `{:muro, "~> 0.28.3"}`.
- Version 0.28.3.

## 0.28.2

`--backend fsharp-test` prints one F# xUnit file for the book's closed equations, the same equations `--backend exunit`, `--backend pytest`, `--backend rust-test`, and `--backend csharp-test` collect. `mix muro.gen` writes it when an entry sets `kind: :fsharp_test`. Each equation is one `[<Fact>]`. The comment above the fact and `DisplayName` are `"<file>:<line> <def-name>"`. A skip is a `[<Fact>]` with `Skip` set and the reason in that argument. A file of unsupplied `param`s is a suite. A meeting that marks a party that may fail is refused, as the ExUnit, Rust test, and C# test suites refuse it. The page is [F# tests](manual/fsharp-test.md).

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.2.
- `muro_visor` depends on `{:muro, "~> 0.28.2"}`.
- Version 0.28.2.

## 0.28.1

This is additive. A book that checked before still checks. A closed application of `pred`, `plus`, `times`, `max`, `min`, `minus`, `quot`, `rem`, or `compare` now reduces as an integer, so a book that ran out of fuel on a large closed product may now check. An open argument stays on the fuelled walk except where the library clause already decides from a closed zero second argument (`times`, `quot`, and `rem` are `0`, and the first argument stays unread).

`std:word.muro` adds `quot`, `rem`, `quotGo`, and `remGo`. `times` is unchanged. `quot n 0` and `rem n 0` are `0`. On a positive divisor they are the natural quotient and the remainder. `agda/Muro/NatPrim.agda` proves, under `--safe --without-K`, that each host operation equals the library clauses at every natural. `times` is multiplication. `quot` and `rem` on a positive divisor are that quotient and remainder. The non-negative guard, and host arithmetic on those integers, remain the trust. That proof is not a proof that emit is correct.

Elixir, JavaScript, Go, Lean, Haskell, and Python keep the full integer. C, Rust, Zig, and V trap when `times` does not fit in 64 bits. `quot` and `rem` of two values that fit stay inside 64 bits. Assembly already lowers the standard `times` and is unchanged there. An image that used to print the recursion for one of these library runs now prints the host operation.

A library run is that host operation only when its erased type and body match the pin and every global it reaches resolves, in the book, to a pinned definition. `quotGo` and `remGo` are pinned helpers. A data type or constructor counts only when it is the library declaration. Redefining `plus`, `quotGo`, or `remGo`, or a definition one of those calls, makes `times`, `quot`, or `rem` reduce and emit by its own clauses.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the host operations above and for the headers carrying 0.28.1.
- `test/fixtures/js-main/half_ok.mjs` and `test/fixtures/native-main/half_ok/half_ok.mjs`: `plus` is one bigint addition. `half` stays a trampoline.
- `muro_visor` depends on `{:muro, "~> 0.28.1"}`.
- Version 0.28.1.

## 0.28.0

Breaking: replace `unfold s (λ (q : A) → (h, t))` by `unfold s (h, t)` at a declared family (`Always`, `~`, and any `ν` family with indices). A bare stream is unchanged and still takes the λ. The pair is checked at the uncons body instantiated at the indices. A seed that does not infer is checked at the head of that body, so `unfold refl (refl, p)` checks when the head is an identity. A step that is not a pair and not a λ, checked at a declared family, is checked at that body, so a function step there is refused. The checker reports `<name> body: a λ unfold at a declared family is refused; write the instantiated pair`.

The accepted step is that source pair: `⇐-unfS` when the seed infers, `⇐-unfC` when the seed is checked at the head of the family product. `forget-⇐` sends either one to `t-unfR` of the pair weakened under an affine binder. `familyBook` is refused (`family-refused`, `checker-rejects-familyBook`). `three-zeros-untyped` and `wrap-tail-untyped` say why the λ has no `⊨` derivation and why `uncons` of it is untyped. `Real` stays the hypothesis of `checkSig-wf`: `check-sound` can still return `miss` when a premise is off the type its rule requires. `chk′` is only constructed as `chk′ (⇐-conv D ≈-refl)` in `inferConv-sound`, the image of an `inf′`. `infer-sound` does build `inf′`, and only for a pair whose component is `inf′`. `Normalisingσ` stays a hypothesis.

### Package

- The checker refuses a λ unfold at a declared family and accepts the instantiated pair. `Muro.FamilyGap` records the refusal. The examples and the manual snippets of `Always`, `~`, and `Dom` use the pair.
- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.28.0.
- `muro_visor` depends on `{:muro, "~> 0.28.0"}`.
- Version 0.28.0.

## 0.27.41

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines. The other emit backends write the same files.

`--backend bend` writes `<stem>.bend` beside the book and prints that path. The file is one Bend 2 module. Data types are `type` declarations and runs are total `def`s. `Nat` is Bend's `Nat` and `U32` is Bend's `U32`. A closed Nat literal is `0n` through `4294967295n`. A literal above that, and `suc` of a literal that would pass it, is refused and is not rewritten as `Nat.add`. A match on a computed value becomes a helper whose first parameter is that value. Floating a match renames an arm binder that a moved term, an inlined let alias, or a let placed under the arm would capture. A `let` that opens a computed pair becomes a helper whose parameter is that pair. A lambda is a helper `def`, and the lambda is `(x: T) => helper(x)`, with a captured variable as a further argument. A binder used twice on one path is marked `+` when its type is Data. Spec and evidence are omitted. `bend --check-only` accepting the file is Bend's checker. It is not a proof that Muro emit is correct. This backend is not a `muro gen` kind.

A stream, a session, a choreography, a keyed family, a temporal formula, a conformance, a meeting, `U8`, `U64`, `I64`, `F32`, and bytes are refused. A closed Nat above 4294967295 is refused. A second use of a linear binder, an affine binder, or a function is refused. Mutual recursion is refused. A recursion that is not structural is refused.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.41.
- `muro_visor` depends on `{:muro, "~> 0.27.41"}`.
- Version 0.27.41.

## 0.27.40

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines. The emit backends write the same files. The checker and the library are unchanged.

`examples/exact_reals.muro` imports `real_proj.muro`. There is no axiom, and `mix muro.check examples/exact_reals.muro` prints no axiom dependency. `Rq` is the signed rational `s * n / (suc d)`. `cmpR-sound` says `cmpR` returns `OrdR`. `Ex` is an expression tree. `enclose` of a pure node is `pt` of `denote`. An operation joins the child enclosures and does not read `denote`. `sqrt-plus-one` is `enclose` of `addE (sqrtE 2 0)` and the point `1` equal to the interval with endpoints `12/5` and `5/2`. `denote` of `sqrtE` and of `exp1` is `zeroR`, which is not the root and not the series. `sqrtE 2 0` encloses as the interval with endpoints `7/5` and `3/2`. The squares of those endpoints against `2` are `49 ≤ 50` and `8 ≤ 9`. `enclose` of `exp1` is the constant interval with endpoints `2` and `3`. `exp-ge-two` says `2 * fact (suc n) ≤ sumNum (suc n)` for every `n`, so the partial sum at `suc n` is at least `2`. The partial sum at `0` is `1`, and it is outside that bound. `exp-le-three` says `sumNum n + 1 ≤ 3 * fact n` for every `n`, so it bounds every partial sum by `3`. `cmpIv` returns `decided vNeg` when the high endpoint is negative, `decided vZero` when both endpoints compare equal to zero, and `decided vPos` only when both endpoints are strictly positive. Otherwise it returns `notSep`. `signEncl` returns that decision. On `notSep` it returns the caller verdict, and `OracleOk` is the sign of the rational the caller supplies. `roundTie` is the integer nearest to `q + r / (suc d)` when `r < suc d`, and a tie keeps the even integer. `quotGo` and `divRoundGo` keep that remainder. The closed checks are `divRound 20 2 = 7`, `divRound 3 1 = 2`, and `divRound 1 1 = 0`. `cell-eq` says that if `lo ≤ x ≤ hi`, `2 * m ≤ lo`, and `hi ≤ 2 * m`, then `x = 2 * m`. `strict-cell` says that for `m = suc k`, if `lo ≤ x ≤ hi`, `2 * k + 1 < lo`, and `hi < 2 * (suc k) + 1`, then `x = 2 * (suc k)`. `tie-eq` says a singleton enclosure at `2 * m + 1` equals that midpoint. `sub-tie-pick` is `tiePick 1 = 2`. `sub-tie` is the datum `bFin posS 0 2`. `Bin32` is data. It is not the kernel `F32`. `agda/Muro/Exact.agda` checks `cell-eq`, `strict-cell`, `tie-eq`, `tiePick-dbl`, `sub-tie-pick`, `one-rat`, and `signEncl` under `--safe --without-K` and has no postulate.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.40, with one line for `examples/exact_reals.muro`.
- `muro_visor` depends on `{:muro, "~> 0.27.40"}`.
- Version 0.27.40.

## 0.27.39

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines. Grades, the checker, and the emitters are unchanged.

`step` in `agda/Muro/Own/Run` refuses a write or a free when the complementary share at that address is positive (`0 < lookup held a`), and leaves the heap unchanged. `held-refuses-write` and `held-refuses-free` are the step. `held-refuses-exec` and `held-refuses-exec-free` are a program that starts with that action. `overlap-step-refused` and `overlap-exec-refused` are `wr 0 0 7` at whole 2, with held `1 ∷ []` and local `2 ∷ []`, on a live cell. An `Auth` write has an empty complementary share (`auth-write-clear`), so `safe` still holds.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.39.
- `muro_visor` depends on `{:muro, "~> 0.27.39"}`.
- Version 0.27.39.

## 0.27.38

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines. The other emit backends write the same files. `--backend v` without `--contracts` writes the same file as before.

`--backend v --contracts` writes `requires` and `ensures` on a run that has proved, axiom-free evidence of the form the V section of [Emit](manual/emit.md) describes. A contract is attached when the emitted body is a straight return that `v verify` checks under the clauses. Casts in that body are in range once the `requires` lines are assumed, and arithmetic stays inside each result type. A bounded search keeps the requires lines only when a concrete assignment of the parameters makes every one true, under the width, signedness, and overflow rules of the V types. A slice length is at least 0. When that search finds no such assignment, the run is emitted without a contract. A `noti` of a `U8` drops the contract the same way. V promotes `~` of a `u8` or a `u16` to a signed int, and those bits are not the unsigned residue. `noti` of a `U32` or a `U64` stays. A run whose body calls a wrapping helper or a shift helper, or whose body casts a value outside the result type, is emitted as it is without the flag. An `I64` literal in a clause is its signed value, from `i64(-9223372036854775808)` through `i64(9223372036854775807)`. Infix operators in a clause use V's precedence. `*`, `/`, `%`, `<<`, `>>`, and `&` share one level, and `+`, `-`, `|`, and `^` share the next. Both levels are left-associative, and comparisons are looser. A mix of bitwise and arithmetic, or two different operators at one level, is parenthesized. The file then needs a V that accepts those clauses. `v verify` checks the generated V. That check is V's solver, independent of muro's proof check. A run with no such evidence is emitted as before. When no run gains a clause, the file is the same bytes as without the flag.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.38, with one line for `examples/v_contracts.muro`.
- `muro_visor` depends on `{:muro, "~> 0.27.38"}`.
- Version 0.27.38.

## 0.27.37

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines. The other emit backends write the same files.

`--backend asm` lowers `I64` in the zero-heap protocol image (#398), in both the register-allocated image and the slot image. An `I64` has the `U64` layout: two words, low then high, 8-byte aligned, returned in `r0`/`r1`. A two-word argument starts in an even register pair, and a stack spill is 8-byte aligned. `addi`, `subi`, `muli`, `andi`, `ori`, `xori`, `noti`, `eqi`, and `shli` are the bit-pattern operations. `lti` and `lei` are signed. `shri` is an arithmetic shift: an amount of 64 or more is 0 when the sign bit is clear and all-ones when it is set. `divi` and `remi` are `wnone` for a zero divisor and for the minimum over -1. The quotient truncates toward zero and the remainder takes the sign of the dividend. `subi` of zero negates, and the minimum negates to itself. `addc`, `subc`, and `mulc` are `Opt I64` and are `wnone` when the signed result lies outside [-2^63, 2^63-1]. A cast between `U64` and `I64` keeps the bits. `asU8` and `asU32` keep the low bits. `asI64` of `U8` or `U32` zero-extends. `toI64` of a closed `Nat` is the low 64 bits. The helpers are Thumb-1. A book that does not use `I64` emits the same file.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.37.
- `muro_visor` depends on `{:muro, "~> 0.27.37"}`.
- Version 0.27.37.

## 0.27.36

This is additive. A book that checked before still checks, with the same diagnostics, in the same book order, and with the same printed lines. The other emit backends write the same files.

`--backend python` checks an evidence field `Le a b` on decode and omits it on encode, and it reads and writes `map_of` as a dict (#491). The decoded tuple carries `None` in an evidence position. The same backend writes a `.pyi` stub beside the module. That stub types the wire and the tuple, including the shapes from 0.27.35: `interned string`, `timestamp`, `timestamp minutes`, and a plain `integer string`. A `map_of` whose key or value is one of those shapes uses that codec. `examples/repr_names.muro` emits.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.36.
- `muro_visor` depends on `{:muro, "~> 0.27.36"}`.
- Version 0.27.36.

## 0.27.35

This is additive. A book that checked before still checks, with the same diagnostics, in the same book order, and with the same printed lines. The other emit backends write the same files.

`--backend python` decodes and encodes `interned string`, `timestamp`, `timestamp minutes`, and a plain `integer string` (#486). Before, one such field anywhere in a book refused the whole Python module. `interned string` keeps the name in the table passed through decode and encode, the same way JavaScript does: `by_name` maps the string to an `int` index, and `by_index` maps the decimal text of that index to the string. A new name is added to a copy of the table, and the table passed in is left as it was. `timestamp` reads an ISO-8601 string with an offset as an `int` of seconds since the Unix epoch and writes UTC with `Z` and no fraction. `timestamp minutes` is that instant in minutes. A plain `integer string` reads one or more digits, and decode of a value above 1_000_000 is `nat_too_large`, as in JavaScript. The new helpers are written only for a book that uses one of these shapes.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.35.
- `muro_visor` depends on `{:muro, "~> 0.27.35"}`.
- Version 0.27.35.

## 0.27.34

This is additive. A book that checked before still checks, with the same diagnostics, in the same book order, and with the same printed lines.

`std:kernel.muro` adds memory spaces, execution ranks, tile divisibility, and kernel combinators over `std:gpu.muro`. `examples/gpu_kernel_logic.muro` checks a width-2 matvec, a U32 square and fused scale, a product, a scan, and the bounds and write map, and emits the WGSL kernels those runs are. F32 square, scale, and gate product emit and are not equated. There is no F32 reduce and no exp. The emitter is unchanged.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.34, with one line for `examples/gpu_kernel_logic.muro`.
- `muro_visor` depends on `{:muro, "~> 0.27.34"}`.
- Version 0.27.34.

## 0.27.33

`--backend asm` gives `Nat` a layout in the zero-heap protocol image. It is a checked 64-bit word, two registers, placed like `U64`. `suc`, the library `plus`, and the standard `times` trap when the result does not fit in that word (`muro_trap`: `bkpt`, then a tight loop). A `match` on `zero` and `suc` compares the word with 0 and decrements it. `toU64` of a `Nat` and `toNat` of a `U64` are moves. A book that stays in the Nat fragment is still the Peano arena. A numeral that does not fit in a `u64` is still refused. Proofs are unchanged.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.33.
- `muro_visor` depends on `{:muro, "~> 0.27.33"}`.
- Version 0.27.33.

## 0.27.32

This is additive. A book that checked before still checks, with the same diagnostics, in the same book order, and with the same printed lines.

A `repr` reads the numbers a database row holds. `decimal 3` decodes `0.35` and `"0.350"` as the `Nat` 350. `integer wide` and `integer to N` read a whole number past 1_000_000. `signed` reads a negative value into the first of two constructors that each take one `Nat`. The Elixir, JavaScript, Go, and Python backends read and write the same shapes.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.32.
- `muro_visor` depends on `{:muro, "~> 0.27.32"}`.
- Version 0.27.32.

## 0.27.31

This is additive. A book that checked before still checks, with the same diagnostics, in the same book order, and with the same printed lines.

A line and column come from an index of line starts, built once for a source. The index stayed on the process and was reused whenever the bytes were equal. The next check of the same file reads those bytes into a new binary, and the reuse compared the whole source at every token, so a warm process took about twice as long as a fresh one on a large book. The index is now reused only when the source is that same binary. A new binary builds the index once. When a parse returns, the previous index is put back, which covers a parse of an import, a package file, or the prelude inside another parse. The finished parse does not leave its source on the process.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.31.
- `muro_visor` depends on `{:muro, "~> 0.27.31"}`.
- Version 0.27.31.

## 0.27.30

This is additive. `muro trace` checks a recorded NDJSON trace against one session or one choreography, and `muro trace --generate` writes valid traces. The checker, the emitters, and the other commands are unchanged.

`muro trace SPEC.muro TRACE.ndjson` steps the session or the choreography in the order the book already uses. A session steps the elaborated protocol. A choreography steps `Muro.Choreo.advance/2`. `--protocol NAME` selects the declaration when the book has more than one. `--complete` requires every instance to reach end. `--require-all-actions` and `--require-all-branches` fail when a static action or branch was not observed. `--json` prints one object.

`muro trace --generate SPEC.muro` writes NDJSON. `--limit` defaults to 16 and `--max-steps` defaults to 32. The same book and the same bounds write the same text. Each trace is one instance, with id `1`, `2`, and so on. A line that starts with `#` is a comment.

The page is [Traces](manual/trace.md).

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.30.
- `muro_visor` depends on `{:muro, "~> 0.27.30"}`.
- Version 0.27.30.

## 0.27.29

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines. The other emit backends write the same files.

`--backend python` writes one Python module beside the book (#478). Each run is a function. Values match the pytest literals. A `repr` writes `decode_<type>` and `encode_<type>`. The file imports only the standard library. A session, a choreography, a keyed family, a temporal formula, a stream, and an F32 or machine run are refused.

The file name is the stem folded the way pytest imports it. `rounding.muro` is `rounding.py`. `word-kind.muro` is `word_kind.py`. A hard keyword, or a folded name that is a standard-library module, is `<name>_muro`, so `string.muro` is `string_muro.py` and `class.muro` is `class_muro.py`. A file named `string.py` would be imported in place of the standard library, and pytest would fail before any test. `MURO_IMPL_<STEM>` overrides the module pytest imports. The variable is the book stem, so `string.muro` is `MURO_IMPL_STRING`. A run named `class` is still the function `class_`.

`muro gen` writes that module when an entry sets `kind: :python`. The target is the path in the manifest. A pytest entry imports the same default module name.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.29.
- `muro_visor` depends on `{:muro, "~> 0.27.29"}`.
- Version 0.27.29.

## 0.27.28

This is additive. A book that checked before still checks, with the same diagnostics, in the same book order, and with the same printed lines.

`Muro.Check.check_sig/2` checks a book faster, and its time grows close to linearly with the number of independent definitions instead of roughly quadratically. The definitions other than temporal declarations and keyed families are split into one group per scheduler that has work. Each group receives the book once and checks its definitions in book order, where before each definition ran on its own process and received its own copy of the whole book. The descent check reads the members of a block and their book positions from an index of the book, built once per book and kept for the process that checks it, where before each definition filtered the whole book. `book_to_db` collects the converted entries in a reversed accumulator and reverses it once, instead of appending each entry to the end of the list. `test/muro_check_scale_test.exs` checks that the reductions spent on a book of independent definitions grow in proportion to the book.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.28.
- `muro_visor` depends on `{:muro, "~> 0.27.28"}`.
- Version 0.27.28.

## 0.27.27

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines.

`make agda-agree` compiles the Agda checker `checkSig` and compares its accept or refuse verdict with `Muro.Check.check_sig` on each book under `examples/`, `lib/muro/std/`, and `test/`. The book is elaborated to a signature in the term language `checkSig` decides. A book outside that language is reported with a reason, and the two verdicts are not compared. `mix muro.agree` runs the comparison with a checker compiled earlier. A new mismatch, a stale entry in `scripts/agda-agree/allow.txt`, or a signature the compiled checker cannot read fails the gate. CI runs the gate in a separate `Agda agreement` job. This comparison is a test of agreement on the covered books. The Elixir checker remains an unproved mirror of the Agda procedure, and the comparison does not extend `check-sound`.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.27.
- `muro_visor` depends on `{:muro, "~> 0.27.27"}`.
- Version 0.27.27.

## 0.27.26

This is additive. The Elixir checker is unchanged: a book that checked before still checks, with the same diagnostics and the same printed lines.

### Session progress

`rec-progress` in `agda/Muro/RecStep.agda` (`--safe --without-K --guardedness`) says a `Meets∞` derivation gives `Finished∞` or a `_⇄∞_` step from every configuration a finite chain of those steps reaches. The hypothesis is `Meets∞`, the coinductive meeting of `agda/Muro/Rec.agda`. `_⇄∞_` is one matched pair of observations, defined without a `Meets∞` premise. The actions are both done, both stopped, `put` against `get` when `sent` holds, `pick` against `cover`, and a literal bit against `iget`. `Finished∞` is both done, or both stopped.

`meet-fail-direct` in `agda/Muro/FailDirect.agda` (`--safe --without-K`) is rendezvous crash-stop progress on the original processes. It takes `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and `MeetsF none none P Q`, and says every configuration reachable by `_↣_` from `initS mL₀ mR₀ P Q` is `FinalS` or takes a step. `to-meet` and `from-meet` say `MeetsF σ τ P Q` if and only if `Meetsρ σ τ (erase P) (erase Q)`. The buffered crash-stop theorem stays `fail-nostuck`.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.26.
- `muro_visor` depends on `{:muro, "~> 0.27.26"}`.
- Version 0.27.26.

## 0.27.25

This is additive. A manifest without a `refused` entry behaves as before, and `muro gen --check` still prints only `ok`.

A manifest may list a book that must be refused. `muro.toml` uses `[[refused]]`, and `muro.exs` and `[package.metadata.muro]` use the same `refused` list. Each entry has `book`, `breaks` (one requirement name, or a non-empty list), and optionally `against`. `muro gen` and `muro gen --check` accept the entry only when the book parses, every declaration other than the named requirements checks, and each named requirement fails. They print `refused as expected: <book> (<names>)`, with the names in `breaks` order, and write nothing for the entry. Any other outcome is an error that names the entry: the book checks, another declaration fails, the book does not parse, or a named requirement is not a requirement of the book. `--skip-check` still checks a `refused` entry. An unknown key, a missing `book` or `breaks`, an empty `breaks`, a blank or repeated name, a path outside the project, and a missing file are manifest errors that name the entry. The TOML reader now accepts an array of basic strings, which `breaks` may use.

`against` names another book and compares, for each name in `breaks`, the parsed formula in both books. Comments, whitespace, and line numbers are not part of that comparison. A missing requirement or a formula that differs is an error.

`muro check --expect-refused NAME [--against PATH] path.muro` applies the same rules to one book. Repeat `--expect-refused` for each requirement. Success prints the version and `refused as expected: <path> (<names>)` and exits 0. Any other outcome exits 1.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.25.
- `muro_visor` depends on `{:muro, "~> 0.27.25"}`.
- Version 0.27.25.

## 0.27.24

This is additive. A pytest entry without `checker` writes the same file as before.

A `pytest` manifest entry may set `checker` to a relative `.py` path. `muro gen` then writes the order checker to that path as a module that imports only the standard library, and writes the test file at `target`. The test file adds the project root to `sys.path` and imports `cf_trace`, `f_trace`, `g_trace`, and `trace` from the checker, so a host without pytest can import the checker and check its own run as it happens. `muro gen --check` compares both files. A checker path that is not a Python module, equals `target`, is a directory, leaves the project, or collides with another target is a manifest error. A book with no session, choreography, or keyed family, and a graph the checker cannot prepare, write nothing when `checker` is set. Without `checker`, the checker stays in the test file.

`muro emit --backend pytest --checker-only` prints that checker on stdout and writes no file. Another backend refuses the flag. `--impl` and `--imports` do not change the checker. A book with no protocol is refused with `pytest: no order checker: <path> has no session, choreography, or keyed family`.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.24.
- `muro_visor` depends on `{:muro, "~> 0.27.24"}`.
- Version 0.27.24.

## 0.27.23

This is additive. A book that emitted before still emits, with the same files. Refusal code prefixes are unchanged, and exit codes are unchanged. The text of a refusal now names the run, so a caller that matched a refusal message exactly, rather than by its code prefix, sees the new text.

When `--backend asm` refuses a book outside the Cortex-M0 fragment, the message is `asm:scope: run <name>: <reason>`. `<name>` is the first such run in book order, and `<reason>` is the check that failed, such as `result has layout Nat`, `bytesCat allocates`, or `toNat has no Cortex-M0 lowering`. `--explain`, with `--backend asm`, prints one such line for every run outside the fragment, in book order, and writes no file. A book inside the fragment emits the same file with or without `--explain`. Other backends refuse `--explain`. With `--asm-skip-unsupported`, the reason in each `asm: skipped <name>: <reason>` line and `@ skipped: <name>: <reason>` comment is that same text.

On the default image (C, Rust, Zig, assembly, and `Muro.IR.elaborate/1`), a refusal `c:lambda`, `c:machine`, `c:stream`, `c:erased`, `c:unsupported`, `c:unboxed`, or `c:string` names the run: `c:lambda: run <name>`, or `c:unboxed: run <name>: <rule>` when the check has a detail. An `Opt` of unboxed data that only a data field carries is `c:unboxed: type <name>: Opt of unboxed data`. `c:machine in <def> (<op>)` and `c:mayfail` are unchanged. The closures backends (JavaScript, Go, Lean, Haskell, and V) keep their messages.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.23.
- `muro_visor` depends on `{:muro, "~> 0.27.23"}`.
- Version 0.27.23.

## 0.27.22

This is additive. The Elixir checker is unchanged: a book that checked before still checks, with the same diagnostics and the same printed lines.

### The wall

The spec-to-evidence wall is proved on the declarative judgment `⊨` (`agda/Muro/Wall/Mode.agda`), for every rule of `⊨⁰`. `no-spec-head-⊨` says a derivation whose mode is not `spec` has no spec-headed subject, where a spec head is `Type`, Π, `Nat`, `Unit`, `Empty`, an identity type, a data type, a product type, ν, `F32`, or nullary `WBool`, through application and annotation. `def-allowed-⊨` says a derivation of a definition, at a successful lookup, obeys the mode table, so `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, and `no-evid-def-in-run-⊨` forbid a spec definition in evidence or a run and an evidence definition in a run. `no-erased-var-⊨` says an erased variable has no derivation outside spec. `at-mode-⊨` says a spec head in a position listed by `AtMode`, such as the body of a λ, the predecessor of `suc`, or a component of a pair, has no derivation outside spec.

On the checker (`agda/Muro/Wall/Frag.agda`), for the fragment `check-sound` covers (`Muro.Frag`), `infer-frag` and `check-frag` say `infer′` and `check′` of a spec head return `fail` outside spec. `infer-def-wall` and `check-def-wall` are the refusal of a definition the mode table forbids, `infer-erased` and `check-erased` the refusal of an erased variable, and `infer-lam-shape`, `infer-su-shape`, `infer-pair-left`, and `check-su-shape` one step into a λ, a successor, or the left of a pair whose immediate subterm is a spec head. `infer-i64`, `check-i64`, `infer-tensor`, and `check-tensor` are the head refusal for `I64` and `Tensor`, which sit outside `Muro.Frag`. These are the `fail` of the clause. They do not pass through `check-sound`, and `chk′` and `miss` are not derivations of the source term.

The manual states these theorems with that scope. Emit's omission of spec and evidence stays trusted and tested, separate from the wall.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.22.
- `muro_visor` depends on `{:muro, "~> 0.27.22"}`.
- Version 0.27.22.

## 0.27.21

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines.

A constructor field whose type is a definition that recurses on a variable, such as `Le lo hi` from `std:le.muro` where both ends are earlier `Nat` fields of that constructor, is accepted when no unfolding of that definition can mention the data type being declared. Before, the positivity check ran out of fuel on such a field and refused the constructor as not strictly positive. A field that can mention the data type negatively, directly or through such a definition, is still refused with `constructor is not strictly positive`. With the declaration accepted, a `repr` treats `Le lo hi` as an evidence field: decode computes `lo <= hi` and refuses the value with `{:constraint, ctor, index}` when it does not hold, and encode drops the field.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.21.
- `muro_visor` depends on `{:muro, "~> 0.27.21"}`.
- Version 0.27.21.

## 0.27.20

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines.

A `repr` evidence field `Le a b` from `std:le.muro` also accepts an endpoint that is a closed chain of `suc` over a numeral, or a chain of `suc` over an earlier `Nat` field of the same constructor. Each `suc` adds one. So `Le (suc 0) n` is an evidence field like `Le 1 n`: decode computes the inequality and refuses the value with `{:constraint, ctor, index}` when it does not hold, and encode drops the field. The Elixir, JavaScript, and Go codecs do the same. A chain of `suc` over a defined name or a computed term stays a host field.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.20.
- `muro_visor` depends on `{:muro, "~> 0.27.20"}`.
- Version 0.27.20.

## 0.27.19

This is additive. `muro check` with no path or one path prints the same report, with the same exit code, as before.

`muro check` and `mix muro.check` accept several paths. The books are checked at the same time, and each report is printed in the order the paths were given, under a `# <path>` header, with a blank line between reports. The whole report, refusals included, goes to stdout. The exit code is 1 when any book is refused, and 0 when every book checks. `--fuel` is the bound for every book. A bad `--fuel` value or an unknown option still fails before any file is checked.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.19.
- `muro_visor` depends on `{:muro, "~> 0.27.19"}`.
- Version 0.27.19.

## 0.27.18

This is additive. `make agda` with no `-j` runs the same commands in the same order as before.

`make -j N agda` checks independent Agda modules at the same time, following the import graph. The Soundness modules run one at a time, so two of the large heaps never run together, while smaller modules run beside them. Before any module starts, one generated module checks every standard library module the project imports, so two jobs never compile the same library file at once. Every module under `agda/` is checked once. A new `.agda` file that the default build does not reach makes `make` fail before Agda starts, with a message saying to import it from a checked module or add it to `agda-safe` or `agda-all`. The parallel build reads the import graph with `python3` (`PYTHON` overrides it). Put a heap cap on `AGDA` and pick `N` so the jobs fit in memory, for example `make -j3 agda AGDA="agda +RTS -M12G -A64M -RTS"`.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.18.
- `muro_visor` depends on `{:muro, "~> 0.27.18"}`.
- Version 0.27.18.

## 0.27.17

This is additive. A book that checked before still checks, with the same diagnostics and the same printed lines.

A check parses the prelude once per VM and reuses it for every later load. The imports written in one file load at the same time, and their books are joined in the order those imports are written, so the flat book is the same as before. A file reached by two imports is still checked once. When two imports fail, the error reported is the one from the import written first. A cycle between two imports of one file is reported with the same import chain as before.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.17.
- `muro_visor` depends on `{:muro, "~> 0.27.17"}`.
- Version 0.27.17.

## 0.27.16

A `repr` constructor may carry evidence fields of type `Le a b` from `std:le.muro`, where each of `a` and `b` is a numeral or an earlier `Nat` field of that constructor and at least one of them is a numeral. The shape binds the other fields. Decode computes the inequality and refuses the value when it does not hold. Encode drops the evidence field.

`timestamp` reads an ISO-8601 string with an offset as `Nat` seconds since the Unix epoch, and writes UTC with `Z`. A fractional second is accepted only when every digit is `0`. `timestamp minutes` is the same instant in minutes, and refuses a time whose seconds are not zero. `integer string` reads a string of decimal digits as `Nat`, including leading zeros, and writes the canonical digits.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.16.
- `muro_visor` depends on `{:muro, "~> 0.27.16"}`.
- Version 0.27.16.

## 0.27.15

`--backend pytest` emits order checks and one order test per session, choreography, and keyed family, in the same module as the closed equations. The host module exports `<name>_events()` with no arguments, and the test asserts that recorded trace is `"ok"`. A book with no protocol is unchanged. A graph the checker cannot prepare keeps the equation tests and prints `pytest: order checks not emitted:` on standard error. Other backends are unchanged. `--backend pytest` now emits a book that marks a party, and the order checker has `down`, while `--backend exunit`, `--backend rust-test`, and `--backend csharp-test` still refuse it.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.15.
- `muro_visor` depends on `{:muro, "~> 0.27.15"}`.
- Version 0.27.15.

## 0.27.14

This is additive. A book that checked before still checks, with the same diagnostics, in the same book order, and with the same printed lines.

`muro check` accepts a `match` whose scrutinee is a bare constructor of a data type with no parameters and no indices, when that constructor has no fields and its declared type converts to the data type. `true` and `false` of `Bool` are that case, including when unfolding puts the constructor into a data parameter. A constructor that still needs an expected type stays refused with `constructor requires an expected data type`. That includes `left` of `Either`, a constructor of a parameterized type, and a constructor with a field such as `mk : Π (n : Nat) → Cell`. `muro mutate` counts a mutant that puts such a constructor in a scrutinee as well-typed. If the book's evidence does not kill it, the report counts it as surviving.

`--backend js` emits a closed `Nat` numeral as a BigInt literal, so `2880` is `2880n`. A numeral written with `suc` stays a chain of `muro__suc` calls. Assembly, including the Cortex-M image, and the MBI image keep the successor chain, because those representations are Peano. The other backends already emitted the host integer.

`std:le.muro` adds four evidence lemmas: `le-plus-left`, `le-plus-right`, `plus-mono-left`, and `plus-mono-right`. Each is structural recursion on `Nat`.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the JavaScript Nat literals and the headers carrying 0.27.14.
- `muro_visor` depends on `{:muro, "~> 0.27.14"}`.
- Version 0.27.14.

## 0.27.13

`mix muro.emit` to Elixir records the word kind of a variable bound by a `match` on a constructor field. The kind comes from that field's type in the constructor, after data parameters and indices are taken from the scrutinee. `eqi`, `lti`, `lei`, and the other word primitives accept a field of type `U8`, `U32`, `U64`, or `I64`, including a field reached through a nested match, an erased field, or a type that depends on an earlier field. An operand that is not a fixed-width word is reported with its source position.

`repr` skips an erased constructor field. The field lists used by the Elixir, JavaScript, and Go codecs, and the JavaScript host-list classifier, skip a field whose quantity is erased. A later field whose type names that erased field still shows the name. A grade pair stays a field, because the host value keeps it.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.13.
- `muro_visor` depends on `{:muro, "~> 0.27.13"}`.
- Version 0.27.13.

## 0.27.12

Callers change nothing. This release is faster to check, and diagnostics and emitted output are unchanged.

The parser is now near-linear on deeply nested books. `push_span/2` took the length of the span stack and split it on every node, and the stack is as deep as a right-nested term, so a book such as `examples/cshrl/envs/queens8.muro` (a `cons` nested about two thousand deep) paid quadratic time there. It now pops exactly its children in one walk. `parse_atom/1` also tried every keyword at every atom, about a hundred prefix probes per atom. It now scans the word once and looks it up in a map. `Π` and `λ` stay on the old keyword test.

An imported book is checked once per load. `Muro.Load` keeps, on the context of one load, the books it has checked, keyed by path, the SHA-256 of the bytes, the fuel, and the `params: :open` and `judge` flags. A file reached by two imports is parsed, joined, and checked once, and a second import of the same bytes returns that book. The check of a file is the check it gets alone: the file and what it imports. The importer is then checked over the whole joined book, imported definitions included, so nothing is skipped there. A name that means one thing inside the imported file and another in the importer, such as a prelude name the importer redefines, is judged in the importer's scope, as it was before this release. A book that still has an unsupplied param is not stored, since it is checked where an importer supplies the param. A book checked with `check: false` and a refused book are not stored. The cache ends with the load.

Before and after, prod build, median of five runs after one warm-up, in milliseconds:

| book | before conforms | before parse | after conforms | after parse |
| --- | ---: | ---: | ---: | ---: |
| queens8 | 448.4 | 332.7 | 138.7 | 56.2 |
| step | 267.0 | 16.2 | 241.7 | 7.4 |
| request | 78.7 | 22.1 | 68.0 | 9.9 |
| hechos | 204.3 | 17.3 | 181.3 | 7.0 |
| word | 13.8 | 3.5 | 10.0 | 1.3 |
| gpu | 12.0 | 4.9 | 9.1 | 2.2 |
| le | 4.1 | 2.4 | 2.4 | 0.9 |
| gpu_kernels | 28.8 | 2.8 | 23.3 | 1.0 |

`Muro.Parser.parse/1` on the 159 `.muro` files under `examples/`, `test/`, and `lib/muro/std/` returns the same terms as before. `mix muro.check` on the same 159 files gives the same stdout (apart from the version line), stderr, and exit code.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.12.
- `muro_visor` depends on `{:muro, "~> 0.27.12"}`.
- Version 0.27.12.
## 0.27.11

The `muro check` success line now reads `All terms check. Design rule: evidence never becomes a run.` A script that matches the full old line, `All terms check. Evidence never becomes a run.`, must match the new one. The prefix `All terms check.` is unchanged. Generated code is unchanged apart from the usual version line.

The README headline is `Proof-checked code. Zero runtime overhead.` It was reworded in this release. It had said `Formally verified code. Zero runtime overhead.`

`check-sound` is `ok`, on a fragment term, over a `GoodSig`, yields `Chk`: `chk` (a derivation of the checked term), `chk′` (a derivation of the instantiated pair of a family unfold), or `miss` (a premise is not at the type its rule requires). The Elixir checker is an unproved mirror. The twin `half_ok-checks` shows Agda Check accepts the Agda encoding of `half_ok`. Definition promotion in the judgment is `no-spec-def-in-evid` and `no-evid-def-in-run`. The head theorems say a non-spec derivation has no spec-headed subject. The success line is `All terms check. Design rule: evidence never becomes a run.` The generated header is unchanged.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.11.
- `muro_visor` depends on `{:muro, "~> 0.27.11"}`.
- Version 0.27.11.

## 0.27.10

The Agda library is checked with `--without-K` again. This restores the flag that 0.20.31 had dropped. The flag is in `agda/muro.agda-lib` and in the Makefile `AFLAGS`. `make agda` runs Agda with `--no-libraries`, and that command line is where the flag takes effect.

`mix muro.emit --backend mbi` and the other `mix muro.*` tasks are unchanged. Tests that compare what a `mix muro.*` task prints now drop Mix's project header line, `==> <app>`, through `Muro.Test.MixOutput.drop_project_headers/1`. Mix prints that line the first time its shell is used after another project has taken it, so the comparison depended on test order.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the headers carrying 0.27.10.
- `muro_visor` depends on `{:muro, "~> 0.27.10"}`.
- Version 0.27.10.

## 0.27.9

Callers change nothing. This is additive.

`F32` scalars are uninterpreted constants. A literal is `f32` and a decimal, stored as binary32 bits after round-to-nearest-even. `f32 -0.0` differs from `f32 0.0`. The operators are `fneg`, `frsqrt`, `fadd`, `fsub`, `fmul`, `fdiv`, `fmin`, `fmax`, `flt`, and `fle`. The checker assumes no float law. Identity at `F32` stays refused. `Tensor F32` stays outside that fragment.

`--backend wgsl` emits those operators inside `gmap`, `gzip`, `ggen`, and a simple `ggatherf`. A literal is `bitcast<f32>` of the stored bits. `greduce` of `F32` is the comment `greduce is outside the F32 fragment`. `gscan` of `F32` is `gscan is outside the F32 fragment`. The refusal line for an operator run is `<prefix>machine in <def> (<op>)`. C, Rust, Zig, JavaScript, Go, Lean, Haskell, V, and the NIF use it when the declaring file does not also carry a session, choreography, family, data type, or repr. Elixir and assembly omit the run and keep that line as a comment. MBI refuses the run with `mbi:machine in <def> (<op>)`. A kept run that calls a dropped operator is refused with the caller in `<def>`. `fsm`, `otp`, `node`, family JSON, Mermaid, and the equation suites do not emit the run. A parameter of type `F32`, with no operator, keeps the machine refusal that backend already prints. The table is in Machine numbers.

`examples/gpu_f32_kernels.muro` is the element book.

### Manual

- Machine numbers: the F32 operator table, which backends refuse, which omit, and the one refusal line. Grammar, language, GPU, library, limits, proofs, emit, and the backend pages point at that table.

### Package

- `test/fixtures/emit-examples.digest`: the F32 example, including the operator refusal comments, and the Go, Lean, and Haskell headers carrying 0.27.9.
- `muro_visor` depends on `{:muro, "~> 0.27.9"}`.
- Version 0.27.9.

## 0.27.8

Callers change nothing. This is additive.

`--backend asm` reads a spilled stack argument from the slot where it arrived, instead of copying it into the frame. A call stores an outgoing stack word only when that word is not already there. A call of another function this image emits, or of a runtime helper that takes only register arguments, leaves those words in place. Any other call stores them again. A callee-saved high register (`r8`–`r11`) is saved by moving it into a low register and pushing that register, and restored with `pop` and `mov`, and only when the function uses it. `r12` stays caller-saved. The image is still Thumb-1 for Cortex-M0. Proofs are unchanged.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the asm output and for the headers carrying 0.27.8.
- Version 0.27.8.

## 0.27.7

Callers change nothing. This changes the test suite and the release workflow only, and it adds nothing to the emitted output or to the CLI.

The test suite left its temporary directories behind. A run created thousands of directories under the system temp directory (`muro_synth_loop_`, `muro-contract-`, `muro-temporal-emit-`, `muro-axiom-`, and many more prefixes) and left most of them behind, so a machine that ran the suite repeatedly filled its disk. Now `test/test_helper.exs` makes one directory for the run, points `TMPDIR` at it, and removes it when the suite ends. Every `System.tmp_dir!/0` call in a test, in the code under test, and in a process a test starts lands there, so a new test cannot forget to clean up. A run directory is named `muro-test-<pid>-<random>`. A run that was killed before it could clean up leaves its directory behind, and the next run removes it once the process that made it is gone. The next run removes such a directory only when it is a directory and not a symlink, it is owned by the current user, and `kill -0` says the process does not exist. Any other answer, such as "Operation not permitted", counts as alive. The directory is first renamed to a tombstone and then deleted. It is not renamed back, because it was already judged stale and a new run with a reused pid has its own directory. The `muro_visor` tests use the same helper, with the prefix `muro-visor-test`. Caches that are meant to outlive a run (the Go module cache, the TypeScript compiler, and the cargo target directory of the GPU test) stay in the system temp directory, through `Muro.TestTmp.shared_dir/0`. One test wrote a fixed file in `/tmp`; it now writes under the run's directory. 
The library code under `lib/` already removes the directories it makes (`muro-git-` and the Hex tarball path) on every path, so it is unchanged.

The release job that builds the self-contained binaries left Burrito's unpack directories (`burrito_build_<id>` and `unpacked_erts_<id>`, about 45 MB each) in the system temp directory. A step at the start of that job now sets `TMPDIR` to the runner temp directory, which the runner empties at the start of every job. No other job sets `TMPDIR`, so the caches the test suite keeps in the system temp directory stay where they are.

### Package

- `test/support/test_tmp.ex`: the helper that makes and removes the run directory.
- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell headers carrying 0.27.7.
- `muro_visor` depends on `{:muro, "~> 0.27.7"}`.
- Version 0.27.7.

## 0.27.6

Callers change nothing. This is additive.

`--backend asm` writes a jump to a block inside the same function as `b` instead of `bl`. This covers the jumps to joins, loop exits, and dispatch arms of the allocator lowering, the slot lowering, and the session steppers. `bl` is 4 bytes and `b` is 2 bytes, so each such jump is 2 bytes smaller. `bl` writes `lr`, and `b` does not. A join is left by another jump or by the function epilogue, which returns through the caller's `lr`, which the prologue saves when the body uses `bl`, so the `lr` that `bl` wrote was never used.

The narrow `b` of Cortex-M0 reaches -2048..+2046 bytes. Before it writes a function, the emitter bounds the function's size from above. A function within 2000 bytes uses `b` for its jumps. A longer function keeps `bl` and keeps saving `lr`, so a far jump still assembles for Cortex-M0. Blocks that only jump on are skipped, a jump to the block that follows it is dropped, and a label that no jump names is dropped.

Functions in `.text` now start on a halfword boundary (`.align 1`) instead of a word boundary, which removes the padding `nop` between functions. Data keeps its alignment: the `.rodata` and `.bss` objects, the byte-literal groups, the session tables, and the inline literal pools are still 4-byte aligned, as a word load on Cortex-M0 needs. The emitted instructions are otherwise the same, and proofs are unchanged.

### Package

- `test/fixtures/emit-examples.digest`: regenerated for the asm output and for the Go, Lean, and Haskell headers carrying 0.27.6.
- `muro_visor` depends on `{:muro, "~> 0.27.6"}`.
- Version 0.27.6.

## 0.27.5

Callers change nothing. This is additive.

`--backend asm` can emit part of a book. `--asm-skip-unsupported` writes each run that fits the Cortex-M fragment and skips the rest, with one comment in the assembly file and one line on standard error. An emitted run or session that calls a skipped run refuses the book, and nothing is written. A book whose every run is skipped is refused. Without the flag, one run outside the fragment still refuses the whole book. `--asm-prefix TEXT` prepends TEXT to every symbol that file defines, joined as written, so two books that both define `has` can be assembled separately and linked. A local label `.Lname` becomes `.LTEXTname` and stays local. A symbol is renamed only where a symbol stands, so a run named `unified`, `comdat`, `cortex`, or `function` leaves `.syntax unified`, `.cpu cortex-m0`, `comdat`, and `%function` as they are. The weak COMDAT literals `muro_b_<digest>` and `muro_empty_bytes` keep their names, so books that carry the same bytes still share one copy. A skipped run emits nothing, and its name stays reserved so a generated step never takes it.

A byte literal's label `muro_b_<digest>` now carries all 64 hex digits of the SHA-256 of its bytes, where it carried 16. Only that symbol name changes, in every asm emit with or without the new options. Behavior and instructions are the same. Two different literals can share a label only by a SHA-256 collision, and one book still stops if two of its literals get the same label. A host that names such a label (for example in a linker script) re-emits to get the new name. The assembly file defines every symbol it mentions. The runs that are emitted are the same code a strict emit writes for them. Proofs are unchanged.

### Manual

- Emit: partial Cortex-M books and a symbol prefix.

### Package

- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell headers carrying 0.27.5.
- `muro_visor` depends on `{:muro, "~> 0.27.5"}`.
- Version 0.27.5.

## 0.27.4

Callers change nothing. This is additive.

A finite meeting that marks a party `may fail` makes progress. `fail-nostuck` in `Muro.AsyncFail` takes `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and `kind (check (init k (erase P) (erase Q))) ≡ is-yes`, and says every configuration reachable by the crash step `_⇝_` from `initF k mL₀ mR₀ P Q` is `FinalF` or takes a step. `FinalF` asks that both queues are empty and each party is stopped: a dead party counts as stopped, and a live party counts as stopped when it has halted. `meet-fail-nostuck` is that statement for the rendezvous crash step `_↣_`, with `∀ {m} → Sync.decide (erase P) (erase Q) ≡ Sync.yes m` as its checker premise. `fail-noreception` takes `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, `kind (check (init k (erase P) (erase Q))) ≡ is-yes`, a configuration `d` reachable by `_⇝_` from `initF k mL₀ mR₀ P Q`, and `deadL d ≡ false` and `deadR d ≡ false`, and says `classify` of the erasure of `d` is not a reception fault. `unrestricted-noreception-false` is a counterexample to the same statement without the two `dead ≡ false` premises: in one accepted meeting, a party stops and a drop leaves a head the receiver does not name, and that configuration still steps by another drop. `rec` stays outside that fragment. `always`, `eventually`, `leads_to`, and `role dead` on the crash graph stay Elixir model checking. The deadlock search is unchanged: it still walks the success continuation.

### Manual

- Proofs, limits, sessions, temporal, and fsm: crash-stop progress of finite meetings, with the premises of `fail-nostuck`, `meet-fail-nostuck`, and `fail-noreception`, and the counterexample `unrestricted-noreception-false`.
- For agents and extending: `agda/Muro/AsyncFail.agda` in the Agda module lists.

### Package

- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell headers carrying 0.27.4.
- `muro_visor` depends on `{:muro, "~> 0.27.4"}`.
- Version 0.27.4.

## 0.27.3

Callers change nothing. This is additive.

`choreo-progress` in `agda/Muro/ChoreoLive.agda` says that the projected system of a finite choreography is all `end`, or it can step. The model is synchronous rendezvous. A choice is a synchronous multicast step: the chooser selects the label and every other role of the choreography takes that arm in the same step. `Ready` requires every other role to be at its `bra p`. An asynchronous reading, where a role learns the choice only when it interacts, is not covered. The theorem is about the system in which every role runs its full local projection. It is not about processes that conform pairwise.

`Muro.Choreo.local/2` and `Muro.Choreo.restrict/3` mirror that projection. `check/4` does not gain a refusal.

### Manual

- Choreography, proofs, limits, and sessions: deadlock freedom of finite choreographies, with a choice as a synchronous multicast step.
- For agents and extending: `agda/Muro/ChoreoLive.agda` in the Agda module lists.

### Package

- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell headers carrying 0.27.3.
- `muro_visor` depends on `{:muro, "~> 0.27.3"}`.
- Version 0.27.3.

## 0.27.2

Callers change nothing. This is additive.

Acceptance of a two-party meeting is progress for a step relation defined beside the checker. `accept-nostuck`, `accept-final-empty`, and `refuse-stuck` are the finite asynchronous meeting. The recursive pair in `Muro.AsyncRecStep` is the same statement when `decideR` accepts. `check` still refuses a cyclic successor before that search, and the compiled graph of that pair can accept. `meet-progress` and `accept-nostuck⇄` are the rendezvous, in `Muro.Meet`. `done` with `stop` finishes asynchronously and sits outside rendezvous `Finished`. A party marked `may fail`, and a meeting of more than two roles, stay outside these theorems. The Elixir checker is unchanged.

### Manual

- Proofs, limits, sessions, and temporal: the three step relations and those progress theorems.

### Package

- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell headers carrying 0.27.2.
- `muro_visor` depends on `{:muro, "~> 0.27.2"}`.
- Version 0.27.2.

## 0.27.1

Callers change nothing. This is a fix.

`--backend c` no longer unpacks a pattern-bound field of parametric data from its `muro__slot` twice. A `match` on `Box Tok` that bound a field and passed it to a constructor or a function wrote `(Tok *)muro__slot_void((Tok *)muro__slot_void(x))`, which does not compile. The same applied to a word instance, where the second cast was harmless but redundant. The variable read now reports the layout it was unpacked to, so the caller adapts it once. The Rust and Zig backends were not affected. `test/muro_emit_c_slot_test.exs` compiles and runs a book that passes pointer and word fields onward, with `-Wall -Wextra -Werror`.

### Package

- `test/fixtures/emit-examples.digest`: the C image of `examples/repr_names.muro`, which unpacks a pattern-bound slot once, and the Go, Lean, and Haskell headers carrying 0.27.1.
- `muro_visor` depends on `{:muro, "~> 0.27.1"}`.
- Version 0.27.1.

## 0.27.0

**Breaking.** Callers of emitted Zig regenerate the file. Drop the `muro__allocator` argument, and the `try`, on each call of a function that does not take the allocator. Those are the functions that do not allocate, directly or through a call. A function that allocates, or that calls one that does, keeps `muro__allocator` first and keeps the error union.

A function takes `muro__allocator` first only if it allocates, directly or through a call. The set is the least fixpoint of that relation over the call graph. A recursive function that never allocates stays allocator-free, and so does a pair of functions that only call each other. A function without the allocator returns a plain type. A function with it returns an error union. A call passes `muro__allocator` only when the callee takes it.

A stream step is called through `muro__Step`. `uncons` does not know which step it calls, so every stream step takes the allocator and returns `anyerror!*const muro__Pair`. A fold step is a direct call and follows the same rule as a run. An unapplied lambda stays refused.

Checked `Nat` arithmetic is unchanged. `suc` and a library `plus` still panic with `muro Nat overflow` after `@addWithOverflow`.

### Manual

- Emit: the Zig signature.

### Package

- `test/fixtures/emit-examples.digest`: the Zig images, and the Go, Lean, and Haskell headers carrying 0.27.0.
- `muro_visor` depends on `{:muro, "~> 0.27.0"}`.
- Version 0.27.0.

## 0.26.18

Callers change nothing. This is additive.

`--backend asm` keeps the r7 window across a fixed sequence that does not write r7. A `bl` keeps it when the callee is a helper the image emits. Each of those helpers either never writes r7, or pushes r7 and pops it before returning. Any other write, and any other `bl`, drops the window.

On a far frame a load or store of r8-r12 uses r6, so the window stays. A near frame still stages that word in r7.

A composite parameter stays where it arrived. A register word is saved. A stack word is loaded at the use. A composite result is written through the hidden pointer. A call copies one outgoing stack word at a time. A call whose result is the function result passes that pointer on.

### Package

- `test/fixtures/emit-examples.digest`: the asm image that reads a composite from its incoming slots and writes a composite result through the hidden pointer, and the Go, Lean, and Haskell image headers carrying 0.26.18.
- `muro_visor` depends on `{:muro, "~> 0.26.18"}`.
- Version 0.26.18.

## 0.26.17

The formal unfolding of a shadowed `rec` is a bug fix. The old jump
kept the current environment. That is not substitution of a
mu-binder: under a shadowed name the next step unfolded as the inner
body. One `rec` is one frame. A jump restores the binder's frame and
drops frames the path pushed later. A process jump does the same.
One `pc-mu` is one frame. `pcont` restores the binder's frame, and
`shadow-proc` says the put that jumps to `Z` continues as the outer
cover, whose left arm is the get.

`muro check` of a prefix and of session conformance is unchanged.
Those walks store the original syntax and re-walk the binders on a
jump, so a sibling `rec` and a jump back to an outer `rec` already
saw the outer binder. The session IR lander did change. It writes
each `rec` into one `recs` map, and a choice or a `case` used to
land the next arm on that same map. A `rec` in one arm of `choose`,
`branch`, `isend`, `irecv`, or `case` rebound the name for the next
arm. `rec Y. choose (rec Y. send Nat Y) (recv Bit Y)` sent the
right-arm receive to the inner send. Each arm now starts from the
bindings of that node, and the receive returns to the choice. Rust,
Go, V, assembly, and a choreography role lower through
`Muro.IR.Session.machine/2` and follow the restored binding. The C
stepper already kept the outer binder: at that receive, `Y` is the
choice. Callers of `muro check` are unaffected. A program whose
emitted session machine took a stale sibling binding now takes the
outer one.

`lib/muro/prefix.ex` differs by a comment. The checker does not
compute the Agda derivative.

`agda/Muro/DerivRec.agda` is the Brzozowski derivative of a guarded
recursive protocol, under `--safe --guardedness`. The finite fragment in
`Muro.Deriv` is unchanged, including `δ-smaller`. A successful
elaboration compiles to a finite table of guarded heads. One move
reads that head and lands on the continuation; a variable is an
edge to the node of its binder. `δ-sound`, `δ-complete`, and
`legal⇔residual` say a word is a `Leg` prefix from a node of that
table exactly when the residual node exists, including a word that
goes around the loop. That `Leg` is the table relation. `closure` is
the list of node indices. `δ*-closed` says every residual is a
member, and `residual-len` says that list has the length of the
table. A jump back to `rec` is not a strictly smaller protocol. An
unguarded `rec` has no derivative. A dependent payload, an evidence
bound, an indexed bit, and a case have no derivative here. The
Elixir checker does not compute this derivative.

`agda/Muro/DerivAdeq.agda` denotes a node of that table as a
coinductive protocol (`denote`). The observation is the slot, and
each continuation is the denotation of the stored index. An index
the table does not have, and an inert slot, denote `vacant`
(`s-end`). `inert-not-unfold` says that observation is not the
unfolding of a dependent send or receive, an evidence bound, an
indexed bit, or a case. `Leg∞` reads `observe`. When every edge
stays inside the table (`AllB (length t) t`) and the index is in
range, `leg⇔∞` says `Leg t ms i` if and only if `Leg∞ ms (denote t i)`.
`leg→∞` does not need those hypotheses. Out of range, `Leg` rejects
the empty word and `Leg∞` accepts it. `δ*-denote` and `residual-denote`
need `AllB (length t) t`. Under that bound, `δ*-denote` says a
successful `δ*` is the node `walk∞` reaches, and `residual-denote` is
that node up to `_~_`. `accept-sound∞` says `accept` true is a `Leg∞`
prefix of the denotation. `accept-complete∞` and `accept⇔∞` need
the same bound and the in-range index. `embed` sends a finite
`Proto` to an `∞Proto`. Forms this fragment does not step embed as
`vacant`, and `prefix⇔∞` says `Muro.Prefix.Leg` is `Leg∞` of that
embedding. `Muro.Rec` restores a variable to the mu-frame of its binder.
One `rec` is one frame. A jump drops frames the path pushed
later. The old jump kept the current environment. A process
variable restores the same way (`pcont`, `shadow-proc`).
`compiled` says every successful closed elaboration of
the derivative fragment (end, send, recv, choose, branch, and
guarded rec) is bisimilar to `unfold` of `cont`. `loop-node`,
`end-node`, `ch-node`, `flat-node`, `nest-node`, and
`shadow-node` are that theorem: a loop, a straight send and
receive, a choice, two names on one node, a jump out of a fresh
inner binding, and the rebinding `shadowS`. An inert slot is
not that unfolding.

The page is [Sessions](manual/sessions.md#a-legal-prefix).

### Files

- `agda/Muro/DerivAdeq.agda`
- `agda/Muro/DerivRec.agda`
- `agda/Muro/Rec.agda`
- `agda/Muro/Deriv.agda`
- `agda/Muro/Prefix.agda`
- `agda/Muro.agda`
- `Makefile`
- `lib/muro/prefix.ex` (a comment: the checker does not compute the Agda derivative)
- `lib/muro/ir/session.ex`
- `test/muro_ir_session_test.exs`
- `test/muro_prefix_test.exs`
- `test/muro_session_test.exs`
- `manual/sessions.md`
- `manual/proofs.md`
- `manual/limits.md`
- `manual/extending.md`
- `manual/for-agents.md`
- `README.md`

### Package

- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell image headers carrying 0.26.17.
- `muro_visor` depends on `{:muro, "~> 0.26.17"}`.
- Version 0.26.17.

## 0.26.16

Callers change nothing. This is additive.

`agda/Muro/Own/` proves a fractional buffer permission algebra on a sidecar heap beside the closed-run image. A share is a natural of a fixed whole. Composition is addition, defined when the sum is at most the whole. The full share is the only one that may write or free. `auth-comp` and `auth-end-comp` say the two maps of an `Auth` derivation compose, at the start and at the end. `reader-excludes-write` says a positive complementary share rules out a writable local share, and `held-blocks-write` says it rules out a write, so a live reader does not coexist with a writer. `overlap-refuted` is the closed program that puts a complementary reader beside a local writer. Split and join move a complementary share between two maps and do not change their sum. Drop is its own relation: `keep` is the only reflexive case, a drop keeps a live full share, and it cannot create a writer. Authorized programs are never refused (`safe`). A write or a free without the whole local share is refused and leaves the heap unchanged (`unauth-write`, `unauth-exec`). `frame` is that accepted class for a disjoint frame map (`Disj`) whose framed local map still composes with the complement (`held ⋆ pf`), including cells outside the footprint and a suffix of slots (`frame-suffix`). `p ⋆ f` alone does not give that composite (`frame-comp-gap`). A join or an allocation needs the frame share there to be empty, and a strict drop needs the framed share to stay below the whole. Those three premises are forced by the algebra. The end of a general suffix frame is the composite with the padded map. On a read/write program it is the append (`frame-suffix-rw`). A pre-existing cell that an authorized run changes was written or freed under the whole local share (`covered-safe`). The heap is a sidecar. `Muro.IR` has no store. `heap-of-run` says the sidecar after a mixed run agrees with `exec` of the footprint projection, and `pure-step-heap` says a pure `ev` step leaves the maps and the heap unchanged, for every closed-run term. For an authorized program, checked `exec` and the erased machine `exec0` agree on the heap and the outcome (`erase-agrees`). `erase-agrees-rejoined` is that agreement on the split-join-write derivation and the live heap. `exec0` performs the footprint steps, treats a ghost step as a heap no-op, does not consult shares, and does not return `refused`. `erase-changes-heap` is an unauthorized program: deleting a split in front of a write, started from the full share, turns a `refused` stop into a write that stores 7. That program has no `Auth` derivation. The worked example refuses a half-share write on the machine, refuses it again after the local half is dropped, and accepts the same write after the shares are joined. Grades, the checker, and the emitters are unchanged. There is no surface syntax. The proof is not a theorem about emitted code.

### Package

- `agda/Muro/Own/Share.agda`, `agda/Muro/Own/Perm.agda`, `agda/Muro/Own/Heap.agda`, `agda/Muro/Own/Run.agda`, `agda/Muro/Own/Example.agda`, `agda/Muro/Own/Image.agda`.
- `manual/ownership.md`.
- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell image headers carrying 0.26.16.
- `muro_visor` depends on `{:muro, "~> 0.26.16"}`.
- Version 0.26.16.

## 0.26.15

Callers change nothing. This is additive.

`wlaw` is evidence for associativity, commutativity, and left and right identity of wrapping `addi`, `muli`, `andi`, `ori`, and `xori` at `U8`, `U32`, `U64`, and `I64`. It takes no argument. The goal is the equation, matched as written. Anything else is refused, and the message names the accepted shapes. `wlaw` in a `run` term is refused (`no promotion: wlaw in run mode`). `agda/Muro/WordLaw.agda` proves those residue laws under `--safe`. The Elixir `wlaw` check matches the same shapes and is not that proof. The Elixir mirror is `lib/muro/word_law.ex`.

`std:gpu.muro` defines `Fin`, `Vec`, the combinators `gmap`, `gzip`, `ggen`, `ggather`, `greduce`, `gscan`, and `gscan8`, the `U32` monoids `add32`, `mul32`, `and32`, `or32`, and `xor32` and the `U8` monoids `add8`, `mul8`, `and8`, `or8`, and `xor8`, each built from `wlaw`, and the device session. `gscatter` is not in the book: an injective write does not fill every slot. `examples/gpu_kernels.muro` is a zip, a map, a gather, a reduce, a scan, and a generate, plus capture, `U8`, and shift kernels.

`--backend wgsl` emits a scalar `U32` or `U8` body of those combinators as a WGSL compute kernel. A `U8` combine is masked at every step, including the workgroup tree, the padding lanes, the scan, and the carry across workgroups. Inlining gives each cloned binder a fresh name and keeps a helper's free name on the definition it meant, even when a caller local uses the same spelling. A shift helper is spliced from the expanded body. A run outside the fragment is a comment that names the definition. It is not approximated. `--out DIR` writes `DIR/kernels/<name>.wgsl` and a wgpu crate at `DIR`. The device protocol is `muro__sessions`, generated through `Muro.IR.Session` and the Rust session emitter, and bound to wgpu. There is no `unsafe`. The pipeline layout lists every declared binding, so an unread input stays in the group. A dispatch wider than 65535 workgroups uses two dimensions and rebuilds the linear group id. `submit`, `poll`, and the map callback return an error to the caller. Shifts at or past the width keep Muro's guarded result. `agda/Muro/Gpu.agda` proves the tree reduction (`reduce-fold`), the scan schedule (`scan-fold`), and the write maps (`identity-exactly-one`, `injective-at-most-one`, `image-exactly-one`). The emitted WGSL is trusted generated code, covered by emit tests. There is no verified compilation. A non-commutative "last nonzero" monoid is not a `wlaw` goal. The generated crate's `last_nonzero_for_test` and `last_nonzero_scan_for_test` are schedule probes for the tests, not language kernels.

`mix test --only gpu` runs the kernels on an adapter. It is excluded by default and skips when no adapter is found. An evaluator disagreement fails. Lengths the structural evaluator cannot finish are compared with the reading only. naga validates every emitted kernel in the default test run. See `manual/gpu.md`.

### Files

- `agda/Muro/WordLaw.agda`
- `agda/Muro/Gpu.agda`
- `agda/Muro.agda`
- `Makefile`
- `lib/muro/word_law.ex`
- `lib/muro/std/gpu.muro`
- `lib/muro/emit/wgsl.ex`
- `lib/muro/emit/wgsl_host.ex`
- `examples/gpu_kernels.muro`
- `manual/gpu.md`
- `manual/limits.md`
- `manual/grammar.md`
- `manual/library.md`
- `manual/emit.md`
- `manual/for-agents.md`
- `CHANGELOG.md`

### Package

- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell image headers carrying 0.26.15, and the asm images that put each byte literal in its own COMDAT group.
- `muro_visor` depends on `{:muro, "~> 0.26.15"}`.
- Version 0.26.15.
## 0.26.14

Callers change nothing. This is additive.

`--backend asm` addresses a frame slot past 1020 through r7, and it keeps that base while the slot stays in the same 128-byte window. A label clears the base. A call keeps it, because the prologue saves r7. Any other instruction that writes r7 clears it: r7 as the destination, r7 in a `pop` or `ldm` list, or r7 as a written-back `ldm` or `stm` base. A near slot stays one `ldr` or `str` from sp.

Each byte literal is its own COMDAT group, named from the bytes. Two functions, or two objects, that emit the same bytes keep one copy. `--gc-sections` drops a literal nothing calls.

A `run internal` with no parameters whose body is a closed word, including `toU64` of a closed `Nat`, is substituted at each empty call. The definition is dropped when nothing still calls it. An exported run stays a call.

### Package

- `test/fixtures/emit-examples.digest`: the Go, Lean, and Haskell image headers carrying 0.26.14, and the asm images that put each byte literal in its own COMDAT group.
- `muro_visor` depends on `{:muro, "~> 0.26.14"}`.
- Version 0.26.14.

## 0.26.13

Callers change nothing. This is additive.

The consistency proof now covers any signature, not only the empty one. No closed normal evidence term has type Empty, and closed evidence makes progress. A reduction step keeps that type when the signature is `WfSig`. `checkSig-wf` needs `GoodSig` and `Real` (every body is `chk`). `checkSig` does not derive `Real`. A family unfold is `chk′`, a derivation of a different term. For a book in the fragment, acceptance gives the constructor telescopes and the strict positivity the data rules use. Normalisation of closed evidence is still the open hypothesis. The manual pages say which fact needs which hypothesis.

### Files

- `agda/Muro/Pos.agda`, `agda/Muro/WfData.agda`, `agda/Muro/SigWf.agda`, `agda/Muro/Consistency.agda`.
- `agda/Muro/Check.agda`: the data-declaration walk and the constructor parameter skip are top-level functions (`checkDatasGo`, `skipCtor`) so a proof can follow them. The checker decides the same things.
- [How we know the checker is right](manual/proofs.md), [Limits](manual/limits.md), [Extending the kernel](manual/extending.md).

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.13"}`.
- Version 0.26.13.

## 0.26.12

Callers change nothing. This is additive.

The mode wall is one theorem. `Muro.Wall.no-spec-head-⇒` and
`no-spec-head-⇐` say that no run or evidence derivation, inferred or
checked, has a subject whose head is a spec-only former: `Type`, Π,
`Nat`, `Unit`, `Empty`, an identity type, a data type, a product type,
or ν, applied to arguments or annotated. `specHead` classifies every
term former by a case with no default, so a new former must be placed
in or out of the class, and a new typing rule must keep the theorem for
the module to check. ν (`Stream`, `Always`, `~`, and declared families)
had no lemma before; `no-run-nu` and `no-evid-nu` are new. The existing
per-former lemmas are now instances of the class theorem.

The README headline in this release still said "Formally verified code. Zero runtime overhead." The headline was reworded in 0.27.11 to "Proof-checked code. Zero runtime overhead."

### Files

- `agda/Muro/Wall.agda`
- `README.md`
- `manual/wall.md`
- `manual/limits.md`
- `manual/proofs.md`
- `manual/extending.md`
- `manual/for-agents.md`
- `test/fixtures/emit-examples.digest`

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.12"}`.
- Version 0.26.12.

## 0.26.11

Callers change nothing. This is additive.

`agda/Muro/Deriv.agda` is the Brzozowski derivative of a protocol by one
move, on the finite fragment of `Muro.Prefix` (end, send, recv, choose,
and branch), under `--safe`. `accept` is the derivative test. `δ-sound`
and `δ-complete` say a move is legal exactly when its residual exists
and the rest of the word is legal there. `legal⇔residual` says a list
is a legal prefix if and only if `Is-just (δ* ms S)`, so `accept` is
complete as well as sound. The derivative of the other end is the other
end of the derivative. Each residual is a strictly smaller protocol.
`residual-len` and `δ*-closed` say the reachable residuals of `S` are
the list `residuals S`, of length at most `size S`. Recursion, a named
continuation, a dependent payload, an evidence bound, an indexed bit,
and a case have no derivative in this module.

The page is [Sessions](manual/sessions.md#a-legal-prefix).

### Package

- `test/fixtures/emit-examples.digest`: the Go and Lean image headers carrying 0.26.11.
- Version 0.26.11.

## 0.26.10

`--backend v` writes one V module beside the book. Callers of the other
backends change nothing. This is additive.

Data is an enum, a struct, or a sum. Runs are functions. `Nat` is a
checked `u64`: addition that wraps panics, and a numeral above
`2^64 - 1` is refused. A slice shares its bytes. A run that builds
bytes appends to a caller buffer. A session is a step function. A
choreography, a keyed family, and a temporal formula are refused.
Word arithmetic wraps without a host overflow, so the image gives the same
answers under `-prod` and `-check-overflow`, and a right shift of an `I64`
is arithmetic. A book with more than eight type parameters on one data type
is refused. `--v-module` sets the module clause. `kind: :v` is a `muro gen` target
ending in `.v`. The page is [V](manual/v.md).

`test/fixtures/emit-examples.digest` records the version header, so it
moves with this version. The other images are unchanged.

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.10"}`.
- Version 0.26.10.


## 0.26.9

Callers change nothing. This is additive.

`--backend asm` lowers `divi` and `remi` of `U8`, `U32`, and `U64` in the zero-heap protocol image. A zero divisor is `wnone`. The helpers are `muro_udiv64` and `muro_urem64`, and each is emitted only when a run uses it. `Opt U64` is four words: a tag, a zero pad, and the `U64` on an even word, returned through the hidden result pointer. A non-recursive single-constructor boxed type whose fields are all live and have protocol layouts uses the same placement as `unboxed data`. A recursive product, a boxed type with more than one constructor, and a constructor with an erased field stay `asm:scope`. A generated fold step keeps the run-image name `stepN` unless a source run has that name, in which case the emitted label is `muro_fold_stepN`.

### Package

- `test/fixtures/emit-examples.digest`: the Go and Lean image headers carrying 0.26.9.
- Version 0.26.9.

## 0.26.8

Callers change nothing. This is additive.

`--backend haskell` emits a session in the supported fragment as a phantom channel indexed by a promoted protocol. `muro__send`, `muro__recv`, `muro__pick0`, `muro__pick1`, and `muro__offer` change that index, so a send on a receive, a receive of the wrong payload, or a label that is not offered is a GHC type error. A recursive session is `Muro__Fix` plus a closed family that unfolds one step. The host drives two `IORef` queues. `Safe` stays on. `UndecidableInstances` is added only for one dual unfold of a recursive session. A choreography, a keyed family, a temporal formula, a conformance, a meeting, and an F32 or machine run stay refused. A session outside that fragment is refused with a reason.

`--haskell-linear` emits a `%1` arrow for a binder muro grades as linear. An affine binder and a graded binder stay ordinary arrows. GHC linear means exactly once. Muro affine means at most once. The muro checker remains the enforcement. The GHC mode is an independent cross-check. A linear force is a `case` on `muro__deepL`. On GHC 9.6, `seq` and a bang pattern are not linear uses. The default module does not enable `LinearTypes`.

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.8"}`.
- Version 0.26.8.

## 0.26.7

`--backend haskell` writes one Safe Haskell module beside the book.
`data` declarations are strict algebraic types. Runs are strict
functions. `Nat` is `Numeric.Natural.Natural`, and subtraction is
truncated. A guarded stream is a lazy tail, so taking a finite prefix
terminates. Erased arguments and type indices are omitted. Affinity
stays with the checker: GHC linear types mean exactly once, and muro's
affine grade means at most once. A session, a choreography, a keyed
family, a temporal formula, a conformance, a meeting, and an F32 or
machine run are refused. The page is [Haskell](manual/haskell.md).

A value that is not a stream is forced where evaluation forces it. An unknown layout is forced too, at least to weak head normal form, and deeply by `muro__deep` when `Muro__Rnf` needs no constraint on a type parameter. `muro__rnf` reduces the value in place. The last recursive field is a tail call, so a long spine does not build stack. A signature carries no `Muro__Rnf` constraint. A stream stays lazy only when its layout is positively a stream, and building a stream does not run its first step. Pair and option fields stay lazy so a stream can sit in them, and the class walks those fields. A stream field is not walked. A `Type` parameter that follows a value parameter stays in the Haskell type. Qualified imports are those the emitter recorded on fragments it actually emits, so a dropped instance or a string literal that mentions `MuroNat.` does not add an unused import. An F32 or machine run is `haskell: machine in <name>`.

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.7"}`.
- Version 0.26.7.

## 0.26.6

Callers change nothing. This is additive.

`examples/real_proj.muro` defines `EvReal`, an evidence Cauchy real: a
sequence of non-negative dyadics, a modulus, and the Cauchy property,
as a spec telescope whose codomain is an identity. A run that uses it
is refused by the existing run-type check. `proj_ok` derives an absolute
error bound from a checkable witness. The triangle step `real_proj.triBound`
is proved in the book from natural-number lemmas. There is no axiom. No
run reaches the proof. `hold` returns its `F32`,
and the evidence is erased. `examples/real_proj_nx.muro` emits `Nx.add`
for `addt` on `Tensor F32`.

`agda/Muro/Reals.agda` is that projection for signed rationals, checked
under `--safe`, with no postulate. A finite binary32 value is an exact
dyadic. NaN and the infinities sit outside the relation. The witness
adds a slack of `1/2^k`. The limit statement for a constant real also
holds at error 0. `agda/Muro/ExampleReals.agda` checks the telescope
and the refusal as de Bruijn terms. `Makefile` lists both modules on
`agda-safe`, and `agda/Muro.agda` imports them.

The bound is absolute error only. Rounding-error bounds, relative
error, interval arithmetic, and a correctly-rounded projection are not
provided. `F32` still has no scalar operation, so the residual is a
parameter or `addt`. See `manual/reals.md` and `manual/limits.md`.

### Files

- `agda/Muro/Reals.agda`
- `agda/Muro/ExampleReals.agda`
- `agda/Muro.agda`
- `Makefile`
- `examples/real_proj.muro`
- `examples/real_proj_nx.muro`
- `test/muro_real_proj_test.exs`
- `test/fixtures/emit-examples.digest`
- `manual/reals.md`
- `manual/machine.md`
- `manual/limits.md`
- `manual/examples.md`
- `manual/library.md`
- `manual/index.md`
- `manual/manifest.yml`
- `manual/for-agents.md`
- `AGENTS.md`
- `llms.txt`
- `CHANGELOG.md`

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.6"}`.
- Version 0.26.6.

## 0.26.5

`--backend asm` keeps a live value in a register on Cortex-M0. `r0`–`r3`
carry arguments and results. A value is assigned one of `r0`–`r6`, then
`r12`, then `r8`–`r11`. `r7` is only a scratch: it builds an address past
1020 bytes and breaks a copy cycle. `r6` is reserved the same way when
the frame is too far for one scratch. `r0`–`r3` and `r12` are
caller-saved. `r4`–`r6` and `r8`–`r11` are callee-saved, so a value that
is live across a call takes one of those, and a high register is moved
with `mov`. A low-to-low copy is `movs`, the ARMv6-M encoding, at points
where the flags are dead. A value that does not fit is spilled. A composite of four bytes or less is returned in `r0`, so a C
caller on the chip can call the generated function. A larger composite
is still returned through a hidden result pointer. Session step
functions are the same bytes at the C boundary.

The image that stored every live value in a stack slot is still
produced (`Muro.Emit.Asm.render/3` with `lowering: :slots`). The two
images agree on the asm fixtures, and both agree with `Muro.IR.Eval`.
The new checks cover a spill under register pressure, a `Nat` kept
across a call, a loop, a recursion on `suc`, and the WebSocket C host.

The table is the whole assembled `.text`, and the instruction count of that image. A Nat image includes its runtime in both columns. `ping` is a session book.

| book | stack slots | registers |
| --- | --- | --- |
| `half_ok` | 228 bytes, 98 instructions | 216 bytes, 86 instructions |
| `internal_ok` | 156 bytes, 65 instructions | 144 bytes, 59 instructions |
| `fnv_slice` | 238 bytes, 108 instructions | 182 bytes, 80 instructions |
| `ping` | 1044 bytes, 418 instructions | 1044 bytes, 418 instructions |
| `asm_words` | 1691 bytes, 801 instructions | 1815 bytes, 863 instructions |

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.5"}`.
- Version 0.26.5.

## 0.26.4

`--backend asm` emits each session as a zero-heap Cortex-M0 step
function, after the runs, in the protocol image and in the Nat image
(#387). A session `s` is `muro_sess_s_init`, `muro_sess_s_step`, and
`muro_sess_s_expect`. The host owns one state word, passes each event
as a direction, a kind, and a word, and gets a status back. A refused
event leaves the state word unchanged. The direction, kind, and status
numbers are the C stepper's. A data word is the constructor's index in
its own type, the tag the image's runs take and return; C's
`step_word` numbers constructors across the book instead. A case on
the value just exchanged, or on a protocol-image run of it, is a
compare in the step. Payloads are Nat, Bit, Unit, and all-nullary
data.

A session outside that fragment (parameters, evidence actions, pairs,
records, vectors, data with fields, unguarded recursion, a run case
the image cannot call) is omitted with `@ session s is not emitted:
reason` in the file, as the Rust and JavaScript steppers omit one. The
runs and the other sessions are still emitted, so a book that emitted
before still does. A book with sessions and no run is the zero-heap
image, so its file no longer carries the Nat arena and `muro_suc`,
`muro_from_u64`, `muro_to_u64`, and `muro_reset`, which nothing in it
called; `examples/ping.muro` is the recorded image that changes.

Tests run every emitted session of the session example books against
the `--backend fsm` machine on seeded traces, refused events included,
through a C driver on QEMU. A C host on QEMU runs a WebSocket server
through the generated code: the RFC 6455 upgrade check, frame headers,
and a `ws-server` session, with a text and binary echo, Ping and Pong,
Close, a refused event after Close, a connection failed with 1002, and
a handshake refused with 426. Run results are checked against
`Muro.IR.Eval`. The upgrade book from muro-http is vendored under
`test/fixtures/muro-http/ws/`.

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.4"}`.
- Version 0.26.4.

## 0.26.3

The Elixir emitter lowers `sliceUntil`, `sliceAfter`, `slice`, and
`sliceGet` / `bytesGet` to inlined module helpers (`muro_btil/2`,
`muro_baft/2`, `muro_bsub/3`, `muro_bget/2`) when those primitives
appear inside `emit_module/2`. A one-byte search used to be a fresh
`:binary.match(s, <<b>>)` in a closure applied at every call site,
then a `:binary.part/3` or `:binary.at/2`. The helpers scan the first
16 octets by pattern matching and continue with `:binary.match/2`
past that. The needle is the byte modulo 256, as `<<b>>` was. A slice
is `binary_part/3`. Outside `emit_module/2` the primitives stay the
closures applied in place. `Muro.Emit.Helpers.Scan` reserves the new
names, so a run of that spelling takes the `_2` form.

The emitted module computes the same values. A search that hits in
the first 16 octets, or misses on a short slice, is cheaper than a
`:binary.match/2` call; a search that runs past 16 octets pays a
little more (about 100 ns on a 4 KB miss).

### Tests

- `test/muro_emit_bytes_helpers_test.exs`: the module calls the
  helpers; the helper names are reserved; the helpers agree with the
  closures on random slices of length 0–40, 63–65, 200, and 4096, on
  many byte values, and on offsets and lengths at and past the edges.
- `test/muro_bytes_test.exs`: the Elixir image of `examples/bytes.muro`
  contains `binary_part`.
- `test/fixtures/native-main/bytes/bytes.ex.golden`: the Elixir image
  of that example.
- `test/fixtures/emit-examples.digest`: the Elixir images of `bytes`,
  `request-line`, `unboxed`, and `word_match`, and the Go image header
  carrying 0.26.3.

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.3"}`.
- Version 0.26.3.

## 0.26.2

`muro emit --backend lean` writes a session as a finite state machine, a choreography as a monitor, and a family of a choreography as one copy of that monitor per key. A keyed family is a dispatcher: `arrive`, `resolved`, `withdraw`, `waiting_on`, `skip`, `drop_key`, `revert`, and `close_keys` return `Except`, with the same decisions as the family step. Session, monitor, and family names, including `rfl`, `not`, and `min`, are claimed against the reserved identifier set derived from the Lean sources under `lib/muro/emit/lean*`. A small finite machine has a `decide` theorem for its transitions and for its accepting state. A larger finite machine has one `rfl` example per accepted step. A keyed family has no `decide` theorem over keys. A temporal declaration in that file is a comment. A stream is still refused. The file still needs Lean 4 core only, and a closed evidence equation is still a theorem the kernel checks by `rfl`. The reserved-identifier scan treats a type arrow (`→`) as the end of a binder list, so `| some_2 : Nat → Wrap` does not bind `Nat` or `Wrap`. A dotted path (`Tree.node`, `PlanRole.a`) is not a binder. A destructuring `let` and a `def`, `structure`, or `namespace` whose name is interpolated still bind their parameters and fields, so those names stay out of the reserved set.

### Tests

- `test/fixtures/emit-examples.digest`: the Lean image of the examples, and the Go image header carrying 0.26.2.
- Session, monitor, and family names `rfl`, `not`, and `min` are claimed. Tests scan every book this backend emits, including sessions, monitors, and families.
- The reserved-identifier scan is checked against an independent harvest of binders in the emitter Lean sources.

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.2"}`.
- Version 0.26.2.

## 0.26.1

The Lean backend reserves every unqualified identifier the emitted
image relies on, not only Lean core names and the runtime helper
names. The reserved set is derived from the runtime helpers and the
Lean sources and string literals under `lib/muro/emit/lean*` (`rfl`,
`min`, `linter`). A new file there rebuilds the set on the next
compile. A constructor named `some` or `true`, or a run named `rfl`
or `min`, is renamed (`some_2`, `rfl_2`) at every use site. Two
inductives may still share a short name (`Tree.leaf` and `Bush.leaf`).
Collision-free books emit the same Lean text as 0.25.6. Tests scan
every book this backend emits, so a bare name the image uses and does
not reserve will fail the suite.

### Package

- `muro_visor` depends on `{:muro, "~> 0.26.1"}`.
- Version 0.26.1.

## 0.26.0

**Breaking.** Emitted C, Rust, and Zig represent `Nat` as an unsigned
64-bit integer. Callers must regenerate and change `Nat`-typed
arguments and results from the Peano struct or enum (`zero()`,
`suc()`, `NatNode`) to plain integers. Overflow past 2^64−1 traps.

C `muro__nat`, Rust `muro__Nat`, and Zig `muro__Nat` are `uint64_t` or
`u64`. `zero` is 0. `suc` is a checked add of one. A numeral is that
literal. A numeral above 18446744073709551615 is refused at emit
(`nat: numeral does not fit in u64`, the same text for all three).
`match` on zero and suc tests the integer and binds the predecessor. Word conversions are casts with
the same residues as `Muro.Word` and `Muro.IR.Eval`. The library runs
`pred`, `plus`, `max`, `min`, `minus`, and `compare` are one host
operation when the declaration is the library one. `plus` uses the
same checked add. `pred` and `minus` saturate at zero. A redefined or
mutant body stays the emitted recursion.

Overflow calls `muro__NAT_TRAP` in C, which is `abort` unless the build
defines it, after `__builtin_add_overflow`; panics
with `muro Nat overflow` in Rust after `checked_add`, and calls
`@panic("muro Nat overflow")` in Zig after `@addWithOverflow`,
including a ReleaseFast build. There is no bignum. A Peano value of n
is n heap nodes, so the previous representation could not hold a `Nat`
of 2^64 or more. A checked `u64` replaces that out-of-memory failure
with a deterministic trap, allocates nothing for the integer, and
makes the six library operations constant time.

The C session stepper stores the integer and no longer refuses a nat
above 100000. A protocol bound such as `nat_at_most` is still checked.
The JavaScript session image still refuses a nat above 100000. The
assembly backend still builds a Peano chain in its arena. Elixir still
uses an unbounded integer. Go still uses `*big.Int`.

A pair field, a stream seed, an environment capture, a polymorphic
constructor field, and a function parameter or result whose written
type is a bare type parameter are `muro__slot` (`uint64_t`) in C. A
`Nat` or a word is the bits. A pointer, a string, or an enum is packed
through `uintptr_t`. A spec alias of `Nat` is `muro__nat`. Zig parameters,
returns, data fields, `Opt`, and environment captures are the integer.
A Zig pair slot and a stream seed stay `*const anyopaque` and hold one
heap `u64`. Rust keeps a `Nat` inside `muro__Erased` as the integer.
`Debug` prints that integer.

A Nat NIF passes the integer in and returns it. An argument that does
not fit in 64 bits is still a bad argument. A `Nat` overflow inside the
run does not abort the VM: the NIF build defines `muro__NAT_TRAP` as
`muro__nif_trap`, which `longjmp`s to the entry that holds the lock. The
entry discards the call's block, releases the lock, and returns `badarg`,
so the caller sees `ArgumentError`, as the previous Peano NIF did for a
result that did not fit. Standalone C still aborts. `muro__str_len`
counts in a checked `muro__nat` too.

Migration:

- `plus 18446744073709551615 1` is `18446744073709551616` in Elixir. It
  traps in C, Rust, and Zig, and is `ArgumentError` from a NIF. Do not
  depend on either result.
- A NIF caller that rescued `ArgumentError` for a `Nat` that did not
  fit still sees one. A caller that did not expect one for an overflow
  now gets one instead of a dead VM.
- Native `Nat` removes allocation, not recursion depth. A run other than
  the six library operations that recurses once per unit of its
  argument, tail calls included, can exhaust the stack on a very large
  argument and crash the process, in a NIF as in any other C. The
  emitter does not lower that recursion to a loop. Build such a run from
  `pred`, `plus`, `max`, `min`, `minus`, and `compare`, which are
  constant time, or bound the argument.

### Tests

- `test/muro_emit_nat_host_test.exs`: large nats (`1000000` and a value
  near 2^63), library operations, word round-trips, and a boxed nat
  agree with the Elixir image on C, Rust, and Zig. `suc` and `plus` of
  2^64−1 trap (C abort, Rust panic, Zig panic under ReleaseFast)
  instead of wrapping. A numeral above 2^64−1 is refused at emit.
- The overflow trap in a NIF is `ArgumentError`: `suc` of 2^64−1,
  `plus` of 2^64−1 and 1, 2^63 and 2^63, and 2^64−1 and 2^64−1. The
  lock and the block are released, so later calls from one process and
  from many at once still compute, and the VM stays up. 2^63 and
  2^63−1 sum to 2^64−1.
- A sum of 2^63 and 2^63, with neither argument at the maximum, and a
  sum of two maxima trap in C, Rust, and Zig. Library operations at
  2^64−1 and 2^63 are checked on all three.
- The C session wire test carries 2^63 and 2^64−1.
- The C session tests accept a nat past the old cap.
- Rust tests emit a nat between 100001 and 2^64−1 and skip only a nat
  that does not fit in `u64`.
- `manual/emit.md` describes the representation, the trap, and why
  this is not a bignum.
- Version 0.26.0.

## 0.25.8

The Go backend emits a stream as `MuroStream[T]`. `Uncons` applies the
step once and returns the element paired with the advanced stream.
A jump into another session, or into the dual of one, is emitted when
a jump to the same session is refused, and the actuals rebind the
target's parameters. A `case` on a run of one argument converts the
value, calls the run, and follows the constructor of the result.
A book that declares `data` and no session, choreography, or family
is the sealed types and their constructors. A stream whose step is a
function as a value is refused with `go: lambda in <def>`, not
`go: stream in <def>`. That is `examples/cshrl/std/stream.muro` and
`examples/cshrl/envs/optimal.muro`.

A book Go already emitted stays byte-identical. The wider lowering
runs only after the previous one refuses.

### Tests

- Stream heads agree with `Muro.IR.Eval`, including a `Nat` past
  `int64`.
- A jump into another session or its dual, and a `case` on a run,
  agree with the Elixir machines.
- Frame, utf-8, and request runs from the muro-http books agree with
  `Muro.IR.Eval`.
- The live tests are not on CI. A runner without Go skips them.

### Package

- Version 0.25.8.

## 0.25.7

`--backend asm` emits a zero-heap protocol fragment beside the existing
Nat fragment. A book whose live layouts are words (`U8`, `U32`, `U64`,
`WBool`), all-nullary data, `Opt` of a one-word payload, byte slices,
and single-constructor `unboxed data` of those is GNU Thumb for
Cortex-M0, with no arena, no libc, and no semihosting. `U64` is a
true 64-bit AAPCS value (two registers or two stack slots). A slice
is `(p, n)` and is returned in `r0`/`r1`, and an `Opt` is `(tag, value)`
in `r0`/`r1`. An empty literal and an out-of-range view point at one
`.rodata` byte; an in-range empty view is `{p + off, 0}`, so a host
tests `n == 0`. `sliceFold` is a counted loop over the host buffer.
Each field of an unboxed product is a whole word, a `U64` field is at
an even word, and padding is zero. A product of one one-word field is
passed and returned in `r0`, as AAPCS does for a composite of 4 bytes
or less. A larger product is returned through a hidden AAPCS result
pointer, and arguments past `r0`–`r3` go on the stack. A book that
stays in the Nat fragment is unchanged: the boxed Peano arena,
`muro_suc`, and the existing QEMU tests remain. A mixed
protocol-and-Nat run, `bytesCat`, a string, a stream, an unapplied
lambda, and a tensor stay refused (`asm:scope`, `c:string`,
`c:lambda`, `c:machine`, `c:mayfail`).

The first acceptance books are the WebSocket UTF-8 DFA and frame
header parser from murolang/muro-http (`utf8Step`, `utf8Feed`,
`utf8Check`, `utf8Split`, `parseHead`, `kindOf`). High-throughput
server use stays on `--backend c` and `--backend rust`.

### Tests

- `test/muro_emit_asm_test.exs`: the existing Nat cases still pass;
  new cases emit the vendored muro-http books and a words-and-structs
  fixture, assemble with `arm-none-eabi-as -mcpu=cortex-m0 -mthumb`
  without assembler warnings, link with the no-libc script, and run
  under `qemu-system-arm -M microbit` against `Muro.IR.Eval`, including
  7-bit, 16-bit, and 64-bit frame lengths, a length above 2^32, a
  frame past 1020 bytes, 64-bit shifts by 0, 1, 31, 32, 33, 63, 64,
  and 100, and `U64` comparisons at 2^63. The harness lays out structs
  by its own reading of AAPCS (padding words, even-word `U64`), and
  checks a one-word product in `r0`, a two-field `U8` product, a mixed
  `U8`/`U64` product, a `U8`/`U64`/`U8` product passed by value, `Opt`
  and slice results end to end, and the `c:string` and `c:mayfail`
  refusals. The protocol image has no arena and no undefined symbols.
- `test/fixtures/emit-examples.digest`: the examples that now sit in
  the protocol fragment, and the Go image header carrying 0.25.7.
- `test/fixtures/native-main/fnv_slice/fnv_slice.s`: the protocol
  image of that example, now in the native-identity goldens.

### Package

- `muro_visor` depends on `{:muro, "~> 0.25.7"}`.
- Version 0.25.7.

## 0.25.6

`muro emit --backend lean` writes `<stem>.lean`: one Lean 4 file that
needs Lean 4 core only, with no Mathlib. A `data` type is an
`inductive` (its `Type` parameters stay, a value index and an erased
field are dropped), deriving `Repr`, `BEq`, `DecidableEq`, and
`Inhabited` where Lean can. A run is a total `def` from the closure
image of `Muro.IR`; types and runs that refer to each other are one
`mutual` block. Words are `UInt8`, `UInt32`, `UInt64`, and `Int64` with
`Muro.Word`'s wrapping, checked, shift, and division rules; `Bytes` and
`Slice` are `ByteArray`. Each closed `evidence` equation the test
backends collect is a `theorem … := rfl`, which the Lean kernel checks
when the file is elaborated. The file has no `sorry`, `partial`, or
`unsafe`. `--namespace NAME` sets the namespace; absent, it is the stem
in UpperCamel. A session, choreography, keyed family, stream, or
polymorphic run (`lean: opaque in f`) is refused. A refusal of a
choreography, a keyed family, or a temporal declaration names that
kind. A run whose name is a constructor, a Lean core name, or a
runtime helper is claimed (`leaf_2`, `Repr_2`, `muroBLen_2`).
`Muro.emit_lean/2` is the library call.

### Package

- `muro_visor` depends on `{:muro, "~> 0.25.6"}`.
- Version 0.25.6.

## 0.25.5

The Rust emitter reads a `Slice` or a `String` through a borrowed view
when the use is a length, an index, an equality, or a narrowing under
one of those. A binder is read in place and a byte or string literal
is compared as `b"..."` or `"..."`, so those reads no longer take a
share of a buffer or allocate a `muro__slice` for the literal.
`muro__slice_eq` and `muro__slice_get` take `&[u8]`; `muro__str_eq`
and `muro__str_len` take `&str`. `muro__bytes_sub`,
`muro__bytes_until`, and `muro__bytes_after` narrow a borrowed view.

A `sliceFold` step borrows its `Slice` captures and the rest of the
input, so the loop no longer clones them on every octet. The
accumulator stays by value. A step a stream also names keeps
by-value parameters.

A run that only reads a `Slice` or `String` parameter keeps its
by-value signature and lends the parameter to a private `muro__ref_`
function that takes it by reference. Calls within the book call that
function. A call from a host that takes the value by value is
unchanged.

### Tests

- `test/muro_emit_rust_borrow_test.exs`: borrowed reads, literal
  comparisons, fold steps, and lending keep the same results; a
  shared buffer is not held after a read; those loops allocate
  nothing; the emitted text has no per-byte `.clone()` or
  `muro__slice_static` of a comparison literal; `rustc -D warnings
  -F unsafe_code` builds the book; a second emit is identical.
- The existing Rust emit tests.
- The borrow tests also cover a `match` arm that returns a parameter,
  mutually recursive runs that only read a `Slice`, a nested
  `sliceFold`, a step a stream also names, and a parameter that
  escapes through a pair.
- `manual/emit.md` describes the borrowed views, the `muro__ref_`
  helpers, and the 0.25.4 / 0.25.5 shared-runtime break.
- `test/fixtures/native-main/{bytes,fnv_slice}/*.rs`: the Rust image
  of those examples.
- `test/fixtures/emit-examples.digest`: the Rust image of the
  examples, and the Go image header carrying 0.25.5.

### Package

- `muro_visor` depends on `{:muro, "~> 0.25.5"}`.
- Version 0.25.5.


## 0.25.4

`--backend go` writes the book's `repr` codecs. Each `repr` is a
`Decode<T>(value any, table *ReprTable) (T, *ReprTable, error)` and an
`Encode<T>(value T, table *ReprTable) (any, error)` beside the runs,
from the same plan the Elixir and JavaScript codecs use. A refusal is a
`*ReprError` with the path and the reason the Elixir codec returns, and
it unwraps to `ErrRepr`. Names are interned in a `*ReprTable` that is
never changed. A book of `data` and `repr` with no `run` and no session
is now a Go file. A book with no `repr` emits the same text, and a
session payload with a `repr` is still `go: repr payload`.

## 0.25.3

`muro emit --backend family-json` judges a family's temporal formulas
on one search, as `muro check` does: the family is checked once and
`Muro.Family.Graph.prepare/2` runs once for every formula that needs
the graph, instead of once per formula. The checked emit writes the
verdicts and counts the book's own check printed
(`Muro.Check.family_verdicts/0`), so it builds no graph after that
check. `Muro.Emit.FamilyOutline.json/2` shares the search the same
way for a book that was not checked, and drops each family's search
before the next family. `muro check` builds a keyed family's graph
once for its formulas and its `for every key` obligation together,
where it used to build it twice, and holds one family graph at a time.
The verdicts, the counts, and the counterexample text are unchanged.

`--no-judge`, with `--backend family-json` or `--backend mermaid`,
checks the book without searching any family graph. A temporal formula
over a family is walked, so an unknown atom or a `forall` that is not
over `key` is still refused, and it is not decided; a `for every key`
step's obligation is not searched. family-json writes each `temporals`
entry with `"result": "not judged"` and null `detail`, `states`, and
`transitions`, and every other field as the judged emit does. mermaid
prints the same diagrams. Other backends refuse the flag. In Elixir
the option is `judge: false` on `Muro.emit_family_json/2`,
`Muro.emit_mermaid/2`, `Muro.Emit.FamilyOutline.json/2`, and
`Muro.Check.check_sig/2`.

A family search no longer keeps the labelled successor table or a map
of breadth-first parents. It keeps the parent number of each state and
the states by number. A parent step and a counterexample's edges are
rebuilt from `Muro.Family.Graph.edges/2` when a formula fails, and a
lasso builds rows only for the states of its region.
`Muro.Family.Graph.edge_table/1` and `Muro.Family.Graph.path/2` read
the table and the breadth-first path of a search.

### Tests

- `test/muro_family_shared_search_test.exs`: one search per family for
  the formulas and the obligation, in `muro check`, in
  `FamilyOutline.json/1`, and in the checked emit, with the counts
  `muro check` prints; reused verdicts give the same text with no
  search, and partly known verdicts search once; a failing formula, an
  unknown atom, and a family that does not check; `judge: false` and
  `--no-judge` for family-json and mermaid, the refusal on every other
  backend, and the help text; the compact search's parent numbers, its
  paths, and its safety and liveness counterexamples agree with the
  parent map and the stored table they replace.
- The family tests that read `search.edges` read
  `Muro.Family.Graph.edge_table/1`, and the revert test reads
  `Muro.Family.Graph.path/2`.
- `test/fixtures/emit-examples.digest`: the Go image header carrying 0.25.3.

### Package

- `muro_visor` depends on `{:muro, "~> 0.25.3"}`.
- Version 0.25.3.

## 0.25.2

The checker looks up a definition, a data type, or a constructor in a
map built once for the book, instead of scanning the book on every
unfold. The first declaration in book order is the one that is found,
as before. A closed byte fold of 32 octets or more is remembered for
the rest of that check, under the exact fuel, unfold mode, fold, and
slice that produced it, so a second lemma that reduces the same fold
does not walk the slice again. An out-of-fuel result is stored under
the fuel that ran out, and is never returned for another fuel. The
table is dropped when the check returns, raises, or exits. Reduction,
conversion, and fuel accounting are unchanged.

On the muro-http 0.2.0 books (`mix muro.check --fuel 5000000`), the
thirteen-book sequence goes from 152.1 s to 21.1 s. Two paired rounds
of the heavier books: `http/request` 3.22 s to 1.53 s, `http/conn`
7.45 s to 2.68 s, `http/step` 126.2 s to 6.93 s, `http2/hpack` 2.18 s
to 2.28 s (unchanged within noise).

### Tests

- `test/muro_check_index_memo_test.exs`: `lookup_def`, `lookup_data`,
  and `lookup_ctor` agree with a linear scan on shadowed names, a
  changed book rebuilds the index, and a `repr` is not a term; a
  memoized fold agrees with an unmemoized one at high and low fuel, in
  both orders, and `:run` versus `:all` stay distinct; the memo table
  is gone after a normal return and after a thrown exit.
- `test/fixtures/emit-examples.digest`: the Go image header carrying 0.25.2.

### Package

- `muro_visor` depends on `{:muro, "~> 0.25.2"}`.
- Version 0.25.2.

## 0.25.1

The family and meeting model checkers do the same search, and they return the same verdicts, state counts, transition counts, and counterexample traces. They spend less time hashing and walking large state tables.

**Family graph.** Each reachable family state is numbered when it is first found. The successor table stores those numbers, and every edge keeps a pointer to the first copy of its destination instead of a freshly built phase tuple. Meeting facts that depend only on a configuration (the meeting steps, whether the task is dead, whether the server is terminal or done) are computed once. Instances are indexed by key and by key-and-kind, so a hold or an open guard does not scan the whole script. `always P` is the backward reach of the states where `P` fails, on that integer table: a state is expanded once, not once per path.

**Liveness.** `Muro.Temporal.prune/2` and `prune_dests/2` number the region and run the same zero-degree queue on an integer adjacency table with reverse edges (`Muro.Temporal.Ints`). `worklist/3` and `lasso_in/3` reuse a successor table the caller already built. The set that remains is the same greatest fixed point.

**Meetings.** `Muro.Async` and `Muro.Meet` record states, transitions, and the counterexample path by prepending, and reverse once when the graph or the message is published.

On `examples/keyed-slots.muro` (171,649 states, 729,184 transitions), best of five runs on the same machine: `prepare` 1,487 ms to 1,230 ms, `no-overtake` 135 ms to 105 ms, `no-starve` 159 ms to 68 ms. On `examples/keyed-release.muro` (8,906 states, 26,423 transitions): `prepare` 65 ms to 41 ms, and each of the three `leads_to` checks 3.7 ms to 2.1–2.2 ms.

### Tests

- `test/muro_temporal_prune_test.exs`: `Ints.prune` and `worklist/2` agree with the rescanning worklist.
- `test/muro_family_graph_test.exs`: nested `always` agrees with reachability of a failing state; `keyed-commands` and `keyed-slots` keep their verdicts and counts.
- A narrowed `leads_to` whose premise nests `always` walks the unmarked graph, not the narrowed integer table. The `always_bad` memo is cleared when the check returns.

### Package

- `muro_visor` depends on `{:muro, "~> 0.25.1"}`.
- Version 0.25.1.

## 0.25.0

**Breaking:** In `--backend rust`, a data type whose constructors are all nullary is a plain `Copy` enum. It was previously an `Arc` wrapper. Pattern matches, `Clone` calls, and type layouts in existing emitted Rust need to be regenerated. The Elixir, C, Zig, JavaScript, Go, and other backends are unchanged.

A binder the run reads at most once on every path is moved rather than cloned, so a unique `Arc` stays unique. `muro__bytes_cat` grows that accumulator in place when the buffer is uniquely held at offset 0, otherwise it copies. Huffman decode scales linearly with the input.

`--backend rust --runtime-module PATH` writes the book as `use PATH::*;` in place of its own copy of the runtime. Books written with the same PATH share `muro__slice`, `muro__Nat`, `muro__Erased`, `muro__Pair`, `muro__Stream`, and `muro__str`. `--emit-runtime` also writes that module beside the book, named after the last segment of PATH. Without `--runtime-module`, the file is self-contained. `muro emit` and `mix muro.emit` take `--fuel N`, the same fuel the checker uses. A manifest `kind: :rust` entry may set `runtime:`, and `kind: :rust_runtime` / `backend = "rust-runtime"` writes the shared module.

### Tests

- `test/muro_emit_rust_shared_runtime_test.exs`: a nullary enum is `Copy`; `muro__bytes_cat` does not mutate a shared slice; books emitted with one runtime module share `muro__slice`.
- `test/muro_emit_rust_test.exs`, `test/muro_std_ord_test.exs`, and `test/fixtures/native-main`: the Rust image of a moved binder and of a nullary enum.
- `test/fixtures/emit-examples.digest`: the Rust image of the examples, and the Go image header carries 0.25.0.

### Manual

- Emit: nullary data in `--backend rust` is a `Copy` enum, `muro__bytes_cat` may grow in place, and `--runtime-module`, `--emit-runtime`, and `--fuel` are documented. The shared runtime buffer includes `Grown(Arc<Vec<u8>>)`.
- Committed modules and the executable: `kind: :rust_runtime` / `backend = "rust-runtime"`, and `runtime:` on `kind: :rust`. The shared runtime module's types, helpers, and fields are `pub`, so a path such as `other_crate::muro_rt` is visible across crates.
- For agents: the emit skill and the agent index name `--fuel`, `--runtime-module`, and `--emit-runtime`, and the committed-modules kinds include `:rust_runtime` and `runtime:` on `:rust`. `AGENTS.md` names those flags, `runtime:` / `emit_runtime:` / `fuel:` on `Muro.emit_rust/2`, Copy nullary enums, and `:rust_runtime`. Emit documents binder-move of a single-use `Bytes` binding and that shared-runtime items are `pub`. The last segment of a runtime path is not `crate`, `self`, `super`, or `Self`.

### Package

- `muro_visor` depends on `{:muro, "~> 0.25.0"}`.
- Version 0.25.0.

## 0.24.10

The Elixir emitter writes less work per word operation and per byte. The emitted module computes the same values; a run that raised still raises the same exception.

**Masks.** An unsigned word operation masks its operand to the width (`Bitwise.band(x, 2^64 - 1)` for U64). On a 64-bit BEAM `2^64 - 1` is not a small integer, so every such mask was a bignum operation. `Muro.Emit` now keeps a range for each term it emits: a literal, an `of` or `cast` of a numeral, the length of a slice, the payload of `sliceGet` or `arrayGet` (0 to 255), a sum, difference, or product whose bounds stay inside the width, a join of the arms of a match, the result of a fold, and the result of another run. The mask is dropped where the range is inside `[0, 2^w - 1]`. A parameter has no range, because the host can pass any integer, a negative one included, so its mask stays. A sum or product that can pass the width, a difference that can go below zero, `noti`, and a shift keep their wrap-around: shifts still go through `Muro.Word`, so an amount at or past the width is 0. A U64 mask that stays is `muro_u64/1`, an inlined helper that returns a small non-negative integer as it is and applies the same `Bitwise.band` to anything else.

**Inlining.** A small run that another run calls, whose body is at most 240 characters and that is in no call cycle, is listed in `@compile {:inline, ...}`, so the word helpers (`same/2`, `isNil/1`) are seen through at each call site. A run that nobody calls is left alone.

**Byte folds.** A fold whose step is three λs, or a run applied to variables and literals, is emitted as `muro_fold_N/2+`, a module function that matches `<<b, rest::binary>>` and calls itself. It allocates no closure per byte. The variables the step reads are passed as arguments. A term that is not a binary raises `CaseClauseError` with that term, as the closure did. Any other step stays the closure, and the string scans, hot-byte skips, and class scans of `Muro.Emit.FoldFast` are unchanged.

**Patterns.** A hot-byte skip compiled its `:binary.compile_pattern` on every call. It reads `muro_hot_pat_N/0` now, which compiles the pattern once into `:persistent_term`, as `muro_cls_pat_N/0` does for a class scan. `Muro.Emit.Helpers.class_span?/1` reserves `muro_hot_pat_N` and `muro_fold_N`, so a run of that spelling takes the `_2` form.

Emitted from the `muro-http` 0.2.0 books (`mix muro.emit`, formatted):

| Book | `2^64 - 1` masks | `compile_pattern` on a call path | closure-per-byte folds | lines |
| --- | ---: | ---: | ---: | ---: |
| `step` | 794 → 5 | 2 → 0 | 13 → 0 | 6897 → 5958 |
| `h2` | 146 → 1 | 0 → 0 | 1 → 0 | 1486 → 1430 |
| `hpack` | 2435 → 1 | 0 → 0 | 5 → 0 | 8737 → 7431 |
| `h2sem` | 112 → 2 | 0 → 0 | 4 → 0 | 1459 → 1458 |
| `conn` | 500 → 5 | 2 → 0 | 12 → 0 | 4809 → 4592 |
| `request` | 392 → 5 | 2 → 0 | 12 → 0 | 4150 → 3910 |

Running each closed equation of the same books 2000 times (best of 5): `h2` 3.32× faster, `h2sem` 3.49×, `hpack` 2.64×, `request` 1.77×, `conn` 1.76×. The old and new modules were also called with the same random arguments, including `2^59`, `2^64 - 1`, `2^64`, and negative integers: 487,200 calls over every exported function of the six modules returned the same value or raised the same exception, with no difference.

### Tests

- `test/muro_emit_elixir_perf_test.exs`: a literal, a `sliceGet` payload, a slice length, and an in-range sum are emitted with no mask; a parameter, `0 - 1`, `2^64 - 1 + 1`, a product past the width, `noti`, and shifts of 63, 64, and 200 keep their wrap-around, and agree with `Muro.Word` on a grid of edge values including negatives and `2^64`; a fold is a `muro_fold_N` helper with no `recur`, passes a free variable through, and raises `CaseClauseError` with the offending term for an integer, atom, list, tuple, float, or non-byte-aligned bitstring; a hot scan reads `muro_hot_pat_0/0` and the module has one `:binary.compile_pattern`; the helper names are reserved and a run called `muro_fold_0` is emitted as `muro_fold_0_2`; a small run is inlined and a recursive one is not.
- `test/fixtures/emit-examples.digest`: the Elixir images that carry the new masks, helpers, and folds, and the Go image header carrying 0.24.10.
- `test/fixtures/native-main/{bytes,fnv_slice}/*.ex.golden`: the same Elixir image of those two examples.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.10"}`.
- Version 0.24.10.

## 0.24.9

On the `closures: true` path, a value is applied along its type as well as its layout. A function layout has no slot for an erased Π, so a binder whose type is `Π (- A : Type) → Nat → Nat` has layout `{:fn, :nat, :nat}`, and one whose type is `Π (- _ : Nat) → Nat` has layout `:nat`. `apply_value` used to turn every spine argument into an `Appv`, so applying such a binder to its erased argument failed at run time (`{:type, :fn, {:nat, 0}}`) or elaborated the erased argument (`c:unsupported` for `F32` or `Nat`). A live binder now keeps the type it was bound at. `apply_value/6` walks that type with the arguments: an argument at an erased Π is dropped and never elaborated, the rest of the type sees that binder as the argument, and any other argument is an `Appv` at a function or opaque layout. A definition applied to more arguments than its Πs passes the rest of its type the same way, so a polymorphic result instantiated at an erased-Π type drops its erased argument too. With no Π in view the layout alone decides, as before. The default image is unchanged.

`Muro.IR.Closures` mirrors this: a live context entry carries its type (`CTy`), `piView` reads the head Π under the arguments taken so far, and `applyValueC` drops an argument at an erased Π (`applyValueC-erased-step`, `applyValueC-erased-rec`). `Muro.IR.Soundness.Closures` lifts the erased-Π exclusion: its types now include erased Πs (`tEra`), its terms an erased λ (`lELam`) and an erased application of any term of erased-Π type (`lEApp`), and `toIR-closures-open`, `toIR-closures`, `toIR-closures-nat`, and `toIR-closures-lay` hold for binders and values whose types start with, end with, or interleave erased Πs. `applyValueC-erased-irr` and `elabC-var-erased-irr` say the erased argument, its context, and the domain do not change the image. The closed examples are `ex-lead` (a binder of type `Π (- A : Type) → Nat → Nat` applied to `F32` and 2; `ex-lead-erased-irr` gives the same image for any other erased argument), `ex-only` (a binder whose type has only an erased Π, applied with no `Appv`), `ex-mid` (live, erased, and live Πs), `ex-higher` (a higher-order function whose parameter has an erased-Π type), and `ex-poly` (a polymorphic identity instantiated at an erased-Π type).

### Tests

- `agda/Muro/IR/Closures.agda` and `agda/Muro/IR/Soundness/Closures.agda` check under `--safe`. The modules have no postulate and no hole.
- `test/muro_ir_test.exs`: under `closures: true`, a binder whose type starts with an erased Π, has only erased Πs, has two erased Πs, or interleaves live and erased Πs is applied with one `Appv` per live argument and evaluates; the erased arguments `F32` and `Nat` are not elaborated. A higher-order function with an erased-Π parameter, a polymorphic identity instantiated at an erased-Π type, a definition applied past its Πs, and a definition parameter of erased-Π type evaluate. The default image of the same book is still `c:lambda`.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.24.9.

### Manual

- Proofs: `toIR-closures` covers erased Πs in a binder's type. The erased-argument facts list `applyC-erased-irr`, `elabC-erased-irr`, `elabC-erased-spine-irr`, `lam-erased-irr`, `layC-erased-irr`, `applyValueC-erased-step`, `applyValueC-erased-rec`, `applyValueC-erased-irr`, `elabC-var-erased-irr`, `lDrop-sev-irr`, and `lDrop-elab-irr`.
- Limits: the erased-Π exclusion is gone. A type variable instantiated at an erased Π is checked by example.
- README: the logo loads from its absolute GitHub URL, so it renders on the Hex package page as well. The headline is "Formally verified code. Zero runtime overhead."

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.9"}`.
- Version 0.24.9.

## 0.24.8

`agda/Muro/IR/Session.agda` models the session machines of `Muro.IR.Session` on the finite fragment (end, send, recv, choose, branch), under `--safe`. The modules are `Muro.IR.Session.Machine`, `Muro.IR.Session.Choreo`, and `Muro.IR.Session.Examples`, and `Muro.agda` imports them.

A state takes the next id, then its continuation is lowered, the left arm before the right one, as `machine/2` allocates them. `img-machine` says the table is the image of the protocol it lowers. `session-sound` and `session-complete` say the machine of a session runs exactly the legal prefixes `Leg` of `Muro.Prefix` of its protocol: no move is dropped, reordered, or added. `proto-sound` and `proto-complete` say it for a `Proto` of the fragment.

`local g r` is the participant `choreography/3` builds for role `r`: a send to a peer and a receive from a peer for each message of `r`, a split to `all` for its own choice and from the chooser for every other choice, nested to the right with the labels of the arms. `restrict-agrees` says that restricting the participant to any peer `s` other than `r` is `projectBin g r s` of `Muro.Choreo`, and that one is refused exactly when the other is. `machine-restrict` reads the same restriction off the machine's table, and `machine-project` reads it as `project g r s`. `choreo-run` says that every legal prefix `GLeg es g` of `Muro.ChoreoPrefix` is a labelled run of every role's machine on that role's view of `es`: a send or a receive names its peer, label, and payload type, and an arm is taken by its label through the nested splits. The closed examples are a two-party session, the release `plan` on its three roles, two-phase commit on the abort path, a three-arm choice, and a choreography that does not project.

The step and label text, recursion, jumps to templates and duals, dependent and indexed payloads, data cases, the payload hook, node-key sharing, and `Muro.IR.Session.Check` stay outside the theorem. The Elixir lowering is unchanged.

### Proofs

- `agda/Muro/IR/Session.agda`, `agda/Muro/IR/Session/Machine.agda`, `agda/Muro/IR/Session/Choreo.agda`, and `agda/Muro/IR/Session/Examples.agda` check under `--safe`. The modules have no postulate, no hole, and no `TERMINATING` pragma. `make agda` checks `agda/Muro/IR/Session.agda`.

### Manual

- How we know the checker is right: the session IR model and its row in the trusted computing base.
- Limits: what the session IR model proves and what it does not.
- For agents: `agda/Muro/IR/Session.agda`.

### Tests

- `test/fixtures/emit-examples.digest`: the version header.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.8"}`.
- Version 0.24.8.

## 0.24.7

`--backend rust` writes each role of a `choreography` as a typed state machine, in `pub mod muro__choreographies` beside `muro__sessions`.

A role follows the whole choreography with every peer, in the written order. A message from `a` to `b` is a `send` of `a` and a `recv` of `b`. A choice by `p` is a `choose` of `p` and a `branch` of every other role, and more than two arms are one state with one method for each arm. Each resting position is its own `#[must_use]` type that is `Send`, `Sync`, `'static`, and not `Clone`. A step takes `self` and returns the next state, or `Result` with `Refused` and the unchanged state when the payload misses a bound or a length. The chooser has one method for each arm and `choose(arm)`, which returns an enum of the next states. The other roles take the arm in `branch(arm)`. A send or a receive names its peer and label in `PEER` and `LABEL`. For choreography `shop` the names are `ShopRole`, `ShopChoice1`, `ShopBuyer`, `ShopBuyerSend1`, `ShopBuyerChoose1Next`, and `ShopBuyerDone`. `pub mod shop` re-exports them short (`shop::buyer::Send1`). The module has no `unsafe`, and `rustc -D warnings -F unsafe_code` accepts the file. A choreography whose payload the module cannot name is omitted with a comment. A book with no choreography writes the text it wrote.

`Muro.IR.Session` lowers a choreography participant. `choreographies/2` and `choreography/3` check a declaration with `Muro.Choreo.check_decl/2` and project each role onto every peer at once. A state carries `peer` and `labels`, which are `nil` on the state of a plain session. `Muro.IR.Session.Check.check_choreography/1` checks the participants, and `check_machine/1` checks the peer and labels of a state. A plain session lowers as it did.

### Tests

- `test/muro_emit_rust_choreo_test.exs`: the source of the module; `examples/two-phase-commit.muro` on three threads over channels, on the commit and the abort path; a three-role book with a `Maybe`, a pair, a record, and a three-way choice driven in lockstep; a bounded payload refused with the state handed back; keyword role and arm names; every choreography example as a library under `rustc -D warnings -F unsafe_code`; a binary host that uses none of the module; and the programs `rustc` rejects (a step out of order `E0599`, a state used twice `E0382`, `clone` `E0599`, a skipped arm `E0004`, a state built from outside `E0451`, a dropped state, a wrong payload `E0308`).
- `test/muro_ir_session_choreo_test.exs`: the participants of two-phase commit and a three-arm choice, a role that never speaks, each participant seen from one peer equal to `Muro.Choreo.project`, the refusals of `check_choreography/1` and of the peer and labels of a state, and a plain session with no peer.
- `test/fixtures/emit-examples.digest`: the Rust image of each choreography example and the version header.

### Manual

- Emit, Choreography, and Examples: the choreography machines of the Rust backend.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.7"}`.
- Version 0.24.7.

## 0.24.6

`Muro.IR.Closures` is the `closures: true` image of a λ: a live λ is `Lam`, a value application is `Appv`, and a live Π is a function layout. `Muro.IR.Soundness.Closures` proves `toIR-closures` for that fragment under `--safe`: if elaboration succeeds and source evaluation returns a value at fuel `f`, the closure evaluator returns a related value at the same fuel. `toIR-closures-nat` reads off the numeral. `toIR-closures-lay` says the elaborated layout is the layout of the type. An erased λ drops its argument and its domain (`elabC-erased-irr`, `lam-erased-irr`, `lDrop-sev-irr`, `lDrop-elab-irr`, `layC-erased-irr`). The closed examples are a let of a λ applied once (`ex-apply`, the image returns 2 at fuel 1), a higher-order compose through a variable whose first argument ignores an erased parameter (`ex-compose`, the image returns 5 at fuel 5; any other erased domain and argument give the same image), a refused machine term used only as that erased argument (`ex-f32-refused`), and a λ that captures a live value (`ex-capture`). A binder or a function value whose type starts with an erased Π is outside the theorem.

The default image, `toIR-preserves`, and `toIR-runs` are unchanged.

### Tests

- `agda/Muro/IR/Closures.agda` and `agda/Muro/IR/Soundness/Closures.agda` check under `--safe`. The modules have no postulate and no hole.
- `test/muro_ir_test.exs`: `closures: true` elaborates `apply` to a `Let` of a `Lam` with one `Appv` and evaluates it to 2, and evaluates `compose` to 5.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.24.6.

### Manual

- Proofs: `toIR-closures` and the erased-argument facts are in the proved list and the trusted computing base. A function value whose type starts with an erased Π remains outside.
- Limits: the `Muro.IR.Soundness` bullet names the closure theorem and that exclusion.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.6"}`.
- Version 0.24.6.

## 0.24.5

The session backends read one checked session IR, `Muro.IR.Session`. `Muro.IR.Session.lower/3` takes the labelled image of the `fsm` backend and checks it with `Muro.IR.Session.Check.check/1`: every end and dual template has distinct string parameters, every node is a labelled form with a string step, every recursion variable is bound by an enclosing `rec`, every jump names an end or a dual of the IR, and every case has arms with distinct tags.

`Muro.IR.Session.machine/2` lowers one end to a state machine and checks it with `Muro.IR.Session.Check.check_machine/1`. A state has an id, a label, a kind, a direction, a step, a payload type, a binder, a bound, and its transitions: a state with jumps, the end, a stuck recursion, or a data case. Ids are `0..n-1`, labels count per kind, the entry state and every target exist, a bound or a case reads a name in scope on every path that reaches it (the session's parameters at entry, binders of states already taken, and the parameters a jump rebinds at its destination; a `:raw` scrutinee `{:name, n}` is checked the same way), no transition is a refusal, and every state is reachable. A jump whose argument count is not the parameter list is still a well-formed jump: the lowering follows it, and a backend may stick. A session entry that is not a map is an error, not a raise. `back_edges/1` lists the recursion back-edges. A session the machine cannot represent is refused with a reason: `:unsupported_protocol`, `:dual_jump`, `:run_case`, or `:payload`.

The Rust and Go session emitters build their states with this lowering instead of each walking the protocol tree. Rust keys a state by its node and follows a jump to any end or dual; Go keys a state by its step, follows only a jump to the end itself, and ensures each payload's match function as the state is reached. The C and JavaScript session emitters read the checked IR, and the C stepper's template table is `Muro.IR.Session.templates/1`. The emitted text and every refusal are the same.

### Tests

- `test/muro_ir_session_test.exs`: every session example lowers to a checked IR equal to the labelled image, and every end's machine checks under the Rust and Go policies or is refused with a backend reason; a ping, a recursion back-edge, a bound, a dual jump, the payload hook, a run case, and step against node keys; `Check.check_machine/1` refuses a dangling target, a missing entry state, a start that is not the entry, duplicate or out-of-order ids, a duplicate or miscounted label, an unknown name in a bound, a bound that reads a later or unreachable state's binder, a bound or binder the kind does not have, a wrong direction or kind, the wrong number of continuations, a refused transition, an unreachable state, a malformed jump, a bad case, a `:raw` `{:name, n}` scrutinee that is not in scope, and a case scrutinee checked after a jump rebinds (accepted when the jump binds the name, refused when it rebinds it away); `Check.check/1` refuses a dangling recursion variable, a jump to an unknown end or dual, a duplicate end or parameter, a step that is not a string, a case with no arm or a tag twice, an ill-formed node, an ill-formed dual template, and a non-map session; the C, JavaScript, Rust, and Go emitters' states, transitions, case branches, bounds, recursion, jumps, and refusals agree with the machine.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.24.5.

### Manual

- Proofs: the trusted computing base names `Muro.IR.Session`, `Muro.IR.Session.Check`, and the session emitters that consume them.
- State machines: the C, Rust, and JavaScript session emitters read `Muro.IR.Session.lower/3`.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.5"}`.
- Version 0.24.5.

## 0.24.4

`--backend go` emits a keyed family that has a `for every key` step, or a once step with no hold. It was refused as `go: unsupported family`. The dispatcher makes the decisions `Muro.Family.Step` makes. Arrival after both a departure and a close is `ErrDeparted` in `Muro.Family.Step` and in Go, and `:closed` in `--backend fsm`.

Each once step has an id, the constant `<Family>Once<Step>`, and the first row follows them. `ResolveOnce(id)` resolves an open step and returns the rows that opened. `Resolved(id)` takes a step id too. A row held `until` a once step stays held, and `WaitingOn` names the step, until it resolves. A family with a held step also has `CloseKeys()`, `WaitingOnce(id)`, and a `DropKey` that returns the steps it opened. A new key after the close is `ErrClosed`. A family with no held step keeps `DropKey(key) error`. On a family marked `may revert`, `Revert` of a resolved step with no hold is `ErrHeldBy` while a row that waits for it is open or resolved, and `<Name>ErrOneWay` when it is marked `, never reverted`. `Snapshot` lists each step as a row with `Once` set, and `Released` carries `Once` for a step that opened.

A family with no once step emits no new method, constant, or field of its dispatcher type. The shared engine adds `ErrClosed` and the `Once`, `Closed`, and `Keys` fields.

### Tests

- `test/muro_emit_go_live_test.exs`: scripted and seeded traces of an unheld step, a held step, two held steps, and the mixed rollout run through `go vet`, `gofmt`, and `go test -race`, and every outcome, release, snapshot, and wait agrees with `Muro.Family.Step`.
- `test/muro_emit_go_family_once_test.exs`: the emitted surface of each shape, the names it claims, deterministic bytes, and the same traces through `Muro.Family.Step` and the `--backend fsm` dispatcher.
- `test/muro_family_once_test.exs`: `Muro.emit_go("examples/keyed-publish.muro")` writes the once-step methods.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.24.4.

### Manual

- Go, Emit, Temporal, and For agents: a Go dispatcher has both kinds of once step.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.4"}`.
- Version 0.24.4.

## 0.24.3

A family's once step may have no hold: `released once`, with an optional `doc "…"`. It is one step for the family, open from the start, and it does not wait for `close_keys/1`. A per-key rule names it as it names a `for every key` step, `worker held until registry resolved, front resolved, released resolved`, and that wait is met once `released` has resolved. `opened released` and `resolved released` name it in a formula. `mix muro.check` prints `released: once, open from the start`, and the step owes no obligation. On the family graph it is one slot, not one instance per key. On a family marked `may revert` a resolved one reverts to open, and the revert is refused while an instance of any key that waits for it is open or resolved. `released once, never reverted` keeps it resolved.

The emitted dispatcher starts the step `:open` (`{:released, nil, :open}` in `once`). A row held until it stays held, and `waiting_on` names `released`, until `resolved/2` of the step's id. A family whose only once steps have no hold has no `close_keys/1`, and the step does not freeze `drop_key/2`. With `may revert`, `revert/2` of the resolved step is `{:error, {:held_by, ids}}` while a waiting row of any key is open or resolved, and `{:error, {:one_way, id}}` when it is marked `never reverted`. A dispatcher with no such step is the text it was.

The family JSON outline gives the rule `"hold": "once"`, `"node": "once"`, and `"until": []`. Mermaid draws it as a stadium node with an edge to each rule that waits for it.

A family whose once steps all have no hold does not attach a key set on the graph: there are no `closed` or `members` slots, and `member k` is the no-once reading.

### Tests

- `test/muro_family_unheld_once_test.exs`: the book checks and `forall (k : key). always ((opened k worker) implies (resolved released))` holds; with `revert: :free` the same formula fails at `released reverts`; the step is one slot on the graph; a family whose only once step has no hold has no close or drop step, no closed or members slots, and `member k` matches the no-once reading; the JSON outline and Mermaid; `trace_run/3`; the dispatcher agrees with `Muro.Family.Step` on hold, `waiting_on`, resolve, and the revert guard; `never reverted`; a dispatcher with no `may revert` and no `until` compiles without warnings; and the refusals (no `may revert` for the trailer, a `while` or a held once step that names it, duplicate names, a constructor name, a missing comma before `held`).
- `test/muro_family_test.exs`, `test/muro_family_more_test.exs`: the rule list in the parse error names `<name> once`.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.24.3.

### Manual

- Temporal, State machines, Grammar, Emit, Go, Limits, and For agents: a once step with no hold.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.3"}`.
- Version 0.24.3.

## 0.24.2

`Muro.IR.Soundness` preserves values for constructor fields, a data match whose motive is `var zero`, and a `run` that calls a `run` in that fragment.

The pure fragment is unchanged. It is zero, successor, unit, pairs and `letp`, variables, a let at `Nat`, a word operation the step function runs, a `Nat` or `Unit` match whose motive is `var zero`, and a constructor with no fields. `toIR-preserves` is that statement.

`toIR-runs` covers a constructor applied to live fields and erased fields, a `match` on declared data whose motive is `var zero` and whose arms are the towers the elaborator builds, and a `run` applied to live arguments and erased arguments whose body is again in the fragment. An erased field is omitted from the value and is bound by `Let x erasedL affineG Ze`. `dropTo` drops leading parameters before the field telescope. The callee body's elaboration is a hypothesis, and the fuel of the IR evaluator bounds the call depth. A call derivation has depth at least one. `finishDef-not-run` and `elab-def-not-run` say a `spec` or `evidence` definition does not elaborate to `Call`. `ctor-erased-irr` and `call-erased-irr` say an erased field or an erased argument does not change the elaborated term.

The closed examples are `opt-pres` (an `Opt` with an erased field), `w-pres` (indexed data whose first field is erased), and `use-pres` (`use` calls `id` and drops an erased argument; the evaluator fuel is 2).

A motive other than `var zero`, closures, streams, `uncons`, `Abort`, loops, `bfold`, the passes `Share`, `Loop`, `ANF`, and `Rep`, session IR, and every backend stay outside the theorem. The Trusted Computing Base table on the proofs page names each stage.

### Tests

- `agda/Muro/IR/Soundness.agda`, `agda/Muro/IR/Soundness/Run.agda`, `agda/Muro/IR/Soundness/Match.agda`, and `agda/Muro/IR/Soundness/Preserve.agda` check under `--safe`. The modules have no postulate and no hole.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.24.2.

### Manual

- Proofs: the fragment, the theorems, and the Trusted Computing Base row for `elaborate` and `elabRuns`. The row keeps default `elixir` and `--node` among the AST emitters, and `rust_session` from 0.24.1.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.2"}`.
- Version 0.24.2.

## 0.24.1

`--backend rust` writes each session end beside the runs, in `pub mod muro__sessions`. Each resting position is its own type. A step consumes `self` and returns the next state, so a state that was already stepped cannot be stepped again. States are not `Clone`. A step the protocol may refuse returns `Result<Next, Refused<Self>>`; the refusal hands the unchanged state back. A finished session is closed with `finish()`. Every state is `Send`, `Sync`, and `'static`, and is marked `#[must_use]`. A host that keeps the end in a field stores the session enum and matches on it to take the next step. The module has no `unsafe` and no `Rc`, and `rustc -F unsafe_code -D warnings` accepts the file. A session the state machine cannot represent, or whose payload the module cannot name, is omitted with a comment, and the runs of the book are emitted either way. A book that marks a party `may fail` is still refused with `c:mayfail`. The host keeps the transport.

### Tests

- `test/muro_emit_rust_sessions_test.exs`: a session book writes `pub mod muro__sessions` with no `unsafe` and no `Rc`; a book with no session writes no module; a session the image cannot represent is omitted and named. A host drives every protocol form (send, recv, choice, offer, bit route, recursion, bounds, vectors, records, lists) under `-D warnings -F unsafe_code`, including a live session moved to another thread. `examples/recursive.muro` echoes over channels between two threads, and `examples/session-calls.muro` steps a named continuation with a parameter and its dual. Every session example compiles under those rustc flags. Dropping a next state is a compile error (`#[must_use]`); using a state already consumed is `E0382`; a step the protocol does not take at this position is `E0599`; cloning a session state is `E0599` (states are not `Clone`).
- `test/fixtures/native-main/ping/ping.rs`: the session module beside the runs.
- `test/fixtures/emit-examples.digest`: the new Rust images, and the Go image header carries 0.24.1.

### Manual

- Sessions: `pub mod muro__sessions`, consuming steps, `Result`, `Send + Sync + 'static`.
- Emit (Rust): each session as a typed step the host drives.
- Examples, Language, For agents, and Proofs: Rust no longer omits ordinary sessions or choreography `seen` ends; `conform` is still omitted from the run emitters; `rust_session` is in the TCB list.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.1"}`.
- Version 0.24.1.

## 0.24.0

**Breaking:** `--backend rust` holds boxed data, `Nat`, a pair, a stream, and an erased value in `Arc`, not `Rc`, so those types are `Send` and `Sync`. Regenerate every committed Rust module with `mix muro.gen`. Host code that named `::std::rc::Rc` on those types, or that called `muro__erase`, `muro__erase_opaque`, `muro__reveal`, or `muro__pair` with a type that is not `Send + Sync`, must update: the payload is `Arc`, a stream step is `Arc<dyn Fn(...) + Send + Sync>`, and those four functions require `Send + Sync`. An unboxed value may now sit in a pair, a stream, or an `Opt`; C and Zig still refuse those with `c:unboxed`. A 0.23.0 Rust image and a 0.24.0 Rust image are not a compatible pair. C and Zig are otherwise unchanged.

Rust emits `Option` of an unboxed product as `Option` of the enum, and a pair of unboxed values as `muro__pair` of those values. `--backend rust-test` prints those constructor calls instead of skipping the equation.

### Tests

- `test/muro_emit_rust_arc_send_sync_test.exs`: the image uses `Arc`, not `Rc`, and has no `unsafe`. Unboxed `Option` and pairs compile under `-F unsafe_code -D warnings`. A host program checks `Send + Sync` for data types, slices, strings, options, pairs, streams, and closures, that `W` and `Option<W>` stay `Copy` while a view type is `Clone`, that values cross `std::thread::spawn`, and that a 1,000,000-deep `Nat` drops on another thread. The `rust-test` suite of that book passes three equations with no skips.
- `test/muro_unboxed_test.exs`, `test/muro_word_match_test.exs`, `test/muro_emit_rust_test_suite_test.exs`: Rust emits a pair, a stream, and `Opt` of unboxed data; C and Zig still refuse those with `c:unboxed`. Word matches still allocate nothing. `wrapped-ok` and `pair-flag-ok` are tests, not skips.
- `test/fixtures/native-main/{ping,bytes,half_ok,fnv_slice}/*.rs`: the new Rust image.
- `test/fixtures/emit-examples.digest`: the new Rust images, and the Go image header carries 0.24.0.
- Optional Makeup and elixir_make calls go through `apply/3` after `Code.ensure_loaded?/1`, so a host that compiles `muro` without those deps is warning-free. CI runs `mix test --warnings-as-errors`, which treats warnings while loading the test files as errors.

### Manual

- Emit (Rust): `Arc`, `Send + Sync`, and unboxed `Option` and pairs.
- Rust tests: an unboxed value in a pair or an `Opt` is a constructor call, not a skip.
- Data and Machine: C and Zig still refuse those cases; neither word match builds an `Arc`.

### Package

- `muro_visor` depends on `{:muro, "~> 0.24.0"}`.
- Version 0.24.0.

## 0.23.2

Printing a temporal counterexample no longer crashes when the path closes the key set, drops a member key, or resolves a once step. `Muro.Family.Graph.step_name/4` names `{:close_keys}`, `{:drop_key, key}`, and `{:resolve_once, name}` in the same style as the other family steps, and an unknown tag prints rather than raising.

### Tests

- `test/muro_family_counterexample_test.exs`: the rollout formula in issue 357 prints `fails in rollout after ... the key set closes ...`, the control `some_resolved k first` holds, and every transition tag the family graph can emit has a dedicated step name.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.23.2.

### Package

- `muro_visor` depends on `{:muro, "~> 0.23.2"}`.
- Version 0.23.2.

## 0.23.1

The `muro` executable prints a notice on standard error when a newer release is out: the two versions, the `mise use -g github:murolang/muro@X.Y.Z` command and the release page, and how to turn the notice off. It asks the GitHub latest-release endpoint after the command finishes, and it only speaks when the release is not a draft or prerelease, its tag is a final version above the running one, and the release already lists the finished asset for this OS and CPU. A release whose binaries are still uploading is not announced. Standard output and the exit status do not change. A failure of any kind (no network, a timeout, a 403, bad JSON, an unwritable cache) prints nothing. The answer is cached for one hour under `$XDG_CACHE_HOME/muro/update-check` (`~/.cache/muro/update-check`). `MURO_NO_UPDATE_CHECK=1` and `CI` turn the check off, and `mix muro.*` tasks and host applications never run it.

### Tests

- `test/muro_update_check_test.exs`: no test reaches github.com. A stubbed fetcher and a local `127.0.0.1` listener drive a newer release with this host's asset (notice on stderr, stdout empty), a missing, partial, or still-uploading asset, the same and older versions, SemVer order, drafts, prereleases, bad tags, errors, timeouts, 403, 404, 500, redirects, bad JSON, the one-hour cache (hit, expiry at 3600 seconds, a failed check cached, a damaged cache), an unwritable cache, `MURO_NO_UPDATE_CHECK`, `CI`, and running under Mix.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.23.1.

### Manual

- The executable: an Update notice section covers what is checked, when it speaks, the one-hour cache, and `MURO_NO_UPDATE_CHECK=1`.

### Package

- `muro_visor` depends on `{:muro, "~> 0.23.1"}`.
- Version 0.23.1.

## 0.23.0

**Breaking:** `--backend rust` emits `muro__slice` and `muro__str` with no raw pointer and no `unsafe`. Regenerate every committed Rust module with `mix muro.gen`. Host code that built or read `{ p, n }` changes: build a view with `muro__slice_static`, `muro__slice_shared`, or `muro__slice_of`, and a string with `muro__str_static`, `muro__str_shared`, or `muro__str_of`; read them with `as_bytes()`, `as_str()`, and `len()`. An unboxed value with a `Slice` field is no longer `Copy`: clone it to use it twice. A 0.22.72 Rust image and a 0.23.0 Rust image are not a compatible pair. C and Zig are unchanged.

A Rust `muro__slice` is a buffer, an offset, and a length. The buffer is a `&'static [u8]` or an `Arc<[u8]>`. A literal is a static array and allocates nothing. A sub-slice, `sliceUntil`, `sliceAfter`, `sliceUncons`, and the leftover a fold step receives are views of the same buffer, never a copy. `bytesCat` allocates one `Arc<[u8]>` that is freed when its last view drops; 0.22.72 leaked that `Vec`. A Rust `muro__str` is a `&'static str` or an `Arc<str>`, so it is always well-formed UTF-8. `strLen` counts `chars()`, `strCat` allocates one `Arc<str>` that is freed on drop, and `strBytes` is a view of the string's own buffer. A combined length that would wrap `usize` still aborts. Both types are `Clone`, `Send`, and `Sync`, and implement `PartialEq`, `Eq`, `Hash`, and `Debug` by their contents. `muro__str` also implements `Display`. A string literal is a Rust string literal. The emitted Rust file has no `unsafe` anywhere, and `rustc -F unsafe_code -D warnings` accepts it. `--backend rust-test` writes `muro__str_static("…")` and `muro__slice_static(&[…])` for a literal.

### Tests

- `test/muro_emit_rust_safe_slices_test.exs`: `bytes`, `string`, `unboxed`, `fnv_slice`, and `bytes-uncons` emit Rust with no `unsafe`, raw pointer, `from_raw_parts`, `mem::forget`, or `#[repr(C)]`, and compile under `-F unsafe_code -D warnings`. A host program runs `bytesCat`, `strCat`, sub-slices (including out of range and empty), UTF-8 `strLen`, `strBytes`, `sliceGet`, `sliceUntil`, `sliceAfter`, a fold, escaped literals, equality, `Debug`, and `Display`; checks that views share their buffer, that values are `Send + Sync + Hash + Eq` and cross a thread, that a shared buffer is released when the last view drops, and that 10000 concatenations leave the live heap where it started. The `rust-test` suite of a slice and string book passes under `-F unsafe_code`. An unboxed value with a `Slice` derives `Clone` only, and one of words stays `Copy`.
- `test/muro_bytes_test.exs`, `test/muro_string_test.exs`, `test/muro_unboxed_test.exs`, `test/muro_emit_rust_test_suite_test.exs`, `test/muro_word_match_test.exs`, `test/muro_ir_share_test.exs`: the host programs use the safe constructors and accessors, and clone a view they pass more than once. The unboxed fold still allocates nothing for a static buffer, and its view still points into that buffer.
- `test/fixtures/native-main/bytes/bytes.rs` and `test/fixtures/native-main/fnv_slice/fnv_slice.rs`: the new Rust image.
- `test/fixtures/emit-examples.digest`: the new Rust images, and the Go image header carries 0.23.0.

### Manual

- Emit (Rust): the buffer, view, constructor, and drop rules of `muro__slice` and `muro__str`, and when an unboxed value is `Copy`.
- Rust tests: a string literal is `muro__str_static`, and a bytes literal is `muro__slice_static`.
- Language and Extending: the Rust string is a `str`.

### Package

- `muro_visor` depends on `{:muro, "~> 0.23.0"}`.
- Version 0.23.0.

## 0.22.72

C, Rust, and Zig emit the same bytes for the same book no matter how many BEAM schedulers the compiler runs with. A hoist that had several equal-size calls used to pick the first of them from a large map, and that map's order followed the atom table, which depends on `+S`. The hoist now breaks those ties in term order.

### Tests

- `test/muro_emit_sched_determinism_test.exs`: two compiler VMs intern 40 callee names in opposite orders, share one term that repeats each of those equal-size calls, and emit the same image.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.72.

### Manual

- Emit: a repeated call is bound once in an order that does not depend on the scheduler count.

### Package

- Version 0.22.72.


## 0.22.71

Two folds of one slice run as one walk when each result is kept and neither fold reads the other. A fold that starts from an earlier fold of that same slice is the same walk when the two steps write different fields of one struct and neither step reads a field the other writes. A nested fold of that same slice, kept beside a running field it does not read, is one walk. A fold of a different slice, a fold that stops early, and a nested fold of the remaining suffix stay separate walks.

### Tests

- `test/muro_ir_loop_fuse_test.exs`: those walks become one, and Eval agrees with the separate walks. A different slice, a step that reads the other field, a fold that stops early, a nested fold of the remaining suffix, and two in-place updates of a struct stay separate. The compiled C matches Eval.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.71.

### Manual

- Emit: two folds of one slice, disjoint field updates, and a nested fold of that same slice are one walk. A different slice, an early stop, and a nested fold of the remaining suffix stay separate.
- Proofs: the rewrite is checked by Eval and the compiled C. It is not an Agda theorem.

### Package

- Version 0.22.71.

## 0.22.70

`Muro.IR.Soundness` is a `--safe` proof that elaboration preserves values on a closed fragment, and that `spec` and `evidence` are erased from the run list.

The fragment is zero, successor, unit, pairs and `letp`, variables, a let (an application of a λ at `Nat`, erased or live), a word operation the step function runs, a `match` on `Nat` or `Unit` whose motive is `var zero` (which `motiveLay` reads as the scrutinee's layout), and a constructor with no fields. `toIR-preserves` says that when evaluation of such a term returns a value and elaboration returns an IR term, the IR evaluator returns that value. `elabRuns-skips` says a `spec` or `evidence` definition is dropped from the run list. `erased-arg-irr` says an erased argument does not change the elaborated term when the body is in the fragment.

Outside that fragment the elaborator is the same program and is not a theorem. Closures, streams, `uncons`, loops, `bfold`, the passes `Share`, `Loop`, `ANF`, and `Rep`, session IR, and every backend stay tested. The Trusted Computing Base table on the proofs page names each stage. Binder names in the Agda image are the decimal digits of the context length. On a concrete length that is the string the examples already check (`b0`, `b1`, `step0`).

### Tests

- `agda/Muro/IR/Soundness.agda` checks under `--safe`. The module has no postulate and no hole.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.70.

### Manual

- Proofs: the Trusted Computing Base table, including default `elixir` and `--node` among the AST emitters. Limits and Emit point at it.

### Package

- Version 0.22.70.

## 0.22.69

On C, a run that updates a by-value struct in place also updates it in place through a run it calls, when that run takes the struct and returns it. A fold of a short literal slice whose step is a pure function of one octet is a 256-entry table. `sliceUntil` and `sliceAfter` of a short literal, or of a slice whose length is a small constant, are a short scan. A longer slice still uses `memchr`.

### Tests

- `test/muro_emit_c_fast_test.exs`: a helper called from an in-place update is updated in place. A fold of a short literal is a table. A short `sliceUntil` or `sliceAfter` is a scan.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.69.

### Manual

- Emit: an in-place update follows a run that takes the struct and returns it. A short literal fold is a table. A short slice scan stays a scan.

### Package

- Version 0.22.69.

## 0.22.68

C, Rust, and Zig compute a repeated call that walks a slice once. `sliceUntil`, `sliceAfter`, and `sliceEq` count as that walk, and so does a call of a run that reaches one. A call only one arm makes stays in that arm. A large run is copied into its caller only when the copy lowers that walk on the worst path. A copy that makes the worst path heavier than sharing folds, streams, and `uncons` alone is not kept.

On the pinned HTTP step book, the heaviest path of `readFact` calls `methodView` 3 times and `targetView` 2 times. Before this change that path called each of them 4 times. With sharing off it calls them 10 and 5 times. `headerEnd` stays at 1 call on that path, down from 15 with sharing off. `endKnown` stays at 9, down from 18.

### Tests

- `test/muro_ir_share_test.exs`: a repeated `sliceUntil`, `sliceAfter`, or `sliceEq`, including through a callee, is one call. A scan only one arm evaluates stays in that arm. One call of a scan is not copied. A large copy is kept only when it lowers the walk.
- `test/muro_ir_http_diff_test.exs`: on `test/http_step/step.muro`, `methodCode` calls `methodView` once, `lineOk` calls `targetView` once, and `headerEndAt` leaves `headerEnd` in the unknown-end arm. The heaviest path of `readFact` is the counts above, and the C image matches.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.68.

### Manual

- Emit: a repeated slice walk is shared, including through a callee. A copy that makes the worst path heavier is not kept.

### Package

- Version 0.22.68.

## 0.22.67

The public pages open on what muro does. README.md, llms.txt, AGENTS.md, and the manual index share one paragraph, between `<!-- muro:what-is:start -->` and `<!-- muro:what-is:end -->`. The README is a tour: install, check `examples/half_ok.muro`, break `half`, emit JavaScript, and check `examples/may-fail-free.muro`. `manual/start.md` is that tour, and its version pin is 0.22.67. `manual/proofs.md` says what the Agda model proves and what it does not. `manual/manifest.yml` groups every page with `section:`. `manual/emit.md` opens with a backend table.

### Tests

- `test/muro_doc_test.exs`: the shared paragraph is the same text in README.md, llms.txt, AGENTS.md, and `manual/index.md`. Those front pages, plus the version pins in For agents, the executable, Start, machine numbers, Go, pytest, Rust tests, and C# tests, name the `mix.exs` version. `manual/start.md` does not name 0.20.17. llms.txt links every manifest slug, including proofs. Every manifest entry has `section:`.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.67.

### Manual

- README, llms.txt, AGENTS.md, For agents, Start, the manual index, Proofs, Emit, Limits, and the manifest: the tour, the shared paragraph, the version pin, and the page groups.

### Package

- Version 0.22.67.

## 0.22.66

A book data type whose name is an alias the JavaScript declaration file exports is spelled with `_k`, the same way `string` and `Nat` are. The reserved set is scanned from the `export type` lines of the run prelude, the host block, the stepper block, and the repr block, so a new alias is reserved with them. The image alias stays. The book type is the `_k` spelling.

The browser smoke test accepts `/usr/bin/chromium`, then `chromium`, `chromium-browser`, `google-chrome`, `google-chrome-stable`, and `chrome` on `PATH`, then the macOS bundles `Google Chrome.app` and `Chromium.app`. When none of those is installed, the test skips with `chromium/chrome is not installed; Node still runs the same module`. The Node run of the same module still runs.

### Tests

- `test/muro_emit_js_host_test.exs`: a book declares every host, stepper, and repr alias, plus a cross, a stepper, and a `repr`. Each book type is `*_k` and each image alias is one `export type`. Every `export type` in that file is reserved, a `_k` book type, or `Bool`. The probe returns `nil` when every candidate is missing. It returns `chromium-browser` when that is the only name on `PATH`, and a `PATH` chrome. It returns the macOS `Google Chrome.app` or `Chromium.app` path when that file is the first one present. `/usr/bin/chromium` still wins, then `chromium` on `PATH`.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.66.

### Manual

- Emit and llms.txt: every declaration alias is reserved. The JavaScript backend note says the same, and it also says the browser probe includes the macOS Chrome and Chromium bundles. For agents lists `js_host.ex`, `js_session.ex`, and `js_repr.ex`.

### Package

- Version 0.22.66.

## 0.22.65

`--backend fsm` no longer emits a private catch-all on `landed` or `stepped`. `muro_fsm_step` and `muro_fsm_down` return `{:ok, _}` or `{:error, _}`, so that clause was unused, and Elixir 1.18 and 1.20 report it under `--warnings-as-errors`. A file written by `--backend fsm`, or by a `kind: :fsm` entry, compiles with that gate. `finish` still returns the error those calls return. A send, a recv, and down are those calls. Any other step is `{:error, {:step, other}}`.

### Tests

- `test/muro_emit_fsm_test.exs`: every example that emits a state machine, including each family dispatcher, compiles with `--warnings-as-errors`.
- `test/fixtures/fsm-unmarked/keyed-publish.fsm.ex.golden`: the unused clauses are gone.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.65.

### Package

- Version 0.22.65.

## 0.22.64

The JavaScript backend emits a `move cross` and a `read cross` as host effects. The module exports `create` when the book has at least one cross. The host passes an object of those functions. `create` does not store the object: an ES module is one instance, and two callers pass two objects. The caller invokes `effects.cross_local_at_away()`. The wrapper calls `host.cross_local_at_away({ scheme, place, node })` and returns that value. `scheme` and `place` are the source names. `node` is the node the place declares, or `null` when the place is ambient. The name is the one `--node` gives that cross, so a second cross of `local` at `away` is `cross_local_at_away_2`. A run that already uses the name keeps it, and the effect takes the next spelling. A stay writes no call. A place, a scheme, a link, and an endpoint with no cross do not add `create`, so a book with no cross is the same bytes as that book with those declarations removed. `create` throws `Error("missing host effects")` when the argument is `null`, an array, or not an object, and `Error("missing host effect <name>")` for the first binding that is missing or not a function. The check runs before any call. The declaration files export `HostBoundary`, `HostEffects`, and `create`. The host function takes the boundary. The wrapper takes nothing. The reply is `unknown`, because a move carries no payload. The payload stays on the session. A `read cross` uses the scheme the endpoint names. A `read cross` whose endpoint is not in the book is `c:host in <name> (read): unknown endpoint <endpoint>`. A cross with no scheme or no place names that gap. `examples/place.muro` emits `kept` and one `cross_local_at_away`. `examples/located.muro` emits `kept`, the session steppers, and `cross_local_at_away`, `cross_local_at_away_2`, and `cross_local_at_away_3`. `examples/session-calls.muro` and `examples/seated.muro` emit their runs and representable sessions and do not export `create`.

### Tests

- `test/muro_emit_js_host_test.exs`: `examples/half_ok.muro` matches `test/fixtures/js-main/`, the module and both declaration files main emitted. `place.muro` appends `create` after those runs. A stay-only book, `seated.muro`, and `session-calls.muro` match the same book with the placement declarations removed. `located.muro` numbers the three crosses. A run named `create` claims `create_2` for the factory. A hyphenated scheme uses the `--node` spelling. A cross read with an unknown endpoint is refused by name. Node calls `create`, returns the host function's value unchanged, and throws on a missing binding. The same module steps `ping` and prints `7 0 true`. Chromium headless loads that module from a local page, the page supplies the host function, and the dumped DOM contains `7 0 true`. When Chromium is absent that test skips with `chromium is not installed; Node still runs the same module`. The Node run is the test above it.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.64.

### Manual

- Emit, Examples, Terms, Committed modules, the JavaScript backend note, For agents, AGENTS.md, and llms.txt: `create(host)`, the boundary, a stay, and the remaining refusals.

### Package

- Version 0.22.64.

## 0.22.63

A constructor rule of a family marked `may revert` may end with `, never reverted`. The comma is required, and the words follow a finished hold: `worker held until front resolved, never reverted`, and `front never held, never reverted`. The trailer sits on the constructor rule because a fact about one constructor is already written there, a comma already continues a rule, and `never` is reserved in that position. The family mark stays `may revert`. A constructor with no trailer keeps the revert that mark already gives it, and a dispatcher with no such trailer is the text it was before.

`revert` of a resolved row of a marked kind is `{:error, {:one_way, id}}`. That check runs before `{:error, {:held_by, ids}}`, including when a later row or an open `for every key` step would have held the kind. An open row is still `{:error, {:opened, id}}` and a held row is still `{:error, {:held, id}}`. The family graph has no revert edge for that kind. `Muro.Family.Graph.prepare/3` with `revert: :free` drops the mirror guard and still adds no edge for a marked kind. `always ((some_resolved k worker) implies (always (some_resolved k worker)))` holds on `examples/keyed-rollback.muro`, where `worker` carries the mark. The same formula on a family where that kind can revert fails on a path that reverts the worker. `P implies always Q` is the same proposition as `P implies (always Q)`. A nested `always` binds like `not`: `always P and Q` is `(always P) and Q`, `always P implies Q` is `(always P) implies Q`, and `always (P and Q)` is the wide form. A family of a choreography reads that nested `always` from the state where it is read, on every state reachable from it, the same reading as on a keyed family. A meeting still refuses a nested temporal operator. A family that is not `may revert` refuses the trailer: `never reverted needs may revert: every kind is already one-way`. The trailer on a `for every key` step is `never reverted marks a constructor`. A one-way constructor that such a step waits on is `{:error, {:one_way, id}}` while the step is held, and again after `close_keys` opens it.

The hold-graph JSON records `"one_way": true` on that rule only. A rule without the mark has no `one_way` field. The Mermaid diagram adds `classDef oneway stroke-dasharray: 4 3` and one `class <name> oneway` line per marked constructor, in book order. A diagram with no such rule has neither line. `muro_visor` 0.5.2 draws that node with a dashed stroke. The Go file of a family that has the mark returns `<Name>ErrOneWay` (`muro: one way`) before the hold check. A family with no such mark emits neither the sentinel nor the check. `examples/keyed-rollback.muro` holds its three formulas in 247 reachable states, 543 transitions. Asked with `revert: :free`, that book has 499 reachable states and 1313 transitions, and `front` still has a revert edge. `NamedHold.Revert.revertOw` in `agda/Muro/Family.agda` leaves a resolved row whose kind is in the one-way list. The empty list is `revert`.

### Tests

- `test/muro_family_one_way_test.exs`: `revert` of a resolved worker is `{:error, {:one_way, id}}` on `Muro.Family.Step` and on the emitted dispatcher, with no dependent present. `revert` of `front` still returns `{:ok, state}`, and a resolved worker still blocks that revert with `{:error, {:held_by, ids}}`. A later `cleanup` would have been `{:held_by, [2]}`; the marked worker is `{:one_way, id}` first. `worker-stays` holds in 247 reachable states, 543 transitions. The same formula on `test/fixtures/keyed-rollback-unmarked.muro` fails after `a worker 1 reverts`. The trailer without `may revert` is refused. The trailer on an once step is refused. A one-way `drained` that `publish` waits on is `{:one_way, id}` before the once lock, while the step is held and after `close_keys`. The JSON field and the Mermaid class appear only on the marked constructor. `examples/keyed-publish.muro` emits the same dispatcher bytes as `test/fixtures/fsm-unmarked/keyed-publish.fsm.ex.golden`. The Go `Revert` of a marked family checks the sentinel before `muroFamRevert`.
- `test/muro_family_revert_test.exs`: the unmarked fixture keeps 247 reachable states, 557 transitions, and the free graph keeps 535 states and 1489 transitions.
- `test/muro_temporal_test.exs`: `P implies always Q` is the same proposition as `P implies (always Q)`, and that family formula checks the same way. `always P and Q` is `(always P) and Q`, and `always (P and Q)` is the wide form. `always (always true)` parses, and a meeting still refuses it as `nested temporal operator`. `eventually`, `leads_to`, and `forall` after `implies` stay a parse error.
- `test/muro_choreo_family_test.exs`: a nested `always` on a family of a choreography holds when a `done` atom stays true, and `eventually (always (not (done …)))` fails on the path to the end.
- `ui/test/family_view_test.exs`: the marked constructor is a dashed node whose phrase is `never reverted`.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.63.

### Manual

- Grammar, Temporal, Limits, State machines, Emit, Examples, Explorer, Extending, For agents, Go, Sessions, AGENTS.md, and llms.txt: `, never reverted`, `{:one_way, id}`, the nested `always`, the hold-graph field, and the example counts.

### Package

- Version 0.22.63.

## 0.22.62

A constructor and a family's once step may carry one line of documentation. `doc "…"` follows the constructor's type. On a once step it follows `once` and precedes the comma. The string is one line, with no interpolation. A line break is LF, CR, U+0085, U+2028, or U+2029, raw or as any spelling of `\u{…}`. Any other scalar a core string accepts is kept, including tab and `\u{0}`. A second `doc`, one of those breaks, or `#{` is a located error. `doc` is a keyword only as `doc "` in those two places. `def doc : run Nat := 0` is a definition, a constructor may be named `doc`, and `packed : Box doc` applies `Box` to the variable `doc`. A constructor type that applies `doc` to a string is written `(doc "…")`. The string is erased. The checker line and every code backend are the same bytes with the docs and without them. The four equation backends stamp the book's sha256, so that stamp is the file bytes. The family JSON outline keeps the string as a last `"doc"` field on the rule, and only when one was written. `constructors` stays a list of names. Mermaid draws `id["name<br/>doc"]` for a constructor and `id(["name<br/>doc"])` for a once step. A book with no docs prints the JSON and the diagram it printed before. `examples/keyed-publish.muro` documents `drained`, `cleanup`, and `publish`. muro_visor 0.5.1 shows a constructor doc as the node tooltip and as the grid column heading, and a once-step doc on the band. The band spells that step as the book wrote it, including a hyphen or an apostrophe.

### Tests

- `test/muro_doc_test.exs`: a doc on a constructor and on a once step parses, and the kernel terms match the same book without the docs. A second `doc`, a raw newline, a raw CR, a `\n` escape, `\u{a}`, `\u{0a}`, `\u{000A}`, `\u{d}`, raw and escaped U+0085, U+2028, and U+2029, and `#{` are located errors. Tab and `\u{0}` are kept. `def doc`, `packed : Box doc`, and `(doc "…")` stay identifiers. The family JSON of a book with no docs is the text it was, and a doc adds `"doc"` on that rule. Mermaid with no docs is the text it was, and a doc is the labeled node, with the reserved characters escaped. Emitted code on every backend matches the same book without the docs. The comparison replaces the source sha256 stamp on the four equation backends. `examples/keyed-publish.muro` checks the same lines, and its outline carries the three strings.
- `test/muro_family_once_test.exs`: the example's JSON rules and Mermaid diagram carry those strings, and the family view nodes carry them. `trace_run/3` spells `roll-out` and `o'clock` as the book wrote them.
- `ui/test/family_view_test.exs`: the constructor doc is the node tooltip and the grid column heading, and it does not change the node width. A constructor with no doc has no tooltip and no extra heading text. The once band shows the step's doc, including a hyphenated name and an apostrophe. The text is escaped.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.62.

### Manual

- Grammar, State machines, Temporal, Emit, Examples, Visual explorer, For agents, AGENTS.md, and llms.txt: the form, the erasure, the `"doc"` field, the Mermaid label, and the grid heading.

### Package

- Version 0.22.62.

## 0.22.61

`Muro.Family.view/3` draws an edge from the named kind to the constructor the rule holds, the same direction as `--backend mermaid`. A `for every key` step is a node on that graph. Its `until` is an edge from the named kind to the step. An `until` that names the step is an edge from the step to the constructor it holds.

`Muro.Family.trace_run/3` is a recorded run, including `close_keys` and that step. The per-key rows are the classification `trace_picture/3` returns. The step is the `snapshot/2` row whose key is `:once`: held, open, or resolved, and `waiting_on` when it is held. `muro_visor` 0.5.0 draws this run on the hold graph.

### Tests

- `test/muro_family_view_test.exs`: the hold edges run from the named kind to the held constructor, and they are the Mermaid edges. `trace_run/3` matches `trace_picture/3` on a family with no once step. `picture/3` still refuses `close_keys`.
- `test/muro_family_once_test.exs`: the hold graph includes `publish` and both `until` edges. `trace_run/3` holds the step with `closed: false` before `close_keys`, opens it when every key has drained, and resolves it on `resolved`.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.61.

### Manual

- Visual explorer and For agents: one edge direction, the once step on the graph, and the recorded run.

### Package

- Version 0.22.61.

## 0.22.60

A keyed family may name a step that is not a constructor. `publish once, held until drained resolved for every key` is that step. The comma is required, and the name after `until` is one constructor. The step's own name is not a constructor, and it is not a `while` target. Another rule may say `cleanup held until publish resolved`. That wait is met when the step has resolved. Opening it does not release the waiter. The host closes the key set with `close_keys/1`. Every family with such a step has that function. There is no `contract … closed keys`. A second close is the same state. A new key after the close is `{:error, {:closed, key}}`. A key that is already a member may still arrive. An empty closed set opens the step, and the checker prints `<name>: an empty closed set opens it`. Dropping a key before the step has opened removes it. Dropping the last member that has not resolved the named kind, when that key has no live row, opens the step. Dropping a key after the step has opened or resolved changes nothing, including when that key still has a live row. There is no reopen. `revert` of the named kind is refused while the step is open or resolved, as `{:error, {:held_by, ids}}`, with the once id first. While the step is still held, that revert drops the fact. A family without the step returns `{:error, {:unmarked, :once}}` from `close_keys/1` and does not read the state.

The checker proves the step opens only when the set is closed and every member has `some_resolved` on the named kind. `opened publish` and `resolved publish` name the step. `member k` is membership: before the close, a key that has arrived and has not been dropped; after the close, the set is fixed. On a family with no such step, `member k` means some instance of that key is not absent. `forall (k : key). always (((opened publish) and (member k)) implies (some_resolved k drained))` holds on `examples/keyed-publish.muro`. The same formula where `publish` is a constructor is `opened publish names a constructor of Step; it needs a key`. `waiting_on` of a held once id is `%{closed: bool, keys: [not yet resolved]}`. An open id is `{:error, {:opened, id}}`. A resolved once id stays in the machine as `{:error, {:resolved, id}}`. The hold graph records the step as `hold` `"once"` and `node` `"once"`. The Mermaid diagram draws a stadium node. A family with no such step has no `node` field. The Go backend refuses the family with `go: unsupported family`.

### Tests

- `test/muro_family_once_test.exs`: `close_keys/1` on an empty set opens the step, and a second close is the same state. A new key after the close is `{:error, {:closed, key}}`. A known key may still arrive. `drop_key` before the close removes the key. Dropping the last undrained member with no live row opens the step. `drop_key` after the step has opened is `{:ok, state}` while a live row remains. `revert` of the named kind while the step is open is `{:error, {:held_by, [0]}}`, and the same revert while the step is held puts the row back to `:open`. `waiting_on` of the held id is `%{closed: false, keys: [...]}`. Resolving the step opens the waiter and leaves the once id in the machine as `{:error, {:resolved, id}}`. A resolved per-key id is `{:error, {:unknown, id}}`. `Muro.Family.Step` and the emitted dispatcher agree. The example book discharges the obligation and the per-key formula. `test/fixtures/once_not_every_key.muro` is refused because `opened publish` names a constructor. The JSON rule has `"node": "once"`. The Mermaid diagram has the stadium node and both `until` edges. A family with no such step has neither. `close_keys` on that family is `{:error, {:unmarked, :once}}`. A hand-built graph that opens the step early fails `obligation_ok?/1`. The Go backend returns `go: unsupported family`. A family without `may revert` emits the same `close_keys`, and resolving the named kind then closing opens the step. The family view draws the per-key constructors, and `trace_picture/3` replays those rows.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.60.

### Manual

- Grammar, Temporal, Limits, Extending, State machines, Emit, Examples, For agents, Go, AGENTS.md, and llms.txt: the step, `close_keys/1`, the three atoms, the empty-set line, `waiting_on`, the hold-graph node, and the refusal to reopen.

### Package

- Version 0.22.60.

## 0.22.59

An exported run also exports `<name>__js` when its arguments and result are host values. The wrapper takes arrays, booleans, strings, and `number | bigint`, and calls the image export `<name>`. A `repr` is that boundary. Declared `Bool`, `List`, `String`, `Nat`, and a `Name` of `nobits`, `bit0`, and `bit1` are wrapped when the book has no `repr` for that type. The image export is unchanged. A bad value throws `TypeError`. A signature that cannot be named, a session stepper, and an erased parameter are omitted.

### Tests

- `test/muro_emit_js_native_test.exs`: Node calls `<name>__js` with arrays, booleans, strings, and numbers, checks round-trips and `TypeError` on a bad value, and checks that the wrapper agrees with the image export. A strict TypeScript project type-checks those calls with no cast. The Node and `tsc` assertions skip when the tool is missing and `CI` is unset, and fail when `CI` is set and it is missing.
- `test/muro_repr_test.exs`: a `repr` inserts its codec between the run image and the host section. That host section stays the same text when no exported run uses the represented type.
- `test/fixtures/native-main/`: `bytes`, `fnv_slice`, and `half_ok` gain the host section. `ping` is unchanged.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.59. The JavaScript image moves for each book that gains a wrapper.

### Manual

- Emit, For agents, and the JavaScript backend page: `<name>__js`.
- The executable `muro gen --check` option names the `.d.ts` and the `.d.mts` beside the `.h`.

### Package

- Version 0.22.59.

## 0.22.58

`--backend go` writes the book's run functions and data declarations in the same Go file as the session machines, the choreography monitors, and the keyed-family dispatchers. A book of runs, with or without a session, is that one file. `Nat` is an arbitrary-precision integer. A data declaration is a sealed interface. Each run returns the value and an error. A `Nat` nested in a data field, a pair, or an `Opt` is checked when the run is called. The file imports only the standard library and does not panic. Repr codecs are not in this file.

### Tests

- `test/muro_emit_go_pure_test.exs`: the layouts and a book that is both a session and a run.
- `test/muro_emit_go_pure_live_test.exs`: the emitted functions on the same inputs as the interpreter, `gofmt -l`, `go vet`, and `go test -race` when `go` is present. The file skips with `go is not available` when `go version` does not exit 0.
- `test/fixtures/emit-examples.digest`: the Go images of the examples, including the run functions and data declarations.

### Manual

- Go, Emit, Sessions, The executable, For agents, AGENTS.md, llms.txt, and README: the run functions and the data declarations.

### Package

- Version 0.22.58.

## 0.22.57

`mix muro.emit path.muro --backend js` writes `<stem>.d.mts` beside `<stem>.mjs` and still writes `<stem>.d.ts`. Both declaration files carry the same text. `.d.mts` is the file TypeScript attaches to `import { f } from "./<stem>.mjs"` under `moduleResolution` `bundler`, `node16`, and `nodenext`. `.d.ts` is the file an extensionless import reads. `Muro.emit_js/1` returns `{:ok, [mjs, dts, dmts]}`. `mix muro.gen` writes both files for a JavaScript target and reserves both paths. `mix muro.gen --check` compares the module and both declaration files, and fails when either file is missing, hand-edited, or out of date with the book.

### Tests

- `test/muro_emit_js_test.exs`: a strict TypeScript project type-checks `import { f } from "./x.mjs"` with no cast under `bundler`, `node16`, and `nodenext` when `x.d.mts` is present, and refuses that import when only `x.d.ts` is present. An extensionless `import type { F } from "./x"` type-checks under `bundler` from `x.d.ts` alone. The assertion skips when `node` or `tsc` is missing and `CI` is unset, and fails when `CI` is set and either is missing.
- `test/muro_gen_native_test.exs`: `--check` covers the module and both declaration files.
- `test/fixtures/native-main/`: each JavaScript fixture has a `.d.mts` with the same declarations as the `.d.ts`.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.57.

### Manual

- Emit, Committed modules, The executable, For agents, AGENTS.md, and the JavaScript backend page: both declaration files.

### Package

- Version 0.22.57.

## 0.22.56

`Muro.Family.view/3` is the hold graph of one family. One node is one constructor of the key kind, in the order the data declaration writes them. An edge runs from the constructor a rule holds to each kind that rule names, and `while` and `until` are different edge kinds. `never held`, `held while earlier unresolved`, and `held while any unresolved` are marks on the node. The view does not build the reachable-state graph and does not check the book. A temporal whose meeting is the family is included with the line `Muro.Check.temporal_lines/0` already printed, `temporal <name>: holds in N reachable states, M transitions`, and the `depends on contract` line when the checker printed one. A family rule records the constructor's source location, and a named edge records the token that names the kind.

`Muro.Family.Step.picture/3` folds a trace with `replay/3`, one event at a time, and classifies each kind as absent, held, open, resolved, or withdrawn. A held kind carries `waiting_on/3`. A refusal is the zero-based index of the event and the rows from before it. An event that is not a family step is refused and is not applied. `Muro.Family.trace_picture/3` casts a constructor name from the book onto the atom `Muro.Family.Step` uses and spells the rows back as the names in the book. A kind that is not a rule stays the string the trace wrote. `muro_visor` 0.4.0 draws this graph at `?family=` and lays a recorded run over it at `?trace=`. That package requires muro `~> 0.22.56` because of these functions.

### Tests

- `test/muro_family_view_test.exs`: nodes, edge kinds, marks, source lines, contracts, temporal lines, a choreography family, an unknown family, the five row statuses, `waiting_on`, a refused step, and `trace_picture/3`.
- `examples/keyed-release-front.json`: `front`, `schema`, and `worker` arrive for `site`, and `front` resolves. `worker` stays held and waiting on `schema`.
- `test/fixtures/emit-examples.digest`: the Go image header carries 0.22.56.

### Manual

- Visual explorer, Sessions, Examples, the index, and llms.txt: the family view, the trace file, and the rows.

### Package

- Version 0.22.56.

## 0.22.55

A keyed-family dispatcher has `snapshot/1`. `Muro.Family.Step.snapshot/2` is the same list and also takes the rules. The success value is the list of retained rows in creation order, not `{:ok, list}`. Each row is `%{id, key, kind, index, phase}`. A held row also has `waiting_on`, the map `waiting_on/2` returns. `phase` is `:open` or `:held`. On a family marked `may revert` it may also be `:resolved`, and a withdrawn id that has not been pruned is `:withdrawn`, with no `waiting_on`. That entry is stored as `{key, index, kind}`. A reader of `revert` still accepts `{key, index}`, and `snapshot/1` of that entry is `{:error, {:state, state}}`. An empty state is `[]`. A value that is not a state, a row the child cannot read, a resolved row on a family without the mark, two rows with one id, a withdrawn id that is also live, and a held row whose `waiting_on` is not `{:ok, map}` are `{:error, {:state, state}}`. The call does not raise. This is a deviation from #328, which asked that a dispatcher with no `snapshot/1` change only by that function: `may revert` widens a withdrawn entry to `{key, index, kind}`. An unmarked dispatcher only gains `snapshot/1`. The other public heads stay.

`mix muro.emit path.muro --backend family-json` prints the hold graph of each family as JSON. `mix muro.emit path.muro --backend mermaid` prints that graph as Mermaid. Both texts end with one newline. A book with no family is a JSON object whose only key is `families` and whose value is an empty array, and a Mermaid text that is only that newline. A meeting family is one `flowchart LR`: a bare node for a constructor no edge touches, then one edge per named `while` and `until`, from the named constructor to the held constructor. `never`, `earlier`, and `any` are not edges. A family of a choreography is one `sequenceDiagram`. A colon, a semicolon, a hash, a carriage return, or a newline in a message or choice label is a Mermaid entity code. A name that is not a Mermaid identifier is a JSON string. Several families are separated by a blank line, and each diagram starts with `%% family <name>`. A formula that holds records its state and transition counts. A formula that fails check is an emit refusal: the command prints nothing. `Muro.Emit.FamilyOutline.json/1` does not type-check, and on a parsed book it still records that formula, with the checker's message and null counts. `mix muro.gen` writes either file. The kinds are `:family_json` and `:mermaid`. The targets end with `.json` and `.mmd`, may omit the module, and are not formatted. The JSON file is valid JSON. Provenance is a top-level `generated_by` object, and the body hash is the outline before that object is inserted. The Mermaid comment mark is `%% `. The Go family dispatcher has `Snapshot`. It returns the same rows and phases as `snapshot/1`, as `[]SnapshotRow`.

### Tests

- `test/muro_family_snapshot_test.exs`: `snapshot/1` and `Muro.Family.Step.snapshot/2` agree on the rollout trace, including a withdrawn row stored as `{key, index, kind}`. After `drop_key` or `skip_below` prunes a withdrawn id, the snapshot no longer lists it. A bad state is `{:error, {:state, state}}`. An unmarked dispatcher gains `snapshot/1` and does not gain `revert/2` or the resolved phase. The JSON and the Mermaid of that rollout are golden texts. An empty book, an isolated node, a quoted name, a quoted Mermaid id that is a JSON string, two families, a choreography sequence diagram, a sequence label written with Mermaid entity codes, and a formula that holds are covered. A failing formula is refused by checked family-json emit and recorded by the encoder. `mix muro.gen` writes valid JSON (`Jason.decode!`) and a Mermaid file whose comment mark is `%% `, and `--check` reports drift.
- `test/muro_emit_go_live_test.exs`: `Snapshot` matches `Muro.Family.Step.snapshot/2`, including a withdrawn row and a row pruned by `DropKey` or `SkipBelow`.
- `test/muro_family_revert_test.exs` and `test/muro_family_named_test.exs`: the drive loops compare the two snapshots.

### Manual

- State machines, Emit, Committed modules, For agents, AGENTS.md, and llms.txt: `snapshot/1`, the JSON object, and the Mermaid diagrams.

### Package

- Version 0.22.55.

## 0.22.54

A byte fold that counts a run of octets in a fixed class, and stops at the first octet outside it, is no longer a closure call per octet. On Elixir it is `:binary.match` on the complement. The octet list is a module attribute. The compiled pattern is cached in `:persistent_term` on the first call, and later calls read that pattern. No complement means `byte_size`. A hit is the index of the first complement octet with the stop bit set, and a miss is the length. On C the same fold is a 256-entry table, 1 for an octet in the class and 0 for the complement. The loop stops at the first 0. The whole slice in class stores the length. A complement octet stores that index with the stop bit set.

On Elixir a string scan and a hot-octet search are tried first, so a class does not take either. On C the string scan is tried first, then the class scan, then the byte loop, and the hot-octet search is part of that byte loop. A step gated on one index stays a byte loop, on Elixir and on C. The stop bit is bit 63. A smaller power of two stays the closure, because the count can reach it and the fast path would return the length. A fold that adds one for every octet is the length, read off the step, including when the fold's early exit is bit 63. An early exit on a smaller accumulator stays the closure. Recognition probes all 256 octets at each base, probes all 256 again once the stop bit is set, and both backends lower a fold only when the same `Muro.IR.Eval` samples agree. An empty class and an empty complement are the two ends of that table, and both fall out of the loop.

### Tests

- `test/muro_emit_fold_fast_test.exs`: a class scan compiles the complement once, agrees with `Muro.IR.Eval`, and a 16 KiB run of the class stays under 4,000 reductions. A one-octet complement on 16 KiB stays under 1,000. The function body does not walk with `recur`. Every octet 0..255, a run longer than 256 with the complement octet at the end, an empty class, and an empty complement agree with the interpreter. A pure length whose early exit is bit 63 is `byte_size`. A fold that stops at accumulator 3 stays the closure. A stop of 256 or of 2^32 stays the closure.
- `test/muro_emit_c_test.exs`: the same class is a 256-entry table and agrees with the book. A fold gated on `endIx == 5` stays a byte loop and is not a `[256]` table. The C image lowers a class only when `class_lower/2` does, including the empty ends, and a stop of 256 or of 2^32 stays a byte loop.

### Manual

- Emit: an Elixir class fold is `:binary.match` on the complement, cached in `:persistent_term`. The C image of that fold is a 256-entry table. On Elixir a string scan and a hot-octet search still come first. On C the string scan comes first, then the class scan, then the byte loop. The stop bit is bit 63. A step gated on one index stays a byte loop.

### Package

- Version 0.22.54.

## 0.22.53

`mix muro.emit path.muro --backend go` writes `<stem>.go` next to the book. The file is one package for the session machines, the choreography monitors, and the keyed-family dispatchers that `--backend fsm` already plans. `--package NAME` sets the package clause. Absent, the name comes from the book stem. A refused step is an error value (`IllegalTransitionError`, `FamilyError`). The file does not panic, has no `init`, and imports only the standard library. One session, monitor, or dispatcher is not safe for concurrent use: the caller synchronizes, or gives each goroutine its own value. `may redeliver` is a comment. `Revert` is always emitted, and an unmarked family returns `ErrUnmarked`. A failure arm of `finish` or `leave` is emitted. Any other failure arm is `go: failure arm continues the protocol`. A jump from one session to another is `go: unsupported protocol`. Every package-level name is claimed before the file is written, and a second claim is `Name_2`. A jump whose arity is not the session's parameters sticks. More than 256 session state constants is `go: unsupported session (N)`, and more than 256 monitor state constants is `go: unsupported choreography (N)`.

Pure functions, data declarations, and `repr` codecs are not in this file. `Muro.IR` elaborates closed runs. It does not present data declarations or `repr` codecs as a lowering a backend can consume from `elaborate/1` alone. A Go image of `run` would be a second emitter. A book with neither a session nor a choreography is refused with `<file> has no session to emit`.

The live checks were run with go1.27.4. Adding Go to the CI runners is a follow-up, and it needs a workflow change. A machine without `go` skips those tests with `go is not available` and runs the rest.

### Tests

- `test/muro_emit_go_test.exs`: the generated header, the package clause, reserved names, the error types, a deterministic file, and the refusals. These tests do not run `go`.
- `test/muro_emit_go_live_test.exs`: `gofmt -l`, `go vet`, and `go test` on the emitted file, and `go test -race` when a C compiler is present. The traces are the ones the Elixir session machine and `Muro.Family.Step` accept and refuse, including a seeded walk. One test owns a dispatcher per goroutine. Another shares one dispatcher under `sync.Mutex` in the test file. The file skips with `go is not available` when `go version` does not exit 0.
- `test/fixtures/emit-examples.digest`: the Go image of every example that is not a keyed family.

### Manual

- Go, Emit, State machines, Sessions, Committed modules, The executable, For agents, AGENTS.md, llms.txt, and README: the Go file, the package clause, the error values, and what is not emitted.

### Package

- Version 0.22.53.

## 0.22.52

The Elixir backend emits a byte fold as `:binary.match` when the same tests the C backend uses can prove it. A `U64` fold whose step is the border automaton of one octet string, with the matched length in the low three bits and the index above them, scans for that string. A hit packs the accept state with the end of the match. A miss runs the automaton on the unmatched suffix. A fold whose step returns the accumulator unchanged outside one, two, or three octets searches for those octets and runs the step only there. When the fold's stop test says the rest of the slice leaves the accumulator unchanged, the search returns. A fold that fails either test stays the closure that walks one octet at a time, including a string step gated on one index. The C image is unchanged.

On the muro-http request book, `crlfFold` of a 16 KiB body drops from 567,609 reductions to 11, and `scan` stops at the blank line (2,084 reductions, against 2,057 for a short GET). One `stepFact` of a keep-alive GET drops from 15,507 reductions and 90 µs to 7,044 and 46 µs. A POST with a 16 KiB body drops from 1,673,072 reductions and 8,735 µs to 17,976 and 92 µs, against 13,930 and 75 µs for an empty body. A GET with 30 extra headers drops from 184,403 reductions and 906 µs to 41,586 and 214 µs. Feeding a 6,642-byte header in 64-byte pieces drops from about 25.5M reductions and 130 ms to 2,473,100 and 15.5 ms. The piece-wise walk is still quadratic: the book does not store a scan cursor, so each chunk runs `scan` from the first byte.

The stop test is printed against the step parameter that received the accumulator. That parameter is not always the loop's own accumulator name, and the search still returns when the two differ. The leftover slice is bound only when the step's body reads it.

An unsigned `U8`, `U32`, or `U64` operation lowers to `Bitwise.band` with the modulus mask. That is the residue, including a negative input. `Bitwise.band` compiles to the `band` bif, so the operation is not a `Muro.Word` call. Addition, subtraction, and multiplication mask the result. A bitwise and masks the left input: that input is already in range, so bits above the width in the right input do not appear in the result. Or, exclusive or, and a comparison mask each input. Division and remainder mask both inputs and return `:none` when the divisor's residue is zero. `I64`, a checked add, sub, or mul, and a shift stay on `Muro.Word`, because a shift of a count past the width is zero there and a checked operation is an option. On the same request step, one accepted fact plus one bytes fact drops from 29,106 reductions and 134 µs to 8,414 and 74 µs for a 68-byte GET, from 54,554 and 247 µs to 15,729 and 126 µs for a 16 KiB POST, and from 566,695 and 2,227 µs to 157,737 and 1,052 µs for a 1,457-byte header block. Twelve requests, including a NUL, a CTL byte, a bad name, an empty name, a bare CR, a NUL in the target, HTAB, and an obs-text octet, return the same tuple.

### Tests

- `test/muro_emit_fold_fast_test.exs`: the `\r\n\r\n` automaton matches a byte-loop oracle, including overlaps, and a 16 KiB miss stays under 1,000 reductions. A count of line feeds skips to that octet. An absorbing count of line feeds stops. A string step gated on one index stays a byte loop. A stop whose binder is not the accumulator name still returns, and stays under 1,000 reductions on 4,000 line feeds. Two- and three-octet searches, a step that reads the leftover slice, a step whose Elixir name contains `muro__r` and does not read the leftover, a `\n\n` scan, and a stop test the printer cannot render all agree with `Muro.IR.Eval`.
- `test/muro_word_test.exs`: an open `U8` add is `Bitwise.band`, and an open `I64` add stays `Muro.Word.add`. The word-edge values are unchanged.

### Manual

- Emit: an Elixir byte fold is `:binary.match` when it is a string scan or a search for one, two, or three octets, and the closure otherwise. An unsigned word operation is `Bitwise.band`. A bitwise and masks the left input. `I64`, a checked operation, and a shift stay on `Muro.Word`.

### Package

- Version 0.22.52.

## 0.22.51

A `U64` string fold is recognized only when the index is a pass-through. The low three bits, and whether a state absorbs, are read at indices 0, 1, 5, and 40, and a move advances the high bits by one. The step is also walked: those bits are only divided by eight, added to one, multiplied by eight, and packed back, and a condition never reads them. Anything the walk does not know stays a byte loop. A step gated on `endIx == 5` matched the 0.22.50 probe and returned 18 for `"\n\n"` where the book returns 16. That fold stays a byte loop.

A match on an enum of two constructors is an `if` on the first tag and an `else if` on the second. Any other tag calls `abort`, the same as the `default` of a wider enum. `Bool` stays `true`, then `false`. `Opt` and `WBool` are unchanged.

`always_inline` applies only to a `static` function. An exported hot callee keeps an ordinary definition. The calls in the file go to a `static` `always_inline` copy of that body, and the export returns the copy.

On the muro-http request step, a keep-alive GET is 7,966.5, 7,977.2, and 8,010.5 instructions per request (loads 2.31, 4.29, and 4.29; mean 7,984.7; 200,000 requests, errors 0). The 0.22.50 figure was 7,987, and the gate is 8,000. The recognition fix does not change that image. The `else if` and the static copy are in this measurement. Split headers (`--split-headers=200`) measured 17,894.5 while the load rose from 3.32 to 11.63 (0.22.50 was 18,089). A late-body POST (`--split-body=200`) measured 12,411.6 while the load rose from 11.63 to 19.02 (0.22.50 was 12,135). Hand C on this machine is about 5,965, 15,769, and 12,457.

### Tests

- `test/muro_emit_c_test.exs`: a fold gated on `endIx == 5` stays a byte loop and agrees with the book, including 16 for `"\n\n"`. The hot-octet and string scans are compiled again with every `#if defined(__SSE2__)` rewritten to `#if 0`, and they print the same oracle.
- `test/muro_emit_c_enum_test.exs`: `Bool` `not` is an `if` on `true` and an `else if` on `false`. The only `switch` is the three-constructor `Color`.
- `test/fixtures/c-session` (`computed`, `field-bindings`, `pair-bindings`), `test/fixtures/native-main` (`fnv_slice`), and `test/fixtures/emit-examples.digest`: the C images.

### Manual

- Emit, Shared calls: the index has to be a pass-through, a two-constructor match aborts on any other tag, and `always_inline` is for a `static` run.

### Package

- Version 0.22.51.

## 0.22.50

The C backend writes a tail match where its value goes. A match or a let in tail position no longer fills a zeroed temporary that each enclosing match copies up. In a run that returns anything but a string, each arm returns. In a fold step the arm assigns the accumulator. In a run that updates its argument in place the arm assigns through the pointer, and an arm that leaves the argument unchanged assigns nothing. A nested match writes into the outer match's result. A match in any other position keeps its own temporary. `sliceUntil` and `sliceAfter` find the octet with `memchr`. The emitted functions, their names, parameters, and results are unchanged.

On the muro-http request step (`step.muro`, Phase 1b of the IR plan), a keep-alive GET drops from 11,784 to 8,843 instructions per request on x86-64 at `-O2`. The hand-written C step is about 5,950. The per-octet scan loop keeps its state in registers instead of copying the state struct at each match level.

A byte fold whose step returns the accumulator unchanged outside a set of one, two, or three constants jumps to the next such octet. `muro__find2` and `muro__find3` compare sixteen octets with SSE2 and stop on the first hit. The scalar tail is that same scan, and it is the whole function where SSE2 is absent. On this machine that pass takes the same GET from 8,852 to 8,656 (reps 8,665.4 at load 0.65 and 8,646.8 at load 0.28).

A fold of `U64` whose step is the border automaton of one octet string scans for that string. The low three bits are the matched length and the bits above them are the index. A hit packs the accept state with the end of the match. A miss runs the automaton on the unmatched suffix, so the packed state is the one the byte loop returns. A scalar run with no loop that a byte loop reaches, and whose body is no wider than the name step, is `always_inline`. A wider run stays a call. A match on an enum of two constructors, with an arm for each and no binders, is an `if` on the first tag. The `else` is the second constructor. A wider enum stays a `switch`.

Together those three passes take the same GET from 8,656 to 7,987 instructions per request (reps 7,981.2 at load 0.86, 7,995.9 at load 0.79, and 7,984.5 at load 1.36; 200,000 requests, errors 0). The hand-written C step on this machine is about 5,965. Split headers (`--split-headers=200`) drop from 19,221 to 18,089. A late-body POST (`--split-body=200`) drops from 12,597 to 12,135. Those two were one rep each, and the load rose while they ran.

### Tests

- `test/muro_emit_c_enum_test.exs`, `test/muro_unboxed_test.exs`, `test/muro_word_match_test.exs`: an arm returns or assigns the accumulator, with no `muro__t_` temporary.
- `test/muro_emit_c_test.exs`: a byte fold skips to a short set of hot octets, and a `U64` fold that is the border automaton of `\r\n\r\n` or `\n\n` returns the packed state of that scan. A counting fold does neither.
- `test/muro_emit_c_enum_test.exs`: a match on `Bool` is an `if` on the first tag. A three-constructor enum stays a `switch`.
- `test/fixtures/native-main` (`bytes`, `fnv_slice`, `half_ok`), `test/fixtures/c-session` (`computed`, `field-bindings`, `field-choice`, `pair-bindings`, `value-protocols`), and `test/fixtures/emit-examples.digest`: the C images.

### Manual

- Emit, Shared calls: where a tail match writes its value, and `memchr` in `sliceUntil` and `sliceAfter`. A byte fold jumps to a short set of hot octets. A `U64` fold that is a string automaton scans for that string. A scalar run a byte loop reaches is `always_inline` when it is no wider than the name step. A match on an enum of two constructors is an `if`.

### Package

- Version 0.22.50.

## 0.22.49

The live C# xUnit check skips when the SDK list is empty, when the probe fails (a non-zero exit, or a missing binary), or when it does not finish. The check runs when `dotnet --list-sdks` exits 0 and lists an SDK.

### Tests

- `test/muro_emit_csharp_test.exs`: the live `dotnet test` fact is skipped when `dotnet --list-sdks` does not exit 0 with an SDK line, including an empty list, a failing probe, or a probe that does not finish.

### Package

- Version 0.22.49.

## 0.22.48

`after_kw/2` drops a keyword by byte size. It used `String.slice(s, String.length(kw)..-1//1)`. A range that ends at `-1` counts graphemes in the remainder, once per token, so a large book is quadratic. `corpus elaborations and Share images check` in `Muro.IRCheckTest` could exceed ExUnit's 60-second timeout. The remainder after the keyword is the same. That test now allows 180s, because a parallel `mix test` can still exceed 60s while loading the corpus.

### Tests

- `test/muro_ir_check_test.exs`: `corpus elaborations and Share images check` allows 180s.

### Package

- Version 0.22.48.

## 0.22.47

`mix muro.emit path.muro --backend csharp-test` prints one C# xUnit file for the book's closed equations, the same equations `--backend exunit`, `--backend pytest`, and `--backend rust-test` collect. `mix muro.gen` writes it when an entry sets `kind: :csharp_test`. Each equation is one `[Fact]`. A skip is a `[Fact]` with `Skip` set, named in the reason, and is not dropped. A file of unsupplied `param`s is a suite. A meeting that marks a party that may fail is refused, as the other suites refuse it.

With no `--impl`, a fact that reduces on both sides compares the two normal forms, and that file needs only xUnit. A param equation, or a side that does not reduce to a value, still names a host type. `--impl` and `impl:` name a C# type, and the left-hand side is a call of that type. A simple type name is written `global::T`, so a stem or `--impl` that matches an emitted nested name, such as `MuroValues`, is looked up globally and is not that nested type. The type is fixed when the file is written. `Nat` is `System.Numerics.BigInteger`, because a `Nat` is unbounded. `U8`, `U32`, `U64`, and `I64` are `byte`, `uint`, `ulong`, and `long`. A constructor is a `readonly record struct`. A constructor whose name is only lowercase letters gains a trailing `_`, so `dotnet build -warnaserror` accepts the file. Bytes are a record of a lowercase hex string, because a `byte[]` field compares by reference. `WBool` is a record holding a `bool`, because xUnit rejects `Assert.Equal` on two raw `bool`s. A pair is a tuple. `tt` is an empty record.

### Tests

- `test/muro_emit_csharp_test.exs`: the identifier fold, the value encoding, `--impl`, an unsupplied param, `--imports`, a stem or `--impl` named `Values` or `MuroValues`, `mix muro.gen` drift, and `dotnet build -warnaserror` plus `dotnet test` on the emitted file, including those host types and a wrong expected value.

### Manual

- C# tests, Emit, Closed equations as tests, Pytest, Rust tests, Committed modules, Terms, Machine numbers, The executable, For agents, AGENTS.md, llms.txt, and README: the C# xUnit file, the value encoding, and how the implementation is chosen.

### Package

- Version 0.22.47.

## 0.22.46

A family may be marked `may revert`, after the kind and before the rules, in either order with `may redeliver`, each mark at most once. A resolved row stays addressable until `drop_key` or `skip_below` prunes it. `revert(state, id)` on the emitted dispatcher, and `Muro.Family.Step.revert/3`, puts that row back to `:open` on the same id and returns `{:ok, state}`. The row may run its session again and call `resolved` again. No other row changes phase. An open or resolved same-key row that was held behind it refuses the call with `{:error, {:held_by, ids}}`, ids sorted by creation index then id. Behind is a named rule whose `while` or `until` list names the kind, and a later creation index for `held while earlier unresolved` and for `held while any unresolved`. A held row does not block. An open id is `{:error, {:opened, id}}`, a held id is `{:error, {:held, id}}`, and a withdrawn id that has not been pruned is `{:error, {:withdrawn, id}}`. An id never minted, or one `drop_key` or `skip_below` has pruned, is `{:error, {:unknown, id}}`. A bad state is `{:error, {:state, state}}`. `waiting_on` continues past a retained resolved row of the same key, in `Muro.Family.Step` and in the emitted dispatcher. A family without the mark has no `revert/2`. `Step.revert/3` is `{:error, {:unmarked, :revert}}` before it reads the state. An unmarked dispatcher is byte-identical. `may revert` on a family of a choreography is refused: `may revert is a mark on a family of a meeting`.

Reverting the only resolved row of a key and kind drops that kind from `kinds`, so `some_resolved` and a later `until` waiter see the fact as false again. An open dependent still blocks, so a two-step rollback of `front` waits until that worker is pruned. `in order`, `dense`, and `idempotent init` compose with the mark. Resolve of a retained row does not advance the in-order waterline. `drop_key` still refuses an open or held row, and it removes resolved rows of a key that has none. `skip_below` removes resolved rows at or below the floor.

The family graph adds the revert edge under that same guard. `examples/keyed-rollback.muro` holds `always ((some_resolved k worker) implies (resolved k front))` and the `some_resolved` variant in 247 reachable states, 557 transitions. `resolved k worker` is true when no worker counts, so it is not the antecedent. `Muro.Family.Graph.prepare/3` with `revert: :free` is the same book with the guard off (535 states, 1489 transitions) and refuses the formula on a path that reverts `a front 0` and then resolves `a worker 1`. A second path reverts `front` while `worker` is already resolved. The mirror graph has no such edge. `examples/keyed-slots.muro` stays 171,649 states and 729,184 transitions. `examples/keyed-commands.muro` stays 370 states and 835 transitions. `examples/keyed-release.muro` stays 8,906 states and 26,423 transitions.

`agda/Muro/Family.agda` (`--safe`, no postulates) gains `NamedHold.Revert`: `revert-inv` preserves `VInv` for a named-kind revert the mirror rule allows, `guarded-keeps` leaves a resolved worker in front of a resolved front, and `unguarded-breaks` is that step with the guard off. `earlier`, `any`, the meeting graph, and Elixir agreement are not that proof.

### Tests

- `test/muro_family_revert_test.exs`: the mark and its refusals, Step revert and the mirror rule, facts after revert, `drop_key` and `skip_below`, the dispatcher, Step-versus-dispatcher agreement including `waiting_on` on a retained resolved row, the 247/557 graph, the free-revert counterexample, and byte-identical unmarked dispatchers.
- `test/muro_choreo_family_test.exs`: `may revert` on a family of a choreography is refused the same way `may redeliver` is.

### Manual

- Fsm, grammar, temporal, limits, examples, extending, for-agents, sessions, and emit: `may revert`, `revert/2`, and `examples/keyed-rollback.muro`.

### Package

- Version 0.22.46.


## 0.22.45

A family rule can name the kinds an instance waits for. On a family whose kind is a closed `data`, `held while <kind> unresolved` (comma lists allowed) is the open-world reading of `earlier` filtered by kind: the instance is held while an arrived instance of a listed kind with the same key is unresolved, and opens when none has arrived. `held until <kind> resolved` (comma lists allowed) is a prerequisite: the instance is held until at least one instance of each listed kind and key has arrived and resolved, so a `worker` stays held until a `front` arrives and resolves. One resolved instance satisfies the prerequisite even while another instance of that kind is unresolved; repeating `held` mixes the two (`held until front resolved, held while front unresolved`). `withdraw` does not satisfy `until`. On the family graph the phase is `:withdrawn`, neither unresolved nor resolved, so it does not witness `until` or `some_resolved`. The fact that a kind resolved survives the row leaving (`departed`, `skip_below`) and is forgotten by `drop_key`. `never held`, `held while earlier unresolved`, and `held while any unresolved` are unchanged.

An unknown kind is refused at its token (`<line>:<col>: <family>: <kind> is not a constructor of <Kind>`). A cycle of named-kind edges, `while` and `until` alike, is refused at the closing edge and named from its earliest constructor (`hold cycle front, front`, `hold cycle front, worker, front`).

`some_resolved k <kind>` is the existential atom: at least one instance of that key and kind has resolved. `resolved k <kind>` stays universal (vacuous when none has arrived). `examples/keyed-release.muro` is the release DAG of the issue (`front` and `schema` `never held`, `worker held until front resolved, schema resolved`, `cleanup held until worker resolved`); its three `some_resolved` formulas hold in 8,906 states and 26,423 transitions, and `front` and `schema` run concurrently.

`Muro.Family.Step` and every emitted `--backend fsm` family dispatcher share the release. `waiting_on/2` on the dispatcher (`Muro.Family.Step.waiting_on/3`, which also takes the rules) explains a held instance as `{:ok, %{kinds: kinds, ids: ids}}`; an open id is `{:error, {:opened, id}}`, an id that is not live is `{:error, {:unknown, id}}`, and anything else is `{:error, {:state, state}}`. It never raises and covers `earlier` and `any` too. `new/0` gains a `kinds: %{}` field only for a family with an `until` clause, so existing generated modules are unchanged apart from `waiting_on/2`.

`agda/Muro/Family.agda` (`--safe`, no postulates) gains `NamedHold`: kinds with `while` and `until` lists and a rank that descends along both, a fact list that survives row removal, and `no-overtake`, `open-safe`, `arriveN-inv`, `resolve-inv`, `withdraw-inv`, `withdraw-facts`, `release-records`, `release-inv`, and the least-rank progress step `unblocked-min`.

`examples/keyed-slots.muro` (171,649 states, 729,184 transitions) and `examples/keyed-commands.muro` (370 states, 835 transitions) are unchanged.

### Tests

- `test/muro_family_named_test.exs`: the release DAG, `while` versus `until` when no `front` has arrived, one-resolved-while-another-open, withdraw, departed and `drop_key`, `waiting_on` on held, open, unknown, departed, and released ids in `Muro.Family.Step` and the emitted module, unknown kinds and self, 2-, and 3-cycles, `some_resolved` passing and failing, Step-versus-dispatcher agreement including `check_trace/1`, `withdraw/2`, `finish`, `in order`, `dense`, and `idempotent init`, `held until earlier resolved` when `earlier` and `any` are constructors, `Graph.withdraw` leaving `:withdrawn` so an `until` waiter stays held, and a malformed row or kinds entry refused by `waiting_on` the way the emitted dispatcher refuses it.

### Manual

- Fsm, grammar, temporal, limits, examples, extending, and for-agents: named-kind hold rules, `some_resolved`, and `waiting_on/2`.

### Package

- Version 0.22.45.

## 0.22.44

A family can range over a choreography (#310). `family rollout : plan per key`, with no kind and no hold rule, runs one instance of the global type `plan` per key, any number of keys at once, independent across keys. The checker prints `family rollout: plan per key`.

`roles release shared, front, worker` marks a role as one party for every key. A message between two shared roles, or a choice by a shared role, written before any other step is the shared preamble: it happens once, before any key steps, and a choice there picks the branch every key starts in. Every later step is per key, including a message between a shared role and a per-key role (`release -> front : deploy`) and a choice by a shared role (`release chooses keep or undo` is decided per site). A message between two shared roles after a per-key step is refused on the choreography: `<from> -> <to> : <label> is between shared roles after a per-key step; a message between shared roles belongs in the shared preamble`. `shared` changes nothing else: a choreography with marks and no family checks, projects, and emits its #308 monitor byte for byte as it does without them. `shared` is a mark only right after a role in `roles`; `shared -> a : x` is still a role named `shared`.

A family of a choreography is refused with `unknown choreography <name>`, `<name> is a meeting: a family of a meeting names its kind, per key of <Kind>`, `<name> is a choreography: a family of a choreography is per key, with no kind and no hold rules` (the #310 report, which used to be `unknown meeting plan`), `a family of a choreography has no hold rules`, `may redeliver is a mark on a family of a meeting`, `skipped because <name> does not check` (the choreography's own #308 refusals, atom-spelling clashes included, stay on the choreography), and `every role of <name> is shared, so no step runs per key`. A contract on it is `<family> ranges over a choreography: a contract names a family of a meeting`.

A temporal declaration may name the family: `forall (k : key)` with the atoms `done k (a -> b : label)` (the payload written when it is not `Unit`) and `done k (p chooses label)`, combined with `not`, `and`, `or`, `implies`, under `always`, `eventually`, or `leads_to`. The check is one key and the shared preamble, which is exact: keys share nothing after the finite preamble, and the global type has no recursion. The count is the positions of the global type and its interactions, plus one self-loop per end. A safety refusal is the breadth-first path, with preamble steps marked `(shared)`, then `next <interaction>` or `end`; a liveness refusal is a path to an end, then `then forever: the key has finished: end`. A second key binder, an unbound key, an interaction or choice the choreography does not write, and any other atom are refused. `done k (…)` over a meeting is `done names an interaction of a choreography family`. `done done` stays the role atom.

`--backend fsm` emits one dispatcher child per family of a choreography that checks, named for the family, beside the #308 monitor. `init/0`; `step_shared/4,5` and `choose_shared/3` for the preamble; `step(state, key, from, to, label)`, `step(state, key, from, to, label, value)`, and `choose(state, key, role, label)` per key; `expected_shared/1`, `shared_done?/1`, `expected/2` (`{:shared, expected}` while the preamble is open), `done?/2`, `keys/1`; and `check_trace/1,2` over `{:shared, event}` and `{:key, key, event}`. A key's step before the preamble is done is `{:error, {:key, key, {:preamble, step, expected, event}}}`; a wrong per-key event is `{:error, {:key, key, {:unexpected, step, expected, event}}}`; a shared event after the preamble is `{:unexpected, step, :done, event}`. `check_trace(trace, complete: true)` asks for the end of the preamble and of every key that stepped (`{:incomplete, :shared | {:key, key}, step, expected}`). A bad state, a non-list trace, and an unknown event never raise. A book with no family of a choreography emits the same bytes as before.

### Tests

- `test/muro_choreo_family_test.exs`: parsing (`shared`, a role named `shared`, `per key` with no kind, the `done k (…)` atom), checking (the family line, every refusal, the mid-rollout shared message, a shared choice per key, a plain marked choreography keeps its #308 lines), temporal formulas (holding, `always`/`eventually`/`leads_to` counterexamples with exact traces, binder and atom refusals), and the dispatcher (preamble barrier, independent keys, choices in the preamble, payloads, `check_trace` across interleaved keys, bad states, the outline, byte-identical #308 output with and without marks).
- `test/muro_emit_reserve_test.exs`: `muro_fsm_cf_done?` and `muro_fsm_cf_pre?` are host names a run cannot take.
- `test/fixtures/emit-examples.digest`: `release-rollout.muro`.

### Manual

- Choreography: a family of a choreography, `shared`, the preamble, refusals. Temporal: a family of a choreography. State machines: a family of a choreography. Grammar, Emit, Limits, Examples (`release-rollout.muro`), For agents, AGENTS.md, llms.txt.

### Package

- Version 0.22.44.

## 0.22.43

`Muro.IR.Loop.funs/2` turns every byte fold into a loop. `{:bfold, step, caps, z, s}` becomes `{:loop, caps, octet, rest, acc, z, s, stop, body}`: the generated fold step's captures, each bound once before the first octet; its octet, rest, and accumulator parameters with their grades; the start and the input; the early exit of `Muro.IR.Share.stop/2` as `{v, test}` or `:none`; and the step's body, inlined. The body sees only the loop's binders. A fold step no fold names any more is dropped from the image.

A loop body whose tail (through `let`, `letp`, and match arms that do not rebind the accumulator) is a call that passes a `:linear` or `:affine` accumulator once, at a parameter of the same by-value struct layout (`Muro.IR.Rep.value_lay?/2`) that the callee also returns, becomes `{:inout, f, args}`, and the callee gets `inout: name`. Its value is the call's. `Muro.IR.Check` checks a loop as the fold it replaced (captures, start, and input in the enclosing scope; the body as a closed function of the loop's binders, with their grades; the stop as a `:u64` of the accumulator alone) and an in-place call as a call in tail position of the loop that owns the accumulator, passing it once at the callee's `inout` parameter. `Muro.IR.Eval` runs the body once per octet, one unit of fuel each as the step call spent, and leaves the loop when the stop is `1`.

`Muro.Emit.C` runs the pass after `Muro.IR.Share`. A fold is a `while` over the slice with the step body inline; the octet and the rest are declared only when the body reads them, a body that returns the accumulator assigns nothing, and the early exit is the same `break`. An in-place call passes the accumulator's address to `muro__io_N`, the run's twin that writes its result through that pointer after every read of the old value. No `muro__step_N` fold function is emitted, so the HTTP step book no longer calls a step that takes and returns `HSt` by value on every octet: `scan` calls `stepB`'s twin on `&acc`.

Only C changed. Every Rust, Zig, JavaScript, assembly, Elixir, OTP, MBI, and C outline output of `examples`, `test/fixtures`, `lib/muro/std`, and `test/http_step` (118 emittable books) hashes the same before and after. The C of the seven books with a fold changed; every C book still compiles with `cc -std=c11 -O2 -Wall -Wextra` with the same warnings as before.

### Tests

- `test/muro_ir_loop_test.exs`: the inlined step and its captures, the loop exit, nested folds, in-place eligibility (by-value struct, boxed, `:reuse`, rebound, or doubled accumulator, no book), `Muro.IR.Check` on the loop image of every corpus book and the HTTP step book (default, Share, and A-normal images) and its refusal of malformed loops and in-place calls, `Muro.IR.Eval` against the fold image (and the fuel the exit saves), and C compiled with `-Wall -Wextra -Werror` agreeing with `Muro.IR.Eval` on a by-value struct accumulator, an early exit, a nested fold, and a boxed accumulator.
- The pinned C images of `bytes` and `fnv_slice` (`test/fixtures/native-main`) and the `emit-examples.digest` lines of `bytes`, `fnv_slice`, and `unboxed` are the new C; every other image they pin is unchanged. `test/muro_unboxed_test.exs` reads the loop in `scan` instead of `muro__step_0`.
- The differential harness runs the loop image (`loop`, the Share image after `Muro.IR.Loop`) beside the others on the corpus, the edge values of `ir_eval_ops.muro`, and the HTTP step book, with no mismatch.

### Manual

- Extending: `Muro.IR.Loop`.

### Package

- Version 0.22.43.

## 0.22.42

A choreography keeps the order between pairs that projection drops, and a run of the whole choreography can be checked against it (#308). The order is the written order: the next legal interaction is the next one written in the global type, or one label of the choice written next, and two interactions that share no role are still taken in the order they are written. `expected` therefore names one next interaction, and a prefix and a monitor agree on one list.

`prefix name : <choreography> :=` lists interactions in the choreography's own syntax, `a -> b : label` with the payload type when it is not `Unit`, and `p chooses label`, and says the list is a legal prefix from the start. `Muro.Choreo.prefix/3` decides it. A refusal is `not enabled at start, expected <interaction>, wrote <move>`, wrapped from the second move on as `move N is not a legal continuation of <choreography> at start: …`. A position other than the start is `at <pos> is not a position of <choreography>`, and a choreography move on a session is `<session> is not a choreography`. `agda/Muro/ChoreoPrefix.agda` (`--safe`) defines the judgment `GLeg` and `accept`, proved sound and complete; the Elixir module is a mirror of `accept`, tested, not proved equal.

`--backend fsm` emits one monitor child per choreography that checks. `init/0`; `step(state, from, to, label)` for a `Unit` message and `step(state, from, to, label, value)` for any message; `choose(state, role, label)` for a choice; `expected/1` (`{:message, from, to, label, type}`, `{:choose, role, [label, ...]}`, or `:done`); `done?/1`; and `check_trace/1` and `check_trace(trace, complete: true)` over `{from, to, label}`, `{from, to, label, value}`, and `{role, label}` events. A wrong event, a bad state, or a trace that is not a list is `{:error, …}`, with `{:unexpected, step, expected, event}` naming `<file>:<line> choreography <name>: <ordinal> <interaction>`; nothing raises. A book with a choreography and no session emits the monitor alone. `session name := seen role with role in <choreography>` is emitted as a session child by `--backend fsm`, and its C and JavaScript session images step it the same way. A `seen` of a talk is still `seen is not a state machine`. A book with no choreography emits the same bytes as before. A book with a choreography and ordinary sessions gains the monitor child, so `mix muro.gen --check` reports its `kind: :fsm` target after upgrading; regenerate it with `mix muro.gen`.

A role and a choice label are atoms in the monitor, so two roles of one choreography, or two labels of one choice (nested choices included), that reach one atom spelling are refused at check, naming both: `roles front-end and front_end spell one Elixir atom`, `branches roll-out and roll_out spell one Elixir atom`.

### Tests

- `test/muro_choreo_fsm_test.exs`: role and choice-label spelling clashes, the release-plan monitor, `check_trace` (prefix, complete, a non-list trace), projections as session children, payloads and choices, bad states, a choreography-only book, a book with no choreography, alias and atom spelling, two-phase commit, the outline, and the prefix judgment (empty, partial, whole, choices, out of order, wrong label, payload, role, and choice, past the end, a session move, a position, `Muro.Choreo.prefix/3`).
- `test/muro_emit_c_session_test.exs`: `two-phase-commit.muro` and `release-plan.muro` emit as state machines and C session images.
- `test/muro_emit_js_session_test.exs`: the `seen` sessions of `two-phase-commit.muro` and `release-plan.muro` are JavaScript steppers, and they follow the state machine's trace.
- `test/muro_emit_reserve_test.exs`: the monitor's `muro_fsm_g_done?` and `muro_fsm_g_node?` helpers are host names a run cannot take.
- `test/fixtures/emit-examples.digest`: `release-plan.muro`, and the session images of `two-phase-commit.muro`.

### Manual

- Choreography: the written order, a legal prefix, and the monitor. State machines: a choreography. Grammar, Sessions, Examples (`release-plan.muro`), and For agents.

### Package

- Version 0.22.42.

## 0.22.41

`Muro.IR.Rep` resolves each data type of a book once. A type whose constructors have no live field is `{:enum, ctors}`, including an all-nullary `unboxed data`. Other `unboxed data` is `{:value, [{ctor, fields}]}`, a struct passed by value. Everything else is `{:boxed, [{ctor, fields}]}`, a heap tag plus fields. A field is `{name, layout, :live | :erased}` in telescope order. `Muro.Emit.C` reads its enum, by-value, and pointer choices from `Muro.IR.Rep` and no longer classifies a type itself (`enum_scalar?`, `unboxed?`, `type_layout`, and the by-value struct order moved there). The `c:unboxed` rules are in the same module: a by-value struct as a pair half, a stream seed, or a stream capture (`value_lay?/2`, which C reads; Rust and Zig keep their own pair and stream checks), and an `Opt` of declared `unboxed data` (`refuse_unboxed_opt/2`, which `Muro.Emit.refuse_unboxed_opt/2` now calls for C, Rust, and Zig). `value_opt_payload?/2` tells C when an option typedef holds a by-value struct. `Muro.IR.Rep.check/2` applies `refuse_unboxed_opt/2`, then `value_lay?/2` to every pair half, stream seed, and stream capture of an image, without emitting, and agrees with C on every C book of the corpus.

Emitted bytes did not change. Every C output (plain, `c_prefix:`, `share: false`, and the outline), Rust, Zig, and JavaScript output of `examples`, `test/fixtures`, `lib/muro/std`, and `test/http_step` (848 outputs over 140 books, refusal reasons included) hashes the same before and after.

`Muro.IR.Anf.funs/2` puts an image in A-normal form. Every operand of a call, a constructor, a word operation, a pair, `su`, `uncons`, a closure application, a string or bytes primitive, a stream or fold, and every `match` and `letp` scrutinee is a variable or a literal. A non-atomic operand is bound by a fresh `let` in `Muro.IR.Eval`'s order (stream captures before the seed), so values, `abort`, and fuel do not change. A `let` of a `let` is flattened, and a `match` in operand position is bound by a `let`, so no continuation is copied. Binders are unique per function; a fresh name contains `%`. A fresh `let` takes the layout `Muro.IR.Check` infers; a scrutinee is `:affine`, as a non-variable scrutinee is there, and another operand is `:reuse` unless its value mentions a `:linear` or `:affine` variable, `:linear` otherwise. `violations/1`, `anf?/1`, and `unique_binders?/1` are the structural checks. No emitter reads A-normal form yet. `Muro.IR.Check` exposes the layout inference, restricted-variable, and arm-environment helpers the pass shares with it.

### Tests

- `test/muro_ir_rep_test.exs`: classification and field metadata, the predicates C reads, `c:unboxed` parity with C on pair, stream, and `Opt` books, and `Muro.IR.Rep.check/2` against C on every C book of the corpus and the HTTP step book.
- `test/muro_ir_anf_test.exs`: binding order, renaming, flattening, stream order, grades, a reusable position still refusing a linear operand, and every image of the corpus and the HTTP step book (default, Share, closures, closures Share; 328 images): the `Muro.IR.Check` verdict is the same after A-normal form, the result is in A-normal form with unique binders, and every closed run evaluates the same.
- The differential harness runs each image in A-normal form (`anf`, `anf_shared`, `anf_closures`) beside the image it came from: 4,940 corpus cases over 1,235 runs, 8,130 edge-value cases of `ir_eval_ops.muro`, and the HTTP step book, with no mismatch. A closure an A-normal image returns agrees by shape.

### Manual

- Extending: `Muro.IR.Rep` and `Muro.IR.Anf`.

### Package

- Version 0.22.41.

## 0.22.40

`Muro.IR.Eval` is a call-by-value interpreter of a `Muro.IR` image. `call/4` runs one function on argument values and returns `{:ok, value}` or `{:error, reason}`; `eval/4` evaluates a term under an environment, `take/4` reads the first heads of a stream, and `apply_value/4` applies a closure. It reads every image `Muro.IR` produces: the default image of `Muro.IR.elaborate/2`, that image after `Muro.IR.Share.funs/2`, and the closures image (`{:lam, ...}`, `{:appv, ...}`, typed matches). Values are `{:nat, n}`, `:tt`, `{:word, k, residue}`, `true`/`false`, `{:some, v}`/`:none`, `{:str, utf8}`, `{:bytes, bin}`, `{:pair, a, b}`, `{:con, data, ctor, live_fields}` (an atom is `{:con, "Atom", name, []}`), `{:stream, step, caps, seed}`, `{:clo, env, x, body}`, and `:erased` for an erased constructor field's `let`. Every call, closure application, stream `uncons`, and `bfold` octet spends one unit of fuel (default 1,000,000), so a run that does not stop ends in `{:error, :out_of_fuel}`. Other errors are `:abort`, `{:unbound, x}`, `{:unknown_fun, f}`, `{:arity, f, want, got}`, `{:no_arm, v}`, `{:type, want, v}`, `{:stuck_word, op, args}`, and `{:unknown_term, t}`. A word operation is handed to `Muro.Word.step/2` on the literal terms of its argument values, so wrapping, signed order, total shifts, checked arithmetic, and division by zero are the checker's own reductions. Strings and bytes use `Muro.Print.scalar_count/1` and `Muro.Bytes`. A generated fold or stream step is looked up apart from source runs, as in `Muro.IR.Share`. `sliceUncons` is the book's `Maybe` (`just (octet, rest)` or `nothing`).

`Muro.IR.Eval.Ref` is the bridge to `Muro.Check.normalize/3`. `of_normal/2` reads a closed normal form as an `Eval` value, dropping erased constructor fields as elaboration does; a λ, a stream, or a stuck term is `{:error, {:not_value, t}}`. A word literal is read as its residue. `to_term/3` (`filler` defaults to `:one`) writes a first-order value back as a closed de Bruijn term.

No emitter changed. Emitted bytes for every backend are the same.

`Muro.IR.Check` infers the result layout of a word term from its operation, as `Muro.IR` does, instead of the word kind: checked add/sub/mul, `div`, `rem`, and `some` give `{:opt, k}`, comparisons and `true`/`false` give `:wbool`, `toNat` gives `:nat`, and a bare `none` gives `{:opt, :opaque}`, as `Muro.IR` writes it, which agrees with any option layout and with no other. A run that returns `addc x y` or `eqi x y` directly no longer fails the return-layout check. The ops fixture found it.

### Tests

- `test/muro_ir_eval_test.exs`: every IR form, fuel exhaustion, closures, folds, streams, words, strings, bytes, options, pairs, atoms, data matches, error cases, and the bridge.
- `test/muro_ir_diff_test.exs`: `normalize == Eval(elaborate) == Eval(Share(elaborate)) == Eval(elaborate(closures: true))` on every run of `examples`, `test/fixtures`, and `lib/muro/std` (over 1,100 runs), on four seeded inputs each generated from the run's Π telescope (data with its parameters, type aliases, words at their edges, strings, bytes, options, pairs, atoms, and function arguments for the closures image). Each run is elaborated with only the runs it reaches, so one refused run does not drop its book. A stream result is compared on its first three heads. Every image is observed: results that stop must agree with one another and with `normalize`, so an image that runs out of fuel never hides another's wrong value; an input is skipped only when every image runs out, or when the rest agree and there is no reference. An erased parameter of an edge-value run gets one filler argument, as in generated inputs. Books that do not check and books with no elaborated run are listed in the test. One run (`vec.muro` `lookup`) never reaches a value under `normalize` because the generator does not tie its two indices.
- `test/fixtures/ir_eval_ops.muro`: one run per word operation and kind (add, sub, mul, and, or, xor, checked add/sub/mul, div, rem, eq, lt, le, not, shl, shr, `toK`, `toNat`, every cast) and per string, bytes, option, and pair operation, compared on every combination of edge values (over 8,000 cases).
- `test/muro_ir_http_diff_test.exs`: the HTTP step book of `doctorcorral/muro-http` (`priv/muro/http/step.muro` and `request.muro` at 1050ea3, evidence removed, runs and data verbatim) under `test/http_step`. `step0` and `stepFact` on HTTP request bytes from every phase and fact, and every closed run of the book, agree with `normalize` on all three images. Four closed runs that read 16 KiB buffers compare the images with one another.

### Manual

- Extending: `Muro.IR.Eval` and `Muro.IR.Eval.Ref`.

### Package

- Version 0.22.40.

## 0.22.39

`Muro.IR` now carries a live grade (`:linear`, `:affine`, or `:reuse`) on every parameter and `let`, taken from `Muro.Grade.kernel_qty/1`. A binder whose quantity is erased (`:erased`, or a grade pair whose compute grade is 0) is dropped and does not appear as a live parameter. `Muro.IR.Share` preserves those grades through CSE, inlining, and known-scrutinee pruning: a hoisted let is `:reuse`, and `relax_fun/1` downgrades an unused `:linear` binder (a body let, or a parameter whose only use was a dropped let after inlining or a prune) to `:affine`. `Muro.IR.Check` treats `:abort` as bottom for path-grade joins, so a linear binder used on every live arm still checks after Share rewrites a dead arm to `:abort`; uses that already happened on that path still count. Match-arm field grades come from the constructor telescope and fold-step parameters from `peel_fold`, so a linear or affine field or fold binder is accounted. Closures charge captures at formation, as in `Muro.Grade`; a `:reuse` binding, argument, or constructor field may not mention a linear or affine variable. `letp` binders are `:affine`. A `suc` or `wsome` predecessor takes `pred_qty` from the scrutinee (`:reuse` under a `:reuse` variable). Without a book, constructor field grades are not defaulted to `:reuse`. Closures applications check the argument layout and reuse-capture; atom matches are exhaustive on `:atom`; Share freshens λ and typed-match binders, relaxes unused linear λ parameters, and Check guards reuse fold/stream captures. The C, Rust, Zig, JavaScript, and assembly emitters ignore the grade, so emitted bytes are unchanged.

`Muro.IR.Check.check/2` validates a closed-run image after elaboration or Share: well-scopedness, layout and call/constructor arity, no erased survivors in live positions, grade accounting along paths (excluding unreachable `:abort` arms), arm exhaustiveness when a book is given, that missing grades are refused rather than defaulted, and that closure forms appear only in the closures image. The Agda mirror in `agda/Muro/IR.agda` adds `IRGrade` (`linearG`, `affineG`, `reuseG`) on `Let` and `Fun.params`. Agda `Qty` has no linear constructor, so `qtyGrade` cannot produce `linearG` from a `Qty`; `linearG` is there so a hand-written Agda image can represent it. The `refl` agreement examples stay under `--safe`.

### Manual

- Extending: a live parameter is `{name, layout, grade}` and a let is `{:let, name, layout, grade, val, body}`. `Muro.IR.Check` is the checker for that image.

### Package

- Version 0.22.39.

## 0.22.38

The synthesizer's memory budget measures growth of the walk's process, not `:erlang.memory(:total)`. A parallel ExUnit case, or any other process in the same VM, could take the VM total more than 512 MiB past the start of a walk that itself considered only a few hundred programs, and the walk would stop with `memory budget`. The sample is now `Process.info(self(), :memory)` minus the process total at the start of the walk. The bound is still 512 MiB, still a soft sample of current growth, and the report still names `memory budget`.

### Manual

- Synth: the memory budget samples this process, not the VM total.

### Package

- Version 0.22.38.

## 0.22.37

The Elixir backend truncates a `Bytes`, `Slice`, or `String` literal once it is longer than 4,096 printable bytes (`inspect/2`'s default `printable_limit`), and a non-printable one after 50 bytes (`limit`). The emitted module then contains `...` and either fails to compile or holds the wrong value. The emitter now passes `limit: :infinity` and `printable_limit: :infinity`. A test emits, compiles, and evaluates 5,000-byte printable and non-printable literals for both `Bytes` and `Slice`.

### Manual

- Elixir: a `Bytes`, `Slice`, or `String` literal of any length is written in full.

### Package

- Version 0.22.37.

## 0.22.36

The ExUnit backend emits a closed equation whose argument or result is a numeral other than `0` (#299). `level 3 ≡ high`, `twice (suc (suc 0)) ≡ 4`, `level three` with `def three : run Nat := 3`, and `twice (plus 2 1) ≡ 6` were skipped with `argument 1 normal form has no literal` or `result normal form has no literal`, while a chain of `suc` and the pytest and rust-test backends emitted them. A normalized numeral is now a `Nat`, printed as the same non-negative integer, inside constructor fields and pairs too. A rewrite left around a value is looked through, as an annotation is.

In `muro.toml` and `[package.metadata.muro]`, the `impl` of an `exunit` entry is read as an Elixir module (#300). `impl = "MyApp.Muro.Rounding"` stopped with `impl is not an alias atom`, though `module` in the same entry was already read from a string. It is now the alias of that name, so the suite's `@impl_mod` is `MyApp.Muro.Rounding`, under an entry `backend` or a top-level one. A string that is not an alias is an error that names the entry index and the value. `impl` in `muro.exs` is still an atom, and the `impl` of a `pytest` or `rust-test` entry is still a string: a Python module name or a Rust path.

`mix muro.gen` from the Mix archive finishes when loading a `.formatter.exs` plugin compiles the project's deps (#301). Compiling prunes the code path to the project's deps, which dropped the archive's ebin: the target was written, or the check passed, and then the first archive module not loaded yet failed with `UndefinedFunctionError` (`Muro.CLI.join_lines/1` or `Muro.CLI.Output.mix/1`). A CI job on a fresh checkout went red on correct files. `mix muro.gen` now puts the ebin it runs from back on the code path after loading the formatter, on success and on a raise. With muro as a dependency the ebin is a dep path and is not pruned, so nothing changes there. A test installs the test build as an archive in a fresh `MIX_ARCHIVES` and runs `mix muro.gen` and `mix muro.gen --check` in a project with no `_build` and a local plugin.

### Manual

- ExUnit: a `Nat` numeral is printed as an integer, as a chain of `suc` is.
- Committed modules: an `exunit` `impl` in `muro.toml` is a string naming an Elixir module. The archive keeps its ebin when loading a plugin compiles the deps.

### Package

- Version 0.22.36.

## 0.22.35

`muro gen` in the executable formats with a `.formatter.exs` that has `import_deps` or `plugins` (#297). The executable loads no `mix.exs`, so `Mix.Tasks.Format.formatter_for_file/2` could not resolve `import_deps`, and `muro gen` stopped with `Unknown dependency :ecto` in a Phoenix or Ecto project after `mix deps.get`. It now passes the formatter `deps_paths` from `deps/<dep>` and a plugin loader that looks in `_build/<env>/lib/*/ebin`, honouring `MIX_DEPS_PATH`, `MIX_BUILD_PATH`, `MIX_BUILD_ROOT`, and `MIX_ENV`. Those are the files `mix muro.gen` reads in the same project, so both routes write the same bytes and `--check` agrees. The executable runs in embedded mode, so the plugin's application and the built applications it lists are loaded whole. An application the executable already carries is not added from `_build`.

A dependency outside `deps/`, or a plugin that is not compiled, still stops `muro gen`. The message keeps the formatter's own line, says what the executable read, and points at the Mix archive: `mix muro.gen` loads the project. `mix muro.gen` with a loaded project is unchanged.

### Manual

- Committed modules: the executable reads `import_deps` from `deps/` and plugins from `_build/<env>/lib`, and writes the bytes `mix muro.gen` writes.
- The executable: a `.formatter.exs` with `import_deps` or `plugins` works without `mix.exs`.

### Package

- Version 0.22.35.

## 0.22.34

The C backend emits an all-nullary data type as the tag enum, passed by value. `Bool` is `typedef enum muro__tag_Bool { muro__tag_Bool_true_k = 0, muro__tag_Bool_false_k = 1 } Bool`. A match on that type is `switch` on the tag itself, not a pointer to a tagged struct. A constructor of that type is the enumerator and does not allocate. `true` is tag 0, so a C `if (b)` is not a test for `true`.

A type that also has a fieldful constructor is unchanged: a fieldless constructor is still a static object, and a fieldful constructor still allocates. `unboxed data` with fields is still a struct returned by value. An all-nullary `unboxed data` type is the same enum.

A pair, a stream seed, or an environment may store an all-nullary value by packing the tag in a pointer word. An `Opt` of all-nullary data stores the tag in `val` by value. An `Opt` of an unboxed struct is still `c:unboxed`. Hosts that took a pointer to an all-nullary type (`Bool *`, or any other fieldless enum) and read `b->muro__field_tag`, or used `if (b)` / `!b` as a presence test, need to compare the value to the enumerator. Tag 0 is a real constructor, not a null pointer. The checked term is unchanged. `enum_scalar?` looks only at the constructor telescope, so mutually referenced boxed types cannot loop. A session field whose slot is already the enum type is loaded without packing through `uintptr_t`.

On muro-http's book server (4 workers, epoll, keep-alive), a GET falls from 20,688 to 14,952 instructions per request (~171k req/s from ~159k). A split-header GET falls from 22,554 to 18,906, and a late-body POST from 26,439 to 18,812. `stepB` is smaller (924 B from 1,098 B) but still a call from `scan` at `-O2`.

### Manual

- Emit: an all-nullary data type is the tag enum, passed by value. A match switches on the tag. A pair or `Opt` of that type packs or stores the tag, not a pointer.
- Data: C emits all-nullary data, `unboxed data` included, as that enum.

### Package

- Version 0.22.34.

## 0.22.33

C, Rust, and Zig inline a large run when that removes a repeated fold, stream, or `uncons` from the caller's worst path, and leave it a call when the copy would not. A call that does not fold, stream, or uncons does not justify the copy, and the choice does not depend on the order the runs are listed. A match whose scrutinee is already a constructor, a word, or a comparison fixed by an enclosing arm keeps the arm that can run. Rebinding a name drops a comparison or a field that mentioned it. A match on a known pair reads the field the arm names.

A wrapper such as `framedEnd s` still shares its `scan s` with the caller. `cost: false` is the previous inlining. `spec: false` keeps every arm. Every run is still emitted. The checked term is unchanged.

On the HTTP step book, C object text at `-O2` is 149 KB when the header end is carried in the step, and 134 KB on the previous step. The previous inlining was 205 KB and 174 KB.

### Manual

- Emit: a large run is inlined when that removes a repeated fold from the caller's worst path. A known scrutinee drops the arms that cannot run. Rebinding a name drops a comparison or a field that mentioned it. A match on a known pair reads the field the arm names.

### Package

- Version 0.22.33.

## 0.22.32

Agda `Check.checkBranches` asks a clash arm to bind its constructor's fields, as Elixir `branch_arity` does (follow-up to #291).

A constructor whose target indices clash with the scrutinee's still has its arm consumed unchecked, but the arm must now open with at least one λ per field of the constructor's telescope at the parameters (`Env.armLams` at `piCount rest`, Elixir `ar == pi_count(rest)`). Before, any term was accepted there, so `varUses` could peel the wrong binders off a short clash arm. `Muro.Soundness` takes the extra guard; ⊢ and ⊨ are unchanged, since a clash arm is not typed. `Muro.ExampleVec` checks a clash arm with its three field λs and refuses one without.

`--safe` is unchanged: no postulates, no `TERMINATING`.

### Manual

- Extending: the ⊢ and ⊨ bullets state the `mData` arity premise (`ars ≡ ctorFieldArities d`), and the `Check` bullet says a clash arm must bind its fields.

### Package

- Version 0.22.32.

## 0.22.31

C, Rust, and Zig compute a repeated pure call once.

`Muro.IR.Share` runs after `Muro.IR.elaborate/1` and before those emitters print. A call that every path through a term evaluates, and that appears there more than once, is bound once at the top of that term; a call only some paths make is not moved above the branch. An arm that aborts counts as a path, so a call the other arms make is not bound above a match with such an arm. A call of a run that folds, or that calls one that does, is first inlined under fresh names when that exposes such a repeated call in the caller's own names (a name the caller binds once, so a shadowed name is not the caller's), so wrappers such as `framedEnd s = framedEndSt (scan s) s` share their `scan s` with the caller's. Inlining grows the whole image by at most twice its own size (`grow_max:`), counted before any hoist, so inlining at most triples it; that budget counts inlining only, not the `let` a hoist adds. Runs draw on it smallest growth first, then by name, so which runs inline does not depend on the order runs are listed; a run past what is left is shared as elaborated. A run that fits keeps its inlined body only when some hoist took place in it and its worst path does no more heavy work (folds, streams, and `uncons`, counted through each call) than the elaborated body shared as `inline: false` shares it; otherwise it is shared as elaborated and draws nothing. A generated fold or stream step is never inlined into and draws nothing on the budget. The inlining memo is keyed by the runs it may still inline, so each inlined body does not depend on that order either. C, Rust, and Zig pass `share:`, `inline:`, `inline_max:`, and `grow_max:` through. A run with nothing to share prints as before. Every run is still emitted with the same signature. The emitted program computes the checked term; only the number of times a pure call runs changes. Elixir and OTP emit from the checked term, not this image, and do not take the pass yet.

A C fold whose step returns its accumulator unchanged once a test on that accumulator holds stops at that octet. muro-http's `scan` no longer walks a pipelined tail or a body once the header block is done.

On muro-http's step book (`c/muro-hello-book`, 4 workers, keep-alive GET), the header scans per request go from 11 to 3 and the `crlfEnd` folds from 19 to 5, and throughput at -O2 goes from about 62k to about 129k requests per second (the handwritten `c/step.c` server is about 239k). `step_slice.c` grows from 420 KB to 636 KB, and its object text from 146 KB to 220 KB. `c/test_step_slice` still agrees with `c/step.c`.

### Manual

- Emit: Shared calls. C fold early stop.

### Package

- Version 0.22.31.

## 0.22.30

`muro skills add` now writes a short agent index and a set of skill files, generated from marked sections of the manual.

The command still splices a delimited block into `AGENTS.md`, and into `CLAUDE.md` only when that file already exists. It never creates `CLAUDE.md`. The block is now an index of under 8 KiB: the wall, the project's commands (including `synth`, `fill`, `mutate`, `deps.get`, and `--fuel`), every emit backend, the running version, and pointers to the skills. The skills themselves live under `.agents/skills/muro-book`, `muro-check`, `muro-emit`, `muro-gen`, `muro-synth`, and `muro-contracts`. Each `SKILL.md` is distilled from the manual at compile time, so there is no second hand-maintained tree. The files are self-contained, link to https://muro-lang.dev/docs, and ship three small example books (`half_ok.muro`, `nats.muro`, `meet.muro`) under the book skill. The synth skill states that the synthesized PredProg is itself the certified term, never the Finder's ranking. The command does not write `.cursor/skills` or `.claude/skills`. A rerun is byte-identical. Skill frontmatter quotes every description, so a colon in the text is valid YAML.

`muro init --backend` now accepts `otp` and `mbi`, and a manifest may use those names as the top-level `backend` or as a module `kind`. An `:otp` entry is a `.ex` target and may omit the module. An `:mbi` entry is a `.mbi` image, written without a gen header.

### Package

- Version 0.22.30.

## 0.22.29

Agda `Check.whnf` shares a reusable beta argument the same way Elixir `whnf_app` does (Option 1 of #283).

When the remaining fuel is greater than 1, the binder is reusable (`reuse`), and the body mentions that binder at least twice on one path, the argument is reduced once, one fuel below the body, and that value is substituted. Affine and erased binders, and a beta whose remaining fuel is 1, stay call-by-name. Motives of `mData`, `mNat`, `mEmp`, and `mUnit` are not counted; a rewrite motive is; arms take the maximum, not the sum. A mention in the scrutinee and a mention in an arm sit on one path, so those counts are added and capped at two, matching Elixir `cap`. Field types on an `mData` arm are not a mention: Agda carries each constructor's arity on the match and skips exactly that many leading λs, then counts the body at the shifted index, the same as Elixir `var_uses(x + ar, b, 0)`. The checker, ⊢, and ⊨ require that arity list to equal the constructors' field counts (leading Πs of each constructor type after the data type's parameters). A λ that belongs to the arm body (for example when the motive returns a Π) is not skipped, so a mention in its domain counts.

The weak-head relation `⟶` stays call-by-name. A sharing result is still a `⇛*` reduct (`⇛*-inst`) and is convertible (`≈`). `whnf-sound` now concludes `t ≈ u` (and `Frag u`) rather than `t ⟶* u`. `whnf-agree` says a call-by-name `⟶*` reduct and a sharing `whnf` result convert when both exist. The well-founded fuel recursion and the `abstract` wrappers on `whnf-sound` and `whnf-red` keep `Conv` and `Views` from unfolding that recursion into `Soundness`.

`--safe` is unchanged: no postulates, no `TERMINATING`.

### Manual

- Extending: reusable beta sharing in `Check.whnf`, `whnf-sound` in `≈`, and `whnf-agree`.

### Package

- Version 0.22.29.

## 0.22.28

Generated synthesis books no longer use fixed binders that can shadow an environment name.

`eval-feature` and the compiled `PredProg` evaluator used to bind their Carrier argument as `c`, and certificate and helper code used `x`, `y`, `z`, `s`, `i`, `u`, and the other short names a user's action, state, feature, or constructor might already have. An environment with an action named `c` then rendered terms such as `step c c`, and the book failed to check. The synthesizer now builds a reserved set from the loaded environment and freshened identifiers (`c-2`, `c-3`, ...) that cannot collide with a reserved name or with one that only shares a prefix. Nested and dynamic binders (`k0`, `rk0`, `e0`, `act`, `car`, and the rest) use that same reserved set, including during `Book.render`'s bind step (so Reach, exhaust, and cover_match see environment names before they allocate), and the list-equality names `i` and `u` are preferred spellings in the standard table. The stock evaluator is used only when every preferred spelling is still free. `Book.alloc` freshens against the union of the local set and the process reserved set, so a Feature named `rk0` cannot reuse the Reach binder `rk0-2`. Fixtures whose actions or constructors include `c`, `i`, `u`, `k0`, and `rk0` still synthesize a certified `PredProg` whose generated book checks.

### Package

- Version 0.22.28.

## 0.22.27

A stem column whose truth vector duplicates an earlier test stays in the family that `selfp` and `otherp` read.

The cover filter still drops a constant test, and the version-space walk still keeps one atom per truth vector, so synthesis does not enumerate a later column as a second feature test. That later column remains a column of its stem. `selfp stem a` is that action's test, even when the test agrees with an earlier one. `otherp stem a` is the disjunction of the same stem at every other action, including an action whose column was the same vector. The generated book declares that test, and `stem-at` reads it rather than `false`. Elixir `Synth.eval` and the checked `PredProg` agree. A constant column is still false. Four queens still keeps the same four size-4 programs and 454 distinct signatures. The walk considers 11226 programs, because those atoms now read every non-constant stem column.

### Manual

- Synthesis: a duplicate stem column remains a column of `selfp` and `otherp`. The walk keeps one atom per vector.

### Package

- Version 0.22.27.

## 0.22.26

A keyed family can state `in order` or `dense`.

`contract slots : in order` narrows the arrivals the checker explores: an earlier creation index does not arrive after a later one of that key is already present. `contract slots : dense` narrows them so an index does not arrive while a smaller index of that key is still absent. A script that creates an index late, or that leaves a gap, is refused. A contract set that leaves no arrival is refused, and so is a contract that removes every run a formula's premise needs. `skip` after the entry drops the run-time check and still narrows the graph.

The dispatcher checks by default. A late arrival is `{:error, {:contract, :in_order, key, index}}`. A gap is `{:error, {:contract, :dense, key, index}}`. `check_trace` reports the same reason. Under `in order` the dispatcher keeps a waterline per key, `{seen, prefix}`, and does not keep a growing set of departed indices. `may redeliver` and `idempotent init` are unchanged. A book with no contract emits the same dispatcher as 0.22.24.

A temporal formula may say `relies in order` or `relies dense`. When it holds, the checker prints its count and then `<name>: depends on contract in order`, or `dense`. A formula that does not say `relies` does not. `dedupe` is still not in this version.

The arrival-sequence hypothesis is in `agda/Muro/Family.agda`. The wall is unchanged. `examples/keyed-slots.muro` stays 171649 reachable states and 729184 transitions. `examples/keyed-commands.muro` stays 370 reachable states and 835 transitions.

### Manual

- Grammar, State machines, Sessions, Temporal, Limits, and The wall: `in order`, `dense`, the waterline, and the line a formula prints when it relies on one of them.

### Package

- Version 0.22.26.

## 0.22.25

The six library `Nat` runs that Elixir emits as integer operations (`pred` and `plus` from the prelude, `max`, `min`, and `minus` from `std:le.muro`, and `compare` from `std:ord.muro`) are pinned to their clause-for-clause transcription in `agda/Muro/NatPrim.agda`. `Muro.Emit.NatPrim` hashes the de Bruijn type and body of each bundled definition and compares that digest with a recorded pin when the library is loaded. A change to the type or the body fails the pin, names the definition, and points at `agda/Muro/NatPrim.agda`, so the transcription and the proof are updated together. A file that redefines one of those names, or a mutant of its body, is still not swapped and keeps the emitted recursion. The remaining trust is that Elixir integer arithmetic is ℤ arithmetic, and that the emitted function is guarded to take only non-negative integers.

### Manual

- Emit: the library `Nat` operations are pinned to `agda/Muro/NatPrim.agda`.

### Package

- Version 0.22.25.

## 0.22.24

A keyed family can say that a message may be delivered again, and a book can state that opening the same `init` twice is harmless.

`may redeliver` follows the kind, before the rules: `family slots : slot per key of Event may redeliver`. The family graph gains one step on every reachable state. That step delivers a message again and stays in the state. The number of states is unchanged. The number of transitions grows by one per state. `always` is the same states. `eventually` and `leads_to` hold only when they still hold if that step is taken forever. The checker prints the mark on the family line. It does not print the mark as `depends on`. The generated dispatcher is unchanged. `examples/keyed-slots.muro` stays 171649 reachable states and 729184 transitions. `examples/keyed-commands.muro` stays 370 reachable states and 835 transitions. `agda/Muro/Family.agda` is unchanged.

`contract slots : idempotent init` states that a repeat of `init` which opens is harmless. The dispatcher still checks, and that repeat is `{:error, {:contract, :idempotent_init, key, index}}`. `check_trace` reports the same reason. `contract slots : idempotent init skip` does not catch it: an `init` the departed record or the floor would have refused opens a new row. A live row of the same index stays `{:error, {:duplicate, key, index}}`, so one index is never two live rows. A signal is unchanged. The accepted repeat is a new opening. A book with no contract emits the same dispatcher as 0.22.22.

A temporal formula over that family may say `relies idempotent init`. When the formula holds, the checker prints its count and then `<name>: depends on contract idempotent init`. A formula that does not say `relies` does not. A formula cannot rely on a contract the family did not declare, and it cannot rely on `may redeliver`. A second `contract` of the same family and entry is refused, including when one comes from an import and when one is `skip` and the other is not. `in order`, `dense`, and `dedupe` are refused: they are not in this version. A contract is not an axiom. A run that reaches an axiom is still refused.

### Manual

- Grammar, State machines, Sessions, Temporal, Limits, and The wall: the mark, the contract, and the line a formula prints when it relies on `idempotent init`.

### Package

- Version 0.22.24.

## 0.22.23

A definition's descent block is the strongly connected component of the call graph, computed once for the book. The block is the same set as before: a definition is in it when each can reach the other. The old walk re-explored every path, so a run whose body only calls a wide chain of other runs spent seconds deciding that its block is itself. Affine and linear arguments stay call-by-name.

### Package

- Version 0.22.23.

## 0.22.22

`skip_below(state, index)` is a host call on a keyed family's dispatcher and on `Muro.Family.Step`. The host promises that nothing at or below `index` arrives again, for any key. The state keeps one integer `floor`, initially `-1`. A call with `index <= floor` returns `{:ok, state}` and the same state. An index that is not a non-negative integer is `{:error, {:index, index}}`. `arrive` of an index at or below the floor is `{:error, {:departed, key, index}}`, for `init` and for a signal, including a first arrival this child has never seen. That refusal is the host's promise, and it is the one way this call refuses a legitimate arrival.

On `skip_below` the floor rises. Gap entries at or below the floor are dropped. A prefix below the floor is raised to the floor, and `P` then advances while `P + 1` is in `S`. A key that then holds nothing strictly above the floor loses its record. A later departure above the floor folds from `max(P, floor)`. A departure at or below the floor writes nothing. A live row at or below the floor stays live and leaves by `resolved` or `withdraw` as it does today. `skip` of an index at or below the floor is a no-op after the live-row check. That no-op, and `skip_below` at or below the floor, do not read or validate the per-key departed record; a malformed record is reported by the next call that reads it. `drop_key` is unchanged and does not move the floor.

Above the floor the prefix and the gap set stay exact. While `floor` stays `-1`, memory is the 0.22.20 bound. After `skip_below`, memory is `O(keys with a departure above the floor + gap entries above the floor)`. `skip_below` above the floor walks every key's departed record, O(keys) per call, so a host calls it periodically, not on every event. A global sequence, such as a shared nextval, can keep that bound by calling `skip_below` with the low-water mark. `new/0` starts at `-1`, so a host that restarts has lost the record. Before replaying it can call `skip_below` with a persisted low-water mark, the greatest creation index such that every index at or below it has left, so a redelivery at or below that mark is refused. The persisted number must be that mark, not the highest finished index: when work finishes out of order, the highest finished index can sit above an unfinished one, and that index's redelivery would be refused as departed.

The floor sits outside `agda/Muro/Family.agda`, as the departed guard does. Refusing an arrival only removes runs, so `no-overtake` and the proved hold rules still hold. The family graph is unchanged. `examples/keyed-slots.muro` stays 171649 reachable states and 729184 transitions. `examples/keyed-commands.muro` stays 370 reachable states and 835 transitions. `skip_below` is a host step. It is not an edge of that script. `check_trace` takes `{:skip_below, index}`.

**Breaking:** `new/0` stores `floor`. A state from 0.22.20 or 0.22.21, `%{n, by, id, departed}` with no `floor`, is `{:error, {:state, state}}`. Regenerate every committed fsm module that emits a keyed family. `Muro.Family.Step` treats a missing `floor` as `-1`, as it treats a missing `departed` map.

In `Muro.Family.Step`, `skip_below` on a state with no `floor` stores the new floor. A present `floor` that is not an integer at least `-1` is `{:error, {:state, state}}` from `arrive`, `resolve`, `withdraw`, and `skip_below`, and `departed?/3` fails to match on it, as it does on a departed record that is not `{P, S}`.

### Manual

- Limits, State machines, Temporal, and Emit: `skip_below`, the floor, the compaction, the restart low-water mark, the cost of a call, and the memory bound. The floor only refuses arrivals, so the family-graph counts stay the check of the generated dispatcher.

### Package

- Version 0.22.22.

## 0.22.21

`sliceFold` and `bytesFold` reduce each accumulator field the next step reads, before the next octet, sixteen constructors deep. That field is a constructor argument, one side of a pair, or the payload of `wsome`. `wtrue` and `wfalse` are the same walk. A field the step does not read stays as the step returned it. A step the checker cannot read that way still reduces every field. A reusable argument mentioned at least twice on one path is reduced once, one fuel below the body, and each mention sees that value. A match motive is not a mention, and the count is the most one arm mentions. Affine, linear, and erased arguments stay call-by-name. `whnf` fuel is a depth bound: each sub-reduction starts one lower, and nothing is handed back. Sharing, and reducing a field the next step reads, can change which checks finish under a given fuel. The equations are unchanged. A transfer-encoding scan that rebuilt a constructor field on every matching byte, and an `Expect` comparison that rebuilt a trimmed slice on every byte, spent minutes on one `refl`. The same scans now reduce with the buffer.

### Manual

- Terms: a fold reduces the accumulator fields the next step reads, sixteen deep.
- Terms: a reusable argument mentioned twice on one path is reduced once, one fuel below the body.
- Limits: `whnf` fuel is a per-path depth bound.

### Package

- Version 0.22.21.

## 0.22.20

A keyed family's dispatcher refuses a second arrival of a creation index that has left. Per key it keeps a departed prefix `P` and a set `S` of creation indices strictly above `P`. Creation indices are non-negative integers. `P` starts at `-1`, the predecessor of the first index, and a key with no departures has no record. `finish` with `:resolve`, `resolved`, and `withdraw` add the index to `S` when it is above `P`, then advance `P` while `P + 1` is in `S` and drop that index from `S`. `arrive` of an index at or below `P`, or of an index in `S`, is `{:error, {:departed, key, index}}`, for `init` and for a signal. An earlier index that has not arrived still opens after a later index of the same key has left. A different key has its own record. A new index of the same key is accepted. The record is exact. Memory is `O(departed instances)` per key in general. `P` advances only when creation indices are dense per key, or when holes are `skip`ped; only then is the bound `O(keys + permanent gaps)`. A global sequence, such as a shared nextval, leaves a gap at every index that belongs to another key, so `P` does not advance and `S` grows with every finished instance of that key. A gap that later arrives and then departs folds into `P`, and `S` shrinks. `S` keeps an index the host never delivers.

`skip(state, key, index)` marks an index departed without opening it, so a hole the host will not fill can fold. `drop_key(state, key)` deletes that key's record when the key has no live row. After `drop_key`, an arrival of an index that had departed is a first arrival. That is the repeat this call stops catching. A key the host does not drop, and whose gaps never close and are not skipped, keeps its set.

`resolved` of an id that has left is still `{:error, {:unknown, id}}`. `withdraw` still tells an id that has left from an id this child never returned. `:rerun` does not record a departure. The departed prefix and gap set are the dispatcher's memory. They are not a field of `agda/Muro/Family.agda`. `Muro.Family.Step.arrive` refuses an index that memory records. Agda `arriveTo` accepts an index that is absent from the live rows. `no-overtake`, `no-starve`, `held while earlier unresolved`, `held while any unresolved`, `earlier_resolved`, and `withdraw` are unchanged. The family graph is unchanged. `examples/keyed-slots.muro` stays 171649 reachable states and 729184 transitions. `examples/keyed-commands.muro` stays 370 reachable states and 835 transitions. `withdraw`, `skip`, and `drop_key` are host steps. They are not edges of that script.

**Breaking:** `arrive` of a creation index that has left is `{:error, {:departed, key, index}}`. A 0.22.19 dispatcher started that index again. `new/0` stores `departed`. A state from 0.22.19, `%{n, by, id}` with no `departed` map, is `{:error, {:state, state}}`. Regenerate every committed fsm module that emits a keyed family. `drop_key` forgets a finished key on purpose: a later arrival of an index that key had departed is a first arrival.

### Manual

- Limits, State machines, Temporal, and Emit: the departed prefix and gap set, `skip`, `drop_key`, and the memory bound: exact, `O(departed instances)` per key in general, and `O(keys + permanent gaps)` only when indices are dense per key or holes are skipped. `resolved` of a left id stays unknown. The family-graph counts stay the check of the generated dispatcher.

### Package

- Version 0.22.20.

## 0.22.19

GitHub counts `.muro` files in language statistics without labeling them as another language. `.gitattributes` sets `linguist-detectable` and does not set `linguist-language`. A Linguist grammar for muro highlighting is later work.

### Repository

- `.gitattributes`: `*.muro linguist-detectable`.

### Package

- Version 0.22.19.

## 0.22.18

The manual has a design for hybrid reals: a computable `Real` in `run`, a classical `CReal` in evidence and spec, and an erased bridge. The library books are not written yet.

### Manual

- Reals: the representation, the axioms, the elimination form of the existence theorems, and the direction of the cut.

### Package

- Version 0.22.18.

## 0.22.17

The manual states what an axiom may prove and what `mix muro.check` prints. A reached `spec` or `evidence` that depends on an axiom is a line. A `run` that reaches an axiom is refused, and it is not emitted. `std:classical.muro` remains the book that declares `LEM` and proves `dne`.

`examples/drinker.muro` is the drinker paradox. In an inhabited domain, some element is such that if it satisfies the predicate, every element does. The inhabitant and the spelling of "everyone" are hypotheses. `LEM` is the only axiom. The proof does not choose the element. A run that reaches it is refused.

### Manual

- The wall, the library, and For agents: an axiom, the depends-line of the entry file, and the refusal of a run that reaches one. Terms, Either, and the agent notes point there.
- Examples: `examples/drinker.muro`. The inhabitant and the spelling of "everyone" are hypotheses. `LEM` is the only axiom.

### Package

- Version 0.22.17.

## 0.22.16

An axiom is a declaration with a type and no body. The type is evidence. A `?` is still an unsolved goal.

`std:classical.muro` declares `LEM`, excluded middle at `Type`, and proves `dne` from it. The same import works from a Hex package, from the self-contained executable, and from a checkout. That import declares `Either`, `left`, and `right`. A book that imports it does not declare them again. `mix muro.check` prints the axioms a definition the entry file reaches depends on. An imported definition the entry file does not reach is silent. A `run`, and a `run internal`, that depends on an axiom is refused, and it is not emitted.

### Manual

- Library, Terms, Grammar, The wall, Either, Limits, Extending, For agents, and Examples: `std:classical.muro`, the dependency lines of the entry file, and the refusal of a `run` or a `run internal` that reaches an axiom. `LEM` is the axiom. `dne` is the proof. A book that imports `std:classical.muro` does not declare `Either` again. `mix muro.check lib/muro/std/classical.muro` checks that book.

### Package

- Version 0.22.16.

## 0.22.15

`mix muro.emit path.muro --backend rust-test` prints one Rust test file for the book's closed equations, the same equations `--backend exunit` and `--backend pytest` collect. `mix muro.gen` writes it when an entry sets `kind: :rust_test`. Each equation is one test. A skip is a `#[test]` function marked `#[ignore]`, named in the reason, and is not dropped. A file of unsupplied `param`s is a suite.

The tests call the emitted `<stem>.rs` beside the test file. `rustc --test` accepts the two files as siblings. `--impl` and `impl:` bake another Rust path into the file. The path is fixed when the file is written. A `Nat` is `muro__from_u64`. A `Nat` that does not fit in `u64` is a skip, and so is a `Nat` above 100000: the image builds one successor per unit. Comparing a `Nat`, freeing one, and printing one walk that chain in a loop. A `Nat` of 100000 compares and is freed, and a failing compare prints the failure line and the count. `--impl` accepts `crate`, `self`, `super`, and `Self` as a path segment. Data, pairs, atoms, strings, and words print as the Rust image spells them. A function, a stream, a machine term, an erased value, and an unboxed `Opt` are skips. The Rust test suite refuses a meeting that marks a party that may fail, as the ExUnit and pytest suites do.

**Breaking:** `--backend rust` builds a pair as four fields: the two components, the comparison, and the printer. Regenerate every committed Rust module with `mix muro.gen`. A 0.22.14 image and a 0.22.15 image are not a compatible pair. `muro__pair` takes components that implement `PartialEq` and `Debug`. `muro__pair_raw` takes erased components. Both print each component. A component that implements `Debug` prints as that. A component that does not prints `..`, and the other component still prints. Two hidden components print `muro__Pair(.., ..)`. A pair equals itself. A component that implements `PartialEq` compares by that. A component that does not compares by allocation. An erased value carries the payload, that comparison, and that printer. A constructor of declared data is `pub`. `Nat` compares, frees, and prints by a loop over the successor chain. The print is the count. Declared data that reaches itself through a boxed field frees by a heap-stack loop, including two types that contain each other. When that data is comparable, comparing and printing walk that cycle on the loop. Comparing also compares the fields outside the cycle. The print is the number of nodes and those fields. A long print keeps the longest prefix that fits in 1024 bytes and ends on a character boundary, then `...`. A field that crosses that boundary contributes the bytes that fit. Two values that differ inside that prefix do not print the same text. The count includes every node, including nodes past that prefix. Comparing does not record a visited set: a value the image builds is a DAG, and a clone shares a node without making a cycle. Visiting that shared node again still compares equal. Printing records the path, and a node still on that path prints `...`. When a boxed cycle also stores itself in a pair, comparing, printing, and freeing walk that pair on the same heap stack. A cycle reached only through a pair keeps the derived `Drop`, `PartialEq`, and `Debug`. A cycle that goes out through a boxed field and back only through a pair does too. One type holds the other in a boxed field, and the other holds the first only inside a pair. The pair is not an edge of the boxed-ref graph, so neither type is in an SCC, and neither is walked on the heap stack. A deep value of either shape can overflow the stack. `Unit`, comparable declared data, `Atom`, `muro__slice`, and `muro__str` implement `PartialEq` and `Debug`. `muro__slice` and `muro__str` compare the bytes.

### Manual

- Rust tests, Emit, Closed equations as tests, Pytest, and Committed modules: the Rust test file, the value encoding, and how the implementation is chosen.

### Package

- Version 0.22.15.

## 0.22.14

`held while any unresolved` is proved for any number of keys and any number of instances, including a family that holds one kind while an earlier instance is unresolved and another while any other instance of the key is open. At most one instance held that way is open for a key. An opened instance under `held while earlier unresolved` still has every earlier instance of its key that had already arrived resolved. A held instance, of either rule, has some opened instance of its key. The host is not obliged to resolve.

`withdraw` drops a held instance and releases the same way `resolved` does. An id that has been withdrawn does not return, and it does not keep a later instance of its key held. `earlier_resolved` is that known-at-open reading for both rules, including one family that uses both. It does not hold for a kind that is never held.

A violation is still one key and two instances. It lands on the script the family graph explores for key `a` when the opened instance is held while an earlier one is unresolved and the earlier instance is never held or held the same way. Two open instances of `held while any unresolved`, and an overtake whose earlier instance is held that way, do not land on that script. One instance is not a violation.

The family graph is unchanged. `examples/keyed-slots.muro` stays 171649 reachable states and 729184 transitions. `examples/keyed-commands.muro` stays 370 reachable states and 835 transitions. Those counts check the generated dispatcher on the fixed script. They are not this proof. The program that writes the dispatcher, the meeting steps, one retry then give-up, `fail stop`, and `resolved k init` stay outside it.

### Manual

- Temporal, Limits, State machines, and Extending: `held while any unresolved`, withdrawing a held instance, and `earlier_resolved` are in the same proof. The family-graph counts stay the check of the generated dispatcher.

### Package

- Version 0.22.14.

## 0.22.13

`mix muro.synth` runs one procedure. The procedure is `traces`, the version-space search on a book's `step` and the observations that `step` supports. `--on traces` selects it. A book that defines `step` selects it when `--on` is omitted. The search is unchanged: the same candidates, the same order, the same policy book.

A book with no `step` and no observations is refused. It has nothing to synthesize against. `--on` accepts `traces` and no other value.

### Manual

- Synthesis: `--on traces`, the default, and the refusal.

### Package

- Version 0.22.13.

## 0.22.12

A keyed family holds a `signal` while an earlier instance of its key, already arrived, is unresolved. That rule is proved for any number of keys and any number of instances. An opened `signal` has every earlier instance of its key that had already arrived resolved. An instance that arrives later can still be live beside it. Arrival, resolve, and rerun keep the rule. A held `signal` opens in the step that resolves the last earlier instance of its key. Whether an instance is held depends only on its own key.

A state that breaks the rule, however many keys it has, already breaks it on one key and two instances. Those two sit on the script the family graph explores for key `a`: an `init` before a `signal`, or a `signal` before a later `signal`.

The family graph for that script is unchanged: 171649 reachable states, 729184 transitions. That search checks the generated dispatcher on the fixed script. It is a regression check of that program. It is not this proof. The program that writes the dispatcher is not proved. `init` is never held. `finish` is still `:resolve` or `:rerun`. `held while any unresolved`, withdrawing a held instance, and `earlier_resolved` stay the Elixir check.

### Manual

- Temporal, Limits, State machines, Examples, and Extending: the hold rule is proved for any number of keys. The family graph remains the check of the generated dispatcher.

### Package

- Version 0.22.12.

## 0.22.11

A family formula can name the instances created before the one that is opening. `earlier_resolved k command` is every earlier instance of that key and that kind. `resolved k command` still counts the instance that is opening, so that atom cannot state that a command opens only once every earlier command of its key has resolved. `examples/keyed-commands.muro` states the property with `earlier_resolved`, and the command is held while an earlier one is unresolved. The commands of a key open in creation order. That is not one at a time: an older command that arrives late opens beside a newer one that is running. An instance that has not arrived does not count, and neither does one that arrives while this one is still running. Giving up counts as resolved. When nothing of that key and kind is running, the atom holds.

`withdraw(state, id)` resolves a held instance without opening it, and returns the instances that this releases, the same shape as `resolved`. An open instance, one that has already left, and one the dispatcher has never returned cannot be withdrawn. `resolved` of an id that has left is still unknown. The state keeps nothing for an id that has left: ids come from one counter and are not reused, so an id below the counter that is not live has left. A later held instance of that key opens once the earlier ones are gone, the same as after a resolution. `check_trace` accepts `{:withdraw, id}` on the same rule.

`held while any unresolved` holds an instance while any other instance of the same key is open. The instance is not held by itself, and another held instance does not hold it. The dispatcher opens at most one such instance of a key, the one with the least creation index. When that release also opens an instance held behind an earlier one, the instances held by any open one stay held. An older command that arrives while a newer one of the same key is running stays held. Under `held while earlier unresolved` that older command opens. The family graph lets any openable instance open, so it holds every choice the dispatcher makes and more. Tests walk every dispatcher step under `held while any unresolved`, and under `earlier` and `any` in one family, as a run of that graph, with the same refusals.

The family graph for `examples/keyed-slots.muro` stays 171649 states and 729184 transitions. Withdrawing a held instance is a step the host takes. It is not an edge of the counted script, so a held signal is still opened by that script. `examples/keyed-commands.muro` holds its formula in 370 reachable states and 835 transitions. These checks are the family graph and the emitted dispatcher. They are not an Agda proof. `agda/Muro/Temporal.agda` is unchanged.

### Manual

- Grammar, Temporal, State machines, Limits, Examples, Emit, and Extending: `earlier_resolved`, withdrawing a held instance, and `held while any unresolved`.

### Package

- Version 0.22.11.

## 0.22.10

`mix muro.emit path.muro --backend pytest` prints one pytest module for the book's closed equations, the same equations `--backend exunit` collects. `mix muro.gen` writes it when an entry sets `kind: :pytest`. Each equation is one test. A skip is a `pytest.mark.skip` test, named in the reason, and is not dropped. A file of unsupplied `param`s is a suite, as it is for ExUnit.

The tests call a Python module the host names. The default is the file stem (`rounding.muro` calls `rounding.round`). `--impl` and `impl:` bake another module into the file. `MURO_IMPL_<STEM>` overrides that module when the tests run, and the file does not change. A `Nat` is an int. A word is an int: `U8`, `U32`, and `U64` are the residue, and `I64` is the signed value. A constructor with no fields is its name as a str. A constructor with fields is a tuple with the name first. A pair is a 2-tuple. `tt` is `None`. A string literal is a str. A bytes literal is a bytes value. A function, a stream, or a value with no Python literal is a skip.

That encoding is not injective across types. A string and a nullary constructor are both a str. A `Nat` and a `U8` are both an int. A same-type literal is sound.

`MURO_IMPL_<STEM>` folds the book stem: a hyphen becomes `_`, any other character outside `[A-Za-z0-9_]` becomes `_`, and the result is uppercased. `foo-bar.muro` and `foo_bar.muro` are both `MURO_IMPL_FOO_BAR`. `mix muro.gen` refuses a manifest whose pytest entries fold to one variable.

### Manual

- Closed equations as tests, Pytest, Emit, Committed modules, and The executable: the pytest module, the value encoding, and how the implementation is chosen.

### Package

- Version 0.22.10.

## 0.22.9

CI runs the Agda job only when it has something to check. A new `Changes` job diffs a pull request against its base with git. The Agda job runs when the pull request changes a file under `agda/`, the `Makefile`, or a file under `.github/workflows/`, and on every push to main and every manual run. On any other pull request the `Agda 2.8.0` check reports as skipped, and a required check counts a skipped job as passing. If the `Changes` job fails, Agda runs. `make agda` reads only those files, so a skipped run could not have had another result. The Agda job also waits for the Elixir job, so Elixir gets a runner first.

The Hex publish and the tag are now the `Hex and tag` job in CI, and the Publish workflow is removed. The job needs the Elixir job and runs only for a push to main, so it is queued after Elixir succeeds and never holds a runner while it waits. Before, the Publish job held one runner while it polled for the Elixir check. That check could not start while the other runner was on Agda, and the poll timed out after 25 minutes. The rest is unchanged: the publish is skipped when the version is already on Hex, it uses `HEX_API_KEY`, it pushes the annotated tag if it is missing, and the `publish-hex-main` group is on that job only. The `Binaries` job then calls the Release workflow in its own group, so the binaries never delay the publish. A push to main now gets a CI concurrency group of its own commit, so a later merge does not cancel an earlier publish. A pull request still cancels its own older run. Every job still runs on `vars.CI_RUNNER`.

### Manual

- README and Extending the kernel: when CI runs `make agda`.
- The executable, For agents, and AGENTS.md: the `Hex and tag` job in CI publishes after the Elixir job.

### Package

- Version 0.22.9.

## 0.22.8

A merge to main publishes that `mix.exs` version to Hex once the Elixir CI job on that commit is green, then pushes the annotated tag `vX.Y.Z` if it is missing. The publish does not wait for Agda or muro_visor. The publish is skipped when the version is already on Hex. A push that does not bump the version succeeds without moving an existing tag and without building the binaries. The binaries are built only when this commit published the version or created the tag, and that job does not delay the publish. `muro_visor` is not published this way: Hex stages it, and it still needs 2FA.

The repository secret `HEX_API_KEY` is required the first time a version is published. A missing secret fails the publish job with a clear error and does not print the key. Generate one with `mix hex.user key generate --key-name muro-ci --permission api:write` and add it as `HEX_API_KEY` on murolang/muro. The Publish, Release, and CI workflows run on `vars.CI_RUNNER` and do not fall back to a GitHub-hosted runner.

### Manual

- The executable, For agents, and AGENTS.md: a merge publishes the Hex package and the tag, and `muro_visor` is not included.

### Package

- Version 0.22.8.

## 0.22.7

`--backend mbi` writes image format 2 when the exported run calls other run definitions, including a `run internal` and a prelude run it reaches. Each one is a closed term in a `(defs …)` section. The order lets a definition call itself or an earlier definition, and the run refers to them by index. A run that calls no definition still writes format 1, the same bytes as before. Two definitions that call each other, so that one of them would have to name a later index, are refused, and nothing is written. muro-beam loads the file and checks it again. Writing the file is not that check. The bytes are renamed into place, so the path holds the previous file or the whole image.

### Manual

- MBI images, Emit, For agents, and Examples: a run may call definitions, and the image names them.

### Package

- Version 0.22.7.

## 0.22.6

`--backend fsm` and `--backend otp` print a declaration's map with its keys sorted. Since OTP 26 a small map with atom keys iterates in atom-table order, and that order depends on what the VM loaded first. The same book emitted `%{ctors: …, order: …, np: …}` in a fresh VM and another order inside a long test run, so `mix muro.gen --check` failed in a host's test suite on a module `mix muro.gen` had just written. The FSM literals and the OTP declarations and skeletons now pass `custom_options: [sort_maps: true]` to `inspect`. The FSM emitter also sorts the outer pair lists of the declarations, fail tables, and host-atom maps before printing them. A book whose emitted maps had one key, or no map, emits the same text. Run `mix muro.gen` once to rewrite a committed module that has a declaration with more than one key.

### Package

- Version 0.22.6.

## 0.22.5

`mix muro.fill path.muro --def name` writes a body for that definition. The definition starts as `?`. The search tries terms in order of size, up to `--bound` (default 8): variables in scope, constructors, applications of other names and of functions in scope, and a match on a binder. A term already tried at the same normal form is skipped, including a redex inside a match branch. It does not call the definition being filled. The checker decides. A run is kept only when the book's closed equations about that name still check. Evidence is kept when the type checks, and a spec is kept the same way. The written text is checked again, then a rename in the same directory puts it in place. Past the bound, the file is left unchanged and the command exits non-zero. `out of fuel` is not acceptance.

An import, a param, a body that is not `?`, and a second hole are refused. An application is saturated. An erased argument is not synthesized. An indexed datatype is not searched. A partial application is not a candidate, and neither is a match on `Unit`, `Empty`, a word, or an atom.

This is a search. It is not `mix muro.synth`, and it certifies nothing beyond the checker.

### Manual

- Fill: a definition body filled by search.

### Package

- Version 0.22.5.

## 0.22.4

A keyed family's dispatcher has `finish`. `Events.finish(state, id, session, step)` takes that session to its end. The outcome is `:resolve` or `:rerun`. `:resolve` is the default: the instance leaves, and the call returns what `resolved` returns. `:rerun` keeps the instance unresolved. Its row stays, and a held row of its key stays held. The host starts a new session for that id. There is no bound on reruns. A later `:resolve` drops the instance, on success, on a permanent error, or on the attempt that gives up.

When one family uses a session, that session's `finish` takes the same outcome. When two families share the session, that call is `{:error, {:family, names, form}}` and it does not resolve. The old 2-tuple `{:family, names}` is removed. `form` is `finish(family_state, id, session_state, step)`. Each family's `finish` releases only that family's rows.

`check_trace` accepts `{:rerun, id}` after every stepped party of that id is at `done`. A later step for that id starts a new session. An attempt that reaches `done` and is neither rerun nor resolved is still reported as unresolved.

The family graph is unchanged. It still allows one rerun, then give-up. This outcome is the emitted dispatcher. It is not an Agda proof.

### Manual

- State machines, Emit, Temporal, Limits, Examples, and Extending: `finish` on the family, and a rerun that leaves the instance unresolved.

### Package

- Version 0.22.4.

## 0.22.3

Checked arithmetic on U8, U32, and U64 agrees with Nat. `std:word.muro` gives the value lemma and both directions of the fit lemma for `addc`, `subc`, and `mulc`. A bound below the width turns a checked sum into `wsome`, and the payload's `toNat` is the Nat sum. I64 is outside these lemmas: `toNat` of −1 is 2^64−1.

`wlink` is the evidence the checker accepts for those statements. It is erased. The emitters are unchanged.

`wlink` accepts `plus`, `minus`, `times`, and `Le` only when they are the standard definitions: `plus` from the prelude, `minus` and `Le` from `std:le.muro`, and `times` from `std:word.muro`. A book that defines one of those names differently is refused.

### Manual

- Machine numbers, Library, Grammar, Limits, and Extending: the unsigned word-to-Nat lemmas, and why I64 is outside them.

### Package

- Version 0.22.3. The version goes from 0.22.0 to 0.22.3 because 0.22.1 and 0.22.2 are taken by other open pull requests.

## 0.22.1

`--backend fsm` emits one dispatcher per keyed family, beside the session machines. `new/0` starts it. `arrive/4` takes the state, the key, the constructor, and the creation index, and returns `{:open, id, state}` or `{:held, id, state}`. `resolved/2` returns the instances that opening releases. `check_trace/1` replays a list of those steps. An unknown id is an error and does not raise.

A signal stays held while an earlier arrived instance of its key is unresolved. An init is not held. Instances of a key need not arrive in creation order. The key is the workflow, compared with `==`, and a dispatcher keyed that way holds slightly more across runs of one workflow. The session machines are unchanged. Elixir, C, Rust, Zig, JavaScript, assembly, OTP, `--node`, and ExUnit still omit the family. A meeting marked `may fail` is still refused by C, Rust, Zig, JavaScript, assembly, `--node`, and ExUnit.

The dispatcher is generated code. On the fixed script, an accepted sequence is checked against the family graph. That check is not an Agda proof. The family counts are unchanged.

`resolved` drops the instance. The state keeps the live instances of each key, and the id of a live instance records its key. A call fetches that key. A repeat of a live instance, the same key and creation index while it is open or held, is an error. A repeat of a forgotten instance is not caught. `resolved` of a forgotten id returns `{:error, {:unknown, id}}`.

Each end of the meeting has `finish/3` and `finish/4`. One call takes that session to its end and resolves the instance, and returns what `resolved` returns. `check_trace/1` also replays that end's sends, receives, and `down`. It reports an instance when every stepped party of that id has reached `done` and the instance was never resolved. One party still in the meeting is not that report. These checks are the emitted code and the family graph. They are not an Agda proof.

### Manual

- State machines, Emit, Temporal, Limits, and Examples: the family dispatcher drops a resolved instance, and `finish` ties the session end to that call.

### Package

- Version 0.22.1.

## 0.22.0

Emitted Elixir carries a `Nat` as a non-negative integer. It was `0` and `{:suc, n}`, so a run that took a large number built and walked one tuple per unit: `plus 1000000 3` allocated a million tuples, and the state machine refused a nat above 100_000 for a run it called. A closed numeral is that integer literal. `suc` adds one. A `match` on `0` and `suc` is a `case` on `0` and on a positive integer, and the `suc` arm rebinds the predecessor as the integer minus one. A negative integer, a float, or any other term raises `CaseClauseError`, as `{:suc, _}` did not match before. A recursive run that is not a library operation still takes one call per unit of the value it recurses on. Nat stays Peano in the book. The checker, the proofs, and every other backend are unchanged.

A run whose name, type, and body are exactly a library definition is emitted as the integer operation that definition computes: `pred` and `plus` from the prelude, `max`, `min`, and `minus` from `std:le.muro`, and `compare` from `std:ord.muro`. The function is guarded to take only non-negative integers. A redefinition or a mutant of the body keeps the emitted recursion. This replacement is trusted: the emitted body is not the checked term. `agda/Muro/NatPrim.agda` proves under `--safe` that each operation, read over ℤ, equals a clause-for-clause transcription of its library definition at every natural number; the transcription is not checked against the `.muro` text, and Elixir integer arithmetic being ℤ arithmetic is assumed. `test/muro_emit_nat_test.exs` compares each operation with the emitted recursion on every argument up to 40 and on seeded pairs up to 50_000, and checks that a negative integer or a float is refused.

`std:le.muro` adds `min` and `minus`, truncated subtraction, with `le-min-left`, `le-min-right`, and `minus-le-zero`.

The same integer flows through every Elixir-side image. `--backend fsm` passes a nat to a run as that integer, at any size; `@muro_fsm_cap` and `{:nat_at_most, 100_000}` on a run call are gone. The C session image still builds a Peano nat for a run, and the JavaScript session image still caps a nat passed to a run; both keep the 100_000 limit. A `repr` decodes an `integer` to the integer and encodes it back; `{:nat_too_large, v}` is gone, and a numeral fallback has no upper bound. A host that takes untrusted input bounds a nat itself, before the machine or a `repr` decode. `@muro_repr_nat_max` now bounds only an interned name table, and is emitted only with one. An ExUnit suite prints a nat as the integer. The synthesis host sends and reads integers.

This changes the emitted Elixir of every book that builds or matches a `Nat`, and of every state machine. A host that matched `{:suc, n}` matches the integer. Run `mix muro.gen` to rewrite committed modules. A module with no `Nat` is byte-identical.

### Manual

- Emit, Machine numbers, State machines, Host representations, Closed equations as tests, Library, Data, Indexed data, Streams, Start, Synthesis, and Examples: a `Nat` is an integer in emitted Elixir, the library operations, `min` and `minus`, and the caps that remain in C and JavaScript.

### Package

- Version 0.22.0.

## 0.21.20

A family liveness refusal prints the state the cycle returns to after `then forever`. On the `fail stop` script that state is the family stutter, and `a signal` is held there. The path to the cycle is the same. The counts are the same. The check is the Elixir graph. It is not an Agda proof. `Satisfies` and `every-run-fair` cover meetings only. A family has no fairness filter.

### Manual

- Temporal, Limits, and Examples: the cycle state on a family lasso, and that the fairness lemmas cover meetings only.

### Package

- Version 0.21.20.

## 0.21.19

`--backend c` steps a session with a constructor word. `muro__sess_<name>_step_word` takes the direction, the payload kind, and a `uint64_t`. A data word is the constructor's number in this book: every data declaration, in book order, then that declaration's constructors. The name-string step still works. A pair, a record, a vector, and a constructor with fields stay on that step. The header names the status, the direction, and the payload kind, and it names each constructor twice: the tag inside its type, and the flat word. `MURO_SESS_SEND` is 1 and `MURO_SESS_RECV` is 2. Those are directions. The payload kind is a separate enum: `MURO_SESS_NAT` is 1, `MURO_SESS_BIT` is 2, `MURO_SESS_UNIT` is 3, `MURO_SESS_PICK` is 4, `MURO_SESS_PAIR` is 5, `MURO_SESS_REC` is 6, `MURO_SESS_VEC` is 7, and `MURO_SESS_DATA` is 8. The first constructor of a type is tag 0.

`struct muro__nat` and `struct muro__unit` sit under one include guard. Two emitted headers can share a translation unit. Two session headers with the same number of nat slots share the state struct. A different count is a compile error. A bytes typedef sits under `MURO__SLICE` and a string typedef sits under `MURO__STR`, so two headers that use them share those typedefs. A prefix also covers each data struct and its tag enum. An empty prefix leaves those names as they are. The prelude structs, the session status, direction, and payload enums, `muro__slice`, `muro__str`, an `Opt` typedef name, and the atom enum stay unprefixed. An `Opt` of a word sits under one guard. An `Opt` of data does not, because the field type is that book's struct. Two books that both declare `Piece` can share a translation unit when each has its own prefix. Two books that both emit an `Opt` of the same data type still share that name. Without a prefix, two books that declare the same data type still cannot be included together.

`I64` is `int64_t`. Passing −1, and `lti` of that value, was already correct. This release adds a check that the path still holds. Session init still takes `uint64_t`.

`run internal` is `static` and is not a header entry. `--prefix`, and `c_prefix:` on a `:c` manifest entry (`c_prefix` in `muro.toml`), prepends that text to every run, to that book's session entry points, to each data struct, and to that struct's tag enum. The text includes the separator. Without a prefix the names are unchanged. Two session books with no prefix both define `muro__sess_init`.

The Elixir emitter omits a `match` clause whose constructor the scrutinee cannot return. A match on a value the book still builds keeps every clause.

### Manual

- Emit, Sessions, Machine numbers, Committed modules, and The executable: the word step, the named constants, the shared prelude, the C prefix on runs, session entry points, data structs, and tag enums, the bytes and string guards, and an `I64` of −1 that was already signed.

### Package

- Version 0.21.19.

## 0.21.18

`prefix` names a list of directed moves and says that list is a legal prefix of a session from a position. The position is the start, a recursion variable, a session the protocol continues as, or the number `--backend c` assigns to a node of that session. An empty list is legal. A move in the wrong direction, a constructor the payload does not have, and a move the protocol does not allow there are refused.

The finite forms `end`, `send`, `recv`, `choose`, and `branch` are proved in Agda. A derivation is a legal prefix, and the decision procedure accepts a list only when that list has one. Recursion, a named continuation, a dependent payload, an evidence bound, an indexed bit, a case, and the numeric position are decided by the checker. They are not that theorem. The generated C program is not proved.

`examples/prefix.muro` is the worked book.

A `dual` use is the other end of that session, including from a session the protocol continues as. Two `dual`s cancel.

The judgment does not check muro-http's `admit.muro`. That book has no `prefix` declarations. Checking its offers means adding `prefix` declarations there, on `conn` and `peer`.

### Manual

- Sessions, Grammar, Examples, and Limits: a legal prefix, how to write it, and what is proved.

### Package

- Version 0.21.18.

## 0.21.17

`eventually` and `leads_to` over a keyed family are checked on the same fixed script as `always`. Key `a` runs `init`, then `signal`, then `signal`. Key `b` runs `init`. `no-starve` is `(held k signal) leads_to (opened k signal)`. On `examples/keyed-slots.muro` the failure arm is `done`, and `no-starve` holds in 171649 reachable states, 729184 transitions. That count is a model hypothesis, not data-independence: the script is fixed and a retry happens once. It is the graph `no-overtake` already uses. The checker builds that graph once, and the search is the cost of the check.

The same script with `fail stop` refuses `no-starve`. The task dies, the server takes `fail stop`, and `a signal` stays held. Key `b` runs its meeting and resolves while `a` is blocked. The family then stutters. That lasso is the counterexample. The check is the Elixir graph. It is not an Agda proof, and it is not data-independence. The temporal theorems are unchanged. Emitters still skip the family.

### Manual

- Temporal, Limits, and Examples: `eventually` and `leads_to` on the family graph, and the `fail stop` refusal.

### Package

- Version 0.21.17.

## 0.21.16

`mix muro.synth` ranks a recursive `State` that does not declare `all-states`. `init` is the state the walk starts from, or a list of them. The cover is every state reached from `init` under `step` of every action in `all-actions`, when that set closes within 256 states. A cover of 256 states is accepted. A successor that would exceed 256 states is refused, and no prefix of that set is certified. The closure is computed in Elixir. It is not an Agda theorem. The predicate that survives is certified on that cover by the same ranking as a declared cover. A book that declares `all-states` is unchanged. Recursion under a product, with no `all-states`, is refused when the environment is opened. A value `step` returns that is not a `State` is refused before any ranking.

`examples/cshrl/envs/reachable_bin.muro` declares no feature and no `all-states`. The cover is two trees. `trace` checks `CoindHomo` for `(feat ctor-is-p0-0-bin-bin-bin)`, which prefers `stay` at the first and `move` at the second. `examples/cshrl/envs/reachable_fork.muro` is three trees. `move` and `stay` reach different states. `trace` checks `CoindHomo` for `(feat ctor-is-p0-bin-bin)`, which prefers `stay` at the first, `move` at the second, and `stay` at the third.

### Manual

- Synthesis, CSHRL, and Examples: a reachable cover from `init`, and what the checker sees.

### Package

- Version 0.21.16.

## 0.21.15

`always` over a keyed family is checked on a fixed script. Key `a` runs `init`, then `signal`, then `signal`. Key `b` runs `init`. A `signal` opens when no earlier arrived instance of its key is unresolved. An instance that has not arrived is not unresolved. `examples/keyed-slots.muro` holds in 171649 reachable states, 729184 transitions. That count is a model hypothesis, not data-independence: the script is fixed and a retry happens once. The checker builds the graph once for the family, and that search is the cost of the check. The same book with `signal never held` in place of `signal held while earlier unresolved` is refused: `a signal` opens while `a init` is still running. Deleting the rule is `no rule for signal`.

`resolved` holds when every counting instance of that constructor is resolved, and there may be none. A `signal` that opens before any `init` is known does not refute `no-overtake`. The hold line is the stronger guard. A retry is that same instance, once. The next time the marked party stops before the server has reached `done` or `stop`, the instance gives up. Giving up counts as resolved, and it is not delivered. A second `init` opens at once. A `signal` with nothing earlier unresolved opens at once and runs the meeting. `eventually` and `leads_to` over a family are not decided yet. A `forall` over a type other than `key` is refused. The check is the Elixir graph. The temporal theorems are unchanged.

### Manual

- Temporal, Limits, and Examples: the family graph, the counts, what `resolved` counts, and the cost of that search.

### Package

- Version 0.21.15.

## 0.21.14

`--backend c` writes a session stepper beside the runs. Each session is a pure step: the host passes the state and an event, and the function returns the next state and the action, or refuses an event the protocol does not allow. The host keeps the transport. There is no protocol loop. A meeting marked `may fail` is still refused. Rust and Zig are unchanged.

A session the state machine cannot represent is refused, and so is a payload with a `repr` or an unboxed type, including an unboxed type nested under boxed data. A run the case calls is one the C backend already emits. The value that run sees is built for the call and freed when the step finishes, including when a field of that value does not build. A nat inside that run is built with `muro__suc`, and a nat above 100000 is refused before that term is built. Init takes `uint64_t`, so a negative cannot be supplied. `down` is not a step.

On the session examples, a bounded walk (at most 14 states, depth at most 6, including events the protocol does not allow) compiles with the C compiler and matches the state machine. A foreign key and a position that is not a step of the session are the same unexpected refusal.

### Manual

- Emit, Sessions, For agents, and Examples: the C session step, the bounded walk that checks it, and init as `uint64_t`. Host representations.

### Package

- Version 0.21.14.

## 0.21.13

`mix muro.synth` searches action-quantified predicates. An action-indexed feature family (`reaches-pos`, `has-pos-reward`, `is-self-loop`, `leads-terminal`) adds two PredProg constructors per action: `selfp stem a` is that action's column, and `otherp stem a` is the disjunction of the same stem at every other action. An action whose test the cover filter dropped has no column, and that column is false. With one action, `otherp` is false. Each constructor has size 1, so the size does not grow with the number of actions. The sized walk adds them as atoms under the existing negation and pairing rules. The subset chains stay feature tests. The book defines `Stem`, `stem-at`, and `other-at`, `eval` calls them, and `policy` is `eval` of the programs the checker accepted. `selfp` and `otherp` are a muro extension of the grammar. The CSHRL paper does not have them.

The book declares every column of a stem a survivor quantifies over, so `stem-at` reads an action no survivor names from its column, not as false. A column the plan did not declare refuses the book. A family column with no signature refuses the sized walk instead of dropping that action. A test checks the generated `stem-at`, `other-at`, and `eval` against `Muro.Synth.eval` at every state, including a one-action environment.

Four queens: 8138 programs considered (was 94970), 454 distinct signatures, stops at size 4 (was size 8), enumeration 448 ms (was 5065 ms). The book checks `CoindHomo` in 9860 ms (was about 53 seconds). The book is 167389 bytes. Peak resident set 388349952 bytes (was 999456768). The preferences are unchanged. The certificate is the placement class lemma. It does not use the Finder.

Eight queens keeps that search. Each action's survivor is `(orp (feat reaches-pos-cN) (notp (otherp reaches-pos cN)))`. The book checks `CoindHomo` by the same lemma, not by a split over the 2058 states. The proof does not use the Finder. 71492 programs considered, 20958 distinct signatures. The certificate check took 7717 ms. The book is 244700 bytes. Opening the book took 232 s, the reachability table 501 s, enumeration 29 s, and the whole run 2114 s. Peak resident set 719929344 bytes. The search is not part of `mix test`. `nice mix muro.synth examples/cshrl/envs/queens8.muro` repeats it.

A source location in a large book is a line and a column. The report does not scan the whole prefix for every token.

### Manual

- Action-quantified predicates in the synthesis and CSHRL chapters, with the new four-queens numbers, their size, and the departure from the paper.
- Eight queens is certified by the placement class lemma. The proof does not use the Finder.

### Package

- Version 0.21.13.

## 0.21.12

A family names one buffered meeting and one closed kind, with one rule for each constructor. `c never held` opens that kind when the instance arrives. `c held while earlier unresolved` opens it once every earlier instance of its key is resolved. The declaration is spec, and every emitter skips it. `mix muro.check` prints `family <name>: <meeting> per key of <kind>`.

A temporal formula over that family may quantify `forall (k : key)` and name `opened`, `held`, and `resolved`. The checker accepts a well-formed formula over a family that checks and answers `not yet decided`. A formula over a family that does not check is `skipped because <family> does not check`.

### Manual

- Temporal. Grammar. Limits. Examples.

### Package

- Version 0.21.12.

## 0.21.11

`mix muro.synth --json` names the stop when a sized search stops at the considered budget or the memory budget, and it includes the counts the walk had reached. `size` is the last size that counted a program, or 0 when the walk stopped before any program. A search that checks records the same counts. `size` is how far enumeration went, not the size of the survivor.

The memory bound is a soft bound on the current growth of the walk, sampled between candidates. It is not a cap on the peak.

The considered budget and the memory bound are arguments of the search. The defaults stay 1000000 programs and 512 MiB. `Muro.Synth.Loop.run/2` takes `considered_budget:` and `memory_budget:`. The application environment no longer overrides those bounds. The old keys `:synth_considered_budget` and `:synth_memory_budget` are ignored.

On a closed cover each reachability cell is one top-level `refl`, one definition per cover state and horizon. A large closed cover checks on the order of the cover times the horizon. The evidence is not a chunked `dyn-reach-agrees` tree of comparisons with `≡ true`.

A horizon past the reachability table, and a state off the cover, fall back to the `*-rec` recurrence.

The eight-queens stop rests on an earlier size walk that had considered 3766542 programs by the end of size 7. That walk was not re-run under the budget.

### Manual

- Synthesis. CSHRL. Examples.

### Package

- Version 0.21.11.

## 0.21.10

`--backend mbi` writes `<stem>.mbi` beside the book only when the book has exactly one exported run and that body erases. Any refusal writes nothing, including a book with no exported run (`mbi:entry`) and a book with more than one exported run, and an image already at that path stays byte for byte. The file is the image muro-beam loads. It is not Erlang BEAM bytecode. The flag was `--backend beam`, and that flag is refused.

The file is a function, an application, zero, successor, or a match on Nat. A Π erases as `gpi`. The binder's grade stays, and the domain type is not in the image. A definition, data, a pair, a word, or a stream is refused. An unknown grade is refused. muro-beam checks the image again. Writing the file is not that check.

### Manual

- MBI images.

### Package

- Version 0.21.10.

## 0.21.9

`mix muro.synth` deploys the predicate the checker accepted. A closed numeral in a run is emitted by the C, Rust, Zig, JavaScript, and assembly backends.

`examples/cshrl/envs/queens4.muro` is four rows and declares no feature. The cover has 18 states. No predicate at depth 0 or depth 1 matches the observations. The search then reads `reaches-pos`: an action pays a positive reward now, or some continuation within the horizon does. It enumerates predicates by size, up to 18 constructors. 94970 programs are considered, 1499 signatures are distinct, and each action keeps one program of size 8. The book checks `CoindHomo`, and `policy` is `eval` of that predicate. The reachability runs are a table on the cover. Each cell is evidence that the table agrees with one step of the recurrence, reading the table at the smaller horizon, down to horizon 0. Locally that check took 53 seconds. A search that stops at depth 0 does not add `reaches-pos`. `examples/cshrl/envs/queens8.muro` is eight rows. The cover has 2058 states and is closed. `mix muro.check` accepts it. The search reads 76 features, 40 of them a closed Nat in the board. A subset of six of those features is above the subset budget, so an eight-wide disjunction is not built. An earlier size walk had considered 3766542 programs by the end of size 7. That count is above 1000000, so the walk stops at the considered budget. The stopped walk was not re-run. No predicate is certified. That synthesis is not part of `mix test`. The paper's certificate for this MDP is a class-level homomorphism over the step. This search certifies a ranking predicate by a cover split. It does not build that homomorphism.

0.21.8 is the entry below. It arrived with the merge of main, which carries pull request #245.

### Manual

- Synthesis. CSHRL. Examples.

### Package

- Version 0.21.9.

## 0.21.8

A Nat in a decoded state is a host integer. The search sends that Nat to `step` and to `eval-feature` as Peano, so a match on `suc` runs.

`examples/cshrl/envs/tip_suc.muro` declares no feature. The cover is `tip 0` and `tip (suc 0)`. `step` matches the Nat. The survivor is `(feat has-pos-reward-go)`. It prefers `stay` at `tip 0` and `go` at `tip (suc 0)`, and the book checks `CoindHomo`.

### Manual

- Synthesis. Examples.

### Package

- Version 0.21.8.

## 0.21.7

`mix muro.synth` reads a constructor, a list, and a closed Nat at a path into an inductive `State`. The first pass opens one field. When two cover states agree on every test and the values differ, a later pass opens further fields, up to three. One deepen can open several of them before the search resumes. A name the path has already opened is not another field. A test that is true at every cover state, or false at every one, is dropped, and so is a duplicate of an earlier test. A `ctor-is` name carries each constructor guard from the root, then the tag.

`examples/cshrl/envs/nested_bin.muro` declares no feature. The cover is two trees that agree one field deep. The survivor is `(feat ctor-is-p0-0-bin-bin-bin)`. It prefers `stay` at `bin (bin (tip 0) (tip 0)) (tip 0)` and `move` at `bin (bin (bin (tip 0) (tip 0)) (tip 0)) (tip 0)`, and the book checks `CoindHomo`.

### Manual

- Synthesis. CSHRL. Examples.

### Package

- Version 0.21.7.

## 0.21.6

A declared cover is ranked when the terms themselves can be split. A function field is refused when the environment is opened: `State has a function field`. An erased constructor argument is refused then too: `State has an erased constructor argument`. A linear field still opens, and the certificate is refused: `State has a linear field`. Recursion under `List` or a product still opens, and the certificate is refused: `State recursion under List/product cannot be certified`. Those limits also mean two values have no equality run, so `is-self-loop` and `leads-terminal` are omitted. A product that does not recurse is compared with `let`. A field of type `List State` is not strictly positive. Wrapper recursion through another datatype stays `State is mutually inductive`.

### Manual

- Synthesis. Examples.

### Package

- Version 0.21.6.

## 0.21.5

A state machine and an OTP process are plain Elixir, including a book that marks `may fail`. They compile and run in a project that does not depend on Muro. `down/2` matches the reason the host supplies, and `down/1` takes an arm that binds none.

### Package

- Version 0.21.5.

## 0.21.4

`mix muro.synth` accepts an inductive `State`, including one that refers to itself. A finite non-empty `all-states` is the cover. Two values are compared by matching constructors and recursing on a field of that same datatype. The certificate ranks that cover. A state outside the cover has an empty ranking.

A family of datatypes that refer to one another is refused. A recursive `State` with no `all-states` is refused. Parameters and indices stay refused.

`examples/cshrl/envs/tree_cover.muro` declares no feature. The state is a binary tree of Nat. The cover is `tip 0` and `bin (tip 0) (tip 0)`. The survivor is `(feat has-pos-reward-go)`. It prefers `stay` at the tip and `go` at the bin, and the book checks `CoindHomo`.

### Manual

- Synthesis. Examples.

### Package

- Version 0.21.4.

## 0.21.3

`examples/cshrl/envs/lam.muro` is removed. It was a finite substitution graph of labels, not a term-reduction environment, and it is ill-posed as a synthesis target.

### Manual

- Synthesis. CSHRL. Examples.

### Package

- Version 0.21.3.

## 0.21.2

C, Rust, and Zig emit a `String`. The value is a pointer and an octet length, so a scalar 0 is a string. `strCat` concatenates, `strLen` counts scalars, `strEq` compares, and `strBytes` is those octets. Elixir still emits a UTF-8 binary. JavaScript still emits `{ string: "…" }` and leaves an atom as a string. Assembly still refuses a string (`c:string`). Rust `strCat` and `bytesCat` abort when the combined length would wrap `usize`, the same as C and Zig. `strLen` walks lead bytes and assumes well-formed UTF-8. A string muro emits always is. A malformed host string may be miscounted.

### Manual

- Emit. Terms. Examples. Extending.

### Package

- Version 0.21.2.

## 0.21.0

A minor bump for `may fail`.

OTP monitors a party marked `may fail`. A `:DOWN` that is not a halt, while the survivor is at a receive from that peer, runs the failure arm. A reason on the arm is the `:DOWN` reason. A `match` on that reason binds the constructor's fields. A `put` to a peer already observed dead is consumed. Protocol `done` and protocol `stop` are not that arm.

Protocol `stop` exits `{:shutdown, :abandon}`. That exit is a halt even when the halt message has not arrived. A `:normal` exit is a halt only after the protocol has finished. Before that, the failure arm runs. The OTP image does not check the reason against its type. `:kill` arrives as `:killed`, and a reason that matches no arm stops `{:shutdown, {:unexpected, reason}}`. The state machine checks the reason.

On one node, a message that reached the mailbox, including the settled mark, is applied before `:DOWN`. The checker still counts a run that drops a message already queued. This image does not take that run.

The state machine takes the same arm with `down/1` and `down/2`. `down/2` supplies the reason and checks it. Where the protocol has no failure arm, `down` is an error. A meeting that does not mark a party emits the OTP module and the state machine it emitted before, with no `down`. The module starts no process.

C, Rust, Zig, and JavaScript still refuse a marked book with `c:mayfail`, and so do assembly, `--node`, and the ExUnit backend.

### Manual

- Emit. State machines. Sessions. Temporal. Limits. Examples. Extending. For agents.

### Package

- Version 0.21.0.

## 0.20.45

A two-party meeting can mark a party that stops before `end`. The mark sits on that party, and `buffer N` stays last.

```
meet wire : server with task may fail buffer 1
meet back : server may fail with task
meet both : server may fail with task may fail
```

`may` and `fail` are that mark. `fail` is also the arm after a receive. A definition named `may` or `fail` stays a definition. The mark is only on a party of a `meet`.

Every receive from a marked party has a failure arm. The arm may name a reason. A send has no arm. A send toward a party that has stopped is dropped, and the stop is seen at the next receive from that party.

The configuration graph of a marked meeting includes, wherever that party has not halted, a run where that party stops. It takes no further step. A party that has reached `done` or `stop` does not stop again. A message it has not sent is lost. A message already on the queue toward the survivor may arrive, and it may be dropped. A formula that holds only on the report path fails on that run. A meeting that does not mark a party keeps the graph it had.

`role dead` is that early stop. It is not `done`, and it is not `stopped`. A positional `match` stops before a bare `fail`, so that word stays the failure arm of the receive. The crash steps stay in the Elixir checker.

`examples/may-fail-free.muro` is a server that holds a slot until a task reports or the task stops. The failure arm releases the slot, and the slot is released on every run. The same meeting with no failure arm is refused. An arm that does not release the slot fails the `leads_to`.

Every emit target refuses a book that uses the mark. The declaration is not erased. OTP and the state-machine image do not yet follow the mark with a monitor or a `down` step.

### Manual

- Sessions. Temporal. Grammar. Emit. State machines. Limits. Examples. Extending. For agents.

### Package

- Version 0.20.45.

## 0.20.44

`wsome t` is checked against an expected `Opt A`, and `t` is checked against `A`. A data constructor is accepted there. C, Rust, Zig, Elixir, and JavaScript run that value. Assembly stays the Nat fragment.

A constructor used as the seed of `unfold seed (λ (x : S) → …)` is checked at `S`. A step that is not a λ still infers the seed.

`Opt` of a pair of data checks. Elixir runs that pair. C, Rust, Zig, and JavaScript may refuse it. A constructor of another family under a present `Opt` is a conversion failure.

### Manual

- Terms. Machine numbers. Streams. Emit. Extending.

### Package

- Version 0.20.44.

## 0.20.43

`mix muro.synth` ranks a policy over a finite `all-states` when `State` is not a finite enumeration. `step` of every action in `all-actions` stays inside that cover. `solve` at a cover state is the best immediate reward among the states reached in `n` steps, and the evidence is the same eventually-periodic certificate as on a finite enumeration. The split follows the constructors, fields, lists, and Nats of the cover. A state outside the cover has an empty ranking, so the homomorphism does not order it. A cover that `step` leaves, and an empty `all-states`, leave the policy book without a ranking.

`examples/cshrl/envs/list_cover.muro` declares no feature. The state is a list of Nat. The cover is the empty list and the singleton `0`. The survivor is `(feat has-pos-reward-go)`. It prefers `stay` at the empty list and `go` at the singleton, and the book checks `CoindHomo`.

### Manual

- Synthesis. CSHRL. Examples.

### Package

- Version 0.20.43.

## 0.20.42

`unboxed data` is an ordinary inductive declaration. A field is a machine word, `WBool`, `Slice`, `Opt` of those, or another unboxed declaration. C, Rust, and Zig pass the product by value, so a `sliceFold` of it allocates nothing. Elixir emits the ordinary tagged tuple. JavaScript emits the ordinary object. Assembly stays the Nat fragment.

A word operation carries the width of either operand. A literal on the right of a nested operation is enough. A name with no arguments carries the width of its type, and of its body when the type does not name one. `sliceLen` and `bytesLen` are `U64`.

An option of ordinary data emits on C, and the payload is a pointer. An option of unboxed data is refused on C, Rust, and Zig. A word operation reads the width through a match.

The request classifier that motivated both changes folded a nine-word header record. On muro 0.20.40, `classify` of `GET /health` allocated 4 objects and `classify` of `POST /posts` with a two-byte body allocated 6. Views stayed at 0. The same scan, with that record declared `unboxed data` and the word operations written directly, allocates 1 for each request. That object is the classified result. Views stay at 0. The generated C compiles with `-Wall -Wextra -Werror -std=c11`.

### Manual

- Data. Grammar. Terms. Emit. Machine numbers. Examples. Extending.

### Package

- Version 0.20.42.

## 0.20.41

`mix muro.synth` reads a state that has fields. The tests are the constructor, whether two fields are equal, whether a field is a closed Nat, and, on a list or on the fields of one constructor, whether two positions are equal, differ by their distance, either of those, or have a given length. A test that is true on the whole cover, or false on the whole cover, is dropped. A comparison that either equality or that distance already covers drops the two narrower tests, and so does a test with the same truth vector as one already kept. The survivor is a predicate over the tests that remain. `eval` of a discovered test is a run over the state, and the checker sees that term. It does not see the search. An atomic state is not walked. A state name is not a feature. Depth does not invent a new kind of test. When two states agree on every test and their terms differ, the search adds tests at the subterm where they differ and searches again.

A state that is not a finite list, when the book defines `all-states`, compares two values by walking constructors, fields, lists, and Nats. More than 32 inhabitants is not that finite list. A candidate whose policy book does not check is dropped, and the search continues with the next one.

`examples/cshrl/envs/placement.muro` declares no feature. The state is two rows. The survivor is `(feat pair-any-0-1)`. It prefers `move` when the rows are equal or adjacent and `stay` when they are two apart, and the book checks `CoindHomo`. The tests from `step` do not separate those boards. `examples/cshrl/envs/nested_bit.muro` declares no feature. The bit sits under two constructors. The survivor is `(feat ctor-is-p0-0-on)`. It prefers `move` at `on` and `stay` at `off`, and the book checks `CoindHomo`.

### Manual

- Synthesis. CSHRL. Examples.

### Package

- Version 0.20.41.

## 0.20.40

`mix muro.gen` type-checks each book once and emits every target of that book from that copy. The `.c` and the `.h` of a C target come from that copy, and so do the `.mjs` and the `.d.ts` of a JavaScript target. `mix muro.gen --check` still writes nothing. It still fails when a committed file is not what that copy emits. A book that does not check still fails the run.

`--skip-check` skips the type check. A caller that has already checked the book in this process uses it to write. Together with `--check`, the byte comparison stays. The default still type-checks. A book that does not parse still fails.

The ExUnit renderer normalizes an equation's head only when a run parameter is in scope. On muro-http's `request.muro`, fuel 5_000_000, Elixir 1.18.4 on OTP 28, type-checking the book is 48.4s, where it was 47.2s. The ExUnit suite, rendered after that check, is 0.1s, where it was 119.0s. Generating the six committed targets is 51s, where it was 562s. Checking those targets is 50s and 4 checks, where it was 676s and 44 checks. The generated bytes match. A project that checked each book once beside `mix muro.gen --check` can drop that workaround.

### Manual

- Committed modules. For agents.

### Package

- Version 0.20.40.

## 0.20.39

`match` eliminates `WBool` and `Opt`. The arms are `wtrue` then `wfalse`, and `wsome` then `wnone`. A missing arm is refused. A closed scrutinee reduces, so an equation over `bytesEq` or `sliceGet` is `refl`. On C, Zig, and Rust the test is the host word or the option tag, and the match allocates nothing. Elixir and JavaScript emit the same test. Assembly stays the Nat fragment.

A `match` that returns a `Slice` or `Bytes` initializes that struct. The temporary is not the integer `0`. An arm that returns a sub-slice still points into the original buffer.

Generated C compiles with `-Wall -Wextra -Werror -std=c11`. A fieldless constructor initializes the tag and the unused union member. A binder the arm does not read is not declared. A static function the book does not call is marked unused.

The request classifier that motivated the eliminator walked `toNat` of a byte difference to branch. On muro 0.20.36, classifying `GET /health` allocated 130676 objects and classifying `POST /posts` with a two-byte body allocated 519011. The same books, matching `WBool` and `Opt` and returning a `Slice` from the match, allocate 201 and 685. The views stay at 0. What remains is the header record, one object per byte of each scan, the result record, and the Nat fuel of a case-insensitive name compare. The generated C compiles without suppressing missing initializers, unused variables, or unused functions.

### Manual

- Terms. Grammar. Emit. Machine numbers. Examples. Extending.

### Package

- Version 0.20.39.

## 0.20.38

On a finite `State`, `solve s n` is the best immediate reward among the states reached in `n` steps. Each component is one of a finite set of closed Nat rewards, so the vector of those values repeats. The policy book characterises `solve` at each state as a constant, or as a finite prefix and then a constant or a repeating tail. The evidence inducts on `n`. The homomorphism rewrites those equations. It is checked on the surviving predicate, against the environment's `step`. A state that pays nothing now is ranked when its stream is below the stream of a state it can reach. A reward that is not a closed Nat, or a set of rewards with no maximum, leaves the book without a ranking.

`examples/cshrl/envs/maze_auto_e2e.muro` is the three-cell maze and declares no feature. The survivor is `truep`. It prefers `Fwd` at `P0`, `P1`, and `P2`, and the book checks `CoindHomo`. `solve P0 0` is `0` and `solve P0 (suc n)` is `suc 0`. `solve` at `P1` and at `P2` is `suc 0`. `examples/cshrl/envs/lam.muro` declares no feature. It is not a validated target. The tests from `step` do not separate `copy` from `len`.

### Manual

- Synthesis. CSHRL. Examples.

### Package

- Version 0.20.38.

## 0.20.37

`mix muro.synth` discovers features from `step`. For each action it tests a positive reward, a return to the same state, and a step into an absorbing state. A state is absorbing when every action stays there. A test that is true on the whole cover, or false on the whole cover, is dropped, and so is a test with the same truth vector as one already kept. A `Feature` the environment declares is a hint and is filtered the same way. A book that declares neither `Feature` nor `eval-feature` is still an environment. The survivor is a predicate over the tests that remain. `eval` of a discovered test is a run over `step`, and the checker sees that term. It does not see the search. Depth does not invent a new kind of test. A state name is not a feature.

`examples/cshrl/envs/maze_auto.muro` declares no feature. The survivor is `(feat has-pos-reward-go)`. It prefers `stay` at `west` and `go` at `east`, and the book checks `CoindHomo`. `examples/cshrl/envs/lam.muro` is not a validated target. The tests do not separate `copy` from `len`.

The templates are `has-pos-reward` and `is-self-loop` from `CSHRL.Synthesis.DynFeatureTemplate`, and `leads-terminal` from `CSHRL.Synthesis.AutoFeatureNat`. The account is §Feature Discovery (`sec:ftl`) of the CSHRL paper. `CSHRL.Synthesis.CSHRLLoop` raises depth when nothing survives.

A state that pays nothing now, and steps only to states whose `solve` is constant, still receives that ranking. The tail comparison rewrites those constants.

### Manual

- Synthesis. CSHRL. Examples.

### Package

- Version 0.20.37.

## 0.20.36

`Bytes` is a sequence of raw octets, and `Slice` is a view of those octets or of a buffer the host already owns. A literal is `b"..."`, with escapes `\\`, `\"`, `\n`, `\r`, `\t`, and `\xHH`. `\xHH` is any octet. There is no interpolation and no `\u{...}`. `b"é"` has length two. `b"\xFF"` has length one. A bytes value is not a `String` and not an atom. A `Bytes` literal is accepted as a `Slice`.

`bytesLen` and `sliceLen` are the number of octets, as a `U64`. `bytesEq` and `sliceEq` return a `WBool`. `bytesCat` concatenates. `slice` takes an offset and a length and is empty when the range does not fit. `bytesGet` and `sliceGet` return `Opt U8`. `sliceUntil` and `sliceAfter` split on an octet. `sliceUncons` returns `Maybe (U8 × Slice)`. `bytesFold` and `sliceFold` walk the octets. `strBytes` is the UTF-8 encoding of a `String`. Closed literals reduce, so `bytesCat b"hel" b"lo" ≡ b"hello"` is `refl`.

C, Rust, and Zig pass and return a pointer and a length by value. The C pointer is `const uint8_t *`. A literal is a static array. A sub-slice is pointer arithmetic. Concatenation allocates one block of the combined length. A combined length that would wrap `size_t` is refused: C aborts, and Zig returns an error. The image does not free the backing store. An empty view has length zero and points at a static empty array. A host wraps an existing buffer without copying it. The view dangles if that buffer is freed, or if the arena is reset, while the slice is still held. Elixir emits a binary, and a sub-slice is a sub-binary. JavaScript emits a `Uint8Array`, and a view is a `subarray`. Assembly does not emit an octet run. A session payload of `Bytes` or `Slice` is refused.

`examples/request-line.muro` reads a method and a path as views of the buffer it was given. `examples/fnv_slice.muro` is FNV-1a over a slice. On a 16 KiB buffer that walk allocates nothing. The same hash over the cons list in `examples/fnv.muro` allocates one cell per octet to build the list, and the walk allocates again. The cons list is named `ByteList`.

### Manual

- Terms. Grammar. Emit. Limits. Examples. Machine numbers. Extending.

### Package

- Version 0.20.36.

## 0.20.35

`mix muro.synth` checks the homomorphism of the ranking it synthesized. The surviving predicate is still the policy that runs. `rank` reads that predicate: `Unit` when it prefers the action, `Empty` when it does not. On a finite state type the book also carries the evidence, and exit 0 means the policy and that evidence both check, on the environment's `step`. `trace` checks `CoindHomo`. On the two-state environment the survivor prefers `go` at `start`. `successor` checks `CoinductiveHomomorphism`. On binary sacrifice the survivor prefers `go-paradise`, and that book does not claim `CoindHomo`. `coind-homo` on the same environment reports that the pair cannot be labelled. A policy whose environment does not define the homomorphism is not success. A reward that is at least every other reward is the maximum, in either order. A temporary book that cannot be written exits 2, with the diagnostic the write returned. A certificate obligation that runs out of fuel stays unknown and does not drop the survivor. A reward that is not a closed Nat leaves the policy book without a ranking.

### Manual

- Synthesis. The executable.

### Package

- Version 0.20.35.

## 0.20.34

`mix muro.synth` searches a version space of predicate programs against a checked environment. The search calls that environment's emitted `step`. A program that misses an observation is dropped. The smallest program that matches every observation is the policy the book deploys, and `eval` runs it. A score breaks ties of equal size and does not decide who survives. Depth grows when the space is empty, and again when a failed check removes every survivor while a greater depth is allowed. A failed check drops the candidate the checker refused, and that candidate is not selected again. The report says when the features cannot express the target, or when an oracle cannot label a pair. A `Carrier` that does not convert to `State` is refused. A definition the search calls is a public run, and an argument the search passes is not erased. `--out` does not replace a file. A policy book can be an environment for a later search. A homomorphism for the policy is later. The search is not the certificate. Printed on standard output, the environment import is relative to the current directory. A repeated state or action is kept once, in the order first written, and an omitted `default-action` stays the last element of `all-actions`. An `eval-feature` without `Feature` is refused. A value with no maximum is not a ranking. A write that fails leaves no file. A name that would spell an Elixir function the book already uses is given a fresh name.

### Manual

- Synthesis. CSHRL.

### Package

- Version 0.20.34.

## 0.20.33

A synthesized PredProg is the policy. `eval` is the run that executes it, and the backends emit that run. Propagation, version-space shrinkage, and sufficient-cegis are evidence about that run policy. The emitters erase them. A program is a feature test, a conjunction, a disjunction, a negation, or a constant. Carriers that agree on the features evaluate the same way. Refinement never grows the version space. On two carriers and one feature, one representative observation is enough: every survivor matches the target. The one-bit book deploys a run policy that matches the target on both carriers. The search is not the certificate. The loop that runs the search, and a homomorphism for an agent, are later.

### Manual

- CSHRL. Examples.

### Package

- Version 0.20.33.

## 0.20.32

A binder may carry a grade pair `(x : (c, t) A)`. `c` is how many times run and evidence use the variable. `t` is how many times the type uses it. The grades are `0`, `1`, `ω`, an exact natural, and an interval. An unmarked binder stays affine.

The grades are evidence. They refine the run use. The emitters erase them, so a graded book emits the same code as the book with the pairs removed.

### Manual

- Terms. Grammar. Limits. Examples. Extending.

### Package

- Version 0.20.32.

## 0.20.31

A duplicate name in one file is reported at both declarations, as `file:line:col`. A name that clashes with the prelude names the prelude line as well. A duplicate inside a package is reported at `muro_deps/<name>/<path>:<line>:<col>`.

Elixir emit of `U8`, `U32`, `U64`, and `I64` calls `Muro.Word` from the host module. The host project depends on muro. The archive checks and emits the book, and it does not put `Muro.Word` on the host's compile path.

The Agda library no longer sets `--without-K`. The proofs use K. `make agda` still checks them under `--safe`.

### Manual

- Machine numbers, emit, the start page, and committed modules: a host that compiles emitted word operations depends on muro.
- Examples covers sort, pair bindings, bounded fields, a bounded split, the second field of a constructor, and the refused pair-binding and field-choice books.
- `mix muro.check` with no path checks the built-in book.

### Package

- Version 0.20.31.

## 0.20.30

JavaScript emit writes `decode_<type>` and `encode_<type>` for each host representation, beside the runs. Decode returns `{ok: {value, table}}` or `{error: {path, reason}}` and does not throw. Encode takes the value and the name table and returns `{ok: wire}` or `{error}`. A decoded nat is a bigint. The value is the same one a run uses. A book with no representation emits no codec. A session whose payload type has a representation is still omitted, and the runs and the codecs are written.

Decoding a long run of new names copies the name table once and leaves the caller's table unchanged. String keys and interned names follow Unicode scalar order, the same order as the Elixir codec. A name that is not valid Unicode is refused. A nat that fits in a safe integer encodes as a number, and a larger nat encodes as a bigint. A date or a class instance is not a map.

### Manual

- Emit.

### Package

- Version 0.20.30.

## 0.20.29

JavaScript emit writes the runs of a book that also declares a session it does not turn into a stepper. A protocol the machine cannot represent is left out. A session whose payload type has a host representation is left out. The runs are written. A session that can be a stepper is still that stepper, beside the runs. A book that imports the session emits when its own runs do not use the session.

A place, a scheme, or a move is still refused, and nothing is written. `mix muro.gen` says the backend refused the book when the book checked and the emitter refused it. A book that does not check is reported as before. The module still has no encode or decode for a host representation.

### Manual

- Emit.
- Committed modules.

### Package

- Version 0.20.29.

## 0.20.28

`String` is a type of Unicode scalars, distinct from `Atom`. A literal is `"hello"`, with escapes `\\`, `\"`, `\n`, and `\u{...}`. `strCat` concatenates, `strLen` is the number of scalars, and `strEq` compares. There is no coercion between a string and an atom.

Elixir emits a binary. JavaScript emits `{ string: "hello" }` and leaves an atom as a string. `muro__canon` prints `"hello"` for the string and `hello` for the atom. C, Rust, Zig, and assembly refuse a string.

### Manual

- Terms. Grammar. Emit.

### Package

- Version 0.20.28.

## 0.20.27

JavaScript emit writes each session endpoint as a synchronous stepper beside the runs. The module starts no process and talks to no peer. The host owns the transport.

One object per session. `init` returns the state. `send` and `recv` return `{ok: state}` or `{error: {unexpected, step, expected, value}}` and do not throw. `done` is true at the end. `expected` is the next step. `check_trace` replays a list of sends and receives. A parameter is a nat on `init` and an `args` list on `check_trace`.

A payload is the same value a run uses: a bigint nat, `"b0"` or `"b1"`, `null`, a two-element array, an object, or `{tag, fields}`. A choice is `{k: "pick", label: "b0"}`. A book may declare runs and sessions together. A place, a scheme, or a move is still refused. A protocol the machine cannot represent is refused, and nothing is written. The declaration file types each stepper.

### Manual

- Emit.

### Package

- Version 0.20.27.

## 0.20.26

The self-contained binary release workflow runs on the same runners as CI (`CI_RUNNER`, falling back to `ubuntu-24.04`). An existing tag can be rebuilt from `workflow_dispatch`, and the run refuses when that tag does not match the version in `mix.exs`. A dispatch with `dry_run` builds and smokes the binaries without publishing a GitHub release. Build, smoke, and publish run in one job so the workflow does not store GitHub Actions artifacts.

The smoke job runs the Linux binary that matches the runner: `linux-aarch64` natively on the arm64 self-hosted runners, and `linux-x86_64` natively on an x86_64 hosted runner. When Docker is available it also runs `linux-x86_64` inside a fresh `ubuntu:24.04` container that must not contain Elixir or Erlang. macOS binaries are published and not executed here.

### Package

- Version 0.20.26.

## 0.20.25

An erased constructor field stays out of the value a host matches on. JavaScript binds that name to `undefined`. C binds a dummy `0`. Rust and Zig keep the same placeholder. A Nat zero whose type is a spec alias stays a Nat zero. Declared `Bool` stays tagged, `{tag: "true"}` or `{tag: "false"}`.

### Manual

- Extending.

### Package

- Version 0.20.25.

## 0.20.24

JavaScript emits a `match` on a variable bound by the enclosing arm. The element a list arm binds is that variable. The inner match may be the arm or an argument of a constructor, and the function may recurse on the tail.

A refusal from the JavaScript backend names the definition it refused, and names the construct when the refusal has one.

### Manual

- Emit.

### Package

- Version 0.20.24.

## 0.20.23

The JavaScript declaration file types a parameterized data type as a generic. `List (A : Type)` is `List<A>`. A field of `A` is `A`, a field of `List A` is `List<A>`, a field of `List (List A)` is `List<List<A>>`, and a field of `List Nat` is `List<Nat>`. An index is not a type parameter, so `Vec A n` is `Vec<A>`.

`Stream` carries its element. A run of `Stream Nat` is `Stream<Nat>`. `muro__uncons` returns a head of that element and a stream of the same element. The seed stays unknown, because the seed is not the element. `Bool` stays the tagged union of `{tag: "true"}` and `{tag: "false"}`.

An exported run that erases a type parameter is generic in the declaration. `length` takes `List<A>`. The module is the same JavaScript: `length(xs)`.

### Manual

- Emit.

### Package

- Version 0.20.23.

## 0.20.22

A JavaScript function value that only passes its argument on to a function of one argument is that function. `tabulate ident` passes `ident`. `measure (length Nat)` passes `length`. A parameter used the same way is that parameter, and an internal function is that function.

A partial application of a function of several arguments stays a closure. `map (plus 2)` is `(m) => plus(2n, m)`. The export `plus` takes both arguments at once, and the closure takes one and remembers the `2`. `(n) => (m) => f(n)(m)` stays two closures: applying it once does not run `f`.

### Manual

- Emit.

### Package

- Version 0.20.22.

## 0.20.21

The Elixir CI job installs Node 22 and runs the JavaScript backend differentials. Those tests fail when `CI` is set and `node` is not on `PATH`. They do not skip. Where `CI` is unset, the same cases still skip when `node` is absent.

### Tests

- `test/muro_emit_js_test.exs` runs the JavaScript differentials under `node`. When `CI` is set and `node` is missing, the file fails. When `CI` is unset and `node` is missing, those cases skip.

### Package

- Version 0.20.21.

## 0.20.20

`mix muro.emit path.muro --backend js` writes `<stem>.mjs` and `<stem>.d.ts` beside the book and prints both paths. `Muro.emit_js/1` returns `{:ok, [mjs, dts]}`. Spec and evidence are omitted. The proof stops at the run image.

The module is an ES module. `node` loads it without a `package.json`. Exported runs are `export function` with one parameter per live argument. `run internal` is a function the module does not export. A lambda is a native arrow function and closes over the bindings in scope. A definition is uncurried. A function value is curried. JavaScript elaborates with `Muro.IR.elaborate(book, closures: true)`. C, Rust, and Zig keep the default closed image and still refuse an unapplied lambda (`c:lambda`).

`Nat` is a bigint: `0` is `0n`, and the host passes `4n`. `Unit` is `null`. Data is `{tag, fields}` with the source constructor name. An atom is the source name as a JavaScript string, without a colon. A pair is a two-element array. A stream is `{seed, env, step}`. `U8`, `U32`, and `U64` are unsigned bigint residues. At the host boundary `I64` is a signed bigint: `-1n` is `I64` −1, and the minimum is `-(2n**63n)`. A signed input is accepted. Inside the module, word operations keep the unsigned residue and match the Elixir backend. Word `Opt` is `{k: "none"}` or `{k: "some", v}`. A word bool is a JavaScript boolean. Declared `Bool` stays the tagged objects `{tag: "true"}` and `{tag: "false"}`, so the canon matches the Elixir backend, and the declaration file types that union. A constructor field stays the residue.

Word operations follow `Muro.Word` and return the same integers the Elixir backend returns. `F32`, `Tensor`, `addt`, and `packI` stay refused. A raw `ν`, `Always`, or `~` inside a `run` stays refused. A book that contains a session, a meeting, or a host placement is refused, and nothing is written. OTP, `--node`, and `repr` codecs are not emitted.

`muro__data`, `muro__uncons`, and `muro__canon` are the host helpers. A self-tail call is a loop. Other named recursion is trampolined, so a deep `Nat` recursion stays within the JavaScript stack. A self-tail `count` of one million steps matches the Elixir backend. A host closure that recurses on itself uses the host stack.

A JavaScript identifier folds `-` to `_`. `golden-silence` is `golden_silence`, and `zeros` stays `zeros`. A name that is already an identifier stays, including `Bit` and `fromMaybe`. A reserved word gains `_k` (`function` is `function_k`). Any other character is an injective `$` escape. Earlier commits of this backend used the C encoding (`golden-silence` was `goldenzdsilence`, and `zeros` was `zzeros`). Two source names that reach one identifier are refused before a file is written, and the message names both. C, Rust, and Zig keep that injective encoding.

`mix muro.gen` and `mix muro.init` accept `backend: js`. A JavaScript entry writes the module and the declaration file. `mix muro.gen --check` compares both files with the book.

### Tests

- `test/muro_emit_js_test.exs` emits the same book as Elixir and as JavaScript, runs the module under `node`, and compares `muro__canon` strings. Streams are compared by a forced prefix. A tail-recursive `count` of one million steps agrees with Elixir, and the host reads `I64` −1 as `-1n`. Those cases are skipped only when `node` is not on `PATH`.

### Manual

- Emit.

### Package

- Version 0.20.20.

## 0.20.19

**Breaking** for generated OTP processes that talk to each other. Regenerate every process in a conversation and run that set as one version. A 0.20.18 image and a 0.20.19 image are not a compatible pair on this wire.

An integer `buffer N` on a paired meeting bounds pending data and choice tokens in that direction. A payload is `{:muro, from, id, value}`. A choice is `{:muro_pick, from, id, bit}`. `id` starts at 0 and increases for the life of the process. The outstanding set holds ids that have been sent and whose ack is not yet applied, and its size stays at most N. It can still contain a token the peer has already consumed, while that ack is in transit. The sender yields while the set is full. The yield applies a peer failure already recorded, and a later ack or failure still runs if the process stays up. The peer sends `{:muro_ack, from, id}` when it consumes that token. The ack returns the credit when `from` is the peer and `id` is still outstanding. Queuing the token does not ack it. A second ack of the same id, an id that was never sent, and `{:muro_ack, from}` leave the set as it is. A retired id is dropped, so it cannot free a later send.

Buffer 0 is that integer bound. Every send yields. A meeting that sends deadlocks, because a send cannot proceed. A `done`/`done` meeting can finish. The meeting written with no buffer is still the source rendezvous. Its OTP image stays an unbounded 3-tuple mailbox, `{:muro, from, value}` and `{:muro_pick, from, bit}`, with no id and no ack.

A paired process, including that nil-buffer meeting, stays alive after its skeleton finishes. It stops `:normal` when its outstanding set is empty, its queue is empty, it is not parked on a send, and the peer has sent `{:muro_settled, peer}`. `meet` still returns `{:ok, left, right, left_ref, right_ref}` once both processes have been started and both have been sent `:muro_go`. The monitors report completion after the handshake. A peer exit whose reason is not `:normal` stops this process with `{:shutdown, :abandon}`, including while it is yielded on credit or waiting to settle. A `:normal` exit before this process has settled is the same abandon. A full buffer yields through that same check, so a `:normal` DOWN already recorded is not left parked when the send stops. A `:normal` exit after it has settled and its obligations are clear is `:normal`. A `:normal` exit after it has settled, while an id is still unacked or a token is still queued, is `{:shutdown, :orphan}` even when the peer never sent `{:muro_settled, _}`. The same orphan is the stop when the peer has settled and this process still holds a token or a queued message. A compatible generated pair that finishes the handshake still stops `:normal`. `stop` is still immediate `{:shutdown, :abandon}`.

`Child.start/1` calls `start/2` with the caller's peer. That process is not paired. Local finish is still immediate `:normal`, on the 3-tuple wire, with no settled message.

The server has one peer. A protocol message is taken when its `from` field is that pid. Another pid does not move credit or the handshake. The field is not a check of which BEAM process sent the term. A data or choice tuple whose `from` is the peer, and whose arity is the other cap's wire, stops `{:shutdown, :incompatible_wire}`. The nil cap and `start/2` use `{:muro, from, value}` and `{:muro_pick, from, bit}`. An integer cap uses `{:muro, from, id, value}` and `{:muro_pick, from, id, bit}`. A message from another pid, and any other term, is still ignored. `meet` gives both sides the same cap. Pairing an integer-cap init with a nil-cap init or with `start/2` is a manual composition, and the process that receives the other arity stops with this reason.

The formal account is the Agda model of the source meeting, and the correspondence hypotheses stated there: bounded queues, the rendezvous when no buffer is written, and a temporal verdict on that model's configurations, with no fairness filter. The executable checker mirrors the model. It is not the theorem. The OTP image is the runtime of this release. Temporal and fairness transfer from the model to that schedule is unproved.

### Manual

- Emit, Sessions.

### Package

- Version 0.20.19.

## 0.20.18

A temporal declaration that holds prints `temporal <name>: holds in <N> reachable states, <M> transitions`. `<N>` is the number of reachable configurations. `<M>` is the number of entries in the successor table of that same search: a left step, a right step, and the finish self-loop at a finished configuration. It is not the breadth-first parent map. The graph is built once per meeting. A liveness refusal is the path to the cycle, then `then forever`. An empty stem no longer copies the cycle onto that path, so a cycle at the start has no `after` list. On a meeting the checker has accepted, a fragment formula is accepted exactly when every infinite run from the start satisfies it (`Satisfies`, under `NoStuck`; `check-sound`, `check-complete`). The source meeting has the same verdict when `Frag` holds of both processes, both are `echoOk` and `muOk`, `graphOf` is `gok`, and `initS` is `just` (`check-yes`, `check-no`). The configuration set is finite, which is why the walk ends. Finiteness is not a proof of `eventually` or `leads_to`. There is no fairness filter.

### Manual

- Temporal.

### Package

- Version 0.20.18.

## 0.20.17

**Breaking.** An Elixir function name folds `-` to `_`. A name whose fold is already a function name takes that fold: `golden-silence` is `golden_silence/0`, as in 0.20.1 and earlier. A plain name stays itself. The `muro__` escape is only for a name the fold cannot make plain (`Bit`, `and`, `?`, `!`). Two source names in a book, including imported packages, that reach one host spelling are refused at check, and the message names both. `mix muro.gen` prints the host names that changed when a committed module's header is older than that spelling rule.

### Manual

- Emit, Committed modules, State machines, Examples, Closed equations as tests, CSHRL.

### Package

- Version 0.20.17.

## 0.20.16

A library binary successor, as `std:suc_bin.muro`. Inductive Nat stays the primary number type. Machine integers (`U8`, `U32`, `U64`, `I64`) stay fixed-width residues and do not replace this book. `List Bit` is a numeral, least significant bit first, and leading zeros are allowed. `sucBit`, `sucBits`, and `sucBin` are a Mealy machine: the carry is the state, and `sucBin` starts at `I`. `fromBits` reads a bit list as a Nat. No host integer is used, and there is no fixed width. `sucBin-corresp` is `fromBits (sucBin (toBits n)) ≡ suc n`, by induction on the bit list and on `n`. The bits of 11 step to the bits of 12.

### Library

- `lib/muro/std/suc_bin.muro`. `import "std:suc_bin.muro"`. The book imports `list.muro`. `double` is `run internal`, the place-value shift `fromBits` needs.

### Tests

- The file checks. Emit omits the proofs and keeps `double` as `defp`. `sucBin` of the bits of 11 is the bits of 12, and `fromBits` reads both.

### Manual

- Library: the binary successor. Host representations: `std:suc_bin.muro` is not an interned-name target.

### Package

- Version 0.20.16.

## 0.20.15

`U8`, `U32`, `U64`, and `I64` are fixed-width residues. `U8` is ℕ modulo 256, `U32` modulo 2^32, and `U64` modulo 2^64. `I64` is those 64 bits as two's complement. `addi`, `subi`, and `muli` wrap. `addc`, `subc`, and `mulc` return `Opt` and are `wsome` exactly when the result fits: below 2^w for an unsigned word, and in [−2^63, 2^63−1] for `I64`. `divi` and `remi` return `Opt`, empty for a zero divisor and for signed division of the minimum by −1. Division truncates toward zero and the remainder takes the sign of the dividend. `eqi`, `lti`, and `lei` return `WBool`. `andi`, `ori`, `xori`, and `noti` are bitwise. `shli` and `shri` are total: an amount at or past the width yields 0, except a signed `shri`, which sign-extends. `toU8`, `toU32`, `toU64`, and `toI64` reduce modulo the width. `toNat` returns the residue as a closed numeral. Word operations and that numeral reduce as machine integers, so a residue near 2^32 or 2^64 does not run out of fuel. `asU8`, `asU32`, `asU64`, and `asI64` are the only casts. There is no implicit coercion.

`ofNat∘toNat`, `toNat∘ofNat`, `wrapAdd-mod`, `wrapSub-mod`, `wrapMul-mod`, `checkedAdd-iff`, `checkedSub-iff`, `checkedMul-iff`, `div-iff`, and `rem-iff` are in `agda/Muro/Word.agda`, checked under `--safe`. C, Rust, and Zig pass the words by value. Signed C wrapping goes through `uint64_t`. A shift past the width and a division by zero are not evaluated. Elixir emits the residue as an integer. `F32`, `Tensor`, `addt`, and `packI` stay refused (`c:machine`). The book is `examples/fnv.muro`. The page is [Machine numbers](manual/machine.md).

### Manual

- Machine numbers, Grammar, Terms, Emit, Limits, Examples, Closed equations as tests.

### Package

- Version 0.20.15.

## 0.20.14

This release follows 0.20.13.

A numeral bound on a nat field of a constructor is a finite split, and a `run` that reads any number of finite factors decides an arm by the product of those splits. `(slot : Nat) {slot ≤ 1}` admits `0` and `1`. The left side is that field and the right side is a canonical decimal. `{slot ≤ 00}`, `{slot ≤ suc 0}`, another field, and an earlier name are `a field bound is a numeral`. A bound on a field that is not a nat is `a field bound is on a nat`. Building the value needs the same evidence as a bounded nat payload, so `put (req 1)` is within the bound and `put (req 2)` misses it. A field the `run` binds and does not read is not a factor. Two bounded fields are the product of their widths. A mix of constructors is the sum of those products. A second bounded nat, and three or more finite factors, are that product. The two-factor derivation of one bounded nat and one bit or declared data payload stays. `enum-size` is the product of the factor widths, `data-size` is the sum over constructors, and `in-product` with `member-admitted` is the tuple. There is no fuel and no budget. An unbounded nat, a vector, a pair, a record, a unit, a `_` wildcard, and a recursive field the `run` reads stay refused. The book is `examples/bounded-fields.muro`. The pages are [Sessions](manual/sessions.md), [Terms](manual/language.md), and [Limits](manual/limits.md).

### Manual

- Sessions, Terms, Data, Grammar, Limits, Extending.

### Package

- Version 0.20.14.
## 0.20.12

`Muro.Lexer` classifies the words of the language. Declaration words, session and protocol words, choreography words, type formers, and the builtin types each have a kind. Numerals, strings, comments, and punctuation do too. Operators include the forms the parser accepts, among them `≤`, `→`, `λ`, `Π`, `×`, `⊎`, `≡`, and `⊸`, and the evidence mark `⊢`. The lists live in `Muro.Words`. The parser and the lexer both read them. Whitespace is its own token. `Muro.MakeupLexer` maps each kind onto a Makeup tag, and a token the language accepts is not an error. A parsed definition carries `:extent`, the byte span from its first word to the first byte the parser did not consume.

### Package

- Version 0.20.12.

## 0.20.11

A payload stops before a token that begins something else. The words are `def`, `data`, `session`, `conform`, `meet`, `place`, `scheme`, `move`, `endpoint`, `read`, `talk`, `choreography`, `seat`, `link`, `relay`, `import`, `param`, `where`, `nu`, `ν`, `end`, `send`, `recv`, `choose`, `branch`, `rec`, `case`, `on`, `done`, `stop`, `put`, `get`, `pick0`, `pick1`, `cover`, `over`, `say`, and `offer`. `temporal <name> :` and `repr <name> :=` stop as well. A name followed by `->`, `→`, `chooses`, or `:` is the next interaction or a branch label. `)` and `}` stop, and `end` closes a choice. A recursion variable in scope is the continuation (`send Bool X`). Parentheses still group a payload (`(Reply)`, `(Maybe (List Nat))`). Omitting `end` after the payload is a parse error at that point, and the message says `end` was expected. The next declaration stays where it is. A vector length is still a numeral or a name, and a token from that list is not a length.

A declared data type used as a payload takes exactly as many arguments as its declaration has parameters. The wrong count is refused at that declaration: `Reply takes 0 arguments, given 2`. One parameter is `argument`. A count that matches, when the declaration is indexed, has a parameter that is not `Type`, or has a field that is not a payload, stays `ill-formed payload`. `send Count end`, where `Count` takes a nat, is `Count takes 1 argument, given 0`.

A payload type named with one of those words is refused. A constructor named `import` or `where` is refused, because a constructor list stops at the next book entry, and that entry includes `import` and `where`. A constructor such as `place : Box` stays a constructor. The books in this repository did not use those words as a payload type or as a constructor of that name.

### Manual

- Grammar, Choreography, Terms, Sessions, Limits.

### Package

- Version 0.20.11.

## 0.20.8

A `choreography` declaration names roles and one global type. Projection gives each ordered pair of roles a binary session: `end`, `send`, `recv`, `choose`, or `branch`. A message is `send` for the sender and `recv` for the receiver. A choice by a role on that pair is `choose` or `branch`, nested to the right when there are more than two branches, and the choice stays even when the arms agree. A role that is neither end of the choice has a session only when every branch projects to the same session. Otherwise the checker names the role and the branches that disagree. A duplicate role, an unknown role, a self-interaction, a duplicate branch label, and a choice with fewer than two branches are refused. `project-sound` and `project-complete` say the function returns a session exactly when `g ↾ r / s ≡ b` derives it. `pairwise-dual` says the two directions are dual whenever that projection exists, including a pair that never interacts. The module is `agda/Muro/Choreo.agda`, checked under `--safe`. The choreography is spec. The emitters skip it. `session name := seen role with role in choreography` is that projection. `mix muro.check` prints `choreography <name>: <role> with <role> = <session>` after any temporal lines. A book with no choreography prints what it printed before. The book is `examples/two-phase-commit.muro`. The page is [Choreography](manual/choreography.md).

### Manual

- Choreography, Grammar, Limits, Extending, Examples, Terms.

### Package

- Version 0.20.8.

## 0.20.7

A meeting's explored configurations are data. The same walk that accepts the meeting records each state, the transition that reached it, and the source location of the step. Moving one process step and asking again returns the refusal and that step's location as data. `Muro.Explore.graph/1` draws one node for each spec, evidence, and run, one edge for each use, and hangs those configurations on the session the meeting belongs to.

`Muro.Emit.outline/3` returns the names, signatures, layouts, and clauses of the OTP, FSM, C, Rust, and Zig emitters without writing source. Each outline is built from that emitter's own intermediate form. C, Rust, and Zig read the `Muro.IR` image they emit from. Names come from `Muro.Emit.Name` and `Muro.Emit.elixir_names/1`.

`muro ui path.muro` prints how to install `muro_visor` and open the book, with a link to this manual. The compiler does not start the explorer. The compiler and the release binaries do not depend on Phoenix. `muro_visor` 0.1.0 is its own package.

### Manual

- Visual explorer: the book as a graph, the backend outlines, and how to install `muro_visor`.

### Package

- Version 0.20.7.

## 0.20.6

A `temporal` declaration states `always`, `eventually`, or `leads_to` of one buffered meeting. The meeting stays its own entry. A book check explores each meeting once. Every temporal declaration of that meeting reads the recorded outcome, including the configuration graph. A meeting that does not check is skipped. The declaration is evidence. The emitters skip it, including the Zig backend, and `--fuel` does not change its verdict. `mix muro.check` prints `temporal <name>: holds in <n> reachable states` after the version line. A book with no temporal declaration prints what it printed before.

The formula is decided on the configurations reachable from the start. Liveness pruning is linear in that region: a configuration is removed when its surviving out-degree reaches zero, and the membership set, the predecessors, and the out-degrees are built once (`Muro.Temporal.Live`). `Decide.check-sound` and `Decide.check-complete` say the decision accepts exactly when every infinite run satisfies the formula. A refusal is a valid counterexample, and an infinite run that misses the formula (`Decide.cex-sound`). A finished configuration stutters. `solo-bounded` bounds a stretch of one side by the room in its queues, and `every-run-fair` says a run that never finishes takes both sides infinitely often, so the grammar has no fairness clause. The source fragment elaborates to the compiled process (`elab` of the echo and the spin, by `refl`) and the two starts agree (`init-sim`). Every source step is the graph step on the projected configuration (`sim-fwd`). A graph step on a left put whose place is already that put is the source put (`bwd-put`). Under the cursor `Hold`, a graph step other than the stutter is the source step (`sim-bwd`), and a halted source configuration is a halted graph configuration (`final-iff`). `SourceShape`, every source-reachable view being `Shape`, holds exactly when `NoStuck` does (`source-safe-iff`). The source meeting satisfies the formula exactly when the graph does (`transfer`, `check-yes`, `check-no`), for `always`, `eventually`, and `leads_to`. A refusal is a source run (`cex-source`). `SourceSafe` is the weaker final-or-step predicate. `inj-fwd` and `inj-bwd` embed one finite `Muro.Async` step as a source step of `inj`, and `safe→nostuck` says a safe finite meeting is `NoStuck` under `graphOf ≡ gok`, `initS`, and `echoOk`. `inj-bwd` takes `Safe` and a step other than the stutter. `muOk` of the injection holds whenever `Frag` does. `inj` is `sout` or `pOut` for a bare arm, an arm list other than the declaration, a constructor the declaration does not inhabit, an ill-typed echo, an open index, a second in-scope binding, or a name that occurs twice anywhere in the process. The statements and the refusals are in [Limits](manual/limits.md). The page is [Temporal](manual/temporal.md). The book is `examples/temporal.muro`.

### Manual

- Temporal, Sessions, Grammar, Limits, Extending, Examples.

### Package

- Version 0.20.6.

## 0.20.4

`--backend zig` writes `<name>.zig` next to the book and prints that path. It prints the same closed run as the C and Rust backends: `run` and `run internal`, `Nat`, `Unit`, user data including indexed data, `match`, and streams. A lambda applied on the spot is a local. Erased arguments are dropped. Spec and evidence are omitted. `Nat` and user data are tagged unions. A fieldless constructor is one static value. `match` is `switch`. A stream is a seed, an environment, and a step. `run internal` is a private function. A function that allocates takes `muro__allocator: muro__std.mem.Allocator` first and returns an error union, so the caller can pass a `muro__std.heap.ArenaAllocator` and reset it. `muro__from_u64` builds a `Nat` and `muro__to_u64` reads it back. A spec alias is revealed where the text reads a `Nat`, a pair, or a stream. Every identifier in the C, Rust, and Zig text is either a source spelling or a generated name. A source spelling is an injective encoding of the source identifier. It gains `_k` when that encoding is a keyword, a primitive, or a host name, and a numeric suffix when the spelling is already taken. It contains no `__`. A generated name, a helper, a step, a constructor argument, or a temporary, is `muro__` plus a tag and always contains `__`, including after a suffix. `muro_step` and `muro-step` stay apart from `muro__step_2`. `a-b`, `a_b`, and `a_b_2` stay three identifiers. C allocation is `muro__ALLOC`. A lambda applied on the spot binds an argument of a spec alias at that argument's layout, so a zero stays a Nat. A pattern binder hidden by a later binder of the same name is discarded. A binder is claimed against every name visible in its scope, including type names. Rust reserves primitive types and the prelude names its runtime uses, and it names `u64` as `::std::primitive::u64`. Zig reserves its keywords and primitives, including `u64`, `bool`, `type`, and `anyopaque`. A source `uint8_t` encodes to `uint8zut`, so it does not spell the C typedef. **Breaking.** An Elixir function name stays the source name when that name is already a function name (`foo_bar`, `fromMaybe`, `read`). Otherwise it is `muro__` plus the encoding, so `Bit` is `muro__Bit`, `foo-bar` is `muro__foozdbar`, and `and` is `muro__and`. Those do not take `bit`, `foo_bar`, or `muro_and`. 0.20.17 restores the hyphen fold. Every run is named in book order before a backend drops internal or non-`Nat` runs, and the Elixir, NIF, OTP, FSM, and ExUnit outputs use that name. The C symbol the NIF calls is still the spelling. Every function, callback, and module attribute an Elixir template defines is reserved, taken from the template text, so a meeting or a run of that name compiles and runs. An escaped constructor tag is decoded once, against the constructors of the declaration being matched, so `Session.eval_run/3`, the OTP reader, and the FSM reader map `:muro__iszdon` back to `is-on` when that declaration has `is-on`, for an atom and for a tuple. A source constructor already in hand is not decoded again, and a declaration that has both `is-on` and `muro__iszdon` does not confuse them with another declaration's `muro__iszdon`. A named split uses its own arms. A scalar outside the source alphabet is `zn` and six hexadecimal digits, so `U+10000` does not spell `U+1000` followed by a digit, and `Name.decode/1` is the inverse. A term the C backend refuses is refused here, with the same reason. The text is Zig 0.15. `zig` translates it. The proof stops at the run image.

### Manual

- Emit: the Zig file.
- Emit: one Elixir host spelling for a run, shared by Elixir, NIF, OTP, FSM, and ExUnit.
- Emit: template helpers are reserved from the template text, and an escaped constructor tag round-trips.
- Emit: a scalar outside the source alphabet is six hex digits, and a host tag is decoded once against the declaration being matched.

### Package

- Version 0.20.4.

## 0.20.3

The ordinary library is five checked books compiled into the compiler: `bool.muro`, `le.muro`, `list.muro`, `maybe.muro`, and `ord.muro`. `import "std:list.muro"` loads that copy. The same bytes are used from a Hex package, from the self-contained executable, and from a checkout. A missing name lists the books. A path that leaves the library is refused. A book reached twice joins once. A relative import inside a library book stays in the library.

`Le` is ≤ on `Nat`, with reflexivity, transitivity, and `max` with its monotonicity lemmas. `List` has membership and lookup. `Bool` has `not`, `and`, and `or`. `Maybe` has `fromMaybe`, `isJust`, and `isNothing`. `Ordering` compares `Nat`, sound against `Le`, and pairs compare lexicographically. The second components of a pair are compared only when the first ordering is `eq`. `examples/list.muro` and `examples/maybe.muro` import those books. `examples/sort.muro` imports `std:list.muro`.

The book hash includes an imported library book as `std/<file>`. The prelude stays out of the hash. The version pin covers the checker, the emitter, the prelude, and this library.

### Manual

- Library: each book and what it provides. Terms, Packages, Grammar, and the `muro check` help name `std:`.

### Package

- Version 0.20.3.

## 0.20.1

A received nat whose bound is a numeral `w` splits into `0` … `w`. A direct `case` writes those arms in order. A `run` that reads the nat is evaluated at each value, and the protocol arm is the constructor it returns. The process still covers every numeral. A `run` of that nat and one declared data payload is the product of the splits. The judgment also counts a bit. `Bit` is a payload, not a term, so a `run` in a file does not take it. A sender of a literal or a computed numeral is checked on the arm that value selects. A meeting, including `buffer 1`, runs the arm of the value that arrived. The arm label is the decimal spelling, so `| 0 =>` is zero and `| 00 =>` is not.

An unbounded nat, a bound that is a name, a `_` wildcard, a pair, a record, a vector, and unit stay refused. A second bounded nat and a run of three or more factors stay `the run does not decide an arm`. A constructor field still carries no bound.

`in-split` and `split-bound` in `agda/Muro/Session.agda` say every value in `0 … w` is in the split and every member is within the bound. `enum-size` says a run's split has the product of the factor widths, with no fuel. `val-sound` and `rows-at` say a covering process conforms on every value the bound admits. `bound-recv-decides` is that decision for bound `1`. `meet-agrees` in `agda/Muro/Meet.agda` says the meeting of a literal numeral takes that arm.

### Manual

- Sessions, Limits, and Grammar: a numeral bound is a finite split. `examples/bounded-split.muro`.

### Package

- Version 0.20.1.

## 0.20.0

**Breaking:** A bare stream unfold whose head reads the seed binder and whose tail mentions the block is refused, wherever that unfold occurs in the body: under a pair, an application, a match, a λ, or another unfold. The tail of a bare stream is the next seed, so that mention is the next head. The error is `<name> productivity: unguarded recursive call`. The head reads the binder when the binder occurs in it. A match, an annotation, a unit match, a rewrite, or an empty motive does not hide that occurrence.

Rewrite: a head that ignores the binder, `(0, f n)`, or a tail that does not mention the block, `(k, suc k)` or `(0, 0)`, as in `examples/nats.muro` and `examples/zeros.muro`. A declared family is unchanged. Its tail is the next proof, and a head that reads the binder may call the block. `accepted-productive` observes those nested unfolds: `Seen` follows every subterm the productivity walk enters.

`accepted-productive` in `agda/Muro/Productive.agda` says that if `checkSig` accepts the signature, every run or evidence definition is observable at every finite depth. Each head is block-free and the observation does not re-enter the block. A λ is observed at every block-free argument. The block is the definition's component. Closure of that component follows from the fuel-free reachability, with no fuel. Normalisation of a block-free head (`Empty-evid`) and termination of an accepted block by the descent check are separate theorems.

### Manual

- Streams and Limits: the theorem.

### Package

- Version 0.20.0.

## 0.19.7

`muro` with no arguments, `muro --help`, `muro -h`, and `muro help` print the same usage and exit 0. The page names the version, every command and what it does, the global flags, a short getting-started flow, examples, and where the manifest lives: `muro.toml`, or `[package.metadata.muro]` in `Cargo.toml`. `muro help <command>` and `muro <command> --help` print that command's arguments, flags, defaults, examples, and exit codes, and do not run the command. An unknown command or flag names itself on standard error, then the one-line usage and `run muro --help`. A usage error or a hint from the executable names `muro init`, `muro gen`, or `muro deps.get`, not the Mix task. The overview prints an em dash. If mise says `No versions found` or a 404 from `mise-versions.jdx.dev`, run `mise settings set use_versions_host false`, then `mise use -g github:murolang/muro@VERSION`. The Mix tasks are unchanged.

### Manual

- Start, For agents, and The executable: the mise version mirror, and the usage the executable prints.

### Package

- Version 0.19.7.

## 0.19.6

A self-contained `muro` executable checks, emits, and commits modules on a machine with no Elixir and no Erlang. It carries its own Erlang runtime. `muro.toml`, or `[package.metadata.muro]` in `Cargo.toml`, is the manifest where there is no `mix.exs`. `muro gen` writes C, Rust, and Cortex-M assembly as well as Elixir. A C target's source includes the header written beside it, named from the target stem. `muro init` reads the directory and writes one manifest. An existing manifest at `muro.exs`, `muro.toml`, or `[package.metadata.muro]` is left in place; init prints a diff in that file's format and does not create a second one. `muro skills add` writes the agent block into `AGENTS.md`. The block is read from `manual/for-agents.md`, and that file is in the Hex package. The markers are whole lines, including a trailing carriage return, and an inline mention is left alone. The file's line endings stay. A tag builds the four binaries and smokes the Linux one before any asset is attached to the GitHub release. A failed smoke publishes nothing. `mix muro.emit --backend c` builds a NIF only when the working directory is the loaded Mix project. Outside that directory it writes the `.h` and the `.c`, the same files as the executable. `muro init --backend` stores that backend as the manifest's top-level `backend`, including `backend: :elixir` in `muro.exs`. Without the flag, a Mix project still omits the key. A `Cargo.toml` header outside `[package.metadata.muro]` may quote a key (`[target.'cfg(unix)'.dependencies]`, `[target."x86_64-pc-windows-msvc".dependencies]`). The reader skips that table, including a multi-line string or array, and still reads the muro table with the restricted subset. The executable loads `:public_key`, `:ssl`, `:inets`, `:crypto`, and `:asn1` so `muro deps.get` can open HTTPS where no Erlang is installed. Mix records the code path before that boot step, so the fetcher loads the copies that sit beside `:muro` in the release. They are not Hex dependencies. The wrap is a production build, so the executable does not print unpack debug lines. The Mix tasks stay and call the same functions. The Hex package gains no runtime dependency.

### Manual

- The executable: the binary, `muro.toml`, the TOML subset, init, and `muro skills add`.
- Start, Committed modules, and For agents: the path without Mix.

### Package

- Version 0.19.6.

## 0.19.5

A false equation between two stuck calls of the same definition is a conversion failure. The checker used to unfold both calls, miss the clash, and report `out of fuel`, and the work doubled for every two units of fuel.

A definition applied to arguments unfolds only when that unfolding makes progress: the match it reduces to fires on a constructor. The arguments are compared first. If they convert, the applications convert. If that comparison runs out of fuel, conversion stops. A definite mismatch unfolds once. While that unfolding is already in progress and the match does not fire, the application is neutral and the argument mismatch stands, so the failure is the same at every fuel. Fuel is one budget shared by the argument comparison and that unfolding. `out of fuel` means that budget was spent.

A definition that ignores an argument, and one that matches on a later argument and reduces both sides to the same term, still converts after that one unfolding.

`mix muro.mutate` compares a mutant with the original at a quarter of `--fuel` (at least 1, and less than `--fuel` when `--fuel` is greater than 1) and re-checks depending definitions at the full fuel. Each mutant prints `<id> <operator> <outcome>` on standard error as it is classified. A mutant that changes a passed-along argument and makes a theorem false is `killed`.

### Manual

- Identity, Limits, and Extending: when a definition unfolds, and that fuel is one budget.
- Mutation: the equivalence probe and the progress line.
- For agents: a `cannot convert` failure is not fixed by raising the fuel.

### Package

- Version 0.19.5.

## 0.19.4

`S else v` in a generated repr no longer emits a `muro_repr_else/4` clause that Elixir 1.19 and later report as never used. A book with an open map and a fallback whose shape cannot return `{:ambiguous_key, key}`, such as `optional (boolean else false)`, compiles with `--warnings-as-errors`. The fallback still replaces an error at its own position. It still does not replace `{:ambiguous_key, key}`. A numeral fallback still does not replace `{:nat_too_large, v}`.

### Package

- Version 0.19.4.

## 0.19.1

Outside spec, a seed that mentions the block is refused when the head or the tail of the step reads the seed binder. The refusal is `<name> productivity: unguarded recursive call`. A seed neither component reads stays accepted, including a descending call discarded before the step whose tail is a guarded call. A block-free seed may occur in the head or in the tail.

`agda/Muro/Productive.agda` proves that a guarded tail unrolls to every finite depth (`guarded-unrolls`) and that the observations `obs-stream` and `obs-fam` read a block-free head at every depth, under the hypotheses in that module. `checkSig-nu` extracts the productivity check from an accepted signature. `checkSig-guarded` reads that check: every syntactic unfold in an accepted run or evidence body has the guard and the seed fact (`AllUnf`), and a one-λ pair yields `HeadSeed` and `SeedCovered` (`unfFacts`). `SeedCovered` is the tail not reading the seed, the head reading it, or the seed not mentioning the block. Closure of `component` (`BlockClosed`), a stream call tail, normalisation of the head, and termination by descent stay open. ⊢ is unchanged.

### Manual

- Streams and Limits: the theorem, the seed rule, and what is still not a theorem.

### Package

- Version 0.19.1.

## 0.19.0

**Breaking:** An open-map decode that used to succeed when the host map carried a declared key in another form (atom vs string) now returns `{:error, {path, {:ambiguous_key, k}}}`. Callers that send such maps must send the declared form.

`map open` still ignores a key that names no declared key, so metadata stays legal. It refuses a key that is not declared when that key names a declared key in the other host form: an atom whose `Atom.to_string` equals a declared string key, or a string equal to the name of a declared atom key. The error names the form that was not declared, including when both forms are present. Several collisions report the one whose declared key comes first in the repr, before any field value is decoded, so the result does not depend on map iteration. A nested open map reports the inner map's path. `S else v` does not replace this error. A closed `map` still returns `{:unexpected_key, k}`. `map_of` has no declared keys and is unchanged. Encoding is unchanged.

### Manual

- Host representations: the rule next to `map open`, the error, and that `map_of` is unaffected.

### Package

- Version 0.19.0.

## 0.18.4

`mix muro.mutate path.muro` reports which evidence constrains each `run` definition. For every `run` and `run internal` definition in the file it builds type-preserving mutants, in a fixed order, and re-checks the definitions that mention the mutated name. Evidence, spec, data, and the prelude are left unchanged. A mutant the checker rejects is discarded and counted. A mutant whose body converts with the original, under `Muro.Check.conv/4` and the book's fuel, is `equivalent`. A mutant that makes a depending definition fail is `killed`, with that definition's name and location. A mutant the fuel cannot decide is `out_of_fuel`. A mutant that type-checks, whose conversion with the original fails within the fuel, and that leaves every re-checked definition checking, is `surviving`.

`--only name` may be repeated. `--max-mutants-per-def N` caps candidates per definition (default 100). `--max-survivors N` exits 1 when more than `N` survive. `--json` prints the same report as one object. `--fuel` is the checker's fuel and applies to the original check. A book that does not check is refused with exit 2 and is not mutated. The text header records how many evidence definitions were re-checked. The manual page is [Mutation](manual/mutate.md).

### Package

- Version 0.18.4.

## 0.18.3

A git package may leave out both `tag:` and `ref:`. `{:git, url}` and `{:git, url, []}` are the same spec, and `{:git, url, root: "priv/muro"}` is that spec with a directory. The fetch is `git clone --depth 1` with no `--branch`, so the clone follows the remote's default branch, whatever that branch is named. The lock records the commit. `version` is `<branch>@<sha7>`, the same shape as a branch `ref:`, and the `conforms to` line uses it. The branch name is read from the clone. A remote whose HEAD names no branch is refused, and the message says to add `tag:` or `ref:`. `mix muro.deps.get` resolves the spec again on every run. `mix muro.check` and `mix muro.gen` still read only `muro.lock` and `muro_deps/`.

`tag:` and `ref:` are unchanged, including the lock text. Naming both is still an error. An unknown option is still refused, and the message names the key.

### Manual

- Packages: the pin-free git spec, next to `tag:` and `ref:`.

### Package

- Version 0.18.3.

## 0.18.2

An unfold step may mention its recursive block in the tail only as a call: a member of the block applied to arguments that do not mention the block, a pair of such tails, or a nested unfold whose seed, binder type and head do not mention the block and whose own tail is guarded. `tail p`, `snd (uncons p)`, and `let (a, b) = uncons p in b`, inside the definition of `p`, were accepted. Each forces `p`. With a stream that breaks the predicate at a later element, that acceptance was a closed `evidence Empty`. The checker refuses them with `unguarded recursive call`, reported as `<def> body: unguarded recursive call`. `head`, `match`, and `rewrite` on the block in a tail are the same refusal. A tail that is the block applied to block-free arguments, a pair of guarded tails, or a nested unfold with a guarded tail still checks. `examples/always.muro` is unchanged.

The same test is in the Agda checker. `GuardedTail` is that tail as an inductive relation, `guardedTail-reflects` says the boolean test reflects it, and `checkUnfold-guarded` says an unfold the checker accepts outside spec has, after whnf, a block-free head and a guarded tail. The judgment records the pair and does not recheck the guard, so productivity is still not an Agda theorem.

### Manual

- Streams: the tail rule, in words and in the rule form.
- Limits: the guard, the two lemmas, and that productivity is still not a theorem.

### Package

- Version 0.18.2.

## 0.18.1

`mix muro.emit path.muro --backend fsm` prints one module for the book's sessions. Each session is a child module, the stem plus `Fsm`, then the session name (`MeetFsm.Ping`). The module is pure: no process, no transport, and no dependency on Muro at run time. A host that already has an RPC, an HTTP exchange, a queue, or a websocket threads the state through `init`, `send`, and `recv`, and asks `done?` at the end.

`send/2` and `recv/2` return `{:ok, state}` or `{:error, {:unexpected, step, expected, value}}`. `value` is the host's value, unchanged. `step` names the action in the source protocol, for example `examples/meet.muro:6 session back: first send Nat`. `expected/1` is `:done`, `{:send, type}`, `{:recv, type}`, `{:send_pick, [:b0, :b1]}`, or `{:recv_pick, [:b0, :b1]}`. A choice is `{:pick, :b0}` or `{:pick, :b1}`. A bit index is the bit itself.

`check_trace/1` accepts a prefix of one end's exchange. A log may be cut short, and a `rec` protocol never reaches `end`. `check_trace(trace, complete: true)` also requires the protocol to be at `end`. A session with parameters takes those nats as `init` arguments, and `check_trace/2` takes `args:`.

The wire form is the one the OTP image carries. A nat is an integer, a bit is `:b0` or `:b1`, unit is `:tt`, a pair is a tuple, a record is a map, a vector is a list of the length the type says, and a constructor is an atom or a tagged tuple. An evidence payload is that nat, and the machine also checks the bound the evidence stands for. A nat above the bound is refused. The OTP image checks only that the value is a nat. When the book has a `repr` (#131) for a payload type, that type's host form is the repr: `decode_<type>/1` returns `{:ok, value, table}`, the value is checked, and the table is dropped. A value the codec rejects is `:unexpected`.

The machine takes the same arm a meeting would: a bit index, the constructor just exchanged, or a `run` of that value. The run is the emitted function. A nat above 100_000 is refused at that call, before a Peano term is built. State is opaque. Hosts store it and compare it with `==`.

A book with no session is refused. A protocol the machine cannot evaluate, including a talk, an unevaluable bound or length, and a `run` it cannot call, is refused at emit time and names the session. Nothing is emitted for part of the book. `--node` and `--imports` with this backend are refused. The OTP backend is unchanged. One module is one session.

`kind: :fsm` in a manifest writes the same module. `impl:` and `imports:` on that entry are errors.

### Manual

- State machines: the API of one end, the wire form, evidence bounds, `repr` payloads, and what emit refuses.
- Emit, Sessions, Committed modules, Examples, and For agents point at that page.

### Package

- `scripts/archive-smoke.sh` generates `examples/meet.muro` as `kind: :fsm` inside a host and walks one end.
- Version 0.18.1.

## 0.18.0

**Breaking:** Every `decode_<type>` now returns `{:ok, value, table}` instead of `{:ok, value}`. Match the three-tuple, and keep the table to encode. Every `encode_<type>` now takes `(value, table)`, and the arity-1 form is gone, so regenerate every committed module with `mix muro.gen` and update each caller. A book that uses no names gets an empty table and needs only the mechanical change.

This extends the host representation from #131. `interned string` maps a UTF-8 binary, of any length including empty, to an index in one table shared by the whole decode. The target is `Nat`, built as the same Peano term `integer` builds, or a binary-numeral type recognised by shape: a declared type with no parameters and no indices, one nullary constructor in any declaration position, and two unary constructors of the type itself, in declaration order. The index is the bijective base-2 numeral, so every index has one term and every term has one index. Any other target is refused at `mix muro.check`, and the message names the constructor, the field, the type, and those two targets. `repr Nat := interned string` stays `Nat is represented by integer`. A whole-body `interned string` on a type with more than one constructor is refused: a name is a field.

The table hosts may rely on is `%{by_name: %{binary => index}, by_index: %{index => binary}}`, dense from 0, each map the inverse of the other. It is built only with `muro_repr_table_new/0`, `muro_repr_table_new/1` (distinct binaries; the position is the index), and read back with `muro_repr_table_names/1`. Those names are on the helper collision list. A table that does not have this shape raises `ArgumentError` naming the function. `decode_<type>/1` starts empty. `decode_<type>/2` starts from the table the host passes, so a name it already knows keeps its index. The table grows in first-seen order, and that order is the repr's traversal, not map iteration: fixed keys in the order written, lists in element order, a `map_of` in sorted wire-key order, and inside one pair the key before the value. A failed decode returns no table. A new index above `@muro_repr_nat_max` is `{:too_many_names, max}`. Encode looks the index up and never extends the table. A missing index, or a name reserved by a sibling string literal, raises `ArgumentError`.

An `interned string` arm of a choice accepts every string except the string literals sibling arms of that same choice name directly, whatever the declaration order. Two such arms overlap. A string reached only through a type reference is not reserved, and the arms overlap. A binary that is not valid UTF-8 is `{:not_string, v}`. A non-binary that matches no arm stays `{:no_variant, names, v}`.

`map_of K => V` decodes a map into a list of pairs or of a two-field record. The list is sorted by the wire key in host term order (`{key, is_float(key)}`), so `1` comes before `1.0` and the order does not change after 32 keys. A key failure is at `{:key, wire_key}`. A value failure is at `wire_key`. Two wire keys that decode to one Muro key are `{:keys_collide, a, b}` at the map, with the wire keys in that order. It is an error, not a merge. Encode raises `ArgumentError` on a duplicate wire key and names the key. `decode(encode(v), table)` equals `v` only when the list was already sorted that way. A non-map is `{:not_map, v}`. `%{}` is the empty list.

`S else v` is an opt-in fallback. Strict stays the default. `else` binds looser than `list`, `optional`, `nullable`, and `map_of`, and parentheses are that shape. It may follow only `boolean`, `integer`, or a type with its own repr, and only inside a component, not as a whole repr or a whole choice arm. The value is a nullary constructor of the field, or a `Nat` numeral at most the guard. It replaces an error reported at the position of that shape: a present non-boolean, a present non-integer or a negative integer, or a named type that fails at its own root. It does not replace a missing map key, an error deeper inside, or `{:nat_too_large, v}`. `optional (boolean else false)` decodes a missing key to `nothing` and every other present value, `nil` included, to `just false`. A present `nil` under a plain `optional` stays `{:nil_not_allowed, nil}`. `nullable` still takes `nil` as the nullary constructor before the fallback. Encode ignores the fallback, so encode of a decoded fallback is not the original wire value. The ambiguity check sees the inner shape.

There is no arity-1 encode, including in a book with no names. A later `interned string` must not change what callers write. `flatten` of `%{k => [v1, v2]}` is not supported. A book states the item as a record of key and value. The codec does not parse JSON and does not keep the unknown keys of an `open` map.

### Manual

- Host representations: the table, `interned string`, `map_of`, `else`, and the new error reasons.
- Emit, Committed modules, Grammar, Data, Examples, and For agents follow the new return shape.

### Package

- `examples/repr_names.muro` decodes a map keyed by free-form names, with `"read"` falling back to `false`.
- `scripts/archive-smoke.sh` calls `decode_entry` and `encode_entry` with the table, and runs the names book inside the host.
- Version 0.18.0.

## 0.17.0

**Breaking:** Every ExUnit test is now named `"<file> <def-name>"` instead of `<name> (<file>:<line>)`. Regenerate suites with `mix muro.gen` and update any CI history, quarantine list, or `--only` / `--exclude` filter that matched the old names. The file and line are in the assertion message, `"<file>:<line> <def-name>"`, so a failure still names the equation and the line. The name has no line number, so a line shift does not change it. Skip comments and the `skipped` lines keep the 0.16.76 spelling, `name (file:line): reason`.

`mix muro.emit path.muro --backend exunit` emits a library of `param`s. The library is checked with those params as assumptions (`params: :open`). Every other backend, `mix muro.check`, and a `kind: :elixir` manifest entry still refuse the file with `param <name> is supplied by a file that imports this one`. A `run` param at the head of a side becomes `impl.<name>(...)`. Its arguments are closed values, so a nullary library `run` such as `golden` is a literal. One `@callback` is generated per `run` param an emitted test calls, with the arity `Muro.Emit.binder_qtys/1` already gives that type, and the Elixir spelling `Muro.Emit.def_names/3` gives the name. An `evidence` param is not a callback. A param that only a skipped equation mentions is not a callback.

A param call is emitted only at the head of a side, and only when the arguments are data. A higher-order argument is skipped as `param <name> takes a function`. A `Stream` argument or result is `takes a stream` or `returns a stream`. An argument that is not data, such as `I64`, is `param <name> arguments are not data`. A `run` param inside a value is `calls param <name> inside a value`. A library `run` whose evaluation reaches a param is `calls param <name> through <def>`. The adapter is not threaded through library code. A session name in a param type does not check (`<name> is a session, not a definition`); it is an error, not a skip. A spec alias is not unfolded, so a name that stands for a function and is not itself a Π is `arguments are not data` or `returns a value that is not data`.

`imports: true` on a `kind: :exunit` entry, and `--imports` on `mix muro.emit --backend exunit`, also collects the closed equations of the files the book imports directly, in declaration order, once each. The book's own equations come first. Imports of those files are not followed. The default is off, and today's suites do not gain tests. `--imports` with any other backend is an error. `imports:` on a `kind: :elixir` entry is an error, and the message names the entry index. A `pkg:` import is a direct import. The test name uses the file path under the project root, such as `muro_deps/shared/wire.muro wire-ok`. The book hash already covers imported files, so `mix muro.gen --check` reports the suite stale when a direct import changes, whether or not the suite collects it.

On a supplying book, `--imports` evaluates the library equations against the supplied definitions. An equation the library itself skips, because a `run` reaches a param, can be an ordinary test once that param reduces. The default implementation is the book's emitted module, which includes the supplied params, so the suite passes with no `Application.put_env`.

A library whose `decide` reads a silence wildcard as `true` produced 14 tests. The emitted implementation and a hand-written adapter passed. An adapter that reads silence as `false` failed exactly `conformance.muro sil-k0`, `conformance.muro sil-k1`, and `conformance.muro sil-deep`, and each failure carried `conformance.muro:<line> <name>`.

### Manual

- Closed equations as tests: param libraries, imported equations, the new test name, and the new skip reasons.
- Emit and Committed modules: `--imports`, and `imports:` on an exunit entry.
- Terms: the exunit backend is the one path that checks an unsupplied param.

### Package

- `scripts/archive-smoke.sh` emits a param library inside a host, refuses the Elixir backend for that file, passes the suite against a hand-written adapter, and fails a mutant by equation name.
- Version 0.17.0.

## 0.16.78

`import "pkg:shared_wire/wire.muro"` loads a book from a package named in the manifest, at the version `muro.lock` records. `muro_deps:` is an optional key in `muro.exs` or the `:muro` key of `mix.exs`. A git spec is `{:git, url, tag: "v1.2.0"}` or `ref:`, with an optional `root:` directory. A Hex spec is `{:hex, "package_name", "~> 2.0"}`. Hex books live under `priv/muro/`.

`mix muro.deps.get` fetches every package into `muro_deps/<name>/` and writes `muro.lock`. Only regular `.muro` files are copied. A failure leaves the directory and the lock unchanged. The lock is a sorted Elixir literal: a banner comment, then one map, packages by name, keys `files`, `resolved`, `source`, `version`, one line per file. File values are the lowercase hex sha256 of the bytes. The reader walks the quoted AST and does not evaluate the file.

The checker hashes the bytes it parses. A file that differs from the lock is refused: `muro_deps/<name>/<path> changed since muro.lock (expected sha256 <lock>, found sha256 <actual>; run mix muro.deps.get to fetch it again)`. A missing lock, a package or file absent from the lock, a manifest spec that no longer matches, and a missing file each name the package and the file and say to run `mix muro.deps.get`. `mix muro.check` and `mix muro.gen` do not fetch and do not use the network.

`mix muro.check path.muro` prints `conforms to <name> <version> (sha256 <hash>)` after the success sentence, one line per package the book loaded. The hash covers those files, not the rest of the package. A generated target carries the same text as `# Conforms to <name> <version> (sha256 <hash>).` between the first header line and `# Do not edit`. A book that imports no package keeps the two-line header. Package files are part of the book hash, at `muro_deps/<name>/<path>`.

A `param` in a package book is supplied by the importing book, as across files. The same package path reached twice is loaded once. Two packages that declare the same name clash. A package that imports another package does not fetch it; the consumer lists that package.

Git uses the `git` CLI. A tag or branch is a shallow clone. A commit is `git init`, `git fetch --depth 1`, and `git checkout --detach FETCH_HEAD`. If `git` is not on `PATH`, the task stops and the lock is unchanged. The version label drops one leading `v` from a tag when the rest starts with a digit. A ref is `<ref>@<7 hex chars>`, or those 7 chars when the ref is a commit.

Hex does not use the Hex client. `:inets`, `:ssl`, and `:public_key` are started by the fetcher, not as extra applications of `:muro`. When Mix is loaded, the fetcher calls `Mix.ensure_application!/1` for those three first, because Mix removes other OTP applications from the code path. Releases come from `HEX_API_URL` (default `https://hex.pm/api`) and tarballs from `HEX_MIRROR` (default `https://repo.hex.pm`). The highest release matching the requirement is selected with `Version.match?/3` and `allow_pre: false`, so a pre-release matches only when the requirement itself contains one. A retired release is skipped when a non-retired match exists; otherwise the highest retired release is used. The outer `CHECKSUM` must be the sha256 of `VERSION <> metadata.config <> contents.tar.gz`, as hex or as the raw digest. The lock records the tarball sha256. Private repositories, organizations, and auth keys are not supported.

### Manual

- Packages: the manifest, the lock, the hash checks, `conforms to`, publishing, and what is not supported.
- Terms, Committed modules, Start, and For agents link to that page.

### Package

- Commit `muro_deps/` and `muro.lock` for offline `mix muro.check` and `mix muro.gen --check`.
- `scripts/archive-smoke.sh` fetches a local git package from the archive, checks the conforms line, refuses a hand edit, and reports a stale target after the tag moves.
- Version 0.16.78.

## 0.16.77

A book declares how a data type is represented on the host. `repr Name := …` is a spec-side entry. It is not a kernel term. `mix muro.emit` writes `decode_<type>/1` and `encode_<type>/1` next to the run functions. `mix muro.gen` commits that codec with the module, and `mix muro.gen --check` reports a changed repr as a stale target.

The vocabulary is `boolean`, `integer`, `nil`, an atom literal, a string literal, a type that has its own repr, `list`, `optional`, `nullable`, `tuple`, and `map`, including `open`. A sum is a choice, `ctor => shape | …`. Decode returns `{:ok, value}` or `{:error, {path, reason}}`. It is total and strict: a missing key is the nullary constructor only for `optional`, `nil` is an error unless the shape says `nullable`, and an extra key is an error unless the map says `open`. The reason names the path and the value that did not match.

`mix muro.check` refuses an ambiguous repr and names the two constructors. Two shapes overlap when they can share a host value. A type name is replaced by the classes of that type's repr. Two open maps overlap, even when a required key holds different constants. An unknown or recursive case overlaps, so the checker refuses it. A cycle of bare names (`repr Loop := Loop`) is refused, because decoding would not consume the input.

`integer` is a non-negative Elixir integer and a Peano `Nat`. Decode builds that term with a tail call, one `{:suc, _}` per unit, and refuses an integer above `@muro_repr_nat_max` (`1_000_000`) with `{:nat_too_large, v}`. Encode counts the chain with an accumulator. A binary Nat (#80) would remove the guard. This version does not add one.

Free-form strings and interned names are not supported. A `repr` names a declared data type with no parameters and no indices, or `Nat`. A field that is a pair, `Unit`, `Atom`, a stream, a function, `I64`, `F32`, or a tensor is refused. The codec does not parse JSON, and it does not keep the unknown keys of an `open` map. This version does not emit a round-trip property test for a project's own reprs.

### Manual

- Host representations: the syntax, the vocabulary, strict decode, the ambiguity check, and the Nat guard.
- Emit, Committed modules, Grammar, Data, Examples, For agents, and Extending point at that page.

### Package

- `examples/repr.muro` is the end-to-end book. `scripts/archive-smoke.sh` generates it inside a host and calls `decode_entry`, the run function, and `encode_entry`.
- Version 0.16.77.

## 0.16.76

`mix muro.emit path.muro --backend exunit` prints one ExUnit module for the book's closed equations. `mix muro.gen` writes the same module when a manifest entry is `{book, module, target, [kind: :exunit]}`. `impl: An.Adapter` sets the implementation that suite calls by default. A 3-tuple still emits Elixir.

A candidate is an `evidence` definition in that file whose type is an equation `{f a₁ … aₙ ≡ b : T}` and whose left-hand head is a name. Each candidate is one test or one skipped line. The test is named after the evidence definition and the book's file and line. It calls the implementation module. The default implementation is the file stem, the name the Elixir backend gives that file (`rounding.muro` is `Rounding`). The test module `mix muro.emit` prints is that name plus `Test`. In the manifest, `module` is the test module the entry names.

The implementation is `Application.get_env(:muro, TestModule, DefaultImpl)`, read in `setup_all`. The key is the test module. A tuple key warns on Elixir 1.18. The same file defines `TestModule.Behaviour`, one `@callback` per `run` the tests call, each `term()`. A `test/*_test.exs` target is what `mix test` loads. An adapter compiled earlier warns that the behaviour does not exist. A target under `test/support/*.ex`, with that directory on `elixirc_paths` in the test env, is compiled with the adapter, and a missing callback warns. `test/test_helper.exs` registers that case with `ExUnit.Server.add_module/2` after `ExUnit.start()`. With no `*_test.exs` file, `mix test` prints `There are no tests to run`.

Skipped equations are a comment block in the test module, covered by the body sha256. `mix muro.emit` prints each skip on standard error and then `N tests, M skipped`. `mix muro.gen` prints `skipped <target>: …` after the `written` or `unchanged` line. `--check` does not print those lines. A book change that only alters the skipped set changes the book hash, and `--check` reports the target stale.

Comparisons use emitted shapes. Host data arrives with repr (#131). `Muro.Emit.emit_closed/2` is where that mapping hooks. Quantified evidence is outside the candidate set. Property tests from those are a later change.

### Manual

- Closed equations as tests: what is collected, the test name, the behaviour, both adapter layouts, the skip reasons, the manifest entry, and drift checking.
- Emit, Committed modules, For agents, and the command lists point at that page.

### Package

- `scripts/archive-smoke.sh` generates a suite inside a host that does not depend on muro, runs the tests, checks an incomplete `@behaviour` adapter, and fails the suite against a wrong implementation.
- Version 0.16.76.

## 0.16.75

`mix muro.gen` writes the modules a project manifest names. `mix muro.gen --check` writes nothing and fails when a committed module and its book disagree. `mix muro.init` creates `muro.exs` and `priv/muro/`.

The manifest is `muro.exs` at the project root, evaluated as a keyword list, or a `:muro` key in `mix.exs`. If both exist, the task stops and names both. `muro:` is the version the books are checked with. `mix muro.gen` and `mix muro.gen --check` refuse to run when it differs from the running version, and the message names both. `fuel:` is optional. `modules:` lists `{book, module, target}`. The module name is that alias, passed to `Muro.emit_file/3`.

Each target starts with two comment lines: the Muro version, the book path relative to the project root, the book sha256, and the body sha256, then the line that says to change the `.muro` file and run `mix muro.gen`. The book hash is the book together with every file it imports, in path order. The prelude is not in the hash. The body hash is everything after the header. Those two hashes separate a stale target (the book changed) from a hand-edited target (the book is unchanged and the body no longer matches). A missing target, a book that does not check, a target that differs from what its book emits, and a header that names a different Muro version are reported as their own messages. Each message names the target and the book.

The task checks every book before it writes. A failing book writes nothing. Formatting uses the project's `.formatter.exs` when that file exists. The bytes are the same across runs: no timestamps, paths relative to the project root with `/` separators, one trailing newline. An unchanged target is not rewritten.

`mix muro.init --ci github` writes `.github/workflows/muro.yml`. The job sets up Elixir and OTP, installs the archive with `mix archive.install hex muro <version> --force`, where the version is the one in the manifest, and runs `mix muro.gen --check`. Init prints a note for the project's agent instructions and does not write that file.

### Manual

- Committed modules: the manifest, the header, the version pin, and the CI job.
- Emit, Start, and For agents point at that page.

### Package

- muro 0.16.73 is on Hex. The install docs in the README, AGENTS.md, llms.txt, Start, and For agents lead with `mix archive.install hex muro`, with the checkout build and `mix archive.install github murolang/muro` as alternatives. The "once it is on Hex" wording is gone.
- `scripts/archive-smoke.sh` goes from `mix muro.init --ci github` to a generated module, a clean `--check`, a hand-edited failure, and a stale failure.
- Version 0.16.75.

## 0.16.74

`mix muro.check` and `mix muro.emit` use the installed archive inside a Mix project that does not depend on muro. The host is neither compiled nor started.

Inside a project that depends on muro, the project's copy runs after `app.start`, as before. Outside a project, the archive's copy runs, as before. `Muro v` and the version name the copy that ran.

A script run with `mix run --no-start` does not see the archive. Archives are on the code path only for Mix tasks.

### Manual

- Start, For agents, and llms.txt: the archive inside a project that does not depend on muro, and the `mix run --no-start` limitation.

### Package

- From a checkout: `mix archive.build && mix archive.install muro-0.16.74.ez`. From GitHub: `mix archive.install github murolang/muro`. Once this release is on Hex: `mix archive.install hex muro`.
- CI runs the archive outside a project and inside a `--sup` project that does not depend on muro (`scripts/archive-smoke.sh`).
- Version 0.16.74.

## 0.16.73

`mix muro.check` and `mix muro.emit` run from an installed archive, in a directory that has no Mix project.

`nx`, `makeup`, and `elixir_make` are optional. Checking a book and emitting Elixir do not load them. The Makeup lexer is registered when Makeup is loaded. `--backend c` writes C. A NIF is built only when `elixir_make` is available. Without it, the task stops before it writes a file and names the dependency to add: `{:elixir_make, "~> 0.10", runtime: false}`.

`mix muro --version` and `mix muro -v` print `Muro v` and the version from the application spec. `mix muro` with no arguments prints that line and the muro tasks. `mix muro.check` prints the same version line, then `All terms check. Evidence never becomes a run.` on success. A refusal prints the version line, then the errors.

When a project depends on muro and the archive is also installed, Mix uses the project's copy. The version line is the copy that ran.

### Manual

- Start and For agents: the archive install, the precedence rule, and the NIF dependency.

### Package

- From a checkout: `mix archive.build && mix archive.install muro-0.16.73.ez`. From GitHub: `mix archive.install github murolang/muro`. Once this release is on Hex: `mix archive.install hex muro`.
- CI builds the archive, installs it into a temporary `MIX_ARCHIVES`, and runs the tasks from an empty directory (`scripts/archive-smoke.sh`).
- Version 0.16.73.

## 0.16.72

A run may read a field of the received value, and that field chooses the protocol.

```
def late : run Π (m : Maybe Bool) → Bool :=
  λ (m : Maybe Bool) →
    match m motive (λ _ → Bool)
      | nothing => false
      | just b => b

session gate :=
  recv (m : Maybe Bool) (case (late m)
    | true => send Ctl end
    | false => end)

conform gate-server : gate :=
  get (m : Maybe Bool)
    (match m
      | nothing => done
      | just b => match b
          | true => put rst done
          | false => done)
```

`late nothing` ends. `late (just true)` sends `Ctl`. `late (just false)` ends. The receiver covers that split: one process arm per payload constructor, and, where the values of a field the run reads select different protocols, a case on the field just bound. A field the run binds and never inspects is not split. A known sender is still checked by evaluating the run on the value. Both meeting orders check, and so does `buffer 1`. The same split sits under `rec`, in a session call, on a parameter, after an evidence payload, and on a `%1` endpoint. A declared-data field, such as `hdr : Frame → Hdr`, is split the same way.

A nat, a vector, a pair, or a record is not a finite split (`the run does not decide an arm`). A `_` wildcard arm in the run's match stays refused. A pair or a record as the case payload stays refused. An open term, a self-call (`run definition calls itself`), a later run (`run definition declared later`), a body outside the computed fragment (`outside the computed fragment: let`), a case on a name bound earlier (`a case is on the name just bound`), and a result that is not a bit or a declared data type (`a case is on a bit or a declared data type`) stay refused. A process that does not cover the split does not conform. A short or misaligned inner match is `match does not cover the received value`.

### Manual

- Sessions: a protocol follows a field the run reads.
- Limits: a splittable field chooses the protocol. A nat, a vector, a pair, a record, a wildcard arm, and the existing run refusals stay refused.

### Examples

- `field-choice.muro`: `Maybe Bool`, a declared-data field, both meeting orders, `buffer 1`, `rec`, a session call, a parameter, evidence, and a `%1` endpoint.
- `bad_field_choice.muro`: the refused runs and the processes that do not cover the split.

### Emit

- The OTP image resolves the nested match. The value is already on the message. `just true` sends `rst`. `just false` and `nothing` end. Other emitters are unchanged.

### Package

- Version 0.16.72.

## 0.16.71

A match on a received pair or record binds its components.

```
conform pair-reply : pair-ping :=
  get (p : Nat × Bit)
    (match p
      | (n, b) => put n done)

conform rec-reply : rec-ping :=
  get (r : { x : Nat, y : Bit })
    (match r
      | { x = a, y = c } => put c done)
```

`n` has the first component's type and `b` the second. `a` has `x`'s type and `c` has `y`'s. `put n` sends the component. `put (grant a)` is checked by the type `grant` declares, and the meeting evaluates `grant` on the component that arrived. The same check is the asynchronous meeting. A component does not choose a protocol. The positional match and a match on a declared data type stay.

A missing field is `missing field`. An extra field is `extra field`. A duplicate field is `duplicate field`. A field out of order is `field out of order`. A binder count other than two is `wrong arity`. A constructor arm on a pair is `constructor arm on a pair`, and on a record is `constructor arm on a record`. A nested pattern is `a pattern is one level`. A nat, a vector, or unit as the scrutinee stays `match does not cover the received value`. A case on a pair, a record, or a component stays refused. A run that reads a component to choose an arm is `the run does not decide an arm`.

### Manual

- Sessions: a received pair and a received record bind their components.
- Limits: one product arm on a received pair or record is accepted. A case on a pair, a record, or a component, a nested pattern, and a nat, vector, or unit scrutinee stay refused.

### Examples

- `pair-bindings.muro`: a pair and a record, both meeting orders, a `%1` endpoint, a computed component, a `rec` loop, and an asynchronous meeting at buffer 1.
- `bad_pair_bindings.muro`: the refused arms.

### Emit

- The OTP image destructures the received tuple `{a, b}` and the received map by the keys fixed in the type. A computed put sends the value the run returns. Evidence is erased. Other emitters are unchanged.

### Package

- Version 0.16.71.

## 0.16.70

A match on the value a `get` just bound may bind the fields of its constructor.

```
conform reply : ask :=
  get (m : Maybe Bool)
    (match m
      | nothing => put false done
      | just b => put (grant b) done)
```

`b` has the field's type. `put b` sends it. `put (grant b)` is checked by the type `grant` declares, and the meeting evaluates `grant` on the field that arrived. The same check is the asynchronous meeting. A field does not choose a protocol. The positional match, one process per constructor, stays.

A binder count other than the field count is `wrong arity`. An unbound name is `unbound variable`. `put (just b)` is `outside the computed fragment`. `put (grant (just b))` is `argument is not a value`. A match on another name is `match does not cover the received value`. A run that reads a field to choose an arm is `the run does not decide an arm`.

### Manual

- Sessions: a received match binds the constructor's fields.
- Limits: named arms, a field sent as itself or as the argument of a run, and the meeting of that field are accepted. Wrong arity, an unbound field, a field read to choose a protocol, a match not on the received name, and a put argument outside the fragment stay refused.
- Grammar and Examples: the surface form.

### Examples

- `field-bindings.muro`: a computed field, a field sent as itself, a list tail, and a refused arity.

### Emit

- The OTP image destructures the constructor and binds the field. A computed put sends the value the run returns. Evidence is erased. Other emitters are unchanged.

### Package

- Version 0.16.70.

## 0.16.69

A meeting may name a buffer. The two processes then meet across one queue in each direction.

```
meet inflight : client with server buffer 1
```

A send waits when its queue holds that many messages. A receive takes the head of the other queue. Every interleaving allowed by the bound is checked: a receive never meets a head of the wrong type, label, or arm; both ends finish with both queues empty; and some step stays possible until then. The synchronous meeting, with no buffer, is unchanged. A synchronous meeting is this check at buffer 1. A larger bound is not proved. Buffer 0 is not the rendezvous.

A server that still accepts a frame sent before its own message meets at buffer 1 and at buffer 2. A server that answers that frame with a further message is refused, and the refusal names the trace: who sent what, what each queue held, and why. A pair that both send first meets only with a buffer. A loop that would enqueue a successor of a received nat is `unbounded recursive payload`. A constant send and an echo of a received value are accepted. The OTP image was already a mailbox. This meeting is the check that matches that runtime. Other emitters are unchanged.

### Manual

- Sessions: a bounded buffer.
- Limits: two parties and a bounded FIFO in each direction are accepted. An unbounded buffer, more than two participants, a transport that reorders, and a recursive payload outside a finite alphabet stay refused. A synchronous meeting is an asynchronous meeting at buffer 1.
- Grammar and Examples: the surface form.

### Examples

- `async-meetings.muro`: a frame still in flight, both sides sending first, an evidence payload, a parameterised session, a constant loop, an echo, and a linear endpoint.

### Package

- Version 0.16.69.

## 0.16.68

A protocol may continue by the value just exchanged.

```
session server :=
  recv (f : Frame) (case f
    | bytes => send Ctl end
    | trailers => send Ctl end
    | headers => recv Body end)
```

Each constructor has its own continuation, in declaration order. The dual is `send` with the dual of each arm. A receiver covers every constructor, and each process arm follows the protocol arm of that constructor. A sender of a literal or a computed value is checked on the arm that value selects.

A `run` of that value may choose the arm.

```
def late : run Π (f : Frame) → Bool :=
  λ (f : Frame) →
    match f motive (λ _ → Bool)
      | bytes => true
      | trailers => true
      | headers => false

session gate :=
  recv (f : Frame) (case (late f)
    | true => send Ctl end
    | false => send Goaway end)
```

`late bytes` is `true`, so that arm sends `Ctl`. `late headers` is `false`, so that arm sends `Goaway`. The `run` is one argument, in the computed fragment, and it does not call itself or a later `run`. Each process arm is checked against what `late` returns for that constructor. The protocol stays spec. The process stays evidence. Nothing is added to the term language.

A `case` on a nat, a pair, a record, a vector, or unit is refused, and so is a `case` on a name bound earlier. A missing arm, an extra arm, a `run` outside the computed fragment, and a recursive `run` are refused. A sender whose value is not known is refused unless every arm is the same protocol. A meeting of a value that is not known is refused.

### Manual

- Sessions: a protocol chosen by the received constructor, and a protocol chosen by a run of it.
- Limits: those two forms are accepted. A case on an earlier name, on a nat, a pair, a record, a vector, or unit, a run outside the fragment or recursive, a missing or extra arm, and an unknown sender unless every arm agrees, stay refused. A meeting of an unknown value stays refused.
- Grammar and Examples: the surface form.

### Examples

- `value-protocols.muro`: a constructor case, a `run` case, both meeting orders, `rec`, a session call, a parameter, an evidence arm, and a linear endpoint.

### Emit

- The OTP image is the process skeleton. The selected arm is the branch the process already takes. Evidence is erased. Other emitters are unchanged.

### Package

- Version 0.16.68.

## 0.16.67

A session refusal names the step, and the line and column of that step.

A conform says the process step and the protocol step it was checked against. `3:3: bad: put b0 done does not conform to recv Nat end` points at `put`, not at `conform`. A computed put says why: `run definition calls itself`, `run definition declared later`, `outside the computed fragment: let`, `evidence is not a value`, `argument is not a value`, or `computed value true does not inhabit Maybe Bool`. An evidence bound names the value and the bound: `computed value 2 misses bound ≤ 1`. Only a name with no binding says `unbound variable`.

A meeting names the first divergence. `diverged after put 0, get b, arm b1: left: put goaway; right: get (f : Frame); protocol: recv Frame end` is the step, what each side does there, and the protocol both were checked against. The same shape covers a payload, a choice, a match arm the value does not select, `done` against a pending action, and `linear endpoint not consumed`. A meeting whose participant failed its own conform is not run: `skipped because bad does not conform`.

A parse error at the end of a file points at the last line: `unexpected end of file, expected a process`.

### Manual

- Sessions: where a check fails.
- Limits: a session argument that does not evaluate names `run definition calls itself` or `run definition declared later`.

### Package

- Version 0.16.67.

## 0.16.66

A declared session may be the continuation of another session, and a session may take nat parameters.

```
session ack := send Bit end
session req := send Nat ack

session stream (n : Nat) := send (d : Nat) {d ≤ n} (stream (suc n))
session stream0 := stream 0
session stream-back := dual stream0
```

`req` is `send Nat (send Bit end)`. The name may sit in a `choose` or `branch` arm, after `on`, inside `rec`, and as an endpoint's protocol. `stream 0` sends a nat at most `0` and continues as `stream 1`. `stream-back` is the dual of that body at `0`. Both meeting orders check. `frames 3` and `frames (bump 0)` open a parameterised session at a numeral or at a `run` that evaluates. An unguarded self-call, a call of a session declared later, an unknown name, the wrong number of arguments, and an argument that does not evaluate to a nat are refused before a meeting. The protocol stays spec. The process stays evidence. Nothing is added to the term language. The OTP image is the process skeleton.

### Manual

- Sessions: a named continuation, and a parameterised session.
- Limits: a guarded call of an earlier session, and a guarded self-call at nat arguments, are allowed. `unguarded session call`, `session declared later`, `unknown session`, `wrong number of session arguments`, and an argument that does not evaluate to a nat stay refused. A self-call that changes a vector length is not absorbed. The other end of a self-calling session is `dual` of that call.
- Grammar and Examples: the surface form.

### Examples

- `session-calls.muro`: `req` continues as `ack`, `stream` counts, both meeting orders, a declared data payload, a computed put, and a linear endpoint at a named session.

### Emit

- Unchanged. A session call is spec and is erased with the protocol. The image keeps the run definitions.

### Package

- Version 0.16.66.

## 0.16.65

A put may send the value a `run` definition computes. A `get` may match on the received value and choose the next action.

```
def effective : run Π (+ f : Item) → Maybe Bool :=
  λ (+ f : Item) →
    match f motive (λ _ → Maybe Bool)
      | self => just (mark f)
      | other => nothing

conform reply : answer := put (effective self) done
```

`effective self` computes `just true`, and `mark` is an earlier `run`. `effective other` computes `nothing`. The meeting checks that the value inhabits `Maybe Bool`. `put (bad self)` is refused when `bad` computes a `Bool`. `put (size other)` is refused when the computed nat misses the bound. A `run` that calls itself or a later `run` is refused. The same put may sit inside `rec`.

```
conform taker : choice := get (b : Bit) (match b pick0 done pick1 (put 0 done))
```

The process matches on the received bit. The protocol after `get` is one protocol, and the received value chooses which process runs. The processes may differ. The meeting checks that the chosen arm is the one the other party covers. A term `match` keeps the newline after its last arm, so the following `session` or `conform` is not an argument. `get (b : Bool) (match b done done)` and `get (m : Maybe Nat) (match m done done)` cover a declared data type the same way, one process per constructor in declaration order. A match that does not cover the received value is refused. `recv (b : Bool) on end end` stays refused. A computed bit does not select an indexed arm. The protocol stays spec. The process stays evidence. The OTP image carries the value. Evidence is erased. A linear endpoint is still consumed once. A match consumes every arm, so one abandoned arm is refused.

### Manual

- Sessions: a computed put, and a match on the received value.
- Limits: a `run` application whose value inhabits the payload, and a match on a bit or a declared data type, are allowed. The body may call only an earlier `run`. `put (suc 0)`, an evidence or spec application, an open application, a value that does not inhabit the payload, a `run` that calls itself or a later `run`, a term outside that fragment, `recv (b : Bool) on`, a nat, a pair, a record, a vector, or unit as the scrutinee, a variable or computed bit as an `on` index, a short match, an extra arm, a match that is not the `get` just taken, and a scrutinee that is not the received name stay refused.
- Extending, Grammar, Terms, and Examples: the judgment and the surface form.

### Examples

- `computed.muro`: `mark` and `effective`, a repeating protocol, a match on a bit, on `Bool`, and on `Maybe`, a `%1` session, a linear endpoint, and a run that emit keeps.

### Emit

- OTP carries the computed value. A `get` whose continuation is a match selects the arm of the value that arrives. A nullary constructor is an atom. A constructor with fields is a tagged tuple.

### Package

- Version 0.16.65.

## 0.16.64

A session endpoint may be bound linearly. A binder stays affine by default: the endpoint is used at most once. `λ¹` requires the variable to be used once. `⊸` is the arrow that accepts or returns a linear endpoint.

```
session ping := recv Nat (send Nat end)
session back := dual ping

def forward : (s : ping) ⊸ ping := λ¹ (s : ping) → s
```

`dual s` keeps the linear multiplicity and dualises the protocol. `meet s t` checks when `t` is the other end and each linear endpoint is consumed once. An unused linear endpoint is refused. A linear endpoint used twice is refused, with the affine message. An affine endpoint may still be dropped, and a second use of it is still refused. Data declared `+` stays reusable. `%1` on a session still means the process must finish, and `%1` on a Π binder still means that variable must be used. A linear binder on `Nat` is refused. `+`, `-`, and `%` on an endpoint binder are refused. The endpoint function is evidence, so emit drops it. The protocol stays spec. The process stays evidence. The OTP image carries the value.

### Manual

- Sessions: one paragraph and the `forward` example.
- Limits: affine and linear are the endpoint multiplicities. A third multiplicity, a quantity mark on an endpoint, a linear binder on data, an unused linear endpoint, a linear endpoint used twice, and a meeting that drops a linear endpoint stay refused.

### Examples

- `linear.muro`: `forward`, its dual, a matching meeting, and a run that emit keeps.

### Package

- Version 0.16.64.
## 0.16.63

A declared data type may be a session payload. `session flag := send Bool end` checks when `Bool` is `data Bool : Type where true : Bool` and `false : Bool`. The other end is `recv Bool end`. `put true done` meets `get Bool done`. `put (just 0) done` does not inhabit `Bool`. `Maybe Nat`, `List Nat`, and `Either Nat Bit` are payloads the same way: `nothing` and `(just 0)`, `nil` and `(cons 0 nil)`, `(left 0)` and `(right b0)`. The OTP image carries the atom `true`, or the tagged tuple `{:just, 0}`. An evidence term is still dropped before the message.

An indexed declaration is still refused, and so is `Atom`, a field that is a function or erased, a parameter that is not `Type`, and a name that is not a declared data type. `put (plus 0 0) done` and `put (suc 0) done` are refused. A received bit may still select one of two written continuations. A received `Bool` or data value may not: `recv (b : Bool) on end end` is refused.

### Manual

- Sessions: a declared data type as a payload, the flag exchange.
- Limits: `Bool`, `Maybe Nat`, `List Nat`, and `Either Nat Bit` are payloads. An indexed declaration, `Atom`, a computed put, and a next action chosen by a received `Bool` or data value stay refused. A received bit with two written arms stays allowed.
- Grammar, Terms, Extending, and For agents: a non-indexed declared data type in a payload.

### Emit

- OTP carries a declared data value. A nullary constructor is an atom. A constructor with fields is a tagged tuple. The evidence in an evidence payload is still not in the message.

### Package

- Version 0.16.63.

## 0.16.62

A protocol may repeat. `rec X. recv Nat (send Nat X)` receives a nat and sends a nat, and then it is that protocol again. `rec X. recv (b : Bit) on (recv Nat (send Nat X)) end` repeats when the bit is `b0` and ends when it is `b1`. The other end is `rec` of the dual, and the variable stays. A process repeats with `rec X. … X`. The variable must sit under an action of its own `rec`. `rec X. X` and a free session variable are refused. A jump does not finish, so `session %1` still refuses a loop. The OTP image is a tail call, not an unrolling. In Agda the protocol is coinductive and guarded. `Muro.agda` imports that module, so its pragma is `--safe --guardedness`.

### Manual

- Sessions: `rec X. S`, the echo, and the bit that ends the loop.
- Limits: a guarded recursion variable is allowed. Unguarded recursion, a free session variable, a recursion variable used as a payload, and `%1` on a jump stay refused. A nat, a variable bit, and a third arm stay refused as the index.
- Grammar, Terms, Extending, Examples, Emit, and For agents: `rec X. S` and the tail call.

### Examples

- `recursive.muro`: a server that echoes a nat until the bit says stop.

### Emit

- OTP stores the body of a `rec` and a jump calls `drive` on that body.

### Package

- Version 0.16.62.

## 0.16.61

The Agda examples are de Bruijn terms. `plus`, `IsEven`, `half`, `plus_suc`, and `half_ok` are `Tm n`, and so are `List`, `Either`, `Fin`, `Vec`, and the `I64` wrappers. The books still check. `plus (half 2) (half 2)` still converts to `2`. Equality of floats, and of a float tensor, is still refused. The whole Agda tree is checked under `--safe`.

### Manual

- Extending and For agents: examples and metatheory are de Bruijn `Tm n`. `make agda` checks that tree under `--safe`.

### Package

- Version 0.16.61.

## 0.16.60

A received bit selects one of two written continuations. `recv (b : Bit) on (send Nat end) (recv Nat end)` receives a bit. `b0` continues by sending a nat. `b1` continues by receiving a nat. The other end sends the literal `b0` or `b1` and then takes the dual of that arm. `get (b : Bit) on (put 1 done) (get (n : Nat) done)` offers both arms. The meeting checks that both sides take the same arm for the same bit. The bound bit is a bit, so it is not a vector length. Inside an arm it can be sent as an ordinary bit. The OTP message is the bit alone.

### Manual

- Sessions: a bit index, the route exchange, and its OTP message.
- Limits: a next action chosen by a bit, written as two arms, is allowed. A nat, a variable bit, a third arm, and a recursive session stay refused.
- Grammar, Terms, Extending, and For agents: `recv (b : Bit) on`, `send (b : Bit) on`, and `get (b : Bit) on`.

### Examples

- `indexed.muro`: a bit selects the next action.

### Emit

- OTP sends the bit of an indexed session. The receiver holds both arms. The message is not a choice label.

### Package

- Version 0.16.60.

## 0.16.59

A protocol may require that a sent nat is at most a bound. `recv (w : Nat) (send (d : Nat) {d ≤ w} end)` receives a window and sends a nat within it. The bound is a numeral or a nat bound earlier. The sender owes the evidence, and the checker decides it: a numeral within a numeral by `≤`, zero within a name, or the bound name itself when the process bound that name once. `get (w : Nat) (put 2 done)` is refused. `put 8 (put 9 done)` at `send (w : Nat) (send (d : Nat) {d ≤ w} end)` is refused. The receiver gets a nat. The meeting compares the nats. The evidence is erased, and the OTP message is the nat alone.

### Manual

- Sessions: an evidence payload, the window exchange, and its OTP message.
- Limits: one `≤` between the sent nat and a numeral or a nat bound earlier is allowed. Other constraints, and evidence the checker does not find, are refused.
- Grammar, Terms, Extending, and For agents: `send (d : Nat) {d ≤ w}` and `recv (d : Nat) {d ≤ w}`.

### Examples

- `meet.muro`: a window exchange.

### Emit

- OTP sends the nat of an evidence payload. The evidence is not in the message.

### Package

- Version 0.16.59.

## 0.16.58

A session continuation may mention a nat that was received, as the length of a vector. `recv (n : Nat) (send (Vec Nat n) end)` receives a nat and then sends a vector of that length. The other end sends the nat and then receives that vector. The meeting checks the length. The next action does not depend on the value. The OTP image carries the vector.

### Manual

- Sessions: a continuation may depend on a received nat as a vector length.
- Limits: that dependence is allowed. A length that is not that nat, and a next action chosen by the value, are refused.
- Grammar, Terms, Extending, and For agents: `Vec`, `rep`, and a binder on `send` and `recv`.

### Emit

- OTP carries a vector whose length is the nat that was received.

### Package

- Version 0.16.58.

## 0.16.57

A meeting sends a bound name at the type it was received. `get (k : Nat) (put k done)` meets a process that receives a nat. A process that receives a bit has no meeting with that name. A name bound twice is sent at the inner binding. The same name can be sent again, at that type.

### Manual

- Sessions: the protocol, its dual, the process, the meeting, value binding, and choice.
- Terms, Extending, and For agents: a bound name meets a receive of the type it was bound at.
- Grammar: a bound payload can be sent more than once.

### Package

- Version 0.16.57.

## 0.16.56

A process can bind the value it receives. `get (k : Nat) (put k done)` binds the received value to `k` and sends it back. `get Nat` still receives without a name. A bound name is sent at its type. A name bound twice is the inner binding. Sending that name at the outer binding's type is refused. Every payload type is data, so a bound value can be sent more than once. The OTP image keeps the latest value bound to each name and sends it. A run term has no seat.

### Manual

- Grammar: `get (name : Type) proc`. A payload value can be a variable.
- Terms, Extending, Sessions: value binding, the context `Conforms` carries, and shadowing.
- Examples: `meet.muro`, `talk.muro`, `dual.muro` bind values.

### Package

- Version 0.16.56.

## 0.16.55

A session sends a value and then continues. The value is a nat, a bit, unit, a pair, or a record of named fields. A pair is a tuple. A record is a map whose keys are fixed in the type, in the order written. A pair around a record is a tuple wrapping that map. Sending that type is receiving it. Two processes meet when the types agree. A choice stays a choice. The OTP image carries that value between the two peers.

### Manual

- Grammar, Terms, and Examples: a payload is a nat, a bit, unit, a pair, or a record of named fields.
- Sessions: the messages two processes exchange, and where the meeting stays or crosses.
- Emit: the OTP message carries that value.
- Extending: the checker follows the payload.
- Limits: a payload is one of those types.
- For agents: the checker follows the payload.

### Package

- Version 0.16.55.

## 0.16.54

A meeting sits where the parties sit. Two processes that meet are the two parties of one description. They stay when those parties sit at the same place, and cross once when the places differ. The bits stay on the session. A run term has no seat.

### Manual

- Extending: a meeting sits where the parties sit.
- Limits: the meeting is checked.

### Package

- Version 0.16.54.

## 0.16.53

A party of a description can sit at a place. `seat pong-home : pong at home in ping-exchange` is that seating. Two parties who have a session stay when the place is the same, and cross once when the places differ. The bits stay on the session. A run term has no seat.

### Manual

- Grammar, Terms, and Examples: a party sits at a place.
- Extending: the checker follows the seating.

### Package

- Version 0.16.53.

## 0.16.52

A party of a description sits at a place. Two parties who have a session stay when that place is the same, and cross once when the places differ. The bits stay on the session. A run term has no seat.

### Manual

- Extending: a party sits at a place.

### Package

- Version 0.16.52.

## 0.16.51

A session can be the session one party has with another in one description of the exchange. `talk ping-exchange := say peer pong over (say pong peer over over)` is that description. `session ping := seen pong with peer in ping-exchange` is `recv end (send end end)`. The other party has the other end. A run term has no seat.

### Manual

- Grammar, Terms, and Examples: one description, and each party has a session.
- Extending: the checker follows the description.

### Package

- Version 0.16.51.

## 0.16.50

One description covers the exchange. Each party has the session that description gives them on the channel with one other party. The other party has the other end. A party off that channel has a session only when both continuations are the same description. A run term has no seat.

### Manual

- Extending: one description, and each party has a session.

### Package

- Version 0.16.50.

## 0.16.49

A meeting starts its two processes as each other's peer. Each process still talks to one peer. The bits stay on the session. A run term has no seat.

### Manual

- Emit, Terms, Examples: a meeting starts the two processes together.
- Extending: the server follows the meeting.

### Package

- Version 0.16.49.

## 0.16.48

Two processes can be written as one session. `meet wire : pong with peer` is the evidence that they exchange the same bits, and that each session is the other end of the other. A run term has no seat.

### Manual

- Grammar, Terms, Examples: two processes meet.
- Extending: the checker follows the meeting.

### Package

- Version 0.16.48.

## 0.16.47

Two processes can be the two ends of one session. A send meets a receive of the same bit, and a choice meets the arm that was offered. Both ends close, or both abandon. A bit they do not share has no derivation. A run term has no seat.

### Manual

- Extending: two processes meet when they exchange the same bits.
- Limits: a `.muro` file does not write that two processes meet yet.

### Package

- Version 0.16.47.

## 0.16.46

A session can name the other end of a session. `session back := dual ping` swaps send with recv and choose with branch. The bit stays the bit. The mark stays the session's mark. A run term has no seat.

### Manual

- Grammar, Terms, Examples: the other end of a session.
- Extending: the checker follows the other end.

### Package

- Version 0.16.46.

## 0.16.45

A session has another end. Sending here is receiving there, and choosing here is offering there. The bit stays the bit. The other end of the other end is the same session. A run term has no seat.

### Manual

- Extending: the other end of a session swaps send with recv and choose with branch.
- Limits: a `.muro` file does not write the other end yet.

### Package

- Version 0.16.45.

## 0.16.44

A reading is a process. `--backend otp` writes that process as a GenServer with one peer. The bits are the session's. The place stays the reading's boundary. A run term has no seat.

### Manual

- Emit, Terms, Examples: a reading is a GenServer.
- Extending: the server follows the reading.

### Package

- Version 0.16.44.

## 0.16.43

A cross reading is one call. The call reads the scheme the endpoint names, on the node given to `--node`. A reading that stays writes no call. The bits stay on the session. A run term has no seat.

### Manual

- Emit, Terms, Examples: a cross reading is one call.
- Extending: the call follows a cross reading. The bits stay on the session.

### Package

- Version 0.16.43.

## 0.16.42

A session can be read at a place. The endpoint names the session and the scheme. Reading it where the scheme sits stays. Reading it at another place crosses once. A polymorphic scheme stays where it is read. The bits stay on the session. A session that must finish still has to finish. A run term has no seat.

### Manual

- Grammar, Terms, Examples: an endpoint and a reading.
- Extending: the checker follows the sitting.

### Package

- Version 0.16.42.

## 0.16.41

A session can sit at a place. The place is ambient when it is not named. Reading it there stays. Reading it at another place crosses once. A polymorphic session stays wherever it is read. The bits stay on the session. A session that must finish still has to finish. A run term has no seat.

### Manual

- Extending: a session sits at a place. The bits stay on the session. One boundary.
- Limits: a `.muro` file does not locate a session yet.

### Package

- Version 0.16.41.

## 0.16.40

A cross can be sent to a node. `mix muro.emit --node` names that node. Each cross is one call and one monitor of a registered name on the node. A stay emits no call. A run term has no place.

### Manual

- Emit: `--node` writes one call for each cross. `place.muro` is the example.
- Terms, Examples: that call sits next to the place.
- Extending: the call follows a cross. The registered name is the reference.
- Limits: one cross is one call. A stay emits no call.

### Package

- Version 0.16.40.

## 0.16.39

A named place can be ambient or a node. Reading a fixed place at that same place stays. Reading it at another place crosses once. A polymorphic place stays wherever it is read. `run` has no place.

### Manual

- Grammar, Terms, Examples: a place, a scheme, and a move.
- Extending: the checker follows `decide`.

### Package

- Version 0.16.39.

## 0.16.38

A value can sit at a place. The place is ambient when it is not named. Staying there takes no boundary. Crossing to another place takes one. A polymorphic value is used where it is instantiated, and that use stays. A run term has no place.

### Manual

- Extending: placement is a coeffect. Ambient is the default. A boundary is one step.
- Limits: a `.muro` file does not write a place yet.

### Package

- Version 0.16.38.

## 0.16.37

A Π binder can require its variable to be used. `(%1 x : A)` refuses a binder that is never used. `(%0 x : A)`, and an unmarked binder, still allow that. The λ mark and the Π mark must agree. `run` is unchanged.

### Manual

- Grammar, Terms, Examples: `%0` and `%1` on a Π binder.
- Extending: a `%1` binder must be used. Both marks are the affine quantity.

### Package

- Version 0.16.37.

## 0.16.36

A session can require the process to finish. `session %1` refuses an abandoned channel. An unmarked session, and `session %0`, still allow it. `run` is unchanged.

### Manual

- Grammar, Terms, Examples: `%0` and `%1` on a session.
- Extending: a `%1` session must finish. `%0` is the affine session.

### Package

- Version 0.16.36.

## 0.16.35

`--backend otp` writes a GenServer for each process that conforms to a session. The process sends and receives bits with its peer. Abandoning the channel stops the server, and a monitor sees that stop. The BEAM runs the server. The proof stops at the conformance derivation. `run` is unchanged.

### Emit

- `Muro.Emit.Otp`, from `--backend otp`. The file is `<stem>_otp.ex`.

### Manual

- Emit: the OTP process. One peer. A bit is the payload.

### Package

- Version 0.16.35.

## 0.16.34

A `.muro` file can state an affine session protocol and a process that conforms to it. Abandoning a channel is accepted. A second send, or a send where the protocol says receive, is refused. `run` is unchanged.

### Manual

- Grammar, Terms, Examples, Limits, and For agents: `session` and `conform`. A payload is a bit.
- Extending: the checker decides the session judgment.

### Package

- Version 0.16.34.

## 0.16.33

Affine session protocols are specified in Agda. Sending a bit continues as the branch for that bit. Abandoning a channel has a conformance derivation. A second send, or a send where the protocol says receive, has none. `run` is unchanged.

### Manual

- Extending: the affine session judgment. A protocol is spec. A conformance derivation is evidence.

### Package

- Version 0.16.33.

## 0.16.32

`--backend asm` prints a Cortex-M run for `Nat`. `half(4)` is `2` and `plus(2, 3)` is `5`, the same integers the Nat NIF returns. The assembler translates that text. The proof stops at the run image.

### Emit

- `Muro.Emit.Asm`, from `--backend asm`. The file is `<stem>.s`.

### Tests

- `half(4)` is `2` and `plus(2, 3)` is `5`, the same integers the Nat NIF returns.

### Manual

- Emit: the Cortex-M file. The assembler translates. The proof stops at the run image.

### Package

- Version 0.16.32.

## 0.16.31

`--backend rust` prints the same closed run as the C backend. `half(4)` is `2` and `plus(2, 3)` is `5`, the same integers the Nat NIF returns. `rustc` translates that text. `cc` translates the C. CompCert is the high-assurance C translator. The proof stops at the run image.

### Emit

- `Muro.Emit.Rust`, from `--backend rust`. The file is `<stem>.rs`.

### Tests

- `half(4)` is `2` and `plus(2, 3)` is `5`, the same integers the Nat NIF returns.

### Manual

- Emit: the Rust file. `rustc` and `cc` translate. CompCert is the high-assurance C translator. The proof stops at the run image.

### Package

- Version 0.16.31.

## 0.16.30

An exported run whose arguments and result are `Nat` is a NIF. `half(4)` is the integer `2`, and `plus(2, 3)` is `5`. The argument and the result are non-negative integers that fit in 64 bits; anything else is a bad argument. The generated C is unchanged: `Nat` is the tagged struct, and the call allocates it through one `MURO_ALLOC` block that the next call reuses. `elixir_make` runs the makefile. A file with no such run still writes the `.h` and the `.c` only. `run internal` stays `static`.

### Emit

- `Muro.Emit.Nif`, from `--backend c`. The library is `priv/<stem>.so`. The module is the camelized stem.

### Tests

- `half(4)` is `2` and `plus(2, 3)` is `5`. A negative argument is a bad argument. `nats` writes no NIF. `inc` is an entry and `step` is not.

### Manual

- Emit: the Nat NIF and the block. `cc` translates the C. The proof stops at the run image.

### Package

- Version 0.16.30.

## 0.16.29

A checked book has a closed `run` image. `Muro.IR` keeps `mode: :run`, records `run internal` as `export: false`, and drops spec, evidence, and data declarations. An atom is a nullary constructor of one closed data declaration. An index outside that declaration is refused. Nothing in the image builds an atom from a string. The C emitter prints this image. The Elixir emitter still walks the named AST. A program the C emitter already accepted prints the same text. The refusals stay `c:lambda`, `c:machine`, `c:stream`, `c:erased`, and `c:unsupported`.

### Emit

- `Muro.IR` in Agda and `Muro.IR.elaborate/1`. `Muro.Emit.C` prints that image.

### Tests

- `half_ok`, `nats`, `list`, and `sort` elaborate. `nx_add` is `c:machine`. A bare λ is `c:lambda`. An erased argument is dropped. A raw ν is `c:stream`. A name outside the book is `c:unsupported`. An atom literal is a nullary constructor of `Atom`.

### Manual

- Extending: the image is not a source syntax. The C emitter prints it. The Elixir emitter still walks the named AST.

### Package

- Version 0.16.29.

## 0.16.28

`uncons` after unfolding a definition whose body is a family λ has a derivation. `fam-def-uncons` opens that definition onto the λ, and `uncons` of the pair instantiated at the seed reads it at the family goal, in any context. The signature hypothesis of preservation is still not the checker's acceptance of the definition. Productivity of an accepted unfold is still argued from the checker's shape.

### Manual

- Limits, CSHRL, Extending: `fam-def-uncons` opens a family-λ definition onto that λ and derives `uncons` of the pair at the seed. The productivity sentence stays.

### Package

- Version 0.16.28.

## 0.16.27

Discrete predicate synthesis, beside the checker. A predicate is a Boolean combination of feature tests. A chain fires the action of the first predicate that holds, or the default. The search keeps the highest-scoring predicate that agrees with an oracle on a trajectory, and drops a score of zero. `fewer?/7` compares two actions by how soon a stop is reached. `policy/3` writes that chain as a `run` definition over `Bool`. The checker sees the policy. It does not see the search.

### Library

- `Muro.Synth`.

### Tests

- A chain fires one action. Depth 0 returns the feature test that matches the oracle. An observation shrinks the version space. States that agree on the features a predicate reads agree on its value. Fewer steps is the better action, and a stop ties them. A miss at depth 0 deepens once and finds the negation. The policy from that search checks, emits, and runs.

### Package

- Version 0.16.27.

## 0.16.26

Two run definitions that spell the same way after `-` and `'` become `_` stay two functions, and a definition named like an Elixir reserved word still compiles. `foo-bar` and `foo_bar` used to become one `foo_bar`, so a proof about the second ran the first. `and` was emitted as `def and` and the module did not parse. The later definition takes a numeric suffix (`foo_bar_2`). A reserved word is prefixed with `muro_`. The C backend uses the same suffix when two definitions, or a definition and a constructor function, claim one spelling. `and` stays `and` in C.

### Emit

- `Muro.Emit.def_names/3`. Elixir and `Muro.Emit.C` both take definition names from it.

### Tests

- `foo-bar` and `foo_bar` emit two functions, and the call of `foo_bar` returns `suc 0`. A reserved word emits `muro_` and the module evaluates. The same pair compiles as two C functions.

### Manual

- Emit: the suffix and the `muro_` prefix.

### Package

- Version 0.16.26.

## 0.16.25

A `+` binder on an unfold step must be a copyable type, as a λ, a match branch, and a constructor field must. `unfold s (λ (+ t : Stream Nat) → ((t, t), t))` is refused. A Nat seed may still be `+`.

### Checker

- `Check` ⇐-unf for a λ step, and `Muro.Check`. The seed type is the type `isCopy` sees.

### Tests

- A reusable stream step is refused. A reusable Nat step still checks.

### Manual

- Streams: the unfold binder is the same `+` test as any other binder.

### Package

- Version 0.16.25.

## 0.16.24

A spec definition descends, as a run or evidence definition does. A spec type could name itself unapplied, and `whnf` unfolded it, so `X := Π (+ x : X) → Empty` checked and `self-app self-app` was a closed evidence term of `Empty`. The same body as `T := T`. Spec is now in the call graph: a self-reference must be applied, and a call must pass a smaller variable at the callee's position, or the caller's argument unchanged to an earlier definition. `IsEven` stays, because it recurses on a match-bound predecessor. A spec definition that reaches a run or evidence definition, and is reached by it, is in that block. The guard that lets an evidence unfold name itself does not apply to spec. Termination of an accepted block is still argued from that measure, not proved, and fuel still bounds a spec computation inside a type.

### Checker

- `Check.recMode spec` and `rec_mode?(:spec)`. `checkRec` and `selfApplied` no longer skip spec. Then `Muro.Check` (`check_rec`, `self_applied`).

### Tests

- A spec negation and a spec defined as itself are refused. A spec family that recurses on a match-bound predecessor checks, as do `examples/half_ok.muro` and `examples/even_dec.muro`.

### Manual

- Terms, Data, Start, Limits, Extending: spec descends. Limits: this removes the negation; it does not prove normalisation.

### Package

- Version 0.16.24.

## 0.16.23

ν is in ⊢. Stream, `Always`, `~`, and a declared family are rules of the judgment: `unfold` and `uncons`, the way `match` and `refl` are. An unfold of a stream is the λ, and `uncons` of that λ wraps. An unfold of a declared family is the pair instantiated at the seed, and `uncons` of that pair reads the head obligation and the proof at the tail. `uncons` of the source λ wraps, and that wrap is not the family read. The checker still refuses a self-call in the head; the judgment records the pair and does not recheck that guard, so productivity of an accepted unfold is argued from the checker's shape. Preservation covers the wrap and the pair read. It does not cover `uncons` after unfolding a definition whose body is a family λ, and the signature hypothesis of preservation is not the checker's acceptance of that definition. A checker yes is a derivation at the checker's type when the subject is that term and every premise meets its rule; a family unfold is a derivation of the pair, and a premise off its rule is not claimed. Tensor and Atom remain outside.

### Checker

- `uncons` of an unfold is the pair read, the λ wrap, or the identity on a pair seed, the same steps as `⟶`. Anything else stays stuck. The step that read a declared family off the λ is gone.

### Tests

- A declared family unfold checks, and `head (tail s)` on a unit stream is `tt`. A body that is not a product is refused. An unfold that calls itself in the head is refused. `examples/dominance.muro` still checks.

### Manual

- Limits, Streams, Extending, CSHRL, README: ν is in ⊢, with the two subjects, the guard, and what preservation does not cover.

### Package

- Version 0.16.23.

## 0.16.22

CSHRL in Muro, under `examples/cshrl/`. The artifact's parameterised modules (Core, SuccessorCore, SuccessorCoreWithArithmetic, the finite deterministic environment class with its Finder) are files whose environment is a list of `param` entries. TwoState, BinarySacrifice and SkillInvestment supply them and prove their ranking theorems: `CoindHomo ranks` for TwoState, a `CoinductiveHomomorphism` ranking the sacrifice first and the impossibility of a `CoindHomo` in either direction for BinarySacrifice, and the same at each level below master for SkillInvestment. Each environment emits an agent that plans with the Finder, or with the successor Finder, and acts: in SkillInvestment the first works for 1 forever, and the second trains three times and then earns 5.

`envs/optimal.muro` is the return theorem. One agent, the step of TwoState, and `agent-optimal`: the reward stream of `agent` dominates the reward stream of every other policy, from every state. The proof is an unfold whose tail is the same statement at both successors. A ranking's `CoindHomo` does not say this, and neither does the Finder's choice of `go`. In BinarySacrifice the two policies' streams are incomparable under `Dom`.

### Examples

- `examples/cshrl/std`: Bool, Nat order, List, Stream with `Dom`. `examples/cshrl/lib`: `core`, `successor`, `successor_sum`, `finder`, `agent`. `examples/cshrl/envs`: `two_state`, `binary_sacrifice`, `skill_investment`.

### Tests

- Each environment checks, emits without spec or evidence, and its agents' first steps are the ones above. A library file alone is refused for its unsupplied params. `envs/optimal.muro` checks.

### Manual

- CSHRL: the layout, the params, the correspondence with the artifact, the agents, the return theorem, and what is proved. Examples, For agents, README: links to it.

### Package

- Version 0.16.22.

## 0.16.21

Each member of a mutual block descends on an argument of its own, and a call may pass the caller's argument unchanged to a member defined earlier. A block shared one argument position, and every call in it passed a smaller variable there. CSHRL's Finder did not fit: `best-trace s (suc k)` calls `trace-action s a k`, and `trace-action s a k` calls `best-trace s′ k` at the same `k`, with `k` second in one and third in the other. Now every call passes, at the callee's position, a variable smaller than the caller's argument or, into an earlier definition, that argument itself, so (size, index) decreases at every call. A self-call still needs a smaller argument, and two members that pass the argument unchanged to each other are still refused. Every block accepted before is accepted now.

### Checker

- `Check.RecSt`: `poss`, a position for each member of `block`, in place of `pos`; `isArgVar`, `posOf`, `earlier`; `checkRecGo` reads the callee's position. `sharedArgs` is every assignment of non-erased positions (`choices`), and `defRec`, `checkAt`, `retryBody`, `refuseShared`, `pickPos`, `checkBodyAt` take assignments; `zeroPos` in place of index 0. `Soundness.checkBodyAt-sound` takes `zeroPos`; nothing else in the proofs reads the recursion state. Then `Muro.Check` (`poss`, `order`, `arg_var?`, `earlier?`, `choices`).

### Manual

- Terms: descent in a mutual block. Limits, Extending: the rule and what is argued, not proved. Examples: why `bad_shared.muro` is refused.

### Package

- Version 0.16.21.

## 0.16.20

A file can declare `param` entries, which a file that imports it supplies. `param step : run Π (+ s : State) → State` is a name with a tag and a type; the importing book supplies it with a `def` or `data` of the same name and tag, and the supplying type is checked against the param's. Inside the library the param is the supplied definition, so `+ s : State` is copyable when the supplied `State` is, a run param is run code that emits, and a call to an evidence param discards its arguments' uses. A library for every environment no longer passes the environment as arguments to each definition, where a spec argument could not reach evidence and an abstract type could not be `+`. A file with an unsupplied param is checked where it is imported, with its errors at its own path and line; checked alone it names each missing param.

A run definition with the name and live arity of a `Kernel` function or macro (`max/2`, `min/2`) emitted a module that did not compile; only `length/1` was excluded from `import Kernel`. Every such name is excluded now.

### Import

- `Muro.Load`: `supply`, `param_check` (a definition `name (param)` checked with the book and not returned), `all_supplied`. An entry from another file reports at its own file (`Print.loc_prefix` reads `{file, line, col}`).
- `Muro.Parser`: the `param` entry; `param` ends a term and a constructor list. `Muro.Ast.book_to_db` refuses a `param` left in a book.

### Emit

- `Muro.Emit.kernel_clashes`.

### Manual

- Terms: Params. Grammar: `param`. Limits: what is checked for a library with params. For agents: writing one. Emit: Kernel names.

### Package

- Version 0.16.20.

## 0.16.19

`refl` is not a run term. Identity has one introduction, and run code could build it: `f refl` for `f : run Π (p : {0 ≡ 0 : Nat}) → Nat`, a run pair `(n, refl)`, or `def e : run {0 ≡ 0 : Nat} := refl` all checked, and emit printed `:refl`. Proof variables were already refused at use, and evidence definitions cannot be used in run, so without `refl` no run term builds a proof and none reaches emitted code. A proof passed to a run function is an erased argument, checked in spec. An absurd branch may still have an identity type, since it never runs.

A run definition has a run type, used or not. `def e : run {0 ≡ 0 : Nat}` was accepted, and refused only where another run term used `e`. It is refused at its type now. This does not replace the `refl` rule: `def g : run Nat := f refl` has a run type.

### Checker

- `⇐-refl` in `Check` and `Judgement` takes `eqMode m run ≡ false`; `Check.check′` refuses `refl` in run with `no promotion: refl in run mode`. `Soundness.check-sound` follows the new branch, and `Wall.no-run-rfl` states that `refl` has no run derivation. Then `Muro.Check`.
- `Check.runDecl`: `checkDef` reads a run definition's type with `isRunType`, under the `type` tag. `Soundness.checkDef-sound` takes the `checkTy` part of that step. Then `Muro.Check.run_decl`.

### Examples

- `vec.muro`: `lookup` passed `refl` to the inner match at runtime (the convoy pattern). `vhead` and `vtail` match a `Vec A suc(m)` with a motive that computes from the index, `Vec A (pred k)`, and `lookup` recurses on `vtail`. `inj-suc` stays in the prelude. `agda/Muro/ExampleVec.agda` follows.

### Manual

- The wall: `refl` in run, and the type of a run definition. Indexed data: a motive that computes from the index; the equation in the motive is for proofs. Examples: `vec.muro`.

### Package

- Version 0.16.19.

## 0.16.18

A definition naming a type is that type inside a run type. The run-type test reduced the type to weak head normal form once and read the rest as written, so the codomain of `Π (r : R) → R` with `def R : spec Type := Nat` was the definition `R`, not `Nat`, and `inc : run Π (r : R) → R` was refused in run with `definition inc has a spec type`. Each Π codomain, product side, and ν body is now reduced before it is read. An identity type is still refused, under a name or not.

### Checker

- `Check.isRunType` with `isRunTypeN`, fuel-indexed like `isCopy`. Soundness reads only its verdict, and `var-run` and `⇒-def` have no run-type premise, so no proof changes. Then `Muro.Check.run_ty`.

### Manual

- Terms: the run-type rule, which the manual did not state.

### Package

- Version 0.16.18.

## 0.16.17

Conversion unfolds two calls of the same definition when their arguments differ. The congruence step compares the arguments of `f a₁ … aₙ` and `f b₁ … bₙ` when `a₁` and `b₁` are not constructor-headed; a failure there was final. A definition with a type parameter first and a `match` on a later argument (`g R n k`, matching on `n`) then never unfolded against itself: `{g Nat (suc 0) k ≡ g Nat 0 k : Nat}` was refused although both sides reduce to `k`. A failed congruence now falls back to weak head normal form, as a congruence that does not apply already did.

A file reached by two imports is loaded once. A library file that imports `nat.muro`, imported next to `nat.muro` itself, was refused with `duplicate name` for every name in `nat.muro`. Two different declarations of one name are still refused, with both sites.

`Type`, `Nat`, `Unit`, `Empty`, `refl`, `tt`, `suc`, `match`, `matchEmpty`, and `rewrite` are keywords only as whole words, as the other keywords already were. `successor`, `reflect`, `ttl`, and `Natural` are names; `successor-value` was read as `suc` applied to `cessor-value`. `->` after a keyword ends it, so `Nat->Nat` is still an arrow.

### Checker

- `Check.convStuck`: the argumentwise comparison `orElse` `convWhnf` (`_orElse_` in `Muro.Base`). `Soundness.Conv.convStuck-sound` covers the fallback with `convWhnf-sound`. Then `Muro.Check.stuck_cong`.

### Import

- `Muro.Load`: an entry from the same file and position as one already in scope is the same entry.

### Parser

- Every keyword is matched with `word_kw?`.

### Manual

- Identity: the order of conversion. Extending: the checklist line. Terms: a file reached by two imports.

### Package

- Version 0.16.17.

## 0.16.16

Elixir emit of a definition used as a value. A reference given fewer arguments than its type has Πs is a curried closure over the rest, the given arguments evaluated once and erased ones dropped: `tabulate ident` passes `fn y -> ident(y) end`, where it emitted `ident()`, and `map (plus 2) xs` passes a closure, where it emitted `plus(2)`. A reference given more arguments applies the result with `.()`. A body with fewer λs than its type has Πs (`def adder : … := plus`) is applied to the binders it does not name, where it ignored them. A head that is not a name or a call is parenthesized before it is applied. The checker is unchanged; these programs checked before and emitted code that did not compile. C emit still refuses them (`c:lambda`).

### Emit

- `Muro.Emit`: `emit_ref`, `apply_rest`, `eta_body`.

### Manual

- Emit: functions as values.
- Examples: `higher_order.muro`.

### Package

- Version 0.16.16.

## 0.16.15

A `ν` block with a name other than `Stream` declares a family over its indices: `ν Dom (f : Stream Nat) (g : Stream Nat) : Type where uncons : Dom f g → Le (head f) (head g) × Dom (tail f) (tail g)`. The family is the spec definition whose body is `ν Dom. λ f g → …`, the encoding `Always` and `~` already have. An `unfold` checks the head obligation and a proof of the same family at the tail; `uncons` reads the pair back. The body is a product, the family strictly positive in it and applied to all its indices (a body that is not a product is refused with `ν body is not a product`, in both checkers); a family takes at least one index and as many as it needs. Declared families are checked by `Muro.Check` and the Agda checker and are outside ⊢, as Stream, `Always`, and `~` are.

A definition whose type is a ν need not be an `unfold`: `def nats : run Stream Nat := tabulate ident` checks. Such a body may not call its own block. The type is reduced first, so a ν reached through a definition (`Dom s t`) is held to the same rule.

### Checker

- `Check.nuKind` takes a telescope of any length (it stopped at two). `Check.nuBodyProd` asks that a ν body be a product under its telescope. `Check.checkNu` reduces the type, accepts a family applied to any number of indices, and refuses a non-unfold body only when it calls its own block. `agda/Muro/ExampleFamily.agda` checks a three-index family and a ν-typed alias by `refl`. Then `Muro.Check` (`telescope`, `check_nu`, `nu_type?`) and the parser (`parse_nu_family`).

### Manual

- Streams: declared families; the productivity rule for a ν-typed definition; a Stream seed is affine, a Nat seed may be `+`.
- Grammar: the `ν` production.
- Limits, For agents: user-declared ν families removed from what is missing; ν families named among what ⊢ does not cover.
- Examples: `dominance.muro`.

### Package

- Version 0.16.15.

## 0.16.14

The predecessor bound by a `match` on `Nat` has the quantity of the scrutinee when the scrutinee is a variable. Under `(+ n : Nat)`, `match n` binds a reusable predecessor, and `plus p p` checks in the `suc p` branch. Under an affine variable, or a computed scrutinee, the predecessor is affine as before. A reusable number was free to copy, and so is the number under its `suc`.

### Kernel

- `Env.predQty`, `Judgement.⇒-mNat`, `Typing.t-mNat` (any quantity on the predecessor; `≤ᵐ-modeFor` for the ι step), `Check.infer′`, `Soundness`. Agda first, then `Muro.Check`.

### Manual

- Terms: the predecessor's quantity.
- Data: a `match` on `Nat` reads the scrutinee's quantity for the predecessor.

### Package

- Version 0.16.14.

## 0.16.13

`+` accepts a copyable type: Data, a Π type, or a pair of copyable types. A Data argument at a `+` position keeps its uses, as before. A function (or a pair holding one) copies by closure, so such an argument has every use inside it counted as many: `twice (addn n) 1` with `twice : Π (+ f : Nat → Nat) → …` checks when `n` is reusable and is refused with `affine variable used as reusable` when `n` is affine. A constructor may declare a `+` field of function type under the same rule, and the `+` on a `match` branch binder is now checked by `Muro.Check` as the Agda checker always did. A pair of two Data types is Data. The refusal for a stream at `+` reads `+ requires a copyable type: Data, a pair of them, or a function`.

### Kernel

- `Data.IsCopy`, `Data.CopyOk`, `Data.d-prod`; `Env.scaleω`; `Judgement.⇒-app-copy`, `args-snoc-copy`, `CopyOk` on the λ rules and on `bt-pi`; `Typing`, `Wall`, `Consistency`; `Check.isCopy`, `Check.fieldUses`; `Soundness.Views.isCopy-sound`, `copyOk-sound`, `prodData-sound`; `Soundness`. Agda first, then `Muro.Check` (`is_copy`, `reuse_arg_uses`, `scale_omega`, `field_uses`).

### Manual

- Terms: copyable types and the scaling of a function argument at `+`.
- Data: a `+` field of function type.
- Either: a refutation is copyable.
- Limits: `P → Empty` removed from the list of refusals.

### Package

- Version 0.16.13.

## 0.16.12

One file may name another. `import "list.muro"` loads that file. The path is relative to the importing file, and the string is the whole path. The imported file is checked, and its data, constructors, and definitions come into scope. Evidence stays in scope for a proof and is erased on emit. There is no seal. A missing file is an error that prints the path. A name already declared in the importer is an error that prints both sites. A cycle of imports is an error. `examples/sort.muro` imports `list.muro` and does not declare `List`.

### Load

- `Muro.Load`. An `import` is resolved from the importing file.

### Manual

- Terms: import names a file.
- Marks: `sort.muro` imports the list it sorts.

### Package

- Version 0.16.12.

## 0.16.11

Emitted C allocates through `MURO_ALLOC`. The macro is `malloc` unless the caller defines it before the generated file is compiled. A long-running process can point it at one block and set the cursor back to the start after each call. The pointer a function returns points into that block, so the caller reads or copies it before the reset. A fieldless constructor stays a static object and is not taken from the block.

### Emit

- `Muro.Emit.C`. Allocations call `MURO_ALLOC`.

### Manual

- Emit: the macro, and resetting the block after a call.

### Package

- Version 0.16.11.

## 0.16.10

A constructor with no fields was a fresh `malloc` on every use. `nil`, `nothing`, `true`, and `false` each allocated. `tt` already returns the address of one static object. A fieldless constructor now does the same, including one whose arguments are all erased. A constructor with a field still allocates. Generated code writes fields only in that allocating constructor, so sharing the static object cannot be observed.

### Emit

- `Muro.Emit.C`. A constructor with no runtime fields is one static object.

### Manual

- Emit: a fieldless constructor is static, like `tt`.

### Package

- Version 0.16.10.

## 0.16.9

C names that are keywords or library functions stay out of the way. `true` and `false` are keywords in C23 and macros in `<stdbool.h>`, so a constructor with either spelling became `static muro_bool *true(void)` and `cc` rejected it. `read`, `write`, `delete`, and `error` clash the same way once a harness includes `<unistd.h>` or compiles as C++. The emitter already prefixed C11 keywords. That list now runs through C23, and it includes the `<stdint.h>` typedefs the header itself includes and the common functions from stdio, stdlib, string, and unistd. `half` stays `half`.

### Emit

- `Muro.Emit.C`. A reserved C name is prefixed with `muro_`.

### Manual

- Emit: which C names get the prefix.

### Package

- Version 0.16.9.

## 0.16.8

Distinct atom spellings stay distinct in C. `:A` and `:a` both became `MURO_A`, and `cc` rejected the repeated enumerator. The checker and Elixir already kept them apart. The first spelling in the file keeps its enumerator. Each later spelling that sanitizes to the same identifier is bumped, the way other C names are. `:asc` stays `MURO_ASC`.

### Emit

- `Muro.Emit.C`. Atom enumerators are unique after sanitizing case, `-`, and `'`.

### Manual

- Terms: a colliding atom spelling gets a numeric suffix.

### Package

- Version 0.16.8.

## 0.16.7

A lambda applied on the spot emits to C. `(λ (m : Nat) → suc m) n` checked, and Elixir emitted it, and the C backend refused it with `c:lambda`. The argument is evaluated once into a local and the body uses that local. An erased binder drops the argument. A chain of lambdas peels one binder at a time. An unapplied lambda, and a call of a local function, are still `c:lambda`.

### Emit

- `Muro.Emit.C`. An application whose head is a lambda is a let.

### Manual

- Emit: an applied lambda is a local.

### Package

- Version 0.16.7.

## 0.16.6

A field that mentions another data type is strictly positive only when that type's fields are. `Bad` with a field `Wrap → Empty`, and `Wrap` with a field `Bad`, each checked as positive on its own, and together they are a proof of `Empty`. The checker instantiates the other type's parameters and holds every field to the same test. `Tree` and `Forest`, each storing the other as a field, still check. Agda `absentGo` treated the other data type as opaque; both checkers now open it.

### Checker

- `Muro.Check` and `agda/Muro/Check.agda`. Positivity and absence descend into another data type's constructor fields. A type already being unfolded is the inductive occurrence.

### Manual

- `examples/bad_wrap.muro`, in `examples.md`. Data and limits: the other data type is not opaque.

### Package

- Version 0.16.6.

## 0.16.5

A name is one declaration. Two data types both named `Foo`, a definition with a constructor's name, and two definitions both named `x` were accepted. The first is a proof of `{suc 0 ≡ 0 : Nat}`, then of `Empty`: the match looks up one `Foo` and a constructor of the other, skips the branch, and never checks it. Definitions, data types, and constructors are one set of names. Agda refers to each by index, so the collision cannot be written there.

### Checker

- `Muro.Ast.book_to_db/1` refuses a name that is already declared. The error names it.

### Manual

- `examples/bad_dup.muro`, in `examples.md`. Terms: the book has one set of names.

### Package

- Version 0.16.5.

## 0.16.4

A constructor field is strictly positive only when a stuck `match` is looked through. `Bad → Empty` under `match n` on a bound `Nat` was accepted, and that acceptance is a proof of `Empty`. Agda's `absentGo` already walked every subterm of a match, a rewrite, and a tensor operation. The Elixir check now does the same. A `match` on a concrete numeral still reduces before that walk.

### Checker

- `Muro.Check`. `absent_go?` walks `match` on `Nat`, on a data type, on `Empty`, and on `Unit`, and walks `rewrite`, tensor operations, and `~`.

### Manual

- `examples/bad_stuck.muro`, in `examples.md`.

### Package

- Version 0.16.4.

## 0.16.3

A mutual block is one descent. `ping` descending on its first argument and `pong` on its second was accepted, and that acceptance is a proof of `{suc 0 ≡ 0 : Nat}`, then of `Empty`. The block is refused unless one shared argument works for every member. `even` and `odd` still share their `Nat`. Agda `pickPos` had the same fallback; both checkers refuse the block.

### Checker

- `Muro.Check` and `agda/Muro/Check.agda`. When no shared index works for a block of two or more, a member that would pass on its own index is still an error.

### Manual

- `examples/bad_shared.muro`, in `examples.md`. `examples/even_odd.muro` is the mutual recursion that checks.

### Package

- Version 0.16.3.

## 0.16.2

`Pi` and `lam` are keywords only at a word boundary. `Pickle` and `lambda` are names. `Pi (x : Nat) → Nat` and `lam (x : Nat) → x` still parse as a pi and a lambda.

### Parser

- `Π` / `Pi` and `λ` / `lam` go through the same word boundary as the other keywords. `eat_kw` refuses a match when the next character continues an identifier.

### Package

- Version 0.16.2.

## 0.16.1

A `match` on a constructor with two or more fields now reduces correctly. The checker substituted the fields one at a time without weakening the ones already in place, so every field after the first landed one variable too low, on whichever binder came next in scope. `drop1 (cons y ys)` reduced to `zs`: the true `{drop1 (cons y ys) ≡ ys}` was refused and the false `{drop1 (cons y ys) ≡ zs}` checked. Agda was right; the Elixir mirror had drifted from it.

### Checker

- `Muro.Subst.inst_n/2` substitutes all the fields at once, as Agda's `appsFrom b args` does once β-reduced.

### Manual

- `examples/second_field.muro` and `examples/bad_second_field.muro`, in `examples.md`.

### Package

- Version 0.16.1.

## 0.16.0

A constructor field is strictly positive after unfolding. A spec name is the type it unfolds to, so `Contra := Bad → Empty` does not hide a negative field, and a harmless alias of `Nat` stays positive. `D` inside an argument of `D` is refused. Run and evidence definitions that reach each other are one block and descend on one shared argument, so `even`/`odd` check and a cycle of `Empty` does not. A `match` branch binds as many variables as the constructor has fields. `uncons` of an `Always` proof or a `~` proof is the unfold step: the head fact and the same predicate at the tails.

### Checker

- `Muro.Check` and `agda/Muro/Check.agda`. Positivity unfolds, then requires the data type absent, at the head of a spine whose arguments do not contain it, or only to the right of a `Π` whose domain does not contain it.
- A recursive block is the strongly connected component of run and evidence definitions. Productivity treats a call to any member as a self-call. Spec is not in the block.
- A branch whose binder count differs from the constructor telescope is an error. An out-of-range de Bruijn index is `unbound variable`.
- `uncons` uses the same step as `unfold`, for a bare `ν` and for an applied family.

### Manual

- `data.md`, `streams.md`, `limits.md`, `examples.md`.
- `examples/even_odd.muro`. `examples/always.muro` and `examples/bisim.muro` project a proof by `uncons`.
- `examples/cycle_empty.muro`, `examples/bad_positive.muro`, `examples/bad_alias.muro`, and `examples/bad_cons.muro` are the programs `mix muro.check` refuses.

### Package

- Version 0.16.0.

## 0.15.0

`--backend c` emits a `run` stream. `unfold` is a struct holding the seed, an environment for values the step closes over, and a function pointer for the step. `uncons` calls the step and returns the head together with a new struct for the tail; the original seed stays in place. Elixir emit is still `Stream.unfold`. `I64`, `F32`, and `Tensor` stay `c:machine`. A lambda that is not an unfold step stays `c:lambda`. `Always` and `~` stay omitted.

### Elixir

- `Muro.Emit.C`.

### Manual

- `emit.md`.

### Package

- Version 0.15.0.

## 0.14.0

A proof of `σ ~ τ` keeps that type in a product, a function argument, a constructor field, and a spec alias. Conversion compares both stream indices. The unfold step still takes its head goal from the indexed family, and the tail obligation stays `tail σ ~ tail τ`. Forming `~` checks that family, including in a binder domain, so a relation on `Stream F32` is refused. A recursive call wrapped in `rewrite`, `match`, or an annotation counts as an unfold head.

### Checker

- `Muro.Check`. `~` stays `{:bisim}` in every type position. The head-occurrence walk covers `rewrite`, annotation, `match`, and identity, as in Agda.

### Package

- Version 0.14.0.

## 0.13.0

`Always P s` unfolds to `P (head s) × Always P (tail s)`, and `σ ~ τ` unfolds to `{head σ ≡ head τ} × (tail σ ~ tail τ)`. The binder is the predicate at a stream, and the recursive component of `unfold` is checked at that predicate on the tails. `tt` no longer proves `Always` of `IsZero` at `natsFrom 0`, nor `natsFrom 0 ~ zeros`. Stream is unchanged: a bare `ν` still substitutes the seed for the binder.

### Checker

- `Muro.Check` and `agda/Muro/Check.agda`. An evidence self-call in that unfold step is the coinductive step.
- `examples/always.muro`, `examples/bisim.muro`.

### Manual

- `streams.md`, `examples.md`.

### Package

- Version 0.13.0.

## 0.12.0

`mix muro.emit` writes the `run` definitions of a file. The default backend is Elixir, the same text as `Muro.emit_file/3`. `--backend c` writes `<name>.h` and `<name>.c` next to the file. C is a closed book of `Nat`, `Unit`, and user data (`match` is a `switch`, erased arguments are dropped, `run internal` is `static`). A run that mentions `Stream` or `I64` / `F32` / `Tensor` is refused (`c:stream`, `c:machine`) and still emits on the Elixir backend. There is no new tag.

### Elixir

- `Muro.Emit.C`. `Muro.Emit.run_defs/1` is the shared run filter. `Muro.emit_c/2`.
- `mix muro.emit FILE [--backend elixir|c]`.

### Manual

- `emit.md`, README.

### Package

- Version 0.12.0.

## 0.11.0

`mix muro.check` puts a small book behind the file: `pred`, `plus`, `inj-suc`, `plus_suc`, `sym`, `cong`. They are ordinary definitions, checked by the same checker. A name the file defines replaces the prelude's, and so does any prelude definition that refers to a replaced name, so `plus_suc` is not a lemma about a different `plus`. A prelude `run` is emitted as `defp` only when a `run` term in the file calls it. `check_sig` on a book passed in directly is unchanged. The Agda kernel has no prelude.

### Elixir

- `lib/muro/prelude.muro`, `Muro.Prelude`. `Muro.check_file/2` and `Muro.emit_file/3` use it.
- `examples/using_prelude.muro`.

### Manual

- `language.md`, `emit.md`, `for-agents.md`, `examples.md`, README.

### Package

- Version 0.11.0.

## 0.10.0

A book is checked one definition at a time, concurrently, and every failure comes back. `check_sig` used to stop at the first error. Each definition was already checked against the whole book with its own fuel, and `checkSig-sound` is the conjunction of those results, so running them with `Task.async_stream` is the same function. The Agda checker is unchanged: it still stops at the first `fail`.

### Elixir

- `Muro.Check.check_sig/2` checks each definition on its own process (`ordered: true`, `timeout: :infinity`). `{:error, msg}` joins the failures in book order with a blank line. Fuel remains the only bound.
- `mix muro.check` raises that combined message.

### Manual

- `for-agents.md`, README.

### Package

- Version 0.10.0.

## 0.9.0

The write / check / fix loop prints surface syntax. A conversion error says `Fin n`, not `#0`. A parse or check error starts with `line:col`. `?` is an unsolved goal: it always fails, with the expected type and the binders in scope. It is not a metavariable and it never inhabits, so it is not in ⊢ and not in the Agda kernel.

### Language

- `?` is an atom. The checker refuses it in every mode, infer or check, with `unsolved hole`, `expected: …`, and `context:`. Fill it; a book that still has a hole does not check.
- Binder names on Π and λ are kept on the de Bruijn form so printed types use the names the program wrote.
- Parse errors and definition errors are prefixed `line:col:`. A definition error names the definition and the part (`type`, `body`, `productivity`, or a constructor).

### Elixir

- `Muro.Print`: surface printer, `offset_to_loc/2`, `hole_message/4`.
- `Muro.Parser`: source is kept for the duration of a parse; `def` / `data` carry `:loc`; `?` is `{:hole, loc}`.
- `Muro.Check`: RecSt carries binder names; conversion and views print with them; holes never succeed.
- `Muro.Emit` refuses a hole.

### Manual

- `language.md` (holes), `grammar.md`, `limits.md`, `for-agents.md`, `start.md`, `index.md`.

### Package

- Version 0.9.0.

## 0.8.0

Preservation holds in every mode. The one premise that was not monotone in the mode, the equation of a `rewrite`, now is: it is checked in evidence inside a run or evidence term and in spec inside a spec term (`rwtMode`). A type may therefore rewrite along an erased equation; a run or evidence body still needs evidence.

### Language

- `rewrite eq motive P in t` inside a spec term (a type, an erased argument) checks `eq` in spec. `Π (-e : {n ≡ m : Nat}) → Vec A (rewrite e motive (λ _ → Nat) in m)` is well-formed; before, an erased variable in the equation was refused in every mode. In run and evidence terms nothing changes.

### Kernel (Agda)

- `Muro.Env`: `rwtMode` (`spec ↦ spec`, otherwise `evid`), `≤ᵐ-rwtMode`, `rwtMode-mono`.
- `Muro.Judgement` `⇒-rwt`, `Muro.Typing` `t-rwt`: the equation at `rwtMode m`.
- `Muro.Typing`: the substitution lemmas (`⊨-sub`, `wf-sub`, `▹-sub`, `ca-sub`, `brs-sub`, `mot-sub`, `⊨-inst`) no longer require the substituted terms' mode to be at most evidence; `pres` / `pres*` no longer require the derivation's mode to be at most evidence. `Muro.Consistency` follows.
- `Muro.Check` `infer′` on `rwt`, `Muro.Soundness` `infer-sound`: the equation at `rwtMode m`. `--safe`, no postulates.

### Elixir mirror

- `Muro.Check`: `rwt_mode/1`; the `{:rwt, …}` clause of `infer` uses it. A test for the accepted spec form and the refused run form.

### Manual

- `identity.md` (the mode of the equation), `limits.md`, `extending.md` (positions are monotone in the mode).

### Package

- Version 0.8.0.

## 0.7.0

`match` on an indexed data type is in ⊢, with preservation and checker soundness. A branch is typed at its constructor's own indices: the checker no longer substitutes a scrutinee index for a constructor argument in the branch (no forcing). A constructor whose numeral index clashes with the scrutinee's (`0` against `suc(…)`, under any number of matching `suc`) is skipped, as before. What a branch needs to know about the scrutinee's indices it states in the motive as an equation and uses with `rewrite`; `examples/vec.muro` does this for `lookup`, with `inj-suc` as the evidence that `suc` is injective.

### Language

- `match e motive P | c₁ … | cₙ …` on `D params indices` has type `P indices e`. The branch for `c` binds every argument of `c` and is checked against `P` at `c`'s target indices and `c` applied to its arguments. Before, a constructor-argument variable that appeared as a target index was replaced in the branch by the scrutinee's index; a program that relied on that now carries the equation in the motive (see `manual/indexed.md`). The `vnil` branch of `lookup` is still skipped as a clash.
- `examples/vec.muro`: `pred`, `inj-suc : Π (-m : Nat) → Π (-p : Nat) → {suc(m) ≡ suc(p) : Nat} → {m ≡ p : Nat}`, and `lookup` with the index equation in the inner motives.

### Kernel (Agda)

- `Muro.Subst`: `motApp P is e` (the motive at the indices and the scrutinee), `motiveTail` (the motive's kind after its first index).
- `Muro.Data`: `BrTy σ i j np T P acc X` ends at `motApp P (drop np qs) (ctor i j acc)` for a constructor telescope ending in `dty i qs`; `Clash σ np is T` (a target index is a numeral that differs from the scrutinee's); renaming, substitution, and `≈` lemmas for both; `≈L-++-split`, `drop-++`.
- `Muro.Convert`: `≈-su-inj`, `≈-su-ze`.
- `Muro.Judgement`: `⇒-mData` takes the scrutinee's type as `dty di (ps ++ is)` with `length is ≡ nidxs d`, `MotiveOk` (the motive is well-formed over the scrutinee when there are no indices, and checks against `motiveTail` otherwise), branches `brs⟨ di , ps , is , P , ci ⟩` with `brs-∷` and `brs-skip` (a `Clash`); the type is `motApp P is e`.
- `Muro.Typing`: `t-mData`, `Mot⊨`, `b-skip`; renaming and substitution of motives and branches; preservation for ι on an indexed `match` (`brApp`, `Clash-▹`: a skipped constructor cannot be the scrutinee's head). `Muro.Wall`, `Muro.Consistency` follow.
- `Muro.Check`: `forceBr`, `analyzeForces`, `forcePairs`, `matchIdx` removed. `clashes` / `clashIdx` (the clash test, `NatView`), `checkBr` / `checkBrPi` bind one λ per Π, `checkMotive` and `firstMotLam` take the data type's index telescope. Fuel is spent only in `whnf`, `conv`, `isData`, `clashIdx`.
- `Muro.Soundness.Views`: `GoodSig` covers indexed data types (`tel` at `nparams d + nidxs d`); `clashIdx-sound`, `clashIdxs-sound`, `clashes-sound`, `motApp-β`, `Frag-motiveTail`, `firstMotLam-form`. `Muro.Soundness`: `checkMotive-sound`; `checkBr-sound`, `checkBrPi-sound`, `checkBranches-sound` over indexed data, with the skipped branch as `brs-skip`. Statements otherwise unchanged; `--safe`, no postulates.
- `Muro.ExampleVec`: `pred`, `suc-inj`, `lookup` with the index equation in the inner motives; `lookup-ok` still checks.

### Elixir mirror

- `Muro.Check`: `force_br`, `analyze_forces`, `walk_forces`, `match_idx`, `forces_for` removed; `clashes` / `clash_idxs` / `clash_idx` mirror `Check.clashes`; `check_br` / `check_br_n` without a force list.

### Manual

- `indexed.md` rewritten around the motive equation and `rewrite`; `limits.md`, `extending.md`, `examples.md`, `for-agents.md`, README.

### Package

- Version 0.7.0.

## 0.6.0

The kernel has one pair eliminator. `fst` and `snd` are no longer constructors of the term language: `fst t` parses to `let (a, b) = t in a` and `snd t` to `let (a, b) = t in b`, so `head` and `tail` are a `let` on `uncons` too. To keep them usable wherever they were, `let` is now also inferred: `⇒-letp` infers the body under the two binders and requires its type not to mention the components. Every use of pairs is now inside the proved fragment.

### Language

- `let (a, b) = e in t` is inferred as well as checked. The body's type is strengthened past the two binders; `let (x, y) = p in mkFin x`, whose type `Fin suc(x)` mentions `x`, is refused in inference position with `let: the body's type mentions a component of the pair` (it still checks against an expected type).
- `fst`, `snd`, `head`, `tail` are surface sugar for `let`. Same programs check; `head (tail s)` and `tail s ~ t` go through the inferred `let`.
- Parser: an application stops before `ident :` only at the start of a line (the next constructor of a `data` block). `{0 ≡ f x : Nat}` now parses; before, `f x` was cut at `x :`.

### Kernel (Agda)

- `Muro.Syntax`: `fst`, `snd` removed, with their clauses in every module (`Tag`, `Subst`, `SubstLemmas`, `Spine`, `Reduction`, `Convert`, `Check`, `Consistency`, `Soundness/*`). `Subst.fstTm` / `sndTm` build the `let` forms; `always` and `bisim` use them.
- `Muro.Subst`: `renM` (partial renaming), `strengthen₂ = renM unwk₂`. `Muro.SubstLemmas`: `renM-sound`, `strengthen₂-sound : strengthen₂ T ≡ ok C → T ≡ wk (wk C)`.
- `Muro.Judgement`: `⇒-letp`. `Muro.Typing`: `forget-⇒` case. `Muro.Wall`: `spec-⇒-uses` case. `Muro.Consistency`: `ne-untyped-⇒`, `progress-⇒` cases.
- `Muro.Frag`: `Frag-unren` (the fragment is closed under un-renaming). `Muro.Soundness`: `infer-sound` for `letp` through `strengthen₂-sound`; `checkTy-sound` on a `let` goes through `infer`. Statements unchanged; `--safe`, no postulates.
- `Muro.Check`: `infer′` has the `letp` clause; `whnf`, `synEqD`, `convND`, `hasSelf`, `occurs`, `occursD` lose the projection clauses.

### Elixir mirror

- `{:fst, _}` / `{:snd, _}` removed from `Muro.Ast`, `Muro.Subst`, `Muro.Check`, `Muro.Emit`. Parser desugars `fst`, `snd`, `head`, `tail`; `Always` and `~` build the `let` form. `Muro.Subst.strengthen2/1`. `Muro.Check`: `infer` clause for `{:letp, e, t}`.
- `examples/result.muro`: a failing `run` function returns `Result E A`; `ok` / `error` emit as `{:ok, _}` / `{:error, _}` because constructor names are the tags. Tests for it, for `fst` as `let`, for `head (tail s)`, and for the parser change.

### Manual

- `language.md` (Products), `grammar.md` (layout note), `streams.md`, `emit.md` (Failing functions), `limits.md`, `extending.md`, `examples.md`.

### Package

- Version 0.6.0.

## 0.5.0

A language addition: `let (a, b) = e in t` opens a pair. It is the eliminator an affine pair was missing. `fst p` and `snd p` each use `p`, so a pair-typed variable could never have both components used; `let` uses it once and binds both components, each affine.

### Language

- `let (a, b) = e in t`. `e` is inferred and must have type `A × B`; `t` is checked against the expected type with `a : A` and `b : B` in scope, both affine. `let (a, b) = (u, v) in t` reduces to `t[a := u, b := v]`. `let` only checks: at the head of an application it is refused with `let needs an expected type`.
- `fst` and `snd` are unchanged.

### Kernel (Agda)

- `Muro.Syntax`: `letp e t`, `t` under two binders (`a` at 1, `b` at 0); `Muro.Subst.inst₂`; renaming and substitution lemmas.
- `Muro.Reduction` / `Muro.Convert`: `ι-letp`, the `letp` congruence, `dev` / `tri` cases (confluence), `prod` and `pair` are rigid heads with shapes; `≈-prod-inj`.
- `Muro.Judgement`: `⇒-prod` (spec), `⇒-pair`, `⇐-pair`, `⇐-letp`. `Muro.Typing`: `t-prod`, `t-pair`, `t-letp`; preservation for `ι-letp`. `Muro.Wall`, `Muro.Consistency`: pairs are introduction forms; progress for `let`.
- `Muro.Frag`: `prod`, `pair`, `letp` join the fragment. `fst` and `snd` stay outside it.
- `Muro.Check`: `whnf` steps `ι-letp`; `check′` has the `letp` clause; `infer′` refuses it.
- `Muro.Soundness` (with `Conv`, `Views`): `viewProd-sound`; `infer-sound` / `check-sound` cases for `prod`, `pair`, `letp`. Statements unchanged; still `--safe`, no postulates.

### Elixir mirror

- `Muro.Ast`: named `{:letp, e, a, b, t}`, de Bruijn `{:letp, e, t}`. `Muro.Subst.inst2/3`. Lexer keyword `let`. Parser: `let ( a , b ) = e in t`. `Muro.Check`: `whnf`, conversion, occurrence checks, `check` clause, `infer` refusal. `Muro.Emit`: `({a, b} = e; t)`.
- `examples/pair.muro`; tests for the accepted and refused forms.

### Manual

- `language.md` (Products), `grammar.md`, `emit.md`, `limits.md`, `extending.md`, `examples.md`.

### Package

- Version 0.5.0.

## 0.4.2

A kernel fix to the descent check, and its redesign. A definition in `run` or `evidence` now descends on one argument position, the same at every self-call, and the checker finds that position; a self-reference must be applied. Two more ways to write a non-terminating `run` or `evidence` definition are closed, and the "first non-erased argument" rule is gone.

### Checker (`Muro.Check`)

- A self-call must pass a smaller variable *at the position of the argument it descends on*. Before, a smaller variable at any non-erased position counted, so `f (suc xp) y = f (suc (suc y)) xp` was accepted and diverges; with the `Type`-valued motive of 0.4.1 it gave an `evidence Empty`.
- The definition being checked may not occur unapplied in `run` or `evidence` (`loop n = apply loop n` was accepted; `apply` may apply it to anything). Error: `recursive definition must be applied to its arguments`. Spec is unchanged.
- The descent position is no longer fixed to the first non-erased argument. `checkBody` checks the body descending on the first non-erased position and, if that fails, on each later one; a definition with no self-call passes at once; when every attempt fails the first attempt's error is reported (the position only affects the descent check). `lookup` in `vec.muro` checks with or without its length erased.
- `RecSt` is `self`, `pos`, `nextArg`, `smaller`, `recOk`. `nextOk`/`keepNext` are replaced by `lamRec` (every leading λ, erased or not, is a position); the never-set `guarded` field is removed. `infer′` takes a Bool, "this term is the head of an application spine", passed to `checkRec` and `selfApplied`: the app case infers its head with it set, and the descent check runs only when it is not (once, on the maximal spine); the def case refuses an unapplied self-reference only when it is not. `infer` is `infer′ … false`. `checkRec` no longer needs the signature or the fuel.
- Elixir mirror: `infer/7` with `head?`, `check_rec/4`, `self_applied/4`, `arg_positions/2`, `lam_rec/1`, `infer_def/5`, `check_body/3`, `def_rec/2`.
- `Muro.Soundness`: `infer-sound` is stated for `infer′ … hd`, for every `hd`; `checkBody-sound` (whichever position succeeds, the body was checked with some recursion state); `brRec` follows `extRec`. Statements otherwise unchanged.
- Tests: the two counterexamples are refused; descent on a second argument and `lookup` with its length kept are accepted; a spec definition may still refer to itself unapplied.

### Manual

- `language.md` (Recursion and descent) rewritten for the one-position rule and the three things that are not descent; `data.md`, `indexed.md`, `start.md`, `extending.md` follow.

### Package

- Version 0.4.2.

## 0.4.1

A kernel fix. `match` on a `data` type marked every field of type `D …` as smaller, whatever the scrutinee was, so a self-call could descend on a field of a computed value (`match (f x) …`) or of a λ-bound variable that is not an argument. That accepted non-terminating `run` and `evidence` definitions, including an `evidence Empty`. `match` on `Nat` already required the scrutinee to be an argument or a smaller variable (`scrutOk`); `match` on a `data` type now does the same.

### Checker (`Muro.Check`)

- `checkBranches`, `checkBr`, `checkBrPi`, `forceBr` take the scrutinee flag `scrutOk rs e`; a field is smaller only if the flag holds and its type is `D …`. Elixir mirror: `check_branches`, `check_br`, `check_br_n`, `force_br` take `sm = scrut_ok(rs, e)`.
- `Muro.Soundness`: `brRec`, `checkBr-sound`, `checkBrPi-sound`, `checkBranches-sound` carry the flag; the statements are otherwise unchanged (⊢ has no descent rule).
- Test: a `boom`/`absurd` pair on a computed scrutinee and a λ-bound scrutinee are refused with `recursive call does not descend on a smaller argument`.

### Examples and manual

- `examples/vec.muro`, `agda/Muro/ExampleVec.agda`, `manual/indexed.md`: `lookup` erases its length `n` (`Π (-n : Nat)`), so `i : Fin n` is the argument recursion descends on and `j` from `fsuc m j` is smaller. Emitted `lookup/2` no longer takes the length.
- `manual/language.md`, `manual/data.md`: the scrutinee of the `match` that exposes a smaller variable must be the argument being descended on or a smaller variable.

### Package

- Version 0.4.1.

## 0.4.0

The checker is total and the soundness proof is `--safe`. `Muro.Check` carries no `TERMINATING` pragma: it is structurally recursive on the term, and fuel is spent only where a term is reduced. Running out of fuel is an error, never an unreduced term. All shipped examples check as before.

### Checker (`Muro.Check`, `mix muro.check`)

- Out of fuel is reported. `whnf` returns a `Result`; at fuel zero it fails with `out of fuel (the checker gave up reducing; raise the fuel)` instead of returning the term unreduced, so a term that needs more fuel is refused with that message rather than with a misleading type error (before: `cannot convert …`, `expected Π, got …`). Everything that reduces (`conv`, `isData`, the Π / identity / data / product / ν views, `instParams`, index matching, `checkUnfold`, `addT`) propagates it.
- `mix muro.check --fuel N path.muro` sets the fuel (default `2000`). `Muro.Check.check_sig/2` and `Muro.check_file/2` take `fuel: n`; `Muro.Check.default_fuel/0` is the default. There is no resumption: raise the fuel and check again.
- Fuel is spent only where a term is reduced (`whnf`, `conv`, `isData`, `matchIdx`) and where a forced index argument is substituted into a `match` branch (`forceBr`). `infer`, `check`, `checkTy`, the constructor spine, and the branches of a `match` are structural on the term.
- A constructor application is checked from the head of the spine (`inferCtorSpine`: the constructor's type at the parameters, then one Π per argument, an erased field in spec), then the residual telescope must be the expected type (`checkCtorApp`). Error texts: `constructor of another data type`, `not a constructor spine`, `too many constructor arguments`, `too few constructor arguments`.
- A run type is read syntactically after one `whnf` (`runTy`); under ν the body is read as it is, the bound variable counting as a run type (same answer as substituting `Unit`, without the substitution).
- An index clash in `match` is a value (`nothing` / `{:ok, :clash}`), not an error message that is matched by text.

### Agda (`agda/Muro`)

- `Muro.Check` is `--safe`. `whnf`, `dataWhnf`, `isData`, `isRunType`, `conv`, the views, `instParams`, `matchIdx`, `analyzeForces` return `Result`. `runTy` is structural. `checkBr` splits into `checkBr` (reduce the telescope) / `checkBrPi` (one λ against one Π) / `forceBr` (a forced argument, one unit of fuel). `checkLam`, `inferConv`, `inferArg` are named so that the case tree splits on the term.
- `Muro.Soundness` is `--safe` and split: `Muro.Soundness.Conv` (`whnf-sound`: when `whnf k σ t ≡ ok u` then `t ⟶* u` in spec and `u` is in the fragment; `synEq-sound`; `conv-sound`), `Muro.Soundness.Views` (`viewPi-sound`, `viewId-sound`, `viewData-sound`, `isData-sound`, `Tel`, `GoodSig`, `instParams-sound`, `analyzeForces-tel`), `Muro.Soundness` (`infer-sound`, `check-sound`, `checkTy-sound`, `checkAgainst-sound`, `inferConv-sound`, `inferCtorSpine-sound`, `checkCtorApp-sound`, `checkBr-sound`, `checkBrPi-sound`, `checkBranches-sound`, `checkDef-sound`, `checkSig-sound`). The proof is by structural recursion on the fragment witness `Frag e`; the depth-indexed copy `FragD` is gone. Statements are the same as in 0.3.0.
- `Muro.Judgement`: the list judgment `T ▹ as ⇝ R ⊣ u` is built from the head outwards (`args-[]`, `args-snoc`), as `Check.inferCtorSpine` walks a spine; `⇐-ctor` is unchanged. `Muro.Wall.spec-args-uses` and `Muro.Typing.forget-args` follow. `Muro.Spine.lamView` is removed.
- `Makefile`: `agda-safe` also checks `Muro.Check` and `Muro.Soundness`; `agda-soundness` and `agda-check` pass `--safe`. `agda/Muro.agda` imports the two new modules.

### Manual

- `limits.md`: what fuel bounds, what running out means, that removing the cap waits on normalisation; the soundness modules are `--safe`. `extending.md`, `for-agents.md`, `identity.md`, `index.md`, README: the module list, the fuel discipline for kernel changes, `inferCtorSpine`, `▹` from the head.

### Package

- Version 0.4.0.

## 0.3.0

The checker changes. Each change makes `Muro.Check` agree with ⊢ where they disagreed; the disagreements were found by proving the checker sound. All shipped examples check as before.

### Checker (`Muro.Check`, `mix muro.check`)

- A type is recognised by its shape. `checkTy` no longer reduces first: `Type` and `Π (x : A) → K` are kinds as written, anything else must infer a type convertible to `Type`. Refused now, accepted before: a term that merely reduces to `Type` or to a kind used as a type, such as `(λ (x : Nat) → Type) 0`. Error text: `Type has no type`.
- Arguments at a call site of an evidence definition are checked in the mode of the application. Inside an evidence term, `lem a` with `lem` an evidence definition checks `a` in `evidence` (before: in `spec`) and then discards its uses, so instantiating a theorem still consumes nothing. Refused now, accepted before: passing a spec variable to a theorem from an evidence term (`no promotion`).
- `isData` is fuelled, like every other loop over `whnf`: a recursive spec definition (`X : Type := D X`) at a `+` binder now fails with `+ requires a Data type` instead of not returning.

### Agda (`agda/Muro`)

- `Muro.Soundness`: the executable checker is sound for ⊢ on the fragment. Over a `GoodSig` (a fragment signature whose data types are non-indexed and whose constructor types are telescopes ending in the data type) and a fragment context, `infer k σ rs Γ m e ≡ ok (A , u)` gives `σ , Γ ⊢[ m ] e ⇒ A′ ⊣ u` with `A′ ≈ A` (`infer-sound`), `check … ≡ ok u` gives `⊢[ m ] e ⇐ A ⊣ u` (`check-sound`), `checkTy … ≡ ok tt` gives `⊢ A wf` (`checkTy-sound`); `checkDef-sound` and `checkSig-sound` are the corollaries for definitions and whole signatures. On the way: `whnf-sound` (`Check.whnf` is `⟶*` in spec and preserves the fragment), `synEq-sound`, `conv-sound` (`Check.conv` says yes → `≈`), `isData-sound`, `instParams-sound`, the spine views, and the `match` path (`checkBr-sound`, `checkBranches-sound`). The proof is by structural recursion on a depth-indexed fragment predicate (`FragD`). One direction only, for every fuel; the module imports `Muro.Check` and is therefore not `--safe`.
- `Muro.Frag` (the ⊢ fragment as a predicate on terms, lists, signatures, and contexts, closed under renaming and substitution) and `Muro.Tag` (constructor tags) are new and `--safe`. `Muro.Spine` gains the spine views `Check` uses (`ctorSpine`, `dtyArgs`, `defArgs`, `lamView`) with their characterisations.
- ⊢ reads types through `≈` wherever `Check` reads them through `whnf`: `type-el` (a type is a spec term whose sort is convertible to `Type`), `⇐-lam` and `⇐-refl` (the expected type is convertible to a Π / an identity type), `⇐-ctor` (constructor spine as a `Spine`, arguments along the instantiated telescope by the list judgment `T ▹ as ⇝ R`, replacing `ctor⟨ di , ps ⟩⇝`). `⇐-≈`: ⇐ is closed under conversion of the type. `⇒-app-aff` / `⇒-app-reuse` take their uses from `Env.appUses`.
- `Muro.Check`: `synEq` and `convN` compare constructor tags before structure; `defArgs`, `dtyArgs`, `ctorSpine`, `lamView` are the `Muro.Spine` views; `forcePairs`, `checkAgainst`, `checkTy` are in the form the proof follows; `infer′` takes the term before the mode (so that Agda's case tree splits on the term first). Behaviour unchanged except as listed under Checker.
- `Makefile`: `agda-safe` also checks `Muro.Frag` and `Muro.Tag`; new target `agda-soundness`.

### Manual

- `wall.md`, `identity.md`: the argument at an evidence call site is checked in evidence, its uses discarded. `limits.md`, `extending.md`, `for-agents.md`, README: what `Muro.Soundness` proves and does not, the new modules, and the three checker clauses the proof corrected.

### Package

- Version 0.3.0. `agda/Muro.agda` re-exports `Muro.Frag`, `Muro.Tag`, `Muro.Soundness`.

## 0.2.2

No checker change. Every book that checked under 0.2.1 checks under 0.2.2 with the same result. Agda and manual only.

### Agda (`agda/Muro`)

- `data` is in ⊢. `Muro.Judgement` has `⇒-dty` (a data former is a spec term of its declared kind), `⇐-ctor` (a constructor application checked against a `dty` type: parameters from the type, arguments along the instantiated telescope, an erased field in spec, as `Check.checkCtorApp`), and `⇒-mData` (`match` on a non-indexed data type: the motive at the scrutinee, one branch per constructor in declaration order, each of the type `BrTy` gives, as `Check.checkBranches`). Two auxiliary judgments carry the spine (`ctor⟨ di , ps ⟩⇝`) and the branches (`brs⟨ … ⟩`). `Muro.Env` gains `fieldMode` and `combineArg` (the mode and the uses of a constructor argument).
- Preservation covers ι for `match`. `Muro.Typing` types a constructor spine as one rule (`t-ctor`, with `ctor-inv` its inversion), `match` by `t-mData`, and proves `pres` for `ι-data`: the branch for the constructor applied to the constructor's arguments has the motive at the scrutinee (`brApp`). The proof needs nothing of the data declarations beyond what the derivations carry. Mode weakening, renaming, substitution, and `forget-⇐` extend to the new rules.
- Reduction knows `match`. `Muro.Reduction` has `⇛-ιdata` and the complete development of `mData` on a constructor spine; confluence is re-proved with it. `Muro.Convert` has `ι-data` and `mData-e` in `⟶` (exactly `Check.dataWhnf`), constructor and `dty` spines as normal forms, `≈L` on argument lists, `≈-dty-inj`, and the separation of constructor spines from `dty` spines and rigid heads.
- `Muro.Spine` (application spines as a relation, unique for rigid heads) and `Muro.Data` (`IsData`, `ReuseOk`, `InstParams`, `BrTy`, each closed under renaming, substitution, and conversion) are new. `IsData` is σ-relative and covers `dty` spines whose parameters are Data, as `Check.isData`; `reuse` binders and applications use it in ⊢ and ⊨.
- `Muro.Wall`: `no-run-dty` / `no-evid-dty`; spec derivations still carry zero uses through the new rules.
- `Muro.Consistency`: `σ-empty` declares no data type, so constructor and `dty` spines are untyped in it; `Empty-nf`, progress, and `Empty-nf⊨` cover the new normal forms. `Empty-evid-from` is unchanged: normalisation of closed evidence remains the one hypothesis.
- Still outside ⊢: `match` on an indexed data type (forced indices), ν, Tensor. ⊢ does not check `data` declarations (`Check.checkData`: positivity, small fields).

### Manual

- `extending.md`, `limits.md`, `for-agents.md`, README: the fragment now includes `data`; the new modules and what a rule whose subject is a variable costs.

### Package

- Version 0.2.2. `agda/Muro.agda` re-exports `Muro.Spine` and `Muro.Data`.

## 0.2.1

No checker change. Every book that checked under 0.2.0 checks under 0.2.1 with the same result. Agda and manual only.

### Agda (`agda/Muro`)

- Preservation is a theorem. `Muro.Typing` defines the declarative judgment `⊨` (⊢ without uses, conversion at the root of every rule) and proves: ⊢ is sound for `⊨` (`forget-⇐`), mode weakening along run ≤ evid ≤ spec, renaming, substitution (`⊨-sub`, `⊨-inst`), and `pres`: a `⟶` step, taken in any mode, keeps the type of a run- or evidence-mode derivation over a signature whose bodies have their declared types. `Muro.Consistency.Empty-evid-from` now takes only `Normalising`; `preservation` is the specialised corollary at `σ-empty`.
- Conversion is congruent. `Muro.Reduction` defines parallel reduction `⇛` (δ, β, ι, `ann`, congruent under every constructor of `Tm`), closed under substitution, confluent by complete developments (triangle property). `≈` in `Muro.Convert` is the equivalence generated by `⇛`, so it is closed under substitution and joinability comes from confluence, not from determinism of a strategy. Inversion is by rigid head (`≈-shape`) and Π / ≡ are injective up to `≈`. `Muro.SubstLemmas` holds the renaming / substitution algebra.
- `⟶` is exactly the `Check.whnf` strategy: the congruences in an application argument and under `suc` are gone (they served only the old `≈-nf` inversion).
- ⊢ takes conversion in spec mode, so every def unfolds during conversion, as `Check.whnf` does. Before, ⊢ could not check an evidence term whose type mentions a spec def although `Check` accepts it.
- `Muro.Env`: the mode order `≤ᵐ` (run ≤ evid ≤ spec) with `allowedDef` monotone.
- Recorded, not changed: the equation of a `rewrite` is checked in evidence whatever the surrounding mode is, so positions are not monotone in the mode inside spec terms and preservation is not claimed for spec derivations.

### Manual

- `extending.md`: the new modules, what each step of the order must add to them, and the two mode facts the metatheory depends on.
- `limits.md`, `for-agents.md`, README: what is proved now.

### Package

- Version 0.2.1. `agda/Muro.agda` re-exports the new modules.

## 0.2.0

The checker changes. A book that checked under 0.1.0 still checks unless it used a kind as a small type; all shipped examples are unchanged.

### Checker (`Muro.Check`, `mix muro.check`)

- Kinds are not small types. `Type` and `Π (x : A) → K` with `K` a kind are well-formed and may be the type of a `def`, a binder domain, a motive, or the sort of an identity type, but they are not terms of type `Type`. Refused now, accepted before: `Π (_ : Unit) → Type` where a term of type `Type` is expected, `Type × A`, and a `data` constructor field of type `Type` (parameters `(A : Type)` are exempt). Each of these made `Type` a retract of a small type, and with β or a `Type` motive that is Girard's paradox in `spec`. The premises that moved from well-formed to `: Type`: the codomain of `Π`, both components of `×`, the body of `ν` (kernel only; the surface ν is `Stream`), and constructor fields.
- Error text for these cases is `Type has no type (no Type : Type)`, tagged with the def or constructor.

### Agda (`agda/Muro`)

- Conversion in ⊢ is a relation. `Muro.Convert` defines deterministic weak-head reduction `⟶` (δ, β, ι for `Nat` / `Unit` / `Empty` / `rewrite`, congruence under `suc`, in the function and argument of an application, and in eliminator scrutinees) and `≈` as its equivalence closure, without fuel. `⇐-conv`, `⇐-lam`, `⇐-refl`, and the `Π` / `≡` views of `Muro.Judgement` use `≈` instead of `_≡_`. `≈` does not reduce under `λ`, `Π`, identity types, motives, or branches. `≈-nf`: distinct normal forms are not convertible.
- `Muro.Judgement`: `wf` has `type-pi`; `⇒-pi` checks the codomain against `Type`. `⇒-var-run` and `⇒-var-evid` were mis-parenthesised (two premises instead of `(qtyOf Γ x ≡ erased → ⊥)`) and no run or evidence variable was derivable; fixed.
- `Muro.Consistency`: the `Empty-evid` postulate is deleted. Proved: introduction forms never check against `Empty`; no closed normal evidence term has type `Empty`; closed neutral terms are untyped in the empty context; closed well-typed evidence terms are normal or take a `⟶` step. `Empty-evid-from : Preservation → Normalising → … → ⊥` states what remains. `Empty-evid` itself is not proved.
- `make agda` checks `Muro.Judgement`, `Muro.Wall`, `Muro.Consistency`, and their imports under `--safe`, then the whole tree. `Muro.Env` (signature, context, uses) is split out of `Muro.Check`, and the PHOAS-to-de-Bruijn pass (`TERMINATING`) is split out of `Muro.Subst`, so the theorem modules have no `TERMINATING` dependency. There are no postulates in `agda/`.
- data, ν, and Tensor are still outside ⊢.

### Manual

- `language.md`: small types versus kinds; `Type` is impredicative by design.
- `limits.md`: the refused retracts; the `⇒-pi` bug is recorded as fixed.
- `data.md`: constructor fields are small.
- `extending.md`: `Muro.Judgement` / `Muro.Convert` are a step of the order; the premises that keep the sort consistent, including why `⇒-idt` keeps a kind as its sort.
- `for-agents.md`: file map covers every Agda module and marks which are not `--safe`.

### Package

- Version 0.2.0. `CHANGELOG.md` ships in the Hex package. README points at Hex.

## 0.1.0

First release on Hex, owned by the `murolang` organization. MIT.

- `Muro.Lexer` returns byte spans for a fragment. `Muro.MakeupLexer` maps those spans to Makeup tags.
