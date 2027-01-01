Code.require_file("ir_diff_helper.exs", __DIR__)

defmodule Muro.IRDiffCorpus do
  @moduledoc false
  # Shared corpus manifest, deterministic sharding, split-book cache, and
  # differential assertions for `Muro.IRDiffTest` and its concurrent shard and
  # `:slow` chunk modules.
  #
  # Why the corpus is split across separate `async: true` test modules:
  # ExUnit runs tests within one module sequentially and schedules separate
  # `async: true` modules concurrently up to `--max-cases`. Each shard or chunk
  # therefore runs inside ExUnit's own concurrency limit (no nested
  # `Task.async_stream` multiplying workers) and gets its own 600_000 ms
  # timeout.
  #
  # Why the 51 heavy HalfCheetah wide-integer runs are tagged `:slow`:
  # `examples/rl_halfcheetah_wide.muro` (412 runs),
  # `examples/rl_halfcheetah_gpu.muro` (452 runs, importing all of wide), and
  # `examples/rl_halfcheetah_synth_policy.muro` (462 runs, importing all of gpu)
  # express Q40 physics, 9x9 matrix/LDLT, constraint, and QP loops as `Nat`
  # countdown loops over `Mat9W`/`Vec9W`/`ConSetW`/`ResSetW`/`U128`. In
  # call-by-name `Muro.Check.normalize/3` (`whnf_app` reduces reused arguments
  # only to WHNF, leaving constructor fields as thunks), 35 of those runs hit
  # the 15 s `@ref_ms` timeout (e.g. `ldltSolve9W` hits two 15 s timeouts,
  # `m9AddDiagGoW` scales ~3.5x per iteration, and `phiDerivsDirectW` hits one
  # 15 s timeout on `rl_halfcheetah_gpu.muro`), `computeFKW` takes ~32 s across
  # 4 cases (~8 s/case), and 15 top-level physics/QP/step/rollout runs saturate
  # `@eval_fuel = 100_000` on 3-4 cases (~10-14 s idle per run). Because
  # `IRDiff.check_run/3` seeds `:rand` with `{ctx.path, name}`, each importing
  # book generates distinct inputs on multi-field wide structs and is evaluated
  # independently rather than reusing cached run verdicts.
  #
  # Default `mix test` covers all other corpus books plus the 361 / 401 /
  # 411 fast runs of the three HalfCheetah books across 10 concurrent shards.
  # The 51 explicitly named heavy runs for each of the three HalfCheetah books
  # run in 30 concurrent `:slow` modules (10 chunks per book, 5-6 runs each),
  # executed in CI by `mix test --warnings-as-errors --only slow`. Loaded
  # split HalfCheetah contexts are shared read-only via `:persistent_term` so
  # memory stays bounded and each split book is elaborated once per VM.

  import ExUnit.Assertions

  alias Muro.IRDiff

  @corpus ["examples/**/*.muro", "test/fixtures/**/*.muro", "lib/muro/std/*.muro"]

  @default_shards 10
  @slow_chunks_per_book 10
  @cases 4

  # Minimum run and image-agreement floors per default shard. Across the 10
  # default shards, the sums (1200 runs, >1200 closures, >1200 shared) strictly
  # enforce the original corpus-wide >= 1000 / > 1000 bounds.
  @min_shard_runs 120
  @min_shard_agreed 120

  @split_halfcheetah_books [
    {"examples/rl_halfcheetah_wide.muro", :wide, "Wide"},
    {"examples/rl_halfcheetah_gpu.muro", :gpu, "Gpu"},
    {"examples/rl_halfcheetah_synth_policy.muro", :synth_policy, "SynthPolicy"}
  ]

  # Runs in the three HalfCheetah wide-integer books that hit `@ref_ms = 15_000`
  # `:ref_timeout` on generated inputs (35 runs, including `phiDerivsDirectW`
  # on `rl_halfcheetah_gpu.muro`) plus `computeFKW` (~32 s across 4 cases,
  # ~8 s/case, close to `@ref_ms` under concurrent CI load).
  @slow_ref_timeout_runs [
    "i128DivQ40",
    "m9AddRank1GoW",
    "m9AddRank1W",
    "m9AddDiagW",
    "ldltFactorGoW",
    "ldltFillRowGoW",
    "ldltResStepW",
    "ldltDiagW",
    "ldltSolve9W",
    "addBodyMassTermsW",
    "addBodyMassW",
    "computeMassMatrixGoW",
    "addBodyBiasTermsW",
    "computeBiasGoW",
    "computeBiasW",
    "computeImpU128",
    "computeDFromImpW",
    "impDGoW",
    "computeImpAndDW",
    "buildEpConW",
    "collectLimsGoW",
    "collectAllConstraintsW",
    "ghAddRowOptW",
    "ghAddRowW",
    "ghAddEpRowsOptW",
    "ghAddEpOptW",
    "ghAddEpW",
    "evalGradHessOptW",
    "buildResSetW",
    "buildResSetLoopW",
    "phiDerivsResW",
    "lineSearchGoW",
    "lineSearchResGoW",
    "constraintForceW",
    "computeFKW",
    "phiDerivsDirectW"
  ]

  # Top-level HalfCheetah physics/QP/step/rollout runs that saturate
  # `@eval_fuel = 100_000` on 3-4 generated cases (~10-14 s idle per run).
  @slow_eval_heavy_runs [
    "computeMassMatrixW",
    "evalGradHessW",
    "lineSearchStepW",
    "lineSearchWithMDiffW",
    "lineSearchW",
    "substepSolveGoW",
    "substepHCW",
    "runSubstepsW",
    "stepContW",
    "stepDiscreteW",
    "stepDiscreteCodeW",
    "rolloutPhaseGoW",
    "rolloutPhasePolicyW",
    "rolloutFeedbackGoW",
    "rolloutFeedbackPolicyW"
  ]

  @heavy_halfcheetah_runs @slow_ref_timeout_runs ++ @slow_eval_heavy_runs

  # Books that do not check on their own: negative examples, library
  # fragments that are only imported, books with unsupplied params,
  # and the check-json fixtures whose refusal is the point of the file.
  @not_books ~w(
    examples/bad_alias.muro examples/bad_cons.muro examples/bad_dup.muro
    examples/bad_field_choice.muro examples/bad_pair_bindings.muro
    examples/bad_positive.muro examples/bad_second_field.muro
    examples/bad_shared.muro examples/bad_stuck.muro examples/bad_wrap.muro
    examples/cshrl/lib/agent.muro examples/cshrl/lib/core.muro
    examples/cshrl/lib/finder.muro examples/cshrl/lib/placement.muro
    examples/cshrl/lib/successor.muro examples/cshrl/lib/successor_sum.muro
    examples/cshrl/lib/synth.muro examples/cycle_empty.muro
    examples/fill/add1.muro examples/may-fail-hold.muro
    examples/may-fail-missing.muro test/fixtures/check-json/doc_again.muro
    test/fixtures/check-json/doc_break.muro test/fixtures/check-json/doc_twice.muro
    test/fixtures/check-json/doc_unknown.muro test/fixtures/check-json/failed.muro
    test/fixtures/check-json/hole.muro test/fixtures/check-json/mismatch.muro
    test/fixtures/check-json/parse.muro test/fixtures/check-json/slow.muro
    test/fixtures/choreo_untold.muro test/fixtures/once_not_every_key.muro
  )

  # Books with no run either image elaborates: sessions, families,
  # temporal and may-fail books, and books whose runs are all evidence.
  @no_runs ~w(
    examples/async-meetings.muro examples/cshrl/std/bool.muro
    examples/even_dec.muro examples/keyed-commands.muro
    examples/keyed-publish.muro examples/keyed-release.muro
    examples/keyed-rollback.muro
    examples/keyed-slots.muro
    examples/may-fail-control.muro
    examples/may-fail-free.muro examples/may-fail-send.muro
    examples/ping.muro examples/prefix.muro examples/temporal.muro
    examples/window-trace.muro
    lib/muro/std/classical.muro lib/muro/std/path.muro
    test/fixtures/keyed-rollback-unmarked.muro
    test/fixtures/pytest_order/ord.muro
    test/fixtures/reason_match.muro
  )

  # Runs that reach no value under normalize on the `@cases` generated
  # inputs. Some of them reach a value on a later generated input:
  # the generator does not tie a vector's length to its index, and
  # an `F32` vector is generated only on some inputs.
  # `lookup` takes a `Fin n` and a `Vec A n`, and the generator does not
  # tie the two indices, so the reference is stuck when they differ,
  # which happens on each of the `@cases` inputs.
  # `Monoid A` stores an operation. A generated record is refused
  # (`:pi_field`), and `add32` and the other monoid definitions normalise
  # to a value that still contains that function. `greduce` and `gscan`
  # take the record, so every input is skipped. `gpu_kernels.muro`
  # imports the same definitions, and the corpus checks both books.
  # `gfold2` takes an `F32` zero. The generator has no `F32` value, so
  # `gfold2`, `gfold2-acc`, and `gfold2-row` skip every input in each
  # book that imports `std:gpu.muro`.
  # `gpu_f32_kernels.muro` imports them too. `saxpy` takes an `F32`
  # scalar, and the generator has no `F32` value, so every input is
  # skipped. `identf` is `ggatherf`. `hold` is the identity at `F32`
  # in the real-projection books, and the same gap skips every input.
  # `exact_reals.muro` imports `real_proj.muro`, so that `hold` is
  # present there too. `ramanujan.muro` imports `exact_reals.muro`,
  # and the same `hold` is present in that book.
  # `piAt` multiplies by 239 on every input. Eval spends its fuel on
  # that product, so every input is skipped. `ramanujanAt` calls
  # `piAt`, and the imported `piAt` is skipped the same way.
  # `test/fixtures/f32_greduce.muro` imports the same monoid runs.
  # `sumf` takes `Monoid F32`, so every input is skipped the same way.
  # `kernel.muro` and `gpu_kernel_logic.muro` import those monoid runs.
  # `kreduce`, `kscan`, and `kreduce-aligned` take the record.
  # `fsq` and `rmsScale` take an `F32` scalar, and the generator has
  # no `F32` value. In the example, `kgatherf` and `kprod` reach no
  # value on the first `@cases` inputs and a value on later ones,
  # as `ggatherf` and `identf` do in `gpu_f32_kernels.muro` and
  # `lookup` does in `vec.muro`.
  # `rl_cartpole.muro`, `rl_cartpole_numeric.muro`, `rl_cartpole_policy.muro`,
  # `rl_cartpole_reals.muro`, `rl_cartpole_synth_policy.muro`,
  # `rl_inverted_pendulum.muro`, `rl_inverted_pendulum_policy.muro`,
  # `rl_inverted_pendulum_reals.muro`, `rl_swimmer.muro`, `rl_swimmer_numeric.muro`,
  # `rl_swimmer_synth_policy.muro`, `rl_grid.muro`, and `rl_grid_policy.muro`
  # import `std:gpu.muro`, so they carry those same monoid runs; `ggatherf`
  # hits the same untied F32-vector/index skip on seeds where it draws none.
  # `real_trig.muro` imports `exact_reals.muro` (carrying `hold` and `piAt`)
  # and adds `holdCosF32` and `holdSinF32` taking `F32`; `rl_cartpole_reals.muro`
  # adds `holdF32` and `policyF32` taking `F32`, while `denomExact`,
  # `invDenomMagExact`, `thetaAccExact`, `batchStep*`, `errStepPole`,
  # `invDExactQR`, `realStepFromTrig`, the fixed-point box-scaling helpers
  # (`scale-box-lo`, `scale-box-hi`, `sb-*`) in `rl_cartpole_numeric.muro` and
  # `rl_cartpole_synth_policy.muro`, and `policy` (which compares biased `Nat`
  # coordinates against `3 * state-bias = 3145728`) in `rl_cartpole_synth_policy.muro`
  # exceed the single-case normalization budget or draw untied vector lengths on
  # generated inputs. Likewise, `rl_inverted_pendulum*.muro` add `holdF32`, `f32*`, and
  # `policyF32` taking `F32`, while `vecSync` (in `rl_inverted_pendulum.muro`),
  # `batchPolicy`, `batchPolBit0`, `batchRewards`, `batchHealthyRewards`,
  # `batchF32ThM2Thd`, `batchSubstep*`, `batchFinalizeStep`, `batchStep*`,
  # `batchClosedLoopStep`, `denomExact`, `invRatioExact`, `rthExact`,
  # `xAccExact`, `thAccExact`, `substepWithForceExact`, `twoSubstepsExact`,
  # `stepKinPolicy`, `rolloutU32_999`, `rolloutU32_1000`, `rx16Real`,
  # `xAccNumReal`, `thAccNumReal`, `xAccReal`, `thAccReal`,
  # `realSubstepFromTrig`, `realStepFromTrig`, `invRatioExactQR`, `substepNxQ`,
  # `errSubstepIP`, and `errStepIP` either draw untied vector lengths or exceed
  # the single-case evaluation budget. Similarly, `rl_swimmer*.muro` carry
  # `vecSync`, `batchVxFromParts`, `batchStep*`, exact fixed-point step runs
  # (`stepExact`, `stepRewardExact`, `stepVxExact`, `stepVyExact`, `nextQExact`),
  # biased interval-box helpers (`mul-biased`, `iv-*`, `sw-step-clamped*`,
  # `sw-reward-clamped*`, `step`), and `eval-lin` that either draw untied vector
  # lengths or exceed the single-case normalization/evaluation fuel budget.
  # `rl_halfcheetah.muro` uses Q40 (`SCALE_N = 2^40`) fixed-point arithmetic
  # whose Peano `times`/`quot` evaluations in `Muro.IR.Eval` exhaust the
  # single-case `@eval_fuel` budget on `divS`, `sinCos*`, `ldltSolve9`,
  # kinematics/dynamics, constraint assembly, `substepHC`, and `step*`.
  # `rl_halfcheetah_wide.muro`, `rl_halfcheetah_gpu.muro`, and
  # `rl_halfcheetah_synth_policy.muro` use `std:wide.muro` `I128` Q40 arithmetic,
  # where the deepest physics/solver routines (`computeMassMatrixW`,
  # `evalGradHessW`, `lineSearchW`, `lineSearchWithMDiffW`, `phiDerivsDirectW`,
  # `substepHCW`, `step*W`) exhaust `@eval_fuel` deterministically on all 4
  # generated inputs (listed in `@untied`), and countdown-loop routines in
  # `@slow_ref_timeout_runs` (such as `ldltSolve9W`, `m9AddDiagW`,
  # `m9AddRank1W`, `computeBiasW`, `computeDFromImpW`, `phiDerivsResW`) can
  # hit `@ref_ms = 15_000` in call-by-name `Check.normalize`, alongside the
  # imported `std:gpu.muro` monoid/fold runs in the GPU books.
  # `rl_hopper.muro` uses unboxed Q40 `U64` arithmetic so all lower-level
  # runs agree, while the four top-level multi-stage RK4 + Newton QP runs
  # (`forwardAcc`, `substepHopper`, `stepCont`, `stepDiscrete`) exceed the
  # single-case `@eval_fuel` budget; `rl_hopper_numeric.muro` and
  # `rl_hopper_synth_policy.muro` inherit those step wrappers (`step`,
  # `stepWithProg`, `closedLoopStep`, `closedLoopSummary`).
  # `std:clifford.muro` (`lib/muro/std/clifford.muro`) and `examples/clifford.muro`
  # implement exact rational `Cl(3,0)` multivector products over Peano `Nat`, so
  # `mvMul` (and its thin wrappers `cl3Product`, `certifiedCl3Mul`) exceeds the
  # single-case `@eval_fuel` budget on dense 8-blade generated inputs while all
  # 81 remaining runs agree; `examples/clifford_wgsl.muro` imports both
  # `std:gpu.muro` and `std:clifford.muro` and adds `F32` WGSL kernels
  # (`cl3MulF32*`, `cl3GradeInvF32*`, `cl3RevF32*`, `cl3ScaleF32`) whose inputs
  # have no `F32` generator.
  # `lib/muro/std/real-comp.muro` defines `Real` with constructor `mk` storing
  # function fields (`seq` and `mod`). Runs taking a `Real` (`seqOf`, `modOf`,
  # `approxAt`, `regReal`, `neg`, `add`, `sub`, `doubleReal`, `boundExp`,
  # `mul`, `compare`, `sqrt`, `regAdd`, and `verifiedSumSample` in
  # `examples/real_hybrid.muro`) are skipped by the input generator
  # (`:pi_field`), while runs returning a `Real` (`ofDyadic`, `zeroR`, `oneR`,
  # `twoR`, `sqrtTwoR`, and `twoReal`, `rootTwo`, `rootTwoPlusOne` in
  # `examples/real_hybrid.muro`) normalize to closure-bearing `mk` values
  # rather than first-order values. `lib/muro/std/real-class.muro` and
  # `examples/real_hybrid.muro` import `real-comp.muro` and carry those same
  # `Real` runs; `bracketRootTwo` in `examples/real_hybrid.muro` evaluates
  # `sqrt` and `compare` at precision `1/32` and exceeds `@eval_fuel`.
  @untied [
    {"examples/clifford.muro", "certifiedCl3Mul"},
    {"examples/clifford.muro", "cl3Product"},
    {"examples/clifford.muro", "mvMul"},
    {"examples/clifford_wgsl.muro", "add32"},
    {"examples/clifford_wgsl.muro", "add8"},
    {"examples/clifford_wgsl.muro", "and32"},
    {"examples/clifford_wgsl.muro", "and8"},
    {"examples/clifford_wgsl.muro", "cl3GradeInvF32"},
    {"examples/clifford_wgsl.muro", "cl3GradeInvF32Lane"},
    {"examples/clifford_wgsl.muro", "cl3MulF32"},
    {"examples/clifford_wgsl.muro", "cl3MulF32Lane"},
    {"examples/clifford_wgsl.muro", "cl3RevF32"},
    {"examples/clifford_wgsl.muro", "cl3RevF32Lane"},
    {"examples/clifford_wgsl.muro", "cl3ScaleF32"},
    {"examples/clifford_wgsl.muro", "gfold2"},
    {"examples/clifford_wgsl.muro", "gfold2-acc"},
    {"examples/clifford_wgsl.muro", "gfold2-row"},
    {"examples/clifford_wgsl.muro", "greduce"},
    {"examples/clifford_wgsl.muro", "gscan"},
    {"examples/clifford_wgsl.muro", "gscan8"},
    {"examples/clifford_wgsl.muro", "gzip"},
    {"examples/clifford_wgsl.muro", "mul32"},
    {"examples/clifford_wgsl.muro", "mul8"},
    {"examples/clifford_wgsl.muro", "mvMul"},
    {"examples/clifford_wgsl.muro", "or32"},
    {"examples/clifford_wgsl.muro", "or8"},
    {"examples/clifford_wgsl.muro", "xor32"},
    {"examples/clifford_wgsl.muro", "xor8"},
    {"examples/gpu_kernels.muro", "add32"},
    {"examples/gpu_kernels.muro", "add8"},
    {"examples/gpu_kernels.muro", "addShl"},
    {"examples/gpu_kernels.muro", "addShr"},
    {"examples/gpu_kernels.muro", "addX"},
    {"examples/gpu_kernels.muro", "and32"},
    {"examples/gpu_kernels.muro", "and8"},
    {"examples/gpu_kernels.muro", "gfold2"},
    {"examples/gpu_kernels.muro", "gfold2-acc"},
    {"examples/gpu_kernels.muro", "gfold2-row"},
    {"examples/gpu_kernels.muro", "greduce"},
    {"examples/gpu_kernels.muro", "gscan"},
    {"examples/gpu_kernels.muro", "gscan8"},
    {"examples/gpu_kernels.muro", "mul32"},
    {"examples/gpu_kernels.muro", "mul8"},
    {"examples/gpu_kernels.muro", "or32"},
    {"examples/gpu_kernels.muro", "or8"},
    {"examples/gpu_kernels.muro", "xor32"},
    {"examples/gpu_kernels.muro", "xor8"},
    {"examples/gpu_f32_kernels.muro", "add32"},
    {"examples/gpu_f32_kernels.muro", "add8"},
    {"examples/gpu_f32_kernels.muro", "and32"},
    {"examples/gpu_f32_kernels.muro", "and8"},
    {"examples/gpu_f32_kernels.muro", "gfold2"},
    {"examples/gpu_f32_kernels.muro", "gfold2-acc"},
    {"examples/gpu_f32_kernels.muro", "gfold2-row"},
    {"examples/gpu_f32_kernels.muro", "ggatherf"},
    {"examples/gpu_f32_kernels.muro", "greduce"},
    {"examples/gpu_f32_kernels.muro", "gscan"},
    {"examples/gpu_f32_kernels.muro", "gscan8"},
    {"examples/gpu_f32_kernels.muro", "identf"},
    {"examples/gpu_f32_kernels.muro", "mul32"},
    {"examples/gpu_f32_kernels.muro", "mul8"},
    {"examples/gpu_f32_kernels.muro", "or32"},
    {"examples/gpu_f32_kernels.muro", "or8"},
    {"examples/gpu_f32_kernels.muro", "saxpy"},
    {"examples/gpu_f32_kernels.muro", "xor32"},
    {"examples/gpu_f32_kernels.muro", "xor8"},
    {"examples/gpu_kernel_logic.muro", "add32"},
    {"examples/gpu_kernel_logic.muro", "add8"},
    {"examples/gpu_kernel_logic.muro", "and32"},
    {"examples/gpu_kernel_logic.muro", "and8"},
    {"examples/gpu_kernel_logic.muro", "gfold2"},
    {"examples/gpu_kernel_logic.muro", "gfold2-acc"},
    {"examples/gpu_kernel_logic.muro", "gfold2-row"},
    {"examples/gpu_kernel_logic.muro", "fsq"},
    {"examples/gpu_kernel_logic.muro", "greduce"},
    {"examples/gpu_kernel_logic.muro", "gscan"},
    {"examples/gpu_kernel_logic.muro", "gscan8"},
    {"examples/gpu_kernel_logic.muro", "kgatherf"},
    {"examples/gpu_kernel_logic.muro", "kprod"},
    {"examples/gpu_kernel_logic.muro", "kreduce"},
    {"examples/gpu_kernel_logic.muro", "kreduce-aligned"},
    {"examples/gpu_kernel_logic.muro", "kscan"},
    {"examples/gpu_kernel_logic.muro", "kscan8"},
    {"examples/gpu_kernel_logic.muro", "mul32"},
    {"examples/gpu_kernel_logic.muro", "mul8"},
    {"examples/gpu_kernel_logic.muro", "or32"},
    {"examples/gpu_kernel_logic.muro", "or8"},
    {"examples/gpu_kernel_logic.muro", "rmsScale"},
    {"examples/gpu_kernel_logic.muro", "xor32"},
    {"examples/gpu_kernel_logic.muro", "xor8"},
    {"examples/exact_reals.muro", "hold"},
    {"examples/exact_reals.muro", "piAt"},
    {"examples/ramanujan.muro", "hold"},
    {"examples/ramanujan.muro", "piAt"},
    {"examples/ramanujan.muro", "ramanujanAt"},
    {"examples/real_hybrid.muro", "add"},
    {"examples/real_hybrid.muro", "approxAt"},
    {"examples/real_hybrid.muro", "boundExp"},
    {"examples/real_hybrid.muro", "bracketRootTwo"},
    {"examples/real_hybrid.muro", "compare"},
    {"examples/real_hybrid.muro", "doubleReal"},
    {"examples/real_hybrid.muro", "modOf"},
    {"examples/real_hybrid.muro", "mul"},
    {"examples/real_hybrid.muro", "neg"},
    {"examples/real_hybrid.muro", "ofDyadic"},
    {"examples/real_hybrid.muro", "oneR"},
    {"examples/real_hybrid.muro", "regAdd"},
    {"examples/real_hybrid.muro", "regReal"},
    {"examples/real_hybrid.muro", "rootTwo"},
    {"examples/real_hybrid.muro", "rootTwoPlusOne"},
    {"examples/real_hybrid.muro", "seqOf"},
    {"examples/real_hybrid.muro", "sqrt"},
    {"examples/real_hybrid.muro", "sqrtTwoR"},
    {"examples/real_hybrid.muro", "sub"},
    {"examples/real_hybrid.muro", "twoR"},
    {"examples/real_hybrid.muro", "twoReal"},
    {"examples/real_hybrid.muro", "verifiedSumSample"},
    {"examples/real_hybrid.muro", "zeroR"},
    {"examples/real_proj.muro", "hold"},
    {"examples/real_proj_nx.muro", "hold"},
    {"examples/real_trig.muro", "hold"},
    {"examples/real_trig.muro", "holdCosF32"},
    {"examples/real_trig.muro", "holdSinF32"},
    {"examples/real_trig.muro", "piAt"},
    {"examples/rl_cartpole.muro", "add32"},
    {"examples/rl_cartpole.muro", "add8"},
    {"examples/rl_cartpole.muro", "and32"},
    {"examples/rl_cartpole.muro", "and8"},
    {"examples/rl_cartpole.muro", "batchStep"},
    {"examples/rl_cartpole.muro", "batchStepFromAccs"},
    {"examples/rl_cartpole.muro", "batchStepFromTemp"},
    {"examples/rl_cartpole.muro", "denomExact"},
    {"examples/rl_cartpole.muro", "gfold2"},
    {"examples/rl_cartpole.muro", "gfold2-acc"},
    {"examples/rl_cartpole.muro", "gfold2-row"},
    {"examples/rl_cartpole.muro", "greduce"},
    {"examples/rl_cartpole.muro", "gscan"},
    {"examples/rl_cartpole.muro", "gscan8"},
    {"examples/rl_cartpole.muro", "invDenomMagExact"},
    {"examples/rl_cartpole.muro", "mul32"},
    {"examples/rl_cartpole.muro", "mul8"},
    {"examples/rl_cartpole.muro", "or32"},
    {"examples/rl_cartpole.muro", "or8"},
    {"examples/rl_cartpole.muro", "thetaAccExact"},
    {"examples/rl_cartpole.muro", "xor32"},
    {"examples/rl_cartpole.muro", "xor8"},
    {"examples/rl_cartpole_numeric.muro", "add32"},
    {"examples/rl_cartpole_numeric.muro", "add8"},
    {"examples/rl_cartpole_numeric.muro", "and32"},
    {"examples/rl_cartpole_numeric.muro", "and8"},
    {"examples/rl_cartpole_numeric.muro", "batchStep"},
    {"examples/rl_cartpole_numeric.muro", "batchStepFromAccs"},
    {"examples/rl_cartpole_numeric.muro", "batchStepFromTemp"},
    {"examples/rl_cartpole_numeric.muro", "denomExact"},
    {"examples/rl_cartpole_numeric.muro", "gfold2"},
    {"examples/rl_cartpole_numeric.muro", "gfold2-acc"},
    {"examples/rl_cartpole_numeric.muro", "gfold2-row"},
    {"examples/rl_cartpole_numeric.muro", "greduce"},
    {"examples/rl_cartpole_numeric.muro", "gscan"},
    {"examples/rl_cartpole_numeric.muro", "gscan8"},
    {"examples/rl_cartpole_numeric.muro", "invDenomMagExact"},
    {"examples/rl_cartpole_numeric.muro", "mul32"},
    {"examples/rl_cartpole_numeric.muro", "mul8"},
    {"examples/rl_cartpole_numeric.muro", "or32"},
    {"examples/rl_cartpole_numeric.muro", "or8"},
    {"examples/rl_cartpole_numeric.muro", "sb-ct"},
    {"examples/rl_cartpole_numeric.muro", "sb-diff"},
    {"examples/rl_cartpole_numeric.muro", "sb-fin"},
    {"examples/rl_cartpole_numeric.muro", "sb-mags"},
    {"examples/rl_cartpole_numeric.muro", "sb-ta"},
    {"examples/rl_cartpole_numeric.muro", "sb-temp"},
    {"examples/rl_cartpole_numeric.muro", "scale-box-hi"},
    {"examples/rl_cartpole_numeric.muro", "scale-box-lo"},
    {"examples/rl_cartpole_numeric.muro", "thetaAccExact"},
    {"examples/rl_cartpole_numeric.muro", "xor32"},
    {"examples/rl_cartpole_numeric.muro", "xor8"},
    {"examples/rl_cartpole_policy.muro", "add32"},
    {"examples/rl_cartpole_policy.muro", "add8"},
    {"examples/rl_cartpole_policy.muro", "and32"},
    {"examples/rl_cartpole_policy.muro", "and8"},
    {"examples/rl_cartpole_policy.muro", "batchStep"},
    {"examples/rl_cartpole_policy.muro", "batchStepFromAccs"},
    {"examples/rl_cartpole_policy.muro", "batchStepFromTemp"},
    {"examples/rl_cartpole_policy.muro", "denomExact"},
    {"examples/rl_cartpole_policy.muro", "gfold2"},
    {"examples/rl_cartpole_policy.muro", "gfold2-acc"},
    {"examples/rl_cartpole_policy.muro", "gfold2-row"},
    {"examples/rl_cartpole_policy.muro", "greduce"},
    {"examples/rl_cartpole_policy.muro", "gscan"},
    {"examples/rl_cartpole_policy.muro", "gscan8"},
    {"examples/rl_cartpole_policy.muro", "invDenomMagExact"},
    {"examples/rl_cartpole_policy.muro", "mul32"},
    {"examples/rl_cartpole_policy.muro", "mul8"},
    {"examples/rl_cartpole_policy.muro", "or32"},
    {"examples/rl_cartpole_policy.muro", "or8"},
    {"examples/rl_cartpole_policy.muro", "thetaAccExact"},
    {"examples/rl_cartpole_policy.muro", "xor32"},
    {"examples/rl_cartpole_policy.muro", "xor8"},
    {"examples/rl_cartpole_reals.muro", "add32"},
    {"examples/rl_cartpole_reals.muro", "add8"},
    {"examples/rl_cartpole_reals.muro", "and32"},
    {"examples/rl_cartpole_reals.muro", "and8"},
    {"examples/rl_cartpole_reals.muro", "batchStep"},
    {"examples/rl_cartpole_reals.muro", "batchStepDelta"},
    {"examples/rl_cartpole_reals.muro", "batchStepFromAccs"},
    {"examples/rl_cartpole_reals.muro", "batchStepFromTemp"},
    {"examples/rl_cartpole_reals.muro", "denomExact"},
    {"examples/rl_cartpole_reals.muro", "errStepPole"},
    {"examples/rl_cartpole_reals.muro", "gfold2"},
    {"examples/rl_cartpole_reals.muro", "gfold2-acc"},
    {"examples/rl_cartpole_reals.muro", "gfold2-row"},
    {"examples/rl_cartpole_reals.muro", "greduce"},
    {"examples/rl_cartpole_reals.muro", "gscan"},
    {"examples/rl_cartpole_reals.muro", "gscan8"},
    {"examples/rl_cartpole_reals.muro", "holdF32"},
    {"examples/rl_cartpole_reals.muro", "invDExactQR"},
    {"examples/rl_cartpole_reals.muro", "invDenomMagExact"},
    {"examples/rl_cartpole_reals.muro", "mul32"},
    {"examples/rl_cartpole_reals.muro", "mul8"},
    {"examples/rl_cartpole_reals.muro", "or32"},
    {"examples/rl_cartpole_reals.muro", "or8"},
    {"examples/rl_cartpole_reals.muro", "policyF32"},
    {"examples/rl_cartpole_reals.muro", "realStepFromTrig"},
    {"examples/rl_cartpole_reals.muro", "thetaAccExact"},
    {"examples/rl_cartpole_reals.muro", "xor32"},
    {"examples/rl_cartpole_reals.muro", "xor8"},
    {"examples/rl_cartpole_synth_policy.muro", "add32"},
    {"examples/rl_cartpole_synth_policy.muro", "add8"},
    {"examples/rl_cartpole_synth_policy.muro", "and32"},
    {"examples/rl_cartpole_synth_policy.muro", "and8"},
    {"examples/rl_cartpole_synth_policy.muro", "batchStep"},
    {"examples/rl_cartpole_synth_policy.muro", "batchStepFromAccs"},
    {"examples/rl_cartpole_synth_policy.muro", "batchStepFromTemp"},
    {"examples/rl_cartpole_synth_policy.muro", "denomExact"},
    {"examples/rl_cartpole_synth_policy.muro", "gfold2"},
    {"examples/rl_cartpole_synth_policy.muro", "gfold2-acc"},
    {"examples/rl_cartpole_synth_policy.muro", "gfold2-row"},
    {"examples/rl_cartpole_synth_policy.muro", "greduce"},
    {"examples/rl_cartpole_synth_policy.muro", "gscan"},
    {"examples/rl_cartpole_synth_policy.muro", "gscan8"},
    {"examples/rl_cartpole_synth_policy.muro", "invDenomMagExact"},
    {"examples/rl_cartpole_synth_policy.muro", "mul32"},
    {"examples/rl_cartpole_synth_policy.muro", "mul8"},
    {"examples/rl_cartpole_synth_policy.muro", "or32"},
    {"examples/rl_cartpole_synth_policy.muro", "or8"},
    {"examples/rl_cartpole_synth_policy.muro", "policy"},
    {"examples/rl_cartpole_synth_policy.muro", "sb-ct"},
    {"examples/rl_cartpole_synth_policy.muro", "sb-diff"},
    {"examples/rl_cartpole_synth_policy.muro", "sb-fin"},
    {"examples/rl_cartpole_synth_policy.muro", "sb-mags"},
    {"examples/rl_cartpole_synth_policy.muro", "sb-ta"},
    {"examples/rl_cartpole_synth_policy.muro", "sb-temp"},
    {"examples/rl_cartpole_synth_policy.muro", "scale-box-hi"},
    {"examples/rl_cartpole_synth_policy.muro", "scale-box-lo"},
    {"examples/rl_cartpole_synth_policy.muro", "thetaAccExact"},
    {"examples/rl_cartpole_synth_policy.muro", "xor32"},
    {"examples/rl_cartpole_synth_policy.muro", "xor8"},
    {"examples/rl_grid.muro", "add32"},
    {"examples/rl_grid.muro", "add8"},
    {"examples/rl_grid.muro", "and32"},
    {"examples/rl_grid.muro", "and8"},
    {"examples/rl_grid.muro", "gfold2"},
    {"examples/rl_grid.muro", "gfold2-acc"},
    {"examples/rl_grid.muro", "gfold2-row"},
    {"examples/rl_grid.muro", "greduce"},
    {"examples/rl_grid.muro", "gscan"},
    {"examples/rl_grid.muro", "gscan8"},
    {"examples/rl_grid.muro", "mul32"},
    {"examples/rl_grid.muro", "mul8"},
    {"examples/rl_grid.muro", "or32"},
    {"examples/rl_grid.muro", "or8"},
    {"examples/rl_grid.muro", "xor32"},
    {"examples/rl_grid.muro", "xor8"},
    {"examples/rl_grid_policy.muro", "add32"},
    {"examples/rl_grid_policy.muro", "add8"},
    {"examples/rl_grid_policy.muro", "and32"},
    {"examples/rl_grid_policy.muro", "and8"},
    {"examples/rl_grid_policy.muro", "gfold2"},
    {"examples/rl_grid_policy.muro", "gfold2-acc"},
    {"examples/rl_grid_policy.muro", "gfold2-row"},
    {"examples/rl_grid_policy.muro", "ggatherf"},
    {"examples/rl_grid_policy.muro", "greduce"},
    {"examples/rl_grid_policy.muro", "gscan"},
    {"examples/rl_grid_policy.muro", "gscan8"},
    {"examples/rl_grid_policy.muro", "mul32"},
    {"examples/rl_grid_policy.muro", "mul8"},
    {"examples/rl_grid_policy.muro", "or32"},
    {"examples/rl_grid_policy.muro", "or8"},
    {"examples/rl_grid_policy.muro", "xor32"},
    {"examples/rl_grid_policy.muro", "xor8"},
    {"examples/rl_halfcheetah.muro", "addBodyBias"},
    {"examples/rl_halfcheetah.muro", "addBodyMass"},
    {"examples/rl_halfcheetah.muro", "addCapsule"},
    {"examples/rl_halfcheetah.muro", "addCapsuleEndpoint"},
    {"examples/rl_halfcheetah.muro", "addLimitRow"},
    {"examples/rl_halfcheetah.muro", "collectContacts"},
    {"examples/rl_halfcheetah.muro", "collectLimits"},
    {"examples/rl_halfcheetah.muro", "computeBias"},
    {"examples/rl_halfcheetah.muro", "computeDFromImp"},
    {"examples/rl_halfcheetah.muro", "computeFK"},
    {"examples/rl_halfcheetah.muro", "computeMassMatrix"},
    {"examples/rl_halfcheetah.muro", "computeSmoothForce"},
    {"examples/rl_halfcheetah.muro", "cosSmallFromPowers"},
    {"examples/rl_halfcheetah.muro", "ctrlCostVec6"},
    {"examples/rl_halfcheetah.muro", "divS"},
    {"examples/rl_halfcheetah.muro", "finishStep"},
    {"examples/rl_halfcheetah.muro", "fkRootPose"},
    {"examples/rl_halfcheetah.muro", "fkStepBody"},
    {"examples/rl_halfcheetah.muro", "forwardRewardFromX"},
    {"examples/rl_halfcheetah.muro", "initBiasStep"},
    {"examples/rl_halfcheetah.muro", "ldltDiag"},
    {"examples/rl_halfcheetah.muro", "ldltSolve9"},
    {"examples/rl_halfcheetah.muro", "sinCosNonneg"},
    {"examples/rl_halfcheetah.muro", "sinCosQ40"},
    {"examples/rl_halfcheetah.muro", "sinCosSmall"},
    {"examples/rl_halfcheetah.muro", "sinCosSmallAux"},
    {"examples/rl_halfcheetah.muro", "sinCosSmallWithX2"},
    {"examples/rl_halfcheetah.muro", "sinSmallFromPowers"},
    {"examples/rl_halfcheetah.muro", "stepBodyBias"},
    {"examples/rl_halfcheetah.muro", "stepCont"},
    {"examples/rl_halfcheetah.muro", "stepDiscrete"},
    {"examples/rl_halfcheetah.muro", "substepHC"},
    {"examples/rl_halfcheetah_gpu.muro", "add32"},
    {"examples/rl_halfcheetah_gpu.muro", "add8"},
    {"examples/rl_halfcheetah_gpu.muro", "and32"},
    {"examples/rl_halfcheetah_gpu.muro", "and8"},
    {"examples/rl_halfcheetah_gpu.muro", "computeMassMatrixW"},
    {"examples/rl_halfcheetah_gpu.muro", "evalGradHessW"},
    {"examples/rl_halfcheetah_gpu.muro", "gfold2"},
    {"examples/rl_halfcheetah_gpu.muro", "gfold2-acc"},
    {"examples/rl_halfcheetah_gpu.muro", "gfold2-row"},
    {"examples/rl_halfcheetah_gpu.muro", "greduce"},
    {"examples/rl_halfcheetah_gpu.muro", "gscan"},
    {"examples/rl_halfcheetah_gpu.muro", "gscan8"},
    {"examples/rl_halfcheetah_gpu.muro", "lineSearchW"},
    {"examples/rl_halfcheetah_gpu.muro", "lineSearchWithMDiffW"},
    {"examples/rl_halfcheetah_gpu.muro", "mul32"},
    {"examples/rl_halfcheetah_gpu.muro", "mul8"},
    {"examples/rl_halfcheetah_gpu.muro", "or32"},
    {"examples/rl_halfcheetah_gpu.muro", "or8"},
    {"examples/rl_halfcheetah_gpu.muro", "stepContW"},
    {"examples/rl_halfcheetah_gpu.muro", "stepDiscreteCodeW"},
    {"examples/rl_halfcheetah_gpu.muro", "stepDiscreteW"},
    {"examples/rl_halfcheetah_gpu.muro", "substepHCW"},
    {"examples/rl_halfcheetah_gpu.muro", "xor32"},
    {"examples/rl_halfcheetah_gpu.muro", "xor8"},
    {"examples/rl_halfcheetah_synth_policy.muro", "add32"},
    {"examples/rl_halfcheetah_synth_policy.muro", "add8"},
    {"examples/rl_halfcheetah_synth_policy.muro", "and32"},
    {"examples/rl_halfcheetah_synth_policy.muro", "and8"},
    {"examples/rl_halfcheetah_synth_policy.muro", "computeMassMatrixW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "evalGradHessW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "gfold2"},
    {"examples/rl_halfcheetah_synth_policy.muro", "gfold2-acc"},
    {"examples/rl_halfcheetah_synth_policy.muro", "gfold2-row"},
    {"examples/rl_halfcheetah_synth_policy.muro", "greduce"},
    {"examples/rl_halfcheetah_synth_policy.muro", "gscan"},
    {"examples/rl_halfcheetah_synth_policy.muro", "gscan8"},
    {"examples/rl_halfcheetah_synth_policy.muro", "lineSearchW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "lineSearchWithMDiffW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "mul32"},
    {"examples/rl_halfcheetah_synth_policy.muro", "mul8"},
    {"examples/rl_halfcheetah_synth_policy.muro", "or32"},
    {"examples/rl_halfcheetah_synth_policy.muro", "or8"},
    {"examples/rl_halfcheetah_synth_policy.muro", "phiDerivsDirectW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "stepContW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "stepDiscreteCodeW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "stepDiscreteW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "substepHCW"},
    {"examples/rl_halfcheetah_synth_policy.muro", "xor32"},
    {"examples/rl_halfcheetah_synth_policy.muro", "xor8"},
    {"examples/rl_halfcheetah_wide.muro", "computeMassMatrixW"},
    {"examples/rl_halfcheetah_wide.muro", "evalGradHessW"},
    {"examples/rl_halfcheetah_wide.muro", "lineSearchW"},
    {"examples/rl_halfcheetah_wide.muro", "lineSearchWithMDiffW"},
    {"examples/rl_halfcheetah_wide.muro", "phiDerivsDirectW"},
    {"examples/rl_halfcheetah_wide.muro", "stepContW"},
    {"examples/rl_halfcheetah_wide.muro", "stepDiscreteCodeW"},
    {"examples/rl_halfcheetah_wide.muro", "stepDiscreteW"},
    {"examples/rl_halfcheetah_wide.muro", "substepHCW"},
    {"examples/rl_hopper.muro", "forwardAcc"},
    {"examples/rl_hopper.muro", "stepCont"},
    {"examples/rl_hopper.muro", "stepDiscrete"},
    {"examples/rl_hopper.muro", "substepHopper"},
    {"examples/rl_hopper_numeric.muro", "step"},
    {"examples/rl_hopper_numeric.muro", "stepCont"},
    {"examples/rl_hopper_numeric.muro", "stepDiscrete"},
    {"examples/rl_hopper_numeric.muro", "stepWithProg"},
    {"examples/rl_hopper_numeric.muro", "substepHopper"},
    {"examples/rl_hopper_synth_policy.muro", "closedLoopStep"},
    {"examples/rl_hopper_synth_policy.muro", "closedLoopSummary"},
    {"examples/rl_hopper_synth_policy.muro", "step"},
    {"examples/rl_hopper_synth_policy.muro", "stepCont"},
    {"examples/rl_hopper_synth_policy.muro", "stepDiscrete"},
    {"examples/rl_hopper_synth_policy.muro", "stepWithProg"},
    {"examples/rl_hopper_synth_policy.muro", "substepHopper"},
    {"examples/rl_inverted_pendulum.muro", "add32"},
    {"examples/rl_inverted_pendulum.muro", "add8"},
    {"examples/rl_inverted_pendulum.muro", "and32"},
    {"examples/rl_inverted_pendulum.muro", "and8"},
    {"examples/rl_inverted_pendulum.muro", "batchClosedLoopStep"},
    {"examples/rl_inverted_pendulum.muro", "batchFinalizeStep"},
    {"examples/rl_inverted_pendulum.muro", "batchPolBit0"},
    {"examples/rl_inverted_pendulum.muro", "batchPolicy"},
    {"examples/rl_inverted_pendulum.muro", "batchStep"},
    {"examples/rl_inverted_pendulum.muro", "batchStepForce"},
    {"examples/rl_inverted_pendulum.muro", "batchSubstepForce"},
    {"examples/rl_inverted_pendulum.muro", "batchSubstepFromDvels"},
    {"examples/rl_inverted_pendulum.muro", "batchSubstepFromRhs"},
    {"examples/rl_inverted_pendulum.muro", "denomExact"},
    {"examples/rl_inverted_pendulum.muro", "gfold2"},
    {"examples/rl_inverted_pendulum.muro", "gfold2-acc"},
    {"examples/rl_inverted_pendulum.muro", "gfold2-row"},
    {"examples/rl_inverted_pendulum.muro", "ggatherf"},
    {"examples/rl_inverted_pendulum.muro", "greduce"},
    {"examples/rl_inverted_pendulum.muro", "gscan"},
    {"examples/rl_inverted_pendulum.muro", "gscan8"},
    {"examples/rl_inverted_pendulum.muro", "invRatioExact"},
    {"examples/rl_inverted_pendulum.muro", "mul32"},
    {"examples/rl_inverted_pendulum.muro", "mul8"},
    {"examples/rl_inverted_pendulum.muro", "or32"},
    {"examples/rl_inverted_pendulum.muro", "or8"},
    {"examples/rl_inverted_pendulum.muro", "rthExact"},
    {"examples/rl_inverted_pendulum.muro", "substepWithForceExact"},
    {"examples/rl_inverted_pendulum.muro", "thAccExact"},
    {"examples/rl_inverted_pendulum.muro", "twoSubstepsExact"},
    {"examples/rl_inverted_pendulum.muro", "vecSync"},
    {"examples/rl_inverted_pendulum.muro", "xAccExact"},
    {"examples/rl_inverted_pendulum.muro", "xor32"},
    {"examples/rl_inverted_pendulum.muro", "xor8"},
    {"examples/rl_inverted_pendulum_policy.muro", "add32"},
    {"examples/rl_inverted_pendulum_policy.muro", "add8"},
    {"examples/rl_inverted_pendulum_policy.muro", "and32"},
    {"examples/rl_inverted_pendulum_policy.muro", "and8"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchClosedLoopStep"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchFinalizeStep"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchHealthyRewards"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchPolicy"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchStep"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchStepForce"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchSubstepForce"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchSubstepFromDvels"},
    {"examples/rl_inverted_pendulum_policy.muro", "batchSubstepFromRhs"},
    {"examples/rl_inverted_pendulum_policy.muro", "denomExact"},
    {"examples/rl_inverted_pendulum_policy.muro", "gfold2"},
    {"examples/rl_inverted_pendulum_policy.muro", "gfold2-acc"},
    {"examples/rl_inverted_pendulum_policy.muro", "gfold2-row"},
    {"examples/rl_inverted_pendulum_policy.muro", "ggatherf"},
    {"examples/rl_inverted_pendulum_policy.muro", "greduce"},
    {"examples/rl_inverted_pendulum_policy.muro", "gscan"},
    {"examples/rl_inverted_pendulum_policy.muro", "gscan8"},
    {"examples/rl_inverted_pendulum_policy.muro", "invRatioExact"},
    {"examples/rl_inverted_pendulum_policy.muro", "mul32"},
    {"examples/rl_inverted_pendulum_policy.muro", "mul8"},
    {"examples/rl_inverted_pendulum_policy.muro", "or32"},
    {"examples/rl_inverted_pendulum_policy.muro", "or8"},
    {"examples/rl_inverted_pendulum_policy.muro", "rolloutU32_1000"},
    {"examples/rl_inverted_pendulum_policy.muro", "rolloutU32_999"},
    {"examples/rl_inverted_pendulum_policy.muro", "rthExact"},
    {"examples/rl_inverted_pendulum_policy.muro", "stepKinPolicy"},
    {"examples/rl_inverted_pendulum_policy.muro", "substepWithForceExact"},
    {"examples/rl_inverted_pendulum_policy.muro", "thAccExact"},
    {"examples/rl_inverted_pendulum_policy.muro", "twoSubstepsExact"},
    {"examples/rl_inverted_pendulum_policy.muro", "xAccExact"},
    {"examples/rl_inverted_pendulum_policy.muro", "xor32"},
    {"examples/rl_inverted_pendulum_policy.muro", "xor8"},
    {"examples/rl_inverted_pendulum_reals.muro", "add32"},
    {"examples/rl_inverted_pendulum_reals.muro", "add8"},
    {"examples/rl_inverted_pendulum_reals.muro", "and32"},
    {"examples/rl_inverted_pendulum_reals.muro", "and8"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchClosedLoopStep"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchF32ThM2Thd"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchFinalizeStep"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchPolicy"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchRewards"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchStep"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchStepForce"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchSubstepForce"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchSubstepFromDvels"},
    {"examples/rl_inverted_pendulum_reals.muro", "batchSubstepFromRhs"},
    {"examples/rl_inverted_pendulum_reals.muro", "denomExact"},
    {"examples/rl_inverted_pendulum_reals.muro", "errStepIP"},
    {"examples/rl_inverted_pendulum_reals.muro", "errSubstepIP"},
    {"examples/rl_inverted_pendulum_reals.muro", "f32Bit0"},
    {"examples/rl_inverted_pendulum_reals.muro", "f32Bit1a"},
    {"examples/rl_inverted_pendulum_reals.muro", "f32Bit1b"},
    {"examples/rl_inverted_pendulum_reals.muro", "f32Bit2"},
    {"examples/rl_inverted_pendulum_reals.muro", "f32EightThPThd"},
    {"examples/rl_inverted_pendulum_reals.muro", "f32ThM2Thd"},
    {"examples/rl_inverted_pendulum_reals.muro", "f32XdM2Thd"},
    {"examples/rl_inverted_pendulum_reals.muro", "gfold2"},
    {"examples/rl_inverted_pendulum_reals.muro", "gfold2-acc"},
    {"examples/rl_inverted_pendulum_reals.muro", "gfold2-row"},
    {"examples/rl_inverted_pendulum_reals.muro", "greduce"},
    {"examples/rl_inverted_pendulum_reals.muro", "gscan"},
    {"examples/rl_inverted_pendulum_reals.muro", "gscan8"},
    {"examples/rl_inverted_pendulum_reals.muro", "holdF32"},
    {"examples/rl_inverted_pendulum_reals.muro", "invRatioExact"},
    {"examples/rl_inverted_pendulum_reals.muro", "invRatioExactQR"},
    {"examples/rl_inverted_pendulum_reals.muro", "mul32"},
    {"examples/rl_inverted_pendulum_reals.muro", "mul8"},
    {"examples/rl_inverted_pendulum_reals.muro", "or32"},
    {"examples/rl_inverted_pendulum_reals.muro", "or8"},
    {"examples/rl_inverted_pendulum_reals.muro", "policyF32"},
    {"examples/rl_inverted_pendulum_reals.muro", "realStepFromTrig"},
    {"examples/rl_inverted_pendulum_reals.muro", "realSubstepFromTrig"},
    {"examples/rl_inverted_pendulum_reals.muro", "rolloutU32_1000"},
    {"examples/rl_inverted_pendulum_reals.muro", "rolloutU32_999"},
    {"examples/rl_inverted_pendulum_reals.muro", "rthExact"},
    {"examples/rl_inverted_pendulum_reals.muro", "rx16Real"},
    {"examples/rl_inverted_pendulum_reals.muro", "stepKinPolicy"},
    {"examples/rl_inverted_pendulum_reals.muro", "substepNxQ"},
    {"examples/rl_inverted_pendulum_reals.muro", "substepWithForceExact"},
    {"examples/rl_inverted_pendulum_reals.muro", "thAccExact"},
    {"examples/rl_inverted_pendulum_reals.muro", "thAccNumReal"},
    {"examples/rl_inverted_pendulum_reals.muro", "thAccReal"},
    {"examples/rl_inverted_pendulum_reals.muro", "twoSubstepsExact"},
    {"examples/rl_inverted_pendulum_reals.muro", "xAccExact"},
    {"examples/rl_inverted_pendulum_reals.muro", "xAccNumReal"},
    {"examples/rl_inverted_pendulum_reals.muro", "xAccReal"},
    {"examples/rl_inverted_pendulum_reals.muro", "xor32"},
    {"examples/rl_inverted_pendulum_reals.muro", "xor8"},
    {"examples/rl_swimmer.muro", "add32"},
    {"examples/rl_swimmer.muro", "add8"},
    {"examples/rl_swimmer.muro", "and32"},
    {"examples/rl_swimmer.muro", "and8"},
    {"examples/rl_swimmer.muro", "batchStep"},
    {"examples/rl_swimmer.muro", "batchStepFromDrives"},
    {"examples/rl_swimmer.muro", "batchStepReward"},
    {"examples/rl_swimmer.muro", "batchVxFromParts"},
    {"examples/rl_swimmer.muro", "gfold2"},
    {"examples/rl_swimmer.muro", "gfold2-acc"},
    {"examples/rl_swimmer.muro", "gfold2-row"},
    {"examples/rl_swimmer.muro", "greduce"},
    {"examples/rl_swimmer.muro", "gscan"},
    {"examples/rl_swimmer.muro", "gscan8"},
    {"examples/rl_swimmer.muro", "mul32"},
    {"examples/rl_swimmer.muro", "mul8"},
    {"examples/rl_swimmer.muro", "or32"},
    {"examples/rl_swimmer.muro", "or8"},
    {"examples/rl_swimmer.muro", "stepExact"},
    {"examples/rl_swimmer.muro", "stepRewardExact"},
    {"examples/rl_swimmer.muro", "stepVxExact"},
    {"examples/rl_swimmer.muro", "stepVyExact"},
    {"examples/rl_swimmer.muro", "xor32"},
    {"examples/rl_swimmer.muro", "xor8"},
    {"examples/rl_swimmer_numeric.muro", "add32"},
    {"examples/rl_swimmer_numeric.muro", "add8"},
    {"examples/rl_swimmer_numeric.muro", "and32"},
    {"examples/rl_swimmer_numeric.muro", "and8"},
    {"examples/rl_swimmer_numeric.muro", "batchStep"},
    {"examples/rl_swimmer_numeric.muro", "batchStepFromDrives"},
    {"examples/rl_swimmer_numeric.muro", "batchStepReward"},
    {"examples/rl_swimmer_numeric.muro", "batchVxFromParts"},
    {"examples/rl_swimmer_numeric.muro", "gfold2"},
    {"examples/rl_swimmer_numeric.muro", "gfold2-acc"},
    {"examples/rl_swimmer_numeric.muro", "gfold2-row"},
    {"examples/rl_swimmer_numeric.muro", "greduce"},
    {"examples/rl_swimmer_numeric.muro", "gscan"},
    {"examples/rl_swimmer_numeric.muro", "gscan8"},
    {"examples/rl_swimmer_numeric.muro", "iv-cos"},
    {"examples/rl_swimmer_numeric.muro", "iv-cos-s"},
    {"examples/rl_swimmer_numeric.muro", "iv-joint-drive"},
    {"examples/rl_swimmer_numeric.muro", "iv-joint-drive-s"},
    {"examples/rl_swimmer_numeric.muro", "iv-mul"},
    {"examples/rl_swimmer_numeric.muro", "iv-mul-s"},
    {"examples/rl_swimmer_numeric.muro", "iv-next-dq"},
    {"examples/rl_swimmer_numeric.muro", "iv-next-dq-s"},
    {"examples/rl_swimmer_numeric.muro", "iv-next-q"},
    {"examples/rl_swimmer_numeric.muro", "iv-next-q-s"},
    {"examples/rl_swimmer_numeric.muro", "iv-sin"},
    {"examples/rl_swimmer_numeric.muro", "iv-sin-s"},
    {"examples/rl_swimmer_numeric.muro", "mul-biased"},
    {"examples/rl_swimmer_numeric.muro", "mul32"},
    {"examples/rl_swimmer_numeric.muro", "mul8"},
    {"examples/rl_swimmer_numeric.muro", "or32"},
    {"examples/rl_swimmer_numeric.muro", "or8"},
    {"examples/rl_swimmer_numeric.muro", "step"},
    {"examples/rl_swimmer_numeric.muro", "stepExact"},
    {"examples/rl_swimmer_numeric.muro", "stepRewardExact"},
    {"examples/rl_swimmer_numeric.muro", "stepVxExact"},
    {"examples/rl_swimmer_numeric.muro", "stepVyExact"},
    {"examples/rl_swimmer_numeric.muro", "sw-reward-clamped"},
    {"examples/rl_swimmer_numeric.muro", "sw-reward-clamped-raw"},
    {"examples/rl_swimmer_numeric.muro", "sw-reward-hi-clamped"},
    {"examples/rl_swimmer_numeric.muro", "sw-step-clamped"},
    {"examples/rl_swimmer_numeric.muro", "sw-step-clamped-raw"},
    {"examples/rl_swimmer_numeric.muro", "vecSync"},
    {"examples/rl_swimmer_numeric.muro", "xor32"},
    {"examples/rl_swimmer_numeric.muro", "xor8"},
    {"examples/rl_swimmer_synth_policy.muro", "add32"},
    {"examples/rl_swimmer_synth_policy.muro", "add8"},
    {"examples/rl_swimmer_synth_policy.muro", "and32"},
    {"examples/rl_swimmer_synth_policy.muro", "and8"},
    {"examples/rl_swimmer_synth_policy.muro", "batchStep"},
    {"examples/rl_swimmer_synth_policy.muro", "batchStepFromDrives"},
    {"examples/rl_swimmer_synth_policy.muro", "batchStepReward"},
    {"examples/rl_swimmer_synth_policy.muro", "batchVxFromParts"},
    {"examples/rl_swimmer_synth_policy.muro", "eval-lin"},
    {"examples/rl_swimmer_synth_policy.muro", "gfold2"},
    {"examples/rl_swimmer_synth_policy.muro", "gfold2-acc"},
    {"examples/rl_swimmer_synth_policy.muro", "gfold2-row"},
    {"examples/rl_swimmer_synth_policy.muro", "ggatherf"},
    {"examples/rl_swimmer_synth_policy.muro", "greduce"},
    {"examples/rl_swimmer_synth_policy.muro", "gscan"},
    {"examples/rl_swimmer_synth_policy.muro", "gscan8"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-cos"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-cos-s"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-joint-drive"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-joint-drive-s"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-mul"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-mul-s"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-next-dq"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-next-dq-s"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-next-q"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-next-q-s"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-sin"},
    {"examples/rl_swimmer_synth_policy.muro", "iv-sin-s"},
    {"examples/rl_swimmer_synth_policy.muro", "mul-biased"},
    {"examples/rl_swimmer_synth_policy.muro", "mul32"},
    {"examples/rl_swimmer_synth_policy.muro", "mul8"},
    {"examples/rl_swimmer_synth_policy.muro", "nextQExact"},
    {"examples/rl_swimmer_synth_policy.muro", "or32"},
    {"examples/rl_swimmer_synth_policy.muro", "or8"},
    {"examples/rl_swimmer_synth_policy.muro", "step"},
    {"examples/rl_swimmer_synth_policy.muro", "stepExact"},
    {"examples/rl_swimmer_synth_policy.muro", "stepRewardExact"},
    {"examples/rl_swimmer_synth_policy.muro", "stepVxExact"},
    {"examples/rl_swimmer_synth_policy.muro", "sw-reward-clamped"},
    {"examples/rl_swimmer_synth_policy.muro", "sw-reward-clamped-raw"},
    {"examples/rl_swimmer_synth_policy.muro", "sw-reward-hi-clamped"},
    {"examples/rl_swimmer_synth_policy.muro", "sw-step-clamped"},
    {"examples/rl_swimmer_synth_policy.muro", "sw-step-clamped-raw"},
    {"examples/rl_swimmer_synth_policy.muro", "xor32"},
    {"examples/rl_swimmer_synth_policy.muro", "xor8"},
    {"examples/vec.muro", "lookup"},
    {"lib/muro/std/clifford.muro", "mvMul"},
    {"lib/muro/std/gpu.muro", "add32"},
    {"lib/muro/std/gpu.muro", "add8"},
    {"lib/muro/std/gpu.muro", "and32"},
    {"lib/muro/std/gpu.muro", "and8"},
    {"lib/muro/std/gpu.muro", "gfold2"},
    {"lib/muro/std/gpu.muro", "gfold2-acc"},
    {"lib/muro/std/gpu.muro", "gfold2-row"},
    {"lib/muro/std/gpu.muro", "greduce"},
    {"lib/muro/std/gpu.muro", "gscan"},
    {"lib/muro/std/gpu.muro", "gscan8"},
    {"lib/muro/std/gpu.muro", "mul32"},
    {"lib/muro/std/gpu.muro", "mul8"},
    {"lib/muro/std/gpu.muro", "or32"},
    {"lib/muro/std/gpu.muro", "or8"},
    {"lib/muro/std/gpu.muro", "xor32"},
    {"lib/muro/std/gpu.muro", "xor8"},
    {"lib/muro/std/kernel.muro", "add32"},
    {"lib/muro/std/kernel.muro", "add8"},
    {"lib/muro/std/kernel.muro", "and32"},
    {"lib/muro/std/kernel.muro", "and8"},
    {"lib/muro/std/kernel.muro", "gfold2"},
    {"lib/muro/std/kernel.muro", "gfold2-acc"},
    {"lib/muro/std/kernel.muro", "gfold2-row"},
    {"lib/muro/std/kernel.muro", "greduce"},
    {"lib/muro/std/kernel.muro", "gscan"},
    {"lib/muro/std/kernel.muro", "gscan8"},
    {"lib/muro/std/kernel.muro", "kreduce"},
    {"lib/muro/std/kernel.muro", "kreduce-aligned"},
    {"lib/muro/std/kernel.muro", "kscan"},
    {"lib/muro/std/kernel.muro", "kscan8"},
    {"lib/muro/std/kernel.muro", "mul32"},
    {"lib/muro/std/kernel.muro", "mul8"},
    {"lib/muro/std/kernel.muro", "or32"},
    {"lib/muro/std/kernel.muro", "or8"},
    {"lib/muro/std/kernel.muro", "xor32"},
    {"lib/muro/std/kernel.muro", "xor8"},
    {"lib/muro/std/real-class.muro", "add"},
    {"lib/muro/std/real-class.muro", "approxAt"},
    {"lib/muro/std/real-class.muro", "boundExp"},
    {"lib/muro/std/real-class.muro", "compare"},
    {"lib/muro/std/real-class.muro", "doubleReal"},
    {"lib/muro/std/real-class.muro", "modOf"},
    {"lib/muro/std/real-class.muro", "mul"},
    {"lib/muro/std/real-class.muro", "neg"},
    {"lib/muro/std/real-class.muro", "ofDyadic"},
    {"lib/muro/std/real-class.muro", "oneR"},
    {"lib/muro/std/real-class.muro", "regAdd"},
    {"lib/muro/std/real-class.muro", "regReal"},
    {"lib/muro/std/real-class.muro", "seqOf"},
    {"lib/muro/std/real-class.muro", "sqrt"},
    {"lib/muro/std/real-class.muro", "sqrtTwoR"},
    {"lib/muro/std/real-class.muro", "sub"},
    {"lib/muro/std/real-class.muro", "twoR"},
    {"lib/muro/std/real-class.muro", "zeroR"},
    {"lib/muro/std/real-comp.muro", "add"},
    {"lib/muro/std/real-comp.muro", "approxAt"},
    {"lib/muro/std/real-comp.muro", "boundExp"},
    {"lib/muro/std/real-comp.muro", "compare"},
    {"lib/muro/std/real-comp.muro", "doubleReal"},
    {"lib/muro/std/real-comp.muro", "modOf"},
    {"lib/muro/std/real-comp.muro", "mul"},
    {"lib/muro/std/real-comp.muro", "neg"},
    {"lib/muro/std/real-comp.muro", "ofDyadic"},
    {"lib/muro/std/real-comp.muro", "oneR"},
    {"lib/muro/std/real-comp.muro", "regAdd"},
    {"lib/muro/std/real-comp.muro", "regReal"},
    {"lib/muro/std/real-comp.muro", "seqOf"},
    {"lib/muro/std/real-comp.muro", "sqrt"},
    {"lib/muro/std/real-comp.muro", "sqrtTwoR"},
    {"lib/muro/std/real-comp.muro", "sub"},
    {"lib/muro/std/real-comp.muro", "twoR"},
    {"lib/muro/std/real-comp.muro", "zeroR"},
    {"test/fixtures/f32_greduce.muro", "add32"},
    {"test/fixtures/f32_greduce.muro", "add8"},
    {"test/fixtures/f32_greduce.muro", "and32"},
    {"test/fixtures/f32_greduce.muro", "and8"},
    {"test/fixtures/f32_greduce.muro", "gfold2"},
    {"test/fixtures/f32_greduce.muro", "gfold2-acc"},
    {"test/fixtures/f32_greduce.muro", "gfold2-row"},
    {"test/fixtures/f32_greduce.muro", "greduce"},
    {"test/fixtures/f32_greduce.muro", "gscan"},
    {"test/fixtures/f32_greduce.muro", "gscan8"},
    {"test/fixtures/f32_greduce.muro", "mul32"},
    {"test/fixtures/f32_greduce.muro", "mul8"},
    {"test/fixtures/f32_greduce.muro", "or32"},
    {"test/fixtures/f32_greduce.muro", "or8"},
    {"test/fixtures/f32_greduce.muro", "sumf"},
    {"test/fixtures/f32_greduce.muro", "xor32"},
    {"test/fixtures/f32_greduce.muro", "xor8"},
    {"test/fixtures/verilog/gpu_fold.muro", "add32"},
    {"test/fixtures/verilog/gpu_fold.muro", "add8"},
    {"test/fixtures/verilog/gpu_fold.muro", "and32"},
    {"test/fixtures/verilog/gpu_fold.muro", "and8"},
    {"test/fixtures/verilog/gpu_fold.muro", "gfold2"},
    {"test/fixtures/verilog/gpu_fold.muro", "gfold2-acc"},
    {"test/fixtures/verilog/gpu_fold.muro", "gfold2-row"},
    {"test/fixtures/verilog/gpu_fold.muro", "greduce"},
    {"test/fixtures/verilog/gpu_fold.muro", "gscan"},
    {"test/fixtures/verilog/gpu_fold.muro", "gscan8"},
    {"test/fixtures/verilog/gpu_fold.muro", "mul32"},
    {"test/fixtures/verilog/gpu_fold.muro", "mul8"},
    {"test/fixtures/verilog/gpu_fold.muro", "or32"},
    {"test/fixtures/verilog/gpu_fold.muro", "or8"},
    {"test/fixtures/verilog/gpu_fold.muro", "xor32"},
    {"test/fixtures/verilog/gpu_fold.muro", "xor8"}
  ]

  def default_shards, do: @default_shards
  def slow_chunks_per_book, do: @slow_chunks_per_book
  def min_shard_runs, do: @min_shard_runs
  def min_shard_agreed, do: @min_shard_agreed
  def split_halfcheetah_books, do: @split_halfcheetah_books
  def split_halfcheetah_paths, do: Enum.map(@split_halfcheetah_books, &elem(&1, 0))
  def heavy_halfcheetah_runs, do: @heavy_halfcheetah_runs
  def slow_ref_timeout_runs, do: @slow_ref_timeout_runs
  def not_books, do: @not_books
  def no_runs, do: @no_runs
  def untied, do: @untied

  def corpus do
    @corpus
    |> Enum.flat_map(&Path.wildcard/1)
    |> Enum.sort()
  end

  # Deterministic greedy longest-first (LPT) sharding across `@default_shards`
  # by import-tree byte size so large RL books land in separate concurrent
  # ExUnit modules and every shard finishes well inside its timeout.
  def default_shard_paths(shard_idx)
      when is_integer(shard_idx) and shard_idx >= 0 and shard_idx < @default_shards do
    buckets =
      for i <- 0..(@default_shards - 1), into: %{}, do: {i, {0, []}}

    assigned =
      corpus()
      |> Enum.map(fn path -> {import_tree_bytes(path, MapSet.new()), path} end)
      |> Enum.sort_by(fn {bytes, path} -> {-bytes, path} end)
      |> Enum.reduce(buckets, fn {bytes, path}, acc ->
        {idx, {load, paths}} = Enum.min_by(acc, fn {i, {l, _}} -> {l, i} end)
        Map.put(acc, idx, {load + bytes, [path | paths]})
      end)

    assigned
    |> Map.fetch!(shard_idx)
    |> elem(1)
    |> Enum.sort()
  end

  defp import_tree_bytes(path, seen) do
    expanded = Path.expand(path)

    if MapSet.member?(seen, expanded) do
      0
    else
      case File.read(expanded) do
        {:ok, src} ->
          seen1 = MapSet.put(seen, expanded)
          dir = Path.dirname(expanded)

          imp_bytes =
            Regex.scan(~r/^\s*import\s+"([^"]+)"/m, src)
            |> Enum.reduce(0, fn [_, target], acc ->
              cond do
                String.starts_with?(target, "pkg:") ->
                  acc

                String.starts_with?(target, "std:") ->
                  std_path =
                    Path.expand(Path.join("lib/muro/std", String.trim_leading(target, "std:")))

                  acc + import_tree_bytes(std_path, seen1)

                true ->
                  acc + import_tree_bytes(Path.expand(target, dir), seen1)
              end
            end)

          byte_size(src) + imp_bytes

        {:error, _} ->
          0
      end
    end
  end

  def split_book?(path), do: path in split_halfcheetah_paths()

  def default_runs_for(path, all_runs) do
    if split_book?(path) do
      heavy = MapSet.new(@heavy_halfcheetah_runs)
      Enum.reject(all_runs, &MapSet.member?(heavy, &1))
    else
      all_runs
    end
  end

  # Deterministic interleaved partition of `@heavy_halfcheetah_runs` across
  # `@slow_chunks_per_book` chunks so `:ref_timeout` runs and `@eval_fuel` runs
  # are balanced across chunks.
  def slow_chunk_runs(path, all_runs, chunk_idx)
      when is_integer(chunk_idx) and chunk_idx >= 0 and chunk_idx < @slow_chunks_per_book do
    if split_book?(path) do
      present = MapSet.new(all_runs)

      @heavy_halfcheetah_runs
      |> Enum.filter(&MapSet.member?(present, &1))
      |> Enum.with_index()
      |> Enum.filter(fn {_name, idx} -> rem(idx, @slow_chunks_per_book) == chunk_idx end)
      |> Enum.map(&elem(&1, 0))
    else
      []
    end
  end

  # Share loaded split HalfCheetah contexts across the partition test, default
  # shard, and 10 `:slow` chunks via `:persistent_term` (zero-copy reads,
  # loaded once per VM). Non-split books stay process-local and are GC'd
  # immediately.
  def load_book(path) do
    if split_book?(path) do
      key = {__MODULE__, :split_ctx, path}

      case :persistent_term.get(key, :miss) do
        :miss ->
          :global.trans({{__MODULE__, :load_split, path}, self()}, fn ->
            case :persistent_term.get(key, :miss) do
              :miss ->
                loaded = IRDiff.load(path)
                :persistent_term.put(key, loaded)
                loaded

              cached ->
                cached
            end
          end)

        cached ->
          cached
      end
    else
      IRDiff.load(path)
    end
  end

  def check_default_shard!(shard_idx) do
    paths = default_shard_paths(shard_idx)
    path_set = MapSet.new(paths)
    heavy_set = MapSet.new(@heavy_halfcheetah_runs)

    results = Enum.map(paths, &check_file_default/1)
    skipped = for {path, {:skip, reason}} <- results, do: {path, reason}

    expected_not_books = Enum.filter(@not_books, &MapSet.member?(path_set, &1))
    expected_no_runs = Enum.filter(@no_runs, &MapSet.member?(path_set, &1))

    assert Enum.sort(for {p, :does_not_check} <- skipped, do: p) == Enum.sort(expected_not_books)
    assert Enum.sort(for {p, {:no_image, _}} <- skipped, do: p) == Enum.sort(expected_no_runs)

    cases = for {path, {:ok, runs}} <- results, {name, cs} <- runs, c <- cs, do: {path, name, c}
    mismatches = for {path, name, {:mismatch, d}} <- cases, do: {path, name, d}
    assert mismatches == []

    # Every default run is compared on at least one input except the exact
    # `@untied` entries belonging to this shard.
    runs = cases |> Enum.group_by(fn {p, n, _} -> {p, n} end)

    never =
      for {key, cs} <- runs, not Enum.any?(cs, &match?({_, _, {:agree, _}}, &1)), do: key

    expected_untied =
      for {p, n} <- @untied,
          MapSet.member?(path_set, p),
          not (split_book?(p) and MapSet.member?(heavy_set, n)),
          do: {p, n}

    assert Enum.sort(never) == Enum.sort(expected_untied)
    assert map_size(runs) >= @min_shard_runs

    # The rate is over runs that can produce a value. `@untied` is already
    # required to skip every input, and a second importer of those monoid
    # runs would otherwise move the rate.
    untied_set = MapSet.new(expected_untied)

    measurable =
      Enum.reject(cases, fn {path, name, _} -> MapSet.member?(untied_set, {path, name}) end)

    agreed = Enum.count(measurable, &match?({_, _, {:agree, _}}, &1))
    assert agreed >= 0.95 * length(measurable)

    # The closure image is compared too: on runs only it elaborates
    # (higher-order runs), and beside the default image everywhere else.
    clos = Enum.count(cases, &agreed_on?(&1, :closures))
    plain = Enum.count(cases, &agreed_on?(&1, :shared))
    assert clos > @min_shard_agreed
    assert plain > @min_shard_agreed

    assert_anf_and_loop_agree!(cases)
  end

  def check_slow_chunk!(path, chunk_idx) do
    assert {:ok, ctx} = load_book(path)
    selected = slow_chunk_runs(path, IRDiff.all_runs(ctx), chunk_idx)
    assert selected != []

    runs_list =
      IRDiff.with_ref_worker(ctx, fn ctx ->
        for name <- selected do
          {name, IRDiff.check_run(ctx, name, @cases)}
        end
      end)

    cases = for {name, cs} <- runs_list, c <- cs, do: {path, name, c}
    mismatches = for {p, name, {:mismatch, d}} <- cases, do: {p, name, d}
    assert mismatches == []

    # Every skip in the heavy HalfCheetah chunks must be fuel or reference
    # timeout, never an unexpected generator or stuck-reference failure.
    bad_skips =
      for {p, name, {:skip, reason}} <- cases,
          reason not in [:eval_out_of_fuel, :ref_timeout],
          do: {p, name, reason}

    assert bad_skips == []

    runs = cases |> Enum.group_by(fn {p, n, _} -> {p, n} end)
    selected_set = MapSet.new(selected)
    ref_timeout_set = MapSet.new(@slow_ref_timeout_runs)

    # Runs with zero agreements and zero `:ref_timeout` skips are completely
    # deterministic and must match `@untied` exactly. Runs whose zero
    # agreements include a wall-clock `:ref_timeout` must belong to the
    # explicit `@slow_ref_timeout_runs` set.
    deterministic_never =
      for {key, cs} <- runs,
          not Enum.any?(cs, &match?({_, _, {:agree, _}}, &1)),
          not Enum.any?(cs, &match?({_, _, {:skip, :ref_timeout}}, &1)),
          do: key

    timeout_never =
      for {key, cs} <- runs,
          not Enum.any?(cs, &match?({_, _, {:agree, _}}, &1)),
          Enum.any?(cs, &match?({_, _, {:skip, :ref_timeout}}, &1)),
          do: key

    expected_det_untied =
      for {p, n} <- @untied,
          p == path,
          MapSet.member?(selected_set, n),
          do: {p, n}

    assert Enum.sort(deterministic_never) == Enum.sort(expected_det_untied)

    unexpected_timeout_never =
      Enum.reject(timeout_never, fn {_p, n} -> MapSet.member?(ref_timeout_set, n) end)

    assert unexpected_timeout_never == []

    # No non-timeout heavy run may hit `:ref_timeout`.
    unexpected_ref_timeouts =
      for {p, n, {:skip, :ref_timeout}} <- cases,
          not MapSet.member?(ref_timeout_set, n),
          do: {p, n}

    assert unexpected_ref_timeouts == []

    assert_anf_and_loop_agree!(cases)
  end

  defp check_file_default(path) do
    case load_book(path) do
      {:ok, ctx} ->
        run_names = default_runs_for(path, IRDiff.all_runs(ctx))

        runs =
          IRDiff.with_ref_worker(ctx, fn ctx ->
            for name <- run_names do
              {name, IRDiff.check_run(ctx, name, @cases)}
            end
          end)

        {path, {:ok, runs}}

      {:skip, reason} ->
        {path, {:skip, reason}}
    end
  end

  defp assert_anf_and_loop_agree!(cases) do
    # Every image in A-normal form agrees wherever its source image does.
    # So does the loop image C emits (`Muro.IR.Loop`), beside the shared
    # image it lowers.
    for {img, src} <- [anf: :plain, anf_shared: :shared, anf_closures: :closures, loop: :shared] do
      assert Enum.count(cases, &agreed_on?(&1, img)) == Enum.count(cases, &agreed_on?(&1, src))
    end
  end

  defp agreed_on?({_, _, {:agree, ks}}, image), do: image in ks
  defp agreed_on?(_, _), do: false
end

defmodule Muro.IRDiffTest do
  # Differential unit tests and corpus-partition invariants for `Muro.IR.Eval`
  # against `Muro.Check.normalize/3`. See test/ir_diff_helper.exs for what is
  # compared and how inputs are generated. The HTTP step book is
  # test/muro_ir_http_diff_test.exs.
  use ExUnit.Case, async: true

  alias Muro.{IRDiff, IRDiffCorpus}

  @moduletag timeout: 600_000

  test "the corpus split partitions every book and every run exactly once" do
    all_books = IRDiffCorpus.corpus()
    shard_count = IRDiffCorpus.default_shards()

    shard_book_lists =
      for idx <- 0..(shard_count - 1) do
        books = IRDiffCorpus.default_shard_paths(idx)
        assert books != [], "default shard #{idx} is empty"
        books
      end

    flat_books = List.flatten(shard_book_lists)
    assert length(flat_books) == length(Enum.uniq(flat_books))
    assert Enum.sort(flat_books) == all_books

    book_set = MapSet.new(all_books)
    not_books = IRDiffCorpus.not_books()
    no_runs = IRDiffCorpus.no_runs()
    assert Enum.all?(not_books, &MapSet.member?(book_set, &1))
    assert Enum.all?(no_runs, &MapSet.member?(book_set, &1))
    assert MapSet.disjoint?(MapSet.new(not_books), MapSet.new(no_runs))

    skip_set = MapSet.new(not_books ++ no_runs)

    for {path, _run} <- IRDiffCorpus.untied() do
      assert MapSet.member?(book_set, path), "untied book #{path} not in corpus"
      refute MapSet.member?(skip_set, path), "untied book #{path} is skipped"
    end

    heavy = IRDiffCorpus.heavy_halfcheetah_runs()
    assert length(heavy) == length(Enum.uniq(heavy))
    heavy_set = MapSet.new(heavy)
    assert Enum.all?(IRDiffCorpus.slow_ref_timeout_runs(), &MapSet.member?(heavy_set, &1))

    # The sum of per-shard floors preserves the original >= 1000 / > 1000
    # corpus-wide minimum run and agreement thresholds.
    assert shard_count * IRDiffCorpus.min_shard_runs() >= 1000
    assert shard_count * IRDiffCorpus.min_shard_agreed() > 1000

    # Every run of every split HalfCheetah book appears in exactly one place:
    # either the book's default shard or one of its `:slow` chunks.
    chunks = IRDiffCorpus.slow_chunks_per_book()

    for path <- IRDiffCorpus.split_halfcheetah_paths() do
      assert MapSet.member?(book_set, path)
      assert {:ok, ctx} = IRDiffCorpus.load_book(path)
      all_runs = IRDiff.all_runs(ctx)
      run_set = MapSet.new(all_runs)

      assert Enum.all?(heavy, &MapSet.member?(run_set, &1)),
             "heavy run missing from #{path}: #{inspect(Enum.reject(heavy, &MapSet.member?(run_set, &1)))}"

      default_runs = IRDiffCorpus.default_runs_for(path, all_runs)

      slow_runs_by_chunk =
        for c <- 0..(chunks - 1) do
          rs = IRDiffCorpus.slow_chunk_runs(path, all_runs, c)
          assert rs != [], "slow chunk #{c} for #{path} is empty"
          rs
        end

      assigned = default_runs ++ List.flatten(slow_runs_by_chunk)
      assert length(assigned) == length(Enum.uniq(assigned))
      assert Enum.sort(assigned) == Enum.sort(all_runs)
    end

    # Every generated concurrent shard and `:slow` chunk module is defined.
    for shard_idx <- 0..(shard_count - 1) do
      mod = Module.concat([Muro, :"IRDiffCorpusShard#{shard_idx + 1}Test"])
      assert Code.ensure_loaded?(mod), "missing shard module #{inspect(mod)}"
    end

    for {_path, _key, label} <- IRDiffCorpus.split_halfcheetah_books(),
        c <- 0..(chunks - 1) do
      mod = Module.concat([Muro, :"IRDiffHalfCheetah#{label}Slow#{c + 1}Test"])
      assert Code.ensure_loaded?(mod), "missing slow module #{inspect(mod)}"
    end
  end

  test "every word, string, and bytes operation agrees on its edge values" do
    path = "test/fixtures/ir_eval_ops.muro"
    {:ok, ctx} = IRDiff.load(path)
    assert ctx.refused == %{plain: %{}, closures: %{}}

    names =
      for n <- IRDiff.all_runs(ctx),
          String.ends_with?(IRDiff.find_def(ctx.book, n).file, "ir_eval_ops.muro"),
          do: n

    # 4 kinds × 23 operations, then 16 string, bytes, opt, and pair runs.
    assert length(names) == 4 * 23 + 16

    cases =
      IRDiff.with_ref_worker(ctx, fn ctx ->
        Enum.flat_map(names, fn n ->
          Enum.map(IRDiff.check_edges(ctx, n), &{n, &1})
        end)
      end)

    assert for({n, {:mismatch, d}} <- cases, do: {n, d}) == []
    assert for({n, {:skip, r}} <- cases, do: {n, r}) == []
    assert Enum.all?(cases, fn {_, {:agree, ks}} -> ks == IRDiff.image_keys() end)
    assert length(cases) > 8000
  end

  describe "verdict" do
    @oom {:error, :out_of_fuel}
    defp no_ref, do: fn -> flunk("the reference was asked") end

    test "a wrong image beside a later out-of-fuel image is a mismatch" do
      got = [plain: {:ok, {:nat, 0}}, shared: {:ok, {:nat, 5}}, closures: @oom]
      assert {:mismatch, %{got: ^got}} = IRDiff.verdict("plus", [], got, no_ref())

      # Both stopping images agree with each other but not with normalize.
      got = [plain: {:ok, {:nat, 0}}, shared: {:ok, {:nat, 0}}, closures: @oom]
      ref = fn -> {:ok, {:nat, 5}} end
      assert {:mismatch, %{ref: {:nat, 5}}} = IRDiff.verdict("plus", [], got, ref)
    end

    test "out of fuel skips only when every stopping image agrees" do
      assert {:skip, :eval_out_of_fuel} =
               IRDiff.verdict("f", [], [plain: @oom, shared: @oom, closures: @oom], no_ref())

      got = [plain: {:ok, {:nat, 5}}, shared: {:ok, {:nat, 5}}, closures: @oom]
      ref = fn -> {:ok, {:nat, 5}} end
      assert {:skip, :eval_out_of_fuel} = IRDiff.verdict("f", [], got, ref)
      assert {:skip, :ref_timeout} = IRDiff.verdict("f", [], got, fn -> {:skip, :ref_timeout} end)

      all = [plain: {:ok, {:nat, 5}}, shared: {:ok, {:nat, 5}}, closures: {:ok, {:nat, 5}}]
      assert {:agree, [:plain, :shared, :closures]} = IRDiff.verdict("f", [], all, ref)
      assert {:mismatch, %{got: :no_image}} = IRDiff.verdict("f", [], [], no_ref())
    end

    test "compare observes every image before it skips" do
      {:ok, ctx} = IRDiff.load("examples/half_ok.muro")

      body = fn funs, b ->
        Enum.map(funs, &if(&1.name == "plus", do: %{&1 | body: b}, else: &1))
      end

      [{n, _, _}, {m, _, _}] = Enum.find(ctx.plain, &(&1.name == "plus")).params
      loop = {:call, "plus", [{:var, n}, {:var, m}]}

      # The A-normal images follow the images they come from.
      ctx =
        IRDiff.with_anf(%{
          ctx
          | plain: body.(ctx.plain, :ze),
            closures: body.(ctx.closures, loop)
        })

      ctx = Map.put(ctx, :eval_fuel, 1000)
      args = for v <- [{:nat, 2}, {:nat, 3}], do: {IRDiff.term!(ctx, v), v}

      assert {:mismatch, %{got: got}} = IRDiff.compare(ctx, "plus", args)

      assert got == [
               plain: {:ok, {:nat, 0}},
               shared: {:ok, {:nat, 5}},
               closures: {:error, :out_of_fuel},
               anf: {:ok, {:nat, 0}},
               anf_shared: {:ok, {:nat, 5}},
               anf_closures: {:error, :out_of_fuel},
               loop: {:ok, {:nat, 5}}
             ]
    end
  end

  test "edge values skip erased parameters" do
    dir = Path.join(System.tmp_dir!(), "muro_ir_diff_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "erased.muro")

    File.write!(path, """
    def keep : run Π (- n : Nat) → Π (x : U8) → U8 := λ (- n : Nat) → λ (x : U8) → x
    """)

    {:ok, ctx} = IRDiff.load(path)
    d = IRDiff.find_def(ctx.book, "keep")
    assert [[{_filler, :gone}], live] = IRDiff.edge_lists(ctx, d.type, d.body)
    assert length(live) == length(IRDiff.word_edges(:u8))

    cases = IRDiff.check_edges(ctx, "keep")
    assert length(cases) == length(live)
    keys = IRDiff.image_keys()
    assert Enum.all?(cases, &match?({:agree, ^keys}, &1))
  end

  test "generated bytes keep every octet" do
    {:ok, ctx} = IRDiff.load("test/fixtures/ir_eval_ops.muro")
    d = IRDiff.find_def(ctx.book, "blen")
    st = IRDiff.seed({ctx.path, "blen"})

    {lens, _} =
      Enum.map_reduce(20..400, st, fn i, st ->
        {:ok, [{_t, {:bytes, b}}], st} = IRDiff.gen_args(ctx, d, i, st)
        {byte_size(b), st}
      end)

    lens = MapSet.new(lens)

    assert lens == MapSet.new(0..12)
  end

  test "generated inputs are the same on every run" do
    {:ok, ctx} = IRDiff.load("examples/tree.muro")
    d = IRDiff.find_def(ctx.book, "size")
    st = IRDiff.seed({ctx.path, "size"})
    assert IRDiff.gen_args(ctx, d, 5, st) == IRDiff.gen_args(ctx, d, 5, st)
  end

  test "with_ref_worker recovers after a timeout and tears down cleanly when idle" do
    {:ok, ctx} = IRDiff.load("examples/half_ok.muro")
    ast = {:app, {:app, {:def, "plus"}, {:nat, 2}}, {:nat, 3}}

    # Trigger timeout on the first call, recover on the second, and exit with
    # the worker in `:need_start` after a trailing timeout.
    IRDiff.with_ref_worker(ctx, fn ctx ->
      assert {:skip, :ref_timeout} = IRDiff.reference(Map.put(ctx, :ref_ms, 0), ast)
      assert {:ok, {:nat, 5}} = IRDiff.reference(ctx, ast)
      assert {:skip, :ref_timeout} = IRDiff.reference(Map.put(ctx, :ref_ms, 0), ast)
    end)
  end
end

# Ten concurrent default corpus shard modules. Each module runs sequentially
# inside ExUnit's `--max-cases` concurrency limit and gets its own 600_000 ms
# timeout.
for shard_idx <- 0..(Muro.IRDiffCorpus.default_shards() - 1) do
  mod = Module.concat([Muro, :"IRDiffCorpusShard#{shard_idx + 1}Test"])

  defmodule mod do
    use ExUnit.Case, async: true

    @moduletag timeout: 600_000

    test "corpus shard #{shard_idx + 1}/#{Muro.IRDiffCorpus.default_shards()} agrees with normalize on generated inputs" do
      Muro.IRDiffCorpus.check_default_shard!(unquote(shard_idx))
    end
  end
end

# Thirty concurrent `:slow` modules (10 chunks x 3 HalfCheetah wide-integer
# books, 5-6 heavy runs per chunk). Excluded from default `mix test` by
# `test/test_helper.exs` and run in CI by `mix test --warnings-as-errors --only slow`.
for {book_path, key, label} <- Muro.IRDiffCorpus.split_halfcheetah_books(),
    chunk_idx <- 0..(Muro.IRDiffCorpus.slow_chunks_per_book() - 1) do
  mod = Module.concat([Muro, :"IRDiffHalfCheetah#{label}Slow#{chunk_idx + 1}Test"])

  defmodule mod do
    use ExUnit.Case, async: true

    @moduletag :slow
    @moduletag slow_book: key
    @moduletag timeout: 600_000

    test "#{book_path} heavy chunk #{chunk_idx + 1}/#{Muro.IRDiffCorpus.slow_chunks_per_book()} agrees with normalize on generated inputs" do
      Muro.IRDiffCorpus.check_slow_chunk!(unquote(book_path), unquote(chunk_idx))
    end
  end
end
