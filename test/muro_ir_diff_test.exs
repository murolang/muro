defmodule Muro.IRDiffTest do
  # Differential tests of `Muro.IR.Eval` against `Muro.Check.normalize/3`.
  # See test/ir_diff_helper.exs for what is compared and how inputs are
  # generated. The HTTP step book is test/muro_ir_http_diff_test.exs.
  use ExUnit.Case, async: true

  Code.require_file("ir_diff_helper.exs", __DIR__)

  alias Muro.IRDiff

  @moduletag timeout: 600_000

  # Every book under examples, test/fixtures, and lib/muro/std (the
  # standard library). The HTTP step book (test/http_step) has its own module.
  @corpus ["examples/**/*.muro", "test/fixtures/**/*.muro", "lib/muro/std/*.muro"]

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
  # The helpers in `examples/levenshtein_buf.muro` take a `Buf`. The
  # generator has no buffer value, so every input is skipped.
  # `levenshtein` takes two slices and is compared.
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
  # `rl_hopper.muro` uses unboxed Q40 `U64` arithmetic so all lower-level
  # runs agree, while the four top-level multi-stage RK4 + Newton QP runs
  # (`forwardAcc`, `substepHopper`, `stepCont`, `stepDiscrete`) exceed the
  # single-case `@eval_fuel` budget; `rl_hopper_numeric.muro` and
  # `rl_hopper_synth_policy.muro` inherit those step wrappers (`step`,
  # `stepWithProg`, `closedLoopStep`, `closedLoopSummary`).
  # `std:clifford.muro` (`lib/muro/std/clifford.muro`) and `examples/clifford.muro`
  # implement exact rational `Cl(3,0)` and general diagonal `Cl(R^3, Q)` multivector
  # products over Peano `Nat`, so `mvMul` and `mvMulDiag` (together with `mvDiagComp`,
  # `mvVecNormSqDiag`, `cl3Product`, and `certifiedCl3Mul` on generated seeds) exceed
  # the single-case `@eval_fuel` budget on dense 8-blade generated inputs while all
  # remaining runs agree; `examples/clifford_wgsl.muro` imports both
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
  # rather than first-order values. `lib/muro/std/real-class.muro`,
  # `examples/real_hybrid.muro`, `lib/muro/std/clifford-reals.muro`, and
  # `examples/clifford_reals.muro` import `real-comp.muro` and carry those same
  # `Real` (and `RealVec3` / `RealDiag` / `RealMV`) runs; `bracketRootTwo` in
  # `examples/real_hybrid.muro` and the `sqrt(2)` Euclidean/Minkowski comparisons
  # in `examples/clifford_reals.muro` evaluate `sqrt` and `compare` and exceed `@eval_fuel`.
  @untied [
    {"examples/clifford.muro", "certifiedCl3Mul"},
    {"examples/clifford.muro", "cl3Product"},
    {"examples/clifford.muro", "mvDiagComp"},
    {"examples/clifford.muro", "mvMul"},
    {"examples/clifford.muro", "mvMulDiag"},
    {"examples/clifford.muro", "mvVecNormSqDiag"},
    {"examples/clifford_reals.muro", "add"},
    {"examples/clifford_reals.muro", "approxAt"},
    {"examples/clifford_reals.muro", "boundExp"},
    {"examples/clifford_reals.muro", "certifiedRealCl3Mul"},
    {"examples/clifford_reals.muro", "compare"},
    {"examples/clifford_reals.muro", "doubleReal"},
    {"examples/clifford_reals.muro", "euclidRootTwoBracket"},
    {"examples/clifford_reals.muro", "euclidRootTwoNearThree"},
    {"examples/clifford_reals.muro", "euclidRootTwoNorm"},
    {"examples/clifford_reals.muro", "euclidRootTwoVec"},
    {"examples/clifford_reals.muro", "minkowskiNullBracket"},
    {"examples/clifford_reals.muro", "minkowskiNullNearZero"},
    {"examples/clifford_reals.muro", "minkowskiNullNorm"},
    {"examples/clifford_reals.muro", "minkowskiNullVec"},
    {"examples/clifford_reals.muro", "modOf"},
    {"examples/clifford_reals.muro", "mul"},
    {"examples/clifford_reals.muro", "mvDiagComp"},
    {"examples/clifford_reals.muro", "mvMul"},
    {"examples/clifford_reals.muro", "mvMulDiag"},
    {"examples/clifford_reals.muro", "neg"},
    {"examples/clifford_reals.muro", "ofDyadic"},
    {"examples/clifford_reals.muro", "oneR"},
    {"examples/clifford_reals.muro", "realAxisFactor"},
    {"examples/clifford_reals.muro", "realBladeWeight"},
    {"examples/clifford_reals.muro", "realCl3DiagProduct"},
    {"examples/clifford_reals.muro", "realCl3GradeInvRun"},
    {"examples/clifford_reals.muro", "realCl3Product"},
    {"examples/clifford_reals.muro", "realCl3RevRun"},
    {"examples/clifford_reals.muro", "realCl3VecNormSqDiagRun"},
    {"examples/clifford_reals.muro", "realCl3VecNormSqRun"},
    {"examples/clifford_reals.muro", "realDiagCl03"},
    {"examples/clifford_reals.muro", "realDiagCl12"},
    {"examples/clifford_reals.muro", "realDiagCl21"},
    {"examples/clifford_reals.muro", "realDiagCl30"},
    {"examples/clifford_reals.muro", "realDiagCoord"},
    {"examples/clifford_reals.muro", "realDiagDeg201"},
    {"examples/clifford_reals.muro", "realMvAdd"},
    {"examples/clifford_reals.muro", "realMvApproxBlade"},
    {"examples/clifford_reals.muro", "realMvAxis"},
    {"examples/clifford_reals.muro", "realMvBasis"},
    {"examples/clifford_reals.muro", "realMvDiagComp"},
    {"examples/clifford_reals.muro", "realMvE1"},
    {"examples/clifford_reals.muro", "realMvE12"},
    {"examples/clifford_reals.muro", "realMvE123"},
    {"examples/clifford_reals.muro", "realMvE13"},
    {"examples/clifford_reals.muro", "realMvE2"},
    {"examples/clifford_reals.muro", "realMvE23"},
    {"examples/clifford_reals.muro", "realMvE3"},
    {"examples/clifford_reals.muro", "realMvEmbedVec"},
    {"examples/clifford_reals.muro", "realMvFromScalar"},
    {"examples/clifford_reals.muro", "realMvGet"},
    {"examples/clifford_reals.muro", "realMvGradeInv"},
    {"examples/clifford_reals.muro", "realMvMul"},
    {"examples/clifford_reals.muro", "realMvMulDiag"},
    {"examples/clifford_reals.muro", "realMvNeg"},
    {"examples/clifford_reals.muro", "realMvOne"},
    {"examples/clifford_reals.muro", "realMvRev"},
    {"examples/clifford_reals.muro", "realMvScalarPart"},
    {"examples/clifford_reals.muro", "realMvScale"},
    {"examples/clifford_reals.muro", "realMvSeqBlade"},
    {"examples/clifford_reals.muro", "realMvSigned"},
    {"examples/clifford_reals.muro", "realMvSignedBasis"},
    {"examples/clifford_reals.muro", "realMvSub"},
    {"examples/clifford_reals.muro", "realMvTerm"},
    {"examples/clifford_reals.muro", "realMvVecNormSq"},
    {"examples/clifford_reals.muro", "realMvVecNormSqDiag"},
    {"examples/clifford_reals.muro", "realMvVectorPart"},
    {"examples/clifford_reals.muro", "realMvZero"},
    {"examples/clifford_reals.muro", "realSigned"},
    {"examples/clifford_reals.muro", "realSum8"},
    {"examples/clifford_reals.muro", "realVecAdd"},
    {"examples/clifford_reals.muro", "realVecAxis"},
    {"examples/clifford_reals.muro", "realVecBilinDiag"},
    {"examples/clifford_reals.muro", "realVecCoord"},
    {"examples/clifford_reals.muro", "realVecDot"},
    {"examples/clifford_reals.muro", "realVecE1"},
    {"examples/clifford_reals.muro", "realVecE2"},
    {"examples/clifford_reals.muro", "realVecE3"},
    {"examples/clifford_reals.muro", "realVecNeg"},
    {"examples/clifford_reals.muro", "realVecQuadForm"},
    {"examples/clifford_reals.muro", "realVecQuadFormDiag"},
    {"examples/clifford_reals.muro", "realVecScale"},
    {"examples/clifford_reals.muro", "realVecSub"},
    {"examples/clifford_reals.muro", "realVecZero"},
    {"examples/clifford_reals.muro", "regAdd"},
    {"examples/clifford_reals.muro", "regReal"},
    {"examples/clifford_reals.muro", "rootTwoCl"},
    {"examples/clifford_reals.muro", "runCertifiedRealE12"},
    {"examples/clifford_reals.muro", "seqOf"},
    {"examples/clifford_reals.muro", "sqrt"},
    {"examples/clifford_reals.muro", "sqrtTwoR"},
    {"examples/clifford_reals.muro", "sub"},
    {"examples/clifford_reals.muro", "twoR"},
    {"examples/clifford_reals.muro", "twoRealCl"},
    {"examples/clifford_reals.muro", "zeroR"},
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
    {"examples/clifford_wgsl.muro", "mvDiagComp"},
    {"examples/clifford_wgsl.muro", "mvMul"},
    {"examples/clifford_wgsl.muro", "mvMulDiag"},
    {"examples/clifford_wgsl.muro", "mvVecNormSqDiag"},
    {"examples/clifford_wgsl.muro", "or32"},
    {"examples/clifford_wgsl.muro", "or8"},
    {"examples/clifford_wgsl.muro", "xor32"},
    {"examples/clifford_wgsl.muro", "xor8"},
    {"examples/cross_backend_hello.muro", "add32"},
    {"examples/cross_backend_hello.muro", "add8"},
    {"examples/cross_backend_hello.muro", "and32"},
    {"examples/cross_backend_hello.muro", "and8"},
    {"examples/cross_backend_hello.muro", "gfold2"},
    {"examples/cross_backend_hello.muro", "gfold2-acc"},
    {"examples/cross_backend_hello.muro", "gfold2-row"},
    {"examples/cross_backend_hello.muro", "greduce"},
    {"examples/cross_backend_hello.muro", "gscan"},
    {"examples/cross_backend_hello.muro", "gscan8"},
    {"examples/cross_backend_hello.muro", "mul32"},
    {"examples/cross_backend_hello.muro", "mul8"},
    {"examples/cross_backend_hello.muro", "or32"},
    {"examples/cross_backend_hello.muro", "or8"},
    {"examples/cross_backend_hello.muro", "stepLane"},
    {"examples/cross_backend_hello.muro", "stepVec"},
    {"examples/cross_backend_hello.muro", "xor32"},
    {"examples/cross_backend_hello.muro", "xor8"},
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
    {"examples/levenshtein_buf.muro", "cell-up"},
    {"examples/levenshtein_buf.muro", "cell-write"},
    {"examples/levenshtein_buf.muro", "init-row"},
    {"examples/levenshtein_buf.muro", "put-init"},
    {"examples/levenshtein_buf.muro", "step-cell"},
    {"examples/levenshtein_buf.muro", "step-row"},
    {"examples/levenshtein_buf.muro", "step-row-go"},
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
    {"lib/muro/std/clifford-reals.muro", "add"},
    {"lib/muro/std/clifford-reals.muro", "approxAt"},
    {"lib/muro/std/clifford-reals.muro", "boundExp"},
    {"lib/muro/std/clifford-reals.muro", "compare"},
    {"lib/muro/std/clifford-reals.muro", "doubleReal"},
    {"lib/muro/std/clifford-reals.muro", "modOf"},
    {"lib/muro/std/clifford-reals.muro", "mul"},
    {"lib/muro/std/clifford-reals.muro", "mvMul"},
    {"lib/muro/std/clifford-reals.muro", "mvMulDiag"},
    {"lib/muro/std/clifford-reals.muro", "mvVecNormSqDiag"},
    {"lib/muro/std/clifford-reals.muro", "neg"},
    {"lib/muro/std/clifford-reals.muro", "ofDyadic"},
    {"lib/muro/std/clifford-reals.muro", "oneR"},
    {"lib/muro/std/clifford-reals.muro", "realAxisFactor"},
    {"lib/muro/std/clifford-reals.muro", "realBladeWeight"},
    {"lib/muro/std/clifford-reals.muro", "realDiagCl03"},
    {"lib/muro/std/clifford-reals.muro", "realDiagCl12"},
    {"lib/muro/std/clifford-reals.muro", "realDiagCl21"},
    {"lib/muro/std/clifford-reals.muro", "realDiagCl30"},
    {"lib/muro/std/clifford-reals.muro", "realDiagCoord"},
    {"lib/muro/std/clifford-reals.muro", "realDiagDeg201"},
    {"lib/muro/std/clifford-reals.muro", "realMvAdd"},
    {"lib/muro/std/clifford-reals.muro", "realMvApproxBlade"},
    {"lib/muro/std/clifford-reals.muro", "realMvAxis"},
    {"lib/muro/std/clifford-reals.muro", "realMvBasis"},
    {"lib/muro/std/clifford-reals.muro", "realMvDiagComp"},
    {"lib/muro/std/clifford-reals.muro", "realMvE1"},
    {"lib/muro/std/clifford-reals.muro", "realMvE12"},
    {"lib/muro/std/clifford-reals.muro", "realMvE123"},
    {"lib/muro/std/clifford-reals.muro", "realMvE13"},
    {"lib/muro/std/clifford-reals.muro", "realMvE2"},
    {"lib/muro/std/clifford-reals.muro", "realMvE23"},
    {"lib/muro/std/clifford-reals.muro", "realMvE3"},
    {"lib/muro/std/clifford-reals.muro", "realMvEmbedVec"},
    {"lib/muro/std/clifford-reals.muro", "realMvFromScalar"},
    {"lib/muro/std/clifford-reals.muro", "realMvGet"},
    {"lib/muro/std/clifford-reals.muro", "realMvGradeInv"},
    {"lib/muro/std/clifford-reals.muro", "realMvMul"},
    {"lib/muro/std/clifford-reals.muro", "realMvMulDiag"},
    {"lib/muro/std/clifford-reals.muro", "realMvNeg"},
    {"lib/muro/std/clifford-reals.muro", "realMvOne"},
    {"lib/muro/std/clifford-reals.muro", "realMvRev"},
    {"lib/muro/std/clifford-reals.muro", "realMvScalarPart"},
    {"lib/muro/std/clifford-reals.muro", "realMvScale"},
    {"lib/muro/std/clifford-reals.muro", "realMvSeqBlade"},
    {"lib/muro/std/clifford-reals.muro", "realMvSigned"},
    {"lib/muro/std/clifford-reals.muro", "realMvSignedBasis"},
    {"lib/muro/std/clifford-reals.muro", "realMvSub"},
    {"lib/muro/std/clifford-reals.muro", "realMvTerm"},
    {"lib/muro/std/clifford-reals.muro", "realMvVecNormSq"},
    {"lib/muro/std/clifford-reals.muro", "realMvVecNormSqDiag"},
    {"lib/muro/std/clifford-reals.muro", "realMvVectorPart"},
    {"lib/muro/std/clifford-reals.muro", "realMvZero"},
    {"lib/muro/std/clifford-reals.muro", "realSigned"},
    {"lib/muro/std/clifford-reals.muro", "realSum8"},
    {"lib/muro/std/clifford-reals.muro", "realVecAdd"},
    {"lib/muro/std/clifford-reals.muro", "realVecAxis"},
    {"lib/muro/std/clifford-reals.muro", "realVecBilinDiag"},
    {"lib/muro/std/clifford-reals.muro", "realVecCoord"},
    {"lib/muro/std/clifford-reals.muro", "realVecDot"},
    {"lib/muro/std/clifford-reals.muro", "realVecE1"},
    {"lib/muro/std/clifford-reals.muro", "realVecE2"},
    {"lib/muro/std/clifford-reals.muro", "realVecE3"},
    {"lib/muro/std/clifford-reals.muro", "realVecNeg"},
    {"lib/muro/std/clifford-reals.muro", "realVecQuadForm"},
    {"lib/muro/std/clifford-reals.muro", "realVecQuadFormDiag"},
    {"lib/muro/std/clifford-reals.muro", "realVecScale"},
    {"lib/muro/std/clifford-reals.muro", "realVecSub"},
    {"lib/muro/std/clifford-reals.muro", "realVecZero"},
    {"lib/muro/std/clifford-reals.muro", "regAdd"},
    {"lib/muro/std/clifford-reals.muro", "regReal"},
    {"lib/muro/std/clifford-reals.muro", "seqOf"},
    {"lib/muro/std/clifford-reals.muro", "sqrt"},
    {"lib/muro/std/clifford-reals.muro", "sqrtTwoR"},
    {"lib/muro/std/clifford-reals.muro", "sub"},
    {"lib/muro/std/clifford-reals.muro", "twoR"},
    {"lib/muro/std/clifford-reals.muro", "zeroR"},
    {"lib/muro/std/clifford.muro", "mvMul"},
    {"lib/muro/std/clifford.muro", "mvMulDiag"},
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

  @cases 4
  @shards 4

  defp corpus do
    @corpus
    |> Enum.flat_map(&Path.wildcard/1)
    |> Enum.sort()
  end

  defp shard_corpus(shard_idx) do
    corpus()
    |> Enum.with_index()
    |> Enum.filter(fn {_path, idx} -> rem(idx, @shards) == shard_idx end)
    |> Enum.map(&elem(&1, 0))
  end

  defp check_file(path) do
    case IRDiff.load(path) do
      {:ok, ctx} ->
        runs =
          IRDiff.with_ref_worker(ctx, fn ctx ->
            for name <- IRDiff.all_runs(ctx) do
              {name, IRDiff.check_run(ctx, name, @cases)}
            end
          end)

        {path, {:ok, runs}}

      {:skip, reason} ->
        {path, {:skip, reason}}
    end
  end

  defp agreed_on?({_, _, {:agree, ks}}, image), do: image in ks
  defp agreed_on?(_, _), do: false

  test "corpus shards partition every book and all allowlists match existing corpus files" do
    all = corpus()
    all_set = MapSet.new(all)

    partitioned =
      0..(@shards - 1)
      |> Enum.flat_map(&shard_corpus/1)
      |> Enum.sort()

    assert partitioned == all
    assert Enum.all?(@not_books, &MapSet.member?(all_set, &1))
    assert Enum.all?(@no_runs, &MapSet.member?(all_set, &1))
    assert Enum.all?(@untied, fn {path, _name} -> MapSet.member?(all_set, path) end)
  end

  for shard <- 0..(@shards - 1) do
    test "every run of corpus shard #{shard + 1}/#{@shards} agrees with normalize on generated inputs" do
      shard_idx = unquote(shard)
      paths = shard_corpus(shard_idx)
      path_set = MapSet.new(paths)

      results =
        paths
        |> Task.async_stream(&check_file/1, timeout: :infinity, ordered: true)
        |> Enum.map(fn {:ok, r} -> r end)

      skipped = for {path, {:skip, reason}} <- results, do: {path, reason}

      expected_not_books = Enum.filter(@not_books, &MapSet.member?(path_set, &1))
      expected_no_runs = Enum.filter(@no_runs, &MapSet.member?(path_set, &1))

      assert Enum.sort(for {p, :does_not_check} <- skipped, do: p) ==
               Enum.sort(expected_not_books)

      assert Enum.sort(for {p, {:no_image, _}} <- skipped, do: p) == Enum.sort(expected_no_runs)

      cases = for {path, {:ok, runs}} <- results, {name, cs} <- runs, c <- cs, do: {path, name, c}
      mismatches = for {path, name, {:mismatch, d}} <- cases, do: {path, name, d}
      assert mismatches == []

      # Every run is compared on at least one input. A skip is an input the
      # reference does not reduce to a first-order value (an ill-typed
      # generated index, for example) or that exhausts Eval's fuel.
      runs = cases |> Enum.group_by(fn {p, n, _} -> {p, n} end)

      never =
        for {key, cs} <- runs, not Enum.any?(cs, &match?({_, _, {:agree, _}}, &1)), do: key

      expected_untied = Enum.filter(@untied, fn {p, _} -> MapSet.member?(path_set, p) end)
      assert Enum.sort(never) == Enum.sort(expected_untied)
      assert map_size(runs) >= 250

      # The rate is over runs that can produce a value. `@untied` is
      # already required to skip every input, and a second importer of
      # those monoid runs would otherwise move the rate.
      untied = MapSet.new(expected_untied)

      measurable =
        Enum.reject(cases, fn {path, name, _} -> MapSet.member?(untied, {path, name}) end)

      agreed = Enum.count(measurable, &match?({_, _, {:agree, _}}, &1))
      assert agreed >= 0.95 * length(measurable)

      # The closure image is compared too: on runs only it elaborates
      # (higher-order runs), and beside the default image everywhere else.
      clos = Enum.count(cases, &agreed_on?(&1, :closures))
      plain = Enum.count(cases, &agreed_on?(&1, :shared))
      assert clos > 250
      assert plain > 250

      # Every image in A-normal form agrees wherever its source image does.
      # So does the loop image C emits (`Muro.IR.Loop`), beside the shared
      # image it lowers.
      for {img, src} <- [anf: :plain, anf_shared: :shared, anf_closures: :closures, loop: :shared] do
        assert Enum.count(cases, &agreed_on?(&1, img)) == Enum.count(cases, &agreed_on?(&1, src))
      end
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
      names
      |> Task.async_stream(&{&1, IRDiff.check_edges(ctx, &1)}, timeout: :infinity)
      |> Enum.flat_map(fn {:ok, {n, cs}} -> Enum.map(cs, &{n, &1}) end)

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
end
