---
title: How we know the checker is right
slug: proofs
order: 32
summary: How we know the checker is right. Users never install Agda.
---

# How we know the checker is right

You trust the checker, so its rules are written as a formal model and machine-checked. The model lives under `agda/`, in Agda, a proof assistant. The program you run is Elixir: `muro check`. You never install Agda, and you never read those files, to check a book. This page says what the model proves, for which fragment, and what it does not prove. The theorem-by-theorem list is [Limits](limits.md). Changing the model is [Extending the kernel](extending.md).

## What is proved

The fragment is Π, λ, application, Nat, Unit, Empty, identity, `rewrite`, `def`, annotation, pairs (`A × B`, `(a, b)`, `let (a, b) = e in t`), `data` (constructor applications and `match`, indexed data too), and ν (Stream, `Always`, `~`, and declared families).

Three results hold for that fragment. The modules are checked under `--safe`: no postulates, no `TERMINATING` pragmas.

- **Soundness** (`agda/Muro/Soundness.agda`). When the checker accepts a definition, the rules derive it. One direction only. It holds at every fuel, for a signature whose constructor types are well-formed telescopes (`GoodSig`).
- **The wall** (`agda/Muro/Wall.agda`). A spec or a proof cannot become running code. In the words of the emitters, those terms are erased: checked by the compiler, then left out of the emitted code.
- **Consistency** (`agda/Muro/Consistency.agda`). No closed normal evidence term has type Empty. Closed evidence terms make progress, and a reduction step keeps the type of closed evidence. The full statement `Empty-evid` is not proved. Its open hypothesis is normalisation of closed evidence (`Empty-evid-from`). Do not cite `Empty-evid`.

`Muro.IR.Soundness` proves three further statements, on a smaller fragment, under `--safe`. `elabRuns-skips` drops every `spec` and `evidence` definition from the list of runs. `erased-arg-irr` says an erased argument does not change the elaborated term when the body is in the fragment. `toIR-preserves` says that when source evaluation produces a value and elaboration succeeds (`ok ir`), the IR evaluator returns the same value. The fragment is zero, successor, unit, pairs, `letp`, variables, a let at `Nat` (erased, affine, or reuse), a word operation the step function runs, a `Nat` or `Unit` match whose motive is `var zero` (which `motiveLay` reads as the scrutinee's layout), and a constructor with no fields. Source evaluation there is big-step on that fragment. It is not the parallel reduction in `Muro.Reduction`. The table below is the whole boundary.

## What those theorems do not cover

Some checks are decided in Elixir and sit outside the theorems above.

- **Termination of accepted recursion.** The checker requires a recursive call to descend on a smaller argument. That decision is not an Agda theorem.
- **A party marked `may fail`.** Temporal checks for that meeting are decided in Elixir. The Agda temporal modules stay the meeting that does not mark a party. See [Temporal](temporal.md) and [Limits](limits.md).
- **Tensors and atoms.** Tensor and Atom remain outside the judgment the theorems talk about.
- **The rest of the pipeline.** Closures, streams, `uncons`, loops, `bfold`, the passes `Share`, `Loop`, `ANF`, and `Rep`, session IR, and every backend sit outside `toIR-preserves`. The table marks each one.
- **Fold fusion.** `Muro.IR.Loop` may turn adjacent folds of one slice, or a fold whose start is another fold of that slice, into one loop. `Muro.IR.Eval` and the compiled C are the check. There is no Agda theorem for that rewrite.

Sessions, the projection of a choreography, and temporal checks for a meeting that does not mark a party have their own modules under `agda/Muro/`. Limits names each one and what it does not claim. An example file that checks is not, by itself, a proof that the model is complete.

## Trusted Computing Base

Six compiled backends read `Muro.IR`: `c`, `rust`, `zig`, `asm`, `js`, and `go`. `go_pure` is the Go path for run functions, inside `go`. Expression IR and the session machines are different layers. Nothing in this table is verified compilation.

| Stage | Status |
| --- | --- |
| Checker: `Muro.Soundness`, `Muro.Wall`, `Muro.Consistency` | Proved in Agda. One direction. `Empty-evid` is not proved. Termination of accepted recursion is not a theorem. Tensors, atoms, and a party marked `may fail` sit outside. |
| Meetings and temporal properties | Proved in Agda for the fragment [Limits](limits.md) names. A party marked `may fail` is decided in Elixir. |
| `Muro.IR` elaboration (`elaborate`, `elabRuns`) and erasure | Proved in Agda for the Slice 1 fragment (`elabRuns-skips`, `erased-arg-irr`, `toIR-preserves`). Outside that fragment the same elaborator is tested. |
| IR passes `Share`, `Loop`, `ANF`, `Rep` | Differential-tested. Fold fusion in `Loop` is `Muro.IR.Eval` against the compiled C, not an Agda theorem. |
| Compiled backends that consume `Muro.IR`: `c`, `rust`, `zig`, `asm`, `js`, `go` | Differential-tested. Emit tests, not Agda. |
| Emitters that walk the source AST: default `elixir`, `--node`, `otp`, `fsm`, `nif`, `exunit`, `pytest`, `rust-test`, `csharp-test`, `family-outline`, `mbi`, and the skeletons `c_session`, `rust_session`, `go_session`, `js_session`, `go_choreo`, `go_family` | Trusted. The AST is the source of the image. Tested, and not an Agda theorem. |

Slice 1 leaves these for a later proof: closures and the `closures: true` image (`Lam`, `Appv`), streams, `Uncons`, loops, `bfold`, the four IR passes, session and protocol IR, backend correctness, linear endpoint consumption, and stability of a body hash. It does not extend the checker proof or the meeting proofs.

## What runs in CI

`make agda` checks that tree. CI runs it on every push to main, on a manual run, and on a pull request that changes `agda/`, the `Makefile`, or a file under `.github/workflows/`. On any other pull request the Agda check reports as skipped, which the required check accepts. The schedule is written in [Extending](extending.md).

A person writing a `.muro` file does not clone `vendor/agda-stdlib` and does not run `make agda`. That clone is for the job that changes the type theory.
