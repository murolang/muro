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

## What those theorems do not cover

Some checks are decided in Elixir and sit outside the theorems above.

- **Termination of accepted recursion.** The checker requires a recursive call to descend on a smaller argument. That decision is not an Agda theorem.
- **A party marked `may fail`.** Temporal checks for that meeting are decided in Elixir. The Agda temporal modules stay the meeting that does not mark a party. See [Temporal](temporal.md) and [Limits](limits.md).
- **Tensors and atoms.** Tensor and Atom remain outside the judgment the theorems talk about.
- **Fold fusion.** `Muro.IR.Loop` may turn adjacent folds of one slice, or a fold whose start is another fold of that slice, into one loop. `Muro.IR.Eval` and the compiled C are the check. There is no Agda theorem for that rewrite.

Sessions, the projection of a choreography, and temporal checks for a meeting that does not mark a party have their own modules under `agda/Muro/`. Limits names each one and what it does not claim. An example file that checks is not, by itself, a proof that the model is complete.

## What runs in CI

`make agda` checks that tree. CI runs it on every push to main, on a manual run, and on a pull request that changes `agda/`, the `Makefile`, or a file under `.github/workflows/`. On any other pull request the Agda check reports as skipped, which the required check accepts. The schedule is written in [Extending](extending.md).

A person writing a `.muro` file does not clone `vendor/agda-stdlib` and does not run `make agda`. That clone is for the job that changes the type theory.
