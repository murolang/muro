---
title: The wall
slug: wall
order: 4
summary: spec, evidence, and run. Promotion is forbidden.
---

# The wall

In brief: every definition is tagged `spec`, `evidence`, or `run`. In the inductive judgment, no `run` or `evidence` derivation has a spec-headed subject (`no-spec-head-⇒`, `no-spec-head-⇐` in `Muro.Wall`). A spec definition is not evidence or a run (`no-spec-def-in-evid`, `no-spec-def-in-run`), and an evidence definition is not a run (`no-evid-def-in-run`). The declarative judgment states the same facts (`no-spec-head-⊨`, `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, `no-evid-def-in-run-⊨` in `Muro.Wall.Mode`). On the fragment `check-sound` covers, `infer-frag` and `check-frag` in `Muro.Wall.Frag` say the checker refuses a spec head outside spec. Affinity is taxed the same on evidence as on programs. Emit omits spec and evidence by construction. That omission is covered by emit tests. It is trusted, not the wall theorem, and it is not verified compilation.

This is the language, not a style guide.

## Three modes

`m ∈ {run, spec, evid}`. The surface word is `evidence`. Agda writes `evid`. Elixir stores `:evidence`.

| Tag | Meaning | Affinity and descent | Emit |
| --- | --- | --- | --- |
| `run` | A program | Yes | Elixir `def` |
| `run internal` | The same judgment as `run` | Yes | Elixir `defp` |
| `spec` | A type, family, or signature | No. Uses are forgotten | Omit |
| `evidence` | A theorem | Yes. Same tax as `run` | Omit |

`run internal` is Elixir visibility only. Agda `Def` stores the mode, not `def` vs `defp`.

See `examples/internal_ok.muro`: `step` is `run internal` (emits `defp`); `inc` is `run` (emits `def`) and calls `step`.

## Promotion is forbidden

```
spec      ↛  evidence
evidence  ↛  run
spec      ↛  run
```

Using a definition of mode `from` while checking in mode `to`:

| from \ to | run | evidence | spec |
| --- | --- | --- | --- |
| run | yes | yes | yes |
| evidence | no | yes | yes |
| spec | no | no | yes |

A program may mention other programs, and may be mentioned from evidence or spec (for example a type that talks about `half`). A theorem may be used in evidence or mentioned from spec. A spec may only be used in spec. Mode weakening goes from `run` up to `evidence` and `spec`. Those are the yes cells of the table. A run term also has an evidence derivation and a spec derivation by that weakening. The wall is the refusal of a spec-headed subject outside spec, and the refusal of a definition in a mode the table marks no.

There is no rule that takes a spec derivation and returns an evidence derivation. The formers that live only in spec (`Nat` as a type, `Π`, identity types, the interval `I`, dependent path types, …) have no constructor in a `run` or `evidence` derivation. `agda/Muro/Wall.agda` proves it for every such former at once. `no-spec-head-⇒` and `no-spec-head-⇐` say that no `run` or `evidence` derivation, inferred or checked, has a subject whose head is `Type`, a Π, `Nat`, `Unit`, `Empty`, an identity type, the interval `I`, a dependent path type, a propositional truncation (`Trunc`), a set-quotient (`Quot`), a data type, a product type, a ν (`Stream`, `Always`, `~`, and declared families), `F32`, or nullary `WBool` (`word wbool []`), applied to arguments or annotated. `specHead` names that class by a case on every term former, with no default case, so a new former has to be placed in or out of it, and a new typing rule has to keep the theorem for the module to check. The per-former lemmas (`no-run-nat`, `no-evid-nu`, `no-run-pathP`, `no-evid-pathP`, `no-run-ivl`, `no-evid-ivl`, …) are instances of it.

The declarative judgment `⊨` states the same head fact (`no-spec-head-⊨`, and `no-run-spec-⊨` and `no-evid-spec-⊨` for the two modes) and the same definition table (`def-allowed-⊨`, and `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, `no-evid-def-in-run-⊨`). `no-erased-var-⊨` says an erased variable has no derivation outside spec. `at-mode-⊨` says a spec head in a position that `AtMode` lists has no derivation outside spec. The constructors of `AtMode` list immediate subterm positions that every rule typing the enclosing term types at the mode of the conclusion: the body of a λ, the predecessor of `suc`, the function of an application, the body of an annotation, either component of a pair, the scrutinee and the body of `let`, the body of a rewrite, the scrutinee, the zero, and the step of a `Nat` match, the scrutinee of an `Empty` match, the scrutinee and the branch of a `Unit` match, the scrutinee of a data match, the seed of an unfold, the scrutinee of `uncons`, an operand of an F32 operator, the body of a path abstraction, and both sides of a path application. Other premises of `⊨⁰` are typed at the mode of the conclusion under some rules and are not `AtMode` positions, such as the argument of an affine or reuse application, the equation of a rewrite in evidence, the function of an inferred unfold, the arm of a data match that is not skipped, and an affine or reuse constructor field. A new rule of `⊨⁰` needs a `no-spec-head-⊨⁰` clause. A new position added to `AtMode` needs an `AtMode` constructor and an `at-mode-⊨⁰` clause.

On the fragment `check-sound` covers, which is `Muro.Frag` (ν, unfold, and uncons are in it, F32 scalars and nullary `WBool` are in it, and `I64`, `Tensor`, and the other words are outside), `infer-frag` and `check-frag` say `infer′` and `check′` of a spec head fail outside spec. `infer-def-wall` and `check-def-wall` are that refusal for a definition the mode table forbids. `infer-erased` and `check-erased` are that refusal for an erased variable. `infer-lam-shape`, `infer-su-shape`, `infer-pair-left`, and `check-su-shape` are one step into a same-mode position: a λ, a successor, or the left of a pair, whose immediate subterm is a spec head. `infer-i64`, `check-i64`, `infer-tensor`, and `check-tensor` are the head refusal for `I64` and `Tensor`, which sit outside that fragment. A new fragment constructor extends `specShape-of`. A new spec head extends `infer-shape` and `check-shape`. A new term constructor extends `ctorSpine-spec`.

On the inductive judgment, identity has one introduction, `refl`, and it has no `run` checking derivation (`no-run-rfl` in `Muro.Wall`). Dependent paths `{a ≡ b : (i : I) → A}` and the interval `I` obey the same wall: `I` is the interval sort and not a type (`I : Type`, `Π (i : I) → A`, `λ (-i : I) → t`, `{i0 ≡ i1 : I}`, `{A ≡ B : (_ : I) → Type}`, data fields of type `I`, and `I` as a λ codomain or pair component are refused; `no-lam-ivl`, `no-pair-ivl-l`, `no-pair-ivl-r`, and `no-pathP-typ` in `Muro.Wall`), and path abstraction `λ (i : I) → t`, path application `p @ r`, Cartesian coercion `coe`, homogeneous composition `hcom`, propositional truncation terms `tinc`, `tsquash`, `trec`, set-quotient terms `qcls`, `qeq`, `qsquash`, `qind`, discrete `Nat` path disjointness `pdiscr`, and interval endpoints `i0` and `i1` have no `run` derivation (`no-run-plam`, `no-run-papp`, `no-run-coe`, `no-run-hcom`, `no-run-tinc`, `no-run-tsquash`, `no-run-trec`, `no-run-qcls`, `no-run-qeq`, `no-run-qsquash`, `no-run-qind`, `no-run-pdiscr`, `no-run-i0`, `no-run-i1` in `Muro.Wall`). Whether a proof reaches emitted code is the trust note at the top of this page. Pass a proof to a `run` function as an erased argument, `(- e : {a ≡ b : A})` or `(- p : {a ≡ b : (_ : I) → A})`: it is checked in spec and not emitted. That argument may be evidence that does not depend on an axiom. A `run` whose dependencies reach an axiom is refused, including when the axiom is reached only through an erased argument, and that run is not emitted. What that check prints is [Axioms](#axioms). An absurd branch (`matchEmpty`) may still have an identity or path type, since it never runs.

A `run` definition has a run type, used or not: the codomains of its Π, each side of a product, and the body of a ν are data, `Nat`, `Unit`, `Empty`, machine numbers, or names that reduce to one of those. `def e : run {0 ≡ 0 : Nat}` is refused at its type, `e type: no promotion: a run definition has a spec type`. Π domains are not read there; a run variable of a spec type is refused where it is used.

## Axioms

An axiom is a declaration with a type and no body. The tag is `evidence`. It does not reduce. Other evidence may use it, and a spec may mention it. Classical principles stay in evidence and spec. They do not sit in a `run`'s dependency cone. `std:classical.muro` declares excluded middle. See [Library](library.md#classicalmuro).

`mix muro.check` prints one line for each definition the entry file reaches that depends on an axiom, other than a `run` or a `run internal`. The entry file reaches every definition it declares, and every definition mentioned from one it reaches. An imported definition that chain does not mention is not a line. Lines are in book order. Several axioms on one line are separated by `, `, in the order those axioms are declared. Checking `lib/muro/std/classical.muro` prints `dne: depends on classical.LEM`. A reached `spec` or `evidence` is a line, and the check still succeeds.

A `run` or a `run internal` that reaches an axiom is not one of those lines. The check refuses the book, and that run is not emitted. The error names the run. One refusal the checker emits is:

```
bad: a run depends on hidden.LEM
```

That is `def bad : run internal Nat := LEM` in a file named `hidden.muro`. A `run` reached only through an erased argument is the same kind of refusal (`bad: a run depends on Classical.LEM`). A `run` in an imported book that reaches an axiom refuses the book even when the entry file does not mention that run. The checker does not print a depends-line for the run.

A contract is not an axiom and not `LEM`. It is not an evidence term. Declaring one does not emit an axiom, and a `run` that reaches an axiom is still refused when the book also declares a contract. A formula that holds and says `relies idempotent init`, `relies in order`, or `relies dense` prints `<name>: depends on contract <entry>`. That line is not an axiom line. The contract is [State machines](fsm.md#an-external-contract).

## What is checked in spec

Even inside a `run` or `evidence` term, some positions are spec:

- Erased Π-arguments (`(- x : A)`).
- The two sides of an identity `{a ≡ b : A}`, and the sort `A`.
- The fiber `A` (under `i : I`) and the two endpoints `a`, `b` of a path `{a ≡ b : (i : I) → A}`.
- The predecessor endpoint `b` of `pdiscr b p` (`p : {0 ≡ suc b : (_ : I) → Nat}`).

Arguments at a **call site of an evidence definition** are not spec, but their uses do not count. Instantiating a theorem does not consume affine resources: inside an evidence term, the argument of an application whose head is an evidence definition is checked in `evidence` like any other argument, and its uses are then discarded. Before 0.3.0 the argument was checked in `spec`, so a spec variable could be handed to a theorem from evidence; it cannot now.

Local affine binders in an evidence λ still fail if you use them twice. Evidence pays the same affinity tax as run. It is not a free ride.

## Why the wall is the language

A type is not a proof. A proof is not a program.

If a spec could become evidence, you could treat `IsEven` as if it were a theorem. If evidence could become run, you could compile `half_ok` and run the proof. The inductive judgment refuses a spec-headed subject, a spec definition in evidence or a run, an evidence definition in a run, and `refl` in a run (`Muro.Wall`). The declarative judgment refuses a spec-headed subject and a definition the mode table marks no (`Muro.Wall.Mode`). The checker refuses a spec head outside spec on the fragment `check-sound` covers (`infer-frag`, `check-frag`). The emitter also drops spec and evidence. That drop is trusted and tested, not the wall theorem. Emit's fallback for a non-run fragment is `raise "erased term"`.

The judgement and the emitter are separate.

- In the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence, `no-spec-def-in-run` forbids a spec definition in a run, and `no-evid-def-in-run` forbids an evidence definition in a run. `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no spec-headed subject. On the declarative judgment the same facts are `no-spec-head-⊨`, `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, `no-evid-def-in-run-⊨`, and `no-erased-var-⊨`, and `at-mode-⊨` is a spec head in a position listed by `AtMode`. On the fragment `check-sound` covers, `infer-frag` and `check-frag` say the checker refuses a spec head outside spec.
- Emit omits spec and evidence by construction and by tests. That step is trusted. It is not those theorems, and it is not verified compilation.
- **Run** is checked, then becomes the host image. After the proved fragment, tests and trust take over.

Next: [Terms](language.md).
