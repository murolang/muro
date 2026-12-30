---
title: Mutation
slug: mutate
order: 23
summary: mix muro.mutate reports which evidence fails or still checks when run or model evidence definitions change.
---

# Mutation

`mix muro.mutate path.muro` changes each `run` definition in small, type-preserving ways and checks the book again. A killed mutant names the evidence that now fails. A survivor is a change every re-checked evidence definition still accepts. Pass `--evidence` to opt into mutating `evidence` definitions that act as computational models or specifications (such as transition functions, abstractions, reward tables, or stream models) and report, per mutated definition, which dependent theorems break and which still check (flagging potential vacuity). The report names evidence in the book. It does not name Agda metatheorems. The page for the command is this one.

```
mix muro.mutate path.muro
mix muro.mutate path.muro --only half
mix muro.mutate path.muro --only half --only plus --json
mix muro.mutate path.muro --evidence
mix muro.mutate path.muro --evidence --only absMove --max-mutants 50
mix muro.mutate path.muro --evidence --only absMove --only policy --json
mix muro.mutate path.muro --max-survivors 0
mix muro.mutate path.muro --fuel 2000 --max-mutants-per-def 100
```

The path is required. The book is the one `Muro.Load.file/2` checks, with the visible prelude behind it. Without `--evidence`, evidence, spec, data, and session entries are left as written, prelude definitions are left as written, and `run` and `run internal` definitions are mutated.

## Evidence model mode (`--evidence`)

Muro books often define erased mathematical models or specifications in `evidence` mode (for example an abstract transition function `AbsState -> Action -> AbsState`, a reward map `AbsState -> Nat`, a quotient projection `AbsState -> QState`, or a coinductive return stream `Stream Nat`) alongside theorems proved about them (also in `evidence` mode, returning identity types, `Le`, `Dom`, `InBox`, `Always`, `Bisim`, `PathP`, `Empty`, `Unit`, or products of propositions).

When `--evidence` is set:

- Without `--only`, `mix muro.mutate` mutates every entry-file `evidence` definition whose codomain (after peeling `Pi` binders and expanding `spec` type aliases) is a computational value type (`Nat`, machine words, `Atom`, `String`, `Bytes`, `Slice`, non-propositional `data` types including indexed value containers such as `Vec` and finite ordinals such as `Fin`, products of value types, or `Stream` of a value type). Axioms, params, propositional theorems (including transitive proposition-carrying `data`, polymorphic wrappers over propositions, and indexed inductive predicates), and imported library definitions are skipped.
- With `--only NAME`, both `run` definitions and model/specification `evidence` definitions are accepted (whether declared in the entry file or imported). Naming a propositional theorem/proof definition is refused with an error.
- Extended mutation operators (`perturb_num` and `redirect_target`, plus constructor-argument mutation in result position and `unfold` transition redirection) are enabled, and duplicate candidate bodies per definition are deduplicated.
- A per-run cap (`--max-mutants`, default `200`) and a per-mutant wall-clock timeout (`--timeout-ms`, default `30000`) apply unless overridden.
- The report prints a per-definition theorem breakdown that separates direct theorem breaks, transitive theorem breaks (a theorem whose own body checked only by assuming an upstream lemma's signature, where that upstream lemma failed on the same mutant), theorems that still checked cleanly on every valid non-equivalent mutant (flagged as potential vacuity), uncertain theorems (affected by `out_of_fuel` or `timeout`), and untested theorems (when no valid non-equivalent mutant ran).

## Outcomes

Each mutant is classified with `Muro.Check`, the same checker `mix muro.check` runs.

| Outcome | Meaning |
| --- | --- |
| `killed` | A re-checked definition fails, and the failure is a real error. `killed_by` names each one, in book order, with its location. |
| `equivalent` | The mutant body and the original body convert, as closed terms, within the fuel. |
| `surviving` | The mutant type-checks, conversion with the original fails within the fuel, and every re-checked definition checks. |
| `out_of_fuel` | The checker gave up reducing. The summary counts this on its own. |
| `timeout` | Classification exceeded `--timeout-ms`. The worker task is stopped and the mutant is counted on its own, never as a kill or a survivor. |
| `discarded` | The mutant itself is ill-typed or invalid. The text report splits `type` and `termination`. JSON records `discarded` (with `discard_reason` in extended JSON). |

A type discard is a mutant `check_def` rejects for a reason other than fuel and other than the termination and structural messages below. An ill-scoped arm, an unknown name, and an affine variable used twice are type discards. A termination discard is one of: `recursive call does not descend on a smaller argument`, `unguarded recursive call`, `recursive definition must be applied to its arguments`, `unfold body must be a pair`, `ν value calls its own block outside an unfold`, `not strictly positive`, `ν body is not a product`, `bare ν is not a stream`.

Fuel exhaustion while checking the mutant itself, or while re-checking a depending definition and no depending definition has failed for another reason, is `out_of_fuel`. Exceeding `--timeout-ms` is `timeout`. Neither `out_of_fuel`, `timeout`, nor `discarded` counts as a theorem detecting a change or as a vacuous survivor. A real failure on any depending definition is a kill, including when another definition in the same mutant ran out of fuel.

## Equivalence by conversion

Before the book is re-checked, the two closed bodies are compared with `Muro.Check.conv/4` against the original book, so a recursive name still unfolds to the original. `:ok` is `equivalent`, and the depending definitions are not re-checked.

When that comparison runs out of fuel, the mutant stays eligible to be killed or to survive. The fallback below stays unused. When conversion fails for another reason, branches are paired by constructor name and arity, and conversion is asked again on the paired bodies, including under lambdas and applications. A body-only arm swap keeps each constructor in its original position, so the first comparison decides two arms that compute the same value (`plus 0 0` and `0`).

## What is re-checked

A mutant of `f` is checked together with every definition that mentions `f`, then every definition that mentions one of those, in book order. `f` itself is checked as the mutant. A theorem that does not mention `f`, directly or through another definition, is left unchecked.

In default `run` mode, the text report prints one line per mutated definition:

```
half: re-checked 1 of 5 evidence definitions
```

`N` is the evidence definitions in that dependency set. `M` is every evidence definition in the checked book, including the visible prelude. An equivalent mutant skips the re-check work. The line still reports the dependency count. Data and run definitions in the set are re-checked too, and they can kill the mutant. They are absent from `N` and `M`.

With `--evidence`, each mutated definition also prints a summary of mutant counts and dependent theorem outcomes (counting only propositional theorem definitions in the dependency set, excluding helper computational models):

```
stepModel (evidence): re-checked 3 of 25 evidence definitions (3 theorems)
  mutants: 23 selected of 23, valid 23 (killed 7, surviving 16), equivalent 0, invalid 0 (type 0, termination 0), out_of_fuel 0, timeout 0
  theorems broken directly (1): meaningful-step-go (7/23)
  theorems broken transitively (1): meaningful-via-lemma (via meaningful-step-go, 7/23)
  theorems still checking (1, potential vacuity): vacuous-refl
```

## Operators

Candidates are enumerated in a fixed order: file order of mutated definitions, then a pre-order walk of the body, then the operators at that node in the order below. The id is `<name>#<n>`, starting at 1 for each definition, and a discarded mutant keeps its number. The same file produces the same text and the same JSON. Mutants are classified concurrently. The order of the report is the enumeration order.

A candidate whose body is the original body is skipped.

1. `swap_arms`. Swap the bodies of two `match` arms when the motive, instantiated at each constructor, converts. Constructor names and binders stay in declaration order. Fuel on that comparison skips the pair.
2. `replace_ctor`. In result position, replace a constructor with another constructor of the same type. `0` and `suc` replace each other. A data constructor is replaced by the other constructors of its type, in declaration order. Each field is filled from in-scope variables of that field's type, outermost first, then from nullary inhabitants (`0`, `tt`, a nullary constructor). With `--evidence`, `replace_ctor` also descends through `spec` type aliases, pair results, and constructor arguments inside constructor results. A filling equal to the original term is skipped.
3. `replace_var`. Replace a variable in a computational position (a scrutinee, an argument, a body) with another in-scope variable of the same type, outermost first, then a nullary inhabitant. Motives and binder domains are left unchanged.
4. `replace_call`. At a maximal call of a definition, replace the head with another eligible definition of the same type declared earlier. For a `run` definition, only earlier `run` definitions (visible prelude first, then earlier file definitions) are eligible. For an `evidence` definition, earlier `run` and model `evidence` definitions are eligible. The arguments stay. Fuel on the type comparison skips the candidate.
5. `replace_rec_arm`. The first arm whose body does not mention the definition, or another definition in its mutual block, is the base. Each arm that does mention the block takes that base body.
6. `swap_args`. At a maximal call, swap two arguments when the arguments differ, their domains convert, and neither domain mentions an earlier argument.
7. `perturb_num` (enabled with `--evidence`). Perturb numeric literals in computational positions: a positive `Nat` literal `n` tries `n - 1`, `n + 1`, and `0` (for `n > 1`), and `0` in non-result argument positions tries `1`; unsigned word literals and two's-complement signed `I64` literals try `n - 1`, `n + 1` (respecting type bounds), and `0`; `F32` literals try `0.0` and `1.0`.
8. `redirect_target` (enabled with `--evidence`). Redirect transition targets in two ways:
   - At a `match`, replace one arm's result with another arm's direct (non-`match`) target when the motive converts and the donor body uses no binders missing from the target arm, leaving the donor arm intact.
   - At a non-constructor result expression whose expected type matches an in-scope state variable (including pair results such as `State x Nat` and `unfold` next-state expressions), replace the transition call with an in-scope variable of that state type (self-loop) or a nullary constructor of that state type.

A mutant that does not type-check as the original did is discarded and counted on that operator.

## Caps, truncation, and determinism

- `--max-mutants-per-def N` caps candidates per definition (default `100`, `Muro.Mutate.default_max_mutants/0`; `0` is allowed). In default `run` mode, candidates are taken in pre-order prefix order and the original compact text and JSON output stay unchanged. With `--evidence`, when a definition's final quota (under `--max-mutants-per-def` or after `--max-mutants` distribution) is smaller than its candidate count, selection uses a deterministic two-level round-robin across operators and distinct source locations so every operator and branch is represented, then restores enumeration order.
- `--max-mutants N` caps total candidates across the whole run (default `200`, `Muro.Mutate.default_max_mutants_per_run/0`, when `--evidence` is set; omitted/unlimited in default `run` mode). When total candidates exceed `N`, quotas are distributed via deterministic round-robin across definitions so no single definition starves the rest, and under `--evidence` each definition is stratified to its final quota.
- In extended mode (when `--evidence`, `--max-mutants`, or `--timeout-ms` is set), whenever either cap drops candidates, the text report prints a `truncated: selected X of Y candidates (...)` line and extended JSON includes `"truncation":{"truncated":true,...}` reporting the full candidate count.

## Flags and exit codes

| Flag | Meaning |
| --- | --- |
| `--only name` | Mutate this definition. Repeat the flag for more than one. Without `--evidence`, must be a `run` definition; with `--evidence`, may be a `run` or model `evidence` definition. The report stays in file order. |
| `--evidence` | Opt into mutating model/specification `evidence` definitions, enable extended operators, per-run cap, timeout, and per-definition theorem reporting. |
| `--max-mutants-per-def N` | Stop after `N` candidates of each definition. Default `100`. `0` prints the header and no mutants. |
| `--max-mutants N` | Cap total candidates across the run with deterministic round-robin selection. Default `200` with `--evidence`, unlimited otherwise. |
| `--timeout-ms N` | Per-mutant wall-clock timeout in milliseconds. Default `30000` with `--evidence`, unlimited otherwise. |
| `--max-survivors N` | After the report, exit 1 when more than `N` mutants survive. Omitted, survivors do not change the exit code. |
| `--fuel N` | The checker's fuel for the original check and for every mutant. Default `Muro.Check.default_fuel/0` (`2000`). |
| `--json` | Print the JSON object below. The text header is omitted. |

Exit `0` means the book checked and survivors are within the limit. Exit `1` means survivors exceed `--max-survivors`. The report is printed first, and the error line is `N survivors exceed --max-survivors M`. Exit `2` means the original book does not check. The version line and the checker errors are printed, then `refusing to mutate a book that does not check`. `--json` does not change that refusal. An unknown flag, a missing path, a non-positive `--fuel` or `--timeout-ms`, a negative cap, or a disallowed `--only` name raises, which is exit 1 from Mix.

## JSON

`--json` prints one object. Keys stay in this order. `discarded` mutants stay in `mutants`, with `killed_by` an empty array.

In default `run` mode (without `--evidence`, `--max-mutants`, or `--timeout-ms`), the object keeps its compact four-key shape:

```json
{
  "book": "examples/half_ok.muro",
  "version": "0.29.48",
  "summary": {
    "killed": 5,
    "surviving": 1,
    "equivalent": 0,
    "out_of_fuel": 0,
    "discarded": 11
  },
  "mutants": [
    {
      "id": "half#12",
      "def": "half",
      "operator": "replace_ctor",
      "location": "examples/half_ok.muro:25:18",
      "before": "0",
      "after": "suc(0)",
      "outcome": "surviving",
      "killed_by": []
    }
  ]
}
```

With `--evidence` (or when `--max-mutants` or `--timeout-ms` is set), `"summary"` also includes `"timeout"`, and the object adds `"truncation"` and `"defs"` (recording `broken_directly`, `broken_via`, `surviving_theorems`, `uncertain_theorems`, and `untested_theorems` per mutated definition), while discarded mutants include `"discard_reason"` (`"type"` or `"termination"`).

A kill fills `killed_by` with `{"name": "half_ok", "location": "examples/half_ok.muro:37:1"}` objects. `location` on a kill is the definition's location.

`book` is the path given on the command line. `version` is the application spec. `location` is `file:line:col` relative to the current directory. `before` and `after` are one line each, printed by `Muro.Print` on the de Bruijn term. The printer emits the object on one line, with no space after `:` or `,`.

The text report starts with `Muro v` and the version, the book path, an optional `truncated:` line, one re-check line (plus theorem breakdown under `--evidence`) per mutated definition, the summary counts, a discard line for each active operator, then one block per mutant: the id, the operator, the location, the outcome, a `by <name> at <location>` line for each kill, and the before and after lines.
