---
title: Core Erlang semantics
slug: core-erlang
order: 39
summary: A Muro semantics of the Core Erlang subset the BEAM lowering accepts, and the fragment agreement between evaluation and the Muro model of that lowering.
---

# Core Erlang semantics

`core-erlang/book.muro` is a semantics of the Core Erlang subset that [BEAM lowering](beam.md) accepts. `mix muro.check core-erlang/book.muro` checks the whole directory. The books are:

- `core-erlang/value.muro` imports `lib/muro/beam/runtime.muro` and defines environments. Index 0 is the most recently bound value. An unbound index is `b_err "unbound"`.
- `core-erlang/fragment.muro` is the pure expression fragment and the checked agreement `lower_agrees`.
- `core-erlang/semantics.muro` is the fuel-bounded evaluator, pattern matching, local calls, and one gen_server step.
- `core-erlang/book.muro` imports the semantics.

Values are `BVal` from the BEAM runtime, so a value here is the same value a lowered book evaluates. The import does not change the lowering.

The intended reference for a wider semantics is the ELTE Core Erlang Formalization. This page is the first cut of that work: the subset on the BEAM lowering page, written so `muro check` accepts it. It does not claim to be that formalization.

## What is proved

`lower_agrees` is evidence, with no axiom and no hole:

```
Π (e : SExpr) → Π (+ env : Env) →
  {seval e env ≡ sinterp (slower e) env : BVal}
```

For every fragment expression and every environment, big-step evaluation equals interpretation of the lowered term.

`SExpr` is integers, atoms, `[]`, variables, cons, tuples, the empty map, one-variable `let`, sequencing (`do`), the guard error trap, and the pure first-order BIF allowlist (including `:erlang` `++`/`--` and the first-order `:lists` and `Enum` operations). `slower` compiles that expression to `LTerm`. `sinterp` evaluates `LTerm`. Both sides call the same `b_*` operations the BEAM lowering calls for those forms:

- a literal is `b_int`, `b_atom`, or `b_nil`
- a variable is `env_get`
- cons is `b_mk_cons`, including an improper tail
- a tuple is `b_mk_tuple` of a cons spine
- the empty map is `b_map b_nil`
- one-variable `let` and `seq` are `b_bind`
- a guard `try` that returns the value or `'false'` is `b_catch_false`
- each unary, binary, and ternary BIF in the allowlist is the `b_*` operation named on the BEAM lowering page

`Elixir.Map` keeps the map in the first argument at the call and passes it where the `b_*` operation expects it. `Map.get/2` is `b_map_get3` with default atom `nil`, so a missing key is that atom. `maps:get/2` and `erlang:map_get/2` are `b_map_get2` and are `badkey`. `==` and `=:=` are both `b_op_eq`. `/=` and `=/=` are both `b_op_neq`. `is_number/1` is `b_is_int`. `Enum.__in__/2` (emitted by Elixir 1.20 for `x in xs`) is `b_enum_in` taking `(element, enumerable)`.

`let` and `seq` need one lemma, because the two continuations are not the same λ:

```
Π (+ v : BVal) →
Π (k1 : Π (+ x : BVal) → BVal) →
Π (k2 : Π (+ x : BVal) → BVal) →
Π (eqk : Π (+ x : BVal) → {k1 x ≡ k2 x : BVal}) →
  {b_bind v k1 ≡ b_bind v k2 : BVal}
```

`bind_cong` proves that by matching every `BVal` constructor (including opaque `b_ref` and `b_pid`). On a value, `b_bind` sends the value to the continuation, and `eqk` is the goal. On `b_err`, both sides are that error, and the proof is `refl`.

Closed equations check by `refl`: `1 + 2` is `3`, `let` of `1` in `var 0 + 2` is `3`, `try` of `1 div 0` is the atom `false`, `is_pid` on `b_pid` is `true`, `is_reference` on `b_ref` is `true`, `is_tuple` on `b_pid` is `false`, `lists:reverse/1` reverses a list and yields `badarg` on `[1, 2 | 3]`, `lists:member/2` checks membership, `Enum.sum/1` sums a list, `Enum.__in__/2` checks membership with `(element, enumerable)` order, `Enum.at/3` handles negative indices and defaults, `Enum.concat/2` on `%{}` and `[1 | 2]` yields `function_clause`, `Enum.count/1` returns `unsupported_enumerable` on a struct map (`%{__struct__: mod}` with atom `mod`) while treating a non-atom `:__struct__` map as a plain map, and `c_fail "badstruct"` yields `b_err "badstruct"`.

`slower` is a Muro function with the same shape as that fragment of the expression lowering. It is not the Elixir function `Muro.Beam.Lower`.

## What is not proved

The correspondence with the Elixir lowering is the following claim. It is not an evidence definition. The book has no axiom and no hole for it.

Let a module be one that `Muro.Beam.Lower` accepts from the subset on the BEAM lowering page. Read its callbacks and local helpers as a `Mod` of `CTerm`, with the indices below. Let `fuel` be large enough that evaluation does not return `b_err "out of fuel"`.

For each such body `e` and each environment of closed `BVal`s that the lowering would bind, `ceval fuel mod e env` equals the `BVal` that `Muro.Check.normalize/3` returns for the Muro term the lowering emits for `e`.

For one mailbox that is already in arrival order, `gs_init` and `gs_step` equal the init step and the one callback step the explorer runs on that queue. The clause index and the source `file:line` stay in the Elixir clause table. They are not part of `GStep`.

That claim is unchecked. Case, patterns, aliases, multi-variable `let`, multi-value `case`, local calls, `match_fail`, field read, and gen_server dispatch are evaluated by `ceval` and `gs_step`. They are outside `lower_agrees`. Higher-order `lists` and `Enum` calls (with static pure function arguments) are lowered by `Muro.Beam.Lower` using the runtime models in `lib/muro/beam/runtime.muro` and tested against the BEAM VM, and stay outside both `lower_agrees` and `ceval`.

Nothing here proves this semantics, or the Elixir lowering, against the ELTE Core Erlang Formalization or against BEAM execution. The ExUnit agreement tests on the BEAM lowering page remain tests.

## Evaluator

`ceval` takes a fuel `Nat`, a module, a term, and an environment, and returns `BVal`. Fuel `0` is `b_err "out of fuel"`. Every recursive call passes the predecessor. `b_err "out of fuel"` is that bound. It is not a Core Erlang exception.

A term that is a pattern constructor in expression position is `b_err "bad_expr"`. A term that is an expression constructor in pattern position is `p_err "bad_pat"`.

### Expressions

- Literals, variables, cons, tuples, and the empty map are the fragment operations.
- A map literal or a map update is the empty map, then `t_map_put` (`b_map_put`) or `t_map_exact` (`b_map_update_exact`). A non-map base is `b_err "badmap"`. The compiler-generated map update guard is this update.
- One-variable `let` and `seq` are `b_bind`. An error skips the continuation.
- Multi-variable `let` evaluates the right-hand side, requires a tuple, and binds the elements left to right. The last element is index 0. A non-tuple is `b_err "badmatch"`. An error is that error.
- A values expression of no elements is `b_nil`. One element is that element. Two or more elements are one tuple. That is how the lowering compiles a values expression.
- `c_try` uses `catch_guard` (`b_catch_false` in the fuel-free fragment). A guard exception other than signed overflow and the fuel bound becomes the atom `false`. `b_err "overflow"` and `b_err "out of fuel"` stay as errors so a later clause cannot run after overflow or fuel exhaustion.
- `c_fail` is `b_err` of the tag. The tags used for compiler-generated fallbacks are `case_clause`, `badmatch`, `if_clause`, `function_clause`, `badmap`, `badkey`, `badrecord`, `badstruct`, `cond_clause`, and `badbool`. `badbool` and `badstruct` are those tags. The semantics does not rebuild the `{badbool, Op, V}` or `{badstruct, Mod, V}` tuples.
- `c_field` is `b_map_get2` of the field atom and the target. That is the Elixir field read, including a plain struct, across Elixir 1.18 (two-clause `no_parens_remote` ending in `badkey`, or direct `badkey`) and Elixir 1.20 (three-clause `no_parens_remote`). A non-map is `b_err "badmap"`. A missing field is `b_err "badkey"`. (On Elixir 1.18, a non-map dot access raises `badkey` rather than `badmap`; both compiler shapes lower to `b_map_get2` here.)
- A local call evaluates the argument spine, binds it from an empty environment left to right so the last argument is index 0, and evaluates the body of the matching name and arity. A missing function is `b_err "undef"`. A non-list spine is `b_err "bad_args"`. The call spends fuel. A helper that does not finish inside the fuel is `b_err "out of fuel"`. The lowering's structural recursion check on the emitted Muro is a separate check.

A plain Elixir struct is a map whose key `__struct__` is the module atom. There is no separate struct constructor.

### Case, patterns, and guards

`c_case` evaluates one scrutinee and tries the clauses. An error scrutinee is that error, and no clause runs. `c_if` is a case of no scrutinee. Its patterns are `c_pempty`, and the error when every clause fails is `if_clause`.

`c_mcase` evaluates a list of scrutinees to a cons list, left to right, and each clause pattern is a spine (`c_pspine`, ended by `c_pend`). The list of values is not a tuple, so a tuple pattern does not match it. A values expression of two or more elements is a tuple, and `c_case` on that tuple is a different term. The Elixir lowering matches each scrutinee against each pattern on its own. `c_mcase` is that list. The agreement of `c_mcase` with the lowering is part of the unchecked claim above.

Patterns:

- `c_pwild` matches and binds nothing.
- `c_pvar` binds the scrutinee at index 0.
- `c_palias` binds the scrutinee, then matches the inner pattern in that extended environment. Inner bindings are the nearer indices. The alias itself is the deeper binding.
- Integer and atom patterns use `b_eq`.
- `[]`, cons, and tuples follow the value. Cons matches an improper tail. Tuple elements bind left to right, and the last element's bindings are the nearer indices.
- A map pattern looks each key up with `b_kv_find`. A missing key fails the clause. Extra keys still match. This is subset lookup. ELTE's `PMap` matches the whole entry list pairwise, and this page does not.
- A map pattern key is a literal `BVal` in the term. The lowering refuses a key that is not a source literal. A key expression is not evaluated here.
- A non-map scrutinee fails a map pattern and the next clause runs. `badmap` is a later `c_fail`, when the compiler emitted that fallback.

A guard is an expression in the environment the pattern built. The atom `true` passes. Any other `BVal` that `b_is_true` rejects fails the clause, and the next clause runs. `b_err "overflow"` aborts the case as `b_err "overflow"`, and a later clause does not run. `b_err "out of fuel"` aborts the same way, so a later clause cannot succeed after the fuel bound. A guard may be a `let`, a `c_try`, or a boolean `case`. Short-circuit `and` / `or` / `andalso` / `orelse` is that `case`: the branch that is not selected is not evaluated.

Clauses are tried in order. The end of the list is `c_noclause`, which is `b_err` of its tag. A multi-clause function head is one function whose body is a `case` on its arguments, ending in `function_clause`.

### One mailbox step

`gs_init` evaluates `init/1` with the argument at index 0. The result must be a 2-tuple whose first element is the atom `ok`. Success is `g_noreply` of the state and an empty mailbox. Any other shape is `g_err "bad_return"`. An error result is `g_err` of that message.

`gs_step` on an empty mailbox is `g_idle` of the state. A `call` evaluates `handle_call/3` with the message at index 2, the client name atom at index 1, and the state at index 0. The result must be a 3-tuple atom `reply`, reply, state, and the step is `g_reply`. A `cast` evaluates `handle_cast/2` with the message at index 1 and the state at index 0. The result must be a 2-tuple atom `noreply`, state, and the step is `g_noreply`. In this pure single-mailbox cut, index 1 is that client-name atom (the full lowering models the caller PID from `From` and refuses the reply tag).

`post` appends one message at the tail. `gs_cont` takes the state and the remaining mailbox from `g_reply` or `g_noreply` and steps again.

Closed equations check a counter by `refl`: init of `1` is state `1`; cast `inc` from `1` is state `2`; call `get` from `2` replies `2` and keeps state `2`; a queue of cast `inc` then call `get`, from state `0`, replies `1` with state `1`. The call body in that module replies with the state. It does not read the message.

### The interleaving explorer

`Muro.Beam.Explorer` searches configurations `{server_state, mailbox, clients}` by bounded breadth-first search. Any ready client may cast or call, calls block until the reply, arrival order is per-sender FIFO, and cross-sender interleavings are the search. That search is not a definition in this book. One already-ordered mailbox fits this cut. The search over client schedules does not.

Clause indices, source locations, `expect`, `invariant`, and `ensures` stay with the explorer.

## Differences from ELTE and from the lowering

- Integers are checked `I64`. Overflow is `b_err "overflow"`. ELTE's integers are `Z`. The lowering has the same `I64` rule.
- Map patterns are subset lookup. ELTE matches the entry list pairwise.
- Map update with a base map is in this semantics and in the lowering. ELTE's `EMap` is a fresh map.
- Pattern aliases are in this semantics and in the lowering. ELTE's `Pattern` has no alias.
- `==` and `=:=` are one operation, because this subset has no floats. The same is true of `/=` and `=/=`.
- Tuple-record field reads, updates (`setelement` and `badrecord`), and `is_record`/2 and `is_record`/3 are in the subset; Erlang native records (`-record #name{...}`) stay outside.
- First-order pure `:erlang` (`++`, `--`), `:lists`, and `Enum` operations are in `fragment.muro` and covered by `lower_agrees`. Higher-order `lists`/`Enum` calls (with static pure function arguments), struct maps (`%{__struct__: mod}` with atom `mod`) passed to `Enum`, and order-dependent `Enum` operations on non-empty plain maps (`b_err "unsupported_enumerable"`) are lowered by `Muro.Beam.Lower` and tested against the BEAM VM rather than modeled in `ceval`.
- `receive`, `letrec`, escaping/dynamic `fun`, expression `try`/`catch`, and every BIF outside the allowlist are outside this semantics, as they are outside the lowering.
- The fuel bound is extra. Core Erlang evaluation and the Elixir normalizer do not return `b_err "out of fuel"`.

## Check

```
mix muro.check core-erlang/book.muro
```

Success is `All terms check.` The fragment equations and the closed evaluator equations are part of that check.
