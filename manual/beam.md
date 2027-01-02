---
title: BEAM lowering
slug: beam
order: 38
summary: muro lower --from beam lowers compiled Erlang gen_server and Elixir GenServer modules from Core Erlang into Muro terms with arbitrary-precision integers and checks finite and unbounded client interleavings, state-space reduction, handle_info, terminate, timers, monitors, links, exits, client crashes, several servers, and quiescent code_change/3 hot upgrades under OTP mailbox semantics.
---

# BEAM lowering

`muro lower --from beam` reads compiled `.beam` files (Erlang `gen_server` or Elixir `GenServer`) as Core Erlang, lowers their callbacks into Muro terms with arbitrary-precision integers, checks the lowered book with `Muro.Check.check_sig/2`, and checks every reachable interleaving of a finite or unbounded client-behaviour spec (with optional symmetry and partial-order state-space reduction, and optional hot code upgrade via `code_change/3`) under OTP mailbox semantics. Sends, casts, `send_after` timers, `GenServer.call` from inside a callback, and process primitives (monitors, links, `trap_exit`, exits, `whereis`, `is_process_alive`) are data returned by the lowered term. The explorer applies them. A single pure server still explores as before. Several named servers, `handle_info/2`, `terminate/2`, timers, monitors, links, exits, and client crashes use the same mailbox and signal rules across processes.

```
muro lower --from beam FILE.beam ... --spec SPEC.exs [--check] [--fuel N] [--max-states N] [--reduction auto|symmetry|por|none]
muro lower --from beam V1.beam --to V2.beam --spec SPEC.exs [--check] [--reduction auto|symmetry|por|none]
muro lower --from beam FILE.beam ... --print-muro [--spec SPEC.exs] [--fuel N] [-o OUT.muro]
muro lower --from beam FILE.beam ... -o OUT.muro [--fuel N]
mix muro.lower --from beam FILE.beam ... --spec SPEC.exs [--reduction auto|symmetry|por|none]
mix muro.lower --from beam V1.beam --to V2.beam --spec SPEC.exs
```

This page is both the reference and the design memo for the BEAM front: input format, ELTE Core Erlang Formalization mapping, supported subset, accepted compiler-generated shapes, term mapping, client spec format, explorer semantics, refusal rules, trust boundary, and out-of-scope follow-ups.

## Input format

The front reads compiled `.beam` files through `:beam_lib.chunks(Beam, [:debug_info])` (passing the `.beam` path as a charlist), then calls `Backend.debug_info(:core_v1, Module, Data, [])` and verifies that the returned AST is a Core Erlang `c_module` (`:cerl.is_c_module/1`). All AST inspection uses the OTP `:cerl` API rather than matching raw AST tuples.

If `core_v1` is unavailable for a module (for example a stripped `.beam`, a legacy `raw_abstract_v1` chunk, or a backend returning `{:error, reason}`), the front refuses with a clear error naming the file and module. There is no fallback to `erlang_v1`.

This single Core Erlang path handles both Erlang (`erl_abstract_code`, compiled with `erlc +debug_info`) and Elixir (`elixir_erl`, compiled with `debug_info: true`):

- **Intended reference semantics:** the ELTE Core Erlang Formalization ([github.com/harp-project/Core-Erlang-Formalization](https://github.com/harp-project/Core-Erlang-Formalization), Rocq; Bereczky, Horpácsi, Thompson) defines a machine-checked semantics for a subset of Core Erlang. Reading the same Core Erlang syntax means a future proof can state that the lowering preserves meaning under that formalization. No proof relates this lowering to the ELTE formalization yet.
- **Desugared control flow:** Erlang macros, `if`, non-linear patterns, variable-exporting `case`, and Elixir macros (`use GenServer`, `defstruct`, pipes, `if`, `cond`, `and`, `or`, `&&`, `||`, `!`) are already lowered into Core Erlang `case`, `let`, `seq`, `values`, `call`, and `apply` forms before `core_v1` is read.
- **Erlang records:** a tuple record (`-record(st, {stock = 0}).`) is a tagged tuple. A constructor such as `#st{stock = N}` fills omitted fields from the record defaults and is that tuple. A record pattern in a clause head or in `case` is a tuple pattern: a failed head is `function_clause` or the next clause, and a `case` with no catch-all is `case_clause`. A field read (`S#st.stock`) and a record update (`S#st{stock = V}`, one field or several) are a `case` on that tuple. The update writes each field with `setelement`. The compiler-generated fallback is `primop 'match_fail'({'badrecord', S})`, accepted like the other `match_fail` tags and lowered to `b_err "badrecord"` (BEAM raises `{:badrecord, Term}`). A `match_fail` tagged `badrecord` that is not that compiler-generated clause is refused with `Erlang record field access or update (badrecord) is not supported`. `is_record/2` and `is_record/3` of a known tuple record lower to `erlang:is_record/3` with the tuple size, or stay as `erlang:is_record/2` or `/3` when the tag or the size is not a literal the compiler can rewrite. An integer size is true when the term is a tuple of that size whose first element is the tag. A size of `0` or less is false. A tag that is not an atom, or a size that is neither an integer nor an atom, is `badarg`. An atom size is the native-record test and is false for every term this front builds. A guard `is_record` that the compiler turns into a tuple pattern is that pattern. `#st.stock` used as an index is the integer field position (`element/2` with no record check). A native record (`-record #st{stock = 0}.`) is not a tuple. Construction and update are Core Erlang `record` forms, a field read is primop `record_field`, a pattern is a `record` pattern, and a native update is wrapped in `erlang:is_record/1` and primop `is_native_record`. Those are refused with a message that names native records. See #549.
- **Source locations (`file:line`):** Core Erlang annotations carry `{:file, File}`, line numbers (`N`, `{N, Col}`, `{:line, N}`), and line comments (`"%% Line N"` when present). The front resolves the current source file from the nearest `{:file, _}` annotation (falling back to the module's `'file'` attribute) and carries `file:line` into the clause table, refusals, and counterexample traces.
- **Skipping `use GenServer` defaults:** Elixir's `use GenServer` injects default implementations for `child_spec/1`, `code_change/3`, `terminate/2`, `handle_info/2`, `handle_cast/2`, and `handle_call/3` whose `c_fun` definition carries `{:file, ".../lib/elixir/lib/gen_server.ex"}` in its Core annotations (the Elixir standard-library source, or the installed `GenServer` source path), and injects a default `init/1` marked `:compiler_generated`. User-defined callbacks carry the user's own source file without `:compiler_generated`. A user file whose path ends in `lib/gen_server.ex` is not that standard-library file, so its `handle_call/3`, `handle_cast/2`, and `handle_info/2` are kept. The front skips injected boilerplate defaults in single-module lowering (and lowers `use GenServer`'s default `code_change/3` `{:ok, state}` when that module is an upgrade target without a user-defined `code_change/3`) while refusing any user-defined `handle_continue/2` or `format_status/1,2` in both `.erl` and `.ex` modules. User-defined `handle_info/2` and `terminate/2` are kept and checked. The injected default `handle_info/2` and `terminate/2` are still skipped; a message delivered to a server with no user `handle_info/2` is a violation (`no handle_info/2`), not a silent noreply.

## ELTE Core Erlang Formalization mapping

The ELTE Core Erlang Formalization (`src/BigStep/Syntax.v` and `src/Syntax.v`) is the intended reference semantics for this front. No proof relates the lowering to it yet.

### Core Erlang syntax accepted by this front

| Core Erlang (`cerl`) construct | Accepted form in this front | ELTE constructor (`src/BigStep/Syntax.v`) | Status relative to ELTE |
| --- | --- | --- | --- |
| `c_literal` (atom) | Atom literal (in patterns, guards, expressions) | `Atom` / `PLit` / `ELit` | In syntax and semantics |
| `c_literal` (integer) | Arbitrary-precision integer literal (`BInt`) | `Integer` / `PLit` / `ELit` | In syntax and semantics (`Z`); lowering agreement is tested rather than formally proved |
| `c_literal` (`[]`) | Empty list | `PNil` / `ENil` | In syntax and semantics |
| `c_literal` (compound list, tuple, map) | Closed constant list, tuple, or map decomposed recursively | `ECons`/`ETuple`/`EMap` (`PCons`/`PTuple`/`PMap`) | In syntax; map subset-pattern gap noted below |
| `c_var` (pattern) | Linear pattern variable | `PVar` | In syntax and semantics |
| `c_var` (expression) | Bound variable reference | `EVar` | In syntax and semantics |
| `c_var` (`c_fname`, callee of `c_apply` or static HO callback) | Local module function identifier `'f'/n` | `EFunId` | In syntax and semantics |
| `c_fun` (top-level or static pure HO callback) | Callback, reachable local helper, or pure inline anonymous function / closure passed statically to an allowlisted higher-order `lists`/`Enum` call (escaping, unused, or effectful `fun`s refused) | `EFun` / `TopLevelFunction` | In syntax and semantics (escaping `fun`s refused) |
| `c_cons` | List cell `[H \| T]` (pattern, guard, expression) | `PCons` / `ECons` | In syntax and semantics |
| `c_tuple` | Tuple `{E1, ..., En}` (pattern, guard, expression) | `PTuple` / `ETuple` | In syntax and semantics |
| `c_map` (empty base, literal) | Map literal `~{K1 => V1, ...}~` with literal keys | `EMap` | In syntax and semantics |
| `c_map` (pattern `:=`) | Map pattern `~{K1 := P1, ...}~` with literal keys | `PMap` | Tested only (ELTE `PMap` matches the full entry list pairwise rather than subset lookup) |
| `c_map` (update with base `M`) | Map update `~{K => V \| M}~` and `~{K := V \| M}~` with literal keys | None | Tested only (not in ELTE `EMap`) |
| `c_alias` (`Var = Pat`) | Pattern alias | None | Tested only (not in ELTE `Pattern`) |
| `c_values` | Value sequence `<E1, ..., En>` (case scrutinee or multi-var `let` RHS) | `EValues` | In syntax and semantics |
| `c_let` | Single- and multi-variable `let <V1, ...> = E1 in E2` | `ELet` | In syntax and semantics |
| `c_seq` | Sequencing `do E1 E2` | `ESeq` | In syntax and semantics |
| `c_case` | Pattern-matching `case E of <Pats> when G -> B ... end` | `ECase` | In syntax and semantics |
| `c_apply` (local `EFunId` only) | Local module helper call `apply 'f'/n(args)` (higher-order `apply` refused) | `EApp` | In syntax and semantics |
| `c_call` (pure allowlist) | Inter-module BIF / pure remote call `call M:F(args)` (including allowlisted first-order and higher-order `lists`/`Enum` calls, and `erlang:make_fun/3` as a static higher-order callback) | `ECall` | In syntax; per-BIF coverage listed below |
| `c_primop` (`'match_fail'` only) | Compiler-generated `primop 'match_fail'(Reason)` catch-all only | `EPrimOp` (`PMatchFail`) | In syntax and semantics (`src/BigStep/Auxiliaries.v`, `src/Auxiliaries.v`) |
| `c_try` (guard wrapper only) | Compiler-generated `try G of <Try> -> Try catch <T, R> -> 'false'` in guards only | `ETry` | In syntax and semantics (general `try` in expressions is refused) |
| `c_letrec` | Always refused (`receive`, comprehensions, general `letrec`) | `ELetRec` | Refused by this front |

### BIFs and constructs that are tested only

Checking ELTE's `src/BigStep/Auxiliaries.v`, `src/BigStep/ModuleAuxiliaries.v`, `src/BigStep/Helpers.v`, `src/Auxiliaries.v`, `src/Matching.v`, `src/SideEffects.v`, and `src/Interpreter/StepFunctions.v`:

- **BIFs covered by both `src/BigStep/Auxiliaries.v` and `src/Auxiliaries.v`:** `erlang`: `+`/1, `+`/2, `-`/1, `-`/2, `*`/2, `div`/2, `rem`/2, `abs`/1, `and`/2, `or`/2, `not`/1, `==`/2, `=:=`/2, `/=`/2, `=/=`/2, `<`/2, `=<`/2, `>`/2, `>=`/2, `is_number`/1, `is_integer`/1, `is_atom`/1, `is_boolean`/1, `length`/1, `tuple_size`/1, `hd`/1, `tl`/1, `element`/2, `setelement`/3, and `error`/1 (accepted here only inside recognized compiler-generated error branches), plus primop `match_fail`/1.
- **BIFs covered in `src/Auxiliaries.v` (FrameStack/Concurrent) only, not in `src/BigStep/Auxiliaries.v`:** `maps:get/2`, `maps:get/3`, `maps:put/3`. Treated as **tested only** with respect to `BigStep`.
- **Accepted BIFs outside ELTE (tested only):**
  - `erlang`: `min`/2, `max`/2, `xor`/2, `is_tuple`/1, `is_list`/1, `is_map`/1, `is_pid`/1, `is_reference`/1, `is_record`/2, `is_record`/3, `map_size`/1, `is_map_key`/2, `map_get`/2, `++`/2, `--`/2 (and `make_fun`/3 only when resolved statically as the function argument of an allowlisted higher-order `lists`/`Enum` call).
  - `maps`: `is_key`/2, `remove`/2, `size`/1.
  - `Map` (`Elixir.Map`): `get`/2, `get`/3, `put`/3, `has_key?`/2, `delete`/2.
  - `lists`: first-order `reverse`/1, `reverse`/2, `member`/2, `append`/2, `sum`/1, `last`/1, `nth`/2, `max`/1, `min`/1, `delete`/2; higher-order `foldl`/3, `foldr`/3, `map`/2, `filter`/2, `any`/2, `all`/2.
  - `Enum` (`Elixir.Enum`): first-order `sum`/1, `reverse`/1, `reverse`/2, `member?`/2, `__in__`/2, `count`/1, `empty?`/1, `min`/1, `max`/1, `concat`/2, `at`/2, `at`/3, `any?`/1, `all?`/1; higher-order `map`/2, `filter`/2, `reject`/2, `reduce`/2, `reduce`/3, `any?`/2, `all?`/2, `count`/2, `find`/2, `find`/3.
- **Accepted syntax and semantic differences outside ELTE (tested only):**
  - Pattern aliases (`c_alias`: `Var = Pat`), absent from ELTE `Pattern`.
  - Subset map pattern matching (`~{K := P}~` matching maps with extra keys); ELTE's `PMap` in `src/BigStep/Helpers.v` and `src/Matching.v` matches the full map entry list pairwise in order.
  - Map update expressions (`~{K => V | M}~` and `~{K := V | M}~`, with base map `M` and `:exact` key existence check); ELTE's `EMap` models only fresh map literals.
  - Compiler-generated Elixir dot/struct field access (both Elixir 1.20 3-clause `no_parens_remote` and Elixir 1.17-1.19 2-clause `no_parens_remote` / direct `badkey` shapes), lowered as `maps:get(field, target)`, plus Elixir 1.18 `badstruct` struct-update fallbacks.
  - Static higher-order `lists` and `Enum` calls whose function argument resolves to a pure local function, pure allowlisted remote function, or pure inline closure.
  - Struct maps (`%{__struct__: mod}` with an atom `mod`) and order-dependent `Enum` operations on non-empty plain maps return `b_err "unsupported_enumerable"` (always a violation, even under `may_crash: true`) rather than guessing protocol dispatch or BEAM's internal map iteration order; maps whose `:__struct__` value is not an atom remain plain maps.
  - Tuple records: tagged tuples, `setelement` updates, compiler-generated `badrecord` fallbacks, and `is_record`/2 and `is_record`/3. Native records are refused.
  - OTP `gen_server` / `GenServer` callback dispatch and the BFS client interleaving explorer (ELTE models raw concurrent processes in `src/Concurrent/`, not OTP `gen_server` behaviour conventions).

## Supported subset

Any construct outside the subset below is refused before lowering or exploration. Refusal never approximates.

### Module and callbacks

- Required: `init/1`, plus at least one of `handle_call/3` or `handle_cast/2`. Optional: user `handle_info/2`, user `terminate/2`, and exported `code_change/3` (required on an upgrade target; Elixir `use GenServer` supplies a default `{:ok, state}` when `code_change/3` is not overridden, whereas an Erlang `gen_server` upgrade target must export `code_change/3`).
- Return shapes (validated statically across every tail path, including `let`, `seq`, branches of `case`, and tail calls into local helpers):
  - `init/1` must return `{ok, State}`.
  - `handle_call/3` may return `{reply, Reply, State}`, `{reply, Reply, State, Timeout}`, `{stop, Reason, Reply, State}`, or `{stop, Reason, State}`. `{noreply, ...}` from `handle_call/3` is refused. `{stop, Reason, State}` (no reply) is a violation when the caller does not expect an exit (and satisfies `expect_exit` on a client call or crashes a `may_crash: true` server caller).
  - `handle_cast/2` and `handle_info/2` may return `{noreply, State}`, `{noreply, State, Timeout}`, or `{stop, Reason, State}`.
  - `terminate/2` may return any expression (OTP ignores its return value).
  - `code_change/3` (when defined) must return `{ok, State}`.
  - An explicit `exit/1` (`erlang:exit/1` or `Kernel.exit/1`) is accepted in tail position in any callback.
  - Any other return shape (such as `ignore`, `{error, Reason}` from `code_change/3`, or `{continue, ...}`) is refused.
  - `Timeout` is an integer `>= 0` (armed only while that server's mailbox is empty; `0` is included), `infinity`, or `hibernate`. A negative integer is a violation (`negative timeout`). Any other timeout term is a violation (`unsupported timeout ...`). `infinity` and `hibernate` do not arm a timeout. `:hibernate` does not deliver `:timeout`. The integer's magnitude is not a clock: the timeout may be the next thing that runs whenever the mailbox is empty.
- The `From` argument of `handle_call/3` models only the caller PID (`CallerPid` of `{CallerPid, Tag}`). It may be left unused (`_From`), destructured as `{PidPat, _UnusedTag}` in the clause head (optionally aliased) or in a body `=` / `case` match, or read with `element(1, From)` / `elem(from, 0)` (including inside guards such as `when is_pid(elem(from, 0))`). Any use of the reply tag, `gen_server:reply/2`, returning or storing `From` directly, non-2-tuple destructuring, or other guard uses of `From` (such as `is_tuple(From)`) is refused.
- User-defined `handle_continue/2`, `format_status/1`, and `format_status/2` are refused.
- Local helper functions in the same module that are transitively called via `apply 'f'/n(...)` by `init/1`, `handle_call/3`, `handle_cast/2`, `handle_info/2`, `terminate/2`, or `code_change/3` are validated and lowered into the Muro book. Unreachable non-callback functions (such as `start_link/1`, `__info__/1`, `__struct__/0,1`, `module_info/0,1`) are ignored. A helper that performs `GenServer.call/2` or a world primitive (`monitor`, `demonitor`, `link`, `unlink`, `process_flag`, `exit`, `whereis`, `is_process_alive`) is inlined when it is not recursive. Calling `GenServer.call/2` or any world primitive inside a recursive local helper is refused. Effectful helpers (`send`, `cast`, `send_after`) must stay structurally recursive in the same way as pure helpers. Effects, `GenServer.call/2`, and world primitives inside a guard are refused. `GenServer.call/2` inside `init/1` or `terminate/2` is refused.

### Data

- Arbitrary-precision integers (matching BEAM and ELTE `Z`), including literals and arithmetic results outside the signed 64-bit range. Division or remainder by zero returns `b_err "badarith"`.
- Atoms (including `true`, `false`, `nil`, and Elixir module atoms).
- Tuples of arbitrary arity. An Erlang tuple record is a tuple of this kind: the first element is the record tag and the rest are the fields.
- Proper and improper lists (`[]`, `[H | T]`; note that Erlang charlists compile to integer lists in Core Erlang). `is_list/1` is true for `[]` and for any cons cell, including an improper list such as `[1 | 2]`, matching BEAM. `length/1` yields `b_err "badarg"` when a tail is not `[]`.
- Maps with literal keys (atoms, integers, `[]`, and tuples, lists, or maps of literals) in map literals, map updates (`=>` and `:=`), and map patterns (`:=`).
- Plain Elixir structs (`defstruct`), which compile to maps carrying the `:__struct__` atom key.
- Opaque process identifiers (`is_pid/1` is `true`, `is_tuple/1` is `false`) obtained from `self/0`, `handle_call/3`'s `From`, or `whereis/1`, and opaque monitor references (`is_reference/1` is `true`, `is_tuple/1` is `false`) returned by `monitor/2` / `Process.monitor/1`. Both can be stored in state, used as map keys, compared in Erlang term order (`number < atom < reference < pid < tuple < map < nil < list`), and matched in patterns and guards.

Floats, binaries/bitstrings, ports, escaping or dynamic funs (funs other than static pure function arguments to allowlisted higher-order `lists`/`Enum` calls), and arbitrary `make_ref/0` references are refused.

### Accepted compiler-generated Core Erlang shapes

OTP's Core compiler and Elixir's compiler emit specific compiler-generated shapes across Elixir and OTP versions (marked with `:compiler_generated` or `{:eval_failure, _}` annotations on cases, clauses, wrapper `let`s, or inner primops). Recognition of the seven shapes below is invariant to harmless compiler variation: annotation placement, single-element `values` wrappers, harmless reordering of disjoint clauses, and strictly pure intermediate `let` bindings (variables, literals, `values`, tuples, cons cells, and empty-base `=>` map literals only; calls, `case`, `seq`, `primop`, and map updates are never inlined or discarded so evaluation order, errors, and effects cannot change). This front accepts only the shapes below when they preserve the meaning of a supported construct, and refuses all other `try`, `primop`, `erlang:error`, and `elixir_erl_pass` uses:

1. **Function clause dispatch `case`:** a top-level `case` over the function's formal parameters (annotated `{:function, {Name, Arity}}`, or dispatching on the formal parameters with a trailing compiler-generated `function_clause` fallback or multi-argument `c_values` scrutinee), tolerating unused pure parameter-alias `let` bindings and flexible `:compiler_generated` placement while preserving user single-argument `case` (`case_clause`) semantics.
2. **Compiler-generated `match_fail` fallbacks:** a clause inside `case` with an always-true guard whose body is `primop 'match_fail'` (optionally preceded by pure term-reconstructing `let` bindings for unboxed scrutinees), with `:compiler_generated` or `{:eval_failure, _}` on the `case`, clause, `let`, or `primop`, and tag `case_clause`, `badmatch`, `if_clause`, `function_clause`, `badmap`, `badkey`, or `badrecord`. Impure `let` bindings and unannotated `match_fail` stay refused.
3. **Compiler-generated map update guard:** a compiler-generated `case` checking `erlang:is_map(M)` (optionally wrapped in a guard `try`, pure `let`, `=:= true`, negated `not is_map(M)` / `is_map(M) =:= false`, or `case is_map(M) of` in either `'true'`/`'false'` clause order) before updating `M`, paired with a compiler-generated `badmap` fallback. When the guarded branch is a direct non-empty `:map` update on `M` whose pair keys and values are pure, it collapses directly to the map update on `M` (which yields `b_err "badmap"` if `M` is not a map). When intermediate impure `let` bindings, impure map pair expressions, or 0-pair updates sit inside the guarded branch, the guard `case` is preserved so `badmap` still fires before inner errors or empty updates.
4. **Compiler-generated guard error trap (guards only):** `try Arg of <Try> -> ... catch <T, R> -> 'false'` inside a `when` guard (tolerating pure `let` bindings, single-element `values`, and `Try =:= true` / `true =:= Try` in the body and pure `let`s returning `'false'` in the handler), lowered via `b_catch_false` so a guard exception (such as division or remainder by zero) evaluates to `'false'`. Any `try` in expression position, with a non-`'false'` handler, or with a semantics-changing body (such as `not Try`) is refused.
5. **Compiler-generated guard short-circuit `case` (guards only):** a 2- or 3-clause compiler-generated boolean `case` inside a `when` guard (compiled from Elixir `and`/`or`/`&&`/`||`/`!` or Erlang `andalso`/`orelse`) matching `<'true'>` and `<'false'>` in either order (tolerating single-element `values` and annotations on the `case` or clauses), with an optional final fallback (`erlang:error({'badarg', V})`, `badbool`, or `case_clause`, modulo pure `let`s) that must stay last.
6. **Compiler-generated Elixir struct/map field read (`target.field`):** a 2-clause compiler-generated `case` whose first clause matches `~{'field' := V1}~ -> V1` and whose second clause handles one of:
   - Elixir 1.20's 3-clause `no_parens_remote` `case` on `call 'elixir_erl_pass':'no_parens_remote'(V2, 'field')` matching `{ok, V3} -> V3` and `{error, V4} -> call 'erlang':'error'(V4)` (in either order) plus an optional `case_clause` fallback;
   - Elixir 1.17-1.19's 2-clause `no_parens_remote` `case` matching `{ok, V3} -> V3` and a final catch-all (or `'error'`) calling `call 'erlang':'error'({'badkey', 'field', V2})`;
   - a direct compiler-generated `call 'erlang':'error'({'badkey', 'field', V2})` fallback in the second clause.
   All accepted forms allow pure `let` reconstruction and flexible annotation placement and lower strictly as map/struct field lookup (`maps:get(field, target)`): missing keys yield `b_err "badkey"` and non-map targets yield `b_err "badmap"` (matching Elixir 1.20 and `maps:get/2`, rather than dispatching a dynamic 0-arity remote call on an atom; on Elixir 1.18 a non-map dot access raises `badkey` rather than `badmap`). Mismatched field or target names, inverted catch-all order, impure `let`s, unannotated user `case`s, and raw `no_parens_remote` calls remain refused.
7. **Compiler-generated Elixir `badbool`, `cond_clause`, and `badstruct` fallbacks:**
   - a compiler-generated final catch-all `<V> -> call 'erlang':'error'({'badbool', Op, V})` (`Op` in `and`, `or`) of a 3-clause boolean `case`;
   - the final fallback `call 'erlang':'error'('cond_clause')` of a 2-clause boolean (either `'true'`/`'false'` order) or truthy-guard Elixir `cond` `case` (or marked compiler-generated);
   - Elixir 1.18's compiler-generated final catch-all `<V> -> call 'erlang':'error'({'badstruct', Mod, V})` of a 2-clause struct-update `case` whose first clause matches `~{'__struct__' := Mod}~`, lowered to `b_err "badstruct"`.
   All three tolerate pure `let` reconstruction and flexible annotation placement, and refuse wrong clause order, mismatched struct modules, or impure `let`s.

### Expressions, patterns, guards, and pure BIFs

- Patterns: variables, pattern aliases (`Var = Pat`), integer literals, atom literals, `[]`, `[H | T]`, tuples, maps (`:=`), and plain structs. (Non-linear and pinned patterns are already lowered to linear Core patterns plus `erlang:'=:='/2` guards.)
- Guards: Core `let`, `try` (guard wrapper), compiler-generated boolean short-circuit `case`, literals, variables, data constructors, and pure `:erlang` guard BIFs (`+`/1, `+`/2, `-`/1, `-`/2, `*`/2, `div`/2, `rem`/2, `abs`/1, `min`/2, `max`/2, `not`/1, `and`/2, `or`/2, `xor`/2, `==`/2, `/=`/2, `=:=`/2, `=/=`/2, `<`/2, `=<`/2, `>`/2, `>=`/2, `is_integer`/1, `is_number`/1, `is_atom`/1, `is_boolean`/1, `is_pid`/1, `is_reference`/1, `is_tuple`/1, `is_list`/1, `is_map`/1, `is_record`/2, `is_record`/3, `length`/1, `hd`/1, `tl`/1, `tuple_size`/1, `map_size`/1, `element`/2, `is_map_key`/2, `map_get`/2). A failing guard expression (including division or remainder by zero) evaluates to false for that clause. `is_record`/1 tests for a native record (and the compiler also emits it around a native-record update), so it is refused.
- Control flow: multi-clause function heads, `case` (including 0-arity `case <>` for Erlang `if`, multi-value `case <e1, ...>`, Elixir `if` and `cond`, and `=` pattern matching), single- and multi-variable `let`, `do` sequencing (`seq`), and Elixir map/struct field access (`state.field`).
- Local calls (`apply 'f'/n(...)`) to pure functions of the same module (subject to Muro's structural recursion checker).
- Pure BIF and remote call allowlist:
  - `:erlang`: `+`/1, `+`/2, `-`/1, `-`/2, `*`/2, `div`/2, `rem`/2, `abs`/1, `min`/2, `max`/2, `not`/1, `and`/2, `or`/2, `xor`/2, `==`/2, `/=`/2, `=:=`/2, `=/=`/2, `<`/2, `=<`/2, `>`/2, `>=`/2, `is_integer`/1, `is_number`/1, `is_atom`/1, `is_boolean`/1, `is_pid`/1, `is_reference`/1, `is_tuple`/1, `is_list`/1, `is_map`/1, `is_record`/2, `is_record`/3, `element`/2, `setelement`/3, `tuple_size`/1, `length`/1, `hd`/1, `tl`/1, `map_size`/1, `is_map_key`/2, `map_get`/2, `++`/2 (expression only), `--`/2 (expression only).
  - `:maps`: `get`/2, `get`/3, `put`/3, `is_key`/2, `remove`/2, `size`/1.
  - `Map` (`Elixir.Map`): `get`/2, `get`/3, `put`/3, `has_key?`/2, `delete`/2.
  - `:lists` (first-order): `reverse`/1, `reverse`/2, `member`/2, `append`/2, `sum`/1, `last`/1, `nth`/2, `max`/1, `min`/1, `delete`/2.
  - `:lists` (higher-order): `foldl`/3, `foldr`/3, `map`/2, `filter`/2, `any`/2, `all`/2.
  - `Enum` (`Elixir.Enum`, first-order): `sum`/1, `reverse`/1, `reverse`/2, `member?`/2, `__in__`/2 (emitted by Elixir 1.20 for `x in xs`, taking `(element, enumerable)`), `count`/1, `empty?`/1, `min`/1, `max`/1, `concat`/2, `at`/2, `at`/3, `any?`/1, `all?`/1.
  - `Enum` (`Elixir.Enum`, higher-order): `map`/2, `filter`/2, `reject`/2, `reduce`/2, `reduce`/3, `any?`/2, `all?`/2, `count`/2, `find`/2, `find`/3.
- Higher-order `lists` and `Enum` calls:
  - The function argument must resolve statically (directly or via pure local variable aliases) to a pure local function (`fun f/n`, `&f/n`), an exported pure function in the same module (`&__MODULE__.f/n`), an allowlisted pure remote function (`&:erlang.+/2`, `&abs/1`, `&:lists.reverse/1`, etc.), or a pure inline anonymous function / closure (`fn x -> ... end`, `&(&1 + 1)`, multi-clause `fn`) of the exact required arity.
  - Dynamic or unresolvable function arguments (callback parameters, tuple/map fields, `case` results), non-allowlisted remote functions, unexported remote calls to the same module, wrong arity, escaping or unused funs, closures whose captured variable is shadowed between creation and call site, and callbacks that directly or transitively perform effects (`send`, `cast`, `send_after`, `GenServer.call`) or world primitives (`monitor`, `link`, `exit`, `whereis`, `process_flag`, etc.) are refused.
  - Semantics match Erlang and Elixir: exact argument order (`lists:foldl(Fun, Acc, List)` vs `Enum.reduce(Enum, Acc, Fun)`), strict boolean predicates in `lists:filter/2`, `lists:any/2`, `lists:all/2` (`bad_filter` / `case_clause` on non-boolean return) vs Elixir truthiness (`false` and `nil` falsy, everything else truthy) in `Enum.filter/2`, `Enum.reject/2`, `Enum.any?/1,2`, `Enum.all?/1,2`, `Enum.count/2`, `Enum.find/2,3`, exact error handling on improper lists (including `lists:reverse/1` and `Enum.reverse/1` returning `function_clause` on 1-element improper lists and `badarg` on 2+-element improper lists, and `Enum.concat/2` reducing through `Enumerable` when either argument is not a list), empty lists (`empty_error` in `Enum.min/1`, `Enum.max/1`, `Enum.reduce/2`; `function_clause` in `lists:last/1`, `lists:min/1`, `lists:max/1`, `lists:nth/2`), and division or remainder by zero (`badarith`). On non-list top-level inputs to `lists:foldl/3`, `lists:map/2`, `lists:any/2`, and `lists:all/2`, `runtime.muro` models OTP 28+ (`case_clause` on non-list top-level input, `function_clause` on improper list tails); OTP 27 raises `function_clause` on non-list top-level inputs too.
  - `Enum` accepts proper lists, plus plain maps (including maps whose `:__struct__` value is not an atom) for order-independent operations (`sum`/1, `member?`/2, `__in__`/2, `count`/1, `empty?`/1; the empty map `%{}` also works on other `Enum` calls). Struct maps (`%{__struct__: mod}` with an atom `mod`, whether plain `defstruct` or `Enumerable` structs such as `Range`/`MapSet`) are never treated as plain maps by `Enum` and return `b_err "unsupported_enumerable"` (always a violation, even under `may_crash: true`), just like order-dependent `Enum` operations on non-empty plain maps (whose BEAM iteration order depends on internal key hashing and atom creation order rather than term order).

Effects and process primitives, returned as data and applied by the explorer (not executed on the host BEAM VM while the callback runs):

- `gen_server:cast/2` and `GenServer.cast/2`.
- `gen_server:call/2` and `GenServer.call/2`. `call/3` is accepted only when the timeout argument is the literal atom `infinity`. A finite client timeout is refused (`GenServer.call/3 timeout is not supported`).
- `erlang:'!'/2`, `erlang:send/2`, and `send/2`. `send/3` options are refused.
- `erlang:send_after/3` (time, destination, message) and `Process.send_after/3` (destination, message, time). `send_after/4` options are refused. The time expression is evaluated. A negative time is `negative timeout`. Any other non-integer time is `unsupported timeout`. The return value is modeled as `:ok` rather than a timer reference. The magnitude is ignored: the message may arrive at any later explored point, and it is delivered before a run counts as complete.
- `erlang:self/0`, lowered as an opaque PID for the server running the callback. On a one-server spec the server name is the module atom.
- `erlang:monitor/2` (type `:process`, target PID or local registered name) and `Process.monitor/1`. `erlang:monitor/3`, `Process.monitor/2`, non-`:process` monitors (such as `:port`), and remote `{Name, Node}` monitors are refused.
- `erlang:demonitor/1`, `erlang:demonitor/2`, `Process.demonitor/1`, and `Process.demonitor/2` with options `[]`, `[:flush]`, `[:info]`, or `[:flush, :info]`.
- `erlang:link/1`, `Process.link/1`, `erlang:unlink/1`, and `Process.unlink/1`.
- `erlang:process_flag/2` and `Process.flag/2` for `:trap_exit` with a boolean value. Other flags and `process_flag/3` are refused.
- `erlang:exit/1` (`Kernel.exit/1`), `erlang:exit/2`, and `Process.exit/2`.
- `erlang:whereis/1` (returns `:undefined` when not alive/registered), `Process.whereis/1` (returns `nil` when not alive/registered), `erlang:is_process_alive/1`, and `Process.alive?/1`.

A cast, send, call, or timer aimed at a client PID is refused (`cannot send to client process ... (client mailboxes are not modeled)`). A cast or send to a name that is not one of the spec's servers is a violation (`no server registered as ...`). Aimed at a server listed later in `servers:` that has not started yet during an earlier server's `init/1`, it is `server NAME has not started`. The same operation aimed at a server that has already stopped or exited is `server NAME is down`. A cast or info that was already in the mailbox when the server stopped is discarded, not that error. `make_ref/0`, `erlang:error/1`, `erlang:throw/1`, `receive`, `spawn`, ETS, I/O, the process dictionary, `try`/`catch` in expressions, escaping or dynamic `fun` (outside static pure callbacks to allowlisted higher-order `lists`/`Enum` calls), comprehensions / `letrec`, arbitrary `primop`, dynamic or general higher-order calls (`apply F(...)`), and any other remote call are refused.

## Refusal format

Every refusal names the source location, module, function/arity, and construct:

```
<file>:<line>: <module>:<function>/<arity>: <reason>
```

Examples:

- `refuse_ets.erl:9: refuse_ets:handle_call/3: ETS call ets:lookup/2 is not supported`
- `refuse_from.erl:9: refuse_from:handle_call/3: use of From argument (From) in handle_call/3 is not supported`
- `refuse_return_shape.erl:9: refuse_return_shape:handle_call/3: unsupported handle_call/3 return shape {:continue, S} (expected {reply, Reply, State}, {reply, Reply, State, Timeout}, {stop, Reason, Reply, State}, or {stop, Reason, State})`
- `refuse_send.erl:9: refuse_send:handle_call/3: erlang:send/3 options are not supported`

## Lowering to Muro

Lowering reuses Muro's own AST (`Muro.Ast`), type checker (`Muro.Check.check_sig/2`), and evaluator (`Muro.Check.normalize/3`). There is no second evaluator for lowered BEAM code.

`lib/muro/beam/runtime.muro` defines the BEAM term universe and pure runtime operations as Muro `data` and `run` definitions:

```muro
data BInt : Type where
  bi_pos : Π (+ n : Nat) → BInt
  bi_neg : Π (+ n : Nat) → BInt

data BVal : Type where
  b_int   : Π (+ n : BInt) → BVal
  b_atom  : Π (+ s : String) → BVal
  b_ref   : Π (+ id : I64) → BVal
  b_pid   : Π (+ kind : String) → Π (+ id : String) → BVal
  b_nil   : BVal
  b_cons  : Π (+ h : BVal) → Π (+ t : BVal) → BVal
  b_tuple : Π (+ xs : BVal) → BVal
  b_map   : Π (+ es : BVal) → BVal
  b_kv    : Π (+ k : BVal) → Π (+ v : BVal) → Π (+ rest : BVal) → BVal
  b_err   : Π (+ msg : String) → BVal

data BStep : Type where
  b_step : Π (+ clause : Nat) → Π (+ val : BVal) → BStep
  b_step_fx : Π (+ clause : Nat) → Π (+ val : BVal) → Π (+ fx : BVal) → BStep
  b_suspend : Π (+ clause : Nat) → Π (+ fx : BVal) → Π (+ target : BVal) → Π (+ msg : BVal) → Π (+ cont : Nat) → Π (+ locals : BVal) → BStep
  b_op : Π (+ clause : Nat) → Π (+ fx : BVal) → Π (+ op : String) → Π (+ args : BVal) → Π (+ cont : Nat) → Π (+ locals : BVal) → BStep
```

- Integers use canonical sign-magnitude arbitrary-precision `BInt` over Muro `Nat`: non-negative integers `n >= 0` are `bi_pos n`, and strictly negative integers `-n` (`n >= 1`) are `bi_neg n` (normalized by `bi_mk_neg` so zero is uniquely `bi_pos 0`). `lib/muro/beam/runtime.muro` imports the pinned `Nat` operations (`pred`, `plus`, `minus`, `compare`, `times`, `quot`, `rem`) from the prelude, `std:ord.muro`, and `std:word.muro` (and `Muro.Beam.Lower` inlines those pinned definitions into lowered books so `--print-muro` remains standalone), matching `Muro.Emit.NatPrim` (whose equivalence to the standard Peano definitions is formally proved in `agda/Muro/NatPrim.agda`). Because `Muro.Check` represents closed `Nat` literals compactly as `{:nat, n}` and evaluates pinned `NatPrim` applications directly in BEAM arbitrary-precision integer arithmetic, integer arithmetic and comparisons run without unary Peano expansion on the hot path, even for integers far beyond signed 64-bit bounds. Truncating integer division (`div`) and remainder (`rem`) match Erlang sign rules and return `b_err "badarith"` when the divisor is zero.
- Atoms use `String` with `strEq` and a `bytesFold` lexicographical comparison (`b_str_cmp`), covering arbitrary Erlang and Elixir atom spellings including module names.
- Maps are stored as canonical `b_kv` chains sorted in Erlang term order (`number < atom < reference < pid < tuple < map < nil < list`, with equal-size tuples compared elementwise and equal-size maps compared by keys then values). Canonical ordering makes map equality structural and gives every state a unique representation for visited-state caching.
- Strict evaluation and error propagation go through `b_bind`. Guard error traps (`try ... catch -> 'false'`) use `b_catch_false`, so guard exceptions such as division or remainder by zero evaluate to `b_atom "false"`. Pattern-match fallbacks use continuation thunks (`b_try_val` and `b_try_step`) so multi-clause functions stay linear in term size while preserving Muro's structural recursion check for recursive local helpers.
- Each lowered callback (`beam_init`, `beam_handle_call`, `beam_handle_cast`, optional `beam_handle_info`, optional `beam_terminate`, and optional `beam_code_change`) returns a `BStep`. When `handle_call/3` uses `From`, `beam_handle_call` takes `caller_pid` as an extra `BVal` argument. A pure callback is `b_step`. A callback that sends, casts, or arms a timer is `b_step_fx` with those effects as a list of tuples. A `GenServer.call` inside a callback is `b_suspend` plus a continuation `beam_cont_N` that resumes when the reply is known. Process primitives (`monitor`, `demonitor`, `link`, `unlink`, `process_flag`, `exit/1`, `exit/2`, `whereis`, `is_process_alive`) lower to `b_op` plus a continuation `beam_cont_N`; the explorer executes `b_op` atomically within the same callback turn without yielding to other processes. The callback itself stays pure: `Muro.Check.normalize/3` does not deliver messages or mutate process links. `Muro.Beam.Lower` keeps a table mapping `{callback, clause_index}` to `{module, arity, file, line, col}`. The returned `clause_index` identifies the source clause that fired.
- `--print-muro` writes the complete lowered book for a single target module (with clause-to-`file:line` header comments, including `beam_terminate` and `beam_code_change` when defined) as valid Muro source that parses back with `Muro.Parser.parse/1` and passes `Muro.Check.check_sig/2`. `--print-muro` does not combine with `--to`.

## Client spec format

The client spec is a standalone `.exs` file containing a single Elixir map literal, parsed statically with `Code.string_to_quoted/2` (never evaluated with `Code.eval_string/1`):

```elixir
%{
  module: :stock_bug,
  init: 1,
  clients: [
    c1: [
      {:call, :available},
      {:case_reply,
       [
         {true, [{:call, :reserve, expect: :ok}]},
         {false, []}
       ]}
    ],
    c2: [
      {:call, :available},
      {:case_reply,
       [
         {true, [{:call, :reserve, expect: :ok}]},
         {false, []}
       ]}
    ]
  ],
  invariant: fn state -> state.stock >= 0 end,
  ensures: fn state -> state.stock == 0 end
}
```

A standalone Elixir term file was chosen over a new `.muro` book section so that client scripts can write Erlang/Elixir literals, struct patterns, and state predicates directly without changing Muro's surface grammar (`manual/grammar.md`) or conflicting with other lowering fronts.

Fields:

- `module` (optional when one `.beam` file is passed; required to select one module when several `.beam` files are passed): module atom or Elixir module alias.
- `init` (required): literal argument passed to `init/1`.
- `may_crash` (optional boolean, default `false`, single-server specs only): when `true`, non-`"unsupported_enumerable"` callback errors (`badarith`, `badmatch`, `function_clause`, `noproc`, etc.) become observable OTP crash exits instead of immediate property violations. Cannot be set together with `servers`.
- `servers` (optional): keyword list or map of named servers, in source order. Each value is `%{module: Module, init: Arg}` with optional `may_crash: true | false` (default `false`). This replaces top-level `module`, `init`, and `may_crash` (`spec cannot set both :servers and :module`). The same module may be started under two names. Init runs in source order. With `servers`, every client step names its server (except `:exit` and `:crash`, which end the client itself). The invariant and `ensures` receive a map `%{name => state}`.
- `clients` (required): non-empty list of `{name, steps}` entries (or plain `[steps]` lists, named `client_1`, `client_2`, ...). Each step is one of:
  - `{:call, msg}`, `{:call, msg, expect: pattern}`, or `{:call, msg, expect_exit: pattern}`: synchronous call to the only server. `expect` and `expect_exit` are mutually exclusive. With `servers`, this form is an error (`name the server`).
  - `{:call, server, msg}` with optional `expect: pattern` or `expect_exit: pattern`: the same, addressed to a started name.
  - `{:cast, msg}` and `{:cast, server, msg}`: asynchronous cast.
  - `{:info, msg}` and `{:info, server, msg}`: a raw message, delivered to `handle_info/2` (not wrapped as a call or cast).
  - `:exit` or `{:exit, reason}`: ends the client process with `reason` (default `:normal`), triggering any active monitors (`:DOWN`) and links (`{:EXIT, ...}`). Remaining steps of that client do not run.
  - `:crash` or `{:crash, reason}`: crashes the client process with non-`:normal` `reason` (default `:crash`; `:normal` is refused on `:crash`), triggering any active monitors and links. Remaining steps of that client do not run.
  - `{:exit_signal, reason}` and `{:exit_signal, server, reason}`: sends an explicit exit signal (`Process.exit(server, reason)`) from the client to the server.
  - `{:branch, left_steps, right_steps}`: nondeterministic choice; the explorer searches both branches.
  - `{:repeat, steps}`: repeats `steps` zero or more times (`steps` must be a non-empty list of valid client steps). Before each iteration, the explorer branches on both continuing with `steps` followed by `{:repeat, steps}` and stopping to proceed to the remaining steps after `{:repeat, steps}`.
  - `{:loop, steps}`: repeats `steps` indefinitely without a stopping transition (`steps` must be a non-empty list of valid client steps). Each unfold runs `steps` followed by `{:loop, steps}`; any steps listed after `{:loop, steps}` are unreachable.
  - `{:if_reply, pattern, then_steps, else_steps}`: branch based on whether the most recent call's reply matches `pattern`.
  - `{:case_reply, [{pattern, steps}, ...]}`: multi-way branch based on whether the most recent call's reply matches each pattern; first matching pattern wins, and an unmatched reply is a violation.
  - `[]` is a keyword list, so `{:call, server, []}` is an unaddressed call whose message is `server` and whose options are empty. An addressed call with an empty message is `{:call, server, [], opts}`.
  - Under `servers:`, steps nested inside `{:repeat, steps}` and `{:loop, steps}` must also name their target server.

### Acceptance semantics for unbounded client turns

Existing finite client scripts keep their exact semantics. When one or more clients use `{:repeat, steps}` or `{:loop, steps}`, the explorer explores the reachable state graph using its visited-state cache until the graph is closed (no new canonical reachable configurations remain) or a resource bound (`--max-states` or `--fuel`) is hit:

- **Invariants and reply expectations:** `invariant`, `expect`, `expect_exit`, callback crash rules, and `World` deadlock detection are checked on every reachable state and every delivered reply or exit, regardless of how many iterations have executed.
- **Final condition (`ensures`):** whenever a client can stop (including `{:repeat, steps}` stopping after 0, 1, 2, ... turns, or a `{:loop, steps}` branch that executes `:exit` or `:crash`), every reachable complete run (empty mailboxes, no pending timers or armed timeouts, every live server ready, and all clients finished or dead) must satisfy `ensures`. When a client executes `{:loop, steps}` with no stopping or exit path, no complete run exists, so acceptance checks `invariant`, `expect`/`expect_exit`, callback errors, and deadlocks across every state of the closed reachable graph.
- **Bounds are never acceptance:** if the reachable state graph does not close within `--max-states` (for example, an unbounded client driving a server whose counter or list grows without bound) or if any callback exceeds `--fuel`, exploration fails with exit code 1 and reports that hitting the bound is not acceptance.
- `invariant` (optional): 1-argument pure predicate `fn state -> ... end` over the server state (or over the `%{name => state}` map when `servers` is set), checked after `init/1` and after every callback or client termination/exit-signal transition that finishes (overridden after a hot upgrade by `upgrade.invariant` when given). Supports `is_pid/1` and `is_reference/1` (`is_tuple/1` is `false` on opaque PIDs and references), and ordering operators (`<`, `<=`, `>`, `>=`, `min`, `max`) follow Erlang term order (`number < atom < reference < pid < tuple < map < nil < list`). It is not checked in the middle of a callback that is blocked on `GenServer.call`.
- `ensures` (optional): 1-argument pure predicate `fn state -> ... end` checked at the end of every complete run (empty mailboxes, no pending timer, no armed timeout, every live server ready, and all clients finished or dead). Pending `send_after` timers, `:DOWN` messages, and trapped `{:EXIT, ...}` messages are delivered before a run is complete, so `ensures` does not see a state from before those notifications.
- `upgrade` (optional): map literal configuring an OTP hot code upgrade (`sys:suspend` → `sys:change_code` → `sys:resume`) when `--to V2.beam` is passed (or when multiple `.beam` files with distinct module names are passed and `upgrade.module` selects the target):
  - `module` (optional): expected target module atom or Elixir module alias. Selects the target module among positional `.beam` files when `--to` is omitted; when `--to V2.beam` is passed, `V2.beam` may share `v1`'s module name (the standard OTP release upgrade layout) or carry a distinct module name matching `upgrade.module`.
  - `old_vsn` (optional, default `:undefined`): literal passed as `OldVsn` to `code_change(OldVsn, State, Extra)` (including `{:down, vsn}` tuples for downgrades).
  - `extra` (optional, default `[]`): literal passed as `Extra` to `code_change(OldVsn, State, Extra)`.
  - `migrates` (optional): 2-argument pure predicate `fn old_state, new_state -> ... end` checked on every `code_change/3` transition.
  - `invariant` (optional): 1-argument pure predicate `fn new_state -> ... end` checked immediately after `code_change/3` and after every subsequent `v2` callback when `v2` changes the state representation (falls back to top-level `invariant` when omitted).
  - `ensures` (optional): 1-argument pure predicate `fn final_v2_state -> ... end` checked at complete upgraded runs (falls back to top-level `ensures` when omitted; top-level `ensures`, when set, is checked on complete pre-upgrade runs as well).

Several servers:

```elixir
%{
  servers: [
    inventory: %{module: Muro.BeamFixtures.Inventory, init: 1},
    o1: %{module: Muro.BeamFixtures.Picker, init: :inventory},
    o2: %{module: Muro.BeamFixtures.Picker, init: :inventory}
  ],
  clients: [
    c1: [{:cast, :o1, {:buy, 1}}],
    c2: [{:cast, :o2, {:buy, 1}}]
  ],
  invariant: fn st -> st.inventory >= 0 end
}
```

`GenServer.call`, `GenServer.cast`, and `send` inside a callback use a registered name or a pid previously stored in state (`{:muro_pid, name}`). A call blocks the caller until the reply, and the reply is its own transition, so two servers can both observe the same stock before either one reserves it.

## Explorer semantics

A one-server module whose callbacks are pure `init` / `handle_call` / `handle_cast` (no `handle_info`, no `terminate`, no `From` use, no send, no timer, no monitor/link/exit primitives, no timeout or stop tuple, and no `may_crash` or client crash/exit steps) stays on `Muro.Beam.Explorer`. Anything else, and every `servers:` spec, is `Muro.Beam.World`. Hot upgrade is refused together with `handle_info`, `terminate`, timers, timeouts, monitors, links, exits, `From`, effects, or several servers.

`Muro.Beam.Explorer` performs a bounded breadth-first search (BFS) over configurations `{server_state, mailbox, clients}`:

- `init/1` runs first on `spec.init`. Its resulting state is checked against `invariant`.
- At each configuration, any ready client may take its next step:
  - `{:cast, msg}` appends `{:cast, client, msg}` to the server mailbox and leaves the client ready.
  - `{:call, msg, opts}` appends `{:call, client, msg}` to the server mailbox and blocks that client until the server processes its call and delivers the reply.
  - `{:branch, left, right}` produces two successor configurations, one for each branch.
  - `{:repeat, body}` produces two successor configurations: continuing with `body ++ [{:repeat, body} | rest]` and stopping with `rest`.
  - `{:loop, body}` unfolds to `body ++ [{:loop, body}]`.
- Whenever the server mailbox is non-empty, the server may pop the head message and execute the corresponding lowered callback (`beam_handle_call` or `beam_handle_cast`) to completion via `Muro.Check.normalize/3`.
- When an upgrade target is given (`--to V2.beam` or `upgrade: %{module: ...}`), at every reachable quiescent `v1` configuration (between callbacks, including configurations with in-flight messages queued in the FIFO mailbox and clients blocked waiting for call replies), the explorer branches on both continuing `v1` execution and firing `v2`'s lowered `beam_code_change(old_vsn, state, extra)` via `Muro.Check.normalize/3`. That transition preserves the queued mailbox and waiting client states, checks `upgrade.migrates` and `upgrade.invariant || invariant` on `new_state`, and switches all subsequent callback dispatches (starting with any surviving queued `v1` messages) to `v2`'s lowered `beam_handle_call` and `beam_handle_cast`.
- Because each client submits its own messages sequentially while scheduling between clients, hot-upgrade suspension, and server dispatch is free, mailbox arrival order is per-sender FIFO and all cross-sender and mid-flight upgrade interleavings are explored.
- Visited configurations are cached in a `MapSet`, and callback evaluations are memoized per phase and `{callback, msg, state}` (and `{:code_change, old_vsn, state, extra}`) within a run.
- After every callback, any call `expect:` pattern and the `invariant` are checked. At every terminal configuration (empty mailbox and every client finished), `ensures` is checked.
- Because the search is BFS, the first violation reported is a shortest counterexample schedule. Each step of the trace names the client, the message, the clause taken with its source `file:line`, the reply (or `:noreply`), and the resulting state, ending with the broken invariant, `ensures` condition, `expect` mismatch, or callback error.
- `--max-states N` (default `100000`) bounds reachable states kept in memory. `--fuel N` (default `20000`) bounds `Muro.Check.check_sig/2` and each `Muro.Check.normalize/3` call. Hitting either bound exits 1 and is never acceptance.

`Muro.Beam.World` uses the same BFS, with one mailbox per server:

- Client `{:info, msg}` and a timer delivery are mailbox messages. The server runs `handle_info/2` when it is ready.
- `Process.send_after(self(), Msg, Time)` (and the Erlang form) appends a pending timer. At any later point the explorer may move that timer into the destination mailbox. Pending timers are explored before a run is treated as finished. A server that arms the same timer on every `handle_info` can run until `--max-states`. Fixtures that should finish stop arming the timer.
- An integer timeout on a callback return is enabled only when that server is ready and its mailbox is empty. Queueing a message cancels it. The next receive also clears it. `:hibernate` and `infinity` leave no timeout.
- Effects of one callback are applied, in order, as part of that transition, before any other process runs. A `GenServer.call` suspends the caller (`status: wait`) and enqueues the call. The continuation runs as its own later transition, so other servers can run in between. A cycle of calls, or any state where every process is blocked and no mailbox can progress, is a violation `deadlock (...)` with a shortest trace naming who waits for whom.
- `{:stop, Reason, ...}` runs user `terminate/2` (if defined), delivers any reply, marks that server down, and propagates `:DOWN` and link exit signals before the invariant check. Matching OTP, a catchable `exit/1` or `may_crash` error inside `terminate/2` still delivers the reply from `{:stop, Reason, Reply, State}` and replaces the exit reason, whereas an uncatchable exit signal (`exit/2` to `self()` or an untrapped link exit killing the server during `terminate/2`) skips the reply and resolves the caller as an abrupt exit. A cast or info already in its mailbox is discarded. A call left in that mailbox (or a caller waiting on a server killed mid-`GenServer.call`) is resolved against `expect_exit` (for a client), crashes a `may_crash: true` server caller, or otherwise reports `server NAME is down` / `server NAME stopped (REASON) without a reply`. When a `may_crash: true` server fails a `GenServer.call` because the called server stopped with `:normal` without replying, the caller exits with `{:normal, {GenServer, :call, [target, msg]}}` (a non-`:normal` reason, so untrapped links to the caller die, matching OTP); non-`:normal` call-exit reasons continue to propagate as the bare reason without a call-frame wrapper. Calling an already-down server with `expect_exit:` matches `:noproc`; without `expect_exit:` it is `server NAME is down`.
- **Monitors:** `monitor(:process, Target)` returns a fresh monotonic reference `{:muro_ref, id}`. Monitoring `self()` registers no monitor (`demonitor(ref, [:info])` is `false`). Monitoring an already-dead PID immediately queues `{:DOWN, ref, :process, pid, :noproc}`. Monitoring a registered name (alive or missing/dead) uses `{name, :nonode@nohost}` as the fourth `:DOWN` element. Multiple monitors to the same target produce distinct references and independent `:DOWN` messages. `demonitor/1` and `demonitor/2` support `[:flush]` and `[:info]` matching OTP (`[:info]` returns `true` if still active and `false` if already fired; `[:flush]` removes any queued `{:DOWN, ref, ...}` from the caller's mailbox).
- **Links, `trap_exit`, and exits:** `link/1` is idempotent (double `link` plus single `unlink` removes the link). Linking to an already-dead PID raises `:noproc` when `trap_exit` is `false`, or returns `true` and queues `{:EXIT, pid, :noproc}` when `trap_exit` is `true`. When a process dies, active links propagate `{:EXIT, pid, reason}`: a `:normal` link exit is ignored by an untrapped peer and delivered to a trapping peer; any non-`:normal` exit kills an untrapped peer (without running `terminate/2`, cascading to its own monitors and links) and delivers `{:EXIT, pid, reason}` to a trapping peer. `exit/1` runs `terminate/2` and propagates its reason (including `:kill`, which stays trappable by linked peers, matching OTP). `exit/2` with `:kill` kills unconditionally with `:killed` even when `trap_exit` is `true` and skips `terminate/2`. `exit(self(), :normal)` dies with `:normal` (without `terminate/2`) when `trap_exit` is `false`, or survives and receives `{:EXIT, self(), :normal}` when `trap_exit` is `true`. `exit(other, :normal)` is ignored unless `other` traps exits.
- **Server callback crashes:** by default (`may_crash: false`), any callback or `terminate/2` error (`badarith`, `badmatch`, `function_clause`, `noproc`, etc.) remains an immediate violation even if another server monitors or links to it, so accidental bugs are never silently turned into handled crashes. Setting `may_crash: true` on a server (or at top level for a single-server spec) converts non-`"unsupported_enumerable"` callback errors into observable OTP crash exits with the error atom (without stacktrace payloads, e.g. `:badarith` rather than `{:badarith, stack}`), preserving and applying any earlier `cast`, `send`, or `send_after` effects executed before the error, running `terminate/2`, and notifying monitors, links, and callers. `"unsupported_enumerable"` always remains a violation even when `may_crash: true`.
- The label of a several-server report is the server names (`beam a, b:`). One-server traces keep the previous shape (`c1 call msg -> reply`). Internal calls are lines such as `o1 cast {:buy, 1} calls inventory {:available, 1}` and `inventory call {:available, 1} from o1 -> true`. Client exits/crashes, exit signals, `terminate/2` invocations, and cascading server exits appear as trace steps.

### State-space reduction (`--reduction`)

Both `Muro.Beam.Explorer` and `Muro.Beam.World` support sound state-space reduction controlled by `--reduction auto|symmetry|por|none` (default `auto`, or `reduction: :auto | :symmetry | :por | :none` in Elixir):

- **Client symmetry reduction (`Muro.Beam.Reduction`):** clients whose initial step lists are structurally identical (`===`) are grouped into symmetry orbits. Configurations inserted into the `visited` cache are canonicalized by sorting client states within each orbit while simultaneously permuting sender indices in server mailboxes (and `World` call-waiter / resume `from` client indices). During expansion, when several ready clients in the same orbit have identical local states and identical mailbox/server references, only the first representative is expanded.
- **Soundness guard and automatic fallback:** client symmetry reduction never merges clients whose identity could be observed. If any lowered server uses `handle_call/3`'s `From` (`uses_from?: true`), if any client script contains `:exit_signal`, or if any spec literal, pattern, or predicate contains an opaque PID or monitor reference (`{:muro_pid, _}` or `{:muro_ref, _}`), symmetry reduction is disabled automatically and the explorer falls back to full unreduced client handling. Clients with different messages, `expect`/`expect_exit` patterns, target servers, or follow-up steps are placed in distinct groups and are never merged.
- **Partial-order reduction (POR):**
  - In non-upgrade single-server `Muro.Beam.Explorer`, when POR is enabled and the server mailbox is non-empty, the explorer dispatches the head of the server mailbox immediately rather than interleaving additional client enqueues ahead of it. Because the pure single server has no timeouts, signals, or deadlocks and each client's own queue order is fixed, dispatching the head message commutes cleanly past independent client enqueues and preserves all reachable server states, reply expectations, and complete runs. This rule also allows unbounded cast loops on bounded servers to close instead of growing the mailbox forever. Immediate dispatch is disabled in hot-upgrade mode (so mid-flight upgrades with queued mailboxes remain explicitly explored) and is not used in `Muro.Beam.World` (where timeouts, timers, monitors, links, and deadlocks interact with mailbox emptiness).
  - In both `Explorer` and `World` (in `World`, only when `links == []`, no dead blocked calls exist, and no observable-identity fallback applies), unfolding a ready `{:loop, body}` step is pure client-local expansion and is prioritized as a singleton ample set under the BFS cycle proviso (only when the canonical successor is not already in `visited`, preserving cycle closure and safety reachability).
- **Concrete replayable counterexamples:** the BFS queue stores concrete configurations and concrete traces while only the `visited` set keys on canonicalized configurations. Every violation trace is therefore concrete and directly replayable under unreduced OTP semantics.
- **Comparison and reporting:** pass `--reduction none` (or `reduction: :none`) to run the full unreduced exploration for direct comparison. When reduction actually pruned or collapsed states during a passing run, `format_ok` appends `(symmetry-reduced)`, `(partial-order-reduced)`, or `(symmetry and partial-order reduced)`. Unreduced runs (including automatic fallback) print no suffix.

## Measured cost

The numbers below were measured on the same machine running Elixir 1.20.4 on OTP 29 (`schedulers=2`), taking the median of 5 runs after 1 warmup run for each benchmark. Explorer timings measure pre-lowered books so callback evaluation and search overhead are separated from one-time `lower_file` cost.

### Arbitrary-precision integers (`BInt`) vs previous checked `I64` (`--reduction none`, identical state and transition counts)

| Fixture | Verdict | States / Transitions | Previous `I64` median | `BInt` (`--reduction none`) median | `BInt` (`--reduction auto`) states / trans / median |
| --- | --- | --- | --- | --- | --- |
| `stock_ok` | ok | 10 / 12 | 2.02 ms | 1.12 ms | 5 / 4 / 1.07 ms |
| `stock_bug` | violation | 29 / 39 | 1.76 ms | 1.85 ms | 12 / 12 / 1.72 ms |
| `counter_ok` | ok | 17 / 22 | 13.79 ms | 8.62 ms | 13 / 14 / 10.25 ms |
| `counter_bug` | violation | 33 / 41 | 7.72 ms | 4.07 ms | 15 / 14 / 5.01 ms |
| `record_stock` | ok | 32 / 42 | 28.32 ms | 16.35 ms | 24 / 26 / 17.95 ms |
| `pure_ops_2c` | ok | 119 / 188 | 784.14 ms | 428.47 ms | 61 / 72 / 456.07 ms |
| `inventory_picker` | ok | 40 / 60 | 20.20 ms | 13.73 ms | 40 / 60 / 12.65 ms |

Replacing checked `I64` comparisons and lengths with `BInt`, `Ordering`, and pinned `Nat` primitives also eliminated duplicate `b_cmp` / `b_seq_len` work in `runtime.muro`, making unreduced exploration 32% to 47% faster on the integer-heavy fixtures while supporting arbitrary precision.

- **Lowering (`Beam.lower_file`, median of 5 runs after 1 warmup):** `stock_ok.beam` 47.59 ms (`I64`) vs 30.35 ms (`BInt`), `CounterOk.beam` 48.72 ms vs 43.02 ms, `record_stock.beam` 52.34 ms vs 35.80 ms, `pure_ops.beam` 54.00 ms vs 41.54 ms.
- **Direct `Lower.eval_call` on `pure_ops` (50 calls, median of 5 runs):** `sum` of 10 small ints 4.982 ms/call (`I64`) vs 3.490 ms/call (`BInt`); `sum` of 10 integers scaled by `2^200` 3.281 ms/call (`BInt`, confirming O(1) `NatPrim` arithmetic with no Peano slowdown on huge integers); `classify(42)` 80.912 ms/call (`I64`) vs 52.795 ms/call (`BInt`); `set_tag` 81.579 ms/call (`I64`) vs 50.051 ms/call (`BInt`).
- **4 identical clients (`stock_ok`, `init: 4`, 2 `:reserve` calls per client, median of 5 runs after 1 warmup):**
  - `--reduction none`: 1,689 states, 3,216 transitions, 6.26 ms
  - `--reduction symmetry`: 99 states, 168 transitions, 3.58 ms (17.1x fewer states)
  - `--reduction por`: 297 states, 432 transitions, 3.39 ms (5.7x fewer states)
  - `--reduction auto`: 35 states, 40 transitions, 3.02 ms (48.3x fewer states, 80.4x fewer transitions)

## CLI

```
muro lower --from beam stock_bug.beam --spec stock_bug.exs
muro lower --from beam stock_ok.beam --spec stock_ok.exs --check
muro lower --from beam stock_ok.beam --spec stock_ok.exs --reduction none
muro lower --from beam v1/res_server.beam --to v2/res_server.beam --spec upgrade.exs
muro lower --from beam stock_ok.beam --print-muro
muro lower --from beam stock_ok.beam -o stock_ok.muro
muro lower --from beam stock_ok.beam --spec stock_ok.exs --fuel 50000 --max-states 200000
```

`muro lower --from beam` shares `--from`, lowered-book output (standard output with `--print-muro`, or `-o`/`--out PATH`), and refusal reporting (exit 1, refusal message on standard error, empty standard output, and `-o` never written) with `--from rust`. `-o`/`--out` does not combine with `--check` or `--to` (pass `--print-muro` alongside `--spec` when using `--spec` only to select one module among several `.beam` files).

Passing run (default `--reduction auto`):

```
Muro v0.29.67
beam stock_ok: holds in 5 reachable states, 4 transitions (symmetry and partial-order reduced)
```

With `--reduction none`, the same check explores the full unreduced graph (`beam stock_ok: holds in 10 reachable states, 12 transitions`).

Violation (exits 1, trace on standard error):

```
beam stock_bug: violation (invariant failed: state.stock >= 0)
explored 12 reachable states, 12 transitions
counterexample (5 steps):
  0. init(1) [test/fixtures/beam/stock_bug.erl:5]
     state: %{stock: 1}
  1. c1 call :available -> true [test/fixtures/beam/stock_bug.erl:8]
     state: %{stock: 1}
  2. c2 call :available -> true [test/fixtures/beam/stock_bug.erl:8]
     state: %{stock: 1}
  3. c1 call :reserve -> :ok [test/fixtures/beam/stock_bug.erl:10]
     state: %{stock: 0}
  4. c2 call :reserve -> :ok [test/fixtures/beam/stock_bug.erl:10]
     state: %{stock: -1}
violation: invariant failed: state.stock >= 0
  state: %{stock: -1}
```

A call cycle (exits 1):

```
beam a, b: violation (deadlock (a waits for b; b waits for a))
explored 4 reachable states, 3 transitions
counterexample (5 steps):
  0. a init(:b) [test/fixtures/beam/ping_cycle.erl:5]
     state: %{a: :b}
  1. b init(:a) [test/fixtures/beam/ping_cycle.erl:5]
     state: %{b: :a, a: :b}
  2. a call :ping calls b :ping [test/fixtures/beam/ping_cycle.erl:8]
     state: %{b: :a, a: :b}
  3. b call :ping calls a :ping [test/fixtures/beam/ping_cycle.erl:8]
     state: %{b: :a, a: :b}
  4. deadlock (a waits for b; b waits for a)
violation: deadlock (a waits for b; b waits for a)
  state: %{b: :a, a: :b}
```

## Trust and limits

- **What is checked:** the stated `invariant`, call `expect` / `expect_exit` patterns, and `ensures` condition, over all interleavings of the given client scripts within `--max-states` and `--fuel`, for the lowered Muro terms under the documented subset semantics. That includes `handle_info/2`, `terminate/2`, raw `{:info, msg}` steps, `send_after` messages at a nondeterministic later point, integer timeouts while a mailbox is empty, stop returns, caller PIDs from `From`, monitors and `:DOWN` messages, links, `trap_exit`, explicit exits, client exits and crashes, opt-in `may_crash` server crash propagation, and calls and casts between the named servers. It is a finite search, not a proof that every schedule of a real node is safe.
- **Elixir model checking, not a proof:** like the temporal and keyed-family searches in [Temporal](temporal.md), this explorer remains finite model checking in Elixir (including for unbounded client turns with `{:repeat, steps}` / `{:loop, steps}` and under `--reduction`). It does not prove safety or liveness for unbounded numbers of concurrent clients, arbitrary init arguments, infinite state spaces that do not close within `--max-states`, or a timer that is armed again on every message. `agda/Muro/Tower/Control.agda` (`--safe --without-K`) formally proves separated-authority token non-forgery, zero-IPC handler fusion soundness, and `Always` safety invariant transfer plus capability non-resurrection across quiescent live `code_change` hot-swaps with in-flight FIFO mailboxes and blocked callers over abstract `Sys`/`Span` models (`CoupledSys`, `UpgradeSys`, `upgradeSpan`, `ReservationUpgrade`), and `agda/Muro/NatPrim.agda` formally proves the pinned `Nat` primitive operations used by `BInt`; neither models Core Erlang decoding, `Muro.Beam.Lower`, `Muro.Beam.Reduction`, `Muro.Beam.Explorer`, or `Muro.Beam.World`.
- **Unproved lowering:** the ELTE Core Erlang Formalization is the intended reference semantics, and reading `core_v1` aligns the front end with its Core Erlang syntax, but no proof relates this lowering to ELTE or to BEAM execution yet. The lowered Muro book is type-checked by `Muro.Check.check_sig/2`, and ExUnit differential tests run pure callbacks, including arbitrary-precision integer operations, pure `handle_info/2`, and pure `lists`/`Enum` calls, directly on the BEAM VM and compare replies and states against `Muro.Check.normalize/3`. Multi-version compiler-shape tests verify that the same Erlang and Elixir modules compiled across Elixir 1.18 and 1.20 and OTP 27, 28, and 29 (via recorded Core Erlang fixtures and live compilation) lower to the same BEAM behavior. Callbacks that send, arm a timer, or suspend on `GenServer.call` are not replayed on the VM, because the VM would perform those effects. A Muro semantics of this subset is [Core Erlang semantics](core-erlang.md). In that model, `lower_agrees` is the formally proved agreement of the pure first-order expression fragment. The Elixir lowering function is a different definition, and the correspondence with it is stated on that page and is unchecked.
- **Arbitrary-precision integers:** BEAM integers (and ELTE's `Integer`) are lowered as arbitrary-precision integers (`BInt` over pinned `Nat`), matching BEAM and ELTE `Z` for literals, guards, arithmetic, comparisons, patterns, and decoding back to Elixir terms, with `b_err "badarith"` on division or remainder by zero. One minor ERTS quirk is not replicated: ERTS's `erlang:is_record/3` rejects oversized `Size` arguments outside its architecture-dependent machine fixnum range with `badarg`, whereas the lowered runtime compares the tuple length against `Size` directly in arbitrary precision.
- **Synchronous `exit/2` signal cascades:** in `Muro.Beam.World`, `exit/2` applies link cascades atomically inside the caller's callback turn rather than interleaving asynchronously with later statements in the same callback. On live BEAM, a callback that calls `Process.exit(linked_peer, :boom)` and immediately returns a reply can occasionally reply before the returning link signal kills it.

## Out of scope (follow-ups)

The following constructs and features are outside this slice and are refused or unimplemented:

- `handle_continue/2` and `format_status/1,2`
- `gen_server:reply/2`, using the reply tag of `handle_call/3`'s `From`, or returning `{noreply, State}` from `handle_call/3`
- `erlang:monitor/3` / `Process.monitor/2` (such as monitor aliases), non-`:process` monitors (`:port`, `:time_offset`), remote `{Name, Node}` monitors, `process_flag` flags other than `:trap_exit`, `process_flag/3`, and `erlang:make_ref/0`
- Stacktrace tuples in crash reasons (under `may_crash: true`, callback errors propagate the bare error atom such as `:badarith` rather than `{:badarith, stacktrace}`), `erlang:error/1`, and `erlang:throw/1`
- Sending, casting, calling, or arming timers aimed at client PIDs (client processes have scripts, not general mailboxes)
- Finite `GenServer.call/3` timeouts (only `infinity` is accepted). Client-side call deadlines are not modeled.
- `receive`, `spawn`, ETS, process dictionary, I/O, and remote calls outside the allowlist above
- Hot upgrade combined with `handle_info`, `terminate`, timers, timeout or stop returns, monitors, links, exits, `From`, effects, or several servers
- `GenServer.call/2` inside `init/1` or `terminate/2`, and `GenServer.call/2` or world primitives inside a guard or inside a recursive local helper
- Clock time. Timer and timeout integers are not durations. A loop that arms another timer on every message is bounded only by `--max-states`.
- Floats, binaries/bitstrings, escaping, dynamic, or effectful anonymous functions (`fun`), comprehensions / `letrec`, and non-structural recursion
- Library functions outside the pure allowlist above, `Enumerable` dispatch on struct maps (`%{__struct__: mod}` with atom `mod`) or streams, and order-dependent `Enum` operations on non-empty plain maps
- Erlang native records (`-record #name{...}`), which are not tagged tuples: construction, update, field access (`record_field`), record patterns, `is_record`/1, and the `is_native_record` / `is_record_accessible` wrappers around a native update (#549)
- Unbounded numbers of concurrent clients (the set of client scripts is fixed per spec), fairness or liveness temporal properties over infinite runs, and infinite state spaces that do not close within `--max-states`
- Emitting checked properties back as ExUnit or Common Test suites
- A machine-checked proof relating the Core Erlang lowering to the ELTE Core Erlang Formalization. The subset semantics is [Core Erlang semantics](core-erlang.md). That page checks `lower_agrees` for the pure fragment inside the Muro model, and it leaves the correspondence with this Elixir lowering and with ELTE unchecked.
