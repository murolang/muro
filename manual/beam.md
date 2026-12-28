---
title: BEAM lowering
slug: beam
order: 38
summary: muro lower --from beam lowers compiled Erlang gen_server and Elixir GenServer modules from Core Erlang into Muro terms and checks bounded client interleavings, handle_info, timers, several servers, and quiescent code_change/3 hot upgrades under OTP mailbox semantics.
---

# BEAM lowering

`muro lower --from beam` reads compiled `.beam` files (Erlang `gen_server` or Elixir `GenServer`) as Core Erlang, lowers their callbacks into Muro terms, checks the lowered book with `Muro.Check.check_sig/2`, and checks every bounded interleaving of a client-behaviour spec (and optional hot code upgrade via `code_change/3`) under OTP mailbox semantics. Sends, casts, `send_after` timers, and `GenServer.call` from inside a callback are data returned by the lowered term. The explorer applies them. A single pure server still explores as before. Several named servers, `handle_info/2`, and timers use the same mailbox rules across processes.

```
muro lower --from beam FILE.beam ... --spec SPEC.exs [--check] [--fuel N] [--max-states N]
muro lower --from beam V1.beam --to V2.beam --spec SPEC.exs [--check]
muro lower --from beam FILE.beam ... --print-muro [--spec SPEC.exs] [--fuel N] [-o OUT.muro]
muro lower --from beam FILE.beam ... -o OUT.muro [--fuel N]
mix muro.lower --from beam FILE.beam ... --spec SPEC.exs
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
- **Skipping `use GenServer` defaults:** Elixir's `use GenServer` injects default implementations for `child_spec/1`, `code_change/3`, `terminate/2`, `handle_info/2`, `handle_cast/2`, and `handle_call/3` whose `c_fun` definition carries `{:file, ".../lib/elixir/lib/gen_server.ex"}` in its Core annotations (the Elixir standard-library source, or the installed `GenServer` source path), and injects a default `init/1` marked `:compiler_generated`. User-defined callbacks carry the user's own source file without `:compiler_generated`. A user file whose path ends in `lib/gen_server.ex` is not that standard-library file, so its `handle_call/3`, `handle_cast/2`, and `handle_info/2` are kept. The front skips injected boilerplate defaults in single-module lowering (and lowers `use GenServer`'s default `code_change/3` `{:ok, state}` when that module is an upgrade target without a user-defined `code_change/3`) while refusing any user-defined `terminate/2`, `handle_continue/2`, or `format_status/1,2` in both `.erl` and `.ex` modules. A user-defined `handle_info/2` is kept and checked. The injected default `handle_info/2` is still skipped, and a message delivered to a server with no user `handle_info/2` is a violation (`no handle_info/2`), not a silent noreply.

## ELTE Core Erlang Formalization mapping

The ELTE Core Erlang Formalization (`src/BigStep/Syntax.v` and `src/Syntax.v`) is the intended reference semantics for this front. No proof relates the lowering to it yet.

### Core Erlang syntax accepted by this front

| Core Erlang (`cerl`) construct | Accepted form in this front | ELTE constructor (`src/BigStep/Syntax.v`) | Status relative to ELTE |
| --- | --- | --- | --- |
| `c_literal` (atom) | Atom literal (in patterns, guards, expressions) | `Atom` / `PLit` / `ELit` | In syntax and semantics |
| `c_literal` (integer) | Signed 64-bit integer literal | `Integer` / `PLit` / `ELit` | In syntax (`Z`); checked `I64` range is tested only |
| `c_literal` (`[]`) | Empty list | `PNil` / `ENil` | In syntax and semantics |
| `c_literal` (compound list, tuple, map) | Closed constant list, tuple, or map decomposed recursively | `ECons`/`ETuple`/`EMap` (`PCons`/`PTuple`/`PMap`) | In syntax; map subset-pattern gap noted below |
| `c_var` (pattern) | Linear pattern variable | `PVar` | In syntax and semantics |
| `c_var` (expression) | Bound variable reference | `EVar` | In syntax and semantics |
| `c_var` (`c_fname`, callee of `c_apply`) | Local module function identifier `'f'/n` | `EFunId` | In syntax and semantics |
| `c_fun` (top-level module def only) | Callback or reachable local helper definition (nested `fun` refused) | `EFun` / `TopLevelFunction` | In syntax and semantics |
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
| `c_call` (pure allowlist) | Inter-module BIF / pure remote call `call M:F(args)` | `ECall` | In syntax; per-BIF coverage listed below |
| `c_primop` (`'match_fail'` only) | Compiler-generated `primop 'match_fail'(Reason)` catch-all only | `EPrimOp` (`PMatchFail`) | In syntax and semantics (`src/BigStep/Auxiliaries.v`, `src/Auxiliaries.v`) |
| `c_try` (guard wrapper only) | Compiler-generated `try G of <Try> -> Try catch <T, R> -> 'false'` in guards only | `ETry` | In syntax and semantics (general `try` in expressions is refused) |
| `c_letrec` | Always refused (`receive`, comprehensions, general `letrec`) | `ELetRec` | Refused by this front |

### BIFs and constructs that are tested only

Checking ELTE's `src/BigStep/Auxiliaries.v`, `src/BigStep/ModuleAuxiliaries.v`, `src/BigStep/Helpers.v`, `src/Auxiliaries.v`, `src/Matching.v`, `src/SideEffects.v`, and `src/Interpreter/StepFunctions.v`:

- **BIFs covered by both `src/BigStep/Auxiliaries.v` and `src/Auxiliaries.v`:** `erlang`: `+`/1, `+`/2, `-`/1, `-`/2, `*`/2, `div`/2, `rem`/2, `abs`/1, `and`/2, `or`/2, `not`/1, `==`/2, `=:=`/2, `/=`/2, `=/=`/2, `<`/2, `=<`/2, `>`/2, `>=`/2, `is_number`/1, `is_integer`/1, `is_atom`/1, `is_boolean`/1, `length`/1, `tuple_size`/1, `hd`/1, `tl`/1, `element`/2, `setelement`/3, and `error`/1 (accepted here only inside recognized compiler-generated error branches), plus primop `match_fail`/1.
- **BIFs covered in `src/Auxiliaries.v` (FrameStack/Concurrent) only, not in `src/BigStep/Auxiliaries.v`:** `maps:get/2`, `maps:get/3`, `maps:put/3`. Treated as **tested only** with respect to `BigStep`.
- **Accepted BIFs outside ELTE (tested only):**
  - `erlang`: `min`/2, `max`/2, `xor`/2, `is_tuple`/1, `is_list`/1, `is_map`/1, `is_record`/2, `is_record`/3, `map_size`/1, `is_map_key`/2, `map_get`/2.
  - `maps`: `is_key`/2, `remove`/2, `size`/1.
  - `Map` (`Elixir.Map`): `get`/2, `get`/3, `put`/3, `has_key?`/2, `delete`/2.
- **Accepted syntax and semantic differences outside ELTE (tested only):**
  - Pattern aliases (`c_alias`: `Var = Pat`), absent from ELTE `Pattern`.
  - Subset map pattern matching (`~{K := P}~` matching maps with extra keys); ELTE's `PMap` in `src/BigStep/Helpers.v` and `src/Matching.v` matches the full map entry list pairwise in order.
  - Map update expressions (`~{K => V | M}~` and `~{K := V | M}~`, with base map `M` and `:exact` key existence check); ELTE's `EMap` models only fresh map literals.
  - Compiler-generated Elixir dot/struct field access (`elixir_erl_pass:no_parens_remote/2` fallback), lowered as `maps:get(field, target)`.
  - Tuple records: tagged tuples, `setelement` updates, compiler-generated `badrecord` fallbacks, and `is_record`/2 and `is_record`/3. Native records are refused.
  - Checked signed 64-bit integer arithmetic (`I64`, returning `b_err "overflow"` on overflow) versus arbitrary-precision `Z` in ELTE.
  - OTP `gen_server` / `GenServer` callback dispatch and the bounded BFS client interleaving explorer (ELTE models raw concurrent processes in `src/Concurrent/`, not OTP `gen_server` behaviour conventions).

## Supported subset

Any construct outside the subset below is refused before lowering or exploration. Refusal never approximates.

### Module and callbacks

- Required: `init/1`, plus at least one of `handle_call/3` or `handle_cast/2`. Optional: user `handle_info/2`, and exported `code_change/3` (required on an upgrade target; Elixir `use GenServer` supplies a default `{:ok, state}` when `code_change/3` is not overridden, whereas an Erlang `gen_server` upgrade target must export `code_change/3`).
- Return shapes (validated statically across every tail path, including `let`, `seq`, branches of `case`, and tail calls into local helpers):
  - `init/1` must return `{ok, State}`.
  - `handle_call/3` may return `{reply, Reply, State}`, `{reply, Reply, State, Timeout}`, `{stop, Reason, Reply, State}`, or `{stop, Reason, State}`. `{noreply, ...}` from `handle_call/3` is refused. `{stop, Reason, State}` (no reply) is a violation when that call runs.
  - `handle_cast/2` and `handle_info/2` may return `{noreply, State}`, `{noreply, State, Timeout}`, or `{stop, Reason, State}`.
  - `code_change/3` (when defined) must return `{ok, State}`.
  - Any other return shape (such as `ignore`, `{error, Reason}` from `code_change/3`, or `{continue, ...}`) is refused.
  - `Timeout` is an integer `>= 0` (armed only while that server's mailbox is empty; `0` is included), `infinity`, or `hibernate`. A negative integer is a violation (`negative timeout`). Any other timeout term is a violation (`unsupported timeout ...`). `infinity` and `hibernate` do not arm a timeout. `:hibernate` does not deliver `:timeout`. The integer's magnitude is not a clock: the timeout may be the next thing that runs whenever the mailbox is empty.
- The `From` argument of `handle_call/3` may only be an unused variable. Destructuring `From` or referencing it free in any guard, pattern, or body expression (including `gen_server:reply/2` or returning `From`) is refused.
- User-defined `handle_continue/2`, `terminate/2`, `format_status/1`, and `format_status/2` are refused.
- Local helper functions in the same module that are transitively called via `apply 'f'/n(...)` by `init/1`, `handle_call/3`, `handle_cast/2`, `handle_info/2`, or `code_change/3` are validated and lowered into the Muro book. Unreachable non-callback functions (such as `start_link/1`, `__info__/1`, `__struct__/0,1`, `module_info/0,1`) are ignored. A helper that performs a `GenServer.call` is inlined when it is not recursive. `GenServer.call/2` inside a recursive local helper is refused. Effectful helpers must stay structurally recursive in the same way as pure helpers. Effects and `GenServer.call/2` inside a guard are refused. `GenServer.call/2` inside `init/1` is refused.

### Data

- Signed 64-bit integers (`-9223372036854775808` through `9223372036854775807`). Integer literals outside this range are refused.
- Atoms (including `true`, `false`, `nil`, and Elixir module atoms).
- Tuples of arbitrary arity. An Erlang tuple record is a tuple of this kind: the first element is the record tag and the rest are the fields.
- Proper and improper lists (`[]`, `[H | T]`; note that Erlang charlists compile to integer lists in Core Erlang). `is_list/1` is true for `[]` and for any cons cell, including an improper list such as `[1 | 2]`, matching BEAM. `length/1` yields `b_err "badarg"` when a tail is not `[]`.
- Maps with literal keys (atoms, integers, `[]`, and tuples, lists, or maps of literals) in map literals, map updates (`=>` and `:=`), and map patterns (`:=`).
- Plain Elixir structs (`defstruct`), which compile to maps carrying the `:__struct__` atom key.

Floats, binaries/bitstrings, PIDs, references, ports, and funs are refused.

### Accepted compiler-generated Core Erlang shapes

OTP's Core compiler and Elixir's compiler emit specific compiler-generated shapes (marked with `:compiler_generated` annotations on clauses or terms). This front accepts only the exact shapes below when they have the same meaning as a supported subset construct, and refuses all other `try`, `primop`, `erlang:error`, and `elixir_erl_pass` uses:

1. **Function clause dispatch `case`:** a top-level `case` over the function's formal parameters annotated `{:function, {Name, Arity}}`, optionally ending with a `:compiler_generated` catch-all clause calling `primop 'match_fail'({'function_clause', ...})`.
2. **Compiler-generated `match_fail` fallbacks:** a `:compiler_generated` clause inside `case` with guard `'true'` whose body is `primop 'match_fail'` (optionally preceded by pure term-reconstructing `let` bindings for unboxed tuple scrutinees) with tag `case_clause`, `badmatch`, `if_clause`, `function_clause`, `badmap`, `badkey`, or `badrecord`.
3. **Compiler-generated map update guard:** `case <> of (<> when call 'erlang':'is_map'(M) -> ~{... | M}~ -| ['compiler_generated']); (<> when 'true' -> primop 'match_fail'({'badmap', M}) -| ['compiler_generated']) end`, collapsed directly to a map update on `M` (which yields `b_err "badmap"` if `M` is not a map).
4. **Compiler-generated guard error trap (guards only):** `try Arg of <Try> -> Try catch <T, R> -> 'false'` inside a `when` guard, lowered via `b_catch_false` so a guard exception evaluates to `'false'`. Signed 64-bit overflow stays `b_err "overflow"` and propagates out of the guard. Any `try` in expression position or with a different handler is refused.
5. **Compiler-generated guard short-circuit `case` (guards only):** a 2- or 3-clause `:compiler_generated` boolean `case` inside a `when` guard (compiled from Elixir `and`/`or`/`&&`/`||`/`!` or Erlang `andalso`/`orelse`) matching `<'true'>`, `<'false'>`, and optionally `<V> -> call 'erlang':'error'({'badarg', V})`.
6. **Compiler-generated Elixir struct/map field read (`target.field`):** a 2-clause `:compiler_generated` `case` whose first clause matches `~{'field' := V1}~ -> V1` and whose second clause matches `V2` and runs a `:compiler_generated` `case` on `call 'elixir_erl_pass':'no_parens_remote'(V2, 'field')` handling `{ok, V3} -> V3`, `{error, V4} -> call 'erlang':'error'(V4)`, and `case_clause`. Accepted strictly as map/struct field lookup (`maps:get(field, target)`); non-map targets yield `b_err "badmap"` rather than dispatching a dynamic 0-arity remote call on an atom.
   The accepted shape is the one Elixir 1.20 emits. Older compilers emit a different shape (for example Elixir 1.18 emits two clauses ending in `erlang:error({'badkey', ...})`), and that shape is refused. Compiler shapes across Elixir and OTP versions are tracked in #554.
7. **Compiler-generated Elixir `badbool` and `cond_clause` fallbacks:** a `:compiler_generated` clause `<V> -> call 'erlang':'error'({'badbool', Op, V})` (`Op` in `and`, `or`), and the final fallback `call 'erlang':'error'('cond_clause')` of a 2-clause boolean or truthy-guard Elixir `cond` `case` (or marked `:compiler_generated`).

### Expressions, patterns, guards, and pure BIFs

- Patterns: variables, pattern aliases (`Var = Pat`), integer literals, atom literals, `[]`, `[H | T]`, tuples, maps (`:=`), and plain structs. (Non-linear and pinned patterns are already lowered to linear Core patterns plus `erlang:'=:='/2` guards.)
- Guards: Core `let`, `try` (guard wrapper), compiler-generated boolean short-circuit `case`, literals, variables, data constructors, and pure `:erlang` guard BIFs (`+`/1, `+`/2, `-`/1, `-`/2, `*`/2, `div`/2, `rem`/2, `abs`/1, `min`/2, `max`/2, `not`/1, `and`/2, `or`/2, `xor`/2, `==`/2, `/=`/2, `=:=`/2, `=/=`/2, `<`/2, `=<`/2, `>`/2, `>=`/2, `is_integer`/1, `is_number`/1, `is_atom`/1, `is_boolean`/1, `is_tuple`/1, `is_list`/1, `is_map`/1, `is_record`/2, `is_record`/3, `length`/1, `hd`/1, `tl`/1, `tuple_size`/1, `map_size`/1, `element`/2, `is_map_key`/2, `map_get`/2). A failing guard expression evaluates to false for that clause. Signed 64-bit overflow inside a guard is not a guard failure: it propagates as `b_err "overflow"`, and a later clause does not run. `is_record`/1 tests for a native record (and the compiler also emits it around a native-record update), so it is refused.
- Control flow: multi-clause function heads, `case` (including 0-arity `case <>` for Erlang `if`, multi-value `case <e1, ...>`, Elixir `if` and `cond`, and `=` pattern matching), single- and multi-variable `let`, `do` sequencing (`seq`), and Elixir map/struct field access (`state.field`).
- Local calls (`apply 'f'/n(...)`) to pure functions of the same module (subject to Muro's structural recursion checker).
- Pure BIF and remote call allowlist:
  - `:erlang`: `+`/1, `+`/2, `-`/1, `-`/2, `*`/2, `div`/2, `rem`/2, `abs`/1, `min`/2, `max`/2, `not`/1, `and`/2, `or`/2, `xor`/2, `==`/2, `/=`/2, `=:=`/2, `=/=`/2, `<`/2, `=<`/2, `>`/2, `>=`/2, `is_integer`/1, `is_number`/1, `is_atom`/1, `is_boolean`/1, `is_tuple`/1, `is_list`/1, `is_map`/1, `is_record`/2, `is_record`/3, `element`/2, `setelement`/3, `tuple_size`/1, `length`/1, `hd`/1, `tl`/1, `map_size`/1, `is_map_key`/2, `map_get`/2.
  - `:maps`: `get`/2, `get`/3, `put`/3, `is_key`/2, `remove`/2, `size`/1.
  - `Map` (`Elixir.Map`): `get`/2, `get`/3, `put`/3, `has_key?`/2, `delete`/2.

Effects, returned as data and applied by the explorer (not executed while the callback runs):

- `gen_server:cast/2` and `GenServer.cast/2`.
- `gen_server:call/2` and `GenServer.call/2`. `call/3` is accepted only when the timeout argument is the literal atom `infinity`. A finite client timeout is refused (`GenServer.call/3 timeout is not supported`).
- `erlang:'!'/2`, `erlang:send/2`, and `send/2`. `send/3` options are refused.
- `erlang:send_after/3` (time, destination, message) and `Process.send_after/3` (destination, message, time). `send_after/4` options are refused. The time expression is evaluated. A negative time is `negative timeout`. Any other non-integer time is `unsupported timeout`. The return value is modeled as `:ok` rather than a timer reference. The magnitude is ignored: the message may arrive at any later explored point, and it is delivered before a run counts as complete.
- `erlang:self/0`, lowered as a pid token `{:muro_pid, Name}` for the server that is running the callback. On a one-server spec the name is the module atom.

A cast or send to a name or pid that is not one of the spec's servers is a violation (`no server registered as ...`). Aimed at a server listed later in `servers:` that has not started yet during an earlier server's `init/1`, it is `server NAME has not started`. The same operation aimed at a server that has already stopped is `server NAME is down`. A cast or info that was already in the mailbox when the server stopped is discarded, not that error. `erlang:monitor/2`, `demonitor`, `link`, `unlink`, `receive`, `spawn`, ETS, I/O, the process dictionary, `try`/`catch` in expressions, `fun`, comprehensions / `letrec`, arbitrary `primop`, dynamic or higher-order calls, and any other remote call are refused.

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
data BVal : Type where
  b_int   : Π (+ n : I64) → BVal
  b_atom  : Π (+ s : String) → BVal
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
```

- Integers use Muro's `I64` word type. Arithmetic uses checked operations (`addc`, `subc`, `mulc`, `divi`, `remi`); signed 64-bit overflow returns `b_err "overflow"` and division by zero or `INT64_MIN div -1` returns `b_err "badarith"`, rather than wrapping silently.
- Atoms use `String` with `strEq` and a `bytesFold` lexicographical comparison (`b_str_cmp`), covering arbitrary Erlang and Elixir atom spellings including module names.
- Maps are stored as canonical `b_kv` chains sorted in Erlang term order (`number < atom < tuple < map < nil < list`, with equal-size tuples compared elementwise and equal-size maps compared by keys then values). Canonical ordering makes map equality structural and gives every state a unique representation for visited-state caching.
- Strict evaluation and error propagation go through `b_bind`. Guard error traps (`try ... catch -> 'false'`) use `b_catch_false`. Guard exceptions other than signed overflow yield `b_atom "false"`. `b_err "overflow"` propagates out of the guard. Pattern-match fallbacks use continuation thunks (`b_try_val` and `b_try_step`) so multi-clause functions stay linear in term size while preserving Muro's structural recursion check for recursive local helpers.
- Each lowered callback (`beam_init`, `beam_handle_call`, `beam_handle_cast`, optional `beam_handle_info`, and optional `beam_code_change`) returns a `BStep`. A pure callback is `b_step`. A callback that sends, casts, or arms a timer is `b_step_fx` with those effects as a list of tuples. A `GenServer.call` inside a callback is `b_suspend` plus a continuation `beam_cont_N` that resumes when the reply is known. The callback itself stays pure: `Muro.Check.normalize/3` does not deliver messages. `Muro.Beam.Lower` keeps a table mapping `{callback, clause_index}` to `{module, arity, file, line, col}`. The returned `clause_index` identifies the source clause that fired.
- `--print-muro` writes the complete lowered book for a single target module (with clause-to-`file:line` header comments, including `beam_code_change` when the module defines `code_change/3`) as valid Muro source that parses back with `Muro.Parser.parse/1` and passes `Muro.Check.check_sig/2`. `--print-muro` does not combine with `--to`.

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
- `servers` (optional): keyword list or map of named servers, in source order. Each value is `%{module: Module, init: Arg}`. This replaces top-level `module` and `init` (`spec cannot set both :servers and :module`). The same module may be started under two names. Init runs in source order. With `servers`, every client step names its server. The invariant and `ensures` receive a map `%{name => state}`.
- `clients` (required): non-empty list of `{name, steps}` entries (or plain `[steps]` lists, named `client_1`, `client_2`, ...). Each step is one of:
  - `{:call, msg}` or `{:call, msg, expect: pattern}`: synchronous call to the only server. With `servers`, this form is an error (`name the server`).
  - `{:call, server, msg}` or `{:call, server, msg, expect: pattern}`: the same, addressed to a started name.
  - `{:cast, msg}` and `{:cast, server, msg}`: asynchronous cast.
  - `{:info, msg}` and `{:info, server, msg}`: a raw message, delivered to `handle_info/2` (not wrapped as a call or cast).
  - `{:branch, left_steps, right_steps}`: nondeterministic choice; the explorer searches both branches.
  - `{:if_reply, pattern, then_steps, else_steps}`: branch based on whether the most recent call's reply matches `pattern`.
  - `{:case_reply, [{pattern, steps}, ...]}`: multi-way branch based on whether the most recent call's reply matches each pattern; first matching pattern wins, and an unmatched reply is a violation.
  - `[]` is a keyword list, so `{:call, server, []}` is an unaddressed call whose message is `server` and whose options are empty. An addressed call with an empty message is `{:call, server, [], opts}`.
- `invariant` (optional): 1-argument pure predicate `fn state -> ... end` over the server state (or over the `%{name => state}` map when `servers` is set), checked after `init/1` and after every callback that finishes (overridden after a hot upgrade by `upgrade.invariant` when given). It is not checked in the middle of a callback that is blocked on `GenServer.call`.
- `ensures` (optional): 1-argument pure predicate `fn state -> ... end` checked at the end of every complete run (empty mailboxes, no pending timer, no armed timeout, every server ready or stopped, and all clients finished). A pending `send_after` is delivered before the run is complete, so `ensures` does not see the state from before that timer.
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

A one-server module whose callbacks are pure `init` / `handle_call` / `handle_cast` (no `handle_info`, no send, no timer, no timeout or stop tuple) stays on `Muro.Beam.Explorer`. Anything else, and every `servers:` spec, is `Muro.Beam.World`. Hot upgrade is refused together with `handle_info`, timers, timeouts, effects, or several servers.

`Muro.Beam.Explorer` performs a bounded breadth-first search (BFS) over configurations `{server_state, mailbox, clients}`:

- `init/1` runs first on `spec.init`. Its resulting state is checked against `invariant`.
- At each configuration, any ready client may take its next step:
  - `{:cast, msg}` appends `{:cast, client, msg}` to the server mailbox and leaves the client ready.
  - `{:call, msg, opts}` appends `{:call, client, msg}` to the server mailbox and blocks that client until the server processes its call and delivers the reply.
  - `{:branch, left, right}` produces two successor configurations, one for each branch.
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
- `{:stop, Reason, ...}` marks that server down before the invariant check. A cast or info already in its mailbox is discarded. A call left in that mailbox is `server NAME is down`, because the caller is blocked. A later cast, call, send, or info aimed at a server that is already down is the same error. A call that stops without a reply is `server NAME stopped (REASON) without a reply`.
- The label of a several-server report is the server names (`beam a, b:`). One-server traces keep the previous shape (`c1 call msg -> reply`). Internal calls are lines such as `o1 cast {:buy, 1} calls inventory {:available, 1}` and `inventory call {:available, 1} from o1 -> true`.

## CLI

```
muro lower --from beam stock_bug.beam --spec stock_bug.exs
muro lower --from beam stock_ok.beam --spec stock_ok.exs --check
muro lower --from beam v1/res_server.beam --to v2/res_server.beam --spec upgrade.exs
muro lower --from beam stock_ok.beam --print-muro
muro lower --from beam stock_ok.beam -o stock_ok.muro
muro lower --from beam stock_ok.beam --spec stock_ok.exs --fuel 50000 --max-states 200000
```

`muro lower --from beam` shares `--from`, lowered-book output (standard output with `--print-muro`, or `-o`/`--out PATH`), and refusal reporting (exit 1, refusal message on standard error, empty standard output, and `-o` never written) with `--from rust`. `-o`/`--out` does not combine with `--check` or `--to` (pass `--print-muro` alongside `--spec` when using `--spec` only to select one module among several `.beam` files).

Passing run:

```
Muro v0.29.28
beam stock_ok: holds in 10 reachable states, 12 transitions
```

Violation (exits 1, trace on standard error):

```
beam stock_bug: violation (invariant failed: state.stock >= 0)
explored 29 reachable states, 39 transitions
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

- **What is checked:** the stated `invariant`, call `expect` patterns, and `ensures` condition, over all interleavings of the given client scripts within `--max-states` and `--fuel`, for the lowered Muro terms under the documented subset semantics. That includes `handle_info/2`, raw `{:info, msg}` steps, `send_after` messages at a nondeterministic later point, integer timeouts while a mailbox is empty, stop returns, and calls and casts between the named servers. It is a finite search, not a proof that every schedule of a real node is safe.
- **Elixir model checking, not a proof:** like the temporal and keyed-family searches in [Temporal](temporal.md), this explorer is finite model checking in Elixir. It does not prove safety or liveness for unbounded clients, arbitrary init arguments, unbounded turns, or a timer that is armed again on every message. `agda/Muro/Tower/Control.agda` (`--safe --without-K`) proves separated-authority token non-forgery, zero-IPC handler fusion soundness, and `Always` safety invariant transfer plus capability non-resurrection across quiescent live `code_change` hot-swaps with in-flight FIFO mailboxes and blocked callers over abstract `Sys`/`Span` models (`CoupledSys`, `UpgradeSys`, `upgradeSpan`, `ReservationUpgrade`); it does not model Core Erlang decoding, `Muro.Beam.Lower`, `Muro.Beam.Explorer`, or `Muro.Beam.World`.
- **Unproved lowering:** the ELTE Core Erlang Formalization is the intended reference semantics, and reading `core_v1` aligns the front end with its Core Erlang syntax, but no proof relates this lowering to ELTE or to BEAM execution yet. The lowered Muro book is type-checked by `Muro.Check.check_sig/2`, and ExUnit agreement tests run each fixture's pure callbacks, including pure `handle_info/2`, directly on the BEAM VM and compare replies and states against `Muro.Check.normalize/3`. Callbacks that send, arm a timer, or suspend on `GenServer.call` are not replayed on the VM, because the VM would perform those effects. A Muro semantics of this subset is [Core Erlang semantics](core-erlang.md). In that model, `lower_agrees` is the checked agreement of the pure expression fragment. The Elixir lowering function is a different definition, and the correspondence with it is stated on that page and is unchecked.
- **Integer width:** BEAM integers (and ELTE's `Integer`) are arbitrary precision; lowered integers are checked signed 64-bit (`I64`). Literals outside `[-2^63, 2^63 - 1]` are refused, and arithmetic overflow yields `b_err "overflow"` rather than silent wraparound.

## Out of scope (follow-ups)

The following constructs and features are outside this slice and are refused or unimplemented:

- `handle_continue/2`, `terminate/2`, `format_status/1,2`
- Monitors, links, and `:DOWN` messages. A callback that returns `b_err` is a violation. It does not become an exit that other servers observe.
- Finite `GenServer.call/3` timeouts (only `infinity` is accepted). Client-side call deadlines are not modeled.
- `receive`, `spawn`, ETS, process dictionary, I/O, and remote calls outside the allowlist above
- Hot upgrade combined with `handle_info`, timers, timeout or stop returns, effects, or several servers
- `GenServer.call/2` inside `init/1`, inside a guard, or inside a recursive local helper
- Clock time. Timer and timeout integers are not durations. A loop that arms another timer on every message is bounded only by `--max-states`.
- Floats, binaries/bitstrings, anonymous functions (`fun`), comprehensions / `letrec`, and non-structural recursion
- Erlang native records (`-record #name{...}`), which are not tagged tuples: construction, update, field access (`record_field`), record patterns, `is_record`/1, and the `is_native_record` / `is_record_accessible` wrappers around a native update (#549)
- Unbounded clients or turns, and partial-order or symmetry state-space reduction
- Emitting checked properties back as ExUnit or Common Test suites
- A machine-checked proof relating the Core Erlang lowering to the ELTE Core Erlang Formalization. The subset semantics is [Core Erlang semantics](core-erlang.md). That page checks `lower_agrees` for the pure fragment inside the Muro model, and it leaves the correspondence with this Elixir lowering and with ELTE unchecked.
