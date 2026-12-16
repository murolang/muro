---
title: BEAM lowering
slug: beam
order: 37
summary: muro lower --from beam lowers compiled Erlang gen_server and Elixir GenServer modules into Muro terms and checks bounded client interleavings under OTP mailbox semantics.
---

# BEAM lowering

`muro lower --from beam` reads compiled `.beam` files (Erlang `gen_server` or Elixir `GenServer`), lowers their pure state-transition callbacks into Muro terms, checks the lowered book with `Muro.Check.check_sig/2`, and checks every bounded interleaving of a client-behaviour spec under OTP mailbox semantics.

```
muro lower --from beam FILE.beam ... --spec SPEC.exs [--check]
muro lower --from beam FILE.beam ... --print-muro [--spec SPEC.exs]
mix muro.lower --from beam FILE.beam ... --spec SPEC.exs
```

This page is both the reference and the design memo for the first slice: input format choice, supported subset, term mapping, client spec format, explorer semantics, refusal rules, trust boundary, and out-of-scope follow-ups.

## Input format

The front reads compiled `.beam` files through `:beam_lib.chunks(Beam, [:debug_info])`, then calls `Backend.debug_info(:erlang_v1, Module, Data, [])`.

This single path handles both Erlang (`erl_abstract_code`, compiled with `erlc +debug_info`) and Elixir (`elixir_erl`, compiled with `debug_info: true`):

- Macros (`use GenServer`, `defstruct`, pipes, `if`, `cond`, `and`, `or`) are already expanded by the Elixir compiler before the abstract forms are produced.
- Line (and column, when present) annotations stay directly attached to every clause and expression through `:erl_anno`, so counterexample traces and refusals point back to the original `.erl` or `.ex` file and line.
- `:file` attributes interleaved in the form list distinguish Elixir's `use GenServer` boilerplate (`lib/elixir/lib/gen_server.ex` defaults for `child_spec/1`, `code_change/3`, `terminate/2`, and `handle_info/2`) from callbacks written in the user's source file. A user-defined `handle_info/2` in either `.erl` or `.ex` is refused; the default `use GenServer` injection is skipped.

Core Erlang was considered as the alternative. Erlang abstract format (`erlang_v1`) was chosen for this slice because it keeps direct source clause boundaries, line annotations, and `:file` markers intact across both `erlc` and `elixir_erl` without adding a Core Erlang normalizer. Core Erlang remains a fallback option if a later slice needs constructs that are cleaner after Erlang's Core lowering.

## Supported subset

Any construct outside the subset below is refused before lowering or exploration. Refusal never approximates.

### Module and callbacks

- Required: `init/1`, plus at least one of `handle_call/3` or `handle_cast/2`.
- Return shapes (validated statically across every tail path, including branches of `case` and `if` and tail calls into local helpers):
  - `init/1` must return `{ok, State}`.
  - `handle_call/3` must return `{reply, Reply, State}`.
  - `handle_cast/2` must return `{noreply, State}`.
  - Any other return shape (such as `ignore`, `{stop, ...}`, `{noreply, State}` from `handle_call/3`, timeout tuples `{reply, R, S, Timeout}`, or `{continue, ...}`) is refused.
- The `From` argument of `handle_call/3` may only be `_` or an unused variable. Destructuring `From` or referencing it in any guard, pattern, or body expression (including `gen_server:reply/2` or returning `From`) is refused.
- User-defined `handle_info/2`, `handle_continue/2`, `terminate/2`, `code_change/3`, `format_status/1`, and `format_status/2` are refused.
- Local helper functions in the same module that are transitively called by `init/1`, `handle_call/3`, or `handle_cast/2` are validated and lowered into the Muro book. Unreachable non-callback functions (such as `start_link/1`) are ignored.

### Data

- Signed 64-bit integers (`-9223372036854775808` through `9223372036854775807`). Integer literals outside this range are refused.
- Atoms (including `true`, `false`, `nil`, and Elixir module atoms).
- Tuples of arbitrary arity.
- Proper and improper lists (`[]`, `[H | T]`).
- Maps with literal keys (atoms, integers, `[]`, and tuples or lists of literals) in map literals, map updates (`=>` and `:=`), and map patterns (`:=`).
- Plain Elixir structs (`defstruct`), which compile to maps carrying the `:__struct__` atom key.

Floats, binaries/bitstrings, charlist string literals, raw Erlang records, PIDs, references, ports, and funs are refused.

### Expressions, patterns, guards, and pure BIFs

- Patterns: wildcards (`_`), variables (including non-linear equality patterns such as `{X, X}` and matching already-bound variables), integer literals (including unary `-N`), atom literals, `[]`, `[H | T]`, tuples, maps (`:=`), plain structs, and match aliases (`Pat = Var`).
- Guards: disjunctions (`;`) and conjunctions (`,`) over comparisons (`==`, `/=`, `=:=`, `=/=`, `<`, `=<`, `>`, `>=`), arithmetic (`+`, `-`, `*`, `div`, `rem`, unary `+`/`-`), booleans (`not`, `and`, `or`, `xor`, `andalso`, `orelse`), type tests (`is_integer/1`, `is_number/1`, `is_atom/1`, `is_boolean/1`, `is_tuple/1`, `is_list/1`, `is_map/1`), and pure guard BIFs (`abs/1`, `min/2`, `max/2`, `length/1`, `hd/1`, `tl/1`, `tuple_size/1`, `map_size/1`, `element/2`, `is_map_key/2`, `map_get/2`). A failing guard expression evaluates to false for that clause, matching Erlang guard semantics.
- Control flow: multi-clause function heads, `case`, Erlang `if`, Elixir `if` and `cond`, sequential `=` pattern matching, `begin ... end` blocks, and Elixir map/struct field access (`state.field`).
- Local calls to pure functions of the same module (subject to Muro's structural recursion checker).
- Pure BIF and remote call allowlist:
  - `:erlang` (qualified or auto-imported): `+`/1, `+`/2, `-`/1, `-`/2, `*`/2, `div`/2, `rem`/2, `abs`/1, `min`/2, `max`/2, `not`/1, `and`/2, `or`/2, `xor`/2, `==`/2, `/=`/2, `=:=`/2, `=/=`/2, `<`/2, `=<`/2, `>`/2, `>=`/2, `is_integer`/1, `is_number`/1, `is_atom`/1, `is_boolean`/1, `is_tuple`/1, `is_list`/1, `is_map`/1, `element`/2, `setelement`/3, `tuple_size`/1, `length`/1, `hd`/1, `tl`/1, `map_size`/1, `is_map_key`/2, `map_get`/2.
  - `:maps`: `get`/2, `get`/3, `put`/3, `is_key`/2, `remove`/2, `size`/1.
  - `Map` (`Elixir.Map`): `get`/2, `get`/3, `put`/3, `has_key?`/2, `delete`/2.

Everything else (`!`, `receive`, `spawn*`, `monitor`, `link`, `ets:*`, `gen_server:*`, `GenServer.*`, `IO.*`, process dictionary `put`/`get`/`erase`, `try`/`catch`, `fun`, comprehensions, `maybe`, dynamic or higher-order calls, and any other remote call) is refused.

## Refusal format

Every refusal names the source location, module, function/arity, and construct:

```
<file>:<line>: <module>:<function>/<arity>: <reason>
```

Examples:

- `refuse_handle_info.erl:14: refuse_handle_info:handle_info/2: callback handle_info/2 is not supported (only init/1, handle_call/3, and handle_cast/2 are supported)`
- `refuse_ets.erl:9: refuse_ets:handle_call/3: ETS call ets:lookup/2 is not supported`
- `refuse_from.erl:9: refuse_from:handle_call/3: use of From argument (From) in handle_call/3 is not supported`
- `refuse_return_shape.erl:9: refuse_return_shape:handle_call/3: unsupported handle_call/3 return shape {:reply, :ok, S, 5000} (expected {reply, Reply, State})`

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
```

- Integers use Muro's `I64` word type. Arithmetic uses checked operations (`addc`, `subc`, `mulc`, `divi`, `remi`); signed 64-bit overflow returns `b_err "overflow"` and division by zero or `INT64_MIN div -1` returns `b_err "badarith"`, rather than wrapping silently.
- Atoms use `String` with `strEq` and a `bytesFold` lexicographical comparison (`b_str_cmp`), covering arbitrary Erlang and Elixir atom spellings including module names.
- Maps are stored as canonical `b_kv` chains sorted in Erlang term order (`number < atom < tuple < map < nil < list`, with equal-size tuples compared elementwise and equal-size maps compared by keys then values). Canonical ordering makes map equality structural and gives every state a unique representation for visited-state caching.
- Strict evaluation and error propagation go through `b_bind`. Pattern-match fallbacks use continuation thunks (`b_try_val` and `b_try_step`) so multi-clause functions stay linear in term size while preserving Muro's structural recursion check for recursive local helpers.
- Each lowered callback (`beam_init`, `beam_handle_call`, `beam_handle_cast`) returns `b_step clause_index result_val`. `Muro.Beam.Lower` keeps a table mapping `{callback, clause_index}` to `{module, arity, file, line, col}`. When `Muro.Check.normalize/3` reduces a transition, the returned `clause_index` identifies the exact source clause that fired.
- `--print-muro` writes the complete lowered book (with clause-to-`file:line` header comments) as valid Muro source that parses back with `Muro.Parser.parse/1` and passes `Muro.Check.check_sig/2`.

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

A standalone Elixir term file was chosen over a new `.muro` book section for this first slice so that client scripts can write Erlang/Elixir literals, struct patterns, and state predicates directly without changing Muro's surface grammar (`manual/grammar.md`) or conflicting with other lowering fronts.

Fields:

- `module` (optional when one `.beam` file is passed; required to select one module when several `.beam` files are passed): module atom or Elixir module alias.
- `init` (required): literal argument passed to `init/1`.
- `clients` (required): non-empty list of `{name, steps}` entries (or plain `[steps]` lists, named `client_1`, `client_2`, ...). Each step is one of:
  - `{:call, msg}` or `{:call, msg, expect: pattern}`: synchronous call with literal `msg`; optional `expect:` pattern checked against the reply.
  - `{:cast, msg}`: asynchronous cast with literal `msg`.
  - `{:branch, left_steps, right_steps}`: nondeterministic choice; the explorer searches both branches.
  - `{:if_reply, pattern, then_steps, else_steps}`: branch based on whether the most recent call's reply matches `pattern`.
  - `{:case_reply, [{pattern, steps}, ...]}`: multi-way branch based on the most recent call's reply; first matching pattern wins, and an unmatched reply is a violation.
- `invariant` (optional): 1-argument pure predicate `fn state -> ... end` over the server state, checked after `init/1` and after every callback.
- `ensures` (optional): 1-argument pure predicate `fn state -> ... end` checked at the end of every complete run (empty mailbox and all clients finished).

## Explorer semantics

`Muro.Beam.Explorer` performs a bounded breadth-first search (BFS) over configurations `{server_state, mailbox, clients}`:

- `init/1` runs first on `spec.init`. Its resulting state is checked against `invariant`.
- At each configuration, any ready client may take its next step:
  - `{:cast, msg}` appends `{:cast, client, msg}` to the server mailbox and leaves the client ready.
  - `{:call, msg, opts}` appends `{:call, client, msg}` to the server mailbox and blocks that client until the server processes its call and delivers the reply.
  - `{:branch, left, right}` produces two successor configurations, one for each branch.
- Whenever the server mailbox is non-empty, the server may pop the head message and execute the corresponding lowered callback (`beam_handle_call` or `beam_handle_cast`) to completion via `Muro.Check.normalize/3`.
- Because each client submits its own messages sequentially while scheduling between clients and server dispatch is free, mailbox arrival order is per-sender FIFO and all cross-sender interleavings are explored.
- Visited configurations are cached in a `MapSet`, and callback evaluations are memoized per `{callback, msg, state}` within a run.
- After every callback, any call `expect:` pattern and the `invariant` are checked. At every terminal configuration (empty mailbox and every client finished), `ensures` is checked.
- Because the search is BFS, the first violation reported is a shortest counterexample schedule. Each step of the trace names the client, the message, the clause taken with its source `file:line`, the reply (or `:noreply`), and the resulting state, ending with the broken invariant, `ensures` condition, `expect` mismatch, or callback error.
- `--max-states N` (default `100000`) bounds reachable states kept in memory. `--fuel N` (default `20000`) bounds `Muro.Check.check_sig/2` and each `Muro.Check.normalize/3` call. Hitting either bound exits 1 and is never acceptance.

## CLI

```
muro lower --from beam stock_bug.beam --spec stock_bug.exs
muro lower --from beam stock_ok.beam --spec stock_ok.exs --check
muro lower --from beam stock_ok.beam --print-muro
muro lower --from beam stock_ok.beam --spec stock_ok.exs --fuel 50000 --max-states 200000
```

Passing run:

```
Muro v0.28.10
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

## Trust and limits

- **What is checked:** the stated `invariant`, call `expect` patterns, and `ensures` condition, over all interleavings of the given client scripts within `--max-states` and `--fuel`, for the lowered Muro terms under the documented subset semantics.
- **Elixir model checking, not a proof:** like the temporal and keyed-family searches in [Temporal](temporal.md), this explorer is finite model checking in Elixir. It does not prove safety or liveness for unbounded clients, arbitrary init arguments, or unbounded turns.
- **Unproved lowering:** the lowering from `erlang_v1` abstract format to `BVal` Muro terms is not proved sound in Agda. Its semantics is documented on this page, the lowered Muro book is type-checked by `Muro.Check.check_sig/2`, and ExUnit agreement tests run each fixture's compiled callbacks directly on the BEAM VM and compare replies and states against `Muro.Check.normalize/3`.
- **Integer width:** BEAM integers are arbitrary precision; lowered integers are checked signed 64-bit (`I64`). Literals outside `[-2^63, 2^63 - 1]` are refused, and arithmetic overflow yields `b_err "overflow"` rather than silent wraparound.

## Out of scope (follow-ups)

The following constructs and features are outside this slice and are refused or unimplemented:

- `handle_info/2`, `handle_continue/2`, `terminate/2`, `code_change/3`, `format_status/1,2`
- Monitors, links, process crashes, exceptions (`try`/`catch`/`throw`/`exit`), and timeouts
- Spawning processes, `send` (`!`), `receive`, and several servers talking to each other
- Side effects: ETS, process dictionary, I/O, and remote calls outside the pure allowlist
- Floats, binaries/bitstrings, anonymous functions (`fun`), comprehensions, and non-structural recursion
- Unbounded clients or turns, and partial-order or symmetry state-space reduction
- Emitting checked properties back as ExUnit or Common Test suites
