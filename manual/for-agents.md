---
title: For agents
slug: for-agents
order: 19
summary: Two jobs. Do not mix them. Commands and file map.
---

# For agents

Check the file, or the checker names each definition that fails. Nothing is inferred. Copy syntax from `examples/`. Type every binder. Write every motive. `mix muro.check path.muro` exits 0 on success and exits 1 with `line:col` errors in book order. `out of fuel` is not acceptance: raise `--fuel` and check again. After a check, `mix muro.emit` compiles `run` only. In the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence, `no-spec-def-in-run` forbids a spec definition in a run, and `no-evid-def-in-run` forbids an evidence definition in a run. `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no spec-headed subject. On the declarative judgment the same facts are `no-spec-head-⊨`, `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, `no-evid-def-in-run-⊨`, and `no-erased-var-⊨`, and `at-mode-⊨` is a spec head in a position listed by `AtMode` (`Muro.Wall.Mode`). On the fragment `check-sound` covers, `infer-frag` and `check-frag` (`Muro.Wall.Frag`) say the checker refuses a spec head outside spec. Emit's omission of spec and evidence is by construction and tests, trusted rather than proved.

In brief: two jobs. Do not mix them. This page is the operational contract. Humans can read it. You must. If [`AGENTS.md`](../AGENTS.md) and this page disagree, this page wins.

## Job A — write a Muro program

**Do**

- Write a `.muro` file against [Grammar](grammar.md).
- Put new programs in `examples/` unless asked otherwise.
- Check with `mix muro.check path.muro`. If the answer is `out of fuel`, the checker gave up reducing; it is not a type error. Retry with `mix muro.check --fuel 20000 path.muro`.
- Read every error. The checker reports each definition that fails, in book order, separated by a blank line. Parse and check errors start with `line:col`. Conversion prints surface types (`Fin n`, not `#0`). A `?` prints `expected` and `context`; fill it.
- Copy syntax from `examples/`, not from memory.
- Keep every binder typed. Write every motive.
- `pred`, `plus`, `inj-suc`, `plus_suc`, `sym`, and `cong` are already in scope (`lib/muro/prelude.muro`). Defining one of those names replaces it, and drops any prelude definition that refers to it.
- Use only tags `run`, `run internal`, `spec`, `evidence`.
- Write a library for many environments with `param` entries, and check it through a file that supplies them with `def` or `data` of the same names and tags ([Params](language.md#params)). `mix muro.check` on the library itself names the params it is missing.
- Leave `?` only while a term is unfinished. A hole always fails and is not in the finished book. A `?` is not an axiom.
- An axiom is `axiom NAME : evidence TYPE`, with no body. Only that declaration is an axiom. The type is evidence. The book and the lines the checker prints are in [The wall](wall.md#axioms) and [Library](library.md#classicalmuro).

**Do not**

- Edit `agda/`.
- Edit `lib/muro/*.ex`.
- Edit `lib/mix/tasks/`.
- Add a third representation (no raw HOAS as inductive syntax).
- Invent tags, implicits, metavariables, or tactics.
- Promote a spec to evidence or evidence to run.
- Treat this manual as ExDoc. Elixir API docs are `@moduledoc` / `mix docs`.

A definition is in the book as soon as `Muro.Parser.parse/1` returns it. The checker sees the whole book. Forward references are allowed. Emit keeps `run` only.

Skeleton:

```
-- comments start with --
def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
  λ (n : Nat) → λ (m : Nat) →
    match n motive (λ _ → Nat)
      | 0 => m
      | suc np => suc(plus np m)
```

```
mix muro.check examples/your_file.muro
```

Emit (after check):

```
{:ok, src} = Muro.emit_file("examples/your_file.muro", Foo)
IO.puts(src)
```

## Job B — change the type theory

Read [Extending the kernel](extending.md). Order is mandatory: Agda syntax → subst → check → `make agda` → Elixir mirror → `mix test` and `mix muro.check`.

Users still only run Mix. If you are doing Job A, you are not doing Job B.

## Authority

| Question | Answer |
| --- | --- |
| What is the language? | This manual, especially [Grammar](grammar.md) |
| What does the parser accept? | `lib/muro/parser.ex` |
| What does the checker accept? | `lib/muro/check.ex`, specified by `agda/Muro/Check.agda` |
| Is Agda a certificate for a `.muro` file? | No. `mix muro.check` is. |
| Canonical book? | `examples/half_ok.muro` = `Muro.Example.book/0` = `agda/Muro/Example.agda` |

## File map

```
manual/                 this book (muro-lang.dev). Not ExDoc.
examples/*.muro         programs
examples/cshrl/         CSHRL: lib/ on params, envs/ supply them
core-erlang/            Sequential Core Erlang kernel (ceval_mono), validation library (validate.muro, check_fun_sim_sound), layered semantics, and lower_agrees
lib/muro/core_erlang.ex compile-time embedded `core-erlang:kernel.muro` and `core-erlang:validate.muro` sources
lib/muro/parser.ex      .muro → named FOAS
lib/muro/quotient.ex    surface `quotient` desugaring (Form A `Carrier / Rel` and Form B `Type where ...`) into `Quot` + `evidence` combinators
lib/muro/ast.ex         named FOAS, to_db
lib/muro/ast/visibility.ex central exhaustive cross-file hiding of quotient-internal names across all AST forms
lib/muro/print.ex       surface syntax, locations, hole messages
lib/muro/subst.ex       de Bruijn subst
lib/muro/check.ex       Elixir mirror of Agda Check (unproved; broader than ⊢)
lib/muro/session.ex     session / conform, mirror of decide and finishes; `rec X. S` unfolds one action and a repeated head conforms
lib/muro/deriv.ex       Elixir mirror of Muro.Deriv (all 12 finite Proto constructors, with index substitution into vector lengths and evidence bounds and immediate byVal case resolution), Muro.DerivRec (finite slot table for guarded rec over end, send, recv, choose, and branch), and extended surface exposure/stepping with lexical mu-frame restoration; cross-checked against compiled Agda in CI by `mix muro.agree --deriv`
lib/muro/prefix.ex      a list of directed moves is a legal prefix of a session from a position; delegates stepping to `Muro.Deriv` (finite protocols via `delta/3`, closed guarded recursive protocols in the `DerivRec` fragment via `load/1` and `delta_rec/4`, and named continuations, numeric positions, or guarded `rec` combined with dependent, evidence, indexed, or `case` heads via `expose_ext/6` and `delta_ext/4`); a received `Nat` instantiates later vector lengths and evidence bounds, while an uninstantiated variable bound stays refused; on a choreography the moves are `a -> b : label` and `p chooses label` from the start in the written order (`Muro.Choreo.prefix/3`)
lib/muro/agree/deriv.ex exhaustive finite, recursive, and surface `.muro` cross-check of `Muro.Deriv` and `Muro.Prefix` against compiled `Muro.Agree.Deriv` and `Muro.Agree.DerivRec` (`mix muro.agree --deriv`, run by `make agda-agree`)
lib/muro/fail.ex        a party of a two-party meeting may stop; a receive from that party has a failure arm; Elixir order checks and OTP emit it, and the pytest order checker has `down`; other backends are `c:mayfail`
lib/muro/talk.ex        one description of an exchange, mirror of seen
lib/muro/choreo.ex      a global type projected to each role pair, mirror of project; `prefix/3` is the legal prefix in the written order, mirror of accept; `check_decl/2` also refuses a message between shared roles after a per-key step
lib/muro/choreo_family.ex a family of a choreography (`family f : plan per key`): one instance per key, the shared preamble once; `forall (k : key)` with `done k (a -> b : label)` and `done k (p chooses label)`, decided exactly on one key and the preamble; not an Agda proof
lib/muro/family.ex      a keyed family (`family f : meet per key of Kind`); `Muro.Family.view/3` is the hold graph, an edge from the named kind to the held constructor, the same direction as the Mermaid diagram; a `for every key` step, or a once step with no hold, is a node; `trace_run/3` is the recorded run, including `close_keys` and that step; `trace_picture/3` spells the per-key rows
lib/muro/family/step.ex `Muro.Family.Step.picture/3` folds a trace into one row per key (absent, held, open, resolved, or withdrawn); `draw/4` is that fold from `boot/1`, including `close_keys`, and the `snapshot/2` rows; `replay/3`, `snapshot/2`, and `waiting_on/3` are the same relation
lib/muro/place.ex       place / scheme / move, mirror of decide
lib/muro/prelude.ex     book behind every checked file
lib/muro/prelude.muro   pred, plus, inj-suc, plus_suc, sym, cong
lib/muro/load.ex        import: a relative path, pkg:, and std:
lib/muro/std.ex         the ordinary library, embedded at compile time
lib/muro/std/*.muro     bool, classical, ct, gpu, kernel, le, list, maybe, ord, path, pq, real-class, real-comp, suc_bin, word
lib/muro/axiom.ex       declared axioms; lines for definitions the entry file reaches; a run that reaches one is refused
lib/muro/emit.ex        run → Elixir source
lib/muro/emit/core.ex   direct `Muro.IR` to sequential Core Erlang `<stem>.core` for OTP `:from_core` (`--backend core`, `kind: :core`); `--validate` adds `<stem>.core.cert.muro`
lib/muro/emit/core/scope.ex deterministic pre-validation Milestone 1 scope check (`core:scope: run <name>: <detail>`) and three-state coverage (`validated`, `validated_conditional`, `tested_only`)
lib/muro/emit/core/parser.ex OTP `:core_scan` / `:core_parse` `:cerl` to de Bruijn `CMod` translator for certificate generation and anti-spoofing verification
lib/muro/emit/core/cert.ex `<target>.cert.muro` generator (`muro-cert/v1`), untrusted reflection hint builder, and trusted anti-spoofing audit (`muro check --certificate`)
lib/muro/emit/quotient_raw.ex per-backend post-erasure pruning of unreachable Form B `quotient_raw` carriers
lib/muro/repr.ex        a repr: check the host shape and emit decode/1, decode/2, and encode/2. Not a kernel term.
lib/muro/emit/equations.ex closed equations shared by the ExUnit, pytest, Rust test, C# test, and F# test suites
lib/muro/emit/exunit.ex closed equations → one ExUnit module (`--backend exunit`, `kind: :exunit`)
lib/muro/emit/pytest.ex closed equations → one pytest module, and the order checker when the book has a session, a choreography, or a keyed family (`--backend pytest`, `kind: :pytest`)
lib/muro/emit/pytest_order.ex the order checker inside that module: sessions, choreography monitors, and keyed families; the plan is the one `fsm.ex` checks; a step out of order is a returned value
lib/muro/emit/rust_test.ex closed equations → one Rust test file (`--backend rust-test`, `kind: :rust_test`)
lib/muro/emit/csharp_test.ex closed equations → one C# xUnit file (`--backend csharp-test`, `kind: :csharp_test`)
lib/muro/emit/fsharp_test.ex closed equations → one F# xUnit file (`--backend fsharp-test`, `kind: :fsharp_test`)
lib/muro/emit/otp.ex    a conformance, and a reading, is a GenServer; a marked peer is monitored and a `:DOWN` that is not a halt takes the failure arm; a book with no mark emits the previous module (`--backend otp`)
lib/muro/emit/lean.ex   one Lean 4 file for the data types, the run functions, the session machines, the choreography monitors, and the keyed families; each closed evidence equation is a theorem checked by rfl in Lean's kernel, which is not a proof that Muro emit is correct; a stream is refused (`--backend lean`)
lib/muro/emit/haskell.ex one Safe Haskell module for the data types, the run functions, and a session as a phantom channel; strict fields and strict bindings; `Nat` is `Natural`; a guarded stream is a lazy tail; `--haskell-linear` emits `%1` for a linear binder; a choreography, a keyed family, a temporal formula, a conformance, a meeting, and an F32 or machine run are refused (`--backend haskell`)
lib/muro/emit/v.ex       one V module for the data, the runs, and a session step function; `Nat` is a checked `u64`; a slice shares its bytes; a choreography, a keyed family, and a temporal formula are refused (`--backend v`, `kind: :v`)
lib/muro/emit/cobol.ex   one free-format GnuCOBOL file; each exported run is a subprogram (`IS RECURSIVE` with `LOCAL-STORAGE` when recursive, `WORKING-STORAGE` otherwise), and an internal run it calls is a paragraph; `Nat` is a checked 64-bit binary word and machine words are native binary; a slice or a string is a length plus a fixed buffer of 4096 octets (a longer literal is refused at emit time; a concatenation past that stops the process with status 1); a session, a choreography, a keyed family, a temporal formula, a stream, a lambda, a fold, an F32 operator, polymorphic data, indexed data, and recursive data are refused (`--backend cobol`, `kind: :cobol`)
lib/muro/emit/bend.ex    one Bend 2 file for the data types and the run functions; `Nat` is `Nat`; `U32` is `U32`; a closed Nat above 4294967295 is refused; a binder used twice on one path is marked `+` when its type is Data; `bend --check-only` accepting the file is Bend's checker, not a proof that Muro emit is correct; a stream, a session, a choreography, a keyed family, a temporal formula, a conformance, a meeting, `U8`, `U64`, `I64`, `F32`, and bytes are refused (`--backend bend`)
lib/muro/emit/wgsl.ex   U32 and U8 combinator kernels, and F32 element kernels, as WGSL (`--backend wgsl`); a run outside the fragment is a comment that names the definition
lib/muro/emit/wgsl_host.ex the wgpu crate for that fragment: typed entries, the device session from the Rust session emitter, buffers, submit, poll, and a mapped read
lib/muro/emit/verilog.ex  combinational Verilog-2001 modules (Slice 1) as `<stem>.v` (`--backend verilog`); everything outside the fragment is refused by name (`--explain` lists every refused run)
lib/muro/emit/verilog_scope.ex `verilog:scope: run <name>: <reason>` refusal formatting for the Verilog backend
lib/muro/emit/go.ex     one Go file for the session machines, the choreography monitors, the keyed-family dispatchers, the run functions, and streams; a jump into another session or a dual, and a case on a run of one argument, are in that file; a book of data alone is the sealed types; the plan is the one `fsm.ex` checks; a refused step is an error (`--backend go`, `kind: :go`)
lib/muro/emit/go_pure.ex the run functions, streams, and data declarations in that file; a data type is a sealed interface; a stream is `MuroStream`; `Nat` is an arbitrary-precision integer
lib/muro/emit/go_repr.ex   a `repr` as `Decode<T>` and `Encode<T>` in that file; `go_repr_runtime.go` is the table, error, and wire helpers it embeds
lib/muro/emit/go_session.ex  one session as a Go struct, `New`, `Step`, `Expected`, and `Down` when the book marks a party; a jump rebinds the target's parameters; a case on a run calls that run
lib/muro/emit/go_choreo.ex   one choreography monitor, and one per-key monitor for a family of a choreography
lib/muro/emit/go_family.ex   one keyed-family dispatcher; `go_family_engine.go` is the step, the same decisions as `Muro.Family.Step`, including `for every key` steps and once steps with no hold
lib/muro/emit/family_outline.ex  the hold graph as JSON (`--backend family-json`, `kind: :family_json`) and as Mermaid (`--backend mermaid`, `kind: :mermaid`); a rule ends with `"doc"` when the constructor or the once step carries one, and Mermaid draws `id["name<br/>doc"]` or `id(["name<br/>doc"])`; no doc leaves both texts as they were
lib/muro/emit/js.ex     a closed run book as an ES module, with a `.d.ts` and a `.d.mts` (`--backend js`); a session the machine can represent is a synchronous stepper beside the runs
lib/muro/emit/python.ex one Python module and a `.pyi` stub for the run functions (`--backend python`, `kind: :python`); the file name is the stem pytest imports, or `<name>_muro` when that name is a standard-library module or a hard keyword (`string.muro` is `string_muro.py`); `MURO_IMPL_<STEM>` overrides the import and is the book stem; values match the pytest literals; a self-tail call is a loop; other named recursion is a trampoline
lib/muro/emit/python_repr.ex a `repr` as `decode_*` and `encode_*` in that module, including evidence fields, `map_of`, `interned string`, `timestamp`, `timestamp minutes`, and `integer string`; the decoded value is the pytest shape; evidence is `None`
lib/muro/emit/js_host.ex a `move cross` and a `read cross` are `create(host)`; a stay is not a call
lib/muro/emit/js_session.ex a session the machine can represent, as a synchronous stepper
lib/muro/emit/js_repr.ex a `repr` as `decode_*` and `encode_*` beside the runs
lib/muro/emit/js_native.ex host wrappers beside that image; `<name>__js` takes and returns JavaScript values and calls the image export
lib/muro/emit/fsm.ex    a session endpoint is a state machine; a marked book has `down/1` and `down/2` for a failure arm; a book with no mark emits no `down`; a keyed family that checks is a child with `new/0`, `arrive/4`, `resolved/2` (an open instance leaves), `withdraw/2` (a held instance leaves without opening and does not count as resolved), `skip/3`, `drop_key/2`, `skip_below/2` (one floor for every key: an arrival at or below it is the departed refusal), `finish` (`:resolve` or `:rerun`), and `check_trace/1` (arrivals, resolutions, withdrawals, skips, drops, `{:close_keys}`, `skip_below`, reruns, and, on a family marked `may revert`, `{:revert, id}`, and `{party, id, send|recv|down}`). A rule is `never held`, `held while earlier unresolved`, `held while any unresolved`, `held while <kind> unresolved`, or `held until <kind> resolved`. A finished constructor rule on a family marked `may revert` may end `, never reverted`. `revert` of a resolved row of that kind is `{:error, {:one_way, id}}` before the hold check, and the family graph has no revert edge for it. A step that is not a constructor is `<name> once, held until <kind> resolved for every key`, and that family has `close_keys/1`. `<name> once` with no hold is open from the start and needs no `close_keys/1`. `doc "…"` after a constructor's type, or after `once` and before the comma, is one line with no interpolation and is erased from this machine. LF, CR, U+0085, U+2028, and U+2029 are refused raw and as any `\u{…}` spelling. `opened <step>` and `resolved <step>` name it. `member k` is membership. A comma lists kinds, and repeating `held` mixes the two. `earlier_resolved k kind` names the earlier instances of that key and kind. `some_resolved k kind` is one resolved instance of that kind. `waiting_on/2` names what still blocks a held id; `snapshot/1` lists every retained row in creation order; each meeting end has `finish`, and `:rerun` when one family uses that end; two families on one end name `finish` on the family child; the transport stays with the host (emitted inside the default Elixir module). A family may be marked `may redeliver`, `may revert`, or both, after the kind and before the rules, in either order. With `may revert` the child also has `revert/2`: a resolved row stays until `revert`, `drop_key`, or `skip_below`, `revert` puts it back to `:open`, and `check_trace` accepts `{:revert, id}`. A family without the mark emits no `revert`. `contract name : idempotent init`, `contract name : in order`, and `contract name : dense`, and `skip` after an entry, are [State machines](fsm.md#an-external-contract). A choreography that checks is a monitor child with `init/0`, `step/4`, `step/5`, `choose/3`, `expected/1`, `done?/1`, and `check_trace/1,2`, stepped with global events in the written order; a `seen` of a choreography is a session child, and a `seen` of a talk is refused. A family of a choreography that checks is a child with `init/0`, `step_shared/4,5` and `choose_shared/3` for the shared preamble, `step/5,6` and `choose/4` per key (refused until the preamble is done), `expected_shared/1`, `shared_done?/1`, `expected/2`, `done?/2`, `keys/1`, and `check_trace/1,2` over `{:shared, event}` and `{:key, key, event}`.
lib/muro/emit/c_session.ex a session endpoint is a pure step written as C; the actions are the ones the state machine takes, init takes `uint64_t`, a `Nat` payload is `muro__nat` (that same integer, with no Peano chain and no cap), and `down` is not emitted (`--backend c`)
lib/muro/emit/rust_session.ex a session endpoint is a typed, consuming step in `pub mod muro__sessions`; a step the protocol may refuse returns `Result<Next, Refused<Self>>`, and `down` is not emitted (`--backend rust`)
lib/muro/emit/rust_choreo.ex a role of a choreography is a typed, consuming machine in `pub mod muro__choreographies`; a step the payload may refuse returns `Result<Next, Refused<Self>>`, and `down` is not emitted (`--backend rust`)
lib/muro/emit/rattle.ex     one Rattle `.rt` module mirroring `--backend rust` (`Drop` on value types, linear protocol states, no unchecked arithmetic, raw slice indexing, or narrowing `as` casts) (`--backend rattle`, `kind: :rattle`, `kind: :rattle_runtime`)
lib/muro/emit/rattle_session.ex a session endpoint as a linear typed step in `pub mod muro__sessions`, destructuring `self` explicitly (`--backend rattle`)
lib/muro/emit/rattle_choreo.ex a choreography role as a linear typed machine in `pub mod muro__choreographies`, destructuring `self` explicitly (`--backend rattle`)
lib/muro/emit/rattle_contracts.ex `#[total]` and AnTT `requires` / `ensures` contract extraction, witness search, and interval safety check (`--backend rattle --contracts`)
lib/muro/emit/rattle_crate.ex Bazel (`BUILD.bazel`) and AnTT (`specs/Lib.antt`, `proofs/Lib.antt`, `proofs/Invariants.antt`) crate scaffold (`--backend rattle --out DIR`)
lib/muro/emit/asm_session.ex a session is a zero-heap Cortex-M0 `init`, `step`, and `expect` beside the Nat or protocol image; a session outside the fragment is omitted with a comment (`--backend asm`)
lib/muro/emit/node.ex   a cross, and a cross reading, is one call and one monitor (`--node`)
lib/muro/emit/mbi.ex    exactly one exported run as an .mbi image (`--backend mbi`, `kind: :mbi`); a run it calls is a definition in the image; muro-beam loads it
lib/muro/ir/session/migrate.ex validated session checkpointing (`muro.session.checkpoint/v1`) and cross-engine migration across `:elixir` (emitted Elixir session states), `Muro.IR.Session.Machine`, and two-phase `:micro` (refusing `case` on a `run` and `repr` payloads; tested, not proved)
lib/muro/example.ex     same book as Agda
lib/muro/mutate.ex      mutants of run definitions and model/specification evidence definitions (`mix muro.mutate`, `--evidence`)
lib/muro/synth.ex       version-space search on an emitted step (`mix muro.synth`)
lib/muro/synth/procedure.ex  one search the command can run: generate, evaluate, rank (`numeric`, `traces`)
lib/muro/synth/procedure/traces.ex  the finite-state version-space search (`--on traces`)
lib/muro/synth/procedure/numeric.ex  CEGAR/CEGIS synthesis over linear features for numeric environments (`--on numeric`, https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
lib/muro/synth/numeric/  numeric host bridge, generic linear FTL generator, KD-tree CEGAR verifier, CEGIS loop, and [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) policy book emitter
lib/muro/fill.ex        one definition body by search (`mix muro.fill`); the checker decides
lib/muro/trace.ex       one session (decided via `Muro.Deriv`: finite `delta/3`, guarded recursive `load/1` + `delta_rec/4`, and extended `expose_ext/6` + `delta_ext/4`) or one choreography (`Muro.Choreo.advance/2`), checked from recorded NDJSON or live stdin (`--live`), with incremental Elixir API (`start`/`step`/`step_line`/`expected`/`remaining`/`done?`/`save`/`restore`), validated `muro.trace.state/v1` persistence (`--save-state`/`--load-state`), and trace generation (`mix muro.trace`)
lib/muro/run.ex         evaluate a checked public `run` definition on literal arguments and format the value (`mix muro.run`)
lib/muro/words.ex       reserved and contextual word lists shared by parser, lexer, and `muro words` (`muro.words/v1`)
lib/muro/lsp.ex         stdio Language Server Protocol server (`muro lsp`, `mix muro.lsp`)
lib/muro/lsp/           LSP transport, positions, diagnostics, hover, symbols, definition, and GenServer
lib/mix/tasks/muro.check.ex
lib/mix/tasks/muro.run.ex
lib/mix/tasks/muro.mutate.ex
lib/mix/tasks/muro.synth.ex
lib/mix/tasks/muro.fill.ex
lib/mix/tasks/muro.trace.ex
lib/mix/tasks/muro.lsp.ex
lib/mix/tasks/muro.words.ex
agda/Muro.agda          public re-export
agda/Muro/Syntax.agda   Tm n (de Bruijn)
agda/Muro/Subst.agda    wk, sub, inst
agda/Muro/SubstLemmas.agda  renaming / substitution algebra
agda/Muro/Env.agda      Sig, Ctx, uses, mode order (shared by Check and ⊢)
agda/Muro/Check.agda    the decision procedure: structural on the term, fuel only where it reduces
agda/Muro/Session.agda  affine session judgment; a payload is a nat, a bit, unit, a pair, a record, a vector whose length is a received nat, a nat at most a bound the sender owes evidence for, or a non-indexed declared data type; a received bit selects one of two arms; a name is a session declared earlier, opened on the declaration prefix with no fuel; a parameter is a nat; %1 must finish; decide searches, skel is the OTP actions
agda/Muro/Prefix.agda   a legal prefix of every finite Proto constructor (end, send, recv, dsend, drecv, esend, erecv, isend, irecv, choose, branch, pcase); a dependent Nat instantiates later lengths and evidence bounds; an evidence step needs a closed numeral bound and a value at most that bound; an indexed bit steps on b0 or b1; an immediate pcase (byVal y) resolves to the arm named by the exchanged constructor, bit, or bounded numeral when y is the binder just exchanged and that label appears in the arm list; any other pcase continuation (byRun, bySplit, another name, or a missing arm) is a resting protocol: the empty tail stops there, and no further move steps a pcase head; `accept-sound`; `accept-complete` in Muro.Deriv; guarded rec together with these forms, a named continuation, byRun and bySplit, and the numeric position stay outside; mirrored in `lib/muro/deriv.ex` and used by `lib/muro/prefix.ex`, cross-checked in CI; `--safe --without-K`; not a Tm
agda/Muro/Deriv.agda    Brzozowski derivative of that finite class, mirrored in `lib/muro/deriv.ex` and cross-checked in CI via `Muro.Agree.Deriv`; `legal⇔residual` is `Leg ms S` iff `Is-just (δ* ms S)`; `δ-sound` and `δ-complete` are the two sides of one move; `accept-complete` is completeness of `accept`; `δ*-++` and `leg-prefix` are word concatenation and prefix closure; `δ-dual`, `δ*-dual`, `accept-dual`, `leg-dual`, and `leg-dual⇔` commute with `dual`; `δ-smaller` is an instantiation of a strict position; `positions` and `residual-len` bound that list by `size S`; `δ*-closed` says a word derivative is `subProto ρ P` for one position; the closure is not a finite list of concrete protocols; guarded rec with these forms stays in DerivRec; `--safe --without-K`; not a Tm
agda/Muro/DerivRec.agda Brzozowski derivative of a guarded `rec` on a finite table, mirrored in `lib/muro/deriv.ex` and cross-checked in CI via `Muro.Agree.DerivRec`; a variable is an edge to its binder's node; `legal⇔residual` is `Leg t ms i` iff `Is-just (δ* t ms i)`; `δ*-closed` lands every residual in `closure`, the indices of the finite table; `δ-smaller` does not survive a jump back to `rec`; no derivative for a dependent payload, an evidence bound, an indexed bit, or a case; `--safe --without-K --guardedness`; not a Tm
agda/Muro/Agree/Deriv.agda S-expression cross-check harness for `Muro.Deriv.δ*` with `onDeriv-just`, `onDeriv-nothing`, `onDeriv-leg`, `onDeriv-refuse`; `--safe --without-K` (no `--guardedness`); not a Tm
agda/Muro/Agree/DerivRec.agda S-expression cross-check harness for `Muro.DerivRec.loadS` and `δ*` with `onDerivRec-ill`, `onDerivRec-ok`, `onDerivRec-none`, `onDerivRec-leg`, `onDerivRec-refuse`; `--safe --without-K --guardedness`; not a Tm
agda/Muro/DerivAdeq.agda denotation of that table (`denote`); `leg⇔∞` is `Leg` iff `Leg∞` of the denotation when `AllB (length t) t` and the index is in range; `δ*-denote`, under `AllB (length t) t`, is a successful `δ*` as the node `walk∞` reaches; `accept⇔∞` needs `AllB (length t) t` and `i < length t` to transfer `accept`; `leg∞-~` (`leg∞-⇔~`) proves `Leg∞` is invariant under `_~_`; `embed` (with `embedArms` and `dual∞-embed`) embeds every finite `Proto` constructor into `∞Proto`, and `prefix⇔∞` proves `Muro.Prefix.Leg ms S` iff `Leg∞ ms (embed S)` for every finite `S`; guarded rec over dependent, evidence, indexed, and case heads remains open; `compiled` (and end-to-end `compiled-leg⇔∞`, `compiled-accept⇔∞`) is every successful closed elaboration of the derivative fragment (end, send, recv, choose, branch, guarded rec) bisimilar to `unfold` of `cont`, because a variable restores its binder's mu-frame (the old jump kept the caller's environment; one `rec` is one frame); `loop-node`, `end-node`, `ch-node`, `flat-node`, `nest-node`, and `shadow-node` are that theorem; `inert-not-unfold` separates an inert slot from dependent, evidence, indexed, and case heads; `--safe --without-K --guardedness`; not a Tm
agda/Muro/Rec.agda      equi-recursive `rec X. S` unfolded to a guarded coinductive protocol (`--safe --without-K --guardedness`); a variable restores the mu-frame of its binder and drops frames the path pushed later (the old jump kept the caller's environment); a process variable restores the same frame (`pcont`): one `pc-mu` is one frame, and `shadow-proc` is the put that jumps to `Z` and continues as the outer cover; a guarded self-call of a parameterised session is the same coinduction (`stream`); `dual∞`, conformance, and meet are bisimulations; a declared data payload inside `rec` meets when `sent` holds; `Finishes` stays finite, so a jump is not `%1`. `agda/Muro.agda` imports it, so that file carries the same pragma
agda/Muro/RecStep.agda  rendezvous progress for a `Meets∞` derivation; `_⇄∞_` is defined in the module without the checker; `rec-progress` says a `Meets∞` derivation gives `Finished∞` or a `_⇄∞_` step from every configuration a finite chain of those steps reaches, and `Progress∞` (`progress∞`, `progress∞-now`, `progress∞-step`, `progress∞-reach`) is the guarded coinductive progress witness; `Channel∞` (`channel-progress∞`) pairs `Meets∞` with dual `Conforms∞` endpoints, and `dual-conforms-meets∞` / `dual-conforms-channel∞` / `dual-conforms-progress∞` derive `Meets∞`, `Channel∞`, and `Progress∞` directly from dual `Conforms∞` derivations on `PlainProto∞` and `LiveProc∞` (variable-length vectors, `p-stop` abandonment, `case` / `mget`, and open run-call expressions sit outside); `halt-not-finished∞` says `p-done` against `p-stop` is outside `Finished∞`; `lib/muro/meet.ex` is a mirror of that bisimulation, tested, not proved equal to `Meets∞`; `accept-nostuckʳ` is the compiled graph; `--safe --without-K --guardedness`
agda/Muro/FailDirect.agda direct rendezvous crash-stop decision and progress on `FProc` and `SConf`, without `erase`; `MeetsF` carries each failure arm on the receive and steps the success continuation; `decideFρ` and `decideF` decide `MeetsF` directly over `FProc` (`decideFρ-agrees` and `decideF-agrees` prove exact verdict agreement with `Muro.Meet.decideρ` / `decide` on `erase`); `meet-fail-direct` and `accept-meet-fail-direct` (`acceptMeetF`) prove `_↣_` progress directly on `FProc` and `SConf`; `to-meet`, `from-meet`, and `from-decide` relate `MeetsF` to `Meetsρ`; `lib/muro/meet.ex` is a mirror, tested, not proved equal to `MeetsF`; `rec` is outside this fragment; a reason payload is outside `ArmsOk`; `--safe --without-K`
agda/Muro/AsyncFailDirect.agda direct buffered crash-stop search and progress on `FProc` and `FConf`, without `erase` or `eraseC`; `checkF` explores `FConf` directly (`explore-soundF`, `explore-completeF`, `kindF-erase`, `acceptAsyncF-agrees`, `refuse-stuck-live`), `fail-direct`, `accept-fail-direct` (`acceptAsyncF`), and `accept-final-empty-direct` prove `_⇝_` progress and empty final queues directly on `FConf`, and `fail-noreception-direct` and `unrestricted-noreception-direct-false` prove and delimit live no-reception directly on `FConf`; `rec` and reason payloads remain outside; `--safe --without-K`
agda/Muro/Dual.agda     the other end of a session; send swaps with recv, a dependent receive swaps with a dependent send, an evidence send swaps with an evidence receive, an indexed bit keeps its index and each arm dualises, and the payload type stays; `session name := dual name` follows it
agda/Muro/Meet.agda     two processes on one channel; a send meets a receive of the same payload type and the value inhabits it; a received nat instantiates a vector length; an evidence payload meets as a nat; a literal bit meets the arm of that bit; a variable meets a receive at its innermost binding; `meet name : left with right` follows it; `Meetsρ` derivations step by the rendezvous relation `_⇄_`, defined in the module without the checker; `meet-progress` says a `Meetsρ` derivation gives `Finished` or a `_⇄_` step from every reachable configuration, `accept-nostuck⇄` reads that off `decide ≡ yes`, and `halt-not-finished` says `done` with `stop` is outside `Finished`; `--safe --without-K`
agda/Muro/Async.agda    asynchronous meeting of two finite processes over bounded FIFO queues; the checker `check` explores the configurations a meeting reaches; `Safe` is its local final-or-step predicate; `--safe --without-K`
agda/Muro/AsyncRec.agda asynchronous meeting of two recursive processes on a finite table of blocks and a finite alphabet; `decideR` decides it, and `check` refuses a cyclic successor before that search; `--safe --without-K`
agda/Muro/AsyncSync.agda  `meets-async` says every `Meetsρ` derivation is a `Safe` asynchronous configuration at bound 1 for every value environment; `--safe --without-K`
agda/Muro/AsyncStep.agda the finite asynchronous step `_↦_`, defined without the checker; `explore-sound` (no premise) and `explore-complete` (takes `Safe c`) bridge the checker's search to it; `accept-nostuck`, `accept-final-empty`, and `refuse-stuck` take `kind (check (init k P Q))` being `is-yes` (or not); `--safe --without-K`
agda/Muro/AsyncRecStep.agda the recursive asynchronous step `_↦ʳ_` over the compiled graph; `explore-soundʳ` (no premise) and `explore-completeʳ` (takes `localB (view g c) ≡ true`); `accept-nostuckʳ` and `accept-final-emptyʳ` take `verdict (decideR g) ≡ yes`; `converse-refused`, `converse-search`, and `converse-steps` are the cyclic grow example; `--safe --without-K`
agda/Muro/AsyncFail.agda crash-stop of a finite two-party meeting, buffered (`_⇝_`) and rendezvous (`_↣_`); `fail-nostuck` and `meet-fail-nostuck` take `ArmsOk` of both processes and acceptance of the erased pair, and give final or a step from every reachable configuration; `fail-noreception` adds `deadL d ≡ false` and `deadR d ≡ false`; `unrestricted-noreception-false` is the counterexample without them; `--safe --without-K`
agda/Muro/Talk.agda     one description of an exchange; say names one payload and one continuation; `session name := seen party with party in talk` follows it
agda/Muro/Choreo.agda   a global type; `g ↾ r / s ≡ b` is the binary session of one role with another; `project-sound`, `project-complete`, and `pairwise-dual`; `--safe --without-K`; not a Tm
agda/Muro/ChoreoPrefix.agda a legal prefix of a global type in its written order; `accept` decides `GLeg`, `accept-sound` and `accept-complete`; `--safe --without-K`; not a Tm
agda/Muro/ChoreoLive.agda deadlock freedom of the system of full local projections of a finite choreography, synchronous rendezvous with a choice as a synchronous multicast step; `local-sound`, `local-complete`, `restrict-agrees` (against `projectBin`), `proj-step`, `proj-unstep`, and `choreo-progress`; `--safe --without-K`; not a Tm
agda/Muro/ChoreoRec.agda guarded recursive global types `RGType` (`rmuG`, `rvarG`), conservative extension over finite `GType` (`embedG`, `projectBinR-embedG`, `localR-embedG`, `wfR-ok-embedG`, `wf-to-wfR`, `wfR-to-wf`, `embedG-step`, `embedG-unstep`), pairwise projection and duality (`projectBinR`, `projectBinR-clean`, `projectR`, `pairwise-dualR`), local projection and restriction agreement (`localR`, `restrict-agreesR`), `WellFormedR` (`wfR?`, `wfR-unfold`, `wfR-step` over `_─[_]→ᵍʳ_`), and finite one-step `headL` (`unfold-make-head`, `unfold-place-head`); surface `.muro` `choreography` declarations stay finite; `--safe --without-K`; not a Tm
agda/Muro/ChoreoRecLive.agda coinductive local denotation `denoteL : RLocal → ∞Local` (`unfold-obs`), pairwise elaboration and duality into `Muro.Rec.SExp` and `Muro.Rec.∞Proto` (`pairwise-dual-SExp`, `projectSExp-elab`, `pairwise-dual-∞Proto`), operational correspondence up to pointwise bisimulation `_≈ˢ_` (`proj-step∞`, `proj-unstep∞` over `_─[_]→ˢ∞_`), finite system-step conservative extension (`embedSys-build`, `embedSys-step`, `embedSys-unstep`), and guarded coinductive deadlock freedom `ChoreoProgress∞` (`choreo-progress∞`, `choreo-progress-reach∞`, `choreo-progressR`, `embedG-progress∞`) for every `WellFormedR` choreography; `--safe --without-K --guardedness`; not a Tm
agda/Muro/IR/Session.agda  the session machine of one end and of one choreography role; `session-sound` and `session-complete` (its runs are the legal prefixes of its protocol), `restrict-agrees` and `machine-restrict` (restricted to one peer it is `projectBin`), `choreo-run` (every `GLeg` prefix runs on every role); finite Prefix fragment; `--safe --without-K`; not a Tm
agda/Muro/IR/Check.agda layout, grade, arity, reuse-capture, and exhaustiveness checker (`checkTm`, `checkFun`, `checkProg`, structural `layoutAgree`, `liveP`/`deadP` path accounting) on the 14-constructor `Muro.IR.Term` / `Fun` image, plus 24 closed `-- agree-ir-check:*` equations; `--safe --without-K`; not a Tm
agda/Muro/Seated.agda   a party of a description sits at a place; `seat name : party at place in talk` follows it; the same place stays; two places cross once
agda/Muro/Held.agda     a meeting at the parties' places; the same place stays; two places cross once; a `.muro` file does not write it
agda/Muro/Arrow.agda    %1 on a Π binder must be used; both marks are the affine quantity
agda/Muro/Grade.agda    a grade pair `(c, t)` on a binder; `ungraded-fragment` is the affine check; not a Tm
agda/Muro/Beam.agda     erase (`erase`, type-directed `eraseIn` / `eraseTyped` / `eraseClosed` via `stepTy` / `whnfTy` / `viewPiTy`) a core term to the grade judgment; `GTm` and `decide` are unchanged; not a Tm
agda/Muro/Linear.agda   multiplicity on a session endpoint; λ¹ must be used once; ⊸ accepts or returns it; the protocol is `SExp`, so `rec` and a declared data payload are endpoints; `dualS` keeps both; `--safe --without-K --guardedness`; not a Tm
agda/Muro/Place.agda    placement coeffect; ambient by default; one boundary; run has no seat
agda/Muro/Family.agda   keyed-family hold rule, any number of keys; a signal opens against the instances of its key that had already arrived; the generator is not this proof; `--safe --without-K`; not imported by Muro.agda
agda/Muro/Located.agda  a session at a place; `endpoint` and `read` follow the sitting; `--node` follows a cross reading; `--backend otp` follows the process
agda/Muro/Tower.agda    reachability implementation spans (`Span`, `_∘ₛ_`), `ReflectsReach`, `ForwardSim`, ranked `WeakSim` (`weakPath`, `weakSim-forwardSim-comp`, `RankBound`, `rankBound-comp`, `recLenBound`), `Complete`, `Observable`, `observable-comp` (requiring lower `Complete`, with `ObsCounterexample.obs-alone-not-composable`), `SpanEquiv` (`comp-idˡ`, `comp-idʳ`, `comp-assoc`), `climbUp`, `transfer-always`, `transfer-always-weak`, and `transfer-always-weak-rec`; `--safe --without-K`; not a Tm
agda/Muro/Tower/IR.agda A-normal form pass (`anfTerm`, `anfFun`, `anfProg`, `anfLowerProg`, `anf-inTail`, `anfFun-inTail`, `anfProg-inTail`, `ev-anf`, `anf-ev-closed`) over all 14 `Muro.IR.Term` constructors (vacuous on `Stream`/`Uncons`/`Abort`; `%n` renaming, `"u"` unbound sentinel, `opaqueL`/`affineG` temporaries, lifting every non-atom operand, erased-let RHS → `Ze`; no `Muro.IR.Check`), packaged over `AnfIRSys efuel (anfLowerProg [])` as `coreToAnfSpan = anfSpan ∘ₛ elabSpan`; `--safe --without-K`; not a Tm
agda/Muro/Tower/IR/Check.agda layout- and grade-aware ANF (`anfTypedTerm`, `anfTypedFun`, `anfTypedProg`) over `Muro.IR.Check`, proving `anfTyped-inTail`, `anfTypedProg-inTail`, `anfTyped-ev-closed`, and `Muro.IR.Check` preservation (`checkProg-anfTyped` under `anfReuseSafeProg`, `checkProg-anfTyped-dataReuse`, plus non-`Data` `reuseG` sharpness counterexamples `ex-anfTyped-floated-let-in-nondata-reuse` and `ex-anfTyped-floated-scrut-in-nondata-reuse`); `--safe --without-K`; not a Tm
agda/Muro/Tower/IR/Share.agda post-ANF within-scope atomic-argument pure-call CSE (`cseTm`, `cseTerm`, `cseFun`, `cseProg`), proving `cseProg-inTail`, `callCount-cse-≤` (`ex-cse-reduces-calls`), unconditional `ev-cse` and `checkProg-cse`, 2- and 3-pass vertical spans (`anfTypedSpan`, `cseSpan`, `anfToCseSpan`, `coreToCseSpan`, `coreToCse-assoc`), and end-to-end checked lowering (`lowerToCse-checked`, `lowerToCse-checked-dataReuse`); `--safe --without-K`; not a Tm
agda/Muro/Tower/Wall.agda `decide ∘ erase` (`beam-decide-erase-⇒`, `beam-decide-erase-⇐`, `beam-decide-erase-closed`, 7 closed `BeamExamples`, and `⇒-app-era` counterexamples `ex-erased-app-refused`/`ex-erased-type-app-erase-fails`/`ex-erased-app-not-universal`), `whnfTy-≈`, derivation-pinned `decide ∘ eraseIn` (`eraseOf⇒`/`eraseOf⇐`, `beam-decide-eraseIn-⇒`, `beam-decide-eraseIn-⇐`, `beam-decide-eraseIn-closed`, `eraseIn-erased-arg-irrelevant`, `ex-erased-app-in`, `ex-erased-type-app-in`, `ex-poly-erased-in`, `BeamAliasExample.ex-alias-erased-in`), and live-fragment agreement (`eraseIn-agrees-erase-*`, `ex-live-agrees`, when `whnfTy` exposes every callee's `Π` within fuel; Agda fails with `"app"` when no `Π` is found whereas `mbi.ex` keeps the live argument with a `nil` type, and top-level `gref` calls, numerals, `%1`, and `(c, t)` are Elixir extensions), plus spec-field irrelevance (`erase-spec-irrelevant`, `showPure-spec-irrelevant`), `exec0-erase`/`auth-ghost-erasure`, and single-step `ownWallTower` on `Muro.Own`; `--safe --without-K`; not a Tm
agda/Muro/Tower/Migrate.agda horizontal cross-implementation migration (`EnterOn`, `Enter`, `enter-comp`, `enterOn-comp`, `enterViaComplete`, `Migrated`, `migrateObs`, `migrateWeak`, `migrateWeakOn-recBound`, `migrate-resume-obs`, `migrate-resume-weak`, `migrate-complete`, multi-hop `MigChain`, 2D tower composition `FullImpl` / `migratePlan-tower`, and one-shot capability non-resurrection `OneShotCap` / `migrate-no-cap-reuse` with `UnfaithfulSeedCounterexample`); `--safe --without-K`; not a Tm
agda/Muro/Tower/Migrate/VM.agda mid-application cross-VM migration and one-shot capability safety between closure/environment `CEKSys` (`cekSpan`, `cek-fullImpl`, `cek-weakSim`) and environment-free substitution-zipper `SubstZipSys` (`substZipSpan`, `substZip-fullImpl`, `substZip-weakSim`, `cekToSubstPlan`, `substToCekPlan`, `ex-vm-mid-app`, `ex-vm-roundtrip`, `ex-vm-cap-stays-spent`, `ex-vm-second-write-stuck`) over standalone unary CBV `BTm`; `--safe --without-K`; not a Tm
agda/Muro/Tower/Protocol.agda cone re-derivation (`coneSpan`, `cone-always-via-tower`), trace-carrying session spans (`machImgSpan`, `machRawToImgSpan`), an abstract two-phase payload-filtered refinement of `MachineImgSys` (`lowerZHTy`, `lowerZHTable`, `zhMicroSpan`) composed as `zhProtoTower = zhMicroSpan ∘ₛ machImgSpan` (`zhProto-reflectsReach`, `zhProto-complete`, `zhProto-observable`, `zhProto-weakSim`, `zhProto-rankBound`, `zhProto-transfer-always`, premise-free `zhProto-climbUp-Leg` with `pathLen pRec ≤ 1`, `zhProto-obs-climbUp`, `zhProto-complete-Leg`), and bidirectional protocol migration (`zhToMach-migrate`, `zhToMach-recBound`, `zhToMach-resume-Leg`, `machToZh-migrate`, `machToZh-resume-Leg`; does not model `asm_session.ex` or `lib/muro/ir/session/migrate.ex`); `--safe --without-K`; not imported by Muro.agda
agda/Muro/Tower/Control.agda front/back FIFO client-mailbox-server spans (`CoupledSys`), separated-authority back-state isolation and token non-forgery (`frontPath-backSt`, `frontPath-mailbox-append`, `separated-authority-no-forgery`), zero-IPC handler fusion (`FusedSys`, `fusedToCoupledSpan`, `fused-transfer-always`, `fusionSpan`, `fusion-complete`, `drainQueue`, `NonFusableCounterexample`), and quiescent live `code_change` server hot-swap with in-flight mailboxes (`UpgradeSys`, `upgradeSpan`, `upgrade-forwardSim⁺`, `upgrade-complete`, `upgrade-transfer-always`, `upgrade-cap-stays-spent`, `upgrade-no-cap-reuse`, `nonQuiescentUpgradeTower`, `ReservationUpgrade`; does not model `lib/muro/beam/`); `--safe --without-K`; not a Tm
agda/Muro/Tower/Skew.agda skew implementation towers (`Comp`, `Test`, `Bridge`/`converseBridge`, symmetric `Returnability` instantiating `Observability` over runs from `RealizePt` and `Realizability`, `SkewSpan`, `fromTowerSpan`), common-future cospan composition (`cospanBridge`, `stackSkew`, `observabilityCompose` without lower completeness, `realizabilityCompose`, `obsCounterexample-skew`, non-vacuous `IncompleteLowerWitness`), exact path-level interpretability (`SplitWeakInterpretability`, `Agreement`, `SplitInterpretability`, `interpretRun-unique`, `stackSplitInterpretability`), skew liveness (`Progress`, `BoundedLiveness`, `UniformLiveness`, `stackBoundedLiveness`, `stackUniformLiveness`), stored continuations (`Store`), 3-layer associativity (`Regroup`), disjoint safe points (`ParityExample`, `parity-skew-witness-past-zero`), and the 3D reflective de-fuse / mid-flight hot-upgrade / bounded mailbox-drain / re-fuse seam (`ReflectiveControl`, `fused-splitInterpretability`, `fusionSkew-realizability`, `fusionSkew-not-observable`, `upgradeSkew-observability`, `upgradeSkew-realizability`, `quiescentUpgradeSkew`, `reflective-drain-trip`, `endSt`-indexed `ReflectiveOutcome`, `reflective-defuse-upgrade-refuse`, `reflective-no-forgery`, `reflective-outcome-cap-stays-spent`, `reflective-cap-stays-spent`); `--safe --without-K`; not a Tm
agda/Muro/Tower/Quot.agda quotient transition systems and spans (`StateEqv`, `QuotSpec`, `QuotEffective`, `ForwardCong`, stutter-tolerant `WeakCong`, `QuotSys`, `quotSpan`, `quotSpan-complete-weak`, `quot-transfer-always`, `quot-stack-*`), universal morphism factoring (`quotFactorMor`, `quotFactor-state`), quotient-mediated horizontal migration (`quotMigrateObs`, `quotMigrateWeak`, `quotMigrate-resume-*`), quotient skew towers (`quotSkewSpan`, `quotSkew-observable`, `quotSkew-splitInterpretability`, `stackQuotSkew-*`), control-plane server quotients (`BackCong`, `QuotBack`, `quotCoupledSpan`, `quotCoupled-complete`, `quotCoupled-no-forgery`), and closed witnesses (`TwoImplSumQuot` with `posWork-not-forwardCong` / `posWork-weakCong` / `posWork-sum-mono` / bidirectional migration with `AccSys`, plus `NonCongCounterexample`); `--safe --without-K`; not a Tm
agda/Muro/Tag.agda      constructor tags (Check compares tags before structure)
agda/Muro/Spine.agda    application spines (constructor / dty applications), spine views
agda/Muro/Frag.agda     the ⊢ fragment as a predicate on terms, signatures, contexts
agda/Muro/Reduction.agda  parallel reduction ⇛, confluence
agda/Muro/Convert.agda  whnf strategy ⟶ and conversion ≈ for ⊢
agda/Muro/Data.agda     IsData, InstParams, BrTy: what the data rules are stated with
agda/Muro/Judgement.agda  inductive ⊢ with uses (core fragment, with data / match / ν)
agda/Muro/Typing.agda   declarative ⊨ (no uses); substitution, preservation
agda/Muro/Wall.agda     mode wall theorem (no-spec-head-⇒, no-spec-head-⇐)
agda/Muro/Wall/Mode.agda  the same facts on the declarative judgment (no-spec-head-⊨, def-allowed-⊨, no-erased-var-⊨, at-mode-⊨)
agda/Muro/Wall/Frag.agda  checker refusal of a spec head on the check-sound fragment (infer-frag, check-frag)
agda/Muro/Consistency.agda  Empty-nf, Empty-nf⊨, progress-raw⇐ (Prog e ⊎ NatClash σ) for every signature, progress-⇐ under ClashFree; preservation at Empty; Empty-evid is not proved; Do not cite Empty-evid; Normalising is a named parameter of Empty-evid-from, not a postulate
agda/Muro/Soundness.agda  Agda Check says yes → ⊢ derives it, on the proved fragment, one direction, GoodSig, every fuel; the Elixir checker is an unproved mirror
agda/Muro/Soundness/Conv.agda   whnf-sound, conv-sound
agda/Muro/Soundness/Views.agda  views, isData-sound, GoodSig, instParams / index clashes on a telescope
test/muro_check_test.exs
```

## Install

`mix muro.check`, `mix muro.run`, `mix muro.mutate`, `mix muro.synth`, `mix muro.fill`, `mix muro.trace`, `mix muro.lower`, `mix muro.lsp`, `mix muro.words`, `mix muro.emit`, `mix muro.gen`, `mix muro.init`, and `mix muro.deps.get` run in any directory once the archive is installed, with or without a `mix.exs`.

A project without Elixir uses the self-contained executable: `mise use -g github:murolang/muro@0.29.65`. If mise answers `No versions found` or a 404 from `mise-versions.jdx.dev`, run `mise settings set use_versions_host false` first. The commands are `muro check`, `muro run`, `muro emit`, `muro gen`, `muro init`, `muro skills add`, `muro deps.get`, `muro mutate`, `muro synth`, `muro fill`, `muro trace`, `muro lower`, `muro lsp`, `muro words`, and `muro ui`. `muro ui path.muro` prints how to install muro_visor and does not start the explorer. The page is [Visual explorer](explorer.md). The manifest is `muro.toml` or `[package.metadata.muro]` in `Cargo.toml`. The executable page is [The executable](binary.md).

Install it from Hex:

```
mix archive.install hex muro
```

Alternatively, from a checkout of this version:

```
mix deps.get
mix archive.build
mix archive.install muro-0.29.65.ez
```

From GitHub, Mix fetches the default branch and builds the archive:

```
mix archive.install github murolang/muro
```

`--force` skips the install question.

`mix muro --version` prints `Muro v` and the version of the copy that ran. Inside a project that depends on muro, the project's copy runs after `app.start`. Inside any other project, or outside a project, the archive's copy runs and the host is neither compiled nor started. The version line names the copy that ran.

A script run with `mix run --no-start` does not see the archive. Archives are on the code path only for Mix tasks. Use `mix muro.check` and `mix muro.emit`.

`mix muro.emit path.muro` prints the Elixir module (runs, `repr` codecs, and order checks for sessions, choreographies, choreography families, and keyed families in the same module). `mix muro.emit path.muro > path.ex` saves it. `mix muro.emit path.muro --backend exunit` prints one ExUnit module for the book's closed equations, including a library whose `param`s are not supplied. `mix muro.emit path.muro --backend pytest` prints one pytest module for those same equations. A book with a session, a choreography, or a keyed family also carries the order checker and one order test per protocol in that module. `--checker-only` prints that checker alone. The module imports only the standard library. The page is [Pytest](pytest.md). `mix muro.emit path.muro --backend rust-test` prints one Rust test file for those same equations. `mix muro.emit path.muro --backend csharp-test` prints one C# xUnit file for those same equations. `mix muro.emit path.muro --backend fsharp-test` prints one F# xUnit file for those same equations. `--imports` with any of these five also collects the files the book imports directly. `mix muro.emit path.muro --backend go` writes `<stem>.go` next to the file: the session machines, the choreography monitors, the keyed-family dispatchers, the run functions, streams, and data declarations. A jump may enter another session or its dual, and a `case` on a run of one argument calls that run. A book of `data` alone is the sealed types. `--package NAME` sets the package clause. The page is [Go](go.md). `mix muro.emit path.muro --backend lean` writes `<stem>.lean` next to the file: Lean 4 core only, the data types, the run functions as total defs, a session as a state machine, a choreography as a monitor, a keyed family as a dispatcher, and each closed evidence equation as a theorem the Lean kernel checks by `rfl`. That check is the host kernel, not a proof that Muro emit is correct. `--namespace NAME` sets the namespace. A stream is refused. The page is [Lean](lean.md). `mix muro.emit path.muro --backend haskell` writes `<stem>.hs` next to the file: one Safe module, strict data and strict runs, `Nat` as `Natural`, and a guarded stream as a lazy tail. Erased arguments are omitted. A session in the supported fragment is a phantom channel the host drives. `--haskell-linear` emits a `%1` arrow for a binder graded linear. Affine and graded binders stay ordinary arrows. The muro checker remains the enforcement. A choreography, a keyed family, a temporal formula, a conformance, a meeting, an F32 or machine run, and a session outside that fragment are refused. The page is [Haskell](haskell.md). `mix muro.emit path.muro --backend v` writes `<stem>.v` next to the file: one V module, data, runs, `Nat` as a checked `u64`, and a session as a step function. A choreography, a keyed family, and a temporal formula are refused. The page is [V](v.md). `mix muro.emit path.muro --backend bend` writes `<stem>.bend` next to the file: one Bend 2 file, data as Data types, runs as total defs, `Nat` as `Nat`, and `U32` as `U32`. A closed Nat above 4294967295 is refused. A binder used twice on one path is marked `+` when its type is Data. `bend --check-only` accepting the file is Bend's checker, not a proof that Muro emit is correct. A stream, a session, a choreography, a keyed family, a temporal formula, a conformance, a meeting, `U8`, `U64`, `I64`, `F32`, and bytes are refused. The page is [Bend](bend.md). `mix muro.emit path.muro --backend rattle` writes `<stem>.rt` next to the file, mirroring `--backend rust` for Rattle (`Drop` on value types, linear protocol states, no unchecked arithmetic, raw slice indexing, or narrowing `as` casts); `--contracts` adds `#[total]` and AnTT `requires` / `ensures` blocks, and `--out DIR` scaffolds a Bazel and AnTT crate. Rattle and AnTT checking the file is Rattle's checker, not a proof that Muro emit is correct. The page is [Rattle](rattle.md). `mix muro.emit path.muro --backend verilog` writes `<stem>.v` next to the file: combinational Verilog-2001 modules for exported runs over `WBool`, `U8`, `U32`, `U64`, `I64`, all-nullary data, `Opt`, pairs, non-recursive single-constructor records or `unboxed data`, and statically sized vectors, with guarded out-of-range shifts and unrolled static vector folds. Everything outside the fragment is refused by name (`--explain` lists every refused run). The Verilog backend is trusted generated code, covered by emit tests. There is no verified compilation. The page is [Verilog](verilog.md). `mix muro.emit path.muro --backend family-json` prints the hold graph of each family as JSON. `mix muro.emit path.muro --backend mermaid` prints that graph as Mermaid: one flowchart per keyed family, and one sequence diagram per family of a choreography. The pages are [State machines](fsm.md), [Emit](emit.md), [Closed equations as tests](exunit.md), [Pytest](pytest.md), [Rust tests](rust-test.md), [C# tests](csharp-test.md), and [F# tests](fsharp-test.md).

`--backend zig` writes `<name>.zig` next to the file. A function takes `muro__allocator` first only if it allocates, directly or through a call; a function without it returns a plain type; a function with it returns an error union. `zig` translates it. There is no verified compilation. After the proved fragment, tests and trust take over.

`--backend mbi` writes `<stem>.mbi` next to the file only when the book has exactly one exported run and that body erases, and the binder grades stay. Any refusal, including a book with no exported run and a book with more than one, writes nothing and leaves an image already at that path byte for byte. The file is the image muro-beam loads. It is not Erlang BEAM bytecode. A run the entry calls is a closed definition in the image. A name that is not a run, data, a pair, a word, or a stream is refused. Two definitions that call each other are refused. muro-beam checks the image again. Writing the file is not that check. The page is [MBI images](mbi.md).

`--backend c` writes C. `Nat` is `muro__nat`, a `uint64_t`. Rust and Zig emit the same integer as `muro__Nat`, a `u64`. `suc` and a library `plus` trap at 2^64−1, and a numeral that does not fit is refused. Inside a NIF, overflow of `suc`, `plus`, or `str_len` raises `ArgumentError` via `longjmp`; standalone C aborts. A pure Nat book still builds a Peano chain. In the protocol image `Nat` is a checked 64-bit word, and `suc`, the library `plus`, and the standard `times` trap on overflow. A session in the book is also a pure step, and the host keeps the transport. The Mix task builds a NIF when the working directory is the loaded Mix project. Add `{:elixir_make, "~> 0.10", runtime: false}` to the project deps, or run the task inside a project that depends on muro. Without `elixir_make`, that NIF stops and names the dependency. Outside the loaded project the task writes the `.h` and the `.c` only, and so does the executable. `nx` and `makeup` are optional. Checking and emitting Elixir do not load them.

## Committed modules

A project commits the modules `muro gen` writes. The `.muro` file is the source. Do not edit the generated file by hand. Change the `.muro` file and run `muro gen`.

`muro skills add` writes this block into `AGENTS.md`, and into `CLAUDE.md` when that file already exists, and writes the agent skills under `.agents/skills/`. It does not write `.cursor/skills` or `.claude/skills`. The command lines, the version, and the example path are filled from the project. The markers are part of the block. Each marker is a whole line. A trailing carriage return is allowed. An inline mention is left as prose. The file's line endings stay. Skill bodies are marked sections of this page, of [Committed modules](gen.md), and of [Synthesis](synth.md).

<!-- muro:begin -->
Muro has two jobs: spec and evidence. `run` is what is emitted.

The wall: in the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence, `no-spec-def-in-run` forbids a spec definition in a run, and `no-evid-def-in-run` forbids an evidence definition in a run. `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no spec-headed subject. On the declarative judgment the same facts are `no-spec-head-⊨`, `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, `no-evid-def-in-run-⊨`, and `no-erased-var-⊨`, and `at-mode-⊨` is a spec head in a position listed by `AtMode` (`Muro.Wall.Mode`). On the fragment `check-sound` covers, `infer-frag` and `check-frag` (`Muro.Wall.Frag`) say the checker refuses a spec head outside spec. Emit's omission of spec and evidence is by construction and tests, trusted rather than proved.

This project is pinned to Muro {{version}}. Commands for this project:

{{commands}}

Every binder is typed and every motive is written. Copy syntax from the bundled examples, not from memory. `out of fuel` is not acceptance; raise `--fuel` and check again. Generated files are not edited by hand.

Emit backends: {{backends}}. The emit skill names the flags (`--node`, `--imports`, `--prefix`, `--impl`, `--fuel`, `--runtime-module`, `--emit-runtime`, `--no-judge`, `--out`). `--backend beam` is refused; use `mbi`. Mix forms (`mix muro.check`, `mix muro.run`, `mix muro.emit`, `mix muro.gen`, `mix muro.synth`, `mix muro.fill`, `mix muro.trace`, `mix muro.mutate`, `mix muro.deps.get`) are the same commands in an Elixir project.

Success from `muro check` is a `Muro v…` line, then `All terms check. Design rule: evidence never becomes a run.`

`muro synth` exits 0 only when the output book checks and contains the homomorphism of the synthesized ranking. The synthesized PredProg is itself the certified term. It is not the Finder's ranking.

Agent skills (read these; do not invent tags, implicits, metavariables, or tactics):

- `.agents/skills/muro-book/SKILL.md` — write a book
- `.agents/skills/muro-check/SKILL.md` — check and fix refusals
- `.agents/skills/muro-emit/SKILL.md` — emit and backends
- `.agents/skills/muro-gen/SKILL.md` — manifest, gen, version pins
- `.agents/skills/muro-synth/SKILL.md` — synth, fill, mutate; the PredProg is the certificate
- `.agents/skills/muro-contracts/SKILL.md` — fsm contracts, packages, repr, params

Bundled examples: `.agents/skills/muro-book/examples/`. Nearest example: `.agents/skills/muro-book/examples/{{example}}.muro`. Docs: https://muro-lang.dev/docs and https://muro-lang.dev/docs/for-agents

The skills live under `.agents/skills/`. This command does not write `.cursor/skills` or `.claude/skills`, so a project-local editor config is left alone. Copy or symlink the `muro-*` skill folders there if your editor only loads those paths.
<!-- muro:end -->

`muro.exs` at the project root, a `:muro` key in `mix.exs`, `muro.toml`, or `[package.metadata.muro]` in `Cargo.toml` names each book and the target path. A `[[refused]]` entry names a book that must fail the requirements in `breaks`. `muro gen` prints `refused as expected: <book> (<names>)` and emits nothing for it. `muro check --expect-refused NAME [--against PATH] path.muro` is the same check. Elixir and exunit entries also name the module. A pytest entry names a `.py` target and may omit the module. When the book has a session, a choreography, or a keyed family, that file also carries the order checker and one order test per protocol. `checker` on that entry writes the order checker to its own `.py` file, which imports only the standard library, and the test file imports it. Without `checker`, the checker stays in the test file. `muro gen --check` compares both files. The header comment and the target rules are unchanged. A Rust test entry names a `.rs` target and may omit the module. A C# test entry names a `.cs` target and may omit the module. An F# test entry names a `.fs` target and may omit the module. An `:otp` entry names a `.ex` target and may omit the module. An `:mbi` entry names a `.mbi` target and may omit the module. A Go entry names a `.go` target and may omit the module. A family JSON entry names a `.json` target and may omit the module. A Mermaid entry names a `.mmd` target and may omit the module. An entry may add `[kind: :exunit, impl: Adapter, imports: true]`, `[kind: :pytest, impl: "host.rounding"]`, `[kind: :rust_test, impl: "crate::rounding"]`, `[kind: :csharp_test, impl: "Host.Rounding"], [kind: :fsharp_test, impl: "Host.Rounding"]`, or `[kind: :c]`, `[kind: :rust]`, `[kind: :rust, runtime: "crate::muro_rt"]`, `[kind: :rust_runtime]`, `[kind: :zig]`, `[kind: :asm]`, `[kind: :js]`, `[kind: :go]`, `[kind: :otp]`, `[kind: :mbi]`, `[kind: :family_json]`, or `[kind: :mermaid]`. `imports:` is valid on an exunit entry, a pytest entry, a Rust test entry, a C# test entry, and an F# test entry. `runtime:` is only valid for `kind: :rust` and `kind: :rattle`. `kind: :rust_runtime` writes the shared runtime module at a `.rs` target and `kind: :rattle_runtime` writes it at a `.rt` target; both may omit the module. In `muro.toml` those entries' `backend`s are `rust-runtime` and `rattle-runtime`, and the key is `runtime`. `muro:` is the version the books are checked with. `muro gen` and `mix muro.gen --check` refuse to run when it differs from the running version. The message names both versions. One invocation type-checks each book once and emits every target of that book from that copy, including both files of a C target. `--skip-check` does not type-check the module books; a `[[refused]]` entry is still checked. `--check --skip-check` still compares bytes. The default type-checks.

`mix muro.init` creates `muro.exs` and `priv/muro/`. It prints a note that points at `muro skills add`. It does not write `AGENTS.md` or the skill files. `muro init --backend` stores that backend as the manifest's top-level `backend`. `muro init` writes the one manifest the directory calls for. If `muro.exs`, `muro.toml`, or `[package.metadata.muro]` is already present, it prints a diff of that file in its own format and leaves every file as it is. `mix muro.init --ci github` writes `.github/workflows/muro.yml`. The job installs the archive with `mix archive.install hex muro <version> --force`, with the version from the manifest, and runs `mix muro.gen --check`. `muro init --ci github` installs the executable and runs `muro gen --check`.

The page is [Committed modules](gen.md). Package imports (`import "pkg:..."`, `muro_deps:`, `mix muro.deps.get`, `muro.lock`) are [Packages](packages.md). The ordinary library is `import "std:file.muro"` ([Library](library.md)). It is compiled into the compiler. It is not the prelude, and it is not a package.

## Commands

```
mix deps.get
mix test
mix muro.check
mix muro.check examples/half_ok.muro
mix muro.run examples/half_ok.muro half 8
mix muro.run examples/ramanujan.muro ramanujanAt 120 16 160 --decimal 40
mix muro.mutate examples/half_ok.muro --only half
mix muro.mutate path.muro --evidence --max-mutants 50
mix muro.synth path.muro
mix muro.synth path.muro --on traces
mix muro.fill path.muro --def name
mix muro.trace path.muro trace.ndjson
mix muro.trace path.muro --live [--save-state FILE] [--load-state FILE]
mix muro.trace --generate path.muro
mix muro.lsp
mix muro.words [--json]
mix muro.emit path.muro --backend exunit
mix muro.emit path.muro --backend exunit --imports
mix muro.emit path.muro --backend pytest
mix muro.emit path.muro --backend rust-test
mix muro.emit path.muro --backend csharp-test
mix muro.emit path.muro --backend fsharp-test
mix muro --version
mix muro.init
mix muro.gen
mix muro.gen --check
mix muro.gen --skip-check
mix muro.deps.get  # fetch muro_deps/ and write muro.lock
make agda          # Job B only; needs vendor/agda-stdlib v2.3. Serial, unless -j.
```

On success, `mix muro.check` prints the version that checked the book, then one line per keyed family (a family of a choreography prints `family <name>: <choreography> per key`) and one line per temporal declaration, in book order, then one line per projected pair of each choreography, then one line per definition the entry file reaches that depends on an axiom (`dne: depends on classical.LEM` when the entry file is `lib/muro/std/classical.muro`), then:

```
Muro v0.29.65
All terms check. Design rule: evidence never becomes a run.
```

A family marked `may redeliver` prints that mark on its line. A family marked `may revert` prints that mark after it. The printed order is fixed. A formula that says `relies idempotent init`, `relies in order`, or `relies dense`, and holds, prints `<name>: depends on contract idempotent init`, `in order`, or `dense` on the next line. `may redeliver` and `may revert` are not that line. A book with no keyed family, no temporal declaration, no choreography, and no reached definition that depends on an axiom prints those two lines and nothing between them. An imported definition the entry file does not reach is not a line. A `run` that reaches an axiom is a refusal, not a line. Use an axiom in evidence and spec, never in a `run`'s dependency cone. When the checker says `a run depends on`, move that classical step into evidence or remove the dependence. The refusal is in [The wall](wall.md#axioms). A book that imports packages prints `conforms to <name> <version> (sha256 <hash>)` after that sentence, one line per package it loaded. A book that imports none, and `mix muro.check` with no path, print only those two lines. With no path the task checks the built-in book (`Muro.Example.book/0`), the same book as `examples/half_ok.muro`. It does not walk `examples/`.

`Muro.Check.check_sig/2` returns `:ok` on a well-typed book, or `{:error, msg}` with every definition error in book order. `check_sig(book, fuel: n)` sets the fuel for each definition. Definitions are checked concurrently; the fuel is the bound, not a wall-clock timeout.

## Representations (do not add a third)

| Layer | Form | Where |
| --- | --- | --- |
| Parser / pretty / emit | named FOAS | `lib/muro/{parser,ast,emit}.ex` |
| Check / subst | de Bruijn | `lib/muro/{check,subst}.ex`, `agda/Muro/{Check,Subst}.agda` |
| Examples and metatheory | de Bruijn `Tm n` | `agda/Muro/Syntax.agda`, `agda/Muro/Example*.agda` |

Elixir constraints when you are in Job B: ASCII identifiers only. Do not define local `hd/1`. Guards cannot call ordinary `defp` helpers. `repr` entries are host-side declarations checked by `Muro.Repr`, not part of the Agda calculus.

## What is not in the language

Type : Type, cubical, tactics, implicits, unification, metavariables (a `?` always fails; it does not unify; `mix muro.fill` replaces a `?` that is the whole body of one definition), extra quantities, `+` on Stream or Either, typing raw Elixir, emitting spec or evidence, an axiom whose tag is not evidence, a run that depends on an axiom.

Full list: [Limits](limits.md). An evidence Cauchy real and an absolute projection onto F32 are `examples/real_proj.muro`. The real is erased. The statement is [Reals](reals.md#evidence-cauchy-real).

## Releasing

Merging a version bump to main is the publish. Once the Elixir CI job on that commit is green, the `Hex and tag` job in CI publishes the `mix.exs` version to Hex unless that version is already there, pushes the annotated tag `vX.Y.Z` if it is missing, and then builds the self-contained binaries. A push that does not bump the version succeeds without moving an existing tag and without building the binaries. The publish does not wait for Agda or muro_visor, and the binary job does not delay the Hex publish. `muro_visor` is not published this way: Hex stages it, and it still needs 2FA.

The first publish through this workflow needs the repository secret `HEX_API_KEY`. Generate a key with `mix hex.user key generate --key-name muro-ci --permission api:write` and add it as `HEX_API_KEY` on murolang/muro. A missing secret fails the publish job with a clear error and does not print the key. The executable page is [The executable](binary.md).

## Agent skill: writing a book

<!-- muro-skill:book:begin -->
# Writing a Muro book

Muro is an explicit affine dependent type theory. You write the program together with its types, motives, and proofs. Nothing is inferred. In the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence, `no-spec-def-in-run` forbids a spec definition in a run, and `no-evid-def-in-run` forbids an evidence definition in a run. `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no spec-headed subject. On the declarative judgment the same facts are `no-spec-head-⊨`, `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, `no-evid-def-in-run-⊨`, and `no-erased-var-⊨`, and `at-mode-⊨` is a spec head in a position listed by `AtMode` (`Muro.Wall.Mode`). On the fragment `check-sound` covers, `infer-frag` and `check-frag` (`Muro.Wall.Frag`) say the checker refuses a spec head outside spec. Emit's omission of spec and evidence is by construction and tests, trusted rather than proved. Only `run` terms are emitted.

Docs: [For agents](https://muro-lang.dev/docs/for-agents), [Grammar](https://muro-lang.dev/docs/grammar), [The wall](https://muro-lang.dev/docs/wall), [Terms](https://muro-lang.dev/docs/language), [Examples](https://muro-lang.dev/docs/examples).

## Do

- Write a `.muro` file against the grammar. Put new programs where the project already keeps books, or in `examples/` in a checkout of muro itself.
- **Copy syntax from the bundled examples, not from memory.** This skill ships `examples/half_ok.muro` (the canonical book: a spec, a program, and a theorem about it), `examples/nats.muro`, and `examples/meet.muro` under `.agents/skills/muro-book/examples/`.
- Keep every binder typed. Write every motive.
- Use only the tags `run`, `run internal`, `spec`, and `evidence`.
- `pred`, `plus`, `inj-suc`, `plus_suc`, `sym`, and `cong` are already in scope (`lib/muro/prelude.muro` in a checkout; the same prelude is in the package). Defining one of those names replaces it, and drops any prelude definition that refers to it.
- The ordinary library is `import "std:<file>.muro"` ([Library](https://muro-lang.dev/docs/library)). Do not copy `List`, `Maybe`, or `Bool` into a new file, and do not add those names to the prelude. Do not copy `Either`, `left`, or `right` into a book that imports `std:classical.muro`.
- Write a library for many environments with `param` entries, and check it through a file that supplies them with `def` or `data` of the same names and tags ([Params](https://muro-lang.dev/docs/language#params)).
- Leave `?` only while a term is unfinished. A hole always fails and is not in the finished book. A `?` is not an axiom. It prints `expected` and `context`; fill it. `muro fill` replaces a `?` that is the whole body of one definition.
- An axiom is `axiom NAME : evidence TYPE`, with no body. Only that declaration is an axiom. The type is evidence. A `run` that depends on an axiom is refused and is not emitted. See [The wall](https://muro-lang.dev/docs/wall#axioms) and [Library](https://muro-lang.dev/docs/library#classicalmuro).

## Do not

- Invent tags, implicits, metavariables, or tactics.
- Promote a spec to evidence or evidence to a run.
- Treat a `?` as an axiom.
- Edit generated modules by hand. Change the `.muro` file and run `muro gen`.
- If you are only writing a book, do not edit the type theory (`agda/`, `lib/muro/*.ex`, `lib/mix/tasks/`). That is a different job; see [Extending the kernel](https://muro-lang.dev/docs/extending).

A definition is in the book as soon as it parses. The checker sees the whole book. Forward references are allowed. Emit keeps `run` only.

## Skeleton

```
-- comments start with --
def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
  λ (n : Nat) → λ (m : Nat) →
    match n motive (λ _ → Nat)
      | 0 => m
      | suc np => suc(plus np m)
```

```
muro check path.muro
```

What is not in the language: Type : Type, cubical, tactics, implicits, unification, metavariables (a `?` always fails; it does not unify), extra quantities, typing raw host code, emitting spec or evidence, an axiom whose tag is not evidence, a run that depends on an axiom. Full list: [Limits](https://muro-lang.dev/docs/limits).
<!-- muro-skill:book:end -->

## Agent skill: checking a book

<!-- muro-skill:check:begin -->
# Checking a Muro book

`muro check path.muro` type-checks a book. Several paths are checked in one command and printed in the order given, each under a header `# ` and the path. A single path has no header. The exit code is 1 when any book is refused, and every refusal is printed. `--fuel` applies to every file. The self-contained executable runs this check and skips Mix startup. In an Elixir project the same command is `mix muro.check path.muro`. With no path, `mix muro.check` checks the built-in `half_ok` book.

Docs: [For agents](https://muro-lang.dev/docs/for-agents), [The wall](https://muro-lang.dev/docs/wall), [Fill](https://muro-lang.dev/docs/fill).

## Commands

```
muro check
muro check path.muro
muro check a.muro b.muro c.muro
muro check --fuel 20000 path.muro
muro check --fuel 20000 a.muro b.muro
muro check --expect-refused NAME path.muro
muro check --expect-refused NAME --against main.muro path.muro
muro check --certificate path.muro path.core path.core.cert.muro
muro check --json path.muro
muro check --json --fuel 1 path.muro
muro check --max-states 2000000 path.muro
muro check --family-search full path.muro
mix muro.check path.muro
mix muro.check --json path.muro
mix muro.check a.muro b.muro
mix muro.check --fuel 20000 path.muro
```

`--fuel` is the checker's reduction bound. The default is `Muro.Check.default_fuel/0` (2000). The same bound applies to every file named on the command.

`--json` writes one JSON document on standard output and leaves standard error empty. The schema is `muro.check/v1`. Each declaration has a status `proved`, `failed`, or `unknown`, and the source range the parser recorded. A definition may include `doc`, `equation`, and `refutes`. The file includes `docs` for a clause that names a definition from another file, a `std:` book, or the prelude. The entry's `book` is that file's path, the `std:` id such as `std:bool.muro`, or `prelude`. A hole is `unknown`. An axiom is `unknown`. Out of fuel is `unknown`. Exit codes are the same as without `--json`. `--json` does not combine with `--expect-refused` or `--against`. The page is [Check JSON](https://muro-lang.dev/docs/check-json). The books in `test/fixtures/check-json/` are the ones an external adapter runs.

`--max-states N` is the most reachable states one keyed family's search keeps in memory. The default is 1000000. Past N each temporal declaration over that family whose search hits the bound fails with `more than N reachable states`. A formula whose own search hits the bound does not fail the family declaration. That is not acceptance. Matching `always` formulas are discharged without search by the hold-rule lemmas in `agda/Muro/Family/Unified.agda`, and every held `for every key` obligation is discharged by `Muro.Family.Unified.once-every-obligation` without a search, under either `--family-search`, so `--max-states` bounds only the formulas that still search. For remaining `always` formulas, `--family-search cone` (the default) decides each on a smaller model that keeps what it reads; soundness of that reduction is proved in `agda/Muro/Family/Cone.agda` (`cone-always-sound`, `cone-obligation-sound`). A formula that does not hold on its smaller model is decided on the full search, and once a formula falls back to it and that search fits under `--max-states`, the family's later formulas are decided on it too, without a smaller model. `--family-search full` runs every non-lemma formula on the full search. `eventually` and `leads_to` always use the full search. See [Temporal](https://muro-lang.dev/docs/temporal#a-smaller-model-for-each-formula).

## Success and errors

Success is a `Muro v…` line, then `All terms check. Design rule: evidence never becomes a run.` A keyed family, a temporal declaration, a choreography, an axiom a reached definition depends on, and a package conformance may print lines between the version and that sentence, in book order. A formula discharged by a proved hold-rule lemma prints `temporal <name>: holds by the hold rule (<lemma>)`, and a discharged `for every key` step prints `<step>: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)`. Under `--family-search cone` (the default), a non-lemma `always` formula decided on its smaller model prints `temporal <name>: holds in N reachable states of its smaller model, M transitions`. Each `for every key` obligation is discharged by `Muro.Family.Unified.once-every-obligation` and prints `<step>: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)`. A searched formula whose unguarded positive `resolved k B` atom names a `B` with fewer than 2 instances on some key of the script prints `<name>: depends on script instance count (...)`, naming `B` and each such key with its count. A book with none of them prints the two lines. See [State machines](https://muro-lang.dev/docs/fsm#an-external-contract) and [Packages](https://muro-lang.dev/docs/packages).

`--expect-refused NAME` checks one book that must fail that requirement. Repeat the flag for each name. The book must parse, every other declaration must check, and each named requirement must fail. Success prints the version and `refused as expected: <path> (<names>)`. It does not print `All terms check`. `--against PATH` requires the same formula in both books after parsing. Comments, whitespace, and line numbers are ignored.

Read every error. The checker reports each definition that fails, in book order, separated by a blank line. Parse and check errors start with `line:col`. Conversion prints surface types (`Fin n`, not `#0`). A `?` prints `expected` and `context`; fill it.

`mix muro.check` on a library of unsupplied `param`s names the params it is missing. Check that library through a file that supplies them.

## Common refusals and how to fix them

- **`out of fuel` is not acceptance, and it is not a type error.** The checker gave up reducing. Raise `--fuel` and check again.
- **A multi-line `match` used as an argument needs parentheses.** Wrap the whole `match … | … => …` in `( … )`.
- **Reusing an affine variable inside a recursive `def` can be reported as `recursive call does not descend on a smaller argument`.** Before you change your recursion, check whether a non-reusable variable is used twice.
- **`match` branches must follow the order the constructors were declared in.**
- **Erased guards cannot rule out `run` branches.** An `evidence` or erased argument does not make a branch of a `run` term unreachable. Encode the invariant in a run-mode indexed type instead ([Indexed data](https://muro-lang.dev/docs/indexed)).
- **A long chain of `suc` is slow** to check. A closed numeral is a machine integer. A closed application of the library runs `pred`, `plus`, `times`, `max`, `min`, `minus`, `quot`, `rem`, and `compare`, as well as `Le` from `std:le.muro`, reduces as an integer without spending fuel in proportion to the value. Prefer machine words when the book allows it ([Machine numbers](https://muro-lang.dev/docs/machine)).
- **A `run` that depends on an axiom is refused** and is not emitted. An axiom is `axiom NAME : evidence TYPE` only.
- **Redefining a prelude name** (`pred`, `plus`, `inj-suc`, `plus_suc`, `sym`, `cong`) replaces it and drops any prelude definition that refers to it.

`muro fill path.muro --def name` writes a body for a definition whose body is `?`. It tries terms in order of size. A run is kept when the book's closed equations about that name still check. Evidence is kept when the type checks. It is a search. It is not `muro synth`. See [Fill](https://muro-lang.dev/docs/fill).

`muro trace SPEC.muro TRACE.ndjson` checks a recorded NDJSON trace against one session (through `Muro.Deriv`) or one choreography (`Muro.Choreo.advance/2`). `muro trace SPEC.muro --live` checks incoming NDJSON messages on stdin one line at a time, flushing each decision immediately, and `--save-state` / `--load-state` persist and validate `muro.trace.state/v1` JSON between runs. `muro trace --generate SPEC.muro` writes traces of that protocol. See [Traces](https://muro-lang.dev/docs/trace).
<!-- muro-skill:check:end -->

## Agent skill: emitting a book

<!-- muro-skill:emit:begin -->
# Emitting a Muro book

Emit only after a successful check. Spec and evidence are omitted. Erased arguments are dropped. Only `run` terms are emitted.

Docs: [Emit](https://muro-lang.dev/docs/emit), [GPU](https://muro-lang.dev/docs/gpu), [MBI images](https://muro-lang.dev/docs/mbi), [State machines](https://muro-lang.dev/docs/fsm), [Go](https://muro-lang.dev/docs/go), [Lean](https://muro-lang.dev/docs/lean), [Haskell](https://muro-lang.dev/docs/haskell), [V](https://muro-lang.dev/docs/v), [Bend](https://muro-lang.dev/docs/bend), [Rattle](https://muro-lang.dev/docs/rattle), [Verilog](https://muro-lang.dev/docs/verilog), [Closed equations as tests](https://muro-lang.dev/docs/exunit), [Pytest](https://muro-lang.dev/docs/pytest), [Rust tests](https://muro-lang.dev/docs/rust-test), [C# tests](https://muro-lang.dev/docs/csharp-test), [F# tests](https://muro-lang.dev/docs/fsharp-test), [Host representations](https://muro-lang.dev/docs/repr).

## Backends

`muro emit path.muro` prints Elixir (the default). `--backend NAME` selects the backend. The accepted names are:

- `elixir` — Elixir module; the default. Module name from the file stem, or the name `Muro.emit_file/2` is given. Also carries the book's order checks (session steppers, choreography monitors, choreography-family dispatchers, keyed-family dispatchers, with `down` for `may fail`) in the same module when preparable; public order-check functions are `init/2`, `step/4`, `down/3`, `done?/2`, `expected/2`, `trace/4`, `g_*`, and `cf_*`, taking `_2`, `_3`, ... on a clash with a run. Books without emittable protocols keep their run-only output.
- `core`: `<stem>.core`, sequential Core Erlang emitted directly from `Muro.IR` for OTP `:from_core` without invoking `elixirc` (`--module NAME` overrides the Core Erlang module atom). `--validate` runs the same emitter, reports per-function three-state coverage (`validated`, `validated_conditional`, `tested_only`) on stderr, and writes the erasable proof-by-reflection sidecar certificate `<stem>.core.cert.muro` checked by `muro check` (`muro check --certificate book.muro book.core book.core.cert.muro` runs the full hash and AST anti-spoofing audit). Fails closed with no output written if any in-scope function fails validation. The page is [Core Erlang semantics](https://muro-lang.dev/docs/core-erlang).
- `c` — `<name>.h` and `<name>.c`. A `Nat` run may also be a NIF when the Mix task runs inside the loaded Mix project. `--prefix TEXT` prepends a C identifier (including the separator, as in `admit_`) to every run the host calls and to that book's session entry points. Other backends refuse `--prefix`.
- `rust` — `<name>.rs`. The same image as C, translated by `rustc`, each session as a typed, consuming step in `pub mod muro__sessions`, and each role of a choreography as a typed machine in `pub mod muro__choreographies`. Refuses a term the C backend refuses, except an unboxed value in a pair, a stream, or an `Opt`. `--runtime-module PATH` writes the book as `use PATH::*;` in place of its own copy of the runtime, so books emitted with the same path share `muro__slice` and the other runtime types. `--emit-runtime` also writes that module beside the book, named after the last segment of PATH. Without `--runtime-module`, the file is self-contained. Only `rust` and `rattle` accept both flags.
- `rattle` — `<name>.rt`. The Rust image adapted to Rattle (`Drop` on value types, linear protocol states in `muro__sessions` and `muro__choreographies`, no unchecked arithmetic, raw slice indexing, or narrowing `as` casts). Takes `--runtime-module PATH` and `--emit-runtime` (`<seg>.rt`). `--contracts` adds `#[total]` and AnTT `requires` / `ensures` blocks from proved evidence when witness and interval checks succeed. `--out DIR` writes a Bazel (`BUILD.bazel`) and AnTT (`specs/Lib.antt`, `proofs/Lib.antt`, `proofs/Invariants.antt`) crate around `src/lib.rt`. The page is [Rattle](https://muro-lang.dev/docs/rattle).
- `zig` — `<name>.zig`. The same image. A function takes `muro__allocator` first only if it allocates, directly or through a call; a function without it returns a plain type; a function with it returns an error union. A stream step takes the allocator because `uncons` calls it through `muro__Step`.
- `asm`: `<name>.s`, Cortex-M0, a Nat run, a zero-heap protocol run, or an arena-backed protocol run (boxed `data`, pairs, and polymorphic 64-bit slots via `muro_alloc`, `muro_reset`, `muro_arena_init`), and a zero-heap session stepper; a session outside the fragment is omitted with a comment. `--asm-skip-unsupported` skips a run outside the fragment. `--asm-prefix TEXT` prepends TEXT to every symbol that file defines, joined as written.
- `otp` — a GenServer for a conforming process. A marked peer is monitored; a `:DOWN` that is not a halt takes the failure arm.
- `js` — `<name>.mjs`, `<name>.d.ts`, and `<name>.d.mts`; Node runs the module. The two declaration files carry the same declarations. An exported run also exports `<name>__js` when its arguments and result are host values. That function takes and returns JavaScript values and calls `<name>`. A `move cross` and a `read cross` export `create(host)`. The host passes an object of those functions. A stay writes no call. A book with no cross is unchanged.
- `python`: `<module>.py` and `<module>.pyi` beside the book. The name is the stem folded the way pytest imports it. A standard-library module or a hard keyword is `<name>_muro`, so `string.muro` is `string_muro.py` and `class.muro` is `class_muro.py`. Each run is a function. Values match the pytest literals. `MURO_IMPL_<STEM>` overrides the pytest import, and the variable is the book stem.
- `go` — `<stem>.go`, one package for the session machines, the choreography monitors, the keyed-family dispatchers, and the run functions and data declarations. `--package NAME` sets the package clause and is valid only with this backend. A session, a monitor, or a dispatcher is not safe for concurrent use: callers synchronize, or give each goroutine its own value. A run returns the value and an error.
- `haskell`: `<stem>.hs`, one Safe module. Strict data and strict runs, `Nat` as `Natural`, a guarded stream as a lazy tail. Erased arguments and type indices are omitted. A session in the supported fragment is a phantom channel the host drives. `--haskell-linear` emits `%1` for a linear binder. Affine and graded binders stay ordinary arrows. The muro checker remains the enforcement. A choreography, a keyed family, a temporal formula, a conformance, a meeting, an F32 or machine run, and a session outside that fragment are refused. Not a manifest kind.
- `bend`: `<stem>.bend`, one Bend 2 file. Data as Data types, runs as total defs, `Nat` as `Nat`, `U32` as `U32`. A closed Nat above 4294967295 is refused. A binder used twice on one path is marked `+` when its type is Data. `bend --check-only` accepting the file is Bend's checker, not a proof that Muro emit is correct. A stream, a session, a choreography, a keyed family, a temporal formula, a conformance, a meeting, `U8`, `U64`, `I64`, `F32`, and bytes are refused. Not a manifest kind.
- `cobol`: `<stem>.cob`, one free-format GnuCOBOL file. Recursive runs are `IS RECURSIVE` subprograms with `LOCAL-STORAGE`; non-recursive and self-tail-recursive runs use `WORKING-STORAGE`. `Nat` is a checked 64-bit binary word, and `U8`, `U32`, `U64`, `I64`, and `WBool` are native binary. A slice or a string is a length plus a fixed buffer of 4096 octets. A longer literal is refused at emit time. A concatenation past 4096 octets stops the process with status 1. A session, a choreography, a keyed family, a temporal formula, a stream, a lambda, a fold, an F32 operator, polymorphic data, indexed data, and recursive data are refused. `kind: :cobol` writes the file. The target ends with `.cob`. The page is [COBOL](cobol.md).
- `mbi` — `<stem>.mbi` for muro-beam, exactly one graded run. A run it calls is a closed definition. Writing the file is not acceptance; muro-beam checks the image again. `--backend beam` is refused; use `mbi`. The file is not Erlang BEAM bytecode.
- `wgsl`: U32 and U8 compute kernels, and F32 element kernels, as WGSL. With `--out DIR` it writes `DIR/kernels` and a wgpu crate. A run outside the fragment is a comment that names the definition. It is not approximated. `--out` is valid only with `wgsl` and `rattle`. The page is [GPU](https://muro-lang.dev/docs/gpu).
- `verilog`: `<stem>.v`, combinational Verilog-2001 modules for exported runs over `WBool`, `U8`, `U32`, `U64`, `I64`, all-nullary data, `Opt`, pairs, non-recursive single-constructor records or `unboxed data`, and statically sized vectors, with guarded out-of-range shifts and unrolled static vector folds. Everything outside the fragment is refused by name (`verilog:scope: run <name>: <reason>`); `--explain` lists every refused run in book order. Trusted generated code, covered by emit tests; there is no verified compilation. Not a manifest kind. The page is [Verilog](https://muro-lang.dev/docs/verilog).
- `exunit` — one ExUnit module for the book's closed equations, on stdout.
- `pytest`: one pytest module for those same equations, on stdout. A book with a session, a choreography, or a keyed family also carries the order checker and one order test per protocol. The host module exports `<name>_events()`. A missing recorder skips that test. A graph the checker cannot prepare keeps the equation tests and prints `pytest: order checks not emitted:` on standard error. `--checker-only` prints the order checker alone. That module imports only the standard library. A book with no such protocol is refused, and a graph the checker cannot prepare is refused. The equation module is not printed.
- `rust-test` — one Rust test file for those same equations, on stdout.
- `csharp-test` — one C# xUnit file for those same equations, on stdout. With no `--impl`, a fact that reduces on both sides compares the two normal forms, and a param or a side that does not reduce is a call of the file stem.
- `fsharp-test`: one F# xUnit file for those same equations, on stdout. With no `--impl`, a fact that reduces on both sides compares the two normal forms, and a param or a side that does not reduce is a call of the file stem.
- `family-json` — the hold graph of each family as JSON, on stdout. One object, key `families`. A rule marked `, never reverted` has `"one_way": true`. A rule ends with `"doc"` when the book wrote one. Each formula of a family is judged on that family's one search. `--no-judge` builds no family graph and writes each formula as `"result": "not judged"` with null counts.
- `mermaid` — that graph as Mermaid, on stdout. One flowchart per keyed family, and one sequence diagram per family of a choreography. A marked constructor is `class <name> oneway`. A doc is `name<br/>doc` on the node.

`--imports` also collects the closed equations of the files this book imports directly. It is valid only with `exunit`, `pytest`, `rust-test`, `csharp-test`, or `fsharp-test`. `--impl` names the host module those tests call, and is valid only with `pytest`, `rust-test`, `csharp-test`, or `fsharp-test`. `--checker-only` is valid only with `pytest`. `--impl` and `--imports` do not change the checker it prints. `--node NAME` writes one call for each `cross`, registered on that node, and is valid only with the elixir backend. `--fuel N` is how far the checker reduces each definition before the book is emitted, as for `muro check --fuel`. Every backend takes it. `--runtime-module PATH` and `--emit-runtime` are valid only with `rust` and `rattle`. `--contracts` is valid only with `v` and `rattle`. `--out DIR` is valid only with `wgsl` and `rattle`. `--no-judge` is valid only with `family-json` and `mermaid`: the book is checked without searching any family graph, and no formula over a family is decided.

```
muro emit path.muro
muro emit path.muro --backend core
muro emit path.muro --backend core --validate
muro emit path.muro --backend c
muro emit path.muro --backend rust
muro emit path.muro --backend rust --runtime-module crate::muro_rt --emit-runtime
muro emit path.muro --backend rattle
muro emit path.muro --backend rattle --contracts
muro emit path.muro --backend rattle --contracts --out DIR
muro emit path.muro --fuel 5000000
muro emit path.muro --backend zig
muro emit path.muro --backend asm
muro emit http.muro --backend asm --asm-prefix http_
muro emit ws.muro --backend asm --asm-skip-unsupported --asm-prefix ws_
muro emit path.muro --backend otp
muro emit path.muro --backend js
muro emit path.muro --backend python
muro emit path.muro --backend go
muro emit path.muro --backend go --package NAME
muro emit path.muro --backend lean
muro emit path.muro --backend lean --namespace NAME
muro emit path.muro --backend haskell
muro emit path.muro --backend haskell --haskell-linear
muro emit path.muro --backend v
muro emit path.muro --backend v --v-module NAME
muro emit path.muro --backend bend
muro emit path.muro --backend cobol
muro emit path.muro --backend mbi
muro emit path.muro --backend wgsl
muro emit path.muro --backend wgsl --out DIR
muro emit path.muro --backend exunit
muro emit path.muro --backend exunit --imports
muro emit path.muro --backend pytest
muro emit path.muro --backend pytest --checker-only
muro emit path.muro --backend rust-test
muro emit path.muro --backend csharp-test
muro emit path.muro --backend fsharp-test
muro emit path.muro --backend family-json
muro emit path.muro --backend family-json --no-judge
muro emit path.muro --backend mermaid
muro emit path.muro --backend c --prefix TEXT
```

A file of unsupplied `param`s is accepted only by `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test`.

## C, Rust, Zig, and assembly refusals

The C backend refuses some terms that the Elixir backend accepts. `U8`, `U32`, `U64`, and `I64` are passed by value. A type `F32` with no operator, `Tensor`, `addt`, and `packI` are refused as `c:machine: run <name>`. An F32 operator on this backend is `c:machine in <def> (<op>)`. The table of every backend is [Machine numbers](machine.md#f32-and-tensor). Unapplied lambdas, definitions passed as values, and calls of local functions are refused as `c:lambda: run <name>`, because C has no closures. A raw `ν`, `Always`, or `~` inside a `run` is refused as `c:stream: run <name>`. Allocation goes through `muro__ALLOC`. The Zig backend prints that same image and refuses a term the C backend refuses. A function takes `muro__allocator` first only if it allocates, directly or through a call; a function without it returns a plain type; a function with it returns an error union. The Cortex-M backend prints the Nat fragment, a zero-heap protocol fragment (words, including `I64` in the `U64` layout, `Nat` as a checked 64-bit word with pinned `plus`, `times`, `max`, `min`, `minus`, and `compare`, all-nullary data, `Opt` of a one-word payload or of `U64` or `I64`, slices, `bytesCat` into a caller-provided output buffer, unboxed products, and flat single-constructor boxed data), or an arena-backed protocol image when a book uses multi-constructor or recursive boxed `data`, pairs, or polymorphic 64-bit slots (`muro_alloc`, `muro_reset`, `muro_arena_init`). `suc`, the library `plus`, the standard `times`, `bytesCat`, and `muro_alloc` trap on overflow or exhaustion in that protocol image. Without `--asm-skip-unsupported`, a run outside that fragment refuses the book (`asm:scope: run <name>: <reason>`, `c:string: run <name>`). `--explain` lists every run whose refusal is `asm:scope`. A `c:string` refusal is returned before that listing. With the flag, each such run is skipped, and an emitted run or session that calls a skipped run refuses the book. `--asm-prefix TEXT` prepends TEXT to every symbol that file defines, joined as written. It also prints a zero-heap stepper for each session whose payloads are Nat, Bit, Unit, or all-nullary data. A session outside that fragment is omitted with a comment that names the reason, and the runs are still printed. The Rust backend prints that same image and refuses a term the C backend refuses, except an unboxed value in a pair, a stream, or an `Opt`.

A `repr` makes emit also write `decode_<type>/1`, `decode_<type>/2`, and `encode_<type>/2`. Decode returns `{:ok, value, table}`. Encode takes that table. `--backend js` and `--backend go` write the same pair in their own shape (Go: `Decode<T>` and `Encode<T>`). `--backend python` writes `decode_<type>` and `encode_<type>`, and a `.pyi` stub. Evidence is `None`. `map_of` is a dict. `interned string`, `timestamp`, `timestamp minutes`, and `integer string` use the same codecs, and the stub types them. See [Host representations](https://muro-lang.dev/docs/repr) and [Python](https://muro-lang.dev/docs/python).

For committed modules, a manifest names each book and target, and `muro gen` writes them. See the gen skill and [Committed modules](https://muro-lang.dev/docs/gen).
<!-- muro-skill:emit:end -->

## Agent skill: contracts, packages, and params

<!-- muro-skill:contracts:begin -->
# Contracts, packages, representations, and params

Docs: [State machines](https://muro-lang.dev/docs/fsm#an-external-contract), [Packages](https://muro-lang.dev/docs/packages), [Host representations](https://muro-lang.dev/docs/repr), [Params](https://muro-lang.dev/docs/language#params), [Sessions](https://muro-lang.dev/docs/sessions).

## External contracts

A keyed family that checks is a child state machine with `new/0`, `arrive/4`, `resolved/2`, `withdraw/2`, `skip/3`, `drop_key/2`, `skip_below/2`, `finish`, and `check_trace/1`. A rule is `never held`, `held while earlier unresolved`, `held while any unresolved`, `held while <kind> unresolved`, or `held until <kind> resolved`. A finished constructor rule on a family marked `may revert` may end `, never reverted`, and `revert` of a resolved row of that kind is `{:error, {:one_way, id}}`. A step that is not a constructor is `<name> once, held until <kind> resolved for every key`, and that family has `close_keys/1`. `<name> once` with no hold is open from the start and needs no `close_keys/1`. `doc "…"` after a constructor's type, or after `once` and before the comma, is one line with no interpolation and is erased from this machine. LF, CR, U+0085, U+2028, and U+2029 are refused raw and as any `\u{…}` spelling. `opened <step>` and `resolved <step>` name it. `member k` is membership. `some_resolved k kind` is one resolved instance of that kind. `waiting_on/2` names what still blocks a held id. `snapshot/1` lists every retained row in creation order. A family may be marked `may redeliver`, `may revert`, or both. With `may revert` the child also has `revert/2`.

External contracts are declared in the book:

- `contract name : idempotent init`
- `contract name : in order`
- `contract name : dense`

A formula that says `relies idempotent init`, `relies in order`, or `relies dense`, and holds, prints `<name>: depends on contract …` on a successful check. `may redeliver` and `may revert` are not that line. `skip` after an entry is part of the same contract story. See [State machines](https://muro-lang.dev/docs/fsm#an-external-contract).

The bundled example `.agents/skills/muro-book/examples/meet.muro` is the nearest session book.

## Packages

Import a book from a git or Hex package at the version `muro.lock` records.

```
muro deps.get
mix muro.deps.get
```

`muro deps.get` fetches `muro_deps/` and writes `muro.lock`. `muro check` on a book that imports packages prints one `conforms to <name> <version> (sha256 <hash>)` line per package.

## Host representations

A `repr` states the host shape of a data type. It is a host-side declaration checked by `Muro.Repr`, not a kernel term. Emit writes strict `decode_<type>/1`, `decode_<type>/2`, and `encode_<type>/2`. Decode returns `{:ok, value, table}`. Encode takes that table. See [Host representations](https://muro-lang.dev/docs/repr).

## Params

Write a library for many environments with `param` entries, and check it through a file that supplies them with `def` or `data` of the same names and tags. `muro check` on the library itself names the params it is missing. A file of unsupplied `param`s is accepted only by the `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test` backends. See [Params](https://muro-lang.dev/docs/language#params).
<!-- muro-skill:contracts:end -->
