---
title: Traces
slug: trace
order: 36
summary: muro trace checks recorded NDJSON traces and live message streams with protocol derivatives, supports saving and resuming state, and generates valid traces.
---

# Traces

`muro trace` checks messages against a session or a choreography, either from a recorded NDJSON file or live from standard input as messages arrive. It can also save and resume checker state between invocations and generate valid traces with `--generate`.

```
muro trace SPEC.muro TRACE.ndjson [--protocol NAME] [--save-state FILE] [--load-state FILE]
muro trace SPEC.muro --live [--protocol NAME] [--save-state FILE] [--load-state FILE]
muro trace --generate SPEC.muro [--protocol NAME] [--limit N] [--max-steps N]
mix muro.trace SPEC.muro TRACE.ndjson
mix muro.trace SPEC.muro --live
mix muro.trace --generate SPEC.muro
```

For sessions, `muro trace` decides conformance through protocol derivatives in `Muro.Deriv`, using the same three-way dispatch as `prefix` evidence in `lib/muro/prefix.ex`:

- Finite protocols (`end`, `send`, `recv`, `dsend`, `drecv`, `esend`, `erecv`, `isend`, `irecv`, `choose`, `branch`, and `case`) step with `Muro.Deriv.delta/3`.
- Closed guarded recursive protocols over `end`, `send`, `recv`, `choose`, `branch`, `rec`, and `svar` compile to a finite slot table (`Muro.Deriv.elab_c/2` and `Muro.Deriv.load/1`) and step with `Muro.Deriv.delta_rec/4`.
- Surface extensions outside those two Agda fragments (named continuations, parameterised session jumps, and guarded `rec` combined with dependent, evidence, indexed, or `case` heads) step with `Muro.Deriv.expose_ext/6` and `Muro.Deriv.delta_ext/4` using lexical mu-frame restoration.

Three cases sit explicitly outside `Muro.Deriv`:

- Affine abandonment (`"action": "stop"` on an affine session).
- Omitted optional NDJSON payloads on non-evidence, non-selecting actions (for non-dependent payloads a valid witness value is passed to `Muro.Deriv`; for an omitted dependent `Nat`, the binder stays uninstantiated so any later evidence bound or vector length naming it is refused by `Muro.Deriv`).
- Choreographies, which keep `Muro.Choreo.advance/2` in the written order.

A derivative refusal never falls back to another path.

What is formally proved in Agda (`--safe --without-K`, plus `--guardedness` for the recursive modules `Muro.DerivRec` and `Muro.DerivAdeq`): `Muro.Prefix` and `Muro.Deriv` formally prove Brzozowski derivative soundness, completeness, duality, and position closure for all 12 finite `Proto` constructors; `Muro.DerivRec` and `Muro.DerivAdeq` formally prove finite-table derivatives and coinductive adequacy for guarded `rec` over `end`, `send`, `recv`, `choose`, and `branch`. `lib/muro/deriv.ex` is an Elixir mirror cross-checked against compiled Agda in CI (`make agda-agree` / `mix muro.agree --deriv`), not formally proved equivalent or extracted from Agda. Guarded `rec` combined with dependent, evidence, indexed, or `case` heads in `agda/Muro/DerivRec.agda`, named continuations, NDJSON parsing, affine `stop`, omitted payloads, and saved-state serialization remain outside the Agda theorems. See [Sessions](sessions.md#a-legal-prefix) and [How we know the checker is right](proofs.md).

## Worked example: a dependent window step by step

If protocol derivatives feel abstract at first, think of a derivative as one simple operation: take the protocol you must still follow, feed it the message that just happened, and compute the smaller protocol that remains. When a message carries a number that later steps depend on, taking the derivative plugs that concrete number straight into the remaining protocol.

### The protocol in examples/window-trace.muro

`examples/window-trace.muro` declares one affine session named `window`:

```muro
session window :=
  recv (w : Nat)
    (send (d1 : Nat) {d1 ≤ w}
      (send (d2 : Nat) {d2 ≤ w}
        (recv Bit end)))
```

Check the book first:

```
mix muro.check examples/window-trace.muro
```

Read `window` from top to bottom:

1. Receive a window size `w : Nat`.
2. Send a first chunk `d1 : Nat` with evidence that `d1 ≤ w`.
3. Send a second chunk `d2 : Nat` with evidence that `d2 ≤ w`.
4. Receive a final acknowledgement `Bit` and reach `end`.

Before any message arrives, `w` is only a variable name, so no numeric cap exists yet.

### How each legal message changes the remaining protocol

Run `window` in live mode and send four legal messages:

```sh
printf '%s\n' \
  '{"action":"recv","role":"window","payload":8}' \
  '{"action":"send","role":"window","payload":5}' \
  '{"action":"send","role":"window","payload":8}' \
  '{"action":"recv","role":"window","payload":0}' \
| mix muro.trace examples/window-trace.muro --live --complete
```

Each line is checked immediately and prints the remaining protocol returned by `Muro.Deriv.delta/3`:

```
line 1: ok | remaining: send (d1 : Nat) {d1 ≤ 8} (send (d2 : Nat) {d2 ≤ 8} (recv Bit end)) | expected: send (d1 : Nat) {d1 ≤ 8}, stop
line 2: ok | remaining: send (d2 : Nat) {d2 ≤ 8} (recv Bit end) | expected: send (d2 : Nat) {d2 ≤ 8}, stop
line 3: ok | remaining: recv Bit end | expected: recv Bit, stop
line 4: ok | remaining: end | done
protocol: window (session)
events: 4
instances: 1
actions: 4/4
branches: 0/0
finished: 1/1
```

Watch what happened at each step:

| Step | Message | Remaining protocol after the derivative |
| --- | --- | --- |
| Start | (none) | `recv (w : Nat) (send (d1 : Nat) {d1 ≤ w} (send (d2 : Nat) {d2 ≤ w} (recv Bit end)))` |
| 1 | `recv 8` | `send (d1 : Nat) {d1 ≤ 8} (send (d2 : Nat) {d2 ≤ 8} (recv Bit end))` |
| 2 | `send 5` | `send (d2 : Nat) {d2 ≤ 8} (recv Bit end)` |
| 3 | `send 8` | `recv Bit end` |
| 4 | `recv 0` | `end` |

Notice step 1: receiving `8` did not store `w` in a side table and leave `{d1 ≤ w}` untouched. The derivative literally substituted `8` for `w`, turning both `{d1 ≤ w}` and `{d2 ≤ w}` into `{d1 ≤ 8}` and `{d2 ≤ 8}`. Every later step only has to inspect the remaining protocol.

### What happens when a message is refused

Now try sending `9` when the remaining protocol requires `{d2 ≤ 8}`, then send the legal `8` and the final bit `0`:

```sh
printf '%s\n' \
  '{"action":"recv","role":"window","payload":8}' \
  '{"action":"send","role":"window","payload":5}' \
  '{"action":"send","role":"window","payload":9}' \
  '{"action":"send","role":"window","payload":8}' \
  '{"action":"recv","role":"window","payload":0}' \
| mix muro.trace examples/window-trace.muro --live
```

Output (accepted lines and summary on stdout, refusal on stderr):

```
line 1: ok | remaining: send (d1 : Nat) {d1 ≤ 8} (send (d2 : Nat) {d2 ≤ 8} (recv Bit end)) | expected: send (d1 : Nat) {d1 ≤ 8}, stop
line 2: ok | remaining: send (d2 : Nat) {d2 ≤ 8} (recv Bit end) | expected: send (d2 : Nat) {d2 ≤ 8}, stop
line 3: refused: payload 9 is above the bound 8 | remaining: send (d2 : Nat) {d2 ≤ 8} (recv Bit end) | expected: send (d2 : Nat) {d2 ≤ 8}, stop
line 4: ok | remaining: recv Bit end | expected: recv Bit, stop
line 5: ok | remaining: end | done
protocol: window (session)
events: 4
instances: 1
actions: 4/4
branches: 0/0
finished: 1/1
```

Two rules govern a refusal:

- The checker state does not change when a message is refused. After line 3 is refused, the remaining protocol is still `send (d2 : Nat) {d2 ≤ 8} (recv Bit end)`, so line 4 (`send 8`) succeeds cleanly.
- Because a refusal happened during the stream, `muro trace --live` exits with status `1` at end of input, and `events: 4` counts only accepted events.

### Saving and resuming state between runs

You can stop mid-protocol, write the checker state to a JSON file with `--save-state`, and continue later in a new process with `--load-state`:

```sh
printf '%s\n' \
  '{"action":"recv","role":"window","payload":8}' \
  '{"action":"send","role":"window","payload":5}' \
| mix muro.trace examples/window-trace.muro --live --save-state window.state.json
```

The saved file uses the versioned JSON schema `muro.trace.state/v1`:

```json
{
  "schema": "muro.trace.state/v1",
  "protocol": "window",
  "kind": "session",
  "protocol_sha256": "9c9edf1fd885098b6c1f4fcaeb398c0e73d3b0832bf66a222b78019c5b761715",
  "line": 2,
  "instances": [
    {
      "id": "",
      "events": [
        {"line": 1, "event": {"action": "recv", "payload": 8, "role": "window"}},
        {"line": 2, "event": {"action": "send", "payload": 5, "role": "window"}}
      ],
      "remaining": "send (d2 : Nat) {d2 ≤ 8} (recv Bit end)",
      "expected": ["send (d2 : Nat) {d2 ≤ 8}", "stop"],
      "done": false,
      "stopped": false
    }
  ]
}
```

Now resume from `window.state.json` and finish the remaining two messages with `--complete`:

```sh
printf '%s\n' \
  '{"action":"send","role":"window","payload":8}' \
  '{"action":"recv","role":"window","payload":0}' \
| mix muro.trace examples/window-trace.muro --live --load-state window.state.json --complete
```

Output:

```
line 3: ok | remaining: recv Bit end | expected: recv Bit, stop
line 4: ok | remaining: end | done
protocol: window (session)
events: 4
instances: 1
actions: 4/4
branches: 0/0
finished: 1/1
```

Notice that line numbering continues at `line 3`, total `events` is `4`, `actions` is `4/4`, and `finished` is `1/1`, identical to checking all four lines in one run. If someone edits `remaining` in `window.state.json`, adds an illegal event, or loads `window.state.json` against a different `.muro` protocol, restore refuses the file before reading any new input.

### Stepping the same protocol from Elixir

In Elixir, `Muro.Trace` exposes the same incremental checker without generating code:

```elixir
{:ok, s0} = Muro.Trace.start("examples/window-trace.muro")
{:ok, ["recv (w : Nat)", "stop"]} = Muro.Trace.expected(s0)

{:ok, s1, info1} =
  Muro.Trace.step(s0, %{"action" => "recv", "role" => "window", "payload" => 8})
# info1.remaining == "send (d1 : Nat) {d1 ≤ 8} (send (d2 : Nat) {d2 ≤ 8} (recv Bit end))"

{:ok, s2, info2} =
  Muro.Trace.step(s1, %{"action" => "send", "role" => "window", "payload" => 5})
# info2.remaining == "send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"

{:error, refusal} =
  Muro.Trace.step(s2, %{"action" => "send", "role" => "window", "payload" => 9})
# refusal.reason == "payload 9 is above the bound 8"
# s2 is unchanged: Muro.Trace.remaining(s2) is still "send (d2 : Nat) {d2 ≤ 8} (recv Bit end)"

{:ok, saved} = Muro.Trace.save(s2)
{:ok, s2_resumed} = Muro.Trace.restore("examples/window-trace.muro", saved)

{:ok, s3, _} =
  Muro.Trace.step(s2_resumed, %{"action" => "send", "role" => "window", "payload" => 8})

{:ok, s4, info4} =
  Muro.Trace.step(s3, %{"action" => "recv", "role" => "window", "payload" => 0})
# info4.remaining == "end", info4.done == true
```

## Protocol selection and options

`TRACE.ndjson` may be `-`, which reads standard input in batch mode. `--protocol NAME` selects the declaration. A book with one session or one choreography uses that declaration. A book with more than one requires the flag, and the error lists each candidate as `name (session)` or `name (choreography)`. An unknown name lists those candidates. A family name is `NAME is a family`, then the same list. A book with neither a session nor a choreography is `no session or choreography`. `session NAME takes parameters` names a session that still has parameters. `session NAME: a case on a run is not a trace event` names a `case` whose scrutinee is a run.

`--fuel N` is the checker's fuel for the book. The default is 2000. `out of fuel` is not acceptance.

Exit 0 means every event conformed, and every coverage or `--complete` check passed. `--generate` exits 0 when it wrote the traces. Any other outcome exits 1.

## Live checking from standard input

`muro trace SPEC.muro --live` reads NDJSON lines from standard input as they arrive and writes the decision for each message immediately, flushing output before waiting for the next line. Passing `-` after `SPEC.muro` is accepted; passing a trace file path with `--live` is an error.

- **Blank lines and comments.** Blank lines and `#` comment lines advance the line counter and print nothing.
- **Accepted events.** In plain text mode, each accepted event writes `line N [ID]: ok | remaining: ... | expected: ...` (or `| done` at `end`, omitting `[ID]` when `id` is empty) to standard output.
- **Refusals.** In plain text mode, a protocol refusal writes `line N [ID]: refused: ... | remaining: ... | expected: ...` to standard error, leaves every instance's state unchanged, records that an error occurred, and continues reading.
- **Malformed input.** A line with malformed JSON, a non-object JSON value, or a non-string `id` writes `line N: REASON` to standard error, leaves state unchanged, records an error, and continues reading.
- **Multiple instance ids.** Events with different `"id"` values interleave freely; each instance keeps its own remaining protocol, history, and line prefix.
- **End of input and `--complete`.** When standard input closes, `--save-state` (if set) writes the valid state, then the command prints the summary block (`events`, `instances`, `actions`, `branches`, `finished`) on standard output and any `--complete`, `--require-all-actions`, or `--require-all-branches` misses on standard error. Exit status is `0` only if no refusal, malformed line, incomplete instance, or coverage miss occurred; otherwise it exits `1`.
- **JSON output (`--live --json`).** Every line written during `--live --json` goes to standard output as NDJSON, leaving standard error empty for stepped output:
  - Accepted event: `{"type":"step","ok":true,"line":N,"id":...,"engine":...,"remaining":...,"expected":[...],"done":bool,"stopped":bool}`
  - Refused event: `{"type":"step","ok":false,"line":N,"id":...,"reason":...,"observed":...,"remaining":...,"expected":[...],"prefix":[...]}`
  - Malformed line: `{"type":"error","ok":false,"line":N,"reason":...}`
  - End of input: `{"type":"summary","ok":bool,"protocol":...,"kind":...,"events":...,"instances":...,"actions":...,"branches":...,"finished":...}` (plus `incomplete`, `actions_not_covered`, or `branches_not_covered` when applicable).

## Saving and restoring state

`--save-state FILE` and `--load-state FILE` work in both batch mode and `--live` mode (and do not apply to `--generate`).

Saved state uses the plain JSON schema `"muro.trace.state/v1"` (`Muro.Trace.state_schema/0`). It never uses Erlang term deserialization (`binary_to_term`) or dynamic atom creation on untrusted input. Each saved file records:

- `"schema"`: `"muro.trace.state/v1"`
- `"protocol"` and `"kind"`: protocol name and `"session"` or `"choreography"`
- `"protocol_sha256"`: SHA-256 fingerprint of the canonical elaborated protocol, multiplicity, payload declarations, reachable jump targets, or choreography roles and body
- `"line"`: last consumed line number
- `"instances"`: ordered list of active instances, each carrying its `"id"`, accepted `"events"` (`line` and `event`), and cross-checked `"remaining"`, `"expected"`, `"done"`, and `"stopped"` fields

On restore, `Muro.Trace.restore/3` validates the JSON structure, schema, protocol name, kind, and `protocol_sha256`, replays every recorded event through the same `Muro.Deriv` (or `Muro.Choreo.advance/2`) stepper, and checks that the replayed `remaining`, `expected`, `done`, and `stopped` fields match the saved snapshot. Malformed JSON, tampered snapshots, illegal events, duplicate instance ids, and state saved for a different protocol are all refused.

Splitting any conforming trace at any line, saving state, restoring it, and checking the remaining lines yields the same remaining protocol, line numbers, coverage counts, and final verdict as checking the whole trace at once.

### How this relates to emitted steppers and migration checkpoints

Muro already provides two other protocol-stepping surfaces:

- **Emitted session steppers (`mix muro.emit`, [State machines](fsm.md)).** Emit compiles one Elixir module per book with `init`, `send`/`recv`/`step`, `expected`, `done?`, and `check_trace` over host Elixir wire terms. Emitted steppers require code generation and check one single instance at a time in Elixir.
- **Cross-engine checkpoints (`Muro.IR.Session.Migrate`, `muro.session.checkpoint/v1`).** `checkpoint/3` and `resume/3` migrate one single session instance across `:elixir`, `Muro.IR.Session.Machine`, and `:micro` using compiled `Machine` integer state ids and raw Elixir wire values in `env`.

`Muro.Trace` complements both without code generation: it checks NDJSON traces and live streams directly from a `.muro` file using `Muro.Deriv`, tracks multiple interleaved instance ids, computes static action and branch coverage, supports affine `stop` and choreographies, and saves state in pure JSON (`muro.trace.state/v1`) rather than raw Elixir terms or `Machine` state indices.

## Incremental Elixir API

`Muro.Trace` exposes the incremental checker used by batch checking, live checking, and trace generation:

- `Muro.Trace.start(spec_path, opts \\ [])` returns `{:ok, state}` or `{:error, message}`.
- `Muro.Trace.step(state, event_map, opts \\ [])` feeds one decoded event map and returns `{:ok, next_state, info}` or `{:error, refusal}`. `state` is unchanged on refusal.
- `Muro.Trace.step_line(state, raw_line)` parses and steps one raw NDJSON line, returning `{:skip, next_state}`, `{:ok, next_state, info}`, or `{:error, detail, next_state}` (leaving all instance states unchanged on error).
- `Muro.Trace.expected(state, id \\ "")` returns `{:ok, expected_lines}` or `{:error, message}`.
- `Muro.Trace.remaining(state, id \\ "")` returns `{:ok, %{id, engine, text, residual, expected, done, stopped}}` or `{:error, message}`.
- `Muro.Trace.done?(state, id \\ "")` returns `true` when instance `id` is at `end` without stopping.
- `Muro.Trace.report(state, opts \\ [])` builds the standard summary, coverage, and `--complete` report.
- `Muro.Trace.save(state)` and `Muro.Trace.save_file(state, path)` serialize state as `muro.trace.state/v1` JSON.
- `Muro.Trace.restore(spec_or_state, saved, opts \\ [])` and `Muro.Trace.restore_file(spec_or_state, path, opts \\ [])` validate and replay saved state.
- `Muro.Trace.live(spec_path, opts \\ [])` runs the live streaming loop (accepting `:input`, `:output`, and `:err_output` devices or functions in addition to CLI flags).

## Events

The file or stream is NDJSON: one JSON object per line. A blank line is skipped. A line whose first non-space character is `#` is a comment. In batch mode, a line that is not JSON is `line N: malformed JSON`, a JSON value that is not an object is `line N: expected an object`, and a non-string `id` is `line N: id must be a string`; these are reported before any step and print no summary. In `--live` mode, those errors are reported immediately for that line, leave state unchanged, and cause exit status `1` at EOF. `N` is the 1-based line number, counting skipped lines (continuing from `saved.line + 1` when resumed with `--load-state`).

`id` is a string. An omitted `id` is the empty string. Each `id` is one instance. Events of different ids may interleave. A file with no events (and no loaded state) is one instance of the empty id.

A session event has `role` and `action`. `role` is the session name. Any other role is `wrong role ROLE`. `action` is `send`, `recv`, `choose`, `branch`, or `stop`. Any other action is `unknown action ACTION`. `label` is the arm: a string, or a non-negative integer read as its decimal spelling. `payload` is optional on non-evidence, non-selecting actions.

`choose` and `branch` take label `0` or `1`, in the order the arms are written. The first arm is `0`. If `payload` is also supplied on `choose` or `branch`, it must be `0` or `1` and agree with `label`. A bit `on` step requires `label` or `payload` to pick an arm. The label is `0` or `1`, and the payload is `0` or `1`, on the `send` or `recv`. A `case` takes the arm label as written, on the `send` or `recv` whose continuation is that `case` (`b0` or `b1` on `Bit`, canonical decimal numerals such as `0`, `1`, `2` on a bounded `Nat`, and constructor names on declared data; non-canonical spellings such as `01` or `+1` are refused). A numeric arm may omit `label` when `payload` is that integer, and a `Bit` or declared-data `case` arm may omit `label` when `payload` is a valid concrete value for that type (`0`/`1` for `Bit`, or the constructor value for declared data). When an evidence bound is followed by a `case`, the payload or the canonical `case` arm label selects the branch. Whenever both `label` and `payload` are present on `choose`, `branch`, a bit `on`, or a `case`, a `label` and a `payload` that name different arms are `label and payload disagree`, and a malformed `payload` is refused rather than ignored.

`payload` for `Nat` is a non-negative integer, and it may be omitted. An omitted `Nat` payload leaves a dependent binder uninstantiated. A `Nat` binder that a later evidence bound or vector length names must include its payload, or that later step is refused (`payload for w required by evidence bound` or `payload for n required by vector length`), including when the vector is omitted or nested inside a pair, record, outer vector, or data constructor. An evidence bound `{d ≤ w}` resolves `w` against the outer enclosing binder (agreeing with `Muro.Prefix.subProto` and `Muro.Deriv.delta/3`), while an inner dependent `recv (w : Nat)` shadows an outer `w`. An evidence bound whose bound is a concrete number requires the integer payload, and an integer above `w` is `payload N is above the bound W`. A value that is not a non-negative integer is `payload must be a nat`. A plain `Bit` payload, on a step that does not branch on `on`, is `0` or `1` and may be omitted. `Unit` is `null` or omitted, and any other value is `payload must be null`. When `payload` is supplied for a vector, pair, record, or declared data type, it is decoded and checked through `Muro.Deriv` (`Vec` as a JSON array of the expected length, pairs as 2-element arrays, records as JSON objects matching field names, nullary constructors as strings, and constructors with fields as `["ctor", ...]` or `{"ctor": "name", "args": [...]}` with no extra keys).

`stop` abandons an affine protocol that has not reached end. It is `linear channel abandoned` on a linear protocol. A protocol at end, and a protocol that has already stopped, accepts no further event. The expected line is `end`.

A choreography message has `from`, `to`, and `action`. `action` is the label written on the arrow. `role` may stand in for `from`. When both are present they must be equal, or the line is `from and role disagree`. A choice is `action` `choose`, `role` the chooser, and `label` the branch label as written. `label` is a string, or a non-negative integer read as its decimal spelling, the same way a session label is read. A role that is not in the choreography is `unknown role ROLE`. A payload on a choreography event is not stepped.

A missing required field is `missing FIELD`. A field that is present and not a string is `FIELD must be a string`. `label` may also be a non-negative integer, as above.

## Checking

Each accepted event is one step of the protocol that instance is in. In batch mode, the checker stops at the first violation. The prefix of a violation is the events of that same id, in file order, from the first through and including the violating event. Each of those events is printed with its line number. That prefix is the shortest prefix of the instance that is not a legal prefix.

A conforming prefix exits 0. `--complete` also requires every instance to be at end. An instance that is not at end is `incomplete: instance "ID"`, then the transitions that are legal there, then the prefix of the events already seen. No line number is invented. An affine `stop` is not end, so `--complete` still reports it. The expected line there is `end`.

On a violation the first line is `line N: REASON` when the step names a reason, and `line N: observed OBJECT` when the event is simply not the next transition. The next lines are `observed:`, `expected:`, and `prefix:`. `expected` lists the legal transitions, one per line. A session transition is one step of the remaining protocol (so after receiving `w = 8`, an evidence step shows `send (d : Nat) {d ≤ 8}`). An affine protocol that is still open lists `stop` last. A choreography message is `FROM -> TO : LABEL`. A choreography choice is `ROLE chooses LABEL`, one line per branch, in written order. At end, and after `stop`, the only line is `end`.

The summary is printed for every trace that was stepped, including a refusal:

```
protocol: NAME (session)
events: 2
instances: 1
actions: 2/2
branches: 0/0
finished: 1/1
```

`kind` is `session` or `choreography`. `events` counts accepted events and does not count any violating event. `finished` counts instances at end. The summary is on standard output. A refusal is on standard error, and the command exits 1. A failure reported before any step is the message on standard error and no summary.

In batch mode, `--json` prints one JSON object on standard output and leaves standard error empty. `ok` is true or false. The object also carries `protocol`, `kind`, `events`, `instances`, `actions` (`covered`, `total`), `branches` (`covered`, `total`), and `finished` (`done`, `total`). A violation adds `line`, `observed`, `expected`, `prefix` (each entry is `line` and `event`), and `reason` when the step named one. `--complete` adds `incomplete` when an instance is not at end. This flag does not apply to `--generate`.

## Coverage

`--require-all-actions` exits 1 when a static action was not observed. `--require-all-branches` exits 1 when a static branch was not observed. Coverage is the positions written in the protocol. A `rec` is counted once. An `svar` and a guarded session call are back edges and add no action.

An action is a `send` or a `recv`, including a dependent payload, an evidence bound, and a bit `on`, and a choreography message `FROM -> TO : LABEL`. A bit `on` is one action. A `case` on the value just exchanged is one action. `choose`, `branch`, and a choreography `chooses` are not actions.

A branch is one arm, in written order: `choose 0` and `choose 1`, `branch 0` and `branch 1`, the two arms of a bit `on`, each arm of a `case`, and each `ROLE chooses LABEL`. The same text at two positions is two entries, and an uncovered entry is listed in source order.

A refusal is not also a coverage failure. In batch mode, the flags apply only to a trace that conforms. With no violation, an unfinished instance is printed first and the missing actions or branches after it. The lines are `actions not covered:` and `branches not covered:`. `--json` adds `actions_not_covered` or `branches_not_covered` only for a flag that was set and a list that is not empty. Neither flag applies to `--generate`.

## Generation

`muro trace --generate SPEC.muro` writes NDJSON by exploring legal moves through the same incremental `Muro.Deriv` (or `Muro.Choreo.advance/2`) stepper. The same book and the same bounds write the same text. The search walks the legal transitions in written order. A path stops when the protocol is at end, when the next step would repeat a static position that path has already taken, or when the path has used its event budget. A loop therefore contributes one pass.

`--limit N` is the maximum number of traces. The default is 16. `--max-steps N` is the maximum number of events in one trace. The default is 32. Both are positive integers. Neither flag applies to a check. `--live`, `--load-state`, `--save-state`, `--json`, `--complete`, `--require-all-actions`, and `--require-all-branches` do not apply to `--generate`.

Each trace is one instance. The first has id `1`, the second id `2`, and so on. A comment `# trace N` precedes the events. A blank line separates traces. `stop` is not generated. A `Nat` payload is `0`, and a numeric `case` arm uses that arm's integer. A `Bit` writes the label and the same payload. `Unit` omits `payload`. A choreography message writes `payload` `0` for `Nat` or `Bit` and omits it otherwise. A protocol that is already at end writes one comment and no event.

A generated file is a trace. Checked with `--require-all-branches`, the traces together cover every static branch when `--limit` and `--max-steps` are large enough for that protocol.
