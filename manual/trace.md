---
title: Traces
slug: trace
order: 36
summary: muro trace checks a recorded NDJSON trace against one session or one choreography, and muro trace --generate writes valid traces.
---

# Traces

`muro trace` steps one session or one choreography against a recorded trace. `muro trace --generate` writes traces that the same checker accepts. A session steps the elaborated protocol. A choreography steps `Muro.Choreo.advance/2` in the written order. The summary is events, instances, actions, branches, and how many instances reached end.

```
muro trace SPEC.muro TRACE.ndjson [--protocol NAME]
muro trace --generate SPEC.muro [--protocol NAME] [--limit N] [--max-steps N]
mix muro.trace SPEC.muro TRACE.ndjson
mix muro.trace --generate SPEC.muro
```

`TRACE.ndjson` may be `-`, which reads standard input. `--protocol NAME` selects the declaration. A book with one session or one choreography uses that declaration. A book with more than one requires the flag, and the error lists each candidate as `name (session)` or `name (choreography)`. An unknown name lists those candidates. A family name is `NAME is a family`, then the same list. A book with neither a session nor a choreography is `no session or choreography`. `session NAME takes parameters` names a session that still has parameters. `session NAME: a case on a run is not a trace event` names a `case` whose scrutinee is a run.

`--fuel N` is the checker's fuel for the book. The default is 2000. `out of fuel` is not acceptance.

Exit 0 means the trace conforms, and every coverage flag that was set is satisfied. `--generate` exits 0 when it wrote the traces. Any other outcome exits 1.

## Events

The file is NDJSON: one JSON object per line. A blank line is skipped. A line whose first non-space character is `#` is a comment. A line that is not JSON is `line N: malformed JSON`. A JSON value that is not an object is `line N: expected an object`. `N` is the 1-based line in the file, counting skipped lines. These failures are reported before any step, and they print no summary.

`id` is a string. An omitted `id` is the empty string. A non-string `id` is `line N: id must be a string`, also before any step. Each `id` is one instance. Events of different ids may interleave. A file with no events is one instance of the empty id.

A session event has `role` and `action`. `role` is the session name. Any other role is `wrong role ROLE`. `action` is `send`, `recv`, `choose`, `branch`, or `stop`. Any other action is `unknown action ACTION`. `label` is the arm: a string, or a non-negative integer read as its decimal spelling. `payload` is optional.

`choose` and `branch` take label `0` or `1`, in the order the arms are written. The first arm is `0`. A bit `on` step requires `label` or `payload` to pick an arm. The label is `0` or `1`, and the payload is `0` or `1`, on the `send` or `recv`. A `case` takes the arm label as written, on the `send` or `recv` whose continuation is that `case`. A numeric arm may omit `label` when `payload` is that integer. When an evidence bound is followed by a `case`, the payload or the `case` arm label selects the branch. On a bit `on` and on a numeric `case` arm, a `label` and a `payload` that name different arms are `label and payload disagree`.

`payload` for `Nat` is a non-negative integer, and it may be omitted. An omitted `Nat` payload leaves the binder unknown. A `Nat` binder that a later evidence bound names must include its payload, and a trace that omits it is refused. The error names that binder: `payload for w required by evidence bound`. The bound uses the innermost binding of the name. A payload on that step, when present, is still a non-negative integer. An evidence bound `{d ≤ w}` whose bound is a number requires the integer, and an integer above `w` is `payload N is above the bound W`. A value that is not a non-negative integer is `payload must be a nat`. A plain `Bit` payload, on a step that does not branch on `on`, is `0` or `1` and may be omitted. `Unit` is `null` or omitted, and any other value is `payload must be null`. A payload of another type is recorded and is not checked beyond the arm it selects.

`stop` abandons an affine protocol that has not reached end. It is `linear channel abandoned` on a linear protocol. A protocol at end, and a protocol that has already stopped, accepts no further event. The expected line is `end`.

A choreography message has `from`, `to`, and `action`. `action` is the label written on the arrow. `role` may stand in for `from`. When both are present they must be equal, or the line is `from and role disagree`. A choice is `action` `choose`, `role` the chooser, and `label` the branch label as written. `label` is a string, or a non-negative integer read as its decimal spelling, the same way a session label is read. A role that is not in the choreography is `unknown role ROLE`. A payload on a choreography event is not stepped.

A missing required field is `missing FIELD`. A field that is present and not a string is `FIELD must be a string`. `label` may also be a non-negative integer, as above.

## Checking

Each accepted event is one step of the protocol that instance is in. The prefix of a violation is the events of that same id, in file order, from the first through and including the violating event. Each of those events is printed with its line number. That prefix is the shortest prefix of the instance that is not a legal prefix.

A conforming prefix exits 0. `--complete` also requires every instance to be at end. An instance that is not at end is `incomplete: instance "ID"`, then the transitions that are legal there, then the prefix of the events already seen. No line number is invented. An affine `stop` is not end, so `--complete` still reports it. The expected line there is `end`.

On a violation the first line is `line N: REASON` when the step names a reason, and `line N: observed OBJECT` when the event is simply not the next transition. The next lines are `observed:`, `expected:`, and `prefix:`. `expected` lists the legal transitions, one per line. A session transition is one step of the protocol. An affine protocol that is still open lists `stop` last. A choreography message is `FROM -> TO : LABEL`. A choreography choice is `ROLE chooses LABEL`, one line per branch, in written order. At end, and after `stop`, the only line is `end`.

The summary is printed for every trace that was stepped, including a refusal:

```
protocol: NAME (session)
events: 2
instances: 1
actions: 2/2
branches: 0/0
finished: 1/1
```

`kind` is `session` or `choreography`. `events` counts accepted events and does not count the violating event. `finished` counts instances at end. The summary is on standard output. A refusal is on standard error, and the command exits 1. A failure reported before any step is the message on standard error and no summary.

`--json` prints one JSON object on standard output and leaves standard error empty. `ok` is true or false. The object also carries `protocol`, `kind`, `events`, `instances`, `actions` (`covered`, `total`), `branches` (`covered`, `total`), and `finished` (`done`, `total`). A violation adds `line`, `observed`, `expected`, `prefix` (each entry is `line` and `event`), and `reason` when the step named one. `--complete` adds `incomplete` when an instance is not at end. This flag does not apply to `--generate`.

## Coverage

`--require-all-actions` exits 1 when a static action was not observed. `--require-all-branches` exits 1 when a static branch was not observed. Coverage is the positions written in the protocol. A `rec` is counted once. An `svar` and a guarded session call are back edges and add no action.

An action is a `send` or a `recv`, including a dependent payload, an evidence bound, and a bit `on`, and a choreography message `FROM -> TO : LABEL`. A bit `on` is one action. A `case` on the value just exchanged is one action. `choose`, `branch`, and a choreography `chooses` are not actions.

A branch is one arm, in written order: `choose 0` and `choose 1`, `branch 0` and `branch 1`, the two arms of a bit `on`, each arm of a `case`, and each `ROLE chooses LABEL`. The same text at two positions is two entries, and an uncovered entry is listed in source order.

A refusal is not also a coverage failure. The flags apply only to a trace that conforms. With no violation, an unfinished instance is printed first and the missing actions or branches after it. The lines are `actions not covered:` and `branches not covered:`. `--json` adds `actions_not_covered` or `branches_not_covered` only for a flag that was set and a list that is not empty. Neither flag applies to `--generate`.

## Generation

`muro trace --generate SPEC.muro` writes NDJSON. The same book and the same bounds write the same text. The search walks the legal transitions in written order. A path stops when the protocol is at end, when the next step would repeat a static position that path has already taken, or when the path has used its event budget. A loop therefore contributes one pass.

`--limit N` is the maximum number of traces. The default is 16. `--max-steps N` is the maximum number of events in one trace. The default is 32. Both are positive integers. Neither flag applies to a check. `--json`, `--complete`, `--require-all-actions`, and `--require-all-branches` do not apply to `--generate`.

Each trace is one instance. The first has id `1`, the second id `2`, and so on. A comment `# trace N` precedes the events. A blank line separates traces. `stop` is not generated. A `Nat` payload is `0`, and a numeric `case` arm uses that arm's integer. A `Bit` writes the label and the same payload. `Unit` omits `payload`. A choreography message writes `payload` `0` for `Nat` or `Bit` and omits it otherwise. A protocol that is already at end writes one comment and no event.

A generated file is a trace. Checked with `--require-all-branches`, the traces together cover every static branch when `--limit` and `--max-steps` are large enough for that protocol.
