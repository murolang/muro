---
title: State machines
slug: fsm
order: 22
summary: Each session endpoint is a pure state machine, a keyed family is one dispatcher, a choreography is one monitor, and a family of a choreography is that monitor per key. The transport stays with the host.
---

# State machines

The default Elixir emit (`mix muro.emit path.muro` / `muro emit path.muro`) writes a book's order checks into the same module as its `run` functions and `repr` codecs: one pure state machine child per session, one dispatcher child per keyed family that checks, one monitor child per choreography that checks, and one per-key dispatcher child per family of a choreography that checks. A host that already has a transport (an RPC, an HTTP exchange, a queue, a websocket, a call between nodes made by other means) steps those child modules around the messages it sends and receives. The module does not start a process, and it does not talk to a peer. See [A keyed family](#a-keyed-family) and [A choreography](#a-choreography).

`--backend fsm` stays for this release as a deprecated alias: it prints a deprecation notice on standard error and prints the legacy standalone `<Stem>Fsm` module (with `muro_fsm_*` parent names) on standard output, and will be removed in the next release.

This is not a replacement for `--backend otp`. The OTP image is a GenServer that owns a mailbox and monitors a marked peer. The state machine is the check that the messages a host already exchanges follow the protocol. Crash-stop progress of a finite meeting is `fail-nostuck` for a buffer and `meet-fail-nostuck` at the rendezvous, each taking `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and acceptance of the erased pair (`kind (check (init k (erase P) (erase Q))) ≡ is-yes` for a buffer, `Sync.decide (erase P) (erase Q) ≡ Sync.yes m` at the rendezvous). `meet-fail-direct` takes `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and `MeetsF none none P Q`, and says every configuration reachable by `_↣_` from `initS mL₀ mR₀ P Q` is `FinalS` or takes a step. `MeetsF` carries each failure arm on the receive, and the continuation is the success continuation. `to-meet` and `from-meet` say `MeetsF σ τ P Q` if and only if `Meetsρ σ τ (erase P) (erase Q)`. `from-decide` reads `Sync.decide (erase P) (erase Q) ≡ Sync.yes m` as `MeetsF`. The buffered theorem stays `fail-nostuck`. `lib/muro/meet.ex` steps the success continuation of a receive and is a mirror, tested, not proved equal to `MeetsF`. `rec` is outside this fragment. A reason payload is outside `ArmsOk`. The state machine still accepts that meeting by the Elixir checker. `always`, `eventually`, `leads_to`, and `role dead` on the crash graph stay Elixir model checking. `down` takes the failure arm. A meeting that does not mark a party emits no `down`. The module still starts no process.

## One end

`meet.muro` declares `session back := dual ping`. `back` sends a nat and then receives one. That is the client's end of an RPC.

```
mix muro.emit examples/meet.muro
```

The module is `Meet` (containing the book's runs and its order checks). The child is `Meet.Back`. One session is one end, so the module is named for the session, not for a client/server pair the book did not declare.

```elixir
state = Meet.Back.init()
# expected: {:send, :nat}
{:ok, state} = Meet.Back.send(state, 1)
# reply = MyTransport.call(peer, 1)
{:ok, state} = Meet.Back.recv(state, 0)
true = Meet.Back.done?(state)
```

That walk prints `done: true`. Calling `recv` before the send is the error:

```elixir
{:error,
 {:unexpected, "examples/meet.muro:6 session back: first send Nat",
  {:send, :nat}, 0}}
```

`send/2` and `recv/2` return `{:ok, state}` or `{:error, {:unexpected, step, expected, value}}`. `value` is the value the host passed, unchanged. A bad value, a value after `end`, and a call in the wrong direction are that error. They do not raise.

`Muro.emit_file(path, module, opts \\ [])` returns `{:ok, source}` or `{:error, message}`. It does not write a file. `mix muro.gen` writes the file with the default `:elixir` manifest entry (`{book, module, target}`).

In the combined Elixir module, the parent module's order-check functions drop the legacy `muro_fsm_` prefix while keeping the same events, results, and refusals: `init/2`, `step/4`, `down/3` (only when a meeting marks a party `may fail`), `done?/2`, `expected/2`, `trace/4`, `g_init/1`, `g_step/3`, `g_done?/2`, `g_expected/2`, `g_trace/3` (when choreographies are present), and `cf_init/1`, `cf_shared/3`, `cf_step/4`, `cf_expected_shared/2`, `cf_expected/3`, `cf_done?/3`, `cf_keys/2`, `cf_trace/3` (when choreography families are present). User `run` definitions keep their names (`Muro.Emit.elixir_names/1`); each active order-check function is claimed in that fixed order against emitted runs, `repr` codecs, and module helpers, taking `_2`, `_3`, … deterministically on a clash (`step` becomes `step_2`, `done?` becomes `done_2?`). Child modules keep their exact API and call the claimed parent function names. Private order-check helpers use the `muro_order_` prefix.

For this release, `--backend fsm`, `Muro.emit_fsm(path, module, opts \\ [])`, and manifest entries with `kind: :fsm` remain as a deprecated alias: `--backend fsm` prints a deprecation notice on standard error and prints the legacy standalone `<Stem>Fsm` module (`MeetFsm`, with `muro_fsm_*` names) on standard output. The alias will be removed in the next release.

## The step

`step` is a binary. It names the book, the line of the `session` declaration, the session, and the action:

```
<file>:<line> session <name>: <ordinal> <action>
```

`<file>` is the book's label: relative to the project root, `/` separators, never an absolute path. A session that comes from an imported file uses that file's label. `<ordinal>` counts actions of the same kind in the written protocol, in source order: `first`, `second`, `third`, then `4th`, `5th`. Both arms of a `choose`, a `branch`, a `case`, and an `on` are counted. `<action>` is the wording of one protocol step (`recv Nat`, `send (n : Nat)`, `case (f n)`, `end`).

A step inside `rec` has the same description on every pass. The description names the source step. After `end` the step is `"<file>:<line> session <name>: end"` and `expected` is `:done`. Sending again on `ping` is:

```elixir
{:error, {:unexpected, "examples/meet.muro:4 session ping: end", :done, 9}}
```

The same book emits the same text on every run, including from two working directories.

## expected

`expected/1` is plain data:

| State | Term |
| --- | --- |
| send a payload | `{:send, type}` |
| receive a payload | `{:recv, type}` |
| this end chooses | `{:send_pick, [:b0, :b1]}` |
| the other end chooses | `{:recv_pick, [:b0, :b1]}` |
| `end` | `:done` |
| a failure arm that wrote `stop` | `:stop` |
| a failure arm the machine cannot resolve | `:stuck` |

`type` is `:nat`, `:bit`, `:unit`, `{:pair, a, b}`, `{:record, [{name, type}]}` with the field name a string, `{:vec, type, length}` with the length already a number, or `{:data, "Name", [type]}`. That term is also the third element of the error. A choice is its own step, `{:pick, :b0}` or `{:pick, :b1}`, passed to `send` by the end that chooses and to `recv` by the end that branches. A state expects a payload or a label, not both. A bit index (`on`) is the bit `:b0` or `:b1`, not a pick.

## check_trace

`check_trace/1` takes a list of `{:send, value}`, `{:recv, value}`, `:down`, and `{:down, reason}` in the order this end performed them. `:down` is a step when the book marks a party. It returns `:ok`, or `{:error, {index, reason}}` for the first bad step. `index` is zero-based. `reason` is the same `{:unexpected, step, expected, value}`. A reason `down/2` rejects names `{:down, type}` as what was expected.

A prefix is a valid trace of the emitted machine. A log may be cut short, and a `rec` protocol never reaches `end`. That test is the machine. The book judgment is `prefix`: a list of directed moves is a legal prefix of the declared session from a position. The page is [Sessions](sessions.md#a-legal-prefix). `check_trace(trace, complete: true)` also requires `done?` and otherwise returns `{:error, {length, {:incomplete, step, expected}}}`.

```elixir
:ok = Meet.Ping.check_trace([{:recv, 0}, {:send, 1}], complete: true)
{:error,
 {1,
  {:incomplete, "examples/meet.muro:4 session ping: first send Nat",
   {:send, :nat}}}} = Meet.Ping.check_trace([{:recv, 0}], complete: true)
```

A session with parameters has `init/n`, one nat per parameter, and `check_trace/2` with `args: [..]`. `check_trace/1` is not defined for it. A missing `args:` raises `ArgumentError`. An argument that is not a nat raises `ArgumentError` from `init/n`.

## down

A receive from a marked party has a failure arm. `down/1` takes an arm that binds no reason. `down/2` takes an arm that binds one, and the reason is the value the host supplies. The machine checks that value the way `recv` checks a payload. The OTP image does not check the `:DOWN` reason. `:kill` arrives there as `:killed`.

```elixir
{:ok, state} = ServerWait.down(state)
true = ServerWait.done?(state)
```

An arm written `done` finishes, and `expected` is `:done`. An arm written `stop` leaves `done?` false and `expected` `:stop`. An arm the machine cannot resolve leaves `done?` false and `expected` `:stuck`. `down` at a send, at `end`, or after `stop` is `{:unexpected, step, expected, value}`. A book that does not mark a party emits no `down`. `value` is `:down` for `down/1` and the reason for `down/2`. When the arm names a reason and the host calls `down/1`, `expected` is `{:down, type}`. When the arm names no reason and the host calls `down/2`, `expected` is `:down`.

`expected/1` stays the protocol step. While the end is still at the receive, that is `{:recv, type}`. `down` is an extra step beside it. A `match` on the bound reason selects the arm inside `down` and binds the constructor's fields, so `down(state, :b0)` can finish and `down(state, :b1)` can stop. The host calls `down` or `recv` again for a later receive inside the arm. A value already passed to `recv` is not dropped. The checker also counts a run that drops a message already queued. This module does not take that run.

## Wire form

A value is accepted only when the whole value is of that step's payload type, in the form the OTP image carries.

| Payload | On the wire |
| --- | --- |
| `Nat` | a non-negative integer |
| `Bit` | `:b0` or `:b1` |
| `Unit` | `:tt` |
| a pair | a two-element tuple |
| a record | a map whose keys are exactly the field names |
| `Vec` | a list of the length the type says |
| a nullary constructor | an atom (`:bytes`, and `true` / `false` for those constructors) |
| a constructor with fields | a tagged tuple (`{:just, 0}`) |

A vector length is the numeral in the type, or the nat received earlier in this protocol. The machine keeps that binding. A `rec` loop rebinds it on each pass. `sized` after `recv` of `2` expects `{:send, {:vec, :nat, 2}}` and accepts `[0, 0]`.

An evidence payload is the nat alone. The evidence is not on the wire. The machine also checks the bound that evidence stands for, a numeral or an earlier nat. `window` after receiving `8` expects `{:send, {:nat_at_most, 8}}`, and `9` is `:unexpected`. This is stricter than the OTP image, which checks only that the value is a nat. A binder erased in any other way is not on the wire.

A bit index selects the first arm on `:b0` and the second on `:b1`. A `case` on the constructor just exchanged takes that constructor's arm, in declaration order. `case (f n)` applies the emitted `run` `f` to the value just exchanged and takes the arm of the result. The run functions live in the parent module. They take the emitter's data, and a nat there is the same non-negative integer as on the wire, at any size. A library run (`plus`, `minus`, `compare`, and the others in [Emit](emit.md#how-values-look)) is one integer operation on it. A recursive run that is not one of those still takes one call per unit of the value it recurses on, so a run that walks a nat of a billion takes a billion steps. A host that passes untrusted input bounds the nat itself before it reaches the machine. The C session image stores that nat as `muro__nat` and does not cap it. The JavaScript session image keeps nats as BigInts and refuses a nat above `100_000` passed to a run. `expected/1` still describes the protocol step.

## repr

When the book has a `repr` for a payload type (#131), that type's host form is the repr. `send` and `recv` call the book's `decode_<type>/1`. That call returns `{:ok, value, table}`. The machine checks `value` against the wire form above and drops the table. A value the codec rejects is `:unexpected`. The third element names the type and its repr, for example `{:recv, {:repr, {:data, "Box", []}, "Box"}}`. The codec's own reason is not part of the error. A type with no `repr` stays on the wire form, and `{:box, 3}` is the value of `box : Nat → Box`.

## State

State is opaque. Store it, thread it, and compare it with `==`. Do not depend on its shape. It is plain data: atoms, integers, binaries, and lists. A value that is not a state of this session is `:unexpected`, with this session's `end` step, and `done?` is false. Nothing raises.

## A keyed family

A family that checks is one child, named for the family. `examples/keyed-slots.muro` is `KeyedSlots.Slots`. The child does not run the meeting. The host calls `resolved` when that instance should stop blocking, including when the instance gives up. Giving up counts as resolved for the rule, and it is not delivered.

```elixir
state = KeyedSlots.Slots.new()
{:open, id, state} = KeyedSlots.Slots.arrive(state, "a", :init, 0)
{:held, sig, state} = KeyedSlots.Slots.arrive(state, "a", :signal, 1)
{:ok, [{sig, "a", :signal}], state} = KeyedSlots.Slots.resolved(state, id)
```

`new/0` returns the empty state.

`arrive/4` takes the state, the key, the constructor, and the creation index. The constructor is the atom of a nullary constructor of the kind (`:init`, `:signal`). The creation index is a non-negative integer. Instances of one key need not arrive in creation order. An earlier index can arrive after a later one has opened. The call returns `{:open, id, state}` or `{:held, id, state}`. `id` starts at 0 and counts arrivals.

A kind written `never held` opens on arrival. A second init of a key opens at once. A kind written `held while earlier unresolved` stays held while any earlier arrived instance of its key is unresolved. An earlier init is one of those, and so is an earlier signal. An instance that has not arrived is not unresolved. A signal with no earlier unresolved instance of its key opens at once. A kind written `held while any unresolved` stays held while any other instance of its key is open. The instance does not hold itself. A held instance is not open, so it does not hold another. An instance that has not arrived does not hold one that has. When several of those instances could open, this child opens the least creation index and leaves the others held. A release that also opens an instance of another kind leaves those rows held. There is no third outcome of `arrive`: the instance is open or held.

A rule may name constructors of the kind. `held while front unresolved` holds the instance while any arrived instance of `front` with the same key is unresolved, open or held. No arrived `front` is not a hold, so the instance opens. A comma lists kinds. `held until front resolved` holds the instance until at least one `front` of the same key has arrived and resolved. No arrived `front` keeps it held. One resolved `front` is enough: a second `front` that is still open or held does not keep the wait. Repeating `held` mixes the two, `held until front resolved, held while front unresolved`, and the same kind may appear in both. The decision is the rows known when the instance opens, and again when a release considers a held row. An instance that has opened stays open when a later `front` arrives. Named rows join the release of `held while earlier unresolved`: every unblocked one opens. A release that also opens an `any` row leaves those `any` rows held.

A rule may name a step that is not a constructor: `publish once, held until drained resolved for every key`. The comma is required. `doc "…"` may follow `once`, before the comma, and the same form may follow a constructor's type. The string is one line: LF, CR, U+0085, U+2028, and U+2029 are refused raw and as any `\u{…}` spelling. It is not interpolated. The machine and the checker line omit it. The family JSON outline and the Mermaid diagram keep it. The `until` names one constructor. The step's name is not a constructor of the kind. `new/0` on that family starts `n` after those steps. Their ids are `0`, `1`, … and the rows stay after they resolve. `close_keys/1` closes the key set. Every family with such a step has it. There is no `contract` for closed keys. A second close returns `{:ok, state}` and the same state. A new key after the close is `{:error, {:closed, key}}`. A key that has already arrived may still arrive. Each held step opens when every member has resolved that step's kind. An empty set opens every held step. The result is `{:ok, released, state}`. A released step is `{id, :once, name}`. Otherwise the result is `{:ok, state}`. An empty closed set opens the step. `mix muro.check` prints `<name>: once, held until <kind> resolved for every key` and `<name>: an empty closed set opens it` whether or not the script closes an empty set. `drop_key` before the step has opened removes the key. Dropping the last member who has not resolved the named kind, and who has no live row, opens the step. `drop_key` after any such step is open or resolved is `{:ok, state}`, including when that key still has a live row. There is no reopen. A family without the step returns `{:error, {:unmarked, :once}}` and does not read the state. With `may revert`, reverting the named kind while the step is open or resolved is `{:error, {:held_by, ids}}`, and the step's id comes first. Reverting it while the step is still held drops the fact. Resolving the step opens the rows that were held until it. The step itself is not in that released list. `examples/keyed-publish.muro` is that rollout.

A once step with no hold, `released once`, starts `:open` in `new/0`: its entry in `once` is `{:released, nil, :open}`. It needs no `close_keys/1`. A family whose only once steps have no hold has no `close_keys/1` and never closes its key set, and the step does not freeze `drop_key`. A row held `until released` stays held, and `waiting_on` names `released` in `kinds`, until `resolved(state, id)` of the step's id. That call returns the rows it opens. `snapshot/1` lists the step as `%{id, key: :once, kind: :released, index: 0, phase}`. With `may revert`, `revert` of the resolved step puts it back to `:open`. While a row of any key that waits `until` it is open or resolved, the call is `{:error, {:held_by, ids}}`, ids sorted. `released once, never reverted` is `{:error, {:one_way, id}}` before that check. `revert` of the open step is `{:error, {:opened, id}}`. A dispatcher with no such step is the text it was.

`withdraw` of a held `front` does not satisfy `held until front resolved`. The row leaves, so it no longer blocks `held while front unresolved`, and the kind is not recorded. A later `front` that `resolved`, or `finish` with `:resolve`, records the kind and releases the wait. Giving up on the family graph counts as resolved for that prerequisite. On that graph a withdrawn instance is `:withdrawn`: it is not unresolved and it is not resolved, so `some_resolved` stays false. This child has no give-up step of its own: `resolved` with no session is that give-up for the host.

A family with an `until` clause stores `kinds` on the state. `new/0` is `%{n: 0, by: %{}, id: %{}, departed: %{}, floor: -1, kinds: %{}}`. A family with a `for every key` step starts `n` after those steps and also stores `closed: false`, `members: %{}`, and `once`, which maps each step id to `{name, kind, :held}`. Per key, the map records each constructor that has resolved at least once, and only when some rule's `until` list names it. `resolved` and `finish` with `:resolve` record the kind before they release. `:rerun`, `withdraw`, `skip`, and `skip_below` do not. A family with no `until` clause has no `kinds` field, and `new/0` stays `%{n: 0, by: %{}, id: %{}, departed: %{}, floor: -1}`. A resolved `front` that has departed still satisfies `held until front resolved`. `skip_below` drops departed indices and leaves `kinds` in place. On a family marked `may revert` it also prunes retained resolved rows at or below the floor, and drops a fact when it prunes the last resolved row of that key and kind. `drop_key` deletes that key's departed record and, when `kinds` is present, that key's facts. After `drop_key`, a new instance of the key waits again. A state that has no `kinds` field does not grow one.

`may revert` is a mark on the family, after the kind and before the rules, in either order with `may redeliver`. Each mark is written at most once. A family without the mark resolves as the paragraphs above describe: the row leaves, `new/0` is unchanged, and the child has no `revert`. With the mark, `resolved` of an open row keeps the row at phase `:resolved`. The id stays in the id map. The creation index is not written into `departed`. The kind is still recorded when some rule's `until` list names it. `revert(state, id)` puts that row back to `:open` on the same id and returns `{:ok, state}`. The row may run its session again, and a later `resolved` of it records the kind again. The birth index and the time the row opened stay, so the hold is not decided again. No other row changes phase. An already-open dependent stays open. An already-held dependent stays held. After the fact drops, a later arrival of an `until` waiter is held again.

A constructor rule on that family may end `, never reverted`. `revert` of a resolved row of that kind is `{:error, {:one_way, id}}`. The check runs before the `held_by` check, including when a later row or an open `for every key` step would have returned `{:error, {:held_by, ids}}`. An open row of that kind is still `{:error, {:opened, id}}`, and a held row is still `{:error, {:held, id}}`. The family graph has no revert edge for that kind. `revert: :free` drops the mirror guard and still adds no edge for it. A family that is not `may revert` refuses the trailer: `never reverted needs may revert: every kind is already one-way`. The trailer on a `for every key` step is `never reverted marks a constructor or a once step with no hold`. A dispatcher with no such trailer is the text this page described before the trailer.

A same-key row that is open or resolved blocks that revert when its rule was held behind the target. A named rule blocks when its `while` list or its `until` list names the target kind. `held while earlier unresolved` blocks from a later creation index. `held while any unresolved` names no kind, so the later creation index is the whole of that guard: the later row blocks the earlier one, and the earlier row does not block the later one. Two resolved rows of an `any` kind: the later one can be reverted while the earlier one is resolved, and the earlier one cannot be reverted while the later one is open or resolved. A held row does not block. The refusal is `{:error, {:held_by, ids}}`. The ids are sorted by creation index, then id. An open id is `{:error, {:opened, id}}`. A held id is `{:error, {:held, id}}`. `withdraw` of a held row still removes it. While the mark is set, that id stays in `withdrawn` until `drop_key` of its key or `skip_below` covers its index, and `revert` of it is `{:error, {:withdrawn, id}}`. A second `withdraw` of that id stays `{:error, {:resolved, id}}`. An id this child never minted, and an id those two calls have pruned, is `{:error, {:unknown, id}}`. A value that is not a state is `{:error, {:state, state}}`. The call does not raise. `Muro.Family.Step.revert/3` takes the rules and returns the same answer. Without the mark that call is `{:error, {:unmarked, :revert}}` before it reads the state, including when the rules value is not a map.

Reverting the only resolved row of a key and kind removes that kind from `kinds`. The key's entry is removed when the inner map is empty. `kinds` stays on the state once a resolution put it there. A family whose rules record no kind does not grow the field. A second resolved row of the same key and kind keeps the fact. An open worker that lists `front` still blocks `revert` of that `front`: the row went back to `:open`, and an open dependent blocks the same way a resolved one does. A two-step rollback of `front` waits until that worker is pruned. There is no host step that puts an open worker back to held, and `withdraw` refuses an open id. `drop_key` of a key that still has an open or held row is `{:error, {:live, key}}`. After a `for every key` step has opened or resolved, that call is `{:ok, state}` instead, including when the key still has a live row. `skip_below` does not remove an open or held row. `drop_key` of a key whose rows are all resolved removes them. That is a prune, and `revert` of such an id is `{:error, {:unknown, id}}`.

`check_trace` on a marked family accepts `{:revert, id}`. Success drops that id's session, so the next session step of the id starts again. On a family without the mark the same step is `{:error, {index, {:step, {:revert, id}}}}`. `in order`, `dense`, and `idempotent init` compose with the mark. Resolve of a retained row does not advance the in-order waterline. `withdraw` still does. A retained resolved row counts when the waterline asks whether a lower index is still present, so the waterline does not jump over it. A repeat of that index is `{:error, {:duplicate, key, index}}`. A repeat of `init` against a retained `init`, when the waiver is asserted, is `{:error, {:contract, :idempotent_init, key, index}}`, because that check runs before the duplicate check. A new index of `init` is a first arrival of that index.

`waiting_on/2` takes the state and an id. A held id returns `{:ok, %{kinds: kinds, ids: ids}}`. `kinds` are the kinds still blocking it, in rule order, each name once: `while`, then `until`. `ids` are the arrived unresolved instances that block it, sorted by creation index, then id. An `until` kind with no arrival yet is in `kinds` and contributes no id. `held while earlier unresolved` lists the earlier unresolved rows. `held while any unresolved` lists the other open rows of the key. An open id is `{:error, {:opened, id}}`. An id that is not live, including one that has resolved, been withdrawn, or departed, is `{:error, {:unknown, id}}`. A value that is not a state, a held row this child cannot explain, a row of that key whose index or id is not a non-negative integer, and, when the family has an `until` clause, a kinds entry for that key that is not a map, are `{:error, {:state, state}}`. The call does not raise. Every family child has it. `Muro.Family.Step.waiting_on/3` is the same answer and also takes the rules. A held id of a `for every key` step returns `{:ok, %{closed: closed, keys: keys}}`. `keys` are the member keys that have not yet resolved the named kind, sorted. The list may be empty while `closed` is still false. An open id of that step is `{:error, {:opened, id}}`. A resolved id of that step stays in the machine and is `{:error, {:resolved, id}}`.

`snapshot/1` lists every retained row in creation order. The success value is that list, not `{:ok, list}`. Each row is `%{id, key, kind, index, phase}`. A held row also has `waiting_on`, the map `waiting_on/2` returns, not wrapped in `{:ok}`. `phase` is `:open` or `:held`. On a family marked `may revert` it may also be `:resolved`, and a withdrawn id that `drop_key` or `skip_below` has not pruned is `:withdrawn`, with no `waiting_on`. That entry is stored as `{key, index, kind}`. This is a deviation from #328, which asked that a dispatcher with no `snapshot/1` change only by that function. An unmarked dispatcher only gains `snapshot/1`. A reader of `revert` still accepts `{key, index}`, and `snapshot/1` of that entry is `{:error, {:state, state}}` because the kind is not there. An empty state is `[]`. A value that is not a state, a row this child cannot read, a resolved row on a family without the mark, two rows with one id, a withdrawn id that is also live, and a held row whose `waiting_on/2` is not `{:ok, map}` are `{:error, {:state, state}}`. The call does not raise. `Muro.Family.Step.snapshot/2` is the same list and also takes the rules. On a family with a `for every key` step the list also has one row per step, `%{id, key: :once, kind: name, index: 0, phase}`. A held step also has `waiting_on`. The row stays after the step resolves, and `phase` there may be `:resolved`.

```elixir
[%{id: 2, key: "a", kind: :worker, index: 2, phase: :held,
   waiting_on: %{kinds: [:front], ids: [1]}}]
```

That row is a worker held until `registry` and `front`. `registry` has resolved. `front` is still open, so it is the remaining kind and the remaining id.

`resolved/2` takes the state and an id this child returned while that instance was open. It returns `{:ok, released, state}`. `released` lists `{id, key, kind}` for the instances this resolution opens, in creation-index order, and may be empty. The resolved instance leaves the state. On a family marked `may revert` the row stays at phase `:resolved` and is not written into `departed`. An id that is still held is `{:error, {:held, id}}`. A forgotten id, and an id this child never returned, are `{:error, {:unknown, id}}`. The call does not return `{:error, {:resolved, id}}`. The call does not raise. Opening one instance does not release another key.

`withdraw/2` takes the state and an id this child returned while that instance was held. It returns `{:ok, released, state}`. The held instance leaves, and the meeting does not run. `released` is the same list `resolved` returns: the instances this release opens. On `held while earlier unresolved` the next index stays held while an earlier open instance remains, so withdrawing the middle of three returns an empty list, and resolving the open one then opens the later held instance. An open id is `{:error, {:opened, id}}`. An id that has resolved or been withdrawn is `{:error, {:resolved, id}}`. An id this child never returned is `{:error, {:unknown, id}}`. The call does not raise.

The state keeps the live instances, open or held, and the id of each live instance records its key. On a family marked `may revert` a resolved row stays in that state and in the id map until `revert`, `drop_key`, or `skip_below`. One counter is the next id. Ids are not reused, so an id below the counter that is not live has left, except a retained resolved id, which is still in the id map. `withdraw` tells such an id from an id this child never returned. The id map does not keep a withdrawn id, except on a marked family, where that id stays in `withdrawn` as `{key, index, kind}` until it is pruned. `resolved` of an id that has left is still `{:error, {:unknown, id}}`, the contract it had before `withdraw`. The call does not return `{:error, {:resolved, id}}`. A call fetches that key and does not touch the other keys. Per key, `departed` stores a prefix `P` and a map `S` of creation indices strictly above `P`. Creation indices are non-negative integers. `P` starts at `-1`, the predecessor of the first index. A key with no departures has no record. Every index `i` with `i <= P` has departed. On a family without `may revert`, `finish` with `:resolve`, `resolved`, and `withdraw` add the creation index to `S` when it is above `P` and above the floor that `skip_below` sets (below; initially `-1`), then advance `P` while `P + 1` is in `S` and remove that index from `S`. With the mark, `resolved` and `:resolve` do not record a departure; `withdraw` still does. A departure at or below the floor writes nothing. `arrive` is O(L + G) in that key's live rows and its gap set. `resolved` is O(L² + G) in those rows: `take_released` calls `blocked?` once per held row, each `blocked?` walks the rows, and recording the departure checks the gap set. `:rerun` reads that one row and does not walk the key, and it does not record a departure. A value that has the shape of a state is accepted at that boundary. A bad row, and a departed record whose prefix is not an integer at least `-1` or whose gaps are not a map of integers strictly above that prefix, is reported by the call that fetches it. A held id returns `{:error, {:held, id}}` from that one row.

A repeat of a live instance, the same key and the same creation index while that instance is open or held, is `{:error, {:duplicate, key, index}}`. A repeat of a departed creation index, `i <= P` or `i` in `S`, is `{:error, {:departed, key, index}}`. The refusal covers `init` and a signal. An index that has not departed is a first arrival. An earlier index can arrive after a later one of the same key has left, and that arrival opens or is held by the rows that are still live. A different key has its own prefix and set. A new index of the same key is accepted. Until the host calls `skip_below`, the record is exact and memory is `O(departed instances)` per key in general. `P` advances only when creation indices are dense per key, or when holes are `skip`ped; only then is the bound `O(keys + permanent gaps)`. A global sequence, such as a shared nextval, leaves a gap at every index that belongs to another key, so `P` does not advance and `S` grows with every finished instance of that key. A gap that later arrives and then departs folds into `P`, and `S` shrinks. `S` keeps an index the host never delivers. A key whose gaps never close, and that the host does not skip or drop, keeps its set.

`skip(state, key, index)` marks a creation index departed without opening it, so a hole the host will not fill can fold into `P`. It returns `{:ok, state}`. An index that has already departed returns the same state. A live index is `{:error, {:duplicate, key, index}}`. An index that is not a non-negative integer is `{:error, {:index, index}}`. The call does not mint an id, and it does not release a held row. When `index <= floor`, the call returns after that live-row check and does not read or validate the departed record. A malformed record is reported by the next call that reads it. `drop_key(state, key)` deletes that key's prefix and set, and that key's `kinds` entry when the family has an `until` clause. It returns `{:ok, state}`. The key must have no open or held row. A resolved row kept by `may revert` is not live for that test, and the call removes it, that key's withdrawn ids, and the facts. A key that still has an open or held row is `{:error, {:live, key}}` and the state stays. After a `for every key` step has opened or resolved, that call is `{:ok, state}` instead, including when the key still has a live row. After `drop_key`, an arrival of an index that had departed is a first arrival, and `revert` of a pruned id is `{:error, {:unknown, id}}`. A key with no record and no resolved row is unchanged.

`skip_below(state, index)` is the host's promise that nothing at or below `index` arrives again, for any key. The state keeps one integer `floor`, initially `-1`. `new/0` stores it. A call with `index <= floor` returns `{:ok, state}` and the same state. That path does not read or validate the per-key departed records, so a malformed record is reported by the next call that reads it. An index that is not a non-negative integer is `{:error, {:index, index}}`. The call raises `floor` to `index`, drops every gap entry at or below that floor, and raises a prefix that sat below the floor up to the floor so a later departure still folds. `P` then advances while `P + 1` is in `S`. A key whose record then holds nothing strictly above the floor is deleted. A departure at or below the floor writes nothing. A live row at or below the floor stays live and leaves by `resolved` or `withdraw` as it does today. With `may revert`, a resolved row at or below the new floor leaves, a fact that no remaining resolved row of that key and kind supports leaves `kinds`, and a withdrawn id at or below the floor leaves `withdrawn`. An open or held row stays. `revert` of a pruned id is `{:error, {:unknown, id}}`. `arrive` of an index at or below the floor is `{:error, {:departed, key, index}}`, including a first arrival this child has never seen, for `init` and for a signal, and for every key. That refusal is the host's promise, and it is the one way this call refuses a legitimate arrival. `skip` of an index at or below the floor is a no-op after the live-row check and does not read or validate the departed record: a live index is still `{:error, {:duplicate, key, index}}`. `drop_key` does not move the floor. After `drop_key`, an index above the floor that the deleted record had departed is a first arrival, and an index at or below the floor is still departed. Above the floor the prefix and the gap set stay exact. Memory is then `O(keys with a departure above the floor + gap entries above the floor)`. `skip_below` above the floor walks every key's departed record, O(keys) per call, so a host calls it periodically, not on every event. A global sequence can keep that bound by calling `skip_below` with the low-water mark, the greatest creation index such that every index at or below it has left. A host that restarts has lost the record: `new/0` starts at floor `-1`. Before replaying, it can call `skip_below` with a low-water mark it persisted: the greatest creation index such that every index at or below it has left. A redelivery at or below that mark is refused. The persisted number must be that mark, not the highest finished index. When work finishes out of order, index 100 can finish while index 50 has not. A restart that then calls `skip_below(state, 100)` refuses the redelivered 50 as `{:error, {:departed, key, 50}}`, a first arrival this child never ran. A map with no `floor`, and a `floor` that is not an integer at least `-1`, is `{:error, {:state, state}}`, the same refusal as a missing `departed` map. `Muro.Family.Step` treats a missing `floor` as `-1`, as it treats a missing `departed` map. A present `floor` that is not an integer at least `-1` is `{:error, {:state, state}}` from `arrive`, `resolve`, `withdraw`, and `skip_below`.

The key is compared with `==`. It is the workflow. A call fetches that key. Live instances of one workflow share the rule, including across runs of that workflow, and that is accepted. The guarantee is the instances that have arrived and are still live. A signal that opens before an earlier init arrives does not wait for that init. `no-overtake` is about the instances known when the signal opened.

State is opaque. Thread it and compare it with `==`. A value that is not a state of this child is `{:error, …}`.

`check_trace/1` replays a list from `new()`. A dispatcher step is `{:arrive, key, kind, index}`, `{:resolved, id}`, `{:withdraw, id}`, `{:skip, key, index}`, `{:drop, key}`, `{:close_keys}`, `{:skip_below, index}`, `{:rerun, id}`, or, on a family marked `may revert`, `{:revert, id}`. A session step is `{party, id, action}`. `party` is the conform atom, `:server` or `:task` on `examples/keyed-slots.muro`. `action` is `{:send, value}`, `{:recv, value}`, `:down`, or `{:down, reason}`. It returns `:ok`, or `{:error, {index, reason}}` for the first bad step. `index` is zero-based. A value that is not a list is `{:error, …}`. There is no `check_trace/2`.

`resolved` with no session step for that id is the instance giving up. It counts as resolved, and it is not delivered. `resolved` when every stepped party of that id is at `done` resolves the instance. `resolved` when a stepped party is not at `done` is `{:error, {index, {:unfinished, id}}}`, and the instance stays. At the end of the trace, an instance is `{:error, {:unresolved, id, key, kind}}` when every stepped party of that id is at `done` and the instance was never resolved. A `down` into a failure arm that ends in `done` counts as that party's `done`. One party at `done` while another stepped party is not is still the meeting, and the trace is `:ok`. The id is the smallest such id. A `down` into an arm that ends in `stop` is not that error. A session step on a held id is `{:error, {index, {:held, id}}}`. A session step on an unknown id is `{:error, {index, {:unknown, id}}}`. `{:withdraw, id}` drops a held instance and does not open it. A later held instance releases as it does after `{:resolved, id}`. An open id is `{:error, {index, {:opened, id}}}`. An id that has already left is `{:error, {index, {:resolved, id}}}`. An id the trace never arrived is `{:error, {index, {:unknown, id}}}`. A session step after `{:withdraw, id}` is `{:error, {index, {:unknown, id}}}`. The withdrawn id is not reported as unresolved at the end of the trace.

`{:rerun, id}` keeps that instance unresolved. Every stepped party of the id has to be at `done`. The row stays, and a held row of its key stays held. The trace then accepts a new session for the same id: the next `{party, id, action}` starts from `init`. There is no bound. A later `{:resolved, id}` drops the instance, and on a family marked `may revert` it keeps the row. That call is success, a permanent error, or the attempt that gives up. `{:rerun, id}` with no ended session, or with a party that is not at `done`, is `{:error, {index, {:unfinished, id}}}`. An unknown id is `{:error, {index, {:unknown, id}}}`. A held id is `{:error, {index, {:held, id}}}`. An attempt that reaches `done` after a rerun, and is neither rerun nor resolved, is still `{:error, {:unresolved, id, key, kind}}`. A trace that ends on `{:rerun, id}` passes as a prefix, so a forgotten final resolve is not caught by `check_trace` alone.

The family child has `finish`. The module is the family. `examples/keyed-slots.muro` puts it on `Slots`.

```elixir
{:ok, [], state} = KeyedSlots.Slots.finish(state, id, session, :down, :rerun)
{:ok, released, state} = KeyedSlots.Slots.finish(state, id, session, :down)
{:ok, released, state} = KeyedSlots.Slots.finish(state, id, session)
```

`finish/5` takes the family state, the id, the session state, one step, and the outcome. The step is `{:send, value}`, `{:recv, value}`, `:down`, or `{:down, reason}`. It has to land on `done`. The outcome is `:resolve` or `:rerun`. `finish/4` takes the family state, the id, the session state, and the step, and the outcome is `:resolve`. `finish/4` with `:resolve` or `:rerun` in place of the step, and `finish/3`, take a session state that is already at `done`.

`:resolve` returns what `resolved` returns. The instance leaves. `:rerun` returns `{:ok, [], state}` and that state is the one the host passed. The row stays. A held row of the key stays held. The call reads that id's row and does not walk the key. A forgotten id is `{:error, {:unknown, id}}`. A held id is `{:error, {:held, id}}`. A session that this meeting's ends do not own is `{:error, {:session, session}}`. A session that is not at an end this call can reach is `{:error, …}`. The call does not raise.

Two families can name one meeting, and so one session. Each family's `finish` releases only that family's rows. The host holds the other family's state, and this call does not take it.

Each end of the family's meeting has `finish` on the session child as well. `examples/keyed-slots.muro` puts it on `ServerWait` and `TaskWork`. When one family uses that end, the call is the one above, with the arguments in the session child's order, and the outcome defaults to `:resolve`.

```elixir
{:ok, [], state} = KeyedSlots.ServerWait.finish(session, :down, state, id, :rerun)
{:ok, released, state} = KeyedSlots.ServerWait.finish(session, :down, state, id)
{:ok, released, state} = KeyedSlots.ServerWait.finish(session, state, id)
```

`finish/4` takes the session state, one step, the dispatcher state, and the id. `finish/5` takes the outcome after the id. `finish/3` takes a session state that is already at `done`. `finish(session, state, id, :rerun)` is that same end with the outcome. `:rerun` leaves the instance unresolved, as on the family child. `:resolve` drops it, and on a family marked `may revert` it keeps the row.

A session that is not at an end this call can reach is `{:error, …}`. The call does not raise. A held id and a forgotten id are the errors `resolved` returns. `down` into an arm that ends in `stop` is `{:error, {:unfinished, :stop}}`, and the instance stays. Where two families share the end, the call is `{:error, {:family, names, form}}` once the session is at `done`, and it does not resolve. `names` are the family modules. `form` is `finish(family_state, id, session_state, step)`. The host calls that form on the family child. The session child's own `check_trace` is that end alone. It does not resolve the family.

This child is generated code. The hold rule `held while earlier unresolved` is proved in `agda/Muro/Family.agda` for any number of keys. `Muro.Family.Step` is that step, and the tests drive the generated `Events` and `Commands` modules against it, including `check_trace`. The family graph remains Elixir model checking of the fixed script: the tests on `examples/keyed-slots.muro` replay one trace, refuse an unknown id, and check that every accepted sequence of `arrive` and `resolved` over that script is a run of the family graph. A sequence on some other key is outside that script. That search checks the generated dispatcher. It is not the proof. The program that writes this child is not proved. The counts stay 171649 reachable states, 729184 transitions. The departed guard and the floor only refuse arrivals, so each removes runs and never adds one, which is why `no-overtake` and the hold rules still hold and these counts do not change. Withdrawing a held instance is a host step and is not one of those runs, so a held signal is still opened by the script. `skip`, `drop_key`, and `skip_below` are host steps in the same way. `held while any unresolved`, `earlier_resolved`, and `withdraw` are the same proof, for any number of keys. The counts are not that proof. The generator, the meeting steps, one retry then give-up, `fail stop`, and `resolved k init` stay outside it.

A family that does not check is not emitted. A book with no family emits no family child. A session book's default Elixir module still gains the session machines. OTP, C, Rust, Zig, JavaScript, assembly, `--node`, and ExUnit still omit the family. A meeting marked `may fail` is still refused by C, Rust, Zig, JavaScript, assembly, `--node`, and ExUnit with `c:mayfail`. The default Elixir emit (and the deprecated `--backend fsm` alias) accepts that meeting when its order checks can be prepared, and emits this child beside the session children. A contract and the marks `may redeliver` and `may revert` are below. A book that declares none of them emits this child as it did before.

## An external contract

A book states an external contract from a closed list. The form is `contract <family> : <entry>`. `skip` may follow the entry. The declaration has no mode and no body. It is not an axiom, not a `param`, not the family, and not the meeting mark `may fail`. A `run` that reaches an axiom is still refused, and it is still not emitted. That refusal is [The wall](wall.md#axioms).

`may redeliver` is a mark on the family, after the kind and before the rules.

```
family slots : wire per key of Event may redeliver
  init never held
```

The mark widens the family graph. Every reachable state gains one step that delivers a message again and stays in that state. The tag on a refusal is `a message is redelivered`. The state does not change, and the step does not open a second live row. The number of states is unchanged. The number of transitions grows by one per state, including the start and a state in which the family has finished. `always` sees those same states. `eventually` and `leads_to` hold only when they still hold if that step is taken forever. Nothing is trusted, and the step is not a fairness premise. The checker does not print the mark as `depends on`. The generated dispatcher is unchanged. `examples/keyed-slots.muro` does not carry the mark, and it stays 171649 reachable states and 729184 transitions. `examples/keyed-commands.muro` stays 370 reachable states and 835 transitions. The hold proof in `agda/Muro/Family.agda` is unchanged. An arrival-sequence hypothesis sits at the end of that file. The wall is unchanged.

`may revert` is a mark on the family, in either order with `may redeliver`, each at most once. The family graph keeps a resolved phase and adds a step from that phase back to a fresh run of the meeting. The tag on a refusal is `<who> reverts`. The step is taken when no same-key instance that was held behind this one is open, resolved, or given up. A held instance does not block it, and the step does not change any other phase. `some_resolved` reads the phases, so reverting the last resolved instance of a kind makes that atom false again. `always` sees the larger graph. `examples/keyed-rollback.muro` carries the mark, and `worker` ends `, never reverted`. Its three formulas hold in 247 reachable states, 543 transitions. The worker has no revert edge, so `always ((some_resolved k worker) implies (always (some_resolved k worker)))` holds. The same formula on a family where `worker` can revert fails on a path that reverts that worker. `examples/keyed-slots.muro` stays 171649 reachable states and 729184 transitions. `examples/keyed-commands.muro` stays 370 reachable states and 835 transitions. `examples/keyed-release.muro` stays 8906 reachable states and 26423 transitions. A family without the mark has no revert step, and the generated dispatcher of an unmarked family is the one this page described before the mark. `Muro.Family.Graph.prepare/3` can be asked for the same step with `revert: :free`, which drops the guard. That option is not a mark and not a line of the book. The account of the counterexample is [Temporal](temporal.md#a-keyed-family).

`contract slots : idempotent init` states that a repeat of `init` which opens is harmless. The dispatcher still checks. That repeat is `{:error, {:contract, :idempotent_init, key, index}}`. `check_trace` reports that reason as `{:error, {index, reason}}`, and `index` there is the step. The case is an `init` arriving while an `init` of that index is live, and an `init` arriving at an index the departed record or the floor already covers. The departed record does not store the constructor, so an `init` at a covered index is this case whatever kind left. A live row of another kind, and an arrival of another kind, stay `{:error, {:duplicate, key, index}}` or `{:error, {:departed, key, index}}`. A first `init` opens as it does today. One index is never two live rows.

`contract slots : idempotent init skip` does not catch that repeat. An `init` the departed record or the floor would have refused opens a new row. A live row of the same index stays `{:error, {:duplicate, key, index}}`. A signal at a departed index, and a signal at or below the floor, stay `{:error, {:departed, key, index}}`. The accepted repeat is a new opening. A later `resolved` of that row succeeds, and a further `init` after that row has left opens another row. That opening is a run-time step. The family graph the checker explores does not add it, and `relies` only gates the declaration and the depends line. [Limits](limits.md#a-keyed-family) states that bound. Dedupe would have dropped the repeat from the trace. On a family that does not declare `in order`, `skip/3` and `skip_below/2` are unchanged.

A book with no contract emits the dispatcher above: the same `fresh`, the same duplicate, and the same departed refusal.

A temporal formula over the family may say `relies idempotent init`.

```
temporal plain : slots := always true
temporal waived : slots := always true relies idempotent init
```

When `waived` holds, the checker prints its count and then `waived: depends on contract idempotent init`. `plain` does not. A formula cannot rely on a contract the family did not declare. A formula over a meeting cannot rely on a contract. `may redeliver` is a mark, and a formula does not rely on it. `skip` is a mark on the contract entry.

`contract slots : in order` states that a creation index of a key does not arrive after a later index of that key is already present. The family's own script is creation order `0, 1, …` per key, so the checker accepts it. A script that places a smaller index after a larger one of the same key is refused: `in order creates an index late`. The host's violation is `{:error, {:contract, :in_order, key, index}}`. `check_trace` reports that reason as `{:error, {index, reason}}`. The case is an index above the waterline and at or below the highest index this child has accepted. `contract slots : in order skip` does not catch it. The declaration still narrows the family graph.

Under `in order` the per-key departed record is `{seen, prefix}`. `seen` is the highest accepted index, or `-1`. `prefix` is the waterline: every index at or below it has departed. A missing key is `{-1, -1}`. There is no map of departed indices, so the record does not grow with the number of departures. `seen` is at least `prefix`. On departure the waterline jumps to that index when no live row of the key has a smaller index, and the indices in between have left. A later arrival of one of them is `{:error, {:departed, key, index}}`. A departure that still has a smaller live row does not move the waterline, and that index is not stored on its own. A later arrival of it is the in-order refusal while the check is on. With `skip`, that arrival is accepted: the check is the opt-out, and the record still cannot remember the hole. When that lower index later leaves, the waterline stops at the lower index. The higher index stays above it. `skip(state, key, index)` raises both `seen` and `prefix` to that index, so every index at or below it has left. A live row below the new waterline stays live. When it leaves, the departure writes nothing, because the index is already covered. `skip_below` raises `prefix` up to the floor and drops a key whose `seen` is then at or below the floor. `seen` above the floor is kept, so a late arrival above the floor is still refused. An index at or below the floor has left, including a first arrival. One index is never two live rows. A live duplicate stays `{:error, {:duplicate, key, index}}`.

`contract slots : dense` states that an index does not arrive while a smaller index of that key is still absent. The fixed script has no hole, so the checker accepts it. A script whose indices for a key are not `0 .. max` with no duplicate is refused: `dense creates a gap`. The host's violation is `{:error, {:contract, :dense, key, index}}`. `check_trace` reports that reason. Without `in order` the departed record stays `{prefix, gaps}`, and the gap is an index strictly between the prefix and this arrival that is neither departed nor live. With `in order` the gap is `index > seen + 1`, and the record is the waterline. `contract slots : dense skip` does not catch the gap. The declaration still narrows the graph. `dense` does not require a constructor named `init`. Neither does `in order`.

The two entries together refuse a first arrival that skips `0`, and they refuse a late index once a higher one has been accepted. `idempotent init` composes with them: a repeat of `init` is still `{:error, {:contract, :idempotent_init, key, index}}`, and a late index of another kind is the in-order or dense error. `may redeliver` does not change the dispatcher. `in order`, `dense`, and `idempotent init` compose with `may revert`. Resolve of a retained row does not advance the in-order waterline. `withdraw` still does. A retained resolved row counts when the waterline asks whether a lower index is still present. A repeat of that index is `{:error, {:duplicate, key, index}}`. A repeat of `init` against a retained `init`, when the waiver is asserted, is `{:error, {:contract, :idempotent_init, key, index}}`. A new index of `init` is a first arrival of that index. A family without `may revert` emits the dispatcher this section described before the mark.

A contract set that leaves no arrival is refused: `in order leaves no run`, `dense leaves no run`, or `in order and dense leave no run`. The fixed script does not do this, because its least index can still arrive. A `leads_to` whose premise holds on the unmarked graph and in no state of the narrowed graph is refused: `dense removes every run the premise needs`, and the same sentence names `in order`, or both. A premise that was already empty, such as `opened` of a constructor key `b` does not have, still holds. `skip` does not put those runs back. `idempotent init` does not change the count. `examples/keyed-slots.muro` and `examples/keyed-commands.muro` declare no contract, and their counts stay.

A temporal formula over the family may say `relies in order` or `relies dense`.

```
temporal ordered : slots := always true relies in order
temporal packed : slots := always true relies dense
```

When the formula holds, the checker prints its count and then `ordered: depends on contract in order`, or `packed: depends on contract dense`. A formula that does not say `relies` does not. A formula cannot rely on an entry the family did not declare. `skip` still prints the line. `may redeliver` and `may revert` are not a depends line. A formula cannot rely on either mark.

`dedupe` parses as a name of this list and is refused: it is not in this version. An unknown entry is refused. The words are keywords only in the forms on this page. `init` stays an identifier. The grammar is [Grammar](grammar.md).

## A choreography

A choreography that checks is one child, named for the choreography. `examples/release-plan.muro` is `ReleasePlan.Plan`. The book's `seen` sessions are the children `ReleasePlan.Rf` and `ReleasePlan.Rw`, the projections in the session vocabulary, stepped like any other session child. A book with a choreography and no session emits the monitor alone beside any runs.

```elixir
state = ReleasePlan.Plan.init()
# expected: {:message, :release, :front, :deploy, :unit}
{:ok, state} = ReleasePlan.Plan.step(state, :release, :front, :deploy)
{:error,
 {:unexpected,
  "examples/release-plan.muro:6 choreography plan: second front -> release : deployed",
  {:message, :front, :release, :deployed, :unit},
  {:release, :worker, :deploy}}} = ReleasePlan.Plan.step(state, :release, :worker, :deploy)
```

The monitor follows the written order. The next legal event is the next interaction written in the global type, or one label of the choice written next. Two interactions that share no role are still taken in the order they are written: `a -> b : x` then `c -> d : y` refuses `c -> d : y` first. That is the order [Choreography](choreography.md#the-written-order) states and `prefix` checks, and it is why `expected/1` names one next interaction.

| Call | Event |
| --- | --- |
| `step(state, from, to, label)` | a message whose payload is `Unit`, `{from, to, label}` |
| `step(state, from, to, label, value)` | a message carrying `value`, `{from, to, label, value}` |
| `choose(state, role, label)` | a choice, `{role, label}` |

Each returns `{:ok, state}` or `{:error, {:unexpected, step, expected, event}}`. A role and a label are atoms, spelled as a constructor atom is (`Muro.Emit.elixir_atom_name/1`): `release` is `:release`, and `go-now` is `:go_now`. `step/4` is the value `:tt`, so a message whose payload is not `Unit` takes `step/5`. The value is checked on the [wire form](#wire-form) of the payload, with a `repr` when the book has one. A wrong sender, receiver, label, or value, a choice by the wrong role or with a label the choice does not have, an event after `end`, and an event that is not one of those tuples are that error. Nothing raises.

`expected/1` is plain data:

| State | Term |
| --- | --- |
| a message | `{:message, from, to, label, type}` |
| a choice | `{:choose, role, [label, ...]}`, in written order |
| `end` | `:done` |

`type` is the payload type as in [expected](#expected). `done?/1` is true at `end`.

`step` names the book, the line of the `choreography` declaration, the choreography, and the interaction:

```
<file>:<line> choreography <name>: <ordinal> <from> -> <to> : <label>[ <payload>]
<file>:<line> choreography <name>: <ordinal> <role> chooses
<file>:<line> choreography <name>: end
```

Messages and choices are counted apart, in source order, both arms of a choice included.

`check_trace/1` takes a list of events, `{from, to, label}`, `{from, to, label, value}`, or `{role, label}`, from `init/0`. It returns `:ok` or `{:error, {index, reason}}` for the first bad event, with `reason` the same `{:unexpected, step, expected, event}`. A prefix is a valid trace. `check_trace(trace, complete: true)` also requires `done?` and otherwise returns `{:error, {length, {:incomplete, step, expected}}}`. A trace that is not a list is `{:error, {:trace, trace}}`.

The state is opaque plain data, like a session's. A value that is not a state of this choreography is `:unexpected` with the choreography's `end` step, `done?` is false, and `expected` is `:done`.

The monitor checks a run a host recorded. It does not order the roles, and it does not start a process. The book judgment for a list of interactions is `prefix`: [Choreography](choreography.md#a-legal-prefix).

## A family of a choreography

A family of a choreography that checks, `family rollout : plan per key`, is one more child, named for the family. `examples/release-rollout.muro` is `ReleaseRollout.Rollout`, beside the monitor `ReleaseRollout.Plan`. It is the [monitor](#a-choreography) of `plan`, replicated per key, behind the shared preamble ([Choreography](choreography.md#a-family-of-a-choreography)). Sessions claim a module name first, then keyed families, then choreographies, then families of a choreography.

```elixir
alias ReleaseRollout.Rollout
state = Rollout.init()
{:error,
 {:key, "eu",
  {:preamble, "examples/release-rollout.muro:13 choreography plan: first release -> registry : publish",
   {:message, :release, :registry, :publish, :unit},
   {:release, :front, :deploy}}}} = Rollout.step(state, "eu", :release, :front, :deploy)
{:ok, state} = Rollout.step_shared(state, :release, :registry, :publish)
{:ok, state} = Rollout.step_shared(state, :registry, :release, :published)
true = Rollout.shared_done?(state)
{:ok, state} = Rollout.step(state, "eu", :release, :front, :deploy)
{:ok, state} = Rollout.step(state, "us", :release, :front, :deploy)
["eu", "us"] = Rollout.keys(state)
```

| Call | Event |
| --- | --- |
| `step_shared(state, from, to, label)`, `step_shared(state, from, to, label, value)` | a message of the shared preamble |
| `choose_shared(state, role, label)` | a choice of the shared preamble |
| `step(state, key, from, to, label)`, `step(state, key, from, to, label, value)` | a message of `key` |
| `choose(state, key, role, label)` | a choice of `key` |

The key is any term, compared with `==`. The shared calls have their own names, so no key collides with the preamble. A key that has not stepped is at the end of the preamble. Each key follows the written order of the rest of the global type on its own: `eu` may be at its choice while `us` has not deployed its front. A choice in the preamble picks the branch every key starts in.

- A shared call returns `{:ok, state}` or the monitor's `{:error, {:unexpected, step, expected, event}}`. After the preamble, `expected` is `:done`, and `step` is the first per-key step.
- A key's call returns `{:ok, state}` or `{:error, {:key, key, reason}}`. `reason` is the monitor's `{:unexpected, step, expected, event}` for that key, or `{:preamble, step, expected, event}` while the preamble is not done, with the preamble's next step and expected event.
- `expected_shared/1` is the preamble's next event in the monitor's terms, or `:done`. `shared_done?/1` is `expected_shared(state) == :done`. A choreography with no shared role has no preamble, and `shared_done?` is true at `init/0`.
- `expected(state, key)` is that key's next event, `:done` at its end, or `{:shared, expected}` while the preamble is not done. `done?(state, key)` is true at that key's end. `keys(state)` is the keys that have stepped, sorted.

`check_trace/1` replays a run from `init/0`. An event is `{:shared, event}` or `{:key, key, event}`, with `event` a monitor event: `{from, to, label}`, `{from, to, label, value}`, or `{role, label}`. It returns `:ok` or `{:error, {index, reason}}` for the first bad event, with `reason` the call's reason. Any other term is `{:event, term}`. `check_trace(trace, complete: true)` also asks for the end of the preamble and of every key that stepped. Otherwise it is `{:error, {length, {:incomplete, :shared, step, expected}}}` for the preamble, or `{:incomplete, {:key, key}, step, expected}` for the first such key in key order. A trace that is not a list is `{:error, {:trace, trace}}`.

The state is opaque plain data. A value that is not a state of this family, or a key whose position is not one, is the error with the choreography's `end` step and `:done`; `expected` is `:done`, `done?` is false, and `keys` is `[]`. Nothing raises.

The dispatcher checks a run a host recorded. It does not run the roles, and it does not order the keys. A book with no family of a choreography emits the text it emitted before.

## What emit refuses

On the default Elixir backend, a book that checks but whose protocols the order checker cannot prepare omits the order checks and still emits its `run` definitions (unless a meeting also marks `may fail`, which is refused with `c:mayfail`). On the deprecated `--backend fsm` alias, the refusal is the whole module: a book that checks, and that the machine cannot represent, is refused with `<file>:<line> session <name>: <reason>` (a missing session name has no line).

| Reason | When |
| --- | --- |
| `<file> has no session to emit` | the book declares no session and no choreography |
| `seen is not a state machine` | the protocol is a `seen` of a talk |
| `cannot evaluate bound <ix>` | an evidence bound is not a numeral, a name, or `suc` of one |
| `cannot evaluate vector length <ix>` | a length is not one of those |
| `cannot evaluate argument <ix>` | a jump argument is not one of those |
| `cannot call run <f>` | a `case (f n)` run is not one nat, bit, unit, pair, or declared payload, or its result has no constructors |
| `payload <type> is not supported` | a payload outside the table above |
| `ill-formed protocol` | a protocol form the opener does not know |
| `unguarded session call` | a session calls itself with no action in between |
| `unguarded rec` | `rec X. X` |
| `unknown session <name>` | `dual` of a session that is not declared |
| `session declared later` | a call of a session declared further down the book |
| `wrong number of session arguments` | the call's arity is not the declaration's |
| `dual cycle` | two sessions that are each other's dual with no body |

A book with a choreography and no session emits the monitor alone here, and `--backend go` writes that same monitor. `Muro.IR.Session.lower/3`, the checked session IR the C, Rust, and JavaScript session emitters read, still answers `<file> has no session to emit` for that book.

`examples/talk.muro` and `examples/seated.muro` cannot be prepared as state machines because the protocol is a `seen` of a talk (default Elixir emit omits order checks and keeps their runs; `--backend fsm` refuses them). A `seen` of a choreography is the projected session: `examples/two-phase-commit.muro` and `examples/release-plan.muro` emit completely, with one monitor each. `examples/release-rollout.muro` emits its monitor and the family's dispatcher. `examples/meet.muro`, `examples/indexed.muro`, and `examples/recursive.muro` emit completely, and so do the other session examples whose protocols are the forms above. `--node` with `--backend fsm` is refused (`--node writes the placement calls`). `--imports` with `--backend fsm` is refused.

## Manifest

```elixir
{"priv/muro/meet.muro", Host.Meet, "lib/host/meet.ex"}
```

An `:elixir` entry writes the combined module (runs, `repr` codecs, and order checks). The legacy `kind: :fsm` entry (`{"priv/muro/meet.muro", Host.MeetFsm, "lib/host/meet_fsm.ex", [kind: :fsm]}`) remains for this release alongside the deprecated `--backend fsm` alias.

`impl:` and `imports:` on a `:fsm` entry are errors, and the message names the entry index. They remain valid only for `kind: :exunit` and `kind: :pytest`. The header, the hashes, `written` / `unchanged`, `--check`, a stale book, and a hand edit are the same as for the other kinds.

The child of `session ping` is `Host.Meet.Ping` (or `Host.MeetFsm.Ping` with legacy `kind: :fsm`). Each child has `init`, `send`, `recv`, and `done?`. A book that marks a party also gives each child `down/1` and `down/2`. A book that does not mark a party emits no `down`. A session name whose function spelling is plain snake case (lowercase words of letters and digits joined by single underscores) camelizes: `ping` is `Ping`, `foo_bar` is `FooBar`, and `grant-end` is `GrantEnd`. Any other name is `M` plus the function spelling (`and` is `Mmuro__and`). Two sessions that camelize to the same name are `Ping` and `Ping_2`. A family child, then a choreography child, is named the same way after the sessions: a choreography `go-now` beside a session `go_now` is `GoNow_2`.
