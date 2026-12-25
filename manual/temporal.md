---
title: Temporal
slug: temporal
order: 24
summary: always, eventually, and leads_to on one buffered meeting, a family per key of a closed kind, and a family of a choreography.
---

# Temporal

A `temporal` declaration states one linear-time property of one buffered meeting. It is evidence. It adds nothing to a term, and the emitters skip it. The Zig file is the same as the C and Rust files: the declaration is not in it. The meeting stays its own entry and is checked once. The configuration graph is explored once, and every temporal declaration of that meeting reads it.

```
temporal <name> : <meeting> := <formula>
```

`temporal` is a keyword only in the form `temporal name :`. `def temporal : run Nat := 0` and a constructor `temporal : Box` stay definitions. The meeting is one written with `buffer N`. A rendezvous meeting is refused with `temporal needs a buffered meeting`.

The formulas are `always`, `eventually`, and `leads_to`. A proposition is a predicate of one configuration: the two block pointers, the two queues, and the binder slots. It does not contain a temporal operator, a term, or a `run` definition.

`examples/temporal.muro` is the worked book. Each declaration below is that file, and `mix muro.check` accepts it.

## always

`always P` holds when `P` is true in every configuration of every run, including a configuration where the meeting has finished.

```muro
temporal echo-returns-zero : echo-wire :=
  always (echo-b at first put implies echo-b has n = 0)
```

`echo-b at first put` is the first `put` in `echo-b`, counted in source order. `echo-b has n = 0` is the slot of `n` holding `0`. A slot that is not yet bound makes the atom false. The checker prints:

```
temporal echo-returns-zero: holds in 8 reachable states, 8 transitions
```

On the finite meeting, a finished client has seen `rst`:

```muro
temporal ctl-seen : inflight :=
  always (client done implies client has c is rst)
```

`client has c is rst` is the constructor case of the slot. `inflight` finishes, so every run ends at that finished configuration.

```
temporal ctl-seen: holds in 9 reachable states, 11 transitions
```

## eventually

`eventually P` holds when every run reaches a configuration where `P` is true. The first configuration counts, and so does the finished one.

```muro
temporal echo-answers : echo-wire := eventually (echo-a has m = 0)
```

```
temporal echo-answers: holds in 8 reachable states, 8 transitions
```

## leads_to

`P leads_to Q` holds when, on every run, every configuration where `P` holds is followed, then or later, by a configuration where `Q` holds. `Q` at the same configuration satisfies it.

```muro
temporal echo-answered : echo-wire :=
  (inbox echo-b head 0) leads_to (inbox echo-a head 0)
```

`inbox echo-b` is the queue of messages `echo-a` has sent and `echo-b` has not taken. `head 0` is the oldest message. The same declaration written as `always ((inbox echo-b head 0) implies eventually (inbox echo-a head 0))` is the same formula, and it is printed back as `leads_to`.

```
temporal echo-answered: holds in 8 reachable states, 8 transitions
```

`true leads_to Q` says `Q` holds infinitely often: at every position, `Q` holds then or later.

A quantifier `forall (x : T). formula` stands in front of one of these forms. `T` is `Bit` or a declared data type whose constructors are all nullary. The checker decides one formula per constructor. `forall (c : Note). always true` on `echo-wire` holds in the same 8 states and the same 8 transitions. A quantifier over `Nat`, a pair, a record, a vector, or a constructor with a field is refused.

## The state

The state is fixed by the meeting. The buffer bound is `N`. The alphabet is finite: the numerals, bits, and nullary constructors the two processes put. A slot is unbound or holds one of those literals. A configuration is two block pointers, two queues of at most `N` messages, and one slot per binder.

The size of that universe is `|codeL| · |codeR| · Q² · (|alpha| + 1)^(slotsL + slotsR)`, where `Q` is the number of queues of length at most `N` over an alphabet extended by the two labels `pick0` and `pick1`. Reachable configurations are fewer: each process has one action enabled, and the only choice is which side moves. The check walks the reachable graph once. Every declaration of that meeting reads the same graph. Growing `buffer N`, or the number of distinct literals, grows that graph exponentially. That the set is finite is why the walk ends. It is not a proof of `eventually` or `leads_to`: a finite graph still has infinite runs, and a cycle in the region that misses the goal is a run that misses the formula.

A pair, a record, a vector, a constructor with a field, and a computed `put` are `payload outside the temporal fragment`. The meeting that carries them can still check. The temporal declaration cannot.

## Runs

A step is one side moving. When both sides can move, both steps are available, left before right. A finished configuration, both blocks halted and both queues empty, steps to itself. The trace prints that stutter as `the meeting has finished`. Every run the formula talks about is infinite: a meeting that finishes stays finished, and a meeting that continues takes another step. `always` needs the proposition at the finished configuration. `eventually` accepts it there. `leads_to` needs its conclusion by that configuration. The finish step is a cycle of one transition, so a liveness refusal may be that self-loop after the path that reached it.

A meeting that does not check is not given a temporal verdict. The declaration is `skipped because <meeting> does not check`.

## A party may stop

A meeting that marks a party `may fail` adds a step on which that party stops, at every configuration where it has not halted. The party stops before `end`, and before it has halted. A party at `done` or `stop` has no later death step. A party that has already stopped has no second one. The stopped party takes no further step. A message it has not placed on the queue is lost. A message already on the queue toward the survivor may arrive, and it may be dropped. Both runs are in the graph. A `put` from the survivor to a stopped party is consumed and is not enqueued. When the survivor is at a receive, the peer has stopped, and the queue from that peer is empty, the failure arm is the step. The OTP image applies a message that reached the mailbox before `:DOWN`. It does not take the drop run. The graph still contains it.

`task dead` holds when that party's pointer is this early stop. It does not hold when the party wrote `done`, and it does not hold when the party wrote `stop`. `task done` is the `done` block. `task stopped` is the `stop` block. `dead` is a keyword only in that atom. A definition or a process named `dead` stays a name.

`always`, `eventually`, and `leads_to` are decided over those runs too. A formula that holds on the report path and fails when the peer stops is refused, and the refusal names that run.

`examples/may-fail-free.muro` releases the slot on the report and on the failure arm. `(server at first get) leads_to (server done)` holds in 5 reachable states, 6 transitions. On that same graph `(task dead) leads_to (server done)`: the crash is followed by the failure arm. `(task dead) implies (server done)` does not hold at the configuration where the task has just stopped and the server is still at the receive. `examples/may-fail-hold.muro` writes `fail stop`. The same formula fails after `task died, server fail`, and then the meeting has finished. `examples/may-fail-missing.muro` has no failure arm, so the meeting is refused and the declaration is not given a verdict. `examples/may-fail-control.muro` does not mark the task. The same formula holds in 3 reachable states, 3 transitions, on the report path alone, and `task dead` is false on every configuration. `examples/may-fail-send.muro` sends before the receive. The send has no failure arm. The formula holds in 12 reachable states, 16 transitions.

A meeting that does not mark a party keeps the graph this page has described so far. `examples/temporal.muro` keeps its counts. The development in `agda/Muro/Temporal.agda` is that graph. Crash-stop progress of a finite meeting is `fail-nostuck` for a buffer and `meet-fail-nostuck` at the rendezvous, each taking `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and acceptance of the erased pair (`kind (check (init k (erase P) (erase Q))) ≡ is-yes` for a buffer, `Sync.decide (erase P) (erase Q) ≡ Sync.yes m` at the rendezvous). `meet-fail-direct` takes `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and `MeetsF none none P Q`, and says every configuration reachable by `_↣_` from `initS mL₀ mR₀ P Q` is `FinalS` or takes a step. `MeetsF` carries each failure arm on the receive, and the continuation is the success continuation. `to-meet` and `from-meet` say `MeetsF σ τ P Q` if and only if `Meetsρ σ τ (erase P) (erase Q)`. `from-decide` reads `Sync.decide (erase P) (erase Q) ≡ Sync.yes m` as `MeetsF`. The buffered theorem stays `fail-nostuck`. `lib/muro/meet.ex` steps the success continuation of a receive and is a mirror, tested, not proved equal to `MeetsF`. `rec` is outside this fragment. A reason payload is outside `ArmsOk`. `always`, `eventually`, `leads_to`, and `role dead` on the crash graph stay Elixir model checking. `fail-noreception` takes `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, `kind (check (init k (erase P) (erase Q))) ≡ is-yes`, a configuration `d` reachable by `_⇝_` from `initF k mL₀ mR₀ P Q`, and `deadL d ≡ false` and `deadR d ≡ false`, and says `classify` of the erasure of `d` is not a reception fault. Without those two premises the claim is false: `unrestricted-noreception-false` is a counterexample in which a party has stopped and a drop leaves a head the receiver does not name, and that configuration still steps. `agda/Muro/Temporal.agda` and `agda/Muro/AsyncRec.agda` stay the meeting that does not mark a party.

## A keyed family

A family is spec. It names one buffered meeting and one closed kind, and one rule for each constructor of that kind. A family may instead range over a choreography, with no kind and no rule: [A family of a choreography](#a-family-of-a-choreography). The state machine emits one dispatcher for a family that checks. `resolved` drops the instance. A family marked `may revert` keeps the row, and the dispatcher has `revert`. The family child has `finish`. `:resolve` drops the instance, and on a family marked `may revert` it keeps the row the way `resolved` does. `:rerun` keeps it unresolved, and a later `:resolve` drops it, or keeps it when the family is marked. There is no bound on reruns. Each end of the meeting has `finish` too. When one family uses that end, it is the same outcome. When two families share the end, that call names `finish` on the family child and does not resolve. The dispatcher's `check_trace` replays that end together with `arrive`, `resolved`, `rerun`, `withdraw`, and, on a family marked `may revert`, `revert`. Every other emitter skips the family. It adds nothing to a term. The dispatcher is [State machines](fsm.md#a-keyed-family).

```
family slots : slot per key of Event
  init never held
  signal held while earlier unresolved
```

`slots` is the family. `slot` is the meeting. `Event` is the kind. `may redeliver` may follow the kind, before the rules, and it widens the graph this check walks. `may revert` may follow the kind in either order with that mark. It keeps a resolved phase on this graph and adds a step back to a fresh run of the meeting. `init never held` opens that kind when the instance arrives. `signal held while earlier unresolved` opens it when no earlier arrived instance of its key is unresolved. An instance that has not arrived is not unresolved. `command held while any unresolved` opens that kind when no other instance of its key is open. The instance does not hold itself. A held instance is not open, so it does not hold another. An instance that has not arrived is not open. When several of those instances could open, the dispatcher opens the least creation index. The graph allows any one of them to open, and it does not leave two of the same key open together. A release that also opens an instance of another kind leaves the `any` rows held. A constructor with no rule is refused. There is no default rule.

A rule may name constructors of the kind. `worker held while front unresolved` is held while any arrived `front` of its key is unresolved, open or held. No arrived `front` is not a hold, so the worker opens. `worker held until front resolved` stays held until at least one `front` of its key has arrived and resolved. No arrived `front` keeps it held. One resolved `front` releases it: a second `front` that is still open or held does not keep the wait. A comma lists kinds, `held until front resolved, schema resolved`. A finished constructor rule on a family marked `may revert` may end `, never reverted`. The family graph then has no revert edge for that constructor. `revert` of a resolved row of that kind is `{:error, {:one_way, id}}`, before `{:error, {:held_by, ids}}`. Repeating `held` mixes the two, and the same kind may appear in both: `held until front resolved, held while front unresolved`. `while earlier` and `while any` are the older rules, so a constructor spelled `earlier` or `any` is not a `while` target. It is an `until` constructor: `held until earlier resolved`, `held until any resolved`. A constructor spelled `until` or `while` is a kind in the other form. The decision is the rows known when the instance opens, and again when a release considers a held row. An instance that has opened stays open when a later instance of a listed kind arrives. `withdraw` removes a held row and does not record a kind, so it does not satisfy `held until`. A resolved instance that has departed still does, until `drop_key` deletes that key's facts. `skip` leaves the facts in place. `skip_below` leaves them in place, and on a family marked `may revert` it drops a fact when it prunes the last resolved row of that key and kind. Reverting that last resolved row drops the fact the same way, so a later `until` waiter is held again. A named kind that is not a constructor is `<name> is not a constructor of <kind>`, at that kind's token. A cycle is refused at the closing edge: `front held while front unresolved` and `front held until front resolved` are `hold cycle front, front`. A two-kind cycle is `hold cycle front, worker, front`. Both forms are edges. `never held`, `held while earlier unresolved`, and `held while any unresolved` are not.

`withdraw` drops a held instance. The meeting does not run. On the graph that instance becomes withdrawn: neither unresolved nor resolved, so it stops blocking `while`, `earlier`, and `any`, and it does not witness `until` or `some_resolved`. A withdrawn instance is known, so the universal `resolved k kind` is false while that instance is one that counts. A second withdraw is `{:error, {:resolved, id}}`. A running instance is `{:error, {:opened, id}}`. An absent id is `{:error, {:unknown, id}}`. The step is not one of the counted runs: a held signal is still opened by the script, and `examples/keyed-slots.muro` keeps its count. The dispatcher returns the instances that release does, the same list `resolved` returns. An open id, an id that has already left, and an id the child never returned are refused. `resolved` of an id that has left is still unknown. The dispatcher also keeps, per key, the departed prefix and gap set in [State machines](fsm.md#a-keyed-family). `arrive` of a creation index that has left is `{:error, {:departed, key, index}}`. An earlier index that has not arrived is still a first arrival after a later index of the same key has left. `check_trace` takes `{:withdraw, id}`, `{:skip, key, index}`, `{:drop, key}`, `{:skip_below, index}`, and, on a family marked `may revert`, `{:revert, id}` on that same rule. `skip_below` raises one floor for every key. An arrival at or below that floor is the departed refusal, including a first arrival. The call is the host's promise that nothing at or below the index arrives again. A live row at or below the floor stays live. Memory above the floor is the departures the floor has not yet covered, as [State machines](fsm.md#a-keyed-family) states. A later held instance releases as it does after `resolved`.

The kind is a declared data type whose constructors are all nullary, the same restriction `forall` uses. `Bit` is refused as `unknown data type Bit`. A constructor with a field is `family over <name> is not a closed kind`.

The meeting is buffered, and it checks. An unknown meeting is `unknown meeting <name>`. A meeting that does not check is `skipped because <name> does not check`. A rendezvous is `family needs a buffered meeting`.

`family`, `per`, `key`, and `of` are keywords only in `family name :`. `never`, `while`, `earlier`, `any`, `until`, `unresolved`, and `reverted` are keywords only on a rule. `reverted` is a keyword only in `, never reverted`. `def reverted : run Nat := 0` is a definition. `any` is also the keyword on the right of a `scheme`. `held` is a keyword on a rule and in the atom below. `earlier_resolved` and `some_resolved` are keywords in those atoms. Outside that form they are identifiers, so `def family : run Nat := 0`, `def held : run Nat := 0`, `def any : run Nat := 0`, `def until : run Nat := 0`, `def earlier_resolved : run Nat := 0`, and `def some_resolved : run Nat := 0` are definitions, and a constructor may be named `family`.

A retry is the same instance, run again, and it stays unresolved. The check allows one rerun, taken while the marked party has stopped and the server has not reached `done` or `stop`. The next such stop gives the instance up. Giving up counts as resolved for the rule and for `resolved`, and it is not delivered: the server did not reach `done`. A later `signal` then opens. `no-overtake` holds on that run, and the signal is still lost.

A server that has reached `stop`, with nothing left queued, stays in that meeting. The instance is unresolved. A `signal` held behind it stays held. The check does not retry out of that ending.

A second `init` of a key is never held. It opens at once, on the same meeting. The check does not add a report for it. A `signal` is held behind every earlier unresolved instance of its key that the family already knows. An unresolved `init` is one of those, and so is an earlier unresolved `signal`.

A `signal` with no earlier unresolved instance of its key opens at once. There is no `dropped` outcome. The signal runs the meeting the family names, and that run is its report. In `examples/keyed-slots.muro` the meeting still exchanges `ok`.

Arrival is one step, and it carries the creation index. The step opens the instance, or holds it. Instances of one key need not arrive in creation order. An earlier index can arrive after a later one has opened. The guarantee is the instances known when the signal opened.

The key in the check is the workflow, and the dispatcher uses that same key. The host compares it with `==`. That reading holds at least every instance the server holds, so a verdict on it is sound for the server. The dispatcher holds slightly more, across runs of one workflow. That is accepted. The check does not split a key by run.

A temporal declaration may name the family:

```
temporal no-overtake : slots :=
  forall (k : key). always ((opened k signal) implies (resolved k init))
temporal no-starve : slots :=
  forall (k : key). (held k signal) leads_to (opened k signal)
```

`no-overtake` says that every counting `init` of the key is resolved, and there may be none. A `signal` that opens before any `init` is known does not refute it. The hold line is the stronger guard. It does not say that an opened `signal` has an `init`, and it does not say that every earlier instance is resolved. `opened`, `held`, `resolved`, `earlier_resolved`, and `some_resolved` each take two names: a key, then a constructor. `opened <step>` and `resolved <step>` take one name, a `for every key` step. `member k` takes the key. The constructor is a name written in the formula, not a bound variable, and there is no binder for one instance. `resolved k signal` is one atom for every `signal` of that key, including the `signal` that has just opened, and that `signal` is not resolved on the step it opens. `earlier_resolved k command` holds when, for every running instance of that key and constructor, every earlier instance of the same key and constructor that was known when this one opened is resolved. The opening instance is not earlier than itself. An earlier instance that arrives later does not refute the atom while this opening runs. When nothing of that key and constructor is running, the atom holds. Giving up counts as resolved. The stronger rule is still the one on the family line: a `signal` stays held while any earlier arrived instance of its key is unresolved, and an earlier `signal` is one of those instances.

An instance counts for `resolved` when it is known, unless some other running instance of the same key opened before this one was known. A late `init`, still running, does not refute `no-overtake` while that earlier `signal` is open. The graph contains that state. `resolved` there is not "delivered". A `signal` running while its `init` is still absent is in the graph too, and `resolved k init` holds there because no `init` counts.

`forall (k : key)` binds `k` as a key. That sort is `key` even when a data type of the same name is in the book. A `forall` over any other type is `forall over <name> is not a key`, including `Bit`, `Nat`, and the kind. The checker decides `always`, `eventually`, and `leads_to` on the family graph. `no-starve` is that `leads_to`. An ill-formed formula does not build the graph. A formula over a family that does not check is `skipped because <family> does not check`, and the formula is not walked. There is no fairness clause. A refusal is a lasso: the path to the cycle, then `then forever`, then the state that cycle returns to.

`opened`, `held`, `resolved`, `earlier_resolved`, and `some_resolved` written on a meeting are `<atom> names an instance of a family`. `forall (k : key)` on a meeting is `forall over key ranges over an open type` when no data type is named `key`. A key that is not bound is `unbound key <name>`. A constructor the kind does not have is `<name> is not a constructor of <kind>`. A proposition other than these atoms is `a family formula names opened, held, resolved, earlier_resolved, some_resolved, or member`. `some_resolved k front` holds when at least one `front` of `k` has resolved. It is false when none have, including when none have arrived. Giving up counts. `resolved k front` stays the universal reading and holds when no `front` counts. `some_resolved` does not double the script.

A family may name a step that is not a constructor. `publish once, held until drained resolved for every key` is that step. The comma is required, and the name after `until` is one constructor. `doc "…"` may follow `once` before the comma, and it may follow a constructor's type. The string is one line: LF, CR, U+0085, U+2028, and U+2029 are refused raw and as any `\u{…}` spelling. It is not interpolated. The checker ignores it. The outline keeps it. The step's own name is not a constructor, and it is not a `while` target. Another rule may say `cleanup held until publish resolved`. That wait is met when the step has resolved. Opening it does not release the waiter. `opened publish` is the open phase. `resolved publish` is the one resolved instance, and it is false until then. `opened publish` written on a constructor is `opened publish names a constructor of Step; it needs a key`. A name that is neither a constructor nor such a step is `<name> is not a once step`. `member k` is membership. Before the host closes the set, a key is a member once it has arrived and has not been dropped. After the close the set is fixed. On a family with no such step, `member k` means some instance of that key is not absent. `forall (k : key)` outside the formula is how a safety formula says every key. The formula does not contain `forall`. The checker owes one obligation for each such step: the step is held, or the key set is closed and every member has `some_resolved` of the named kind. An empty member set makes the second half true. The obligation is discharged by `Muro.Family.Unified.once-every-obligation` without a search, and there is no failure line for it. `examples/keyed-publish.muro` prints `publish: once, held until drained resolved for every key`, then `publish: an empty closed set opens it`, then `publish: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)`, and `temporal publish-after-drain: holds by the hold rule (Muro.Family.Unified.once-every-open)`. The formula is `forall (k : key). always (((opened publish) and (member k)) implies (some_resolved k drained))`. The same formula where `publish` is a constructor is refused. There is no reopen.

A once step may have no hold: `released once`, or `released once doc "the library change is merged and published"`. It is one step for the family, open from the start, and it does not wait for the key set to close. A per-key rule names it the same way, `worker held until registry resolved, front resolved, released resolved`, and that wait is met when `released` has resolved. `opened released` and `resolved released` name it in a formula. `mix muro.check` prints `released: once, open from the start` and owes no obligation for it. On the family graph it is one slot, not one instance per key. It adds `released resolves` and nothing else: it does not freeze `drop_key`, and a family whose only once steps have no hold has no close step. On a family marked `may revert` a resolved one may revert to open. That step is refused while an instance of any key whose rule waits `until` it is open or resolved, so `forall (k : key). always ((opened k worker) implies (resolved released))` holds. `released once, never reverted` removes that step, and needs `may revert`. A held once step may not name it in its `until`: `released is a once step`. A `while` that names it is `released is a once step; while names a constructor`. `released once held until …` with no comma is the held form missing it. `--backend go` emits both kinds of once step in the keyed-family dispatcher. A family whose only once steps have no hold has `ResolveOnce` and keeps `DropKey(key) error`. `CloseKeys`, `WaitingOnce`, and `DropKey(key) ([]Released, error)` are emitted when the family has a held `for every key` step. See Go.

`opened done` stays the role atom. The next word is `done`, `stopped`, `dead`, `at`, or `has`.

The worked book is `examples/keyed-slots.muro`. It writes `no-overtake` and `no-starve`. The failure arm is `done`, so a dying task resolves the instance and a held signal can open. `mix muro.check` prints

```
family slots: slot per key of Event
temporal no-overtake: holds in 171649 reachable states, 729184 transitions
no-overtake: depends on script instance count (resolved init has 1 instance on key a and 1 instance on key b)
temporal no-starve: holds in 171649 reachable states, 729184 transitions
```

That count is a model hypothesis, not data-independence. The script is fixed and a retry happens once. The checker builds the graph once for the family. That search is the cost of the check. Both lines are that same search. This is an Elixir check of the generated dispatcher on the fixed script. The hold rule is proved for any number of keys in [The hold rule](#the-hold-rule). This count is not that proof, and it is not data-independence.

`examples/keyed-commands.muro` opens the commands of a key in creation order. The rule is `command held while earlier unresolved`. The formula is `always ((opened k command) implies (earlier_resolved k command))`. `mix muro.check` prints `temporal earlier-first: holds in 370 reachable states, 835 transitions`. Replacing the atom with `resolved k command` refuses the formula: the command that has just opened is one of the instances `resolved` counts, and it is not resolved on that step. Replacing the rule with `command never held` refuses it too: the script then has an earlier command, that command is known when the next one opens, and it is still running. The formula is not one command at a time. An older command that arrives late is not known to a newer command that opened before it, so the older one opens beside the running newer one. `held while any unresolved` keeps two commands of a key from running together. `agda/Muro/Temporal.agda` is unchanged.

`examples/keyed-release.muro` is a release order. `front` and `schema` are `never held`, so they can be open together. `worker` is `held until front resolved, schema resolved`. `cleanup` is `held until worker resolved`. The formulas are `always ((opened k worker) implies (some_resolved k front))`, the same for `schema`, and `always ((opened k cleanup) implies (some_resolved k worker))`. `mix muro.check` discharges each directly by Lemma 1 (`holds by the hold rule (Muro.Family.Unified.until-open)`) without building a family graph. Replacing the worker rule with `held while front unresolved` no longer matches that lemma and is refused by the search: the worker opens while `front` is still absent.

`examples/keyed-rollback.muro` is that release with `may revert` and one `until` edge, `worker held until front resolved, never reverted`. The formulas are `always ((some_resolved k worker) implies (resolved k front))`, `always ((some_resolved k worker) implies (some_resolved k front))`, and `always ((some_resolved k worker) implies (always (some_resolved k worker)))`. A family proposition may nest `always`. `P implies always Q` is the same proposition as `P implies (always Q)`. `always` binds like `not`, so `always P and Q` is `(always P) and Q` and `always (P and Q)` is the wide form. `eventually`, `leads_to`, and `forall` nested inside a proposition stay a parse error, and a meeting still refuses a nested temporal operator. `mix muro.check` prints

```
family rollout: slot per key of Step may revert
temporal front-before-worker: holds in 247 reachable states, 543 transitions
front-before-worker: depends on script instance count (resolved front has 1 instance on key a and 1 instance on key b)
temporal some-front-before-worker: holds by the hold rule (Muro.Family.Unified.until-resolved)
temporal worker-stays: holds in 247 reachable states, 543 transitions
```

`some-front-before-worker` is discharged by Lemma 1 (`Muro.Family.Unified.until-resolved`) for any number of keys and instances. `front-before-worker` is not discharged by a lemma and stays on the search: the rule `worker held until front resolved` only requires one resolved `front`, not every `front`, so a second `front` arriving after `worker` opens falsifies universal `resolved k front`. Because the fixed script gives `front` only one instance on each of key `a` and key `b`, the checker prints `front-before-worker: depends on script instance count (resolved front has 1 instance on key a and 1 instance on key b)` instead of reporting the verdict as unconditional.

`resolved k worker` is true when no worker of that key counts, including when none has arrived, so that atom cannot be the antecedent. The checker refuses it on a run whose worker is still absent. `some_resolved` is the fact that a worker has resolved. The mirror hold rule refuses a revert of `front` while a same-key `worker` is open or resolved. An open worker still blocks, because revert puts the row back to open. A held worker does not block, and the revert does not change that worker's phase. The same book asked of `Muro.Family.Graph.prepare/3` with `revert: :free` drops the guard. That option is not a line of the book. The free graph has 499 reachable states and 1313 transitions. `worker` has no revert edge on that graph either, and `front` still does. `always ((some_resolved a worker) implies (resolved a front))` fails after `a front 0 opens, a front 0 task put ok, a front 0 server get (r : Report), a front 0 resolves, a worker 1 opens, a front 0 reverts, a worker 1 task put ok, a worker 1 server get (r : Report), a worker 1 resolves`, where `a front 0` is running and `a worker 1` is resolved. A second path on that graph reverts `a front 0` while `a worker 1` is already resolved: `a front 0` opens, exchanges `ok`, resolves, `a worker 1` opens, exchanges `ok`, resolves, and `a front 0` reverts. The mirror graph has no such edge. A formula cannot rely on the mark.

The same script with `fail stop` refuses `no-starve`. The task dies, the server takes `fail stop`, and both signals of key `a` stay held. Key `b` opens, exchanges `ok`, and resolves while `a` is blocked. The family then stutters:

```
(held a signal) leads_to (opened a signal) fails in slots after a init 0 opens, a signal 1 held, a init 0 task died, a init 0 server fail stop, a signal 2 held, b init 0 opens, b init 0 task put ok, b init 0 server get (r : Report), b init 0 resolves; then forever: the family has finished: a init 0: running; a signal 1: held; a signal 2: held; b init 0: resolved
```

The words after the stutter are that cycle's state. `a signal` is held there, and the cycle does not open it. That run is the counterexample. It is the same Elixir check, not a proof.

The same book with `signal never held` in place of `signal held while earlier unresolved` is refused. Deleting the rule outright is `no rule for signal`. The shortest path is `a init 0 opens, a signal 1 opens`, and `a init 0` is still running. That `signal` is creation index 1.

The script is fixed. For each constructor, in declaration order, key `a` has one instance, or two when its rule is `held while earlier unresolved` or `held while any unresolved`, and also when a formula names `earlier_resolved` of that constructor. One instance would make that atom vacuous. Key `b` has one instance of the first constructor. On this book key `a` is `init`, then `signal`, then `signal`, and key `b` is `init`. The creation index is the position in that key's script. Keys are interchangeable, and a rule reads only whether two instances have the same key. The meeting steps, the one retry, and give-up are a model of this script, stated in [Limits](limits.md#a-keyed-family). A violation of the known-at-open reading of `held while earlier unresolved`, at any size, is already a violation on one key and two instances of the script. `held while any unresolved` and `withdraw` shrink to one key and two instances as well, and that pair is not always this script. The bound is [The hold rule](#the-hold-rule). The script is not in the book. The check of the book formulas is the Elixir graph. It is not a theorem of `agda/Muro/Temporal.agda`, and that module is unchanged.

### A smaller model for each formula

Every held `for every key` obligation is discharged by `Muro.Family.Unified.once-every-obligation` without a search, under either `--family-search`. By default (`--family-search cone`), `muro check` first checks whether a keyed-family `always` formula matches one of the proved hold-rule lemmas in `agda/Muro/Family/Unified.agda` ([The hold rule](#the-hold-rule)). Any remaining `always` formula over a keyed family is decided on a smaller model built for that formula. `--family-search full` selects one search of the whole script for every non-lemma formula. The smaller model keeps the constructors and once steps the formula names. It keeps the kind a kept `for every key` step waits on, and when the formula says `member k`, it keeps every `for every key` step. The other instances are dropped. A kept rule that names a dropped kind or step in `while` or `until` stops naming it, so a kept instance can open earlier than in the full search. Such an instance may also arrive held, as it may in the full search. `earlier` and `any` on a key with a dropped instance are read the same way. A dropped instance's arrival is kept as one step that makes its key a member while the key set is open. A dropped instance does not keep its key from being dropped, and a dropped resolve or give-up is matched by a seal step when the key set is closed.

Soundness of this smaller-model reduction is proved in `agda/Muro/Family/Cone.agda` (`--safe --without-K`) over the unified keyed-family step relation in `agda/Muro/Family/Unified.agda`: `sim-init`, `sim-step`, and `sim-reach` show every full step maps to zero or one cone step preserving `Sim`, `sim-row-count` and `sim-shrink` show the cone state keeps only rows of kept kinds (`length (rows c) ≤ length (rows s)`), `sim-sat` shows every proposition over the cone atoms agrees on related states, and `cone-always-sound` (and `cone-always-sound-unbounded`) and `cone-obligation-sound` (and `cone-obligation-sound-unbounded`) transfer `always` formulas and `for every key` obligations from the cone model back to the full family. What remains trusted is that the Elixir graph (`lib/muro/family/graph.ex`) mirrors `Muro.Family.Unified` and `Muro.Family.Cone`, along with the fixed instance script and meeting internals. When a formula is decided on its smaller model, the line is `temporal <name>: holds in N reachable states of its smaller model, M transitions`. That count is the smaller model, not the script.

A formula that does not hold on its smaller model may still hold: the model has more runs. Its counterexample is not printed. The formula is decided on the full search, which `--max-states` still bounds, and that verdict and that count are printed. A formula is decided on the full search, without a smaller model, when it names `resolved k kind`, which reads every kind of the key, when it nests `always`, when it says `member k` on a family with no `for every key` step, when the family is narrowed by `in order` or `dense`, and when the smaller model would keep the whole script. `eventually` and `leads_to` always use the full search. Each `for every key` step is `once, held until <kind> resolved for every key`, so its obligation is Lemma 4 and is discharged without a search. A book with many formulas, each on a different smaller model, can take longer than one full search. One search is kept in memory at a time: building the next smaller model, or the full search, drops the one before. Once the full search of a family is built and fits under `--max-states`, the later formulas of that family are decided on it, without another smaller model. A smaller model that did not show its formula is not built again for a later formula.

An expand and contract schema migration, one key per shard, is a family whose full search passes 1,000,000 states. `expand` waits for the migration tool, `dual_write` and `backfill` both wait for `expand`, `compare` joins them, and the chain runs on to `contract`. `drop_legacy` runs once every shard has contracted. With the `deploy` meeting of `examples/keyed-publish.muro`:

```
data Step : Type where
  expand : Step
  dual_write : Step
  backfill : Step
  compare : Step
  read_new : Step
  stop_old_writes : Step
  contract : Step

family migration : deploy per key of Step may revert
  migrator_shipped once, never reverted
  reader_shipped once, never reverted
  expand held until migrator_shipped resolved
  dual_write held until expand resolved
  backfill held until expand resolved
  compare held until backfill resolved, dual_write resolved
  read_new held until compare resolved, reader_shipped resolved
  stop_old_writes held until read_new resolved
  contract held until stop_old_writes resolved
  drop_legacy once, held until contract resolved for every key

temporal expand-after-migrator : migration :=
  forall (k : key). always ((opened k expand) implies (resolved migrator_shipped))
temporal backfill-after-expand : migration :=
  forall (k : key). always ((opened k backfill) implies (some_resolved k expand))
temporal compare-after-dual-write : migration :=
  forall (k : key). always ((opened k compare) implies (some_resolved k dual_write))
temporal read-new-after-reader : migration :=
  forall (k : key). always ((opened k read_new) implies (resolved reader_shipped))
temporal contract-after-stop : migration :=
  forall (k : key). always ((opened k contract) implies (some_resolved k stop_old_writes))
temporal drop-legacy-after-every-contract : migration :=
  forall (k : key). always (((opened drop_legacy) and (member k)) implies (some_resolved k contract))
```

All six declarations and `drop_legacy`'s `for every key` obligation match the proved lemmas in `agda/Muro/Family/Unified.agda` (`until-once-open`, `until-open`, `once-every-open`, and `once-every-obligation`), so `muro check` accepts the whole book with zero family search, even under `--family-search full` and `--max-states 1`. A non-lemma `always` formula added to the same family, such as `always ((opened k compare) implies ((some_resolved k backfill) and (some_resolved k dual_write)))`, exceeds `--max-states` under `--family-search full` and is decided on its smaller model by default under `--family-search cone`.

## The hold rule

`agda/Muro/Family.agda` (`--safe --without-K`) is the hold rule, for any number of keys and any number of instances. The first half is `held while earlier unresolved`. `init` opens on arrival. `signal` is held while an earlier instance of its key is still in the state. A resolved instance leaves. Arrival opens or holds. Resolve drops an opened instance and opens every held `signal` of that key which no longer has an earlier live instance. Rerun leaves an opened instance as it is. There is no bound on reruns.

The reading is the instances known when the signal opened. An opened `signal` of key `k` has every earlier instance of `k` that had already arrived resolved. An instance that arrives later can still be live beside it, including one with a smaller creation index. The signal opened when nothing earlier was unresolved.

Whether an instance is held depends only on the instances of its own key, so a property of one key is a property of that key alone. A held `signal` has an earlier live instance of its key. The one with the least creation index is opened, and the wait descends on that index. The resolve that clears the last earlier instance opens the signal in that same step. The host is not obliged to resolve. This is separate from `(held k signal) leads_to (opened k signal)`. That formula is the family graph, and the same script with `fail stop` refuses it.

The same development states an arbitrary table of rules. A kind is never held, held while an earlier instance of its key is unresolved, or held while any other instance of its key is open. The last of those is `held while any unresolved`. The instance does not hold itself. A held instance is not open, so it does not hold another. At most one opened instance of that rule is live for a key. When a release can also open an instance held behind an earlier one, the instances held by any open one stay held. When only those instances can open, the least creation index opens, and the same index keeps the smaller id. One family may use both rules. An opened instance under `held while earlier unresolved` still has every earlier instance of its key, known when it opened, resolved.

`earlier_resolved` is that same reading for one key and one kind. For every opened instance of that key and kind, every earlier instance of the same key and kind that was known when this one opened is resolved. The opening instance is not earlier than itself. An instance that arrives later does not refute it. It holds for `held while earlier unresolved` and for `held while any unresolved`, including a family that uses one rule on one kind and the other rule on another. It does not hold for a kind that is never held: an opened instance of that kind can sit beside an earlier live instance of the same kind, and the invariant still holds. Giving up counts as resolved on the family graph. In this proof a resolved instance has left the state, which is the same fact for the instances that remain.

A held instance, under either rule, has some opened instance of its key. Under `held while any unresolved` that opened instance is the one holding it, and it may have a larger creation index. Under `held while earlier unresolved` the earlier instance may itself be held, and the creation index descends until an opened instance. The step that resolves that opened instance shortens the key, and the held id is still there. The host is not obliged to take the step. On a key whose held instances are all under `held while earlier unresolved`, the least earlier instance is opened, which is the fact above. A later arrival of a kind that is never held can open beside them, so this is not a bound on a trace that keeps arriving.

`withdraw` drops a held instance and runs the same release as `resolve`. An opened id is refused. An id below the counter that is not live has left, and withdrawing it again is refused as already resolved. Resolving that same id is still unknown. The id does not return. Once it has left, the decision for every other instance is the decision on the rows that remain, so a withdrawn id does not keep a later instance of its key held. The departed prefix, the gap set, and the floor are the dispatcher's memory of host creation indices. They are not a field of this proof. `Muro.Family.Step.arrive` refuses an index that memory records, including an index at or below the floor. Agda `arriveTo` accepts an index that is absent from the live rows. That acceptance is the later first arrival of an earlier index. The floor, like the departed guard, only refuses arrivals, so it removes runs and never adds one. `no-overtake` and the hold rules still hold with the floor in place, which is why the family-graph counts do not change.

A state that breaks the known-at-open reading, or that has two opened instances of `held while any unresolved` on one key, is already one key and two instances. One instance is not a violation. Three are not required. `withdraw` adds no third shape. Renaming that pair onto the script this graph explores for key `a`, `init` at 0 before `signal` at 1, or `signal` at 1 before `signal` at 2, holds when the opened instance is under `held while earlier unresolved` and the earlier instance is never held or under that same rule. Two opened instances of `held while any unresolved` do not land on that script. An overtake whose earlier instance is under `held while any unresolved` does not either. Key `b` is one `init` and cannot witness the first pair.

The 171649 reachable states and 729184 transitions, and the 370 states and 835 transitions of `examples/keyed-commands.muro`, stay the check of the generated dispatcher on the fixed script, with one retry and then give-up. They are a regression check of that program. They are not this proof, and they are not a bound on it. The generator that writes the dispatcher, the meeting steps, the retry, give-up, `fail stop`, and the book atom `resolved k init` stay outside the proof. `agda/Muro/Temporal.agda` is unchanged. A bug in a meeting does not shrink to those two instances.

`NamedHold` in `agda/Muro/Family.agda` is `held while <kind> unresolved` and `held until <kind> resolved`, for any number of keys. Kinds are numbers. A dependency gives each kind a rank that descends along both lists, so a cycle cannot be built. `no-overtake` says an opened row's `while` kinds had no live row of that kind and key born at or before the open, and each `until` kind has a fact. `arriveN-inv`, `resolve-inv`, and `withdraw-inv` preserve it. `withdraw-facts` adds no fact. `release-records` records the kind on resolve. `unblocked-min` says a least-rank held row is not blocked when its `until` facts are in and every in-window `while` row of its key is itself held. That `while` premise is that the witnesses are held. The rank then rules them out: a `while` witness would have a strictly smaller rank, and the least row has no held row of smaller rank. `NamedHold.Revert` uses a separate phase so a resolved row can stay. `revert-inv` puts that row back to open when no same-key open or resolved row lists its kind, and drops the fact when it was the last resolved row of that key and kind. `before-inv` is a resolved front and a resolved worker with the front fact. `guarded-keeps` leaves that state in place. `unguarded-breaks` is the same step with the guard off, and the worker's `until` fact is gone. The meeting graph, one retry then give-up, `fail stop`, the book atoms, the departed floor, `drop_key`, `skip`, the interaction with `held while any unresolved`, and agreement of the Elixir checker with this step off the invariant are not that proof. `waiting_on` is the dispatcher's reading of a held id. It is not a theorem.

`OnceEvery` in that file is `once, held until <kind> resolved for every key`. Keys are numbers. A member carries the fact that the named kind has resolved. The step opens when the set is closed and every member has the fact, and an empty list is vacuous. A new key is refused after the close. A key that is already a member is not. Dropping the last member without the fact, while the step is held, opens it. Dropping after the step has opened or resolved changes nothing. Revert clears a fact only while the step is held. `obligation` says an opened or resolved step is closed and every member has the fact. There is no reopen. A surface `doc` is erased before this proof, and `OnceEvery` does not name it. A once step with no hold is not in that proof. `Muro.Temporal` is unchanged.

`agda/Muro/Family/Unified.agda` (`--safe --without-K`) puts all of those operations on one state (`UState`) and one step relation (`Step`), for any number of keys, kinds, once steps, and instances, with or without `may revert`, `may redeliver`, and `never reverted`: `sArrive`, `sOpen`, `sMeet`, `sResolve`, `sGiveUp`, `sWithdraw`, `sRevert` (covering both restamping `openedAt` as `Muro.Family.Graph` does and preserving `openedAt` as `Muro.Family.Step` does), `sCloseKeys`, `sDropKey` (`Step.drop_key`), `sDropMember` (`Graph.drop_key`), `sResolveOnce`, `sRevertOnce`, `sRedeliver`, and `sStay`. `reach-inv` preserves `UnifiedInv` across every reachable state. From `UnifiedInv`, the module proves `fact-exact→` and `fact-exact←` (`facts s k kd ≡ true` iff `SomeResolved s k kd`), `once-fact-exact→` and `once-fact-exact←` (`onceFacts s o ≡ true` iff `ResolvedOnce s o`), and the book-formula lemmas over every reachable state:
- Lemma 1 (`until-open` and `until-resolved`): rule `A held until B resolved` implies `always ((opened k A) implies (some_resolved k B))` and `always ((some_resolved k A) implies (some_resolved k B))`.
- Lemma 2 (`until-once-open` and `until-once-resolved`): rule `A held until S resolved` (for any once step `S`, with or without `never reverted`) implies `always ((opened k A) implies (resolved S))` and `always ((some_resolved k A) implies (resolved S))`.
- Lemma 4 (`once-every-obligation`, `once-every-open`, and `once-every-resolved`): `S once, held until B resolved for every key` implies the built-in `for every key` obligation, `always (((opened S) and (member k)) implies (some_resolved k B))`, and `always (((resolved S) and (member k)) implies (some_resolved k B))`.

`muro check` matches those shapes directly from the family's rules and discharges them without running a family search, printing `temporal <name>: holds by the hold rule (<lemma>)` and `<step>: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)`. Formulas that do not match stay on the search; in particular, universal `resolved k B` (such as `front-before-worker` in `examples/keyed-rollback.muro`) is not discharged by a lemma. What remains trusted for lemma discharge is that `Muro.Family.Step` and `Muro.Family.Graph` follow `Muro.Family.Unified.Step`, the dispatcher generator (`lib/muro/emit/fsm.ex`), and the Elixir matcher (`Muro.Family.match_lemma/2`). Meeting steps, retries, and `fail stop` change family phases only through resolve and give-up, so they stay outside these lemmas.

`agda/Muro/Family/Cone.agda` (`--safe --without-K`) proves soundness of the smaller-model reduction (`--family-search cone`) over `Muro.Family.Unified`. Given a closed cut (`Cut fam`), `ConeStep` models the reduced family (`coneFam fam cut`) plus the three over-approximations (`cArriveHeld` for loose rules, `cGhost` for dropped-kind key arrivals, and `cSeal` for dropped-kind seal triggers). `sim-init`, `sim-step`, and `sim-reach` establish a forward simulation `Sim` from every full run to a cone run with `length (rows c) ≤ length (rows s)` (`sim-row-count`, `sim-shrink`). `sim-sat` proves every `ConeProp` (boolean connectives over `opened`, `held`, `some_resolved`, `earlier_resolved`, `opened_once`, `resolved_once`, and `member`) agrees on related states, yielding `cone-always-sound` (`cone-always-sound-unbounded`) and `cone-obligation-sound` (`cone-obligation-sound-unbounded`). Liveness (`eventually` and `leads_to`) is not preserved by stuttering simulations and stays on the full search. What remains trusted is that `Muro.Family.Graph` mirrors `Muro.Family.Unified` and `Muro.Family.Cone`, along with the fixed script and meeting internals.

The program that writes the dispatcher is not proved. `Muro.Family.Step` follows the proof. `hold_of` is `holdOf`. `blocked?` is `earlierBlocked?`. `any_blocked?` is `anyBlocked?` under `NoDupIx` and held subjects on release: Elixir takes `(rows, key, index)` and skips same-index rows, while Agda takes `(rs, k)` and counts `opened` rows; they need not agree off-invariant. `decide` is `decide` for a kind that is never held or held while an earlier instance is unresolved, and `decideMode` when the hold is `held while any unresolved`. `on_key` is `onKey`. `arrive` is `arriveTo` and `arriveMode`, plus the departed-index refusal, which is not `arriveTo`. `resolve` is `resolveTo` and `resolveMode`. `withdraw` is `withdrawTo` on the successful path; Elixir returns richer error atoms (`:resolved`, `:unknown`, `:opened`) while Agda returns `nothing`. `touch`, `rerun`, and `meet` are `touchTo` and `touchMode`. `no_overtake?` is `NoOvertake` and `NoOvertakeR`. `bad_open?` is `BadOpen`. Both check the `mearlier` shape only. The two-open-`many` case of `BadFamily` is `at_most_one_any?` (`AtMostOne`) and `ResolvedAny`. `held_blocked?` is `HeldBlocked`. A held instance of `held while any unresolved` need not have a smaller index, so `invariant?` does not ask for it. `at_most_one_any?` is `AtMostOne`. `earlier_resolved?` is `EarlierResolved`. `invariant?` is `RulesInv`. It is written to match those definitions. It is not extracted from them. The tests drive the generated `Events` and `Commands` modules against it, and the same walk for a family whose rule is `held while any unresolved` and for a family that uses both rules, including `{:withdraw, id}`. `check_trace` accepts a trace when every family step is that relation and every rerun, and every resolve that has started a session, lands on `done`. `{:withdraw, id}` does not read the session map. The done-session condition is the dispatcher's. It is not the Agda step. `:open` on the dispatcher is `opened` in the proof.

## A family of a choreography

A temporal declaration may name a family of a choreography, `family rollout : plan per key` ([Choreography](choreography.md#a-family-of-a-choreography)). The formula binds one key, `forall (k : key)`, and its atoms name an interaction or a choice label of the choreography:

```
temporal front-first : rollout :=
  forall (k : key). always ((done k (release -> worker : deploy)) implies (done k (front -> release : deployed)))
temporal published-first : rollout :=
  forall (k : key). always ((done k (release -> front : deploy)) implies (done k (registry -> release : published)))
temporal decided : rollout :=
  forall (k : key). (done k (worker -> release : deployed)) leads_to ((done k (release chooses keep)) or (done k (release chooses undo)))
```

`done k (a -> b : label)` holds once that message has happened in the run of key `k`, or in the shared preamble. The message is written as the choreography writes it, with the payload when it is not `Unit`. `done k (p chooses label)` holds once `p` has picked `label` for `k`. `done` is a keyword in this atom only when a key and `(` follow: `done done` stays the role atom. The alphabet is the interactions and choice labels of the choreography, which is finite. `true`, `false`, `not`, `and`, `or`, and `implies` combine atoms as on a meeting. `always`, `eventually`, and `leads_to` are the formulas. A proposition may nest `always`, and it binds like `not`. From the state where it is read, the operand holds on that state and on every state reachable from it, the same reading as on a keyed family.

The check is one key and the shared preamble. After the preamble the keys share nothing: each key's next step reads only its own position. The preamble is finite, and a global type has no recursion. So a run of one key, with the preamble before it, is what any key sees in a run of any number of keys, and the check is exact, not a model hypothesis. A run steps the key to the end of the global type and then stays there. There is no fairness between keys: a key that is never stepped again is not a run here.

`examples/release-rollout.muro` holds all three. Each line is the count of that one-key graph: the positions of the global type, and its interactions plus one self-loop at each end.

```
family rollout: plan per key
temporal front-first: holds in 13 reachable states, 14 transitions
```

A safety refusal is the breadth-first path, then the next interaction, or `end`. A step of the preamble is marked `(shared)`:

```
worker-first: always ((done k (release -> front : deploy)) implies (done k (worker -> release : deployed))) fails in rollout after release -> registry : publish (shared), registry -> release : published (shared), release -> front : deploy: next front -> release : deployed
```

An `eventually` or `leads_to` refusal is a path to an end on which the goal never holds, then `then forever: the key has finished: end`.

A refusal of the formula, with the declaration as position:

- a binder that is not `key`: `forall over <type> is not a key`; a second `forall (j : key)`: `a formula over a choreography family binds one key`;
- a key that is not bound: `unbound key <name>`;
- a message the choreography does not write: `<choreography> has no interaction <a -> b : label>`; a label no choice of that role has: `<choreography> has no choice <p chooses label>`;
- any other atom (`opened`, `held`, a role atom): `a formula over a choreography family names done <key> (<interaction>)`.

A family of a meeting refuses `done k (…)` with its own list of atoms. A formula over a meeting refuses it with `done names an interaction of a choreography family`. A formula over a family that does not check is `skipped because <family> does not check`. A family of a choreography has no contract, so `relies` is refused there.

## Fairness

`Satisfies`, `solo-bounded`, and `every-run-fair` cover meetings only. The book formulas of a keyed family, and of a family of a choreography, are checked in Elixir, and that check has no fairness filter. The hold rule is [The hold rule](#the-hold-rule).

`may redeliver` adds a self-loop on the family graph. `may revert` adds the step back to open under the mirror hold rule. Neither is a fairness premise, and a formula does not rely on either mark. The account is [State machines](fsm.md#an-external-contract).

There is no fairness filter and no `under fair` clause. `Satisfies` quantifies over every infinite run of a meeting, including a run that finishes and then stutters. A stretch of consecutive steps of one side has length at most `Φ` of that side, where `Φ` of the left at `c` is `(cap ∸ |l2r|) + |r2l|` and `Φ` of the right swaps the queues (`solo-bounded`). On a run that never finishes, the left side moves infinitely often and the right side moves infinitely often (`every-run-fair`). Those lemmas describe the meeting graph. They are not a premise the formula may assume. The statements are in [Limits](limits.md#what-is-proved-and-what-is-not). A fairness clause would be a parse error.

## A refusal

The position is the declaration. The formula is printed in surface syntax. The meeting names the two processes and the sessions they follow. A safety refusal is the shortest path, then the configuration:

```
drained: always (inbox hear-server is empty) fails in spin-wire (spin-client : spin, hear-server : hear) after spin-client put bytes: spin-client: put bytes; hear-server: get (f : Frame); l2r: [bytes]; r2l: []
```

A liveness refusal is the path to the cycle, then the cycle after `then forever`. The cycle is not copied onto that path. When the cycle begins at the start, there is no `after` list. `spin-wire` in `examples/async-meetings.muro` sends `bytes` on every turn, so `hear-server` does not finish. The path that enters the cycle and the cycle itself name the same two steps:

```
ends: eventually (hear-server done) fails in spin-wire (spin-client : spin, hear-server : hear) after spin-client put bytes, hear-server arm bytes; then forever: spin-client put bytes, hear-server arm bytes
```

A meeting that reaches `done` and then stutters refuses `eventually false` with `then forever: the meeting has finished`. A step is `put` with its literal, `get` with its binder, or `arm` with the constructor the match took. The configuration after a safety refusal prints the block, so a match still shows `get (f : Frame)` there.

## What the checker prints

After `Muro v…`, and before `All terms check. Design rule: evidence never becomes a run.`, one line per keyed family and one line per temporal declaration, in book order. A family of a choreography prints `family <name>: <choreography> per key`:

```
family slots: slot per key of Event
temporal echo-answered: holds in 8 reachable states, 8 transitions
```

A family marked `may redeliver` prints that mark on its line. The state count is the count of the unmarked family. The transition count is that count plus one per state. A family marked `may revert` prints `may revert` on the same line, after `may redeliver` when both marks are present. The pair is then the graph that keeps a resolved phase and the revert edges. On `examples/keyed-rollback.muro`, `some-front-before-worker` prints `holds by the hold rule (Muro.Family.Unified.until-resolved)`, while `front-before-worker` and `worker-stays` print 247 reachable states and 543 transitions. When a searched formula holds with a positive-polarity universal `resolved k B` atom where some key of the script has fewer than two instances of `B` and the atom is not guarded by `always ((opened k A) implies (resolved k B))` with a matching `held while B unresolved` rule, the checker prints `<name>: depends on script instance count (...)`, naming `B` and each such key with its count on the next line (as on `front-before-worker` in `examples/keyed-rollback.muro`). A formula discharged by a proved Agda lemma prints `temporal <name>: holds by the hold rule (<lemma>)`, and a `for every key` obligation discharged by Lemma 4 prints `<step>: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)`. Under the default `--family-search cone`, a non-lemma `always` formula decided on its smaller model prints `temporal <name>: holds in N reachable states of its smaller model, M transitions`. The `never reverted` trailer is not a line of its own. `may revert` is not a `depends on` line. A formula that says `relies` and a closed-list entry, and holds, prints a second line immediately after its count. The entry is `idempotent init`, `in order`, or `dense`:

```
family slots: wire per key of Event may redeliver
temporal plain: holds in N reachable states, M transitions
temporal waived: holds in N reachable states, M transitions
waived: depends on contract idempotent init
ordered: depends on contract in order
packed: depends on contract dense
```

`N` is the number of reachable states. With `may redeliver` and no narrowing contract, it is the same number the family has without the mark, and `M` counts one extra step on each of those states. `in order` and `dense` narrow the arrivals, so that pair is the narrowed graph, with or without `skip`. `plain` does not depend on a contract. `may redeliver` and `may revert` are not a `depends on` line. The account is [State machines](fsm.md#an-external-contract).

The family line names the meeting and the kind. It is not a count of states. A temporal line over a meeting counts that meeting: the distinct configurations reachable from its start, then the successor table, a left step, a right step, and the finish self-loop at a finished configuration. It is not the number of breadth-first parent links. Declarations of one meeting print the same pair, because the graph is built once. A temporal line over a family counts the family graph. That count is a model hypothesis, not data-independence: one retry, on the fixed script. It checks the generated dispatcher. The hold rule is [The hold rule](#the-hold-rule). The checker builds the graph once for the family, and that search is the cost of the check. The second count is that successor table: an arrival that opens or holds, a meeting step, a retry, a give-up, a resolve, a revert when the family is marked `may revert`, and one self-loop when no instance can move. Withdrawing a held instance is a host step and is not one of those edges. `always`, `eventually`, and `leads_to` declarations of one family print the same pair when they hold. A refusal replaces the counts, and the family line is not printed. A family liveness refusal appends the cycle state after the stutter. A book with no family and no temporal declaration prints the lines it printed before this page existed. A `conforms to` line from an imported package stays after the success sentence. `--fuel` does not change a temporal verdict. The meeting refusals listed in [Limits](limits.md) are unchanged. A family has its own list there.

Emit of a book is unchanged by appending a temporal declaration whose meeting checks. Elixir, the state-machine backend, C, Rust, and assembly print the same programs. The ExUnit backend embeds the book hash in `@muro_book`, so that one line changes with the book bytes and the suite body does not. A committed module's header records the same hash, and `mix muro.gen --check` reports the target stale until `mix muro.gen` rewrites the header. That is the rule for any edit of a book.

Appending a family leaves Elixir, C, Rust, Zig, JavaScript, assembly, OTP, `--node`, and ExUnit unchanged in that same way. The state machine emits a dispatcher beside the session children. See [State machines](fsm.md#a-keyed-family).

On a meeting the checker has accepted, `Decide.check` accepts a fragment formula exactly when every infinite run from the start satisfies it (`Satisfies`, under `NoStuck`; `check-sound`, `check-complete`). `always` is the proposition at every position. `eventually` is some later or present position on every run. `leads_to` is that implication at every position. A refusal is `Valid × ¬ Satisfies`: the breadth-first prefix, or the recorded cycle unrolled from the start, is a run that misses the formula. The same verdict is the source meeting's when `Frag` holds of both processes, both are `echoOk` and `muOk`, `graphOf` is `gok`, and `initS` is `just` (`check-yes`, `check-no`). `cex-source` is that run read at the source. A source step is a step of the graph (`sim-fwd`). Under the cursor `Hold`, a graph step other than the stutter is the source step (`sim-bwd`), and the source configuration is final exactly when the projected configuration is (`final-iff`). `SourceShape` says every source-reachable view is `Shape`. It holds exactly when `NoStuck` does (`source-safe-iff`), and `Satisfies` holds exactly when `SourceSatisfies` does (`transfer`), for `always`, `eventually`, and `leads_to`, under those hypotheses. `SourceSafe`, final or some step, is the weaker predicate. `inj-fwd` and `inj-bwd` in `Temporal/Finite.agda` are the two directions of an embedded finite step. `inj-bwd` takes an `Embed`, `Safe`, and a step other than the stutter. `safe→nostuck` takes `Frag (inj P)` and `Frag (inj Q)`, `graphOf ≡ gok g`, `initS ≡ just s0`, `echoOk` of both processes, and `Safe` of `Async.init k P Q`, and gives `NoStuck g`. `muOk` of the injection holds whenever `Frag` does. A meeting that marks a party `may fail` adds the steps in [A party may stop](#a-party-may-stop). Crash-stop progress of a finite meeting is `fail-nostuck` for a buffer and `meet-fail-nostuck` at the rendezvous, each taking `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and acceptance of the erased pair (`kind (check (init k (erase P) (erase Q))) ≡ is-yes` for a buffer, `Sync.decide (erase P) (erase Q) ≡ Sync.yes m` at the rendezvous). `meet-fail-direct` takes `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and `MeetsF none none P Q`, and says every configuration reachable by `_↣_` from `initS mL₀ mR₀ P Q` is `FinalS` or takes a step. `MeetsF` carries each failure arm on the receive, and the continuation is the success continuation. `to-meet` and `from-meet` say `MeetsF σ τ P Q` if and only if `Meetsρ σ τ (erase P) (erase Q)`. `from-decide` reads `Sync.decide (erase P) (erase Q) ≡ Sync.yes m` as `MeetsF`. The buffered theorem stays `fail-nostuck`. `lib/muro/meet.ex` steps the success continuation of a receive and is a mirror, tested, not proved equal to `MeetsF`. `rec` is outside this fragment. A reason payload is outside `ArmsOk`. `always`, `eventually`, `leads_to`, and `role dead` on the crash graph stay Elixir model checking. `fail-noreception` takes `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, `kind (check (init k (erase P) (erase Q))) ≡ is-yes`, a configuration `d` reachable by `_⇝_` from `initF k mL₀ mR₀ P Q`, and `deadL d ≡ false` and `deadR d ≡ false`, and says `classify` of the erasure of `d` is not a reception fault. Without those two premises the claim is false: `unrestricted-noreception-false` is a counterexample in which a party has stopped and a drop leaves a head the receiver does not name, and that configuration still steps. `agda/Muro/Temporal.agda` and `agda/Muro/AsyncRec.agda` stay the meeting that does not mark a party. `safe→nostuck` has the premises listed above, and `Safe` is one of them. `accept-nostuck` has acceptance as its only premise. Progress for that meeting is `accept-nostuck`, `accept-final-empty`, and `refuse-stuck`. Progress for a recursive meeting whose graph `decideR` accepts is `accept-nostuckʳ` and `accept-final-emptyʳ`. `check` refuses a cyclic successor before the search, and the compiled graph of that pair can still accept. Rendezvous progress is `meet-progress` and `accept-nostuck⇄`. `done` with `stop` finishes asynchronously and sits outside rendezvous `Finished`. A choreography of more than two roles is outside these three relations. Nothing in these modules is verified compilation.

The propositions, the refusals, and the theorems are listed in [Limits](limits.md). The grammar is in [Grammar](grammar.md).
