---
title: Examples
slug: examples
order: 17
summary: Every file in examples/ and what it is for.
---

# Examples

In brief: the files in the sections above Refused check with `mix muro.check path`. `examples/fill/add1.muro` is the input to `mix muro.fill` and its body is `?`. `examples/fill/add1.filled.muro` is the book that command writes, and that file checks. They are the worked book, not sketches. Prefer copying from here over inventing syntax. The files under Refused are what that command turns down.

Check one file:

```
mix muro.check examples/half_ok.muro
```

Check the built-in book (must match `half_ok.muro`):

```
mix muro.check
```

## half_ok.muro

The three modes in one book.

```
IsEven : Nat → Type                 -- spec
half   : Nat → Nat                  -- run
half_ok : (n : Nat) → IsEven n →    -- evidence
            plus (half n) (half n) ≡ n
```

Also defines `plus` (run) and `plus_suc` (evidence). Half of eight is four. Evidence is `match` + `refl` + `rewrite` + `matchEmpty`. Nothing here except `plus` and `half` is emitted.

See [The wall](wall.md), [Terms](language.md), [Identity](identity.md).

## ping.muro

An affine session. The protocol is spec. The process is evidence. Elixir, Zig, and assembly omit the session. C writes a step for the session. The actions are the ones the state machine takes, checked by a walk of at most 14 states and depth at most 6. Rust writes each end as a typed step in `pub mod muro__sessions`. `--backend otp` writes a GenServer for each process.

```
session ping := recv Nat (send Nat end)
conform pong : ping := get Nat (put 1 done)

session %1 ping-done := recv Nat (send Nat end)
conform pong-done : ping-done := get Nat (put 1 done)
```

`pong` receives a nat and sends `1`. `left-open` sends `0` and then abandons the channel. `untouched` abandons it before any action. `open-stop` is the same abandonment written `session %0`. `pong-done` is that protocol as `session %1`, and it finishes. `chosen` takes the first arm of an internal choice. `both` offers `done` and then `put 0 done`. A second send, a send where the protocol says receive, or an abandoned `%1` channel, is refused; those books live in `test/muro_session_test.exs`, so a program copies the form that checks.

See [Terms](language.md#session) and [Elixir](elixir.md#otp).

## dual.muro

The other end of a session. The protocol is spec. The process is evidence. Elixir, Zig, and assembly omit both. C writes a step for each end, checked by that same bounded walk. Rust writes each end as a typed step in `pub mod muro__sessions`.

```
session ping := recv Nat (send Nat end)
session back := dual ping
conform peer : back := put 1 (get Nat done)
```

`ping` receives a nat and then sends `1`. `back` is the other end, so `peer` sends `1` and then receives a nat. `forth` is `dual back`, and that is `ping` again. `reply` is the other end of `session %1 ping-done`, so it carries that mark and the process finishes. `offered` is the other end of a `choose`, and the process is a `cover`. `kept` is the run definition in the same file. `mix muro.emit examples/dual.muro` emits `kept`.

A value of a type the other end does not name, a mark other than the named session's mark, or a cycle of duals, is refused. Those books live in `test/muro_dual_test.exs`, so a program copies the form that checks.

See [Terms](language.md#session).

## meet.muro

Two processes on one session. The meeting is evidence. The run emitters omit it.

```
session ping := recv Nat (send Nat end)
session back := dual ping
conform pong : ping := get Nat (put 1 done)
conform peer : back := put 1 (get Nat done)
meet wire : pong with peer
```

`pong` receives a nat and sends `1`. `peer` is the other end, so it sends `1` and receives a nat. `wire` is the evidence that those two processes are that exchange. `arm` is a choice: `pick0 done` meets `cover done (get Nat done)`. `drop` is both ends abandoning after `0`. `box` sends a pair of a bit and a record `{x : Nat, y : Nat}`. That pair is a tuple, and the record is a map whose keys are `x` and `y`. `here` sends `(b0, {x = 0, y = 0})`. `far` sends `(b1, {x = 1, y = 2})` of that same type, and it meets `there`. `window` receives a window `w` and sends a nat `d` with `d ≤ w`. `window-server` sends the window back, which is that evidence. `window-wire` meets it with a client that grants `8`. `kept` is the run definition in the same file. `mix muro.emit examples/meet.muro` emits `kept`.

`mix muro.emit examples/meet.muro --backend otp` writes `meet_otp.ex`. `MeetOtp.wire/0` starts `pong` and `peer` as each other's peer. `arm` starts the choice. `drop` starts both ends abandoning after `0`. `wrapped` carries the pair. `window_wire` sends `8` and then `8` back. The evidence is not in the message. Each server talks to one peer. `Pong.start/1` still takes a peer pid supplied by the caller. See [Elixir](elixir.md#otp).

`mix muro.emit examples/meet.muro` prints `Meet`. `Meet.Ping` receives a nat and then sends one. See [State machines](fsm.md).

A process whose session is not the other end, or a payload type the two processes do not share, is refused. Those books live in `test/muro_meet_test.exs`, so a program copies the form that checks.

See [Terms](language.md#session).

## indexed.muro

A received bit selects the next action. The arm is the index. Elixir, Zig, and assembly omit the session. C writes a step for the session, checked by that same bounded walk. Rust writes each end as a typed step in `pub mod muro__sessions`.

```
session route := recv (b : Bit) on (send Nat end) (recv Nat end)
session route-back := dual route
conform server : route := get (b : Bit) on (put 1 done) (get (n : Nat) done)
conform client : route-back := put b0 (get (m : Nat) done)
meet wire : server with client
```

`route` receives a bit. `b0` continues by sending a nat, and `b1` continues by receiving a nat. `client` sends `b0` and then receives that nat. `client-one` sends `b1` and then `0`. `wire` and `wire-one` are the evidence that each pair takes the same arm. `echo-bit` binds the bit and sends it back on either arm. `ask` sends `b1` and receives that bit. `on` and `kept` are the run definitions in the same file. `mix muro.emit examples/indexed.muro` emits them.

`mix muro.emit examples/indexed.muro --backend otp` writes `indexed_otp.ex`. `IndexedOtp.wire/0` starts the two processes as each other's peer. The message is `{:muro, from, :b0}` or `{:muro, from, :b1}`. The server holds both arms. See [Elixir](elixir.md#otp).

`mix muro.emit examples/indexed.muro` prints `Indexed`. `Indexed.Route` receives the bit and then takes that arm. See [State machines](fsm.md).

A nat written as the index, a variable bit used to select an arm, a bit used as a vector length, or a dual whose arms are not dualised pointwise, is refused. Those books live in `test/muro_session_test.exs`, `test/muro_meet_test.exs`, and `test/muro_dual_test.exs`, so a program copies the form that checks.

See [Terms](language.md#session).

## recursive.muro

A protocol may repeat. The variable sits under an action. Elixir, Zig, and assembly omit the session. C writes a step for the session, checked by that same bounded walk. Rust writes each end as a typed step in `pub mod muro__sessions`.

```
session loop := rec X. recv Nat (send Nat X)
session loop-back := dual loop
conform forever : loop := rec X. get (n : Nat) (put n X)
conform sender : loop-back := rec Y. put 1 (get (m : Nat) Y)
session echo := rec X. recv (b : Bit) on (recv Nat (send Nat X)) end
session echo-back := dual echo
conform server : echo := rec X. get (b : Bit) on (get (n : Nat) (put n X)) done
conform client : echo-back := put b0 (put 1 (get (m : Nat) (put b1 done)))
meet wire : server with client
```

`loop` receives a nat and sends it back, and then it is that protocol again. `loop-back` is `rec` of the dual. `echo` repeats when the bit is `b0` and ends when it is `b1`. `client` echoes one nat and then sends `b1`. `wire` is the evidence that both sides take the same arms. `kept` is the run definition in the same file. `mix muro.emit examples/recursive.muro` emits `kept`.

`mix muro.emit examples/recursive.muro --backend otp` writes `recursive_otp.ex`. `RecursiveOtp.wire/0` starts the server and the client as each other's peer. Both finish with `:normal`. `Forever.start/1` is the loop that never finishes: each nat comes back, and the jump is a tail call. See [Elixir](elixir.md#otp).

`mix muro.emit examples/recursive.muro` prints `Recursive`. `Recursive.Loop` repeats the same recv and send, and `done?` stays false. See [State machines](fsm.md).

`rec X. X`, a free process variable, and `session %1` on a process that jumps are refused. A bare name in a protocol is a session call. Those books live in `test/muro_session_test.exs`, so a program copies the form that checks.

See [Terms](language.md#session).

## talk.muro

One description of an exchange. Each party has a session. The description is spec. Elixir, Rust, Zig, and assembly omit it. C refuses the book, because `seen` is not a state machine, and the run is not written.

```
talk ping-exchange := say peer pong Nat (say pong peer Nat over)
session ping := seen pong with peer in ping-exchange
session back := seen peer with pong in ping-exchange
conform pong : ping := get Nat (put 1 done)
conform peer : back := put 1 (get Nat done)
meet wire : pong with peer
```

`pong` receives a nat and then sends `1`, so `ping` is `recv Nat (send Nat end)`. `peer` has `send Nat (recv Nat end)`. `wire` is the evidence that those two processes are that exchange. `both-arms` is an offer of two sends of a nat from `b` to `c`, so `a` with `b` is `choose end end`, `b` with `c` is `send Nat end`, and `a` with `c` is `end`. `arm` is `a` offering `b` the choice of `end` or a send of a nat. `kept` is the run definition in the same file. `mix muro.emit examples/talk.muro` emits `kept`.

A party the description does not seat, or a description that refers to itself, is refused. Those books live in `test/muro_talk_test.exs`, so a program copies the form that checks.

See [Terms](language.md#session).

## two-phase-commit.muro

One choreography, and each role has a session with each other role. The choreography is spec. Elixir, Zig, and assembly omit it. C and JavaScript write the run and the session image of each `seen` session, a projection in the session vocabulary. Rust writes those same `seen` ends as typed steps in `pub mod muro__sessions`, and each role of the choreography as a typed machine in `pub mod muro__choreographies`. The default Elixir emit writes those sessions and one monitor for the choreography.

```
choreography two-phase-commit
  roles coordinator, alice, bob
  coordinator -> alice : prepare
  coordinator -> bob : prepare
  alice -> coordinator : vote
  bob -> coordinator : vote
  coordinator chooses
    commit: coordinator -> alice : commit
            coordinator -> bob : commit
    abort: coordinator -> alice : abort
           coordinator -> bob : abort
```

`coordinator` with `alice` is `send Unit (recv Unit (choose (send Unit end) (send Unit end)))`. `alice` with `coordinator` is the dual, `recv Unit (send Unit (branch (recv Unit end) (recv Unit end)))`. `coordinator` with `bob` is the same shape, and `bob` with `coordinator` is its dual. `alice` with `bob` is `end`, and so is `bob` with `alice`: those two never interact. The choice stays even though commit and abort send the same shape of message. `session ca := seen coordinator with alice in two-phase-commit` is that first session. `kept` is the run definition in the same file. `mix muro.emit examples/two-phase-commit.muro` emits `kept`.

A participant whose branches differ, and who was not told the choice, is refused. That book is `test/fixtures/choreo_untold.muro`, not an example. See [Choreography](choreography.md).

`mix muro.emit examples/two-phase-commit.muro` emits one state machine per `seen` session and one monitor for the whole choreography beside the runs. C and JavaScript emit the session images of the `seen` sessions.

## two-nodes.muro

A buyer and a seller on two places. The buyer sends a catalog number, the seller answers a price, and the buyer accepts. The choreography is spec. Each reading is one process.

```
choreography quote
  roles buyer, seller
  buyer -> seller : title Nat
  seller -> buyer : price Nat
  buyer chooses
    accept: buyer -> seller : accept
    decline: buyer -> seller : decline
```

`buyer` with `seller` is `send Nat (recv Nat (choose (send Unit end) (send Unit end)))`. `seller` with `buyer` is the dual. `place desk := node a` and `place shop := node b` say where each reading sits. `prefix accepted` is the accept branch. `kept` is the run definition in the same file.

`mix muro.emit examples/two-nodes.muro` emits `kept`, one state machine per `seen` session, and one monitor for `quote`. `mix muro.emit examples/two-nodes.muro --backend otp` writes `two-nodes_otp.ex`. `Buyer.open/0` and `Seller.open/0` start the two roles, and `introduce/2` names the peer pid. The walkthrough is [Two nodes, one choreography](two-nodes.md).

## release-plan.muro

A release that spans two services. The front is deployed before the worker, and only the choreography says so: the session `release` has with `front` and the one it has with `worker` keep no order between them.

```
choreography plan
  roles release, front, worker
  release -> front : deploy
  front -> release : deployed
  release -> worker : deploy
  worker -> release : deployed

prefix front-first : plan :=
  release -> front : deploy
  front -> release : deployed
  release -> worker : deploy
```

`front-first` is a legal prefix in the written order. Starting with `release -> worker : deploy` is refused: `not enabled at start, expected release -> front : deploy, wrote release -> worker : deploy`. `mix muro.emit examples/release-plan.muro` emits `ReleasePlan.Rf`, `ReleasePlan.Rw`, and the monitor `ReleasePlan.Plan`, which refuses the worker's deploy before the front's. See [Choreography](choreography.md#the-written-order) and [State machines](fsm.md#a-choreography).

## release-rollout.muro

The same release, carried out once per site. `registry` and `release` are shared: one party for every site. The registry publishes the version once, and then each site runs the rest of the plan and ends with the release keeping or undoing that site.

```
choreography plan
  roles registry shared, release shared, front, worker
  release -> registry : publish
  registry -> release : published
  release -> front : deploy
  front -> release : deployed
  release -> worker : deploy
  worker -> release : deployed
  release chooses
    keep: release -> front : keep
          release -> worker : keep
    undo: release -> worker : undo
          release -> front : undo

family rollout : plan per key
```

The two messages between shared roles are the shared preamble. `front-first`, `published-first`, and `decided` hold, each in 13 reachable states, 14 transitions: the check is one site and the preamble, which is exact because sites share nothing after it. `mix muro.emit examples/release-rollout.muro` emits the monitor `ReleaseRollout.Plan` and the dispatcher `ReleaseRollout.Rollout`, which refuses a site's step until the preamble is done and then steps each site on its own. See [Choreography](choreography.md#a-family-of-a-choreography), [Temporal](temporal.md#a-family-of-a-choreography), and [State machines](fsm.md#a-family-of-a-choreography).

## seated.muro

A party of a description sits at a place. The seating is spec. The boundary is evidence. Elixir, Rust, Zig, and assembly omit both. C refuses the book, because `seen` is not a state machine, and the run is not written.

```
place home := node a
place away := node b
talk ping-exchange := say peer pong Nat (say pong peer Nat over)
seat pong-home : pong at home in ping-exchange
seat peer-away : peer at away in ping-exchange
link go : cross pong-home with peer-away in ping-exchange
```

`pong` sits at `home`. `peer` sits at `away`. They have a session, so the boundary crosses once. `peer` at `home` stays with `pong`. Ambient stays with itself, and ambient to a node crosses once. The other direction of a boundary is that same boundary. `ping` is still `recv Nat (send Nat end)`, and `pong` receives a nat and then sends `1`. The payload stays on the session. `kept` is the run definition in the same file. `mix muro.emit examples/seated.muro` emits `kept`.

A party with no session in the description has no boundary. A `stay` where the places differ, or a `cross` where they are the same, is refused. Those books live in `test/muro_seated_test.exs`, so a program copies the form that checks.

See [Terms](language.md#session).

## arrow.muro

A `%1` binder must be used. A `%0` binder, and an unmarked binder, may be dropped.

```
def keep : run Π (%1 x : Nat) → Nat :=
  λ (%1 x : Nat) → x

def loose : run Π (%0 x : Nat) → Nat :=
  λ (%0 x : Nat) → 0
```

`keep` returns its argument. `use` applies it to `0`. `loose` and `plain` drop the argument. A `%1` binder that is never used, a λ whose mark disagrees with the Π, or a second use of the variable, is refused; those books live in `test/muro_arrow_test.exs`.

See [Terms](language.md#binders-and-quantities).

## grades.muro

A binder may carry a grade pair. `1` is used once. `ω` may be used any number of times.

```
def once : run Π (n : (1, 0) Nat) → Nat :=
  λ (n : (1, 0) Nat) → n

def many : run Π (n : (ω, 0) Nat) → Nat :=
  λ (n : (ω, 0) Nat) → plus n n
```

`once` returns its argument. `many` adds it to itself. The pair is evidence. Emit erases it, so the module is the one the book would emit with the pairs removed. `--backend mbi` keeps the pair. The image of `once` is `examples/images/once.mbi`. The book has two exported runs, so nothing is written. `many` calls `plus`, and the image of that run alone names `plus`. The files in `examples/images/` are those images, including the Π image `pi.mbi`, the interval image `iv.mbi`, and `twice.mbi`. They are not books. An unused grade `1`, a second use of grade `1`, and a type that mentions a variable whose type grade is `0` are refused; those books live in `test/muro_grade_test.exs`.

See [Terms](language.md#binders-and-quantities).

## linear.muro

A session endpoint may be bound linearly. `λ¹` uses it once. `⊸` accepts or returns it.

```
session ping := recv Nat (send Nat end)
session back := dual ping

def forward : (s : ping) ⊸ ping := λ¹ (s : ping) → s
```

`backed` is `dual s` and stays linear. `wire` meets `ping` with `back`. `again` is `forward s`, so the obligation travels. `echo` returns a repeating endpoint, and `echo-back` is `dual s`, so `rec` stays. `pass` returns an endpoint whose payload is `Bool`. `flags-pass` returns that payload on a repeating protocol, and `flags-backed` is its dual. `kept` is the run. Emit keeps `kept` and drops the endpoint functions. An unused linear endpoint, and a linear endpoint used twice, are refused; those books live in `test/muro_linear_test.exs`.

## computed.muro

A put may send the value a `run` definition computes. A `get` may match on the received value and choose the next action.

```
def mark : run Π (f : Item) → Bool :=
  λ (f : Item) →
    match f motive (λ _ → Bool)
      | self => true
      | other => false

def effective : run Π (+ f : Item) → Maybe Bool :=
  λ (+ f : Item) →
    match f motive (λ _ → Maybe Bool)
      | self => just (mark f)
      | other => nothing

conform reply : answer := put (effective self) done
```

`reply` sends `just true`, which is `just (mark self)`. `effective other` sends `nothing`. `hear` receives `Maybe Bool`, and `reply-wire` meets them. `loop` sends that value on every turn of `rec X. send (Maybe Bool) X`. `taker` matches on a bit: `b0` ends, and `b1` sends a nat. The two arms are different processes, and both follow `choose`. `flag-taker` matches on `Bool`, and `opt-taker` matches on `Maybe Nat`. `finished` is that computed put on `session %1`. `pass` returns the `answer` endpoint linearly. `kept` is the run. Emit keeps `mark`, `effective`, and `kept`. The meeting is evidence, and a run definition has no seat.

See [Sessions](sessions.md#a-computed-put).

## field-bindings.muro

A match on the value just received may name the constructor and bind its fields.

```
conform reply : ask :=
  get (m : Maybe Bool)
    (match m
      | nothing => put false done
      | just b => put (grant b) done)
```

`reply` sends `false` for `nothing` and `grant b` for `just`. `grant true` is `true`. `pass` sends the field itself. `rest` sends the tail of a `List`. A binder count other than the field count is refused; that program is a comment in the file.

See [Sessions](sessions.md#a-value-chooses-the-next-action).

## pair-bindings.muro

A match on a received pair or record binds the components. A component is payload data. A computed put is checked by type.

```
conform pair-reply : pair-ping :=
  get (p : Nat × Bit)
    (match p
      | (n, b) => put n done)
```

`pair-ping` receives `Nat × Bit` and sends a nat. `pair-reply` sends that nat. `pair-ask` sends `(1, b1)`. `pair-wire` meets them, `pair-swap` is the other order, and `pair-async` is that meeting with `buffer 1`. `grant-reply` sends `grant a`. A record arm names every field once, in the order the type writes them. A missing field, an extra field, a duplicate field, a field out of order, a constructor arm, and a binder count other than the component count are refused. That book is `bad_pair_bindings.muro`. A pattern does not open a component that is itself a pair or a record.

See [Sessions](sessions.md#a-value-chooses-the-next-action).

## session-calls.muro

A declared session may be the continuation of another, and a session may take a nat parameter.

```
session ack := send Bit end
session req := send Nat ack
session stream (n : Nat) := send (d : Nat) {d ≤ n} (stream (suc n))
session stream0 := stream 0
session stream-back := dual stream0
conform up : stream0 := rec X. put 0 X
conform down : stream-back := rec Y. get (d : Nat) Y
meet stream-wire : up with down
```

`req` is `send Nat` followed by `ack`. `choice` puts `ack` in a `choose` arm, `route` puts it after `on`, and `loop` puts it inside `rec`. `flag 1` sends a `Bool`. `frames 3` and `frames (bump 0)` send a vector of that length. `stream 0` sends a nat at most the current counter and continues at the next one. `stream-swap` is the same meeting in the other order. `bumped` sends the nat `bump` computes. `pass` returns the `req` endpoint, and `three-home` is an endpoint at `frames 3`. `kept`, `id`, `bump`, and `zero` are the runs. Emit keeps those and drops the sessions. An unguarded self-call, a forward call, an unknown session, and a bad argument are refused; those books live in `test/muro_session_test.exs`.

See [Sessions](sessions.md#a-named-continuation).

## prefix.muro

A list of directed moves is a legal prefix of a session from a position.

```
prefix admit : conn :=
  send pick b0
  recv piece-req
  send reply-bad
  send pick b1
  send b0

prefix at-reply : conn at 5 :=
  send reply-ok
  send pick b0
```

`conn` chooses, receives a `Piece`, and either loops or sends a `Reply` and then chooses `Loop` or `ack`. `admit` is five moves from the start. `at-ack` continues at the session `ack`. `at-loop` continues at the recursion variable. `at-reply` continues at state `5`, the node `--backend c` assigns to `send Reply` on `conn` in this file. `peer` is `dual conn`. `peer-ack` receives the bit at `ack`. The finite non-recursive forms `end`, `send`, `recv`, `choose`, `branch`, a dependent payload, an evidence bound, an indexed bit, and `pcase` are formally proved in Agda (`Muro.Prefix`, `Muro.Deriv`), and guarded `rec` over `end`, `send`, `recv`, `choose`, and `branch` is formally proved in `Muro.DerivRec` and `Muro.DerivAdeq`. An immediate `pcase (byVal y)` resolves to the arm named by the exchanged constructor, bit, or bounded numeral when `y` is the binder just exchanged and that label appears in the arm list. Any other `pcase` continuation (`byRun`, `bySplit`, another name, or a missing arm) is a resting protocol: the empty tail stops there, and no further move steps a `pcase` head. The running Elixir checker computes those derivatives in `lib/muro/deriv.ex` (used by `lib/muro/prefix.ex` and cross-checked against compiled Agda in CI by `mix muro.agree --deriv`), while this example's combination of guarded `rec` with the named continuation `ack`, a `case` on `Piece`, and state `5` stays in the Elixir extended derivative (`Muro.Deriv.expose_ext` and `delta_ext`) outside the Agda theorem. The C program is not formally proved.

See [Sessions](sessions.md#a-legal-prefix).

## window-trace.muro

A dependent-window session for step-by-step trace checking with protocol derivatives.

```
session window :=
  recv (w : Nat)
    (send (d1 : Nat) {d1 ≤ w}
      (send (d2 : Nat) {d2 ≤ w}
        (recv Bit end)))
```

Receiving a window `w` substitutes that concrete number into both `{d1 ≤ w}` and `{d2 ≤ w}` in the remaining protocol computed by `Muro.Deriv.delta/3`. `muro trace examples/window-trace.muro --live` checks each incoming NDJSON message immediately, prints the remaining protocol, refuses numbers above `w` without changing state, and saves and resumes state across runs with `--save-state` and `--load-state`.

See [Traces](trace.md#worked-example-a-dependent-window-step-by-step).

## value-protocols.muro

A protocol continues by the value just exchanged. One form follows the constructor. The other follows a `run` of it.

```
session server :=
  recv (f : Frame) (case f
    | bytes => send Ctl end
    | trailers => send Ctl end
    | headers => recv Body end)

def late : run Π (f : Frame) → Bool :=
  λ (f : Frame) →
    match f motive (λ _ → Bool)
      | bytes => true
      | trailers => true
      | headers => false

session gate :=
  recv (f : Frame) (case (late f)
    | true => send Ctl end
    | false => send Goaway end)
```

`stream` matches on `Frame`. `bytes` and `trailers` send `rst`. `headers` receives a body. `open-headers` and `inflight` are the other end, and both meeting orders check. `as-headers` and `as-bytes` are computed puts, and each is checked on the arm that value selects. `gate-server` sends `rst` when `late` is `true` and `goaway` when it is `false`. `loop` is that `case` under `rec`. `spin` calls itself from the `bytes` arm. `srv` continues as `ack`. `sized 3` sends a vector on `b0`. `counted` owes `d ≤ 1` on `bytes`, and the nat is what travels. `once` is `%1`, and each arm finishes. `pass` returns that endpoint. `relayed` forwards a frame when every arm is `end`. A server that sends `goaway` for an in-flight frame is refused; that book is in `test/muro_session_error_test.exs`.

See [Sessions](sessions.md#a-protocol-follows-the-received-constructor).

## field-choice.muro

A run may read a field of the received value, and that field chooses the protocol.

```
def late : run Π (m : Maybe Bool) → Bool :=
  λ (m : Maybe Bool) →
    match m motive (λ _ → Bool)
      | nothing => false
      | just b => b

conform gate-server : gate :=
  get (m : Maybe Bool)
    (match m
      | nothing => done
      | just b => match b
          | true => put rst done
          | false => done)
```

`late nothing` ends. `late (just true)` sends `rst`. `late (just false)` ends. `put (just true)`, `put (just false)`, and `put nothing` meet `gate-server` in both orders, and the same meetings check with `buffer 1`. `late-hdr` reads the `Frame` inside `Hdr`. The same split sits under `rec`, in a session call, on a parameter, after evidence, and on a `%1` endpoint. A nat, a wildcard arm, a pair or a record as the case payload, and a process that does not cover the split are refused; that book is `bad_field_choice.muro`.

See [Sessions](sessions.md#a-protocol-follows-a-run-of-the-value).

## bounded-split.muro

A nat at most a numeral chooses the next arm. The arms are `0` through that numeral.

```
session direct :=
  recv (d : Nat) {d ≤ 2} (case d
    | 0 => send Ctl end
    | 1 => send Nat end
    | 2 => end)
```

`direct-server` matches `d` and sends `rst` at `0`, `0` at `1`, and ends at `2`. `direct-bare` is the same match with the bars omitted. `direct-back` is the other end. A run of the nat and one declared data payload is their product. The match on the nat is parenthesized when another constructor arm follows. A nat with no bound, a bound that is a name, and a wildcard arm are refused.

See [Sessions](sessions.md#a-numeral-bound).

## bounded-fields.muro

A constructor field may carry a numeral bound. The split a run reads is the product of those bounds.

```
data Req : Type where
  req : (slot : Nat) {slot ≤ 1} → Req
```

`slotOf` matches `slot` and returns `true` at `0`. `Pair` bounds both fields by `1`. `Msg` mixes an unbounded constructor, one bounded nat, and a `Bool`. `Wrap` bounds a nat by `3` and then carries a `Bool`. `{slot ≤ 1}` admits `0` and `1`. A bound that is not a canonical decimal, a bound on a field that is not a nat, and a value outside the bound are refused.

See [Sessions](sessions.md#a-numeral-bound) and [Data](data.md).

## async-meetings.muro

Two processes meet across a bounded queue in each direction.

```
meet inflight : client with server buffer 1
session ping := send Nat (recv Nat end)
conform ping-a : ping := put 1 (get (n : Nat) done)
conform ping-b : ping := put 1 (get (n : Nat) done)
meet crossed : ping-a with ping-b buffer 1
```

`client` sends two frames and then takes one control message. `server` sends `rst` after the first frame and still takes the frame already in flight, whichever constructor it is. That meeting checks at buffer 1 and at buffer 2. `crossed` is two processes that both send first. `owed-wire` sends a nat inside `d ≤ 1`. `vec-wire` sends the vector of `out 1`. `stream-async` sends `0` on every turn of a parameterised session. `echo-wire` sends back the nat it just received. `spin-wire` sends `bytes` on every turn. `line-wire` is `%1`, and each side finishes. A synchronous meeting of `up` with `down` is in the same file, with no buffer. A server that answers the in-flight frame with `goaway` is refused; that book is in `test/muro_async_test.exs`.

See [Sessions](sessions.md#a-bounded-buffer).

## temporal.muro

Four declarations on meetings from `async-meetings.muro`. `echo-wire` has eight reachable configurations. Each echo declaration holds in those eight. `inflight` has nine, and `ctl-seen` holds in those nine.

```
temporal echo-returns-zero : echo-wire :=
  always (echo-b at first put implies echo-b has n = 0)
temporal echo-answers : echo-wire := eventually (echo-a has m = 0)
temporal echo-answered : echo-wire :=
  (inbox echo-b head 0) leads_to (inbox echo-a head 0)
temporal ctl-seen : inflight :=
  always (client done implies client has c is rst)
```

See [Temporal](temporal.md).

## may-fail-free.muro

A task may stop before it reports. The server holds a slot until the report, or until that stop, and then releases it.

```
meet free : server with task may fail buffer 1
conform server : server-wait :=
  get (r : Report) done
  fail
    done
temporal freed : free := (server at first get) leads_to (server done)
```

The failure arm is `done`, so the slot is released on the report and on the run where the task stops. `mix muro.check` prints `temporal freed: holds in 5 reachable states, 6 transitions`. A party that has reached `done` or `stop` does not stop again. `may-fail-hold.muro` writes `fail stop`. The meeting checks, and the same formula fails after `task died, server fail`. `may-fail-missing.muro` has no failure arm, and the meeting is refused at that receive. `may-fail-control.muro` does not mark the task. The formula holds in 3 reachable states, 3 transitions. `may-fail-send.muro` sends before the receive. The send has no failure arm, and the formula holds in 12 reachable states, 16 transitions.

OTP monitors the marked task. Killing that task before it reports runs the failure arm and releases the slot. The report path still finishes. The state machine takes the same arm with `down`, and the pytest order checker has `down`. `recv` of the report takes the report arm. C, Rust, Zig, JavaScript, assembly, `--node`, and the ExUnit backend still refuse the book with `c:mayfail`. See [Sessions](sessions.md#a-party-may-stop) and [Temporal](temporal.md#a-party-may-stop).

## keyed-slots.muro

A family names the meeting `slot` and the kind `Event`. `init` opens when it arrives. `signal` opens when no earlier arrived instance of its key is unresolved. `no-overtake` says every counting `init` is resolved, and there may be none. A `signal` before any `init` does not refute it. The hold line is the stronger guard. `no-starve` says a held `signal` is opened. The failure arm is `done`, so a dying task resolves the instance. The declaration is spec. `mix muro.check` prints `family slots: slot per key of Event`, then `temporal no-overtake: holds in 171649 reachable states, 729184 transitions`, then `no-overtake: depends on script instance count (resolved init has 1 instance on key a and 1 instance on key b)`, then the same count for `no-starve`. That count is a model hypothesis, not data-independence. The checker builds the graph once for the family, and that search is the cost of the check. The hold rule is proved for any number of keys. This count checks the generated dispatcher on the fixed script. It is not that proof. The same script with `fail stop` refuses `no-starve`: the task dies, the server takes `fail stop`, `a signal` stays held, and key `b` resolves while `a` is blocked. The lasso prints the cycle state, and `a signal` is held there. That refusal is an Elixir check of the fixed script, not a proof, and not data-independence.

```
family slots : slot per key of Event
  init never held
  signal held while earlier unresolved
temporal no-overtake : slots :=
  forall (k : key). always ((opened k signal) implies (resolved k init))
temporal no-starve : slots :=
  forall (k : key). (held k signal) leads_to (opened k signal)
```

The same book with `signal never held` in place of `signal held while earlier unresolved` is refused: `a signal` opens while `a init` is still running. Deleting the rule outright is `no rule for signal`. The meeting may fail, so Elixir, C, Rust, Zig, JavaScript, assembly, and ExUnit refuse the book with `c:mayfail`, with or without the family. OTP emits the meeting and omits the family and the formula. The state machine emits the meeting and one dispatcher for the family, and omits the formula. `resolved` drops the instance, and on a family marked `may revert` the row stays until `revert`, `drop_key`, or `skip_below`. `Slots.finish` names that family and takes one end to `done`. `:resolve` drops the instance, or keeps it when the family is marked. `:rerun` keeps it, and the held signal stays held until a later `:resolve`. `ServerWait.finish` and `TaskWork.finish` do the same when this is the only family on that end, including `down` into the failure arm. The dispatcher's `check_trace` replays those steps with `arrive`, `resolved`, `rerun`, `withdraw`, and, on a family marked `may revert`, `revert`. `withdraw` drops a held instance. That step is not an edge of the counted script, so the counts above stay. See [Temporal](temporal.md#a-keyed-family) and [State machines](fsm.md#a-keyed-family).

## keyed-commands.muro

Commands of a key open in creation order, stated on the instances created before the one opening. It is not one at a time: an older command that arrives late opens beside a newer one that is running.

```
family commands : slot per key of Command
  command held while earlier unresolved
temporal earlier-first : commands :=
  forall (k : key). always ((opened k command) implies (earlier_resolved k command))
```

`resolved k command` would count the command that is opening, and that command is not resolved on that step, so the formula would be refused. `mix muro.check` prints `family commands: slot per key of Command`, then `temporal earlier-first: holds in 370 reachable states, 835 transitions`. The meeting does not mark a party, so the state machine, Elixir, C, Rust, Zig, JavaScript, assembly, and ExUnit emit it. The formula is omitted. `Commands.withdraw` drops a held command. `held while any unresolved` is the other hold: an older command that arrives while a newer one of the same key is open stays held, and the two do not run together. See [Temporal](temporal.md#a-keyed-family).

## keyed-release.muro

`front` and `schema` open when they arrive, including together. `worker` stays held until each of those kinds has resolved at least once for the key. `cleanup` stays held until a `worker` has resolved. `some_resolved` is that fact, and it is false when none have arrived.

```
family rollout : slot per key of Step
  front never held
  schema never held
  worker held until front resolved, schema resolved
  cleanup held until worker resolved
temporal front-before-worker : rollout :=
  forall (k : key). always ((opened k worker) implies (some_resolved k front))
```

The book also states the same implication for `schema`, and `always ((opened k cleanup) implies (some_resolved k worker))`. `mix muro.check` prints `family rollout: slot per key of Step`, then discharges each formula directly by Lemma 1 (`holds by the hold rule (Muro.Family.Unified.until-open)`) without building a family graph. `examples/keyed-release-front.json` is a recorded run of that family: `front`, `schema`, and `worker` arrive for the key `site`, and `front` resolves. The explorer opens it with `?family=rollout&trace=examples/keyed-release-front.json`. `worker` is held and waiting on `schema`. See [Temporal](temporal.md#a-keyed-family) and [Visual explorer](explorer.md).

## keyed-rollback.muro

`front` opens when it arrives. `worker` stays held until a `front` of the same key has resolved. The family is marked `may revert`, so a resolved row stays until `revert`, `drop_key`, or `skip_below`, and `revert` puts it back to open. `worker` ends `, never reverted`, so `revert` of a resolved worker is `{:error, {:one_way, id}}` and that kind has no revert edge. A worker that is open or resolved blocks a revert of `front`. A held worker does not. `revert` of `front` still puts that row back to open.

```
family rollout : slot per key of Step may revert
  front never held
  worker held until front resolved, never reverted
temporal front-before-worker : rollout :=
  forall (k : key). always ((some_resolved k worker) implies (resolved k front))
```

The book also states `always ((some_resolved k worker) implies (some_resolved k front))` and `always ((some_resolved k worker) implies (always (some_resolved k worker)))`. `resolved k worker` is true when no worker counts, so it is not the antecedent. `mix muro.check` prints `family rollout: slot per key of Step may revert`, then `front-before-worker` holding in 247 reachable states, 543 transitions with `front-before-worker: depends on script instance count (resolved front has 1 instance on key a and 1 instance on key b)`, `some-front-before-worker` discharged by `Muro.Family.Unified.until-resolved`, and `worker-stays` holding in 247 reachable states, 543 transitions. See [Temporal](temporal.md#a-keyed-family).

## keyed-publish.muro

`publish` is not a constructor. It opens once, after the host closes the key set and every member key has drained. `cleanup` stays held until that one `publish` has resolved. Opening `publish` does not release `cleanup`.

```
family rollout : deploy per key of Step may revert
  drained never held
  cleanup held until publish resolved
  publish once doc "announce the release once every key has drained", held until drained resolved for every key
temporal publish-after-drain : rollout :=
  forall (k : key). always (((opened publish) and (member k)) implies (some_resolved k drained))
```

`drained` carries `doc "no run started before the release is still open"`, and `cleanup` carries `doc "the worker drops the old call"`. `mix muro.check` prints `family rollout: deploy per key of Step may revert`, then `publish: once, held until drained resolved for every key`, then `publish: an empty closed set opens it`, then `publish: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)`, and `temporal publish-after-drain: holds by the hold rule (Muro.Family.Unified.once-every-open)`. The outline keeps the three strings. An empty closed set opens `publish`. There is no reopen. The same formula where `publish` is a constructor is refused, because `opened publish` then needs a key. See [Temporal](temporal.md#a-keyed-family) and [State machines](fsm.md#a-keyed-family).

## place.muro

A named place stays or crosses once. The place and the scheme are spec. The move is evidence. The Elixir, C, Rust, Zig, Go, and assembly emitters omit all three. JavaScript emits `kept` and `create`. The one cross is `cross_local_at_away`. A stay writes no call. `--node` writes one call for each cross.

```
place home := ambient
place away := node a

scheme local := fixed home
scheme poly := any

move stay local : home
move cross local : away
move stay poly : home
move stay poly : away
```

`local` is fixed at `home`. Reading it there stays. Reading it at `away` crosses once. `poly` stays at `home` and at `away`. `kept` is the `run` definition in the same file.

```
mix muro.emit examples/place.muro --node a
```

That writes `place_node.ex`. The module is `PlaceNode`. The cross is `PlaceNode.cross_local_at_away/1`: a call to the process registered as `:local` on the node `:a`, with the message `{:muro_read, "local"}`. Each stay is absent from that file. `mix muro.emit examples/place.muro` emits `kept`. `mix muro.emit examples/place.muro --backend js` emits `kept` and `create`.

A `stay` on that cross, a `cross` on a stay, or a `cross` of `poly`, is refused. Those books live in `test/muro_place_test.exs`, so a program copies the form that checks.

See [Terms](language.md#place) and [Emit](emit.md#node).

## located.muro

A session read at a place. The endpoint is spec. The reading is evidence. The Elixir, C, Rust, Zig, Go, and assembly emitters omit both. JavaScript emits `kept`, the session steppers, and `create` with `cross_local_at_away`, `cross_local_at_away_2`, and `cross_local_at_away_3`. A stay writes no call. A run definition has no seat.

```
endpoint ping-home := ping at local

read stay pong : ping-home at home := get Nat (put 1 done)
read cross pong-away : ping-home at away := get Nat (put 1 done)
```

`ping` is fixed at `home` through `local`. Reading it there stays. Reading it at `away` crosses once. `ping-poly` stays at `home` and at `away`. `pong-done` is `session %1` and finishes at `away`. `left-open` abandons an unmarked session, and that reading crosses once. `kept` is the run definition in the same file. `mix muro.emit examples/located.muro` emits `kept`. `mix muro.emit examples/located.muro --backend js` also emits the steppers and the three crosses.

`mix muro.emit examples/located.muro --node a` writes `located_node.ex`. `pong-away`, `pong-done`, and `left-open` are the three calls, and each one reads `local`. `pong`, `pong-poly`, and `pong-poly-away` stay, so they write no call. The payload stays on the session. See [Emit](emit.md#node).

`mix muro.emit examples/located.muro --backend otp` writes `located_otp.ex`. `Pong` and `PongAway` both receive a nat and send `1`. `LeftOpen` sends `0` and abandons the channel. The server talks to one peer. See [Elixir](elixir.md#otp).

A `stay` on that cross, a `cross` on a stay, a `cross` of `ping-poly`, a value of a type the protocol does not name, or an abandoned `%1` channel, is refused. Those books live in `test/muro_located_test.exs`, so a program copies the form that checks.

See [Terms](language.md#endpoint).

## internal_ok.muro

`run internal` helper `step` emits `defp`. `inc` is `run` and calls it. See [Emit](emit.md).

## zeros.muro

A productive `run` Stream of zeros. `head-zeros` is `{head zeros ≡ 0 : Nat}` by `refl`.

## nats.muro

`natsFrom n` is the stream `n, suc n, …`. Emit is `Stream.unfold/2`. `(+ k : Nat)` is legal because Nat is Data.

## always.muro

`Always` as evidence: every element of `zeros` is `0`. The proof is the head equation together with the same proof at the tail. `uncons` of that proof is the equation paired with the predicate at `tail zeros`.

## bisim.muro

`zeros ~ zeros'` and `tail (natsFrom n) ~ natsFrom (suc n)`. Rutten’s stream calculus, Theorem 2.1. `uncons` of `zeros ~ zeros'` is the head equation and `tail zeros ~ tail zeros'`. Evidence only.

## higher_order.muro

A `run` definition as a value. It imports `std:list.muro`. `map` and `tabulate` take a `+` function; `tabulate ident` passes a definition, `map (plus 2)` a partial application, and `measure (length Nat)` a partial application of the library `length` whose given argument is erased. Elixir passes curried closures ([Emit](emit.md#functions-as-values)). JavaScript passes `ident` and `length` as those functions, and keeps `(m) => plus(n, m)` for the partial of `plus`. C emit refuses the book (`c:lambda: run <name>`). Rust and Zig refuse it the same way.

## sort.muro

Insertion sort on `List Nat`. It imports `std:list.muro` and does not declare `List`. The direction is an atom.

```
def sort : run Π (d : Atom) → Π (xs : List Nat) → List Nat :=
  λ (d : Atom) → λ (xs : List Nat) →
    match xs motive (λ _ → List Nat)
      | nil => nil
      | cons x xs1 =>
          match d motive (λ _ → List Nat)
            | :asc => insert :asc x (sort :asc xs1)
            | :desc => insert :desc x (sort :desc xs1)
```

`:asc` orders upward and `:desc` downward. `order` returns `leq` or `gt`, and each variable is used once. `sort-two` is `refl`: `sort :asc` of `suc 0` then `0` is `0` then `suc 0`. Elixir emit prints `:asc` and `:desc`.

See [Marks](marks.md#atom) and [Library](library.md).

## tsort.muro

Topological order of a whitespace-separated list of tokens. A token is the list of its octets. Space (32), tab (9), and newline (10) separate tokens. A pair of equal tokens names a node and adds no edge. An odd token count is `badOdd`. Duplicate pairs stay in the list and do not change the order.

`tsort-perm` says that on `sorted`, each input token occurs once in the output and a token that does not occur in the input does not occur in the output. `tsort-ord` says that on `sorted`, each unequal input pair appears in that order. `tsort-cyc` says that on `looped`, the reported nodes are a cycle of those pairs: each node is joined to the next by an input pair, and the last is joined to the first. `looped` and `badOdd` carry no order claim.

`examples/tsort_cli` is a Rust driver around the emitted book. It reads standard input, or one file. A missing file, a directory, and an extra operand are errors. A directory prints `read error: Is a directory` and exits 1. It exits 0 on `sorted` and writes one token per line. A failed write to standard output prints `write error` and exits 1. A closed pipe is signal 13 and prints nothing when the driver writes to standard output. It exits 1 on `badOdd` or `looped`, with empty standard output. On `looped` GNU `tsort` writes a broken order on standard output, so a closed pipe there is signal 13. This driver writes nothing on standard output on `looped`, so a closed pipe does not raise the signal: it exits 1 and reports the cycle on standard error. On `badOdd` standard error is the odd-token message, `input contains an odd number of tokens`. On `looped` it reports the cycle on standard error in the same shape as GNU `tsort`: the program name, the file name (`-` for standard input), `input contains a loop:`, then one line per node. Before the book sees the bytes, a NUL ends a token, and the bytes after that NUL up to the next space, tab, or newline are dropped. That is the truncation GNU `tsort` gets from storing a token as a C string. The input `a`, NUL, `b`, space, `b`, newline sorts as `a` then `b`. A token whose first byte is NUL is an empty node in GNU `tsort`. This driver omits that token. The book still treats a NUL as an octet. Lists are rebuilt cell by cell, so a large graph is slow.

## dijkstra.muro

Formally proved Dijkstra shortest paths and route reconstruction on a directed graph with `Nat` edge weights (`List Edge`, where `edge from to weight` carries reusable `Nat` fields), importing the pairing-heap priority queue from `std:pq.muro`. `dijkstra g src` returns the settled `List DistEntry`, `distOf v ds` looks up a node's `Maybe Nat` distance (`nothing` for unreachable), and `shortestDist g src target` composes the two. For predecessor tracking and route reconstruction, `dijkstraRoutes g src` returns a reverse-settlement `List RouteEntry` carrying each settled vertex's distance and incoming `PredEdge` (`predNone` at `src`, `predVia e` otherwise), `routeDistOf` and `routePredOf` inspect that table, `routeOf target ds` reconstructs a `RouteResult` (`noRoute` or `routeFound dist edges`) in a single structurally recursive pass over `ds`, and `shortestRoute g src target` composes the two (`routeResultDist` and `routeResultPath` project its fields). Every `run` definition is first-order and structurally recursive, with no axioms and no holes. The loop tracks remaining unrelaxed edges alongside the priority queue so that `size Nat q + length Edge rem` drops by one on every pop, guaranteeing termination with an empty queue within `suc (length Edge g)` steps.

Checked evidence formally proves, for any graph `g : List Edge`, source `src : Nat`, and target `target : Nat`:

- Reachability (`dijkstra-reach` and `dijkstra-reach-spec`): whenever `distOf v (dijkstra g src) ≡ just d`, `HasPath g src v d` holds, witnessing a valid directed path `p : List Edge` (`IsPath g src v p`) whose `pathWeight p` equals `d`.
- Optimality (`dijkstra-optimal` and `dijkstra-optimal-le`): for every valid path `p` from `src` to `t` (`IsPath g src t p`), `DistLe (distOf t (dijkstra g src)) (pathWeight p)` holds, so `distOf t (dijkstra g src)` is finite (`just d`) with `Le d (pathWeight p)`.
- Distance corollaries: `dijkstra-unreachable` (when `distOf t (dijkstra g src) ≡ nothing`, no valid path from `src` to `t` exists) and `dijkstra-src-zero` (`distOf src (dijkstra g src) ≡ just 0`).
- Predecessor-table agreement and invariant (`dijkstraRoutes-strip`, `dijkstraRoutes-dist-eq`, `dijkstraRoutes-pred-inv`): stripping predecessors from `dijkstraRoutes g src` equals `dijkstra g src`, `routeDistOf v (dijkstraRoutes g src)` equals `distOf v (dijkstra g src)`, and every settled entry's predecessor link is either `predNone` at `(src, 0)` or a graph edge leaving a strictly earlier settled node in the tail of the list with matching summed distance.
- Stacked shortest-route specification (`ShortestRouteSpec` and `shortestRoute-spec`) with projection theorems (`shortestRoute-valid-path`, `shortestRoute-weight-eq`, `shortestRoute-dist-eq`, `shortestRoute-weight-eq-computed`, `shortestRoute-optimal`, `shortestRoute-unreachable`, `shortestRoute-reachable-found`, `shortestRoute-resultDist-eq`, and `shortestRoute-src`): whenever `shortestRoute g src target` returns `routeFound d route`, `route` is a valid directed path in `g` from `src` to `target` (`IsPath g src target route`), `pathWeight route ≡ d`, `routeDistOf target (dijkstraRoutes g src) ≡ just d`, `shortestDist g src target ≡ just d`, `just (pathWeight route) ≡ shortestDist g src target`, `RouteOptimal g src target route` (`Le (pathWeight route) (pathWeight p)` for every valid path `p` from `src` to `target`, combined with `dijkstra-optimal-le`), `Le d (pathWeight p)` for every valid path `p`, and `HasPath g src target d`; whenever it returns `noRoute`, `routeDistOf target (dijkstraRoutes g src) ≡ nothing`, `shortestDist g src target ≡ nothing`, and `NoPathBetween g src target` holds. For `target = src`, `shortestRoute-src` formally proves `shortestRoute g src src ≡ routeFound 0 nil` even in graphs with zero-weight self-loops or zero-weight cycles.
- Stacked-property implication lemmas (`route-weight-dist-implies-computed`, `route-valid-weight-implies-hasPath`, `route-dist-opt-implies-route-optimal`, `route-computed-dist-implies-optimal`, `route-optimal-and-valid-imply-computed-dist`, `route-unreach-dist-implies-no-path`, and `route-no-path-implies-unreach-dist`) connect the stacked properties without dropping any of them.
- Closed equations (`sample-dist-0` through `sample-dist-4`, `sample-dist-5-unreach`, `emptyGraph-dist-src`, `emptyGraph-dist-other`, `sample-route-0` through `sample-route-4`, `sample-route-5-unreach`, `emptyGraph-route-src`, and `emptyGraph-route-other`) on a small graph with ties, unreachable nodes, zero-weight edges, a zero-weight cycle, self-loops, and parallel edges.

Running time, stack depth, memory usage, and backend code generation are not formally proved; C and Rust emission is trusted generated code checked by tests. Lists are rebuilt cell by cell, so large graphs are slow. See [Library](library.md#pqmuro).

### Reproducible DIMACS road-network benchmark

`scripts/dijkstra_bench.py` emits `examples/dijkstra.muro` unmodified to Rust and C using Muro's emitters, compiles the emitted code alongside hand-written binary-heap Dijkstra baselines (`std::collections::BinaryHeap` in Rust and a C11 binary min-heap over CSR adjacency arrays in C, in `scripts/dijkstra_bench/`), downloads and caches the 9th DIMACS Implementation Challenge distance graphs outside the repository with SHA-256 verification, checks exact distance agreement and returned route validity on deterministic random `(source, target)` pairs (SplitMix64 seed `20260514`), and separates `.gr` parsing and Muro `List Edge` input conversion from algorithm execution time.

Run command: `python3 scripts/dijkstra_bench.py`

Measurement environment and compiler flags:

- Machine: Apple M4 Pro, 12 logical cores, 24 GiB RAM, macOS 15.7.4 (24G517), arm64.
- Toolchain: `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, `Apple clang version 17.0.0 (clang-1700.6.3.2)`, `Elixir 1.20.4 (Erlang/OTP 29)`, `Python 3.13.5`.
- Rust flags: `--edition 2021 --crate-type lib -C opt-level=3 -F unsafe_code -D warnings` (standalone library check on emitted `dijkstra.rs`), and `--edition 2021 -C opt-level=3` (benchmark binary).
- C flags: `-std=c11 -O3 -Wall -Wextra -Werror -Dmuro__ALLOC=muro_bench_alloc -include scripts/dijkstra_bench/bench_alloc.h` (1024 MiB bounded resettable bump arena via Muro's documented `muro__ALLOC` hook).
- Timeout cap for Muro full-graph runs: `30.0 s` per binary.
- Datasets (9th DIMACS Implementation Challenge):
  - `USA-road-d.NY`: 264,346 nodes, 733,846 arcs (`.gr.gz` SHA-256 `7b2446c7ffe6179efbc42af6812448e8cb782f12968ca2bb1d50d979343056d4`, `.gr` SHA-256 `37f5b3eff82330850466956b6c036a8ab8551512bdc7509edca1d4c6cf943fa3`).
  - `USA-road-d.CAL`: 1,890,815 nodes, 4,657,742 arcs (`.gr.gz` SHA-256 `bb79eba9185ae399f2d885c4d71ca7e42d39787d9eee66b9bf579e5d747f0d76`, `.gr` SHA-256 `009c1395342fcdc7dc28e8b5785fd56d24999deec0571f8a8ab5a6ef02c32ee4`).

Full DIMACS road graphs (20 random sources x 10 targets = 200 pairs checked per graph, 5 repeats per source = 100 single-source runs for baselines; 1 source with 30 s timeout and 1024 MiB C arena for Muro-emitted code):

| Graph | Impl | Parse (ms) | Median dist (ms) | Median routes (ms) | Median route query (ms) | Pairs / Routes | Outcome |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `USA-road-d.NY` (264,346 / 733,846) | Rust BinaryHeap (CSR) | 72.69 | 13.03 | 13.87 | 0.0049 | 200/200 (80,043 hops) | ok (checksum `2e813c7c455e0ac3`) |
| `USA-road-d.NY` (264,346 / 733,846) | C binary heap (CSR) | 85.36 | 16.00 | 16.11 | 0.0040 | 200/200 (80,043 hops) | ok (checksum `2e813c7c455e0ac3`) |
| `USA-road-d.NY` (264,346 / 733,846) | Muro-emitted Rust | - | - | - | - | - | stack overflow (`SIGABRT` after 0.096 s) |
| `USA-road-d.NY` (264,346 / 733,846) | Muro-emitted C | - | - | - | - | - | stack overflow (`SIGSEGV` after 0.113 s) |
| `USA-road-d.CAL` (1,890,815 / 4,657,742) | Rust BinaryHeap (CSR) | 386.59 | 106.44 | 111.40 | 0.0271 | 200/200 (256,892 hops) | ok (checksum `f1de0c94cd99fcfc`) |
| `USA-road-d.CAL` (1,890,815 / 4,657,742) | C binary heap (CSR) | 594.31 | 124.65 | 124.79 | 0.0170 | 200/200 (256,892 hops) | ok (checksum `f1de0c94cd99fcfc`) |
| `USA-road-d.CAL` (1,890,815 / 4,657,742) | Muro-emitted Rust | - | - | - | - | - | stack overflow (`SIGABRT` after 0.709 s) |
| `USA-road-d.CAL` (1,890,815 / 4,657,742) | Muro-emitted C | - | - | - | - | - | stack overflow (`SIGSEGV` after 0.769 s) |

On the full road networks, Muro-emitted Rust and C immediately overflow the default 8 MiB call stack inside linear recursion over the 734k-arc / 4.66M-arc `List Edge` (`length` in `std:list.muro` and `partitionOut`). Even with a larger stack, the list-based representation rebuilds `List Edge` on every settled vertex (`O(|V| * |E|)` time and allocation) and scans `List DistEntry` / `List RouteEntry` linearly (`O(|V|^2)`).

To measure exact head-to-head correctness and scaling on real road topology without presenting subgraphs as full-graph results, the script also benchmarks clearly labeled BFS-induced subgraphs rooted at vertex `1` of `USA-road-d.NY` (10 random sources x 10 targets = 100 pairs including `src == target`, 5 repeats per source = 50 single-source runs per implementation). Across all 500 checked subgraph pairs in both languages, Muro-emitted `dijkstra`, `dijkstraRoutes`, and `routeOf` match the hand-written Rust and C baselines with 0 distance mismatches and 500/500 verified valid shortest routes (including tie-breaking on `N=500`, where baseline and Muro returned equal-weight optimal paths totaling 2,069 and 2,068 hops respectively):

| `USA-road-d.NY` BFS subgraph (nodes / arcs) | Lang | Parse (ms) | Muro conv (ms) | Base dist (ms) | Muro `dijkstra` (ms) | Base routes (ms) | Muro `dijkstraRoutes` (ms) | Muro `routeOf` (ms) | C arena peak (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `N=100` (100 / 232) | Rust | 0.039 | 0.003 | 0.0012 | 1.727 | 0.0013 | 1.550 | 0.0046 | - |
| `N=100` (100 / 232) | C | 0.045 | 0.003 | 0.0010 | 0.131 | 0.0010 | 0.126 | <0.001 | 1.14 |
| `N=250` (250 / 602) | Rust | 0.067 | 0.012 | 0.0030 | 10.394 | 0.0032 | 9.233 | 0.0108 | - |
| `N=250` (250 / 602) | C | 0.084 | 0.004 | 0.0020 | 0.876 | 0.0020 | 0.871 | 0.0005 | 6.76 |
| `N=500` (500 / 1,216) | Rust | 0.123 | 0.025 | 0.0061 | 41.020 | 0.0062 | 35.882 | 0.0218 | - |
| `N=500` (500 / 1,216) | C | 0.153 | 0.007 | 0.0045 | 4.120 | 0.0050 | 4.070 | 0.0010 | 26.13 |
| `N=1000` (1,000 / 2,438) | Rust | 0.214 | 0.056 | 0.0129 | 161.556 | 0.0133 | 141.264 | 0.0430 | - |
| `N=1000` (1,000 / 2,438) | C | 0.290 | 0.012 | 0.0090 | 17.196 | 0.0100 | 17.080 | 0.0040 | 104.63 |
| `N=2000` (2,000 / 4,912) | Rust | 0.382 | 0.102 | 0.0292 | 647.031 | 0.0315 | 570.623 | 0.0851 | - |
| `N=2000` (2,000 / 4,912) | C | 1.073 | 0.026 | 0.0265 | 69.754 | 0.0290 | 70.228 | 0.0140 | 421.06 |

Each doubling of subgraph size roughly quadruples both runtime and C arena usage (`1.14 -> 6.76 -> 26.13 -> 104.63 -> 421.06 MiB`), confirming the `O(|V| * |E|)` cost of rebuilding `List Edge` without flat indexed buffers. At `N=2000`, Muro-emitted C is about 2,420x to 2,630x slower than hand-written CSR binary-heap C, and Muro-emitted Rust is about 18,100x to 22,200x slower than hand-written CSR `BinaryHeap` Rust (with `dijkstraRoutes` slightly faster than `dijkstra` in Rust because `routeDistOf` unpacks `RouteEntry` directly without allocating `muro__Pair` wrappers as `distEntryPair` does in `distOf`). Route reconstruction itself (`routeOf`) takes 0.014 ms in C and 0.085 ms in Rust at `N=2000`.

## bmssp.muro

Proved pieces of deterministic single-source shortest paths beyond Dijkstra, on the directed graphs with `Nat` edge weights from [`dijkstra.muro`](#dijkstramuro). The sorting-barrier algorithm is Duan, Mao, Mao, Shu and Yin (STOC 2025, arXiv:2504.17033). This book does not contain the BMSSP recursion, a top-level shortest-path run, or a complexity bound.

Checked evidence, with no axioms and no holes:

- Path labels (`mkLabel` of distance, hop count, endpoint, and the reversed ancestor list), bounds (`bFin` and `bInf`), and backward paths (`BPath`).
- The partial-sorting block structure. `dsInit`, `dsInsert`, `dsBatchPrepend`, `dsPull`, and `dsRemoveKeys` preserve `PartDSInv`. Public runs: `dsInit`, `dsBound`, `dsBlockCap`, `dsToList`, `dsIsEmpty`, `dsSize`, `dsLookup`, `dsInsert`, `dsBatchPrepend`, `dsPull`, `dsRemoveKeys`.
- The ghost optimal label table `optTable` and `optLabel`. A recorded label is realized by a backward path from the source, and it is `LabelLe` every backward path to that vertex. Forward paths are covered through `pathToBPath`. The source entry is `initLabel`. `optLabel-unreachable` says an absent vertex has no path. `optDist` is the distance component, and `optDist-agrees-dijkstra` says it equals `distOf v (dijkstra g src)`. `EstInv` packages the table. `OptChain` says each one-edge extension of a backward path is strictly greater in the label order, including a zero-weight edge.
- Closed equations for `sparsePath`, `denseQuad`, `zeroWeight`, `sampleGraph`, and the empty graph. Those cover a sparse path, a denser four-vertex graph, zero-weight edges and a zero-weight cycle, and unreachable vertices.

`optTable`, `optLabel`, and `optDist` are evidence. Elixir emit writes the runs and omits that evidence. The C and Rust backends refuse the book with `c:unsupported: run kvLookup`. The Bend backend refuses it because `chunkBlocksFuel` is not structural recursion.

## dominance.muro

A declared ν family, `Dom f g`: every element of `f` is at most the element of `g` at the same position. `dom-refl` proves `Dom s s`, `zeros-below` proves `Dom zeros (natsFrom n)` with the tail obligation at `natsFrom (suc n)`, and `dom-head` reads the head obligation back with `head`. Evidence only; `zeros` and `natsFrom` are emitted.

See [Streams](streams.md).

## even_dec.muro

`Dec P = P ⊎ (P → Empty)`. `evenDec` decides `IsEven n`. A decision for that predicate. Excluded middle for every type is the axiom `LEM` in `std:classical.muro`. Evidence; not emitted.

## classical.muro

Imports `std:classical.muro`. `excluded` is `LEM`. `from_neg` is `dne`, the proof of double-negation elimination from `LEM`. `zero` is a `run` and does not mention either. `LEM` is an axiom. `dne` is a proof. Checking this file prints `excluded`, `from_neg`, and `dne`, each `depends on classical.LEM`. `zero` is silent, and it is emitted.

## drinker.muro

The drinker paradox. For an inhabited domain and a predicate, some element is such that if it satisfies the predicate, every element does. A predicate family `Π (_ : A) → Type` is not a valid data parameter, so a polymorphic dependent pair over an arbitrary predicate cannot be declared. A witness type on a closed domain does check. This book keeps the elimination form so the theorem is for an arbitrary domain and predicate. Every consequence of such an element holds.

`someone` is the inhabitant. `All` is the proposition that everyone drinks. `from_all` and `to_all` identify `All` with `Π (y : D) → Drinks y`. Those are hypotheses, not axioms. A written `Π` is not an evidence term, so `LEM` cannot take the quantifier itself. `counterexample` turns "not everyone" into a non-drinker by `dne`. The proof matches `LEM` at `All`. On the left, the given inhabitant is the witness, because the consequent holds. On the right, the non-drinker is the witness, because the implication is vacuous. It does not decide which. The only axiom is `LEM`, imported from `std:classical.muro`.

The proof is non-constructive, so a `run` cannot use it. A `run` that reaches the theorem reaches `LEM`, the checker refuses that run, and it is not emitted. `zero` does not mention the theorem. Checking this file prints `counterexample`, `drinker`, and `dne`, each `depends on classical.LEM`. `zero` is silent, and it is emitted.

See [Library](library.md#classicalmuro) and [The wall](wall.md#axioms).

## either_run.muro

A `run` sum. `fromLeft` emits `{:left, _}` / `{:right, _}`.

See [Either and Dec](either.md).

## list.muro

Imports `std:list.muro` and declares nothing of its own. `List`, membership, `length`, `lookup`, and `ones2` live in the library ([Library](library.md)). `length-ones2` is `refl`.

## second_field.muro

A match on a constructor with two fields puts both fields in place. It imports `std:list.muro`. `drop1 (cons y ys)` is `ys`, and `drop1-cons` is `refl`. The false equation is `bad_second_field.muro`.

## maybe.muro

Imports `std:maybe.muro` and declares nothing of its own. `Maybe`, `fromMaybe`, `isJust`, and `isNothing` live in the library. `fromJust1` is `refl`. The type argument is erased.

## even_odd.muro

`even` and `odd` call each other and descend on the same `Nat` argument. `even-two` is `refl`.

## tree.muro

Binary trees of structure (no payloads). `size` descends on both children.

## vec.muro

`Fin n`, `Vec A n`. In the book, `lookup` can erase the proof that the index is in range. Host emit of that lookup is tested, not proved equal to the book, and not verified compilation of a bounds-free function. `vhead` and `vtail` match a `Vec A suc(m)` with a motive that computes from the index (`Vec A (pred k)`), and `lookup` recurses on the tail. `lookup-ok` is `refl`.

See [Data](data.md) and [Indexed data](indexed.md).

## pair.muro

`let (x, y) = p in plus x y` opens an affine pair once. `addPair`, `swap` (run); `three-ok` and `swap-ok` are `refl`. `let` emits a pattern match.

See [Terms](language.md).

## result.muro

`Result E A` with constructors `ok` and `error`: a failing `run` function returns a sum, and the constructor names are the Elixir tags `{:ok, _}` / `{:error, _}`. `pred`, `orZero` (run); `pred-two` and `pred-zero` are `refl`.

See [Emit](emit.md).

## repr.muro

Host representations for input and output types. `Bool` is `boolean`. `Entry` is a map with an optional `Maybe Bool`. `Shape` and `Outcome` are choices of tagged maps, and `empty` and `absent` are `nil`. `toggle`, `flip`, `describe`, and `widen` are run. `toggle-on` and `describe-none` are `refl`.

`mix muro.emit examples/repr.muro` writes `decode_entry` and `encode_entry` next to `toggle`. Decode returns `{:ok, value, table}`. Encode takes that table. A host calls decode, then the run function, then encode. See [Host representations](repr.md).

## repr_names.muro

Free-form names, a map keyed by those names, and a stated fallback. `Key` is `wild` for `"*"` and `named` of an interned `Nat` otherwise. `Entry` maps `"relation"` to a `Key` and `"read"` to `optional (boolean else false)`. `Template` is a one-field newtype, and its repr is `map_of Key => list Entry`. `reads-off` sets every flag to `just false`. `count-entries` counts the entries. `off-wild` is `refl`.

See [Host representations](repr.md).

## fnv.muro

32-bit FNV-1a over a monomorphic list of `U8`. The offset basis is 2166136261 and the prime is 16777619, each built by shifts of one. `hashEmpty` is the basis. `hashA` hashes the byte 97 and is 3826002220. `fnv-empty` and `fnv-a` are `refl`. `ByteList` stores the byte by value, one cell per octet. It is not the kernel `Bytes`, and it is not `std:list.muro`.

See [Machine numbers](machine.md).

## bytes.muro

Kernel `Bytes` and `Slice`. A literal is `b"…"`, with `\\`, `\"`, `\n`, `\r`, `\t`, and `\xHH`. `b"é"` is two octets and `"é"` is one scalar. `b"\xFF"` has length one. `bytesCat`, `bytesLen`, `bytesEq`, `slice`, `sliceGet`, `sliceUntil`, `sliceAfter`, `sliceFold`, and `strBytes` reduce on closed literals, and those equations are `refl`. `examples/bytes-uncons.muro` imports `std:maybe.muro` and reduces `sliceUncons`.

See [Terms](language.md#bytes).

## word_match.muro

`match` on `WBool` and on `Opt`. `wtrue` and `wfalse` are the bool arms. `wsome` and `wnone` are the option arms. A closed `bytesEq` and a closed `sliceGet` reduce, and the equations are `refl`. A `match` may return a `Slice`. `dropCR` returns its argument, or one octet of it, and that octet is a view of the same buffer.

See [match](language.md#match).

## unboxed.muro

A product of two `U64` fields and a `Slice`, declared `unboxed data`. `scan` is `sliceFold` of that product over the buffer. A newline changes the mark and replaces the view with `sliceUntil` of the original buffer. `scan b"abcd"` is four, zero marks, and the whole buffer. `scan b"ab\ncd"` is five, one mark, and `b"ab"`. Both equations are `refl`. The view is a span of the buffer the fold was given. `Cell` is ordinary data, so `bump` allocates one object.

See [An unboxed product](data.md#an-unboxed-product).

## word_kind.muro

`nested` subtracts one length from another plus one: `subi (sliceLen s) (addi (sliceLen rest) (toU64 1))`. `mask` is a nullary `U64`, `toU64 7`. `masked` is `andi` of its argument and `noti mask`. `nested b"ab" b""` is `toU64 1`. `masked (toU64 255)` is `toU64 248`. Both equations are `refl`.

See [Machine numbers](machine.md).

## request-line.muro

The method and the path of one request line, as `Slice` views. `method` is the prefix before the first space. `path` is the next word. `GET /feed HTTP/1.1\r\n` gives `b"GET"` and `b"/feed"`. A missing space leaves the path empty. An empty path, two spaces in a row, is the empty view at that point. No status line, no headers, no routing.

## fnv_slice.muro

32-bit FNV-1a over a `Slice`. The basis and the prime are the same numbers as `fnv.muro`, written as closed `U32` literals. `hash b""` is the basis. `hash b"a"` is the next step. `fnv-empty` and `fnv-a` are `refl`. The book does not import `fnv.muro`.

## levenshtein_buf.muro

Wagner-Fischer edit distance of two `Slice` values on one `Buf U32` row. `withBuf` allocates the row, `init-row` writes `j + 1` through `sliceFold`, and each later row updates that buffer in place. The distance is `bufGet` of the last cell. `put-init`, `cell-write`, `cell-up`, and `step-row-go` keep each lambda in `Data`. C lowers the book. The other execution backends refuse a buffer term. The page is [Emit](emit.md).

## nx_add.muro

`addI` is wrapping `I64` addition. `addt` and `packI` are still Nx, and `doubled` is `[2, 4]` after `Nx.to_flat_list/1`.

See [Machine numbers](machine.md).

## path_quot_tower.muro

Imports `std:list.muro` and `std:path.muro`. Factors two concrete first-order `run` implementations - an unsorted pending work queue with adjacent-swap reordering (`runWorkQueue : Nat → List Nat → List Nat`) and a compacted load accumulator (`runAcc : Nat → Nat → Nat`) - through one shared walled set-quotient specification `LoadQuot := Quot (List Nat) SameLoad` with untruncated observable `qLoad : LoadQuot → Nat` (via `natIsSet`). Proves functoriality, action-lifting, and iterated commutation (`qStep-id-law`, `qStep-comp-law`, `qActionStep-beta`, `qStep-iter-comm`) plus cross-implementation agreement (`workQueue-acc-quot-agree`, `workQueue-acc-load-agree`), and passes the erased proof across the wall into `migratedTotalLoad`, emitting cleanly with zero proof residue.

See [Library](library.md#pathmuro) and [Proofs](proofs.md).

## quotient_algebra.muro

Imports `std:path.muro`. Demonstrates both surface `quotient` presentations: Form A (`quotient Mod2 := Nat / SameParity`) with `Mod2-cls`, `Mod2-eq`, `Mod2-rec` (`mod2Bit-beta` by `refl`), `Mod2-map` (`mod2Step-beta` by `refl`), and `Mod2-indPath` (`mod2Step-invol`); and Form B algebraic presentations (`quotient BagH (B : Type) : Type where ...` with `nilB`, `consB`, `swapB` and `quotient CMon : Type where ...` with `zeroM`, `ofNat`, binary recursive `addM`, `addM-zeroL`, `addM-comm`, and `addM-assoc`), eliminating directly into `Nat` via `BagH-rec` and `CMon-rec` (`bagSize-beta` and `evalCMon-beta` by `refl`), deriving `addM-zeroR` purely algebraically via `CMon-elimPath`, and passing an erased `CMon` reordering witness into the first-order `run` function `batchSum` (`batchSum-sample` by `refl`), emitting cleanly with zero raw-carrier or proof residue.

See [Grammar](grammar.md#surface-quotients) and [Library](library.md#pathmuro).

## real_hybrid.muro

Imports `std:real-comp.muro` and `std:real-class.muro`. `twoReal` is `2`, `rootTwo` is `sqrt twoReal` with an erased constructive `Nonneg` witness, `rootTwoPlusOne` is `add rootTwo oneR`, `bracketRootTwo` calls `compare` at precision `1/32` to bracket `rootTwo` in `(5/4, 3/2)` as `(lt, gt)`, and `verifiedSumSample` consumes an erased constructive `QReal` path equation `{qrAdd (qcls x) (qcls y) ≡ qcls (add x y) : (_ : I) → QReal}` across the wall and evaluates `approxAt (add x y) k`. Constructive `evidence` checks `rootTwo-at-2` (`45/32`), `bracketRootTwo-eq`, and `two-plus-one-qreal` with zero axioms. Classical `evidence` proves `twoPlusOne-agree`, `double-oneR-agree` (using `embed_ofDyadic_one`), `qreal-neg-rootTwo-agree` (lifting negation agreement to `QReal` via `embedQReal`), and `classical-irrational-power`. Emit writes only the computable `run` definitions and omits `CReal`, `LEM`, `embed`, and `QReal`.

See [Reals](reals.md#the-bridge) and [Library](library.md#real-compmuro).

## real_proj.muro

`EvReal` is an evidence Cauchy real: a sequence of non-negative dyadics, a modulus, and the Cauchy property, written as a spec telescope. `proj_ok` derives an absolute error from a checkable witness. The residual `hold` returns its `F32`, and the evidence is erased. The triangle step `triBound` is proved in the book from natural-number lemmas. There is no axiom. Checking the file prints no axiom dependency.

See [Reals](reals.md#evidence-cauchy-real).

## real_proj_nx.muro

Imports `real_proj.muro`. `addF` adds a `Tensor F32` to itself with `addt`. The emitted call is `Nx.add`. The real argument is erased.

See [Reals](reals.md#evidence-cauchy-real) and [Machine numbers](machine.md).

## exact_reals.muro

Imports `real_proj.muro`. `Rq` is a signed rational `s * n / (suc d)`. `cmpR` decides the order, and `cmpR-sound` is `OrdR`. `enclose` takes a precision. A pure expression encloses as `pt` of its denoted rational at every precision (`enclose-sing`). An operation joins the child enclosures at that precision. At precision `0`, `sqrtE 2 0` encloses as `[7/5, 3/2]`, with the square inequalities `sqrt2-lo-sq` and `sqrt2-hi-sq`. `addE` of that interval and the point `1` encloses as `[12/5, 5/2]` (`sqrt-plus-one`). A positive precision encloses `sqrtE` by `sqrtAt`. `sqrt-width` says the width is `1/2^p`. `sqrt-sand` is the square sandwich. `sqrt-shrink` says `1/2^(p+1) ≤ 1/2^p`. `enclose` of `exp1` is the constant interval `[2, 3]` at every precision. `exp-ge-two` says the partial sum at `suc n` is at least `2`. The partial sum at `0` is `1`, and it is outside that bound. `exp-le-three` bounds every partial sum by `3`. `expE` is `expBox` of the argument enclosure. `expAt` sums through `expCount`, the max of the requested count and the ceiling of the ratio. `exp-cover` says that count satisfies `xn ≤ count * xd` on a positive denominator, and `exp-loose-ready` is `loose-drop` at that index. On a nonnegative end the interval is the partial sum and the one-step loose tail. A negative end is the reciprocal of that bracket. The geometric majorant of the tail is not a theorem. `exp-above` says a later partial sum is at least the starting sum. `piE` is `piAt`, the Machin bracket of the partial sums of `arctan(1/5)` and `arctan(1/239)`. `atan-above-0` and `atan-below-0` pin the first brackets. `refineCmp` returns the first separation found by scanning a precision budget downward. `pure-below` says a pure strict inequality is `belowS` at every budget. `denote` of `sqrtE`, `exp1`, `expE`, and `piE` is `zeroR`. `cmpIv` returns `decided` or `notSep`. `signEncl` uses the caller verdict only in the `notSep` case, and `OracleOk` is the sign of the rational the caller supplies. `exp-decided` is `cmpIv` of the constants `expLo` and `expHi`. `exp-sign` passes `vZero` and does not use it. `roundTie` is the integer nearest to `q + r / (suc d)` when `r < suc d`, and a tie keeps the even integer. `quotGo` and `divRoundGo` keep that remainder. `formatRounded` writes that integer. `cell-eq` is the collapsed bound `2 * m ≤ lo` and `hi ≤ 2 * m`. `strict-cell` is `2 * k + 1 < lo` and `hi < 2 * (suc k) + 1`. `tie-eq` is the singleton at `2 * m + 1`. `Bin32` is data, not the kernel `F32`. There is no axiom.

See [Reals](reals.md#exact-enclosures) and [Refinable enclosures](reals.md#refinable-enclosures).

## ramanujan.muro

Imports `exact_reals.muro`. `ramanujanAt sqrtP piT steps` is `expBox steps` of the product of `piAt piT` and `sqrtAt sqrtP 163 0`. `ramSqrtPrec` is `120`, `ramPiPairs` is `16`, and `ramExpSteps` is `160`. The three counts stay arguments of `ramanujanAt`. The test emits the book and evaluates `ramanujanAt 120 16 160`. Both ends of that interval begin `262537412640768743.99999999999925`, and the high end is strictly below `262537412640768744`. A stored `rq posS n d` denotes `n / (suc d)`. The comparison is arithmetic on the emitted integers. The book has no closed evidence equation for that call. `denote` of `sqrtE`, `expE`, and `piE` is `zeroR`.

See [Refinable enclosures](reals.md#refinable-enclosures).

## gpu_kernels.muro

Imports `std:gpu.muro`. `saxpy` is a `U32` zip, `shift1` is a map of `shri`, `ident` is a gather through the identity on `Fin`, `sum32` is a reduce on `add32`, `prefixes` is a scan on `add32`, and `iota` is `ggen` of `fin32`. `capMap`, `capLet`, `capGather`, `capReduce`, and `capScan` inline a helper whose binder shares a name with a free argument. `capFree` and `capFreeAdd` inline a helper whose body names a definition that the caller scalar also spells. `inc8`, `sum8`, and `prefixes8` are the `U8` map, reduce, and scan. `prod32` is `mul32`. `mask32` is `and32`. `mapShr`, `mapShl`, `mapShr8`, `sumShr`, `prefixesShr`, `sumShl`, and `prefixesShl` inline a shift. `foldnz` and `scannz` are the sequential reference and are not kernels. `mix muro.emit examples/gpu_kernels.muro --backend wgsl --out DIR` writes the kernels and a wgpu crate.

See [GPU](gpu.md).

## gpu_f32_kernels.muro

Imports `std:gpu.muro`. `saxpy` is a zip of `fmul` and `fadd`. `clamp` is `fmin` and `fmax`. `lower` and `leq` match on `flt` and `fle`. `inv` is `frsqrt`. `scale` is `fsub` and `fmul`. `quot` is `fdiv`. `neg1` is `fneg`. `identf` is `ggatherf` through the identity on `Fin`. `halves` is `ggen` of `f32 0.1`. `negz` adds `f32 -0.0`. There is no reduce and no scan. The operators are uninterpreted in the checker. `mix muro.emit examples/gpu_f32_kernels.muro --backend wgsl --out DIR` writes the kernels and a wgpu crate. The other backends follow the table in [Machine numbers](machine.md#f32-and-tensor).

See [GPU](gpu.md) and [Machine numbers](machine.md).

## gpu_kernel_logic.muro

Imports `std:kernel.muro`. `matvec-11` is `kmatvec2` of `(2, 1)` on `[3, 4]` and `[5, 6]`, equal to `[11, 14]`. `dot-23` is `kdot` of `[2, 3]` and `[4, 5]`, equal to `23`. `swiglu-8` is the `U32` product of those vectors, `[8, 15]`. `prefixes-1` is the inclusive scan of `[1, 2]`, equal to `[1, 3]`. `sq-all` says `ksq` equals the sequential `refSq` at every length. `fuse-eq` says the one-map `fusedRms` equals the two-map `krms` at every scale and every vector. `fuse-18` is `[18]`. `sumBlocks-is-ksum` is `refl` under an erased `Div 64` witness, and `sum-empty` is `0`. `lane0`, `lane1`, `write0`, `write1`, `cell-lane0`, and `cell-lane1` are the length-2 bounds and the write map. `rmsSquare`, `rmsScale`, and `swiglu` are the `F32` square, scale, and gate product. They emit and are not equated. `kdot`, `krms`, `refSq`, and the two-map forms are not shaders. `mix muro.emit examples/gpu_kernel_logic.muro --backend wgsl --out DIR` writes the kernels and a wgpu crate.

See [GPU](gpu.md).

## using_prelude.muro

Uses `sym`, `cong`, and `pred` from the prelude and defines none of them. `before` is `pred (suc (suc 0))`. There is no Agda twin: the prelude is an Elixir book, not a kernel rule. See [Terms](language.md#prelude).

## fill/add1.muro

`add1` starts as `?`. `mix muro.fill examples/fill/add1.muro --def add1` writes `λ (n : Nat) → suc(n)`. The three closed equations are the specification. `examples/fill/add1.filled.muro` is that result, and it checks. The input does not. See [Fill](fill.md).

## Refused

`mix muro.check` fails on each of these. `even_odd.muro` is the mutual recursion that checks.

`test/fixtures/choreo_untold.muro` is a choreography the projection refuses. The coordinator chooses. The commit arm is `alice -> bob : go` and the abort arm is `bob -> alice : stop`. Alice and bob are not an end of that choice, and the arms are not the same session, so the checker reports `alice: branches commit and abort disagree` and `bob: branches commit and abort disagree`. The file is a test fixture, not an example. See [Choreography](choreography.md#a-refusal).

### bad_dup.muro

Two data types are both named `Foo`. `foo` builds the first at `0` and `bar` builds the second at `suc(0)`. One name for both types lets a match skip the branch it should check.

### bad_wrap.muro

`bad` takes `Wrap → Empty`, and `wrap` stores a `Bad`. Each declaration is strictly positive on its own. Together the negative occurrence is `Bad` inside `Wrap`, placed in a domain.

### cycle_empty.muro

`impossible` calls `helper` and `helper` calls `impossible`. Both inhabit `Empty`. Neither calls itself. The failure is the cycle, not a missing name.

### bad_stuck.muro

`bad` takes a function of a `Nat`. The `0` branch is `Bad → Empty`, and `n` is bound, so the match does not reduce. The field is still not strictly positive.

### bad_positive.muro

`mk : (D → Nat) → D`. `D` occurs in the domain of a field. Strict positivity refuses it.

### bad_alias.muro

`BadAlias := D → Nat`, then `mk : BadAlias → D`. The checker unfolds the alias and refuses the same negative field. The name `BadAlias` is not what fails.

### bad_cons.muro

`cons` has two fields. A branch with one binder and a branch with three both fail, naming `cons` and the count `2`. `list.muro` and `vec.muro` are the matches that check.

### bad_shared.muro

`ping` matches on its first argument and passes `suc(p)` as `pong`'s second; `pong` matches on its second and passes `suc(q)` as `ping`'s first. Under every choice of positions some call passes a `suc`, not a smaller variable or the argument itself, so the block is refused. `even_odd.muro` is the mutual recursion that checks.

### bad_second_field.muro

`drop1 (cons y ys)` is `ys`. The false equation `{drop1 (cons y ys) ≡ zs}` is refused; `second_field.muro` is the true one. A match on a constructor with several fields puts every field in place at once.

### bad_pair_bindings.muro

`pair-bindings.muro` is the match that checks. This file refuses a product arm that does not bind the received value. A short arm and an arm with an extra binder are the wrong arity. A constructor arm on a pair or a record is refused. A record arm with a missing field, an extra field, a duplicate field, or a field out of order is refused. `put` of the bit where the protocol sends a nat does not conform. A pair pattern on a nat, on unit, or on a vector does not cover the received value. A `case` on a pair or a record is not a case on a bit or a declared data type. A `case` on a name other than the one just bound is refused. A run of a pair does not decide an arm. A nested pattern is refused at parse: a pattern is one level.

### bad_field_choice.muro

`field-choice.muro` is the split that checks. This file refuses a field the run reads when that field does not choose an arm. A wildcard arm is `expected constructor nothing, got _`. A nat, a pair, a record, or a vector as the case payload is not a case on a bit or a declared data type. A run that does not decide an arm, a run that calls itself, a run declared later, a `let`, and a case on a name bound earlier are refused. A `let` is outside the computed fragment. An arm that does not cover the constructors does not conform.

## cshrl/

[CSHRL](cshrl.md) as a library. `lib/` holds the generic modules, written against `param` entries, and `envs/` holds the environments that supply them. Three run an agent. `envs/optimal.muro` is the return theorem: the go agent's reward stream dominates every other policy. `envs/synth_bit.muro` deploys a PredProg as a run policy on two carriers. The backends emit `bit-policy`. Propagation, version-space shrinkage, and sufficient-cegis are evidence about that run, and they are erased. `envs/maze_auto.muro` declares no feature. `mix muro.synth` checks `CoindHomo` for `(feat has-pos-reward-go)`, which prefers `stay` at `west` and `go` at `east`. `envs/maze_auto_e2e.muro` is the three-cell maze, also with no feature. `mix muro.synth` checks `CoindHomo` for `truep`, which prefers `Fwd` at `P0`, `P1`, and `P2`. `envs/placement.muro` declares no feature. The state is two rows. `mix muro.synth` checks `CoindHomo` for `(feat pair-any-0-1)`, which prefers `move` when the rows are equal or adjacent and `stay` when they are two apart. `envs/nested_bit.muro` declares no feature. The bit sits under two constructors. `mix muro.synth` checks `CoindHomo` for `(feat ctor-is-p0-0-on)`, which prefers `move` at `on` and `stay` at `off`. `envs/list_cover.muro` declares no feature. The state is a list of Nat. `mix muro.synth` checks `CoindHomo` for `(feat has-pos-reward-go)`, which prefers `stay` at the empty list and `go` at the singleton `0`. `envs/tree_cover.muro` declares no feature. The state is a binary tree of Nat. `mix muro.synth` checks `CoindHomo` for `(feat has-pos-reward-go)`, which prefers `stay` at the tip and `go` at the bin. `envs/nested_bin.muro` declares no feature. The cover is two trees that agree one field deep. `mix muro.synth` checks `CoindHomo` for `(feat ctor-is-p0-0-bin-bin-bin)`, which prefers `stay` at `bin (bin (tip 0) (tip 0)) (tip 0)` and `move` at `bin (bin (bin (tip 0) (tip 0)) (tip 0)) (tip 0)`. `envs/reachable_bin.muro` declares no feature and no `all-states`. `init` is the first of those trees. The cover is the two trees `step` reaches. `mix muro.synth` checks `CoindHomo` for `(feat ctor-is-p0-0-bin-bin-bin)`, which prefers `stay` at the first and `move` at the second. `envs/reachable_fork.muro` declares no feature and no `all-states`. `move` and `stay` reach different trees. The cover is three trees. `mix muro.synth` checks `CoindHomo` for `(feat ctor-is-p0-bin-bin)`, which prefers `stay` at `bin (tip 0) (tip 0)`, `move` at `bin (bin (tip 0) (tip 0)) (tip 0)`, and `stay` at `bin (tip 0) (bin (tip 0) (tip 0))`. `envs/tip_suc.muro` declares no feature. The state is a tip of Nat. The cover is `tip 0` and `tip (suc 0)`. `step` matches the Nat. `mix muro.synth` checks `CoindHomo` for `(feat has-pos-reward-go)`, which prefers `stay` at `tip 0` and `go` at `tip (suc 0)`. `envs/queens4.muro` is four rows and declares no feature. The cover has 18 states. Depth 0 and depth 1 name no predicate. `mix muro.synth` enumerates by size and checks `CoindHomo` for the size-4 survivor. `policy` is `eval` of that predicate. `envs/queens8.muro` is eight rows. The cover has 2058 states and is closed. `mix muro.check` accepts it. Synthesis reads 76 features and checks `CoindHomo` for the eight size-4 reach programs by the placement class lemma. The proof does not use the Finder. That synthesis is not part of `mix test`. `nice mix muro.synth examples/cshrl/envs/queens8.muro` repeats it. Check an environment; a file under `lib/` alone is refused for its unsupplied params.

```
mix muro.check examples/cshrl/envs/binary_sacrifice.muro
mix muro.check examples/cshrl/envs/synth_bit.muro
mix muro.check examples/cshrl/envs/maze_auto.muro
mix muro.check examples/cshrl/envs/maze_auto_e2e.muro
mix muro.check examples/cshrl/envs/placement.muro
mix muro.check examples/cshrl/envs/nested_bit.muro
mix muro.check examples/cshrl/envs/list_cover.muro
mix muro.check examples/cshrl/envs/tree_cover.muro
mix muro.check examples/cshrl/envs/nested_bin.muro
mix muro.check examples/cshrl/envs/reachable_bin.muro
mix muro.check examples/cshrl/envs/reachable_fork.muro
mix muro.check examples/cshrl/envs/tip_suc.muro
mix muro.check examples/cshrl/envs/queens4.muro
mix muro.check examples/cshrl/envs/queens8.muro
mix muro.synth examples/cshrl/envs/queens4.muro
nice mix muro.synth examples/cshrl/envs/queens8.muro
```

### string.muro

A string is a sequence of Unicode scalars, and an atom is a name. `"hello"` and `:hello` stay distinct. `strCat` joins two strings, `strLen` counts scalars, and `strEq` compares them. `"é"` has length one. `"e\u{0301}"` has length two. Elixir emits a binary. JavaScript emits `{ string: "…" }` and leaves the atom as a string. C, Rust, and Zig emit a pointer and an octet length. Assembly refuses the book (`c:string: run <name>`).

```
mix muro.check examples/string.muro
```

### rl_grid.muro and rl_grid_policy.muro

A batched GPU reinforcement learning environment (`examples/rl_grid.muro`) and a policy proved optimal in the CSH-RL sense (`examples/rl_grid_policy.muro`), emitted to WGSL with the existing `--backend wgsl` backend so both policy selection and environment stepping run on the GPU with no host ML framework.

- `examples/rl_grid.muro` defines a deterministic 4x4 gridworld MDP with four walls (cells 1, 5, 11, 13), an absorbing goal at cell 15 (reward 0), step reward -1, four actions (up, down, left, right, with out-of-range actions `a >= 4` leaving the state unchanged), a polymorphic pure step record `StepOut S R` ready for continuous F32 state vectors, and length-typed batched GPU kernels (`batchNextStates`, `batchRewards` in `F32`, `batchRewardCodes` in `U32`, `batchDones`, and `batchInitStart`) plus `batchRewardsExact` (`Vec Reward n`). Checked evidence proves valid states stay in bounds and outside walls on valid actions (`step-preserves-valid`, `batch-next-preserves-valid`), rewards stay in `[-1, 0]` (`step-reward-bounded`), the goal is absorbing (`goal-absorbing-step`), done flags are binary (`step-done-binary`), and each batched lane agrees with the pure single-environment step and start state (`batch-next-lane`, `batch-done-lane`, `batch-reward-lane` at the `Reward` level, `batch-reward-code-lane` at the `U32` GPU kernel level, and `batch-init-lane` via `ggen-lane`). F32-level lane equality for `batchRewards` (`Vec F32 n`) is not proved because Muro's kernel does not define identity on `F32`.
- `examples/rl_grid_policy.muro` imports `examples/rl_grid.muro` and `examples/dijkstra.muro`, computes the policy table in Muro from `dijkstra` on the 23-edge reverse grid graph, and emits the GPU policy kernel `batchPolicy` proved bit-for-bit equal to the Dijkstra policy (`policy-u32-is-dijkstra`, `batch-policy-lane`). Checked evidence (zero axioms, postulates, or holes) proves full CSH-RL optimality via structure preservation lifted through an MDP homomorphism to the distance-to-goal quotient MDP (`q-coindHomo`, `homo-trans`, `homo-reward`, `homo-value-bisim`, `homo-actionValue-bisim`, `lift-quotient-coindHomo`, `grid-coindHomo`, `restricted-coindHomo`, `grid-coinductiveHomomorphism`, `policy-cshrl-optimal`, `policy-subsumes-partial-sum`, `policy-dominates-all-policies`), value equal to negative shortest-path distance (`grid-value-is-neg-dist`), and shortest-path optimality via `dijkstra-optimal-le` (`policy-reaches-goal`, `no-faster-policy`).

```
mix muro.check examples/rl_grid.muro examples/rl_grid_policy.muro
mix muro.emit examples/rl_grid_policy.muro --backend wgsl --out out
```

### rl_cartpole.muro and rl_cartpole_policy.muro: batched GPU fixed-point CartPole and CSH-RL Synthex policy

A batched GPU CartPole environment in fixed-point integer arithmetic (`examples/rl_cartpole.muro`) and a policy proof book for the CSHRL-synthesized Synthex Boolean policy (`examples/rl_cartpole_policy.muro`), emitted to 17 WGSL compute kernels with `--backend wgsl` so both policy selection and environment stepping run on the GPU.

- `examples/rl_cartpole.muro` encodes the Barto, Sutton and Anderson (1983) / Gymnasium CartPole-v1 dynamics (gravity 9.8, cart mass 1.0, pole mass 0.1, half pole length 0.5, force magnitude 10.0, Euler step tau 0.02, termination at `|x| > 2.4` or `|theta| > 12 deg` or `step >= 500`, reward +1 per active step, 0 when done, absorbing done states) in Q11 biased `U32` fixed-point arithmetic (`S = 2048`, `BIAS = 1048576`, zero at `1048576`, actions 0 = push left -10 N, 1 = push right +10 N, out-of-range actions `a >= 2` apply zero force 0 N). Sine, cosine, and the inertia reciprocal use division-free polynomial approximations (`sin(th) ~= th - th^3/6`, `cos(th) ~= 1 - th^2/2`, `1/denom(th) ~= (66/41)*(1 - (3/41)*(1 - cos^2(th)))`), keeping 1-step position and angle error below 5e-4 against float64 CartPole-v1. Checked evidence (zero axioms, postulates, or holes) proves Taylor and reciprocal error bounds (`sin-mag-bounded`, `cos-mag-bounded`, `inv-denom-bounded`, `sin-taylor-rem-bound`, `cos-taylor-rem-bound`, `inv-denom-rem-bound`), nonzero denominator (`denom-positive`, `denom-nonzero`), state bounds preserved or episode terminates (`step-survive-valid`, `step-preserves-bounds-or-done`, `step-next-in-envelope`, `done-absorbing-exact`), no overflow under the active envelope (`biased-add-no-overflow`, `step-muls-no-overflow-u32`, `policy-sum-no-overflow-u32`, `thd-sq-no-overflow-u64`), horizon termination under every policy (`horizon-terminates`, `horizon-500-done`), and per-lane agreement of all 17 batched WGSL kernels with the single-environment `U32` step and Synthex policy (`batch-reset-lane`, `batch-policy-lane`, `batch-step-lane`, `batch-reward-code-lane`, `batch-reward-exact-lane`). F32-level lane equality for `batchRewards` (`Vec F32 n`) is not proved because Muro's kernel does not define identity on `F32`, and symbolic no-overflow proofs use checked `addc`/`subc`/`mulc` via `wlink` while WGSL kernels use wrapping `U32` ops tied by closed `refl` checks and CPU/GPU tests.
- `examples/rl_cartpole_policy.muro` imports `examples/rl_cartpole.muro` and proves properties of the exact Synthex CSHRL Boolean policy (`2 * theta + theta_dot < 0 ? 0 : 1`, tie at 0 going to 1 Right; bit-for-bit exact on the Q11 lattice and agreeing with the real-valued predicate everywhere outside `|2*theta_r + theta_dot_r| <= 3/4096`). Checked evidence (zero axioms, postulates, or holes) proves exact policy characterization (`policy-tie-right`, `policy-zero-surface-right`, `policy-biased-exact`, `batch-policy-agrees-exact`), the symbolic infinite-horizon pole invariant `PoleInv` (`|theta| <= 380/2048 ~= 10.63 deg`, `|2*theta + theta_dot| <= 750/2048`) covering all Gymnasium `[-0.05, 0.05]` pole resets (`pole-invariant-step`, `pole-invariant-forever`, `pole-invariant-no-angle-fail`, `gym-reset-in-pole-inv`), full 4D 500-step survival and concrete closed-loop coinductive trajectory dominance over every concrete policy on `OrbitRegion4D` (4,664,800 start states) and `ZeroDriftSlice4D` (9,823 zero-drift start states) (`orbit-4d-survives-500`, `concrete-orbit-return-500`, `concrete-orbit-dominates-all`, `zero-drift-step2`, `zero-drift-survives-500`, `concrete-zero-drift-dominates-all`), direct checked 500-step `U32` rollouts from the origin and four extreme `+-0.05` Gymnasium reset corners (`u32-origin-survives-499`, `u32-origin-500-done`, `u32-corner-*-survives-499`), a 512-state finite 4D bin abstraction `AbsState` mirroring `CSHRL.Core.Abstraction` (`StateAbstraction`, `project`, `embed`, `abs-section`, `policy-factors-through-abs`, `abs-reward-preserves`), CSH-RL homomorphism and coinductive survival optimality via the quotient survival MDP `QState` (`q-coindHomo`, `abs-homo-trans`, `abs-homo-reward`, `lift-quotient-coindHomo`, `abs-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-cshrl-optimal`, `abs-policy-dominates-all-policies`, `abs-policy-500-return`), and sound concrete transfer (`concrete-pole-proj-safe`, `concrete-orbit-proj-qsafe`, `concrete-orbit-reward-matches-abs`). Symbolic cart-position boundedness across the full `[-0.05, 0.05]^4` reset box (outside `OrbitRegion4D`, `ZeroDriftSlice4D`, and the checked corners) and exact concrete bisimulation outside `PoleInv` remain unproved; the 500/500 Gymnasium CartPole-v1 score of the Synthex showcase is empirical on float64, while these proofs apply to the fixed-point Q11 Muro environment.

```
mix muro.check examples/rl_cartpole.muro examples/rl_cartpole_policy.muro
mix muro.emit examples/rl_cartpole_policy.muro --backend wgsl --out out
```

### rl_cartpole_numeric.muro and rl_cartpole_synth_policy.muro: CEGAR/CEGIS synthesized CartPole policy

A numeric box-abstraction wrapper (`examples/rl_cartpole_numeric.muro`) over the verbatim Q11 CartPole dynamics in `examples/rl_cartpole.muro` and the automatically synthesized [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) policy certificate (`examples/rl_cartpole_synth_policy.muro`) generated by `mix muro.synth --on numeric` with zero hand-seeded rules, zero axioms, zero postulates, and zero holes.

- `examples/rl_cartpole_numeric.muro` imports `examples/rl_cartpole.muro` verbatim and defines the generic numeric synthesis interface (`Box`, `NList`, `StayOrMove`, `init-box`, `safe-box`, `InBoxAt`, `InBox`, `step`, `step-box`, and erased `evidence` theorems `step-box-sound`, `safe-reward`, `reward-le-max`) on the 2D pole subsystem (`|theta| <= 429/2048` rad, `|theta_dot| <= 2200/2048` rad/s, normal Gymnasium pole reset range `[-102, 102]^2`).
- `examples/rl_cartpole_synth_policy.muro` is generated from `examples/rl_cartpole_numeric.muro` by `mix muro.synth --on numeric`. Searching generic linear Feature Template Language comparisons without seeding `2*theta + theta_dot < 0`, the procedure discovers `if 2*x0 + x1 < 0 then actLeft else actRight`, refines a 176-leaf safe invariant KD-tree (210 splits), deploys `eval survivor` as `policy`, and emits `batchSynthPolicy.wgsl` (respecting `actToU32`, validated with `naga`; 3,583,233 environment-steps/sec across 4096 parallel lanes for 500 steps on Vulkan, bit-exact against the Q11 CPU reference). All CEGAR tree checks and [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) abstraction/homomorphism proofs are erased `evidence` and omitted from emitted code. Checked evidence formally proves `policy-eq-eval-policy`, `cegar-init-covered`, `cegar-tree-valid`, `concrete-inv-safe`, `concrete-inv-step`, `concrete-inv-forever`, `concrete-init-survives`, `concrete-inv-return`, `concrete-init-return`, `concrete-init-horizon-return`, `concrete-init-dominates-all`, `concrete-init-dominates-sum`, `abs-section`, `policy-factors-through-abs`, `abs-reward-preserves`, `abs-homo-trans`, `abs-homo-reward`, `abs-homo-policy-correct`, `abs-homo-solve-eq`, `abs-homo-actionAt-eq`, `abs-homo-actionValue-bisim`, `q-coindHomo`, `lift-quotient-coindHomo`, `abs-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-is-top`, `abs-policy-cshrl-optimal`, `abs-policy-subsumes-partial-sum`, `abs-policy-dominates-all-policies`, `abs-policy-dominates-returns-sum`, `concrete-init-proj-safe`, `concrete-init-reward-matches-abs`, `synth-policy-nat-agrees`, `synth-policy-u32-no-overflow`, `synth-policy-u32-witness-agrees`, `batch-synth-policy-witness-agrees`, and `batch-synth-policy-lane`. Full 4D cart position boundedness (`|x| <= 4915/2048`) over `[-102, 102]^4` is not formally proved (empirically 2048/2048 Gymnasium 4D starts survive 500 steps on GPU), and symbolic wrapping-U32-to-checked-U32 equivalence and continuous-time float64 CartPole-v1 physics are outside the fixed-point Q11 proof scope.

```
mix muro.synth examples/rl_cartpole_numeric.muro --on numeric --out examples/rl_cartpole_synth_policy.muro
mix muro.check examples/rl_cartpole_numeric.muro examples/rl_cartpole_synth_policy.muro
mix muro.emit examples/rl_cartpole_synth_policy.muro --backend wgsl --out out
```

### real_trig.muro and rl_cartpole_reals.muro: constructive sin/cos and Real/F32 error bounds for CartPole

A reusable constructive trigonometry book (`examples/real_trig.muro`) and a constructive Reals + F32/Q11 error-bound layer for CartPole (`examples/rl_cartpole_reals.muro`) stacked on `examples/rl_cartpole.muro` and `examples/rl_cartpole_policy.muro`, using absolute error and rational interval bounds and `<` comparisons with zero `F32` identity, zero axioms, zero holes, and structural recursion only.

- `examples/real_trig.muro` imports `examples/exact_reals.muro` (reusing `real_proj.muro`, `Q`, `Near`, `EvReal`, `proj_ok`, `Rq`, and `Iv`) and defines constructive alternating Taylor series `cosSum`/`sinSum` with proved Lagrange remainder brackets (`alt-trap`, `cos-taylor2-bracket`, `sin-taylor3-bracket`, `cos-taylor2-rem-scale`, `sin-taylor3-rem-scale`), refinable `Rq`/`Iv` enclosures `cosAt`/`sinAt` with ordering, nesting, and dyadic width bounds (`cos-bracket-ordered`, `cos-bracket-nested`, `cos-bracket-width`, `cos-tail-in-bracket`, and `sin-*`), Cauchy modulus `trigMod k = k` (`cos-cauchy`, `sin-cauchy`), `EvReal` witnesses (`cosEvReal`, `sinEvReal`), and `F32` projections (`cos-proj-ok`, `sin-proj-ok`, `holdCosF32`, `holdSinF32`).
- `examples/rl_cartpole_reals.muro` imports `examples/rl_cartpole_policy.muro` and defines signed rationals `QR`, signed constructive Cauchy reals (`CauchyS`, `EvSReal`, `NearS`, `AbsLeS`, `proj_ok_s`, `holdF32`), and the runnable WGSL F32 Synthex policy kernel `policyF32`/`batchPolicyF32` (`2*theta + theta_dot < 0 ? 0 : 1`, tie at 0 going to 1 Right; 18 total WGSL kernels with `batch-policy-f32-lane` proved at `U32`). Checked evidence proves per-operation error propagation (`dist-add`, `dist-sub`, `dist-lincomb-2-1`, `abs-mul-bound`, `dist-mul`, `dist-sq`, `dist-recip`, `neumann-recip-err`, `sin-poly-lipschitz`, `cos-poly-lipschitz`), Policy Margin Lemmas for both Real+F32 (`real-f32-policy-margin-lt/gt`) and Real+Q11 (`policy-margin-lt/gt`, `policy-margin-q11-quant` with `eps = 3/4096`, `policy-margin-biased-u32-lt/gt`, `policy-margin-obs-lt/gt`), honest deadzone witnesses (`deadzone-disagree-neg`, `deadzone-disagree-zero`, `deadzone-agree-origin`) showing both agreement and disagreement occur inside `|2*theta + theta_dot| <= eps`, exact rounding proofs for all 9 Q11 constants (`err-const-*`) and trig/reciprocal errors (`sin/cos/invD-q11-err-pole/valid`), 1-step perturbed and same-state CartPole-v1 error bounds on `PoleInv` (`step-err-perturbed-pole`, `step-err-same-state-pole`, `step-err-same-state-pole-full`) and `ValidExactState` (`step-err-same-state-valid`), a computable multi-step tracking recurrence outside the deadzone (`errStepPole`, `errAfter`, `multistep-tracking-step`, `multistep-tracking-err`), the deadzone-robust infinite-horizon Real pole invariant `RealPoleInv` (`|theta| <= 25/128 < 12 deg`, `|2*theta + theta_dot| <= 25/64`, robust to arbitrary policy flips inside `|2*theta + theta_dot| <= 1/64`: `real-pole-inv-step`, `real-pole-inv-forever`, `q11-policy-satisfies-deadzone`, `real-gym-reset-in-pole-inv`), the uniform infinite-horizon closed-loop pole tube (`closed-loop-pole-tube-forever`: `|thR - thQ| <= 780/2048`, `|thdR - thdQ| <= 3110/2048`), and the GPU batch bridge (`batch-cartpole-reals-link`). F32 rounding of `fl(2*theta + theta_dot)` is carried as a rational hypothesis beside the erased F32 (because Muro leaves scalar F32 ops uninterpreted), tight 500-step point-to-point tracking across deadzone crossings and full 4D Real cart-position boundedness over `[-0.05, 0.05]^4` remain open, and the 500/500 Gymnasium score is an empirical float64 showcase result.

```
mix muro.check examples/real_trig.muro examples/rl_cartpole_reals.muro
mix muro.emit examples/rl_cartpole_reals.muro --backend wgsl --out out
```

### rl_inverted_pendulum.muro, rl_inverted_pendulum_policy.muro, and rl_inverted_pendulum_reals.muro: batched GPU InvertedPendulum with a formally proved optimal [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) policy and Real error bounds

A batched GPU InvertedPendulum environment modeled on MuJoCo / Gymnasium InvertedPendulum-v5 (`examples/rl_inverted_pendulum.muro`), a [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) optimality proof book for the published Synthex 3-bit policy (`examples/rl_inverted_pendulum_policy.muro`), and a constructive Reals and F32/Q11 error-bound layer (`examples/rl_inverted_pendulum_reals.muro`), emitting 44 SoA WGSL compute kernels (35 `U32`-output environment, reward-code, and policy kernels, 2 `F32`-output reward kernels, and 7 `F32` Synthex policy kernels) with `--backend wgsl` (zero axioms, zero postulates, zero holes, zero `F32` identity, structural recursion and productive guarded coinduction only).

- `examples/rl_inverted_pendulum.muro` models the MuJoCo `inverted_pendulum.xml` / Gymnasium InvertedPendulum-v5 parameters (cart mass 10.47197551 kg, pole mass 5.01858536 kg, half pole length 0.3 m, pole transverse inertia 0.18874907 kg*m^2, gravity 9.81 m/s^2, joint damping 1.0 N*s/m and 1.0 N*m*s/rad, motor gear 100, control force in `[-3, 3]`, slider rail `[-1, 1]` m, `dt = 0.02` s, `frame_skip = 2`, conservative angle threshold `TH_TH = 409/2048 ~= 0.199707 rad <= 0.2 rad`, horizon 1000 steps) in Q11 biased `U32` fixed-point arithmetic (`S = 2048`, `BIAS = 1048576`, zero at `1048576`). Deviations from MuJoCo are documented explicitly in the book header: fixed-point Q11 vs. float64, explicit Taylor2 integration (2 substeps of 0.02 s) vs. MuJoCo float64 RK4 (empirical 1-step residuals `< 1.2e-3 m` position and `< 2.3e-3 rad` angle over `|x| <= 0.5, |theta| <= 0.18, |x_dot| <= 2, |theta_dot| <= 2`), symmetric vertical pole capsule omitting the 0.001 m lateral offset in `inverted_pendulum.xml`, rigid slider rail clamp `x in [-1, 1]` zeroing outward velocity vs. soft constraint forces, conservative `409/2048` angle bound, deterministic origin reset (external reset noise supplied via initial lane vectors), and both state-based active reward (`stepRewardExact` / `batchRewards`, +1 when `done = 0`) and Gymnasium v5 post-step healthy reward (`stepRewardV5Exact` / `batchHealthyRewards`, +1 iff `prevDone = 0` and post-step `|theta| <= TH_TH`). Out-of-range discrete GPU action codes (`a >= 8`) apply zero force (`BIAS`); continuous force inputs outside `[-3, 3]` clamp to `[-6144, +6144]`. Emits 37 SoA WGSL kernels (35 `U32`-output and 2 `F32`-output reward kernels `batchRewards`/`batchHealthyRewards`) and formally proves Taylor and Neumann-reciprocal remainder bounds (`sin-mag-bounded`, `cos-mag-bounded`, `denom-positive`, `denom-nonzero`, `inv-ratio-bounded`, `cos-taylor-rem-bound`, `sin-taylor-rem-bound`, `inv-ratio-rem-bound`), state bounds preserved or episode terminates (`step-survive-valid`, `step-preserves-bounds-or-done`, `step-next-in-envelope`, `done-absorbing-exact`), absence of `U32`/`U64` overflow and underflow via `wlink` on `addc`/`subc`/`mulc` across `fpAdd`, `fpSub`, `fpFromSignMag`, trig/reciprocal ops, all 24 active substep 1/2 multiplications, and all 14 `policyU32` operations including all `subi` ops (`biased-add-no-overflow`, `biased-sub-no-overflow`, `fp-from-sign-mag-no-overflow`, `sin-corr-le-m`, `trig-ops-no-overflow-u32`, `step-muls-no-overflow-u32`, `policy-sums-no-overflow-u32`, `thd-sq-no-overflow-u32`, `thd-sq-no-overflow-u64`), binary done and bounded rewards (`step-done-binary-exact`, `step-done-binary-u32`, `step-reward-bounded-exact`, `step-reward-v5-bounded-exact`, `v5-reward-eq-active-when-upright`), termination within 1000 steps under every policy (`horizon-terminates`, `horizon-1000-done`), and per-lane agreement of all batched `U32` WGSL kernels and composed batch step with single-environment functions (`batch-reset-lane`, `batch-policy-lane`, `batch-step-lane`, `batch-closed-loop-lane`, `batch-reward-code-lane`, `batch-healthy-reward-code-lane`, `batch-reward-exact-lane`, with `vecSync-id`).
- `examples/rl_inverted_pendulum_policy.muro` imports `examples/rl_inverted_pendulum.muro` and certifies the exact published Synthex 3-bit InvertedPendulum-v5 policy (`https://synthex.fit/showcase`, obs `[x, theta, x_dot, theta_dot]`: `L0 = -5*x_dot - 2*theta_dot + theta < 0` -> bit 0; `L1a = -6*x - 2*theta_dot + x_dot < 0` and `L1b = -7*x - 2*theta_dot + theta < 0` -> bit 1; `L2 = -8*theta - theta_dot + x < 0` -> bit 2; `s = b0 + 2*b1 + 4*b2`; `force = -3 + 6*s/7`, ties at 0 going to bit 0; empirical float64 showcase score 1000/1000) without using the Finder. Checked evidence formally proves exact biased-`Nat` (`sVal`/`ltNatBool`) policy correspondence and tie-breaking (`policy-origin-act0`, `bit0/bit1a/bit1b/bit2-tie-zero`, `bit0/bit1a/bit1b/bit2-biased-exact`, `policy-biased-exact` equating `policyExact` to the biased `Nat` formulas mirrored by `policyU32` on `|x| <= 65536, |th| <= 32768, |xd| <= 262144, |thd| <= 65536`, and `batch-policy-agrees-exact` equating GPU `batchPolicy` to `policyU32` at `U32`, tied across the wrapping-`U32` boundary by `policy-sums-no-overflow-u32`, closed `refl` checks, and CPU/GPU tests), symbolic infinite-horizon zero-drift invariance across both Phase A and Phase B of `ZeroDriftOrbit4D` (50,904 concrete Q11 start states: `zero-drift-step2-A/B`, `zero-drift-never-falls-phaseA`, `zero-drift-never-falls-phaseB`, `zero-drift-never-falls`, `zero-drift-survives-1000`), symbolic 1000-step 4D survival and concrete coinductive trajectory dominance over every concrete policy on `OrbitRegion4D` (56,600 concrete Q11 start states) under both active and Gymnasium v5 healthy rewards (`orbit-4d-survives-1000`, `concrete-zero-drift-return-1000`, `concrete-zero-drift-dominates-all`, `concrete-orbit-return-1000`, `concrete-orbit-dominates-all`, `concrete-orbit-v5-return-1000`, `concrete-orbit-v5-dominates-all`), direct checked 1000-step `U32` rollouts from the origin and four extreme `+-0.01` Gymnasium reset corners certifying `done = 0` at step 999, `done = 1` and `physFailedU32 = 0` (upright) at step 1000, and `U32` done persistence (`stepPolicyU32-done-persists`, `rolloutU32N-done-persists`, `u32-done-zero-prefix`, `u32-origin-survives-999`, `u32-origin-1000-done`, `u32-corner-pppp/mmmm/pmpm/mpmp-survives-999`), a 144-state finite 4D abstraction `AbsState` mirroring `CSHRL.Core.Abstraction` (`StateAbstraction`, `abs-section`, `policy-factors-through-abs`, `abs-reward-preserves`), [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) coinductive homomorphism and 8-action Bellman optimality via the quotient survival MDP `QState` (`q-coindHomo`, `abs-homo-trans`, `abs-homo-reward`, `abs-homo-solve-eq`, `abs-homo-value-bisim`, `abs-homo-actionValue-bisim`, `lift-quotient-coindHomo`, `abs-coindHomo`, `abs-restricted-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-cshrl-optimal`, `abs-policy-dominates-all-policies`, `abs-policy-1000-return`), and sound concrete transfer (`concrete-zero-drift-proj-qsafe`, `concrete-orbit-proj-qsafe`, `concrete-orbit-reward-matches-abs`, `concrete-orbit-v5-reward-matches-abs`).
- `examples/rl_inverted_pendulum_reals.muro` imports `examples/rl_inverted_pendulum_policy.muro` and adds signed rationals `QR`, signed constructive Cauchy reals (`CauchyS`, `EvSReal`, `NearS`, `AbsLeS`, `proj_ok_s`, `holdF32`), and 7 runnable `F32` Synthex 3-bit policy WGSL kernels (`batchF32ThM2Thd` through `batchF32Bit2`, composed into `batchPolicyF32` and formally proved per-lane at `U32` via `batch-policy-f32-lane` with zero `F32` identity; 44 WGSL kernels total). Checked evidence formally proves linear-form error bounds (`dist-l0/l1a/l1b/l2`, `absle-l0/l1a/l1b/l2-s`), Real+F32 policy margin lemmas (`real-f32-policy-margin-l0/l1a/l1b/l2-lt/gt`), Real+Q11 policy margin lemmas (`policy-margin-bit0/bit1a/bit1b/bit2-lt/gt`, `policy-margin-3bit`, `policy-margin-q11-quant` with boundary margins `8/4096`, `9/4096`, `10/4096`, `10/4096`, `policy-margin-obs-3bit`), honest deadzone witnesses (`deadzone-b0/b1/b2-disagree`, `deadzone-agree-origin`), exact rounding bounds for all 12 Q11 physics constants and 8 action forces (`err-const-*`, `err-action-force`), trig and Neumann reciprocal error bounds (`sin-q11-err`, `cos-q11-err`, `invRatio-q11-err`), interior no-rail-hit discharge for 1 substep on `|xQ| <= 1800/2048` (`no-rail-hit-of-interior`) and for a full 2-substep step on `|xQ| <= 1638/2048` when both substep states lie in `OpBoxQ11` (`no-rail-hit-step-of-interior`), perturbed and same-state 1-step (`frame_skip = 2`) error bounds against the stated Real Taylor2 model (`substep-err-perturbed`, `substep-err-same-state`, `step-err-perturbed`, `step-err-same-state`: `|dx'| <= 1271e-6 m`, `|dth'| <= 1409e-6 rad`, `|dxd'| <= 4144e-6 m/s`, `|dthd'| <= 11535e-6 rad/s`), a multi-step tracking recurrence outside the deadzone (`errStepIP`, `errAfter`, `multistep-tracking-step`, `multistep-tracking-err`), and the per-lane GPU batch summary link (`batch-ip-reals-link` linking `batchPolicyF32` to `policyF32`, `batchPolicy` to `policyU32`, and `batchClosedLoopStep` to `stepStateU32` with `policyU32`). What is not formally proved: continuous-time MuJoCo RK4 physics, soft contact constraints, the 0.001 m lateral pole offset, symbolic 1000-step survival over all of `[-0.01, 0.01]^4` outside `OrbitRegion4D` and the 5 checked U32 rollouts, `F32`-level equality for `batchRewards`/`batchHealthyRewards`, and tight 1000-step Real tracking across deadzone crossings. The 1000/1000 Synthex showcase score is an empirical float64 result.

```
mix muro.check examples/rl_inverted_pendulum.muro examples/rl_inverted_pendulum_policy.muro examples/rl_inverted_pendulum_reals.muro
mix muro.emit examples/rl_inverted_pendulum_reals.muro --backend wgsl --out out
```

### rl_swimmer.muro, rl_swimmer_numeric.muro, and rl_swimmer_synth_policy.muro: batched GPU fixed-point Swimmer and CEGAR/CEGIS synthesized gait policy

A batched GPU 3-link planar viscous swimmer environment modeled on MuJoCo Swimmer-v5 (`examples/rl_swimmer.muro`), a 5D numeric box-abstraction wrapper (`examples/rl_swimmer_numeric.muro`), and an automatically synthesized periodic traveling-wave policy and formal certificate (`examples/rl_swimmer_synth_policy.muro`) generated by `mix muro.synth --on numeric` with zero hand-seeded gaits, zero axioms, zero postulates, and zero holes.

- `examples/rl_swimmer.muro` models 3 identical planar links (`L = 1.0 m`) actuated by a discrete 2-joint torque grid `{-1, 0, +1}^2` (`JointTorque = tNeg | tZero | tPos`, `Action = mkAct u1 u2`, U32-packed as `code(u1)*4 + code(u2)`) in Q11 biased `U32` fixed-point arithmetic (`S = 2048`, `BIAS = 1048576`, `dt = 0.04 s`, `TAU = 82`, `R_OFFSET = 65536`, control cost `1/2048` per active joint). Simplifications relative to continuous MuJoCo Swimmer-v5 are documented explicitly: decoupled second-order viscous-compliant joint dynamics in place of MuJoCo's coupled 5x5 multi-body mass matrix, Coriolis terms, and hard `+-100 deg` stops; leading-order 3-link Resistive Force Theory (RFT) hydrodynamics (`gamma = 2`, conserving gauge-centered heading `thBar = th - (7/27)*(q1 - q2)`) with Q11 polynomial trig (`sin(th) ~= th - th^3/6`, `cos(th) ~= 1 - th^2/2`), matching a full nonlinear 3x3 integral RFT solver within 2.1% over 1000 steps on the earlier period-12 gait (4.908 m vs. 4.811 m); discrete 9-action torques instead of `[-1, 1]^2`; and Q11 fixed-point rounding. Emits 17 SoA WGSL compute kernels and formally proves `U32` no-overflow bounds via `wlink`, per-lane agreement (`batch-step-lane`, `batch-step-reward-lane`, and per-kernel `batch-*-lane` lemmas), and closed exact-vs-U32 equations.
- `examples/rl_swimmer_numeric.muro` imports `examples/rl_swimmer.muro` verbatim and defines the graded numeric synthesis interface on the 5D active state `(q1, q2, dq1, dq2, thBar)` with MuJoCo's `[-0.1, 0.1]^5` reset box (`[-205, 205]^5`), `safe-box` (`|q1|, |q2| <= 4096`, `|dq1|, |dq2| <= 28000`, `|thBar| <= 205`), `reward-offset = 65536`, `target-rate-num = 65741`, `target-rate-den = 1`, O(1)-reducing box transformers `step-box`, `reward-box-lo`, and `reward-box-hi`, and formally proved `step-box-moves`, `step-box-sound`, `reward-box-lo-sound`, and `reward-box-hi-sound`.
- `examples/rl_swimmer_synth_policy.muro` is generated from `examples/rl_swimmer_numeric.muro` by `mix muro.synth --on numeric` (GPU-batched exclusively through Muro-emitted WGSL shaders via `Muro.Emit.Wgsl.write/3` across periods up to 32, 14 env + 8 rollout kernels, with bit-exact Elixir CPU fallback). Without seeding any gait, the synthesizer discovers a 30-step periodic traveling-wave policy (`axis0`: `if ((phi + 12) mod 30) < 15 then tNeg else tPos`; `axis1`: `if ((phi + 6) mod 30) < 15 then tNeg else tPos`; steady-state concrete net reward rate rises from `+251.0` to `+382.53` Q11/step = `+0.1226` to `+0.1868 m/s` net of control cost, while raw physical `vx` rises from `+253.0` to `+384.53` Q11/step = `+0.1235` to `+0.1878 m/s`), refines 30 phase-indexed Bellman-Ford potential KD-trees (210 splits, 293 reachable safe leaves, `cert-rate-num = 65876`, `cert-rate-den = 1`, `cert-phi-max = 29436`), and formally proves infinite-horizon safety (`concrete-init-survives`), per-step, per-period, and 1000-step horizon forward-progress lower bounds (`>= +0.1660 m/s` asymptotic net reward rate, net of control cost, conservatively bounding physical `vx` via `vx-offset-ge-reward`, strictly positive after 3 periods / 90 steps and over 1000 steps: `concrete-inv-progress-bound`, `concrete-init-return-bound`, `concrete-init-period-progress`, `concrete-cert-rate-exceeds-target`, `concrete-cert-rate-positive-net`, `concrete-init-horizon-net-progress`, `concrete-init-horizon-strictly-positive`, `concrete-init-min-periods-positive`), a faithful 5-shell (36-state, 7-tier) walled-quotient [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) abstraction (`QState := Quot AbsState AbsEquiv`, `QNat := Quot Nat NatEq` via `Quot`/`qcls`/`qeq`/`qrec`/`quotIndPath`/`quotIndPath2`) partitioning `safe-box` into 5 nested contracting concrete shells (`safe-shell-0..4`) with real 9-action transitions, inner-shell all-action safety, multi-step inward coasting recovery, and concrete reward bounds (`classify-box`, `c-classify-box-sound`, `abs-move-sound`, `abs-shell-all-actions-safe`, `abs-shell-recovery-witness`, `c-core-coast-ub-lt-cert`, `abs-shell-reward-sound-0..4`, `abs-safe-reward-sound`, `abs-phase-action-reward-lo/hi`, `abs-shell-action-reward-lo/hi-0..4`, `abs-safe-action-reward-lo/hi`, `safe-corner-exit-witness`, `c-tier-safe-le-tube`, `abs-section`, `policy-factors-through-abs`, `abs-homo-*`, `abs-coindHomo`, `abs-coinductiveHomomorphism`, `abs-policy-is-top`, `abs-policy-cshrl-optimal`, `abs-policy-dominates-all-policies`, `concrete-init-proj-safe`, `concrete-init-tracks-abs-return`), strict concrete 1000-step horizon return dominance over all 9 constant actions from `init-box` (`concrete-const-return-ub`, `concrete-init-beats-all-const-actions`), and GPU kernel agreement (`next-phase-u32-agrees-all-phases`, `batch-next-phase-lane`, `synth-policy-u32-agrees-all-phases`, `batch-synth-policy-witness-agrees`, `batch-synth-policy-lane`). All 19 emitted WGSL shaders pass `naga`, and live Vulkan execution over 4096 parallel lanes for 1000 steps (4,096,000 environment-steps) agrees bit-for-bit with both the Rust CPU reference and Muro's emitted Elixir step in 275 ms (14.9M environment-steps/sec) with `+7.379 m` to `+7.442 m` net forward displacement. Global concrete optimality over arbitrary longer-period (> 32), non-periodic, or state-dependent concrete policies and continuous-time float64 MuJoCo Swimmer-v5 dynamics are not formally proved.

```
mix muro.synth examples/rl_swimmer_numeric.muro --on numeric --out examples/rl_swimmer_synth_policy.muro
mix muro.check examples/rl_swimmer.muro examples/rl_swimmer_numeric.muro examples/rl_swimmer_synth_policy.muro
mix muro.emit examples/rl_swimmer_synth_policy.muro --backend wgsl --out out
```

### rl_halfcheetah.muro: MuJoCo-faithful Gymnasium HalfCheetah-v5 dynamics

A MuJoCo-faithful implementation of Gymnasium `HalfCheetah-v5` (Gymnasium 1.4.0, MuJoCo 4.2.0, `half_cheetah.xml`) in Q40 signed fixed-point Muro (`examples/rl_halfcheetah.muro`, `S = 2^40 = 1099511627776`, arbitrary-precision `Nat` magnitude, zero overflow), checked at default fuel with zero axioms and zero holes, together with a reproducible live comparison harness (`scripts/halfcheetah_fidelity.py`).

- **Physical model:** exact 2D planar reduction of `half_cheetah.xml` (7 moving rigid bodies totaling 14.0 kg, exact body masses, COM offsets, principal Y-axis inertias, 8 collision capsules of radius `0.046 m` colliding only with the `z = 0` plane per `contype`/`conaffinity`, 9x9 Composite Rigid Body mass matrix `M(q)` plus `0.1` joint armature, Recursive Newton-Euler gravity `-9.81 m/s^2` and Coriolis/centrifugal bias vector, passive joint stiffness and damping, joint limits, clamped motor actuator gears `120, 90, 60, 120, 60, 30` on `[-1, 1]^6`, exact MuJoCo `solref = (0.02, 1.0)` and piecewise-quadratic `solimp = (0.0 clamped to 1e-4, 0.8, 0.01, 0.5, 2.0)` for geoms and `solimplimit = (0.0 clamped to 1e-4, 0.8, 0.03, 0.5, 2.0)` for joints with exact `body_invweight0` and `dof_invweight0`, pyramidal friction cone with `mu = 0.4` and `impratio = 1.0`, primal Newton QP solver using sqrt-free 9x9 `LDL^T`, semi-implicit Euler integrator with implicit diagonal damping `(M + h*diag(damping))`, `timestep = 0.01 s`, `frame_skip = 5`, and exact Gymnasium reward `1.0 * (x_after - x_before)/0.05 - 0.1 * sum(a_i^2)`).
- **Approximations and measured fidelity vs. MuJoCo 4.2.0:** the only approximations are Q40 truncation-toward-zero fixed-point arithmetic, degree-11/10 Taylor `sin`/`cos` after exact quadrant reduction to `[-pi/4, pi/4]` (error `< 1e-11 rad`), and the primal Newton QP solver's cold start from `qacc_smooth` with gradient tolerance `2/2^40`, safeguarded 1D line search bracketing `alpha` in `[0, 1]`, and fixed iteration caps (10 outer Newton steps, 10 line-search steps). The float64 version of the exact same formulation matches MuJoCo 4.2.0 to `2.65e-14` max 1-step `qpos` error (`6.59e-16` mean). Emitted Elixir from `examples/rl_halfcheetah.muro` matches the Python Q40 reference to 0 ULP across all 7000 compared env steps (3500 1-step transitions and 3500 accumulated rollout steps across all three suites = 35000 physics substeps) and achieves against real MuJoCo 4.2.0 over 20 continuous random `[-1, 1]^6` rollouts x 100 steps (2000 env steps = 10000 substeps): 1-step max `|dq| = 1.01e-9` (mean `4.93e-11`), max `|dv| = 2.27e-7`, max `|dr| = 1.35e-9` (mean `4.86e-11`), and 20-step accumulated max `|dq| = 6.47e-7` (mean `7.52e-8`); over 10 discrete random `{-1, 0, +1}^6` rollouts x 100 steps: 1-step max `|dq| = 4.56e-10` (mean `6.50e-11`), max `|dr| = 6.60e-10`; over 5 `P4-upright` periodic gait rollouts x 100 steps: 1-step max `|dq| = 2.41e-9` (mean `8.49e-11`), max `|dr| = 1.98e-9`. Divergence past ~40 to 50 steps under random tumbling matches MuJoCo's own Lyapunov sensitivity (perturbing MuJoCo's initial `qpos` by `+1e-15` yields `1.99e-11`, `2.13e-6`, and `8.46e-2` max `|dq|` at steps 20, 50, and 100).
- **Checked formal evidence:** 29 checked `evidence` definitions formally proving `clampUnitS-le-scale` (actuators clamped to `[-1, 1]`), `ctrlCostVec6-nonneg` and `ctrlCostVec6-zero`, exact symbolic Gymnasium reward decomposition and step-counter increment (`stepCont-reward-eq`, `stepDiscrete-reward-eq`, `stepDiscrete-eq-stepCont`, `stepCont-step-inc`, `stepDiscrete-step-inc`), and closed kernel checks on Q40 trig, `solimp` impedance, identity and coupled 9x9 `LDL^T`, and rest forward kinematics (`sincos-zero-eq`, `sincos-halfpi-eq`, `imp-zero-eq`, `imp-full-eq`, `imp-mid-eq`, `ldlt-ident-eq`, `ldlt-coupled-eq`, `fk-origin-torso-z-eq`).
- **Scope and honest stop on Phase 2 ([CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) policy certification) and WGSL GPU emission:** formal [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) box-CEGAR safety and forward-speed policy certification on the unsimplified 17D MuJoCo-faithful dynamics was not reached and is not claimed. Direct interval arithmetic through 9x9 `LDL^T` fails on substep 1 at `rad >= 0.01` even in free space with zero contacts (Schur-complement pivot crosses zero: `D[2] in [-0.629, 7.525]` at `rad = 0.1`, `D[4] in [-0.212, 0.352]` at `rad = 0.01`) and expands velocity width by `1.37e6x` over 5 substeps from `rad = 1e-6` (`2e-6` to `2.74`); even on an empirically upright 20-seed period-4 gait (`mean return 2165.3`, `mean vx 2.59 m/s`, `max |pitch| 0.342 rad`), the true single-step 17x17 Jacobian norm reaches `||J_1||_inf = 2790.01` (`min 25.82`, `mean 557.17`), preventing axis-aligned KD-tree box invariants without simplifying the dynamics. Q40 fixed-point arithmetic (requiring 80-bit intermediate products) and 9x9 `LDL^T` / Newton QP loops also lie outside Muro's `U32`/`F32` WGSL combinator fragment (`--backend wgsl` cleanly comments out all runs).
- **Fidelity harness flags (`scripts/halfcheetah_fidelity.py`):** runs the MuJoCo `+1e-15` Lyapunov baseline by default (also selectable standalone via `--lyapunov --skip-elixir`) alongside the Muro-emitted Elixir comparison (`--rollouts`, `--disc-rollouts`, `--gait-rollouts`, `--steps`, `--skip-elixir`); pass `--sweep` for the float64 (10x100) and Q16..Q40 (5x50) precision sweep and `--phase2-diagnostics` to reproduce all free-space interval-arithmetic, `P4-upright`, and 17x17 Jacobian measurements.

```
mix muro.check examples/rl_halfcheetah.muro
mix test test/muro_rl_halfcheetah_test.exs
python3 scripts/halfcheetah_fidelity.py --lyapunov --sweep --phase2-diagnostics --skip-elixir
```

### rl_hopper.muro, rl_hopper_numeric.muro, and rl_hopper_synth_policy.muro: MuJoCo-faithful Gymnasium Hopper-v5 dynamics and Muro-only CEGIS state-feedback policy

A MuJoCo-faithful implementation of Gymnasium `Hopper-v5` (Gymnasium 1.4.0, MuJoCo 4.2.0, `hopper.xml`) in unboxed Q40 `U64` signed fixed-point Muro (`examples/rl_hopper.muro`, `S = 2^40 = 1099511627776`, 3-limb base-`2^20` overflow-free multiplication with peak intermediate width 59 bits < 64 bits), a numeric synthesis wrapper (`examples/rl_hopper_numeric.muro`), a Muro-only CEGIS-synthesized state-feedback policy book (`examples/rl_hopper_synth_policy.muro`), and a reproducible live fidelity and outside-check harness (`scripts/hopper_fidelity.py`), all checked at default fuel with zero axioms and zero holes.

- **Physical model (`examples/rl_hopper.muro`):** exact 2D planar reduction of `hopper.xml` (4 moving rigid bodies totaling `15.820013405927004 kg`: torso, thigh, leg, foot; exact masses, COM offsets, non-zero joint anchors `leg_joint` at `(0, 0, 0.25)` and `foot_joint` at `(-0.13, 0, 0.1)`, principal Y-axis inertias, `rootx`/`rootz` slides with `qpos0[1] = 1.25`, `rooty` `+Y` hinge, `thigh_joint`/`leg_joint`/`foot_joint` `-Y` hinges with damping `1.0`, armature `1.0`, stiffness `0.0`, joint ranges `[-150 deg, 0 deg]` for thigh and leg and `[-45 deg, 45 deg]` for foot, clamped motor actuator gear `200.0` on `[-1, 1]^3`, floor-capsule contacts with `condim = 3`, `includemargin = 0.002`, `mu = 1.0` for torso/thigh/leg and `mu = 2.0` for foot, XML-overridden constant contact `solimp = (0.8, 0.8, 0.01, 0.5, 2.0)` and `solref = (0.02, 1.0)`, MuJoCo default joint-limit `solimp = (0.9, 0.95, 0.001, 0.5, 2.0)` with `margin = 0.0`, all three non-adjacent frictionless `condim = 1` capsule-capsule self-collision pairs `(torso, leg)`, `(torso, foot)`, and `(thigh, foot)`, primal Newton QP solver with sqrt-free 6x6 `LDL^T` and power-of-2 outer-direction scaling in the 1D line search, classical 4-stage RK4 integrator with `timestep = 0.002 s` and `frame_skip = 4` (`dt_env = 0.008 s`), exact Gymnasium strict health predicate `isHealthyHopper` (`z > 0.7`, `|rooty| < 0.2`, `|s[2:]| < 100`), and exact Gymnasium reward `1.0 * (x_after - x_before)/0.008 + (1.0 if healthy else 0.0) - 0.001 * sum(a_i^2)` using unclamped `a` for control cost). Because `examples/rl_hopper.muro` is closure-free with unboxed `U64`/`WBool` records, it emits cleanly to Elixir, Rust (`rustc --edition=2021 -O`, 0 ULP vs. Elixir), C, Zig, Go, and Python.
- **Approximations and measured fidelity vs. MuJoCo 4.2.0:** the only approximations are (1) Q40 truncation-toward-zero fixed-point arithmetic (adaptive radix-16/radix-2 division and 40-step exact binary-search square root), (2) degree-11/12 Taylor `sin`/`cos` after exact quadrant reduction to `[-pi/4, pi/4]` (error `< 1e-11 rad`), (3) the primal Newton QP solver's cold start from `qacc_smooth` with gradient tolerance `2/2^40`, outer-direction scaling in the safeguarded `[0, 1]` line search, and fixed iteration caps (12 outer Newton steps, 12 line-search steps), (4) the measure-zero exact-parallel capsule-capsule dual-contact case (when two non-adjacent capsules become exactly parallel and overlap within MuJoCo's parallel threshold, MuJoCo `mjc_CapsuleCapsule` emits 2 contacts while `addSelfCollision` emits at most 1 contact via `segSegClosest`), and (5) observation velocity clipping (Gymnasium `HopperEnv._get_obs()` clips `qvel` to `[-10, 10]`, while `obsAt` and policy evaluation read raw unclipped `qvel`; physics and `is_healthy` use unclipped `qvel`, and the deployed policy's velocity inputs stay well within `[-10, 10]` across all 20 seeds x 1000 steps with 0 action diffs). The float64 version of the exact same formulation matches MuJoCo 4.2.0 across 10 rollouts x 100 steps to `4.441e-16` max 1-step `qpos` error (`1.073e-17` mean) and `1.243e-14` 100-step max `|dq|`. Emitted Elixir from `examples/rl_hopper.muro` matches Python Q40 to 0 ULP across all 6,816 compared env steps (3,408 1-step transitions and 3,408 accumulated rollout steps across 50 rollouts = 27,264 RK4 substeps, exercising 1,564 floor-contact, 552 joint-limit, and 57 self-collision steps, with 0 health mismatches and peak 59-bit unsigned intermediates) and achieves against real MuJoCo 4.2.0: over 20 continuous random `[-1, 1]^3` rollouts x 100 steps (`terminate=False`), 1-step max `|dq| = 2.00e-11` (mean `5.55e-12`), max `|dv| = 9.11e-10`, max `|dr| = 4.04e-10`, 20-step max `|dq| = 1.90e-10`, 100-step max `|dq| = 6.38e-9` (mean `1.48e-9`); over 10 discrete random `{-1, 0, +1}^3` rollouts x 100 steps, 1-step max `|dq| = 2.62e-11`, 100-step max `|dq| = 5.38e-9`; over 20 healthy-terminated random rollouts (`terminate=True`, 408 env steps), 1-step max `|dq| = 1.06e-11` with 0 health mismatches. The MuJoCo 4.2.0 `+1e-15` initial-`qpos` Lyapunov baseline over 10 rollouts x 100 steps gives 20/50/100-step max `|dq| = 2.831e-15` / `6.883e-15` / `3.975e-14`.
- **Muro-only CEGIS synthesis and real MuJoCo outside check (`examples/rl_hopper_numeric.muro`, `examples/rl_hopper_synth_policy.muro`):** `mix muro.synth examples/rl_hopper_numeric.muro --on numeric --out examples/rl_hopper_synth_policy.muro` opens the numeric book through `Host.open/2`, emits the book directly to Rust (`muro_env.rs`, calling its own `obsAt`, `evalPolicy`, and `step` directly and verified 0 ULP against Muro-emitted Elixir before search), and runs two-phase CEGIS with counterexample feedback over generic [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) Feature Template Language linear half-space decision trees (`AxisProg`/`PolicyProg`), executing 1,193,289 Muro env steps in 405.31 s (2,954 steps/sec on 2 threads, 1,325 candidates, 10 rounds, 4 counterexamples added; zero Python, MuJoCo, or external RL libraries in the search loop). It synthesizes a 7-weight, 3-axis state-feedback policy (`axis0` / thigh: `if x0 - 0.25*x4 - 0.5*x8 < 0 then tZero else tPos`; `axis1` / leg: `if x1 + x7 < 0 then tPos else tNeg`; `axis2` / foot: `if 0.8125*x0 + 0.125*x3 < -0.0667 then tNeg else tPos`) achieving 32-start Muro Q40 verification `min_steps = 583`, `mean_steps = 963.28/1000`, `min_return = 1569.39`, `mean_return = 2063.04`, `mean_dx = 8.818 m`. In a post-synthesis outside transfer check on real MuJoCo 4.2.0 / Gymnasium 1.4.0 `Hopper-v5` (20 seeds x 1000 steps), the deployed Q40 policy achieves mean return `2043.48` (std `311.25`, min `1462.21`, max `2646.50`), mean healthy steps `968.05/1000` (96.80% healthy fraction, 18/20 seeds surviving all 1000 steps, min `529`), mean forward displacement `8.623 m` (max `13.192 m`), and mean forward speed `1.129 m/s` (max `1.767 m/s`).
- **Checked formal evidence and honest certification stop:** 35 checked `evidence` definitions in `examples/rl_hopper.muro`, 7 in `examples/rl_hopper_numeric.muro` (4 closed origin witnesses `obsAt-init-z`, `obsAt-init-pitch`, `obsAt-init-vx`, `obsAt-init-vz` and 3 universally quantified `stepWithProg` lifting laws `stepWithProg-reward-eq`, `stepWithProg-healthy-eq`, `stepWithProg-step-inc`), and 12 in `examples/rl_hopper_synth_policy.muro` (zero axioms, zero holes, default fuel) formally prove actuator clamping (`clampUnitS-le-scale`), control-cost non-negativity (`ctrlCostVec3-nonneg`, `ctrlCostVec3-zero`), exact symbolic Gymnasium reward decomposition, step increment, and strict health predicate boundaries (`stepCont-reward-eq`, `stepDiscrete-reward-eq`, `stepCont-healthy-eq`, `init-is-healthy`, `unhealthy-low-z`, `unhealthy-steep-pitch`), closed kernel checks on Q40 arithmetic/trig/sqrt/`solimp`/6x6 `LDL^T`/rest FK (`mul-exact-eq`, `div-exact-eq`, `sqrt-exact-eq`, `sincos-zero-eq`, `sincos-halfpi-eq`, `imp-lim-*-eq`, `ldlt-ident-eq`, `ldlt-coupled-eq`, `fk-init-torso-z-eq`, `fk-init-ankle-z-eq`), exact deployment of `evalPolicy synthPolicyProg` (`policy-eq-eval`, `closedLoop-eq-step`, `closedLoop-reward-eq`, `closedLoop-healthy-eq`, `closedLoop-step-inc`), branch-covering policy witnesses (`origin-action-eq`, `policy-witness-1..4-eq`), and direct Muro-kernel-checked real Q40 `step` closed-loop execution on an interior flexed healthy state (`closedLoopSummary-eq`, `witness-step1-summary-eq`, formally proving both post-step health and exact Q40 reward; `mix muro.mutate` kills 9/9 mutants of `synthAxis0Prog`, `synthAxis1Prog`, and `synthAxis2Prog` with 0 survivors). Global 11D box-CEGAR safety invariants and global [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) `CoindHomo` optimality over a meaningful non-vacuous abstraction keeping all 27 actions' real reward bounds are not formally proved and are not claimed (all numbers reproducible via `scripts/hopper_fidelity.py --phase2-diagnostics`): direct interval 6x6 `LDL^T` crosses zero on substep 1 at `rad = 0.005` (`D[3] in [-1.452, 2.636]`); translation-invariant midpoint-preconditioned Rump solves (`R = M(q_c)^(-1)`) achieve contraction factors `rho = 4.4810` at `rad = 0.05`, `0.7773` at `rad = 0.01`, `0.3834 < 1` at `rad = 0.005`, `0.0758` at `rad = 0.001`, and `0.0076` at `rad = 1e-4`, keeping free-flight boxes healthy for 10 floor-free steps at `rad = 1e-4` before `q3/q4 = 0` joint stops and step-11 foot landing contact (`min_floor_dist_lo = 0.00068 < 0.002`) activate the Newton QP (`||J_1||_inf` reaches `6319.51` on zero-control drop and `min 1.28 / mean 14.63 / max 84.50` across the 1000-step hopping trajectory, `||J_1||_2 max = 109.28`), while Q40 64-bit arithmetic and 6x6 `LDL^T`/Newton QP loops sit outside Muro's `U32`/`F32` WGSL combinator fragment (`--backend wgsl` emits no `@compute` kernels).

```
mix muro.check examples/rl_hopper.muro examples/rl_hopper_numeric.muro examples/rl_hopper_synth_policy.muro
mix test test/muro_rl_hopper_test.exs
mix muro.synth examples/rl_hopper_numeric.muro --on numeric --out examples/rl_hopper_synth_policy.muro
python3 scripts/hopper_fidelity.py --sweep --phase2-diagnostics --eval-policy --rust-check --skip-elixir
```

## lower-rust-verified/

[Verified Rust lowering core](lower-rust-verified.md). `rust-core.muro` defines the first-slice integer and `Option` Rust syntax, fuel-free big-step evaluators for both the Rust subset (`eval-rust`) and a deep embedding of target Muro terms (`eval-target`), the syntax-tree translator (`translate-expr`, `translate-fn`, `lower-pprog`), and the semantic preservation theorems (`preserve-expr`, `rust-lowering-preserves-semantics`, `preserve-fn`, `lower-pexpr-preserves-semantics`).

```
mix muro.check examples/lower-rust-verified/rust-core.muro
```

### clifford.muro and clifford_wgsl.muro

Formally proved `Cl(3,0)` Clifford algebra examples importing `std:clifford.muro` (see [Library](library.md#cliffordmuro)). `examples/clifford.muro` demonstrates the quotient-tower pattern (`certifiedCl3Mul` taking an erased `Cl3` agreement proof across the wall and executing `mvMul` at runtime), specializes the universal property, equivalence `Cl3 <-> MVQ`, transported reversion and grade-involution laws, anticommutation, and vector-norm theorems, and emits cleanly across CPU and proof backends. `examples/clifford_wgsl.muro` pairs `std:clifford.muro` with `std:gpu.muro` to emit 8 WGSL compute kernels (`bladeXorTable`, `bladeNegTable`, `cl3MulF32`, `cl3GradeInvF32`, `cl3RevF32`, `cl3AddF32`, `cl3ScaleF32`, `cl3MulU32`), together with formal `refl` proofs (`bladeXorMask-agrees`, `bladeNegMask-agrees`, `cl3MulU32-basis-agrees`) tying the GPU bitmask and 8-lane blade product to `std:clifford.muro` on all 64 basis pairs.

```
mix muro.check examples/clifford.muro examples/clifford_wgsl.muro
mix muro.emit examples/clifford_wgsl.muro --backend wgsl --out out
```

### cross_backend_hello.muro

A cross-backend hello world counter and phase machine (`examples/cross_backend_hello.muro`) driven end to end from the BEAM across Muro's existing Elixir, C, Rust, and WGSL (GPU via `wgpu`) emitters (`scripts/cross_backend_hello.exs`). This demo is **tested, not certified**: no proof, certificate, or compiler validation is claimed for the cross-backend crossings. Certified split execution through implementation towers is tracked in issue #679 after #673.

The first-order state has three fields: a step counter (`step`), a 4-state phase cycle (`Phase`: `pGreet -> pCount -> pRelay -> pReturn -> pGreet`), and a running checksum (`checksum' = checksum + (step + 1) + (phaseCode + 1)`). `stepVec` expresses the transition via `std:gpu.muro`'s `gfold2` over a 3-lane vector `[step, phaseCode, checksum]` paired with lane selectors `[0.0, 1.0, 2.0]`, which all four target emitters compile directly (`mix muro.emit`, `--backend c`, `--backend rust`, and `--backend wgsl --out DIR`). The book also exports `helloWord`, `phaseName`, `phaseCode`, `phaseOfCode`, `nextPhase`, `stepWord`, and `stepAt` (runnable with `mix muro.run`), together with checked internal evidence (`phase-roundtrip`, `phase-cycle-4`, and closed trajectory equations `stepAt-1` through `stepAt-5`) formally proved with zero axioms and zero holes.

The BEAM controller (`scripts/cross_backend_hello/tour.ex`) hands the 20-byte first-order wire state across each boundary (`BEAM -> C -> Rust -> GPU (WGSL) -> BEAM`, falling back to `BEAM -> C -> Rust -> BEAM` when no GPU adapter is found or `--no-gpu` is passed, and failing with nonzero status when `--gpu` is passed without an available adapter), checks encode/decode round-trips on both sender and receiver, cross-checks external hop display text against emitted `helloWord`/`phaseName`, and checks every hop step by step against `Muro.IR.Eval` (`stepVec` and `stepWord`). Minimal target glue in `scripts/cross_backend_hello/{c_hop.c,rust_hop.rs,gpu_hop.rs}` handles only wire framing, invoking the emitted code, and printing the hop line.

```
mix muro.check examples/cross_backend_hello.muro
mix muro.run examples/cross_backend_hello.muro stepAt 5
mix run scripts/cross_backend_hello.exs
mix run scripts/cross_backend_hello.exs --gpu
mix run scripts/cross_backend_hello.exs --no-gpu
```

### cross_backend_sort.muro

A cross-backend odd-even transposition sort over `U32` elements (`examples/cross_backend_sort.muro`) driven one pass per hop from the BEAM across Muro's existing Elixir, C, Rust, and WGSL (GPU via `wgpu`) emitters (`scripts/cross_backend_sort.exs`). `mix muro.check` accepts the book with zero axioms and zero holes (no postulates or unfinished terms, which does not make every theorem unconditional). Length, permutation, and multiplicity hold unconditionally for every `List U32`; `U32` orderedness is formally proved given the comparator-soundness hypothesis `AllPairsLeiSound`, which is discharged unconditionally among general specifications only for `Val8` (`sortU32-val8-spec`), the set of eight values `(0, 1, 3, 7, 19, 42, 99, 255)` rather than all 8-bit values (`demo-sort-spec` is its single demo instance). Emitted backend code and `MCS1` wire transfers are **tested, not certified** (tracked in issue #679 after #673).

`passVec` expresses one odd-even transposition pass via `std:gpu.muro`'s `gfold2u32` over a widened `Vec U32 (len + 3)` carrying `[len, pass, checksum, elem_0, ..., elem_{len - 1}]` paired with lane indices `[0, 1, ..., len + 2]`. Every comparison (`lei`), swap (`cmpMinU32`/`cmpMaxU32`), even/odd phase alternation (`andi pass 1`), pass-counter increment, and checksum update comes from code emitted from this one book (`mix muro.emit`, `--backend c`, `--backend rust`, and `--backend wgsl --out DIR`). The book proves:

- unconditional length, permutation (`Perm U32`), and multiplicity (`countU32`) preservation for every `List U32` (`oePassU32-length`, `oePassU32-perm`, `oePassU32-count`, `sortU32-length`, `sortU32-perm`, `sortU32-count`), with relating lemmas `perm-implies-length` and `perm-implies-countU32`;
- unconditional `List Bool` per-pass 0-1 diagonal progress (`evenPassB-posDiag`, `oddPassB-posDiag`, `oeRunB-posDiag`) and full `n`-pass Boolean sortedness (`oeSortB-sorted`), which are lemmas on `List Bool` and not conjuncts of `SortSpecU32`, plus preservation of an already `lei`-ordered list (`oePassU32-preserves-sorted`, `oeRunU32-preserves-sorted`);
- `OrderedToNat`, `OrderedU32`, and stacked `sortU32-spec` (`SortSpecU32`) given `AllPairsLeiSound` (`sortU32-ordered-toNat`, `sortU32-ordered`, `sortU32-spec`), discharged unconditionally for arbitrary-length `List Val8` over the eight values `(0, 1, 3, 7, 19, 42, 99, 255)` by `sortU32-val8-spec` (and for the demo input by `demo-sort-spec`), and not proved for an open `U32`;
- bounded `passVec` agreement: one-pass `refl` agreement with `encodeFrameVec` / `oePassU32` at lengths `0` through `5` for arbitrary `U32` elements and checksums (passes `0` and `1` at `n = 0..5`, pass `2` at `n = 4`, passes `2` and `3` at `n = 5`: `passVec-agrees-0-even` through `passVec-agrees-5-p3`), unconditional full-run equations to `sortU32` at lengths `2`, `3`, and `4` (`passVec-2-runs-eq-sortU32`, `passVec-3-runs-eq-sortU32`, `passVec-4-runs-eq-sortU32`), `passVec-2-sort-spec` / `passVec-3-sort-spec` / `passVec-4-sort-spec` still taking `AllPairsLeiSound`, and the eight closed hops of the 8-element default demo (`demo-passVec-hop-1` through `demo-passVec-hop-8`).

Target glue in `scripts/cross_backend_sort/{c_hop.c,rust_hop.rs,gpu_hop.rs}` contains no sorting, comparison, swap, pass-counter, or checksum logic: it encodes and decodes the variable-length little-endian `MCS1` v1 wire frame (`20 + 4 * len` bytes: 4-byte magic `"MCS1"`, `u32` version `1`, `u32` `len` with `0 <= len <= 1024`, `u32` `pass` with `0 <= pass <= 1000000`, `u32` `checksum`, and `len` `u32` elements), calls emitted `passVec` once per hop (plus `bannerWord`, `phaseName`, and `phaseOfPass` for display lines), and returns the updated wire frame. The BEAM controller (`scripts/cross_backend_sort/tour.ex`) loops around `BEAM -> C -> Rust -> GPU (WGSL)` until `n` passes have run (continuing across `BEAM -> C -> Rust` when no GPU adapter is found or `--no-gpu` is passed, and failing nonzero if `--gpu` is passed without an adapter), checks wire round-trips at every crossing, compares every hop against `Muro.IR.Eval` (`passVec` and `passState`), and verifies on BEAM that the final array is ordered, has equal length, and is a permutation matching `sortU32`.

```
mix muro.check examples/cross_backend_sort.muro
mix muro.run examples/cross_backend_sort.muro demoStateAt 8
mix run scripts/cross_backend_sort.exs
mix run scripts/cross_backend_sort.exs --gpu
mix run scripts/cross_backend_sort.exs --no-gpu
mix run scripts/cross_backend_sort.exs --elems 9,3,7,1,3
```

### verilog_alu.muro

A combinational Verilog-2001 example for `--backend verilog`: an all-nullary `AluOp` enum, a 32-bit ALU (`alu32`) with wrapping arithmetic and guarded shifts, an `unboxed data` record (`TaggedWord`) returned by `aluTagged` via submodule instantiation of `alu32`, a signed 64-bit arithmetic right shift (`signedShift`), checked addition (`safeAdd32`), `Opt` matching (`unwrapOr`), pair swapping (`swapPair`), and an unrolled 4-lane vector fold (`sum4`), alongside checked `evidence` equations that are omitted from `verilog_alu.v`. See [Verilog](verilog.md).

```
mix muro.check examples/verilog_alu.muro
mix muro.emit examples/verilog_alu.muro --backend verilog
```

## Adding a file

1. Put it in `examples/`. Use only `run` / `run internal` / `spec` / `evidence`.
2. Every binder is `(x : A)`, `(x : (c, t) A)`, `(+ x : A)`, or `(- x : A)`. A linear session endpoint is `λ¹ (s : session)`, and its arrow is `⊸`.
3. Every `match` / `rewrite` writes `motive (λ x → …)` in parentheses.
4. Recursion on `run`/`evidence` goes through `match` and a smaller variable.
5. `mix muro.check examples/your_file.muro`.
6. If it belongs in CI, add parse/check/emit in `test/muro_check_test.exs`.

Do not edit Agda or `lib/muro/*.ex` to make a program work. If the program is allowed by the grammar and the checker refuses a term that should check, that is a kernel bug — a different job. See [For agents](for-agents.md).
