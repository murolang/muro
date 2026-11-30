---
title: Visual explorer
slug: explorer
order: 24
summary: muro_visor draws a checked book, including a family's hold rules and a recorded run. The compiler does not start it.
---

# Visual explorer

`muro_visor` is a read-only view of one checked book. It is its own package, with its own versions. The compiler and the release binaries do not depend on it.

`muro ui path.muro` prints how to install it. It does not start the explorer. Add muro_visor to a Mix project, fetch its dependencies, and open the book with the Mix task:

```
{:muro_visor, "~> 0.5.2"}
mix deps.get
mix muro.ui path.muro
```

From a checkout of this repository the task lives in `ui/`:

```
cd ui && mix deps.get && mix muro.ui path.muro
```

The page listens on port 4017. `mix muro.ui` prints the URL of the address it binds and opens it: `http://127.0.0.1:4017/` for IPv4 loopback, `http://[::1]:4017/` for an IPv6 address, and `http://localhost:4017/` for a hostname. It opens on the meetings. Each meeting is listed under its base session, in source order: the name, the two conforms, the base session, the step count, and a refinement such as `{d ≤ w}` when the session carries one. Choosing a meeting patches `?meet=` onto the URL, so `http://127.0.0.1:4017/?meet=wire` opens that meeting. The focused view is a sequence diagram of the configuration graph the checker recorded. Two lanes are the two conforms, each headed by its name and its session (the base session, or `dual` of that base). Each step is a row: an arrow from the sender to the receiver, labelled with the value or type sent, and the choice branch for `choose` and `offer`. A halted state is a terminal row (`done`, `stop`, or `end`). Beside it, a context panel shows the session, its dual, the two conforms with their source locations, and a checked badge. A click on a conform opens that definition in Detail.

All definitions, at `?view=all`, is the whole book: one node for each spec, evidence, and run, and one edge for each use. Nodes sit in ranks along those edges, and each edge has its own path. A use of a definition by itself is a loop. A session is a compound node. Each meeting lays out its configurations inside that box, with the transition between configurations labelled. The positions come from the same walk the checker uses. The graph pane scrolls and zooms. Detail and Outline sit beside it.

`?view=all&grades=on` lays the checker's grades over that graph. A definition whose recorded quantities are erased is faded. A definition that still computes stays at full opacity. A binder with no grade is left as it was, and it is not treated as erased. The legend names runtime and erased, and names `%1` or reuse when a binder carries that quantity. The quantities are the ones `Muro.Grade` stored on the checked book. Turning the overlay off returns to `?view=all`.

Synthesis, at `?view=synth`, draws the state graph of an environment. The states are the constructors of `State`. An edge is a step the book writes from one of those constructors to another. Opening the view does not run a search. A report from `mix muro.synth --json`, saved and opened with `?trace=` on that view, shows the version-space sizes, the surviving predicate, and whether the run was certified. The carriers named in `cex` are lit on the last round. A state is ranked when that report is certified, and unsettled otherwise. A report may also carry `rounds` and `states` beside the keys the command already prints. `rounds` is a list of `{round, versions, cex}`, and each round's `cex` is the states that were counterexamples on that round. `states` is a list of `{name, status, certificate}`, and `status` is `ranked` or `unsettled`. When those keys are absent the view uses the keys the command already prints. A later search can add the two keys without renaming the others. This version does not record a counterexample on each round inside the search. `?trace=` on `?view=synth` is that report. `?trace=` on `?family=` is the event list below. One is not read as the other.

A family is listed beside the meetings and in the same navigation. Choosing one patches `?family=` onto the URL, so `http://127.0.0.1:4017/?family=rollout` opens that family. The drawing is the hold rules, left to right, the same direction as `--backend mermaid` (`flowchart LR`). One node is one constructor of the key kind, in the order the data declaration writes them. A `for every key` step is a stadium. An edge runs from the named kind to the constructor the rule holds. `held until` is a solid stroke. `held while` is a dashed stroke. The step's `until` is the edge from that kind to the step, marked `for every key`. An `until` that names the step runs from the step to the constructor it holds. `never held`, `held while earlier unresolved`, and `held while any unresolved` are marks on the node, and they are not edges. A constructor marked `, never reverted` draws the node with a dashed stroke. A named hold then reads `never reverted`. `never held`, `held while earlier unresolved`, and `held while any unresolved` append `, never reverted` to that phrase. A constructor that carries `doc "…"` shows that string as the node's tooltip and as its grid column heading. The once band shows the step's doc. A constructor or a step without a doc draws as before. The page shows `may redeliver` and `may revert` when the family carries those marks, the contracts on the family, and each `temporal` whose meeting is the family. A temporal is the line the checker printed, `temporal <name>: holds in N reachable states, M transitions`, and the `depends on contract` line when the checker printed one. A temporal that fails is the check error, and the book does not open. The view does not draw the reachable-state graph. Selecting a node or an edge shows that rule's source, the same way a definition does. The graph pane is the size of the drawing. The Outline pane is closed on this page and can be opened. Without `?trace=` the page is the rule.

`?trace=<file>` on that page replays a recorded run. The file is a JSON array. Each event is a list, or an object with `"op"` and the same fields. `examples/keyed-release-front.json` is one:

```json
[
  ["arrive", "site", "front", 0],
  ["arrive", "site", "schema", 1],
  ["arrive", "site", "worker", 2],
  ["resolved", 0]
]
```

`key` and `kind` are strings. `kind` is the constructor name in the book, and it is not empty. `index` and `id` are integers. A negative integer is kept, and `Muro.Family.Step` refuses it. A float is not an event. The other events are `["withdraw", id]`, `["revert", id]`, `["rerun", id]`, `["meet", id]`, `["skip", key, index]`, `["drop", key]`, `["skip_below", index]`, and `["close_keys"]`. An object is `{"op": "arrive", "key": "site", "kind": "front", "index": 0}`, `{"op": "resolved", "id": 0}`, or `{"op": "close_keys"}`. The path is expanded from the working directory of `mix muro.ui`, the same way a synthesis report is.

With `?trace=`, the run is the first thing after the family line. The grid has one column per constructor, in the order of the plan, and one row per key the file touched, in the order the file first touched it. Each cell is absent, held, open, resolved, or withdrawn. An open cell is marked. A held cell says `waiting on front`, naming the kinds and not the row id. The row id stays in Detail. Selecting a held cell lights the cells it waits for, the answer of `waiting_on`, in the grid and on the graph. One line per key says what is open and what is waiting: `site: schema is open; worker waits for schema`. A `for every key` step is a band across the keys, since it belongs to none of them: held, open, or resolved, whether the set is closed, and the keys `waiting_on` still lists. The temporals are one line, `3 temporals hold`, that opens to the lines the checker printed. A control steps through the event list. `?at=N` is the state after the first N events. When `?at=` is omitted the page shows the end of the file, or the rows from before a refused event. A refused event is marked on the cell where it happened, with the refusal, beside the message that names the step number. A held row of a kind is shown ahead of an open row of that same kind. A kind that has resolved at least once stays resolved when a later sibling of that kind is withdrawn. `drop` forgets that key, and every kind on the row is absent. On `examples/keyed-release.muro` the file above leaves `front` resolved, `schema` open, `worker` held and waiting on `schema`, and `cleanup` absent. The fold is `Muro.Family.trace_run/3`. The explorer does not step a dispatcher a host owns, and it does not call the generated `check_trace`.

A family of a choreography is listed and shows the checker line, `family <name>: <choreography> per key`. This version draws the hold graph of a family of a meeting.

Selecting a node, an edge, or a configuration shows the source file, line, and column, and the definition's source at those line numbers, with that place marked. Specs, duals, the outline, and the labels on the sequence and the definition graph are coloured by the muro lexer. A selection can be made with a click or with the keyboard. Selecting an edge also shows the refusal the checker returns when that step is moved one place earlier: the process, the protocol, and the reason. A use that is not a step says there is no refusal.

The outline is split into names, signatures, layouts, and clauses, and each section can be collapsed. A backend switch redraws that outline for the same book, including while a meeting is open: the OTP GenServer (its mailbox, and the `handle_call` and `handle_info` clauses), the pure state machine, or the C, Rust, or Zig signature and closed layout, including each data type's constructor tags and fields. The switch reads the outline that emitter already builds. It does not check the book again, and it does not write code.

The explorer does not emit, and it does not change the wall. A recorded run is a pure fold of the file. The page has no control that arrives, resolves, or withdraws.
