---
title: Emit
slug: emit
order: 13
summary: Overview of every Muro emit backend, how to pick a target, and shared cross-backend rules (Nat representation, shared calls, nodes, Family JSON, Mermaid, visibility, and how values look).
---

# Emit

In brief: `muro emit path.muro --backend <target>` (or `mix muro.emit`) checks a book and emits code for the chosen target. `spec` and `evidence` definitions are erased and omitted from every run backend. Pick your language page below for commands, generated types, host integration, and limits tailored to your tooling.

## Backends

| Flag | Page | Output | Notes |
| --- | --- | --- | --- |
| (default), `elixir` | [Elixir](elixir.md) | Elixir module on stdout | runs, `repr` codecs, and order checks (sessions, choreographies, keyed families); `may fail` is `down` |
| `core` | [Core Erlang](core-erlang.md#core-erlang-backend-and-certificates) | `<stem>.core` (plus `<stem>.core.cert.muro` with `--validate`) | direct `Muro.IR` to Core Erlang for OTP `:from_core`; `--validate` emits an erasable proof-by-reflection certificate checked by `muro check` |
| `otp` | [Elixir](elixir.md#otp) | `GenServer` per conforming process | runs the `may fail` arm when the peer dies |
| `rust` | [Rust](rust.md) | `<name>.rs` | closed runs, typed session steps, typed choreography role machines; no `repr` codecs |
| `c` | [C](c.md) | `<name>.h` and `<name>.c` | closed runs and pure session steps; Mix also writes a NIF via `elixir_make`; no `repr` codecs |
| `asm` | [Cortex-M](cortex-m.md) | `<name>.s` | Nat, zero-heap, or arena-backed protocol Thumb assembly (boxed data, pairs, opaque slots) and session steppers |
| `zig` | [Zig](zig.md) | `<name>.zig` | closed runs and data types; no `repr` codecs, no sessions |
| `js` | [JavaScript](javascript.md) | `<name>.mjs`, `<name>.d.ts`, and `<name>.d.mts` | closed runs, `repr` codecs, session steppers, and `create(host)` for crosses |
| `go` | [Go](go.md) | `<stem>.go` | sessions, choreography monitors, keyed-family dispatchers, runs, streams, and `repr` codecs |
| `python` | [Python](python.md) | `<stem>.py` and `<stem>.pyi` | runs, `repr` codecs, standard-library only |
| `lean` | [Lean](lean.md) | `<stem>.lean` | data, runs, protocol machines, and closed evidence equations as `rfl` theorems |
| `haskell` | [Haskell](haskell.md) | `<stem>.hs` | Safe Haskell module: strict runs, `Nat` as `Natural`, lazy guarded streams |
| `v` | [V](v.md) | `<stem>.v` | data, runs, checked `u64` `Nat`, and session step function |
| `bend` | [Bend](bend.md) | `<stem>.bend` | Bend 2 data types and total defs |
| `cobol` | [COBOL](cobol.md) | `<stem>.cob` | free-format GnuCOBOL; a slice is a 4096-octet buffer; a longer literal is refused; a concatenation past that stops the process with status 1 |
| `rattle` | [Rattle](rattle.md) | `<stem>.rt` | linear Rust-like module with optional `--contracts` and AnTT scaffold |
| `verilog` | [Verilog](verilog.md) | `<stem>.v` | combinational Verilog-2001 modules over fixed-width words, enums, `Opt`, pairs, single-constructor records, and unrolled static vector folds; `--explain` lists refused runs; `c:mayfail` |
| `wgsl` | [GPU](gpu.md) | WGSL compute kernels and wgpu crate | U32, U8, and F32 element GPU fragment |
| `mbi` | [MBI images](mbi.md) | `<stem>.mbi` | single exported run with binder grades for `muro-beam` |
| `family-json` | [Family JSON](#family-json) | JSON hold graph | keyed-family hold graph for tooling |
| `mermaid` | [Mermaid](#mermaid) | Mermaid flowchart | keyed-family hold graph diagram |
| `exunit` | [Closed equations as tests](exunit.md) | ExUnit test module | closed equations as Elixir tests |
| `pytest` | [Pytest](pytest.md) | pytest module (+ order checker) | closed equations and protocol order tests in Python |
| `rust-test` | [Rust tests](rust-test.md) | Rust `#[test]` file | closed equations calling emitted Rust |
| `csharp-test` | [C# tests](csharp-test.md) | C# xUnit file | closed equations as C# tests |
| `fsharp-test` | [F# tests](fsharp-test.md) | F# xUnit file | closed equations as F# tests |

## Nat as a host integer

C, Rust, and Zig represent `Nat` as an unsigned 64-bit integer. C spells it `muro__nat`, a `uint64_t`. Rust and Zig spell it `muro__Nat`, a `u64`. `zero` is 0. `suc` adds one and traps when the value is already 18446744073709551615. A numeral is that literal. A numeral above that bound is refused at emit, with `nat: numeral does not fit in u64`. `match n { zero → a; suc y → b }` is `if n == 0` then `a`, otherwise `y` is `n - 1` and the arm is `b`. There is no tag and no bad-tag abort.

`toU8`, `toU32`, and `toU64` are the residue `Muro.Word` and `Muro.IR.Eval` already define: the low bits of the integer. `toI64` reads those bits as two's complement, so `toNat` of `I64` −1 is 2^64−1. `toNat` of an unsigned word zero-extends. A shift whose amount is at least the width takes the out-of-range arm. A shift by a closed numeral strictly below the width is the host shift and does not emit that test. A constant `I64` `shri` in C is the arithmetic shift, written with unsigned shifts and a sign mask and with no test of the sign bit. Rust and Zig use `>>`, which is arithmetic for a signed word. None of those conversions overflows the integer.

A `Nat` in a constructor field, an `Opt`, or a Rust pair is the integer. In C, a pair field, a stream seed, an environment capture, a polymorphic constructor field, and a function parameter or result whose written type is a bare type parameter are `muro__slot`, also a `uint64_t`. A constructor field whose natural C type would be `void *` is a `muro__slot` as well. A `Nat` or a word is the bits. A pointer, a string, or an enum is packed through `uintptr_t`. On a 32-bit host the slot is still 8 bytes, so a `Nat` fits and a pointer still fits. A spec alias of `Nat` is `muro__nat` in a field and at a function boundary. Another spec alias stays erased at a function boundary. In Zig, a parameter, a return, a data field, an `Opt`, and an environment capture are the integer. A pair slot and a stream seed stay `*const anyopaque` and hold one heap `u64`. Rust keeps a `Nat` inside `muro__Erased` as the integer.

`pred`, `plus`, `max`, `min`, `minus`, `compare`, `times`, `quot`, and `rem`, when the declaration is the library one, are one host operation. `plus` uses the same checked add as `suc`. `times` uses a checked multiply and traps when the product does not fit in 64 bits. `pred` and `minus` saturate at zero. `quot` and `rem` are `0` when the divisor is `0`, and the quotient of two values that fit stays inside 64 bits. `compare` calls `lt`, `eq`, and `gt`. A redefinition, or a mutant of the library body, keeps the emitted recursion.

Overflow past 2^64−1 traps. It does not wrap. C calls `muro__NAT_TRAP`, which is `abort` unless the build defines it, after `__builtin_add_overflow`. `muro__str_len` checks its count the same way. Rust panics with `muro Nat overflow` after `checked_add`. Zig calls `@panic("muro Nat overflow")` after `@addWithOverflow`, including a ReleaseFast build, where a bare `+` would be undefined. There is no bignum in these three images.

A Peano value of n is n heap nodes. The previous C, Rust, and Zig representation therefore cannot hold a `Nat` of 2^64 or more: the address space runs out first. A checked `u64` is never less expressive than that representation. It replaces an out-of-memory failure, or a stack overflow on a long chain, with a deterministic trap. The integer allocates nothing, which is what a bare-metal image needs, and those nine library operations are constant time.

Elixir still uses an unbounded integer. Lean emits `Nat` as Lean `Nat`. Go still uses `*big.Int`. A book that stays in the assembly Nat fragment still builds a Peano chain in its arena. In the assembly protocol image, `Nat` is the same checked 64-bit word, and `suc`, the library `plus`, and the standard `times` trap on overflow. JavaScript still uses a bigint, and its session image still refuses a nat above 100000. The C session stepper stores the integer in its `uint64_t` slot and does not cap it. A protocol bound such as `nat_at_most` is still checked.

Callers regenerate. A `Nat` parameter or result is the integer, not `muro__nat *`, `*const muro__Nat`, or `NatNode`.

The Elixir image and the native images differ at the top. `plus 18446744073709551615 1` is `18446744073709551616` in Elixir, and a trap in C, Rust, and Zig. A program that can reach that sum must not rely on either result. In a NIF the trap is an `ArgumentError`, below.

Native `Nat` removes the allocation. It does not remove the recursion depth. A run that matches on a `Nat` and calls itself on the predecessor makes one nested call per unit of the argument, so `half` or `dbl` on a very large argument can exhaust the stack and crash the process instead of trapping. That is true of every run that is not one of the nine library operations above, and it is true of a self tail call too: the emitter does not turn it into a loop, and whether the C, Rust, or Zig compiler does depends on the optimization level. `pred`, `plus`, `max`, `min`, `minus`, `compare`, `times`, `quot`, and `rem` are constant time at any argument that fits. A run that has to count to a large `Nat` should be built from them, or be given an argument whose depth the stack can hold.

## Shared calls

C, Rust, and Zig print a run after one pass over its image, `Muro.IR.Share`. Every run is pure and total, so two calls of one run on the same arguments, in the same scope, have one value. A call that every path through a term evaluates, and that appears there more than once, is bound once at the top of that term, and each occurrence reads that binding. The order of those bindings is term order, so it does not depend on the number of BEAM schedulers the compiler runs with. A call that only some paths evaluate stays where it was, so no path does work the checked term does not. An arm that aborts is a path too: it evaluates what it binds before `abort`, so a call the other arms make is not bound above a match that has such an arm. A call in the scrutinee is on every path. An arm, the body of a binder, and the value a binding holds are shared the same way inside their own scope. Before that, a call may be inlined under fresh names. The size of a run is its body after the calls inside it that this pass would inline, so a thin wrapper of a large run counts as that run. A run that folds, scans a slice, or calls one that does, is inlined when that size is at most `dup_max` nodes (160 by default), it has no fold of its own, its body is not only that scan, some argument is not closed, its inlined body is at most 1500 nodes, and its expansion holds a call, in the caller's own names, that the caller evaluates more than once once everything is inlined. `sliceUntil`, `sliceAfter`, and `sliceEq` are the scan. A run whose body only scans stays a call, so the call can be shared. A run that scans and also calls a run that folds or scans may be inlined, so that call can meet the caller's. A run larger than `dup_max`, exported or not, stays a call when copying it does not lower the caller's worst-path heavy work, and is inlined at every such site when the copy does. That work counts each fold, stream, `uncons`, and slice scan, and follows a call into the run after this same pass, so a run that only shares a fold or a scan with itself is not copied into its callers. A slice scan counts as one, whatever the slice holds. A repeated call that does not fold, stream, uncons, or scan a slice does not by itself justify the copy. An erased let does not count as that work, and a run is not given a floor of one there, so a copy that removes neither a fold, a stream, an `uncons`, nor a slice scan stays a call. Runs that call one another are charged as one component, the same whichever is asked first, so the choice does not depend on the order the runs are listed. A comparison of at most `inline_small` nodes (48 by default) whose body is a match is inlined at a match scrutinee when that match commutes onto the comparison, and the call stays when it does not. A run of at most `dup_max` nodes whose known arguments make the body smaller than the call is inlined there. A caller's name counts only when the caller binds it once, so a call over a shadowed name is not the caller's call. By default inlining grows the whole image by at most twice its own size, counted before any hoist, so it at most triples it; `grow_max:` sets that budget in nodes, and `grow_max: 0` inlines only what does not grow the image. That budget counts inlining only; hoisting adds one binding per shared call and removes the other occurrences. Runs draw on it smallest growth first, then by name, so which runs inline does not depend on book order. A run whose inlining would pass what is left is shared as elaborated. A run that fits keeps its inlined body when a hoist took place in it, or the body shrank, and its worst path does no more heavy work, counting each fold, stream, `uncons`, and slice scan through every call, than its elaborated body shared without inlining; otherwise it keeps that one and draws nothing. A copy made so a slice scan can be shared is kept only when that worst path is lighter than the copy that ignores slice scans, or the body is smaller at the same cost. A heavier path keeps the copy that ignores slice scans, and the image still grows by at most `grow_max`. A match whose scrutinee is already a constructor, a word, or a comparison fixed by an enclosing arm keeps the arm that can run. The fact holds in that arm, through a binding that does not reuse the name or a name the fact mentions, and not in a sibling arm. A match on a known pair reads the field the arm names. A generated fold or stream step is never inlined into and draws nothing on the budget; it is still shared, and it is not specialised, so the early-exit test keeps its shape. The C, Rust, and Zig render functions take `share: false`, `inline: false`, `inline_max:`, `grow_max:`, `cost: false` (the previous inlining), `spec: false` (keep every arm), `dup_max:`, and `inline_small:`. A call whose callee only shares inside itself stays a call, so a per-octet fold step keeps calling its run. That is how `framedEnd s` and `bodyShort s`, which each call `scan s`, scan once in a run that asks both. A run in which nothing is shared and no arm is dropped keeps its elaborated body. Every run is still emitted, with the same name, parameters, and result. Only `call` is shared: a word operation, a constructor, and a byte literal are not. `Muro.IR.elaborate/2` is unchanged and still mirrors `agda/Muro/IR.agda`. Elixir, OTP, JavaScript, and Cortex-M do not take this pass.

A C fold stops early when its step leaves the accumulator alone from some state on. When the step is, or calls a run that is, `match acc | c fields => match g | k => acc | ...` and `g` reads only those fields, the loop tests `g` before each octet and leaves when it takes `k`. Every later step would return that same accumulator, so the result is the same. A step of any other shape walks every octet, as before.

Two folds of one slice are one loop when each result is kept, as fields of one value, and neither fold reads the other. A fold whose start is an earlier fold of that same slice is one loop when the two steps write different fields of one struct and neither step reads a field the other writes. A nested fold of that same slice, kept beside a running field it does not read, is one loop. A fold of a different slice, a fold that stops early, a step that reads a field the other writes, and a nested fold of the remaining suffix stay separate loops. The loop is the one `Muro.IR.Eval` runs, and the C image is that loop. There is no Agda theorem for the rewrite.

On C, a match or a let in tail position writes its value where the enclosing term wants it. In a run that returns anything but a string, each arm returns. In a fold step the arm assigns the accumulator, and in a run that updates its argument in place the arm assigns through the pointer, and an arm that returns the argument unchanged assigns nothing. A nested match writes into the outer match's result and has no temporary of its own. A match in any other position, such as a scrutinee, a binding's value, or a call argument, still has its own temporary. A run that updates a by-value struct in place also updates it in place through a run it calls, when that run takes the struct and returns it on every path. `sliceUntil` and `sliceAfter` of a short literal, or of a slice whose length is a small constant, compare the octets in place. A longer slice finds the octet with `memchr`.

On Elixir, a byte fold the same tests prove is a string scan, or a search for one, two, or three octets, is `:binary.match`. The packed word is the accept state in the low three bits and the end of the match above them, masked to 64 bits. A miss runs the automaton on the last `len - 1` octets, which is the state the byte loop returns. A hot octet is one the step does not ignore. The search runs the step only there, and a false hit is the identity, so the accumulator matches the byte loop. When the fold's own stop test says every later octet leaves the accumulator unchanged, the search returns that accumulator. A fold that fails either test, including a string step gated on one index, stays the closure that walks one octet at a time. A fold that counts a run of octets in a fixed class, and stops at the first octet outside it, is `:binary.match` on the complement. The octet list is a module attribute. `@on_load` compiles that pattern into `:persistent_term` when the module loads, and the scan reads the cache. No complement means the length of the slice. A hit is the index of the first complement octet with the stop bit set, and a miss is the length. The stop bit is bit 63 of the accumulator. A count can reach any smaller power of two, so that fold stays the closure. A fold that adds one for every octet is the length. That is read off the step, and an early exit on bit 63 does not change it. An early exit on a smaller accumulator stays the closure. Recognition probes all 256 octets at each base and, once the stop bit is set, all 256 octets again, and the same samples have to agree with the interpreter. A string scan and a hot-octet search are tried first, so a class does not take them. A step gated on one index stays the closure.

On Elixir, `sliceUntil` and `sliceAfter` are `muro_btil/2` and `muro_baft/2`, inlined module helpers written only when a book uses them. The first 16 octets are scanned by pattern matching; a longer search continues with `:binary.match/2`. The needle is the byte modulo 256, as `<<b>>` was. `slice` and `sliceGet` are `muro_bsub/3` and `muro_bget/2`, and a slice is `binary_part/3`. Outside `emit_module/2` those primitives stay the closures applied in place.

On Elixir, a closed unsigned `U8`, `U32`, or `U64` operation is the integer literal it computes. A closed unsigned comparison is `true` or `false`. A closed unsigned `addc`, `subc`, `mulc`, `divi`, or `remi` is `:none` or `{:some, n}`. An open unsigned addition, subtraction, or multiplication is that host operation, and the result is masked when it can leave the width. The mask is the residue, including a negative integer. A bitwise and masks the left input only when neither input is already inside the width, so bits above the width do not appear in the result. Or, exclusive or, and a comparison mask each input that can leave the width. Division and remainder mask both inputs and are `:none` when the divisor's residue is zero. A `U64` mask that stays is `muro_u64/1`, which returns a small non-negative integer unchanged and otherwise applies the same mask. A closed unsigned `shli` or `shri` is the integer it computes. An open unsigned value shifted by a constant amount from 1 to one less than the width is `Bitwise.bsl` or `Bitwise.bsr`, masked again when the result can leave the width. A shift by 0 is the value. `I64`, a checked add, sub, or mul that is not one of those closed folds, and any other shift stay `Muro.Word` calls. A shift whose count is at least the width is zero there, and a checked operation returns an option. The C image is unchanged.

On C, a byte fold whose step returns the accumulator unchanged for every octet outside a set of one, two, or three constants advances to the next octet in that set. `muro__find2` and `muro__find3` compare sixteen octets with SSE2 and stop on the first hit. The scalar tail is that same scan, and it is the whole function where SSE2 is absent. The pointer is the first hit or the end, never a later octet. A fold of `U64` whose step is the border automaton of one fixed octet string, the matched length in the low three bits and the index above them, scans for that string. Recognition requires the step to treat the index as a pass-through: the high bits are read only to add one and pack them back, and a condition never reads them. The low three bits are the same transition at every probed index, and a move advances the high bits by one. A step that agrees with the border table at one index and not at another stays a byte loop. A hit packs the accept state with the end of the match. A miss runs the automaton on the unmatched suffix, so the packed state is the one the byte loop returns. A scalar run with no loop of its own, reached from such a byte loop, and no wider than the name step, is `always_inline` when that run is `static`. An exported run keeps an ordinary definition, and the calls in this file go to a `static` `always_inline` copy of its body. A wider run stays a call. A match on an enum of exactly two constructors, with an arm for each and no binders, is an `if` on the first tag and an `else if` on the second. Any other tag calls `abort`, the same as the `default` of a wider enum. Bool stays `true` then `false`. `Opt` and `WBool` stay the matches they were. A wider enum, and a match that is not those two arms, stays a `switch` with `abort` in the default. A fold that counts a run of octets in a fixed class, and stops at the first octet outside it, is a 256-entry table: 1 for an octet in the class and 0 for the complement. The loop stops at the first 0. The whole slice in class stores the length. A complement octet stores that index with the stop bit set. An empty class and an empty complement fall out of the loop. A string scan is tried first, then this class scan, then the byte loop. The hot-octet search is part of that byte loop. The stop bit is bit 63, and the predicate is the one the Elixir class scan uses, including a pure length whose early exit is bit 63. A step gated on one index stays a byte loop. A fold of a short literal slice whose step is a pure function of one octet is a 256-entry table, one load per octet of the literal. A step the emitter cannot read that way, and a slice that is not that literal, stay the byte loop.

## Node

`--node` writes `<stem>_node.ex` next to the file and prints that path. The book is checked first. A book that fails to check writes nothing. With no `--backend`, or with `--backend elixir`, that file is the only output. Any other backend together with `--node` is refused.

```
mix muro.emit examples/place.muro --node a
```

That writes `examples/place_node.ex`. The module is `PlaceNode`. The flag is a BEAM node name: it starts with a letter or `_`, and the rest is letters, digits, `_`, `@`, `.`, or `-`. Anything else is refused. `a` is the atom `:a`, and `PlaceNode.node/0` returns it. Every cross in the file is sent to that node.

`place away := node a` is what the checker reads. `away` is the place, and `a` is the node in that declaration. The flag is what the generated call addresses. This example spells that node `a` in the declaration and in the flag.

`place.muro` has one cross, `move cross local : away`. It is the function `PlaceNode.cross_local_at_away/1`. `local` is the scheme and `away` is the place, and both names are in the function. A second cross of that scheme at that place is `cross_local_at_away_2`. A scheme or a place that is not a plain lowercase name, or that already contains `_at_`, is not joined that way: the function is the Elixir spelling of a length-prefixed pair, so two different pairs do not share a name. The name registered on the node is the scheme as an atom when that scheme is already an atom (`:local`). A hyphenated scheme uses the same Elixir spelling as a function. The message stays `{:muro_read, scheme}` with the source string.

`cross_local_at_away` takes a timeout in milliseconds. The default is 5000, so `PlaceNode.cross_local_at_away()` uses that. The destination is `{:local, :a}`: a process registered as `:local` on the node `:a`. That process handles `{:muro_read, "local"}`, the read of the scheme. The function monitors the destination, and then calls:

```
GenServer.call({:local, :a}, {:muro_read, "local"}, timeout)
```

The function returns whatever that process replies. If the name is not registered, the monitor reports `:noproc` and the function returns `{:error, :noproc}`. If the call exits, the function returns `{:error, reason}`. Each call looks the name up again. A process that later registers as `:local` is the one the next call reaches.

A `stay` writes no function. `move stay local : home`, and both reads of `poly`, are absent from `place_node.ex`. A file whose moves all stay still writes the module, with `node/0` and no call.

A `read cross` is the same call. The scheme is the one the endpoint names, and the place is the one the reading names. The message is the read of that scheme. The payload stays on the session.

```
mix muro.emit examples/located.muro --node a
```

That writes `examples/located_node.ex`. The module is `LocatedNode`. `read cross pong-away : ping-home at away` is `LocatedNode.cross_local_at_away/1`, because `ping-home` names `local`. `pong-done` and `left-open` also read `local` at `away`, so they are `cross_local_at_away_2` and `cross_local_at_away_3`. Each one monitors `:local` on `:a` and calls with `{:muro_read, "local"}`. `read stay pong` writes no function. A reading of `poly` writes no function either: `poly` stays at `home` and at `away`.

`kept` is a `run` definition in the same file. `mix muro.emit examples/place.muro` emits it. The Elixir, C, Rust, Zig, Go, and assembly emitters omit the place, the scheme, and the move. JavaScript emits `kept` and `create(host)`, and the one cross is `cross_local_at_away`. A stay writes no call. `mix muro.emit examples/located.muro` emits `kept` on those backends. JavaScript also emits the session steppers and `create`, and the three crosses are `cross_local_at_away`, `cross_local_at_away_2`, and `cross_local_at_away_3`. See [JavaScript](javascript.md).

The BEAM runs this call. The call is trusted generated code, covered by emit tests. There is no verified compilation.

## Family JSON

`--backend family-json` prints the hold graph of each family as JSON on standard output. Nothing is written next to the book. The text ends with one newline. Spec and evidence are omitted the same way as the other backends: the book is checked first, and a book that does not check prints nothing.

One object, key `families`, in book order. A meeting family has `range` `"meeting"`, `subject` the meeting, `kind` the data name, and `constructors` in declaration order. Each rule is one object: `constructor`, `hold` (`"never"`, `"earlier"`, `"any"`, or `"named"`), and `while` and `until`. A `never`, `earlier`, or `any` rule has empty lists. A named rule lists the kinds once, while then until. A `for every key` step has `hold` `"once"`, an empty `while`, `until` a one-element list, and `node` `"once"`. A once step with no hold has `hold` `"once"`, `node` `"once"`, and empty `while` and `until`, and `"one_way": true` when it ends `, never reverted`. A family without that step has no `node` field. A constructor rule marked `, never reverted` also has `"one_way": true`. A rule without the mark has no `one_way` field. A rule object ends with `"doc"` when that constructor, or that once step, carries a doc. The key is absent when the book writes none, and `constructors` stays a list of names. A family of a choreography has `range` `"choreography"`, `subject` the choreography, `kind` null, and empty `constructors` and `rules`. `marks` is `redeliver` and `revert`. `contracts` are the entries declared on that family, in book order: `entry` is the spelling (`"in order"`, `"dense"`, `"idempotent init"`) and `skip` is a boolean. `temporals` are the formulas whose meeting is that family name. Each one has `name`, `result` (`"holds"`, `"fails"`, or `"not judged"` under `--no-judge`), `detail` (null when it holds, the checker's message when it does not), `states`, `transitions`, and `depends_on` (the contract it relies on, or null). A formula that fails check is an emit refusal: this backend prints nothing. `Muro.Emit.FamilyOutline.json/1` does not type-check. Called on a parsed book, it still records that formula, with `result` `"fails"`, the checker's message, and null counts. A book with no family is an object whose only key is `families` and whose value is an empty array.

The formulas of one family are judged on one search, as `muro check` judges them: the family is checked once and its graph is built once. The checked emit writes the verdicts and counts that check printed, so the graph is not built again. `--no-judge` emits without judging: the book is checked without searching any family graph. A temporal formula over a family is walked, so an unknown atom or a `forall` that is not over `key` is still refused, and it is not decided. A `for every key` step's obligation is not searched. Each `temporals` entry is `"result": "not judged"` with `detail`, `states`, and `transitions` null, and every other field is the text the judged emit writes. `Muro.emit_family_json(path, judge: false)` and `Muro.Emit.FamilyOutline.json(book, judge: false)` are the same in Elixir. `--backend mermaid --no-judge` checks the book the same way and prints the same diagrams. Other backends refuse the flag. Run `muro check` for the verdicts.

`mix muro.gen` writes the file when an entry sets `kind: :family_json`. The target ends with `.json` and may omit the module. The file is valid JSON. A top-level `generated_by` object names the Muro version, the book, the book sha256, the body sha256 of the outline, and the do-not-edit note. The body hash is the outline `json/1` returns, before `generated_by` is inserted. The file is not formatted.

## Mermaid

`--backend mermaid` prints the same graph as Mermaid on standard output. Nothing is written next to the book. The text ends with one newline. A book that does not check prints nothing.

A meeting family is one `flowchart LR`. A constructor no edge touches is a bare node, in constructor order, and then one edge per named `while` and `until`, in the order the rule was written. The edge runs from the named constructor to the held constructor. The label is `while` or `until`. `never`, `earlier`, and `any` are not edges. A `for every key` step is a stadium node, `name(["name"])`, placed before the edges. A once step with no hold is the same node with no incoming edge, and a rule that waits `until` it draws `released -- until --> worker`. A constructor or a once step that carries a doc is a labeled node in that place, `id["name<br/>doc"]` or `id(["name<br/>doc"])`. A quote, a hash, a colon, a semicolon, an ampersand, a bracket, a parenthesis, a backslash, a carriage return, or a newline in the label is a Mermaid entity code, and `<br/>` stays the break. A book with no docs prints the nodes this paragraph already described. A constructor marked `, never reverted` adds `classDef oneway stroke-dasharray: 4 3` and one `class <name> oneway` line per marked constructor, in book order, after the edges. A diagram with no such rule has neither line. The step's `until` is an edge from that kind to the step. An `until` that names the step is an edge from the step to the constructor it holds. A family of a choreography is one `sequenceDiagram`: participants in role order, then each message as `from->>to: label`, and a choice as `Note over role: chooses label` followed by that branch. A colon, a semicolon, a hash, a carriage return, or a newline in a label is a Mermaid entity code (`#58;`, `#59;`, `#35;`, `#13;`, `#10;`). One family is the diagram alone. Several families are separated by a blank line, and each diagram starts with `%% family <name>`. A name that is not a Mermaid identifier is a JSON string, so a quote, a backslash, a newline, a tab, or a control stays inside that string and on that line. A book with no family prints a single newline.

For the rollout whose worker is held until `registry` and `front`, then `drained` until `worker`, then `cleanup` until `drained`:

```
flowchart LR
  registry -- until --> worker
  front -- until --> worker
  worker -- until --> drained
  drained -- until --> cleanup
```

`mix muro.gen` writes the file when an entry sets `kind: :mermaid`. The target ends with `.mmd` and may omit the module. The body after the `%% ` header is this text. The file is not formatted.

## Visibility

| Tag | Elixir |
| --- | --- |
| `run` | `def` |
| `run internal` | `defp` |
| `spec` | omitted |
| `evidence` | omitted |
| `data` | omitted as a type; constructors appear only as runtime tags inside run terms |

`examples/internal_ok.muro`: `step` → `defp step`; `inc` → `def inc` calling `step`.

## How values look

| Muro | Elixir |
| --- | --- |
| `0` | `0` |
| `suc(n)` | `n + 1`, a non-negative integer |
| `tt` | `:tt` |
| 0-argument ctor (`nil`, `nothing`, `leaf`) | atom (`:nil`, `:nothing`, `:leaf`) |
| n-argument ctor | `{:ctor, args…}` |
| `left n` / `right t` | `{:left, n}` / `{:right, t}` |
| `(a, b)` | `{a, b}` |
| `let (a, b) = e in t`, `fst`, `snd` | `({a, b} = e; t)` |
| `run` Stream | `Stream.unfold/2` |
| `addi` / `addt` / `packI` | `Nx.add` / `Nx.stack` / `Nx.tensor` |
| `String` literal (`"hello"`) | `"hello"` |
| `Bytes` or `Slice` literal (`b"hello"`, `b"\xff"`) | `"hello"` or `<<255>>` |

`rewrite` emits as its body. `refl` would be `:refl` if it ever appeared in run; it should not.

A `Bytes`, `Slice`, or `String` literal of any length is written in full.

A `Nat` is a non-negative integer of any size, the same integer on the wire, in a `repr`, and in an ExUnit suite. A closed numeral is that integer literal. A `match` on `0` and `suc` is a `case` on `0`, and the `suc` arm rebinds the predecessor as the integer minus one.

A `match` on a `Nat` takes `0` or a positive integer. A negative integer, a float, or any other term raises `CaseClauseError`, so a host that passes something that is not a `Nat` gets an error, not a predecessor that keeps going down. A recursive run that is not a library operation still takes one call per unit of the value it recurses on: `half` of a billion is half a billion calls.

A run is emitted as the integer operation that definition computes only when its erased type and body match the pinned library definition and every global that type and body reach resolves, in this book, to a definition that is itself pinned: `pred` and `plus` from the prelude, `max`, `min`, and `minus` from `std:le.muro`, `compare` from `std:ord.muro`, and `times`, `quot`, and `rem` from `std:word.muro`. `quotGo` and `remGo` are pinned helpers, not host operations. A data type or constructor is pinned when it is the library declaration. `plus 1000000 3` is one addition. `times` is one multiplication. `quot n 0` and `rem n 0` are `0`. The function is guarded to take only non-negative integers and raises `FunctionClauseError` otherwise. A file that redefines one of those names, a mutant of its body, or a different binding of a name it calls, is not that definition and keeps the emitted recursion.

That replacement is trusted: the emitted body is not the checked term. `agda/Muro/NatPrim.agda` proves under `--safe --without-K` that each operation equals a clause-for-clause transcription of its library definition at every natural number. `times` is multiplication. `quot` and `rem` on a positive divisor are the natural quotient and remainder, and both are `0` when the divisor is `0`. `Muro.Emit.NatPrim` pins the de Bruijn type and body of each of those nine runs, and of the helpers `quotGo` and `remGo`. A run is that host operation only when its own pin matches and every global it reaches, including those helpers, resolves to a pinned definition. A change of a bundled definition fails the pin, names the definition, and points at `agda/Muro/NatPrim.agda`, and the transcription and the proof are updated together. Elixir arithmetic on non-negative integers, including `div` and `rem`, and the guard that admits only non-negative integers, remain the trust. `test/muro_emit_nat_test.exs` compares each operation with the emitted recursion as a regression test, and checks the pins.

C, Rust, Zig, JavaScript, and Cortex-M keep their own `Nat` representation, described on the [C](c.md), [Rust](rust.md), [Zig](zig.md), [JavaScript](javascript.md), and [Cortex-M](cortex-m.md) pages.

## Failing functions

A `run` function that can fail returns a sum, and its constructors are the Elixir tags. Nothing in the kernel knows the `{:ok, _}` / `{:error, _}` convention; the constructor names do the work (`examples/result.muro`):

```
data Result (E : Type) (A : Type) : Type where
  ok    : A → Result E A
  error : E → Result E A

def pred : run Π (n : Nat) → Result Unit Nat :=
  λ (n : Nat) →
    match n motive (λ _ → Result Unit Nat)
      | 0 => error tt
      | suc p => ok p
```

emits `def pred(x0)` returning `{:error, :tt}` or `{:ok, x1}`. A caller that wants a raising variant writes it in Elixir over the emitted function; emit never raises except for `Empty`.

## Erased arguments

Erased binders are not parameters of the Elixir function.

```
def length : run Π (- A : Type) → Π (xs : List A) → Nat
```

becomes something like `def length(xs)`. The type argument is gone. In Muro you still write `length Nat ones2` (or `length A as` in a recursive call). The checker sees `A`. Emit does not.

A run definition with the name and live arity of a `Kernel` function or macro (`length/1`, `max/2`, `min/2`, `div/2`) is excluded from the module's `import Kernel`, so the call means the definition: `import Kernel, except: [max: 2]`.

A hyphen folds to `_`. If that fold is a function name (`^[a-z_][A-Za-z0-9_]*$`, no `__`, not reserved), it is the spelling: `golden-silence` is `golden_silence`, and `foo_bar`, `fromMaybe`, and `muro_and` stay. Anything else is `muro__` plus `Muro.Emit.Name.encode/1` of the source name: `Bit` is `muro__Bit`, `and` is `muro__and`, and `?` and `!` are escaped. Two source names in a book, including imported packages, that reach one host spelling are refused at check, and the message names both. Elixir, NIF, OTP, and ExUnit read that one map. A meeting uses the same spelling (`window-wire` is `window_wire`). A constructor atom that is already a valid atom stays (`:Bit`, `:just`, `:nil`); any other constructor uses this spelling, so `is-on` is `:is_on`. A module alias camelizes a snake name (`pong` is `Pong`, `foo_bar` is `FooBar`, `grant-end` is `GrantEnd`). Every other alias is `M` plus the function spelling (`and` is `Mmuro__and`). Two aliases that camelize to one name are `A1b` and `A1b_2`.

## Functions as values

A `run` definition becomes an Elixir function with one parameter per live (non-erased) argument, and a function value is a curried closure: a variable applied to two arguments is `f.(a).(b)`, and `λ (x : A) → t` is `fn x -> t end`. A reference to a definition is emitted by how many arguments it is given (`examples/higher_order.muro`):

- As many as its type has Πs: a direct call, `plus(a, b)`.
- Fewer: a curried closure over the rest. `tabulate ident` passes `fn y -> ident(y) end`; `map (plus 2) xs` passes `plus` with `2` bound once and the second argument open. An erased argument is dropped here too, so `length Nat` is a one-argument closure.
- More: the call, then `.()` for each extra argument, since the result is a function value.

A body with fewer λs than its type has Πs is applied to the binders it does not name: `def adder : run Π (n : Nat) → Π (m : Nat) → Nat := plus` emits `def adder(x0, x1)` calling `plus(x0, x1)`.

The C backend has no closures. An unapplied lambda, a definition passed as a value, and a call of a local function are refused there (`c:lambda: run <name>`). The JavaScript backend emits those as closures. A unary wrapper that only forwards its argument is the function it calls, so `tabulate ident` passes `ident`. `map (plus 2)` stays `(m) => plus(n, m)`. The definition itself stays one function of its live arguments.

## Host data

A `repr` states the host shape of a data type. `mix muro.emit` then writes `decode_<type>/1`, `decode_<type>/2`, and `encode_<type>/2` in the same module as the run functions. Decode takes an Elixir term and returns `{:ok, value, table}` or `{:error, {path, reason}}`. `decode_<type>/1` starts from an empty name table. `decode_<type>/2` starts from the table the host passes. Encode takes `(value, table)` and returns the host term. There is no arity-1 encode. A book with no `repr` emits the same text as before. The Elixir order checks call `decode_<type>/1` for a payload that has a `repr` and drop the table. `--backend js` writes `decode_<type>` and `encode_<type>` in that module. Decode returns `{ok: {value, table}}` or `{error: {path, reason}}` and does not throw. One argument starts from an empty name table. Encode takes the value and the table and returns `{ok: wire}` or `{error}`. A book with no `repr` emits no codec. `--backend python` writes the same pair. Decode returns `{"ok": {"value": ..., "table": ...}}` or `{"error": {"path": ..., "reason": ...}}`. The value is the pytest shape. Decode with no table starts from an empty name table. Encode returns `{"ok": wire}` or `{"error": ...}`. Encode with no table returns `bad_table`. Decode or encode with `None` for the table returns `bad_table`. A session whose payload type has a `repr` is still omitted. The runs and the codecs are written. The stepper does not call the codecs. `--backend go` writes `Decode<T>` and `Encode<T>`: decode returns the value, the table, and an error, and encode returns the wire value and an error. Neither panics. Rust, Zig, asm, OTP, and `--node` ignore a `repr`. C writes no codec. A session payload whose type has a `repr` is refused (`c:session`, and `go: repr payload` on `--backend go`).

The vocabulary and the strictness rules are [Host representations](repr.md).

## What emit is not

It does not type raw Elixir. A run emit omits spec and evidence. `--backend otp` and `--node` are separate files, one for a conformance and one for a cross, and neither file is a run term. It does not turn a Stream that is only evidence into `Stream`. It does not use `Nx.Defn`.

If you want a book in the test suite, parse/check/emit it from `test/muro_check_test.exs`. The canonical book `Muro.Example.book/0` must stay in sync with `examples/half_ok.muro` and `agda/Muro/Example.agda`.

`mix muro.emit` prints a module. It does not choose a path under `lib/`, format with the project's `.formatter.exs`, or record which book the file came from. [Committed modules](gen.md) is that step.

## Test backends

Closed evidence equations can also be emitted as host test suites rather than runtime modules:

- [Closed equations as tests](exunit.md) (`--backend exunit`)
- [Pytest](pytest.md) (`--backend pytest`)
- [Rust tests](rust-test.md) (`--backend rust-test`)
- [C# tests](csharp-test.md) (`--backend csharp-test`)
- [F# tests](fsharp-test.md) (`--backend fsharp-test`)
