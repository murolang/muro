---
title: Terms
slug: language
order: 5
summary: Type, Π, λ, match, quantities, and the book.
---

# Terms

In brief: one sort `Type`. Binders are written. Application is juxtaposition. `match` takes an explicit motive. Affine is the default.

## The book

A `.muro` file is a **book**: a sequence of `import`, `param`, `axiom`, `ν`, `data`, `talk`, `choreography`, `session`, `conform`, `place`, `scheme`, `move`, `endpoint`, `read`, `meet`, `seat`, `link`, `doc`, and `def` entries.

```
def name : tag type := body
```

The tag is `run`, `run internal`, `spec`, or `evidence`. There is no other tag.

Forward references are allowed. The checker sees every definition when it checks any one of them.

Check the book with `muro check path.muro`. The self-contained executable runs that check and skips Mix startup. `mix muro.check` is the same check inside Mix. Several paths are checked in one command and printed in the order given, each under a header `# ` and the path. A single path has no header. `--fuel` applies to every path. See [Start](start.md) and [The executable](binary.md).

Definitions, data types, constructors, sessions, conformances, places, schemes, meetings, talks, choreographies, seats, and links share one set of names. Each name is declared once.

A doc clause names one of those definitions and gives it one line of text:

```
doc name "one line"
```

The string is the string a constructor doc uses. It is one line, with no interpolation. A line break is LF, CR, U+0085, U+2028, or U+2029, written raw or as `\u{…}` of any spelling. The clause may sit anywhere among the other entries. The name is a definition in scope. An import counts, and so does a definition from the prelude. A constructor is not a definition on its own: the data declaration is the definition. A missing name is refused, and the message is `doc <name>: not a definition in scope`. A second clause for that name, in this book or in any book the import graph reaches, is refused. The message is `doc <name>: this name already has a doc`, at the first clause and at the later one. The clause is erased. The checker ignores it, and every code backend emits the same code as without it. Only the book hash in the header of the `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test` output differs. It is not the doc on a constructor or on a family `once` step. Those two stay on the family JSON outline and the Mermaid diagram. `def doc` is still a definition, and `send doc end` still sends the name `doc`.

## Session

A `session` is a protocol. A `conform` is a process that follows a named session. The protocol is spec. The derivation is evidence. The run emitters omit `conform`. C, JavaScript, Go, and Rust emit the session as a machine the host drives. `--backend otp` writes the process as a GenServer. See [Elixir](elixir.md#otp).

```
session ping := recv Nat (send Nat end)
conform pong : ping := get Nat (put 1 done)
```

The payload is a nat, a bit, unit, a pair, a record of named fields, a vector, or a non-indexed declared data type applied to payload arguments (`send Bool end`). A pair is a tuple. A record is a map whose keys are fixed in the type, in the order written. `send` and `recv` each name that type and one continuation. `recv (n : Nat)` binds `n`, and a later payload may mention `n` as the length of a vector. `send (d : Nat) {d ≤ w}` sends a nat at most `w`, and the process owes that evidence. `recv (b : Bit) on S T` receives a bit and continues as one of the two protocols. `b0` takes the first and `b1` takes the second. The sender writes `put b0` or `put b1`. `get (b : Bit) on P Q` offers both arms and binds the bit. `put` sends a literal, a name a `get` bound, or the value an in-scope `run` definition computes from its arguments. A run that calls itself, or a run declared later, is not a put source. The continuation of `get` may match on that value. The received value chooses which process runs, and every arm conforms to the one continuation. `get Nat` receives a value and does not name it. `get (k : Nat)` binds it to `k`, and the continuation can send `k` at that type. A name bound twice is the inner binding. `choose` is the process's choice (`pick0`, `pick1`). `branch` is the other side's choice, and `cover` offers both arms. `done` closes the channel at `end`. `stop` abandons it, at any protocol.

A payload argument stops before a token that begins something else. The words are `def`, `data`, `session`, `conform`, `prefix`, `meet`, `place`, `scheme`, `move`, `endpoint`, `read`, `talk`, `choreography`, `seat`, `link`, `relay`, `import`, `param`, `axiom`, `where`, `nu`, `ν`, `end`, `send`, `recv`, `choose`, `branch`, `rec`, `case`, `on`, `done`, `stop`, `put`, `get`, `pick0`, `pick1`, `cover`, `over`, `say`, and `offer`. `unboxed data` stops the same way `data` does. `temporal <name> :`, `family <name> :`, and `repr <name> :=` stop as well. A name followed by `->`, `→`, `chooses`, or `:` stops, and so do `)` and `}`. A recursion variable in scope is the continuation (`send Bool X`). Parentheses group a payload (`(Reply)`, `(Maybe (List Nat))`). Omitting `end` after the payload is a parse error at that point, and the message says `end` was expected. The next declaration stays where it is. A declared data type takes exactly as many arguments as it has parameters. `Reply takes 0 arguments, given 2` is the refusal, and one parameter is `argument`.

```
session box := send (Bit * {x : Nat, y : Nat}) end
session boxed := dual box
conform here : box := put (b0, {x = 0, y = 0}) done
conform there : boxed := get (Bit * {x : Nat, y : Nat}) done
```

`here` sends a tuple: a bit, and a map whose keys are `x` and `y`. `there` receives that type. `{x : Nat, y : Nat}` and `{y : Nat, x : Nat}` are different types. `examples/meet.muro` is that book.

An unmarked session, and `session %0`, may abandon the channel. `session %1` requires the process to finish: every leaf is `done`, and an abandoned channel is refused. Both marks are the affine quantity. A `%1` binder on Π is not this form. A linear endpoint is `λ¹` and `⊸` ([Sessions](sessions.md#a-linear-endpoint)).

```
session %1 ping-done := recv Nat (send Nat end)
conform pong-done : ping-done := get Nat (put 1 done)
```

A session has another end. `session back := dual ping` names it. `send` swaps with `recv`, an indexed bit keeps its index and each arm dualises, and `choose` swaps with `branch`. The payload type stays. The continuation dualises. The other end of the other end is the same session. The mark stays the session's mark.

```
session ping := recv Nat (send Nat end)
session back := dual ping
conform peer : back := put 1 (get Nat done)
```

`peer` sends `1` and then receives a nat. `examples/dual.muro` is that book.

Two processes are one exchange when a send is a receive of that type and each session is the other end of the other. Any value of that type meets. A name bound by `get` meets that receive at the type it was bound. A name bound twice is the inner binding. A nat that was sent is the length of a vector the continuation names. An evidence payload meets as a nat. A bit index meets the arm of that same bit. A variable bit selects neither arm.

```
meet wire : pong with peer
```

`pong` is `get Nat (put 1 done)` on `ping`. `peer` is `put 1 (get Nat done)` on `back`. A choice meets the arm that was offered. A received bit meets the same way: both sides take the arm of that bit. Both ends close, or both abandon. A run term has no seat. `examples/meet.muro` is that book. `examples/indexed.muro` is the bit index. `--backend otp` starts the two processes as each other's peer. Each server still talks to one peer. See [Elixir](elixir.md#otp).

A protocol may repeat. `session loop := rec X. recv Nat (send Nat X)` receives a nat and sends a nat, and then it is that protocol again. The other end is `rec` of the dual, and the variable stays. A process repeats with `rec X. … X`. The variable must sit under an action. `rec X. X` and a free name are refused. A jump does not finish, so `session %1` still refuses a loop. `rec X. recv (b : Bit) on (recv Nat (send Nat X)) end` repeats on `b0` and ends on `b1`. `examples/recursive.muro` is that book. The OTP image of a loop is a tail call.

One description covers the exchange. `talk` writes it. `session ping := seen pong with peer in ping-exchange` is the session `pong` has with `peer`.

```
talk ping-exchange := say peer pong Nat (say pong peer Nat over)
session ping := seen pong with peer in ping-exchange
session back := seen peer with pong in ping-exchange
```

`say` is one party sending a value of one type to another, then one continuation. `offer` is one party choosing and the other offering both arms. On a `say`, the sender's session is `send` of that type and the receiver's session is `recv` of that type. On an `offer`, the sender's session is `choose` and the receiver's session is `branch`. `pong` receiving a nat and then sending `1` is `recv Nat (send Nat end)`. `peer` has `send Nat (recv Nat end)`. A party off a `say` has the continuation's session. A party off an `offer` has a session when both arms are the same description. A run term has no seat. `examples/talk.muro` is that book.

A choreography names every role and one global type. `session ca := seen coordinator with alice in two-phase-commit` is the session `coordinator` has with `alice`. Projection is pairwise. A message is `send` for the sender and `recv` for the receiver. A choice by a role on that pair is `choose` or `branch`. A role that is neither end of the choice has a session only when every branch projects to the same session. The choreography is spec. The term emitters omit it from runs, while Elixir emit writes one monitor for the whole choreography, and each `seen` of it as a session state machine. `examples/two-phase-commit.muro` is that book. See [Choreography](choreography.md).

A party of that description sits at a place.

```
seat pong-home : pong at home in ping-exchange
seat peer-away : peer at away in ping-exchange
link go : cross pong-home with peer-away in ping-exchange
```

`pong` sits at `home` and `peer` sits at `away`. They have a session, and the places differ, so the boundary crosses once. The same place stays. The other party reads that same boundary. The payload stays on the session. `examples/seated.muro` is that book.

The checker sees the whole book, so a `conform` may name a session declared later, a dual session may name a session declared later, a meeting may name a process declared later, a session may name a description or a choreography declared later, and a seat may name a place or a description declared later. A second send, or a send where the protocol says receive, is refused. `examples/ping.muro` is the worked book. `run` is unchanged.

## Place

A `place` is ambient or a node. A `scheme` is a place in spec: `fixed` names one place, and `any` is instantiated where it is read. A `move` is the evidence that reading the scheme at a place stays or crosses once. The Elixir, C, Rust, Zig, Go, and assembly emitters omit all three. JavaScript emits `create(host)` for each cross and writes no call for a stay. A run definition has no place. `--node` writes one call for each cross. See [Emit](emit.md#node) and [JavaScript](javascript.md).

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

`home` is the ambient place. `away` is the node named `a`. Reading `local` at `home` stays. Reading `local` at `away` crosses once. Reading `poly` stays at whichever place reads it. The node name is the identifier after `node`. Two place names with the same node name are the same place. The generated call is addressed to the node given to `--node`.

The checker sees the whole book, so a `move` may name a place or a scheme declared later. A `stay` where the reading crosses, or a `cross` where it stays, is refused. `examples/place.muro` is the worked book. `run` is unchanged.

## Endpoint

An `endpoint` is a session at a scheme. The session's mark is the endpoint's mark. A `read` is the evidence that a process conforms to that session, and that reading the scheme at a place stays or crosses once. The Elixir, C, Rust, Zig, Go, and assembly emitters omit both. JavaScript emits `create(host)` for each cross reading and writes no call for a stay. A run definition has no seat. `--node` writes one call for each cross reading. The call reads the scheme the endpoint names. The payload stays on the session. A reading that stays writes no call. See [Emit](emit.md#node). `--backend otp` writes each reading as a GenServer with one peer. See [Elixir](elixir.md#otp).

```
session ping := recv Nat (send Nat end)

place home := ambient
place away := node a
scheme local := fixed home

endpoint ping-home := ping at local

read stay pong : ping-home at home := get Nat (put 1 done)
read cross pong-away : ping-home at away := get Nat (put 1 done)
```

`ping` at `local` sits at `home`. Reading it there stays. Reading it at `away` crosses once. The process is `get Nat` and then `put 1`. The payload is the session's. The boundary is the reading's.

A polymorphic scheme stays at the place that reads it. `session %1` still has to finish, at `home` and at `away`. A value of a type the protocol does not name is refused at every place. An unmarked session may abandon the channel. Reading that process at another place crosses once.

The checker sees the whole book, so a `read` may name an endpoint declared later. A `stay` where the reading crosses, or a `cross` where it stays, is refused. `examples/located.muro` is the worked book. `run` is unchanged.

## Import

`import "list.muro"` names a file. The path is relative to the importing file, and the string is the whole path. The file is checked, and its data, constructors, and definitions come into scope. Evidence stays in scope for a proof and is erased on emit. There is no seal. A public `run` from an imported file is emitted with the importer. A `run internal` is not exported. The prelude is the other rule: a prelude `run` is emitted only when a `run` term calls it. A missing file is an error that prints the path. A name already declared in the importer is an error that prints both sites. A file reached by two imports, directly or through another file, is loaded once. A cycle of imports is an error. `examples/sort.muro` imports `std:list.muro` and does not declare `List`. `examples/list.muro` is that import alone, and `length` and `ones2` are exports of the generated module.

`import "std:list.muro"` loads a book of the ordinary library compiled into the compiler. The id is `std:list.muro`, not a path on disk, so the same import works from a Hex package, from the self-contained executable, and from this repository. The books are `bool.muro`, `classical.muro`, `ct.muro`, `gpu.muro`, `kernel.muro`, `le.muro`, `list.muro`, `maybe.muro`, `ord.muro`, `path.muro`, `pq.muro`, `real-class.muro`, `real-comp.muro`, `suc_bin.muro`, and `word.muro`. A name that is not one of them is an error at the import, and the message lists the books. `..`, a leading `/`, a backslash, or any path that leaves the library is refused. A relative import inside a library book stays in the library. A library book reached twice joins once. See [Library](library.md).

`import "pkg:shared_wire/wire.muro"` loads a file from a package named in the manifest, at the version `muro.lock` records. A file that differs from the lock is refused. See [Packages](packages.md). `std:` is not a package and is not fetched.

## Params

A library written once for many environments declares what it needs and leaves it to the file that imports it:

```
param State : spec Type
param step : run Π (+ s : State) → State
param keep : evidence Π (+ s : State) → Π (p : P s) → P (step s)
```

A `param` is a name with a tag and a type, and no body. The file that imports the library supplies it with a `def` or a `data` of the same name; a declaration anywhere in the importing book counts, including one from another import. The supplying declaration has the param's tag (a `data` type supplies a `spec` param), and its type converts with the param's type, which is checked by a definition `step (param) : run Π (+ s : State) → State := step` that is checked and not kept. Inside the library a param is that definition: `+ s : State` is copyable when the supplied `State` is, a run param is run code, and a call to an evidence param discards the uses of its arguments like a call to any evidence definition.

A file with a param nobody has supplied is not checked on its own: it is checked in the file that supplies the param, together with the supplying declarations, and an error in it prints the library's path and line. Its params pass through a file that imports it without supplying them. `Muro.check_file/2` on such a file is refused, naming each param: `param State is supplied by a file that imports this one`. The exunit, pytest, rust-test, csharp-test, and fsharp-test backends are the exception: `mix muro.emit --backend exunit`, `--backend pytest`, `--backend rust-test`, `--backend csharp-test`, and `--backend fsharp-test` check the remaining params as assumptions and emit the equations. Every other backend, and `mix muro.check`, still refuse the file with that message. See [Closed equations as tests](exunit.md), [Pytest](pytest.md), [Rust tests](rust-test.md), [C# tests](csharp-test.md), and [F# tests](fsharp-test.md). A program is one book, so each param has one supplier in it. Agda's module application (`open Core State Action ℕ step …`) is the model; here the names do the applying.

## Prelude

`mix muro.check` and `Muro.check_file/2` put a small book in scope behind the file. These names are already defined:

| Name | Tag | What it is |
| --- | --- | --- |
| `pred` | `run internal` | The predecessor. `pred 0` is `0`. |
| `plus` | `run internal` | Addition on `Nat`. |
| `inj-suc` | `evidence` | `{suc(m) ≡ suc(p) : Nat}` gives `{m ≡ p : Nat}`. |
| `plus_suc` | `evidence` | `{plus n suc(m) ≡ suc(plus n m) : Nat}`. |
| `sym` | `evidence` | `{x ≡ y : A}` gives `{y ≡ x : A}`. |
| `cong` | `evidence` | `{x ≡ y : A}` gives `{f x ≡ f y : B}`. |

A definition with one of these names replaces that prelude entry. A data type or a constructor with one of these names is a duplicate name. Anything in the prelude that refers to a replaced name is dropped with it: a file that defines its own `plus` does not see the prelude's `plus_suc`, because that lemma is about the prelude's `plus`.

The prelude is ordinary `.muro`. It is not a new rule. `check_sig` on a book you built yourself does not add it; `check_file` does. A prelude `run` is emitted only when a `run` term in the file calls it, and then as `defp`. Evidence in the prelude is not emitted.

`examples/using_prelude.muro` uses `sym`, `cong`, and `pred` without defining them. `examples/half_ok.muro` defines its own `plus`, so that is the `plus` the file checks and emits.

## Type

There is one sort, `Type`. It is not `Type : Type`. `Type` itself is erased: you do not compute with it.

A *small type* is a term of type `Type`: `Nat`, `Π (n : Nat) → Nat`, `Π (X : Type) → X`, `IsEven 2`. A *kind* is `Type` or `Π (x : A) → K` with `K` a kind: `Π (n : Nat) → Type` is the kind of `IsEven`. Kinds are well-formed, so they can be the type of a `def` and the type of a binder, but a kind is not a term of type `Type`. The checker refuses `Π (_ : Unit) → Type`, `Type × Unit`, and a constructor field of type `Type` where a small type is expected. Without that refusal `Type` would be a retract of a small type and the sort would be inconsistent (Girard's paradox).

`Type` is impredicative: `Π (X : Type) → X` is itself in `Type`. That is the design, not an accident, and it is why a consistency proof for the calculus cannot come from a set-theoretic model in Agda.

Primitive types you can write as atoms:

| Atom | Meaning |
| --- | --- |
| `Type` | The sort |
| `Nat` | Peano naturals |
| `Atom` | The atom literals written in this file |
| `String` | A sequence of Unicode scalars |
| `Bytes` / `Slice` | A sequence of raw octets, and a view of one |
| `Unit` | One constructor, `tt` |
| `Empty` | No constructors |
| `U8` / `U32` / `U64` / `I64` | Fixed-width residues; see [Machine numbers](machine.md) |
| `WBool` / `Opt` | Results of word comparisons and of checked or partial word operations |
| `F32` | A scalar. `f32` and a decimal, and `fneg`, `frsqrt`, `fadd`, `fsub`, `fmul`, `fdiv`, `fmin`, `fmax`, `flt`, `fle`, are uninterpreted. See [Machine numbers](machine.md) |
| `Stream A` | Greatest fixed point; see [Streams](streams.md) |

`Nat`, `Unit`, and `Empty` as *types* are spec formers. You infer them only in spec. Their *constructors* (`0`, `suc`, `tt`) compute in run.

## Binders and quantities

A binder is always parenthesized.

```
(n : Nat)        affine (default): at most one run/evidence use, and it may be unused
(%0 n : Nat)     the same affine binder, written out
(%1 n : Nat)     affine, and the variable must be used once
(+ n : Nat)      reuse: only if the type WHNFs to a copyable type
(- e : IsEven n) erased: compile-time; cannot be used computationally
```

The mark sits immediately before the name, inside the parentheses. `(-A : Type)` and `(- A : Type)` both parse. `%1` is a whole token, so `(%1n : Nat)` does not.

`%0` and `%1` are the affine quantity. In run and evidence, a `%1` binder that is never used is refused. Spec forgets uses, so the obligation is not checked there. Using the variable twice is still refused, because the quantity is affine. The λ mark and the Π mark must agree. `examples/arrow.muro` is the worked book.

A binder may also carry a grade pair, `(n : (c, t) Nat)`. `c` is how many times run and evidence use the variable. `t` is how many times a type uses it. The grades are `0`, `1`, `ω` (or `omega`), an exact natural, and an interval `[lo, hi]`. An unmarked binder stays affine, which is at most one use. `1` is exactly once, the same obligation as `%1`. `0` is no computational use. `ω` is any number of uses, on a copyable type, the same as `+`. The pair is evidence. It refines the run use. The emitters ignore it, so a graded book emits the same code as the book with the pairs removed. `--backend mbi` keeps the pair. See [MBI images](mbi.md). The λ grade and the Π grade must agree. `examples/grades.muro` is the worked book.

**Data** (after WHNF): `Nat`, `Unit`, `Empty`, `String`, `Bytes`, `Slice`, `U8`, `U32`, `U64`, `I64`, `WBool`, `Opt` of a Data type, `F32`, `Tensor`, a pair of two Data types, or a user `data` type whose parameters are Data and whose every live constructor field is Data. An erased field is not required to be Data. Indices do not have to be Data. `List A` is Data iff `A` is. `List (Nat → Nat)` is not, so you cannot write `+xs : List (Nat → Nat)`. A parameterless wrapper of a `Stream` or of a function is not Data, so `+` on that wrapper is refused.

**Copyable** (after WHNF), the types `+` accepts: a Data type, a Π type, or a pair of two copyable types. A Data value copies by value, so a Data argument at a `+` position keeps its uses. A function copies by closure: copying it copies what it captured, so an argument at a `+` position whose type is a Π, or a pair holding one, has every use inside it counted as many. `twice (addn n) 1` with `twice : Π (+ f : Nat → Nat) → …` checks when `n` is reusable and is refused with `affine variable used as reusable` when `n` is affine. The domain and codomain of a `+` function are not asked to be copyable: `Π (+ f : Π (s : Stream Nat) → Nat) → …` is fine, the closure is what is copied, not the stream it will be given.

`Stream` and `Either` are not copyable. There is no `+` on a stream. The refusal is `+ requires a copyable type: Data, a pair of them, or a function`.

**Run type**: a variable or a definition used in run code has one. It is `Nat`, `Unit`, `Empty`, `Atom`, `String`, `Bytes`, `Slice`, `U8`, `U32`, `U64`, `I64`, `WBool`, `Opt` of a run type, `F32`, `Tensor`, a `data` type, a type variable, a Π whose codomain is a run type, a pair of two, or a ν type whose body is one. Each part is read after WHNF, so a definition naming a type is the type it names: with `def R : spec Type := Nat`, `inc : run Π (r : R) → R` is used in run like `Π (r : Nat) → Nat`. An identity type is not a run type, under a name or not: `p : Nat × Eq0` with `def Eq0 : spec Type := {0 ≡ 0 : Nat}` is refused in run with `variable has a spec type`.

In spec, uses are forgotten. You can mention an affine variable twice while building a type.

In run and evidence, using an affine variable twice is an error: `affine variable used twice`. A `%1` binder that is never used is an error: `linear variable unused`. Using an erased variable computationally is an error: `erased variable used computationally`.

## Π and λ

```
Π (n : Nat) → Nat
λ (n : Nat) → suc(n)
```

ASCII: `Pi`, `lam`, `->`.

A non-dependent arrow `A → B` is `Π (_ : A) → B` with an affine ignored binder.

A reusable (`+`) argument the body mentions at least twice on one path is reduced once at the application, and each mention sees that value. The count ignores a match motive. It is the most mentions in any one arm, not the sum across arms, because an untaken arm is not known while counting. `whnf` fuel is a depth bound. The argument is entered at one less than the body, and the body keeps the bound call-by-name would give that beta. The reduction does not hand back what it left unused, so the argument is reduced at that depth even when every use sits further down. Affine, linear (`%1`, or a grade of one), and erased arguments stay call-by-name. So does that beta when the fuel is 1, because the argument would be entered at 0 and fuel 0 fails before it looks. An argument the body never mentions is left alone. With this sharing, and with the accumulator walk of `sliceFold` and `bytesFold`, which checks finish under a given fuel can differ from plain call-by-name. An equation both of them finish has the same value. Only an out-of-fuel outcome can differ.

Application is juxtaposition: `f a b`. `motive`, `in`, and `def` never start an argument.

## Holes

`?` is an unsolved goal, not a solution. It is allowed in any term position. The checker always refuses it, in every mode, whether it is inferring or checking:

```
1:1: gap body: 2:19: unsolved hole
expected: Nat
context:
  n : Nat
```

The prefix is `line:col`. `expected` is the type the hole must inhabit, or `(none; infer)` when the hole is the head of an inference. `context` lists the binders in scope, oldest first. A hole is not a metavariable: nothing is unified, nothing is postponed, and a book that still contains `?` does not check. Fill it. A `?` is not an axiom.

A conversion error uses the same printer: `cannot convert Nat ≁ {n ≡ 0 : Nat}`, not `#0`.

## Axioms

An axiom is a declaration with a type and no body. Only that declaration is an axiom.

```
axiom NAME : evidence TYPE
```

The tag is `evidence`. `run`, `run internal`, and `spec` are refused, and the message is `<name>: an axiom is evidence`. The declaration does not reduce. A hole in the type is still an unsolved goal.

What an axiom may prove, what `mix muro.check` prints, and the refusal of a `run` that reaches one are in [The wall](wall.md#axioms). `std:classical.muro` declares excluded middle. See [Library](library.md#classicalmuro).

## match

Every eliminator writes its motive. The motive is the family you return in, with the scrutinee bound.

Nat:

```
match n motive (λ x → P)
  | 0 => tz
  | suc p => ts
```

`x` is bound in `P`. `p` is bound in `ts`. `suc p` here is a pattern binder, not `suc` applied to a term.

`p` has the quantity of the scrutinee when the scrutinee is a variable: under `(+ n : Nat)`, a `match n` binds a reusable `p`, and `plus p p` checks. Under an affine `n`, or when the scrutinee is a computed term such as `match (f n)`, `p` is affine. A reusable number was free to copy, and so is the number under its `suc`.

Empty:

```
matchEmpty e motive (λ _ → P)
```

There are no constructors. If you have an inhabitant of `Empty`, you may return any `P`.

Data (one named branch per constructor):

```
match m motive (λ _ → A)
  | nothing => d
  | just a  => a
```

Motives are written in parentheses. Nested λ in the motive cover index binders (see [Indexed data](indexed.md)).

`WBool` and `Opt` use the same eliminator. The arms are the kernel constructors, in that order. A missing arm, a misspelled constructor, and a body that does not inhabit the motive are refused.

```
match b motive (λ _ → Nat)
  | wtrue => 0
  | wfalse => suc 0

match o motive (λ _ → U64)
  | wsome n => n
  | wnone => toU64 0
```

`wsome t` is checked at an expected `Opt A`, and `t` is checked at `A`. `wnone` is checked at that same `Opt`. Without an expected `Opt`, `wsome` still requires a word. `whnf` leaves the payload of `wsome` unreduced. A consumer that reads the payload reduces it, and so does conversion of the two payloads. `Opt` of a pair of data checks. C, Rust, Zig, and JavaScript may refuse that pair (`c:unsupported`). An `Opt` of ordinary data, such as `Opt Cell`, still emits on those backends.

`n` has the quantity of the scrutinee when the scrutinee is a variable, the same way a `suc` binder does. A closed scrutinee reduces, so `match (bytesEq b"a" b"a") … | wtrue => suc 0 | wfalse => 0` is `suc 0` by `refl`, and `match (sliceGet b"ab" (toU64 0)) … | wsome n => n | wnone => toU8 0` is `toU8 97` by `refl`. `examples/word_match.muro` is the worked book. A `match` whose result is a `Slice` returns that view. An arm that returns `slice s off len` still points into `s`.

## A bounded field

A constructor may bound a nat field by a numeral. The bound sits after the binder and before the arrow. The left side is that field. The right side is a canonical decimal. `<=` is the same token as `≤`.

```
data Req : Type where
  req : (slot : Nat) {slot ≤ 1} → Req
```

`{slot ≤ 1}` admits `0` and `1`. `{slot ≤ 00}`, `{slot ≤ suc 0}`, a name that is not that field, and a right side that is not a numeral are `a field bound is a numeral`. A bound on a field that is not a nat is `a field bound is on a nat`. The bound is not part of the core type. A `run` that reads the field, and a session `case` on that `run`, split the field into `0` … `w`. See [A numeral bound](sessions.md#a-numeral-bound).

## Atoms

An atom literal is a tag written in the file, colon glued to the name: `:asc`. It is a value of type `Atom`. It is not a constructor and not a `Nat`. `Atom` is not Data, so `+` does not apply. There is no `where` block of atoms, and no function from a string to an atom.

The spellings that occur in the file are the whole type. A `match` on `Atom` is exhaustive for that set. A missing arm is an error that names the atom (`missing branch for :asc`). Elixir prints the colon form and matches with `case`. C emits an enum of those spellings (`MURO_ASC`, `MURO_DESC`) and matches with `switch`. The first spelling in the file keeps that name. A later spelling that sanitizes to the same identifier gets a numeric suffix (`:A` then `:a` is `MURO_A` and `MURO_A_2`). A name the file did not write is not added. Atom is checked and emitted by this implementation; it is not in the Agda kernel.

`examples/sort.muro` is insertion sort on `List Nat`. `:asc` orders upward and `:desc` downward.

## Strings

A string is a sequence of Unicode scalars. A literal is written in quotes.

```
"hello"
"a\nb"
"a\"b"
"a\\b"
"\u{1F44B}"
```

The escapes are `\\`, `\"`, `\n`, and `\u{…}`. `\u{…}` is one scalar, written in hex, at most `10FFFF`, and a surrogate (`D800` through `DFFF`) is refused. The literal has no interpolation. `strCat` concatenates two strings. `strLen` is the number of scalars, so `"é"` has length one and `"e\u{0301}"` has length two. `strEq` compares two strings and returns a `WBool`.

`String` is Data, so `+ s : String` is allowed. The type `String` itself is erased in run and evidence: writing it as a value is `no promotion: String is an erased term`. A string and an atom stay distinct. `:hello` does not inhabit `String`, and `"hello"` does not inhabit `Atom`. There is no function from one to the other.

A `match` on a string literal is not part of this version, and neither is an index into one. `examples/string.muro` is the worked book. Elixir emits a binary. JavaScript emits `{ string: "hello" }` and leaves an atom as a string. `muro__canon` prints `"hello"` for the string and `hello` for the atom. C and Zig emit `muro__str`, a pointer and an octet length, passed by value. Rust emits `muro__str`, a `&'static str` or an `Arc<str>` with no raw pointer ([Rust](rust.md)). The octets are UTF-8 and there is no trailing NUL, so a scalar 0 is an ordinary octet: `"\u{0}"` has length one and `"a\u{0}b"` is the three octets `61 00 62`. `strLen` counts scalars by walking lead bytes of those octets and assumes well-formed UTF-8. A string muro emits always is. A malformed host string, passed in over the C or Zig FFI, may be miscounted. A Rust string is a `str`, so it is always well-formed, and `strLen` counts its `chars()`. `strEq` compares the octet length and then the octets. `strCat` allocates the way `bytesCat` does. `strBytes` is that same pointer and length as a `Slice`. In Rust it is a view of the string's own buffer. Assembly refuses a string (`c:string`). A `repr` string and an import path stay a raw span of quotes; they are not this type.

## Bytes

`Bytes` is a sequence of raw octets. `Slice` is a view of a `Bytes` value or of a buffer the host already owns. A literal is written `b"…"`. It is a `Bytes`, and it is accepted where a `Slice` is expected. It is not a `String` and not an atom.

```
b"hello"
b"a\nb"
b"a\"b"
b"a\\b"
b"\x00"
b"\xFF"
```

The escapes are `\\`, `\"`, `\n`, `\r`, `\t`, and `\xHH`. `\xHH` is exactly two hex digits and is any octet, including `00` and `FF`. There is no interpolation and no `\u{…}`. A raw UTF-8 byte in the source is that octet, so `b"é"` has length two and `"é"` has length one. `b"\xFF"` has length one and is not a Unicode scalar.

`bytesLen` and `sliceLen` are the number of octets, as a `U64`. `bytesEq` and `sliceEq` compare octets and return a `WBool`. `bytesCat` concatenates two `Bytes` values. `slice s off len` is the `len` octets at `off`. An index past the end, or a length that does not fit, is the empty view. `sliceGet` and `bytesGet` return `Opt U8`: `wsome` of the octet, or `wnone`. `sliceUntil s b` is the prefix before the first `b`, or the whole view when `b` does not occur. `sliceAfter s b` is the suffix strictly after that octet, or empty when it does not occur. `sliceUncons` returns `Maybe (U8 × Slice)` from `std:maybe.muro`: `just` of the head and the leftover view, or `nothing`. `sliceFold` and `bytesFold` walk the octets. The step is `U8 → Slice → A → A`, and the leftover is a view even when the value being folded is a `Bytes`. Before the next octet, a field of the accumulator that the next step reads is reduced, sixteen constructors deep. One read is enough: the next octet recomputes a field it opens. A field it does not read is left as the step returned it. The fields are the ones a match on the constructor binds, the two sides of a `let` on a pair, and the payload of `wsome`. `wtrue` and `wfalse` are that walk with nothing to read. A step whose shape is not that match or `let`, and not a call the checker can open onto one, still reduces every field. A reusable slice the fold mentions more than once is that same reduced value. Which of these checks finish under a given fuel can differ from plain call-by-name. The equation, when both finish, does not. `strBytes` is the UTF-8 encoding of a `String`.

`Bytes` and `Slice` are Data, so `+` applies. The type formers themselves are erased: writing `Bytes` as a value is `no promotion: Bytes is an erased term`. A bytes value does not inhabit `String` or `Atom`, and neither inhabits `Bytes`. A `Bytes` literal does inhabit `Slice`. A session payload of `Bytes` or `Slice` is refused (`ill-formed payload`).

Closed literals reduce. `bytesCat b"hel" b"lo" ≡ b"hello"`, `bytesLen b"\xFF" ≡ toU64 1`, `slice b"hello" (toU64 1) (toU64 3) ≡ b"ell"`, and `sliceGet b"ab" (toU64 0) ≡ wsome (toU8 97)` are `refl`. `examples/bytes.muro` is the worked book. `examples/request-line.muro` takes a request line as a `Slice` and returns the method and the path as views of that same buffer. `examples/fnv_slice.muro` is FNV-1a over a `Slice`. `examples/fnv.muro` is the same hash over a cons list, named `ByteList`, one cell per octet.

## Buffers

`Buf E` is a fixed-length buffer of machine words. `E` is `U8`, `U32`, `U64`, or `I64`. The index is a `U64`. The type is not indexed by its length.

```
withBuf E n init R (λ (b : Buf E) → body)
```

`withBuf` allocates `n` elements, each set to `init`, passes `b` to the callback, and frees the buffer when the callback returns. `n` of zero allocates nothing. `R` is the result type. It must be plain `Data`, so the buffer cannot be the result, a field of the result, or a function result. There is no `bufNew`, no `bufFree`, and no `bufToBytes`.

`bufLen b` is `U64 × Buf E`, the length and the same buffer. `bufGet b i` is `Opt E × Buf E`: `wsome` of the element at `i`, or `wnone` when `i` is past the end. `bufSet b i v` is `Buf E`. An index past the end does not write. `bufSwap b i v` is `Opt E × Buf E`: the element that was there, then the write. An index past the end is `wnone` and does not write. Open each of those pairs with `let (a, b) = ... in`.

The buffer is affine. `+ (b : Buf E)` is refused, and so is `+` on a data type whose live constructor field holds a buffer. A `sliceFold`, `bytesFold`, or stream `unfold` step that captures a buffer or any non-`Data` affine/linear value (such as a type variable, a closure, or a wrapper over one) is refused. Thread the value through the accumulator or pass a `+` reusable value. `withBuf` accepts both affine and `%1` linear callbacks, including local variables and partial applications.

A data type is `Data` only when every live constructor field is `Data`. A `data` type is copyable (`+`) when its parameters are copyable, every live affine or linear constructor field is `Data`, and every live `+` constructor field is copyable (such as `Real` in `std:real-comp.muro`, whose function fields are declared `+` and checked against affine captures at construction; an affine function field still prevents `+` on the wrapper). A `data` declaration that stores a `Stream` is accepted. Using that type where `Data` or copyability is required (`+`, a `:reuse` binder, `withBuf` result, or the payload of `Opt`) is refused.

`Buf` written as a value is `no promotion: Buf is an erased term`. An element type other than those four words is `Buf element type must be U8, U32, U64, or I64`. A session payload of `Buf` is `ill-formed payload`. A `repr` of `Buf` is `repr: unsupported type Buf`.

In `evidence` mode, `blaw` discharges the algebraic buffer laws corresponding to `agda/Muro/Buf.agda`: pair equations for `bufLen`, `bufGet`, and `bufSwap`, length preservation under `bufSet`, read-after-write at the same index (`Le (suc (toNat i)) (toNat (fst (bufLen b)))`) and distinct indices, index congruence on `toNat`, out-of-bounds read (`wnone`) and out-of-bounds write (no-op), and the `withBuf` elimination principle. `blaw` is refused in `run` mode and erased before runtime code emission.

C lowers the buffer to a two-word value `{ T *p; size_t n; }` and frees it when `withBuf` returns. In C, a `Buf` stored in a polymorphic slot, or loaded from a match on that slot (including through nested polymorphic wrappers), is refused as `c:unboxed: run <name>: buffer in a polymorphic slot`; an unboxed struct stored in or read out of that slot is the same refusal when one of its fields holds a buffer, and `c:unboxed: run <name>: unboxed value in a polymorphic slot` when it does not, and unfused buffer pairs, `Opt` of a buffer, and buffers in streams are refused. Rust lowers `Buf E` to an owned `Vec<T>` with zero `unsafe`, move-only ownership, in-place `bufSet`/`bufSwap`, fused `let` on `bufLen`/`bufGet`/`bufSwap`, and `Muro.IR.Check` verification before and after sharing. Because Rust erases polymorphic slots and pair components through `muro__Erased`, wrapping a `Buf` in a polymorphic container or unfused pair compiles in Rust (cloning when revealed via `muro__reveal`), and Rust's refusal `c:unboxed: run <name>: buffer in a polymorphic slot` is narrower, firing only when a buffer operation (`bufLen`, `bufGet`, `bufSet`, or `bufSwap`) directly inspects an opaque polymorphic slot. The other execution backends refuse a buffer term by name (including through `spec` type aliases). The pages are [C](c.md) and [Rust](rust.md). `examples/levenshtein_buf.muro` is Wagner-Fischer edit distance on one `Buf U32` row, and `examples/dijkstra_flat.muro` is formally proved flat-buffer Dijkstra over CSR adjacency and a binary min-heap.

## Products

`A × B` (ASCII `*`) is a pair type. `(a, b)` is a pair. A pair is opened with `let`:

```
let (a, b) = e in t
```

`e` must have a pair type `A × B`; `t` is checked against the expected type with `a : A` and `b : B` in scope, each affine. `let (a, b) = (u, v) in t` reduces to `t` with `a := u`, `b := v`. A `let` is also inferred when its body's type does not mention `a` or `b`, so it may be the head of an application, the seed of an `unfold`, or the argument of `uncons`; a body whose type depends on a component (`Fin x` for a component `x`) is refused with `let: the body's type mentions a component of the pair`.

`let` is the way to consume an affine pair: a pair-typed variable `p` may be used once, and `plus (fst p) (snd p)` uses it twice. `let (x, y) = p in plus x y` uses it once and both components once.

`fst t` and `snd t` are sugar: `fst t` is `let (a, b) = t in a` and `snd t` is `let (a, b) = t in b`; `head s` is `fst (uncons s)` and `tail s` is `snd (uncons s)`. The kernel has one pair eliminator, `let`, and it is inside the fragment the Agda proofs cover (see [Limits](limits.md)).

## Recursion and descent

A definition in `run`, `evidence`, or `spec` descends on one of its non-erased arguments, the same one at every self-call. At that position a self-call must pass a smaller variable: one that came from a `match` on that argument, or on a variable already smaller (the `suc` predecessor, a constructor argument whose type is `D …`, the tail of a list, …). The other positions may hold anything. The checker finds the position: it tries the first non-erased argument, then each later one, and a definition with no self-call passes at once.

Three things are not descent. A smaller variable passed at another position (`f (suc (suc y)) xp` when `xp` came from `x`, the first argument). The fields of a `match` on a computed value or on a λ-bound variable that is not the argument (`match (f x) …`, `match ys …` under `λ ys →`): the match is fine, its fields are not smaller. The definition itself unapplied (`apply f n`): a self-reference must be the head of a call.

Run, evidence, and spec definitions that call each other, directly or through others, are one block, and each member descends on an argument of its own. A call from one member to another passes, at the callee's position, a variable smaller than the caller's argument, or the caller's argument itself when the callee is defined earlier in the book. A self-call always passes a smaller one. Every call then lowers the pair (size of the argument, place in the book). The checker accepts that descent, including these mutual shared positions. There is no theorem that accepted descent implies termination. `⊢` does not track `RecSt`. This is the artifact's Finder as written: `best-trace s (suc k)` calls `trace-action s a k`, and `trace-action s a k` calls `best-trace s′ k` with the same `k`. `best-trace` descends on its second argument, `trace-action` on its third, and `best-trace` comes first. The checker tries the members' non-erased positions in every combination, the first member's first. Two members that pass the argument unchanged to each other are refused, since neither is earlier than the other on both calls; so is a block where every combination leaves some call without a smaller or unchanged argument (`examples/bad_shared.muro`).

Spec checks descent the same way. `IsEven` recurses on `p` after two `suc` matches, and that predecessor is smaller, so it is accepted. A spec name that occurs unapplied, or a call that passes its argument unchanged, is refused.

A typical run recursion looks like `plus`:

```
def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
  λ (n : Nat) → λ (m : Nat) →
    match n motive (λ _ → Nat)
      | 0 => m
      | suc np => suc(plus np m)
```

`np` is smaller than `n`. `plus np m` is allowed. `plus n m` inside the `suc` branch is not.

## The half example, as a reader

`examples/half_ok.muro` puts the three modes in one file.

- `plus` — run. Adds Peano numbers.
- `IsEven` — spec. A family `Nat → Type`. `0` is even (`Unit`). `1` is odd (`Empty`). `suc(suc p)` is even iff `p` is.
- `half` — run. Drops two `suc` at a time.
- `plus_suc` — evidence. `{plus n suc(m) ≡ suc(plus n m) : Nat}`.
- `half_ok` — evidence. If `n` is even, `{plus (half n) (half n) ≡ n : Nat}`.

`half` of eight is four. The proof is `match`, `refl`, `rewrite`, and `matchEmpty`. It is not emitted.

Next: [Identity](identity.md).
