<p align="center">
  <a href="https://muro-lang.dev"><img src="https://raw.githubusercontent.com/murolang/muro/main/assets/muro-logo.png" alt="Muro" width="180"></a>
</p>

<h1 align="center">Proof-checked code. Zero runtime overhead.</h1>

<p align="center">
  <a href="https://hex.pm/packages/muro"><img src="https://img.shields.io/hexpm/v/muro?style=flat-square&label=hex&labelColor=111111&color=e8e8e8" alt="Hex version"></a>
</p>

muro checks your spec when you compile, then ships only the code that runs: no proof overhead in the binary. Targets include Elixir (BEAM), C, Rust, Rattle, Zig, Go, JavaScript, Haskell, V, Bend, WGSL, and Verilog.

Nothing is inferred. An agent writes every type and every proof step. The checker accepts the file or names each definition that fails, so you can trust the check without trusting the agent.

[60-second tour](#60-second-tour) · [Install](#install) · [Docs](https://muro-lang.dev/docs) · [For agents](https://muro-lang.dev/docs/for-agents)

<!-- muro:what-is:start -->
Muro is a programming language for programs that come with proofs. A .muro file holds three kinds of definition: spec (what something means), evidence (a proof about a program) and run (the program). `muro check` accepts the file or names each definition that fails; nothing is inferred. Proofs are checked at compile time and gone at run time: only run definitions are compiled, to Elixir, C, Rust, Zig, Go or JavaScript, among other targets. Muro also checks protocols between processes (sessions, choreographies, and temporal properties such as leads_to). It is designed for AI agents to write and for people to review.
<!-- muro:what-is:end -->

[muro on Hex](https://hex.pm/packages/muro) is published by the [murolang](https://hex.pm/users/murolang) organization. Current release: 0.29.67. Releases are listed in [CHANGELOG.md](CHANGELOG.md).

## Why muro

- **Proofs, not only samples.** A test checks inputs you thought of. A checked evidence term is accepted by the checker, at compile time and gone at run time. Consistency of that logic is `Empty-nf` plus `progress-raw⇐`: no closed normal evidence term has type Empty, and closed evidence either progresses or exposes a `NatClash` (a closed path `0 ≡ suc b`, which `pdiscr` does not reduce), for every signature. `progress-⇐` holds only under `ClashFree`. `Empty-evid` is open. `Empty-evid-from` needs `Normalising`, a named parameter, not a postulate.
- **Protocols, not only functions.** Sessions for two processes, choreographies for several, `may fail` when a party may crash, and `leads_to` for "this state is always followed by that one."
- **Built for agents.** Every step is written out. An error names the definition, the `line:col`, and the expected term.
- **Keep your stack.** Elixir or a GenServer, C or a NIF, Rust, Zig, Go, or an ES module with TypeScript types. Book equations become ExUnit, pytest, Rust, C#, or F# tests for code you already have.
- **Fast where it matters.** [muro-http](https://github.com/murolang/muro-http) serves a checked HTTP core from C. Numbers: [Built with muro](#built-with-muro).

## 60-second tour

The self-contained binary carries its own Erlang runtime. This page names the version this release ships:

```
mise use -g github:murolang/muro@0.29.67
```

The transcript below was run with muro 0.22.64. The first line of `muro check` is the version that ran. The acceptance line in this release is `All terms check. Design rule: evidence never becomes a run.`

```
curl -fsSL -o half_ok.muro https://raw.githubusercontent.com/murolang/muro/main/examples/half_ok.muro
muro check half_ok.muro
```

```
Muro v0.22.64
All terms check. Design rule: evidence never becomes a run.
```

Three definitions, trimmed. `IsEven` is the spec, `half` is the program, `half_ok` is the proof that twice `half n` is `n` when `n` is even. The file also defines `plus` and `plus_suc`.

```
-- What "even" means. Not a program.
def IsEven : spec Π (n : Nat) → Type := …

-- The program. This is what will run.
def half : run Π (n : Nat) → Nat :=
  λ (n : Nat) →
    match n motive (λ _ → Nat)
      | 0 => 0
      | suc n1 =>
        match n1 motive (λ _ → Nat)
          | 0 => 0
          | suc p => suc(half p)

-- Twice half n is n, when n is even.
def half_ok : evidence Π (n : Nat) → Π (e : IsEven n) →
                          {plus (half n) (half n) ≡ n : Nat} := …
```

Break `half`: in the last arm, change `suc(half p)` to `half p`. Check exits 1 and names the proof:

```
Muro v0.22.64
half_ok.muro:37:1: half_ok body: cannot convert suc(plus (half n) suc(half n)) ≁ match match n motive (λ x → Nat) | 0 => 0 | suc n => …
```

Restore the file. Emit JavaScript and run it. Node on the machine that recorded this was v26.8.2.

```
muro emit half_ok.muro --backend js
node -e 'import("./half_ok.mjs").then(m => console.log(m.half(8n)))'
```

```
./half_ok.mjs
./half_ok.d.ts
./half_ok.d.mts
4n
```

The proof is gone from the output. The program is what runs.

## Protocols in 15 lines

`examples/may-fail-free.muro` is a server and a task. The task may crash. The checker accepts that the server still finishes. Comments at the top of the file are omitted here.

```
data Report : Type where
  ok : Report

session task-work := send Report end
session server-wait := recv Report end

conform task : task-work := put ok done

conform server : server-wait :=
  get (r : Report) done
  fail
    done

meet free : server with task may fail buffer 1

temporal freed : free := (server at first get) leads_to (server done)
```

```
muro check may-fail-free.muro
```

```
Muro v0.22.64
temporal freed: holds in 5 reachable states, 6 transitions
All terms check. Design rule: evidence never becomes a run.
```

Both arms are `done`, so the server finishes on the report and on the crash. `leads_to` says that waiting is followed by done.

Several parties share one script in [`examples/two-phase-commit.muro`](examples/two-phase-commit.muro): a coordinator and two participants prepare, then commit or abort together.

## What you get

| Target | Flag | What it writes |
| --- | --- | --- |
| Elixir | (default) | module on stdout; public `run` is `def`, plus `repr` codecs and order checks (sessions, choreographies, keyed families) |
| OTP | `--backend otp` | a GenServer per session |
| C | `--backend c` | `.h` and `.c`; a `Nat` run is a NIF |
| Rust | `--backend rust` | `.rs` |
| Rattle | `--backend rattle` | `.rt` mirroring `--backend rust` (`Drop` on value types, linear protocol states, no unchecked arithmetic, raw slice indexing, or narrowing `as` casts); `--contracts` adds `#[total]` and AnTT `requires` / `ensures` blocks; `--out DIR` writes a Bazel and AnTT crate |
| Zig | `--backend zig` | `.zig` |
| Go | `--backend go` | `.go`: machines, monitors, dispatchers, runs, streams, and data |
| Haskell | `--backend haskell` | `.hs`: one Safe module, strict runs, `Nat` as `Natural`, a lazy stream tail, a session as a phantom channel; `--haskell-linear` emits `%1` for a linear binder |
| V | `--backend v` | `.v`: one module, data as enums, structs, and sums, runs as functions, `Nat` as a checked `u64`, a session as a step function |
| Bend | `--backend bend` | `.bend`: one Bend 2 file, data as Data types, runs as total defs, `Nat` as `Nat`, `U32` as `U32`. A closed Nat above 4294967295 is refused. A binder used twice on one path is marked `+` when its type is Data |
| COBOL | `--backend cobol` | `.cob`: one free-format GnuCOBOL file. Each run is a subprogram (`IS RECURSIVE` with `LOCAL-STORAGE` when recursive; `WORKING-STORAGE` for non-recursive and self-tail-recursive runs). `Nat` is a checked 64-bit binary word and machine words are native binary. A slice or a string is a length plus a fixed buffer of 4096 octets. A longer literal is refused at emit time. A concatenation past that stops the process with status 1. Polymorphic data, indexed data, and recursive data are refused |
| JavaScript | `--backend js` | `.mjs`, `.d.ts`, `.d.mts`; a cross is `create(host)` |
| Python | `--backend python` | `.py` and `.pyi`: run functions a host can call. Values match the pytest literals. The file name is the stem pytest imports. A standard-library module or a hard keyword is `<name>_muro`. A repr writes decode and encode, including evidence fields, `map_of`, `interned string`, `timestamp`, `timestamp minutes`, and `integer string`. |
| Assembly | `--backend asm` | Cortex-M0 `.s`, a `Nat` run or a zero-heap protocol run, and a zero-heap session stepper; a session outside the fragment is omitted. `--asm-skip-unsupported` skips a run outside the fragment. `--asm-prefix TEXT` prepends TEXT to every symbol that file defines |
| MBI | `--backend mbi` | one graded `.mbi` run, for [muro-beam](https://github.com/doctorcorral/muro-beam) |
| WGSL | `--backend wgsl` | U32 and U8 compute kernels, F32 element kernels, and a wgpu crate in `--out DIR`. See [GPU](manual/gpu.md). |
| Verilog | `--backend verilog` | `<stem>.v`: combinational Verilog-2001 modules (Slice 1) over words, `WBool`, all-nullary data, `Opt`, pairs, non-recursive single-constructor records or `unboxed data`, and statically sized vectors, with guarded shifts and unrolled vector folds; `--explain` lists every refused run. See [Verilog](manual/verilog.md). |
| ExUnit | `--backend exunit` | closed equations as ExUnit |
| pytest | `--backend pytest` | the same equations as ExUnit, plus order tests for sessions, choreographies, and keyed families. `--checker-only` prints the order checker, which imports only the standard library |
| Rust tests | `--backend rust-test` | the same equations as Rust tests |
| C# tests | `--backend csharp-test` | the same equations as C# xUnit |
| F# tests | `--backend fsharp-test` | the same equations as F# xUnit |
| Family JSON | `--backend family-json` | hold graph as JSON |
| Mermaid | `--backend mermaid` | one flowchart per family; one sequence per choreography family |

The default Elixir emit (when order checks prepare) and `--backend otp` run a `may fail` arm (`down` on the machine). `--backend pytest` emits that arm as `down` in the order checker. `--backend go` emits it when every failure arm is `finish` or `leave`. C, Rust, Zig, JavaScript, Python, assembly, Haskell, Bend, Verilog, and the ExUnit, Rust test, C# test, and F# test backends (and Elixir when order checks cannot be prepared) refuse that book with `c:mayfail`.

## Install

Three ways. Which copy of the compiler runs, and how words and host codecs are emitted, is in [Start](manual/start.md) and [The executable](manual/binary.md).

**Binary** (no Elixir required):

```
mise use -g github:murolang/muro@0.29.67
muro check path.muro
muro check --json path.muro
muro run examples/half_ok.muro half 8
```

**Mix archive**, in any directory:

```
mix archive.install hex muro
```

Pinned: `mix archive.install hex muro 0.29.67`. From a checkout: `mix archive.build && mix archive.install muro-0.29.67.ez`. From GitHub, Mix fetches the default branch and builds the archive: `mix archive.install github murolang/muro`.

**Hex dependency:**

```elixir
def deps do
  [
    {:muro, "~> 0.29.67"}
  ]
end
```

## Cross-backend hello world demo (tested, not certified)

[`examples/cross_backend_hello.muro`](examples/cross_backend_hello.muro) defines a small counter and phase machine whose `stepVec` run compiles through Muro's existing Elixir, C, Rust, and WGSL (GPU via `wgpu`) emitters. The BEAM controller in [`scripts/cross_backend_hello.exs`](scripts/cross_backend_hello.exs) runs an end-to-end tour (`BEAM -> C -> Rust -> GPU (WGSL) -> BEAM`, falling back to `BEAM -> C -> Rust -> BEAM` when no GPU adapter is present or `--no-gpu` is passed, and failing with nonzero status when `--gpu` is passed without an adapter), checks first-order wire encode/decode round-trips at every hop, cross-checks external hop display text against emitted `helloWord`/`phaseName`, and compares every step against `Muro.IR.Eval` on the same book:

```
mix run scripts/cross_backend_hello.exs
mix run scripts/cross_backend_hello.exs --gpu
mix run scripts/cross_backend_hello.exs --no-gpu
```

This demo is **tested, not certified**. No proof, certificate, or compiler validation is claimed for the cross-backend crossings. Certified split runs through implementation towers are tracked in [#679](https://github.com/murolang/muro/issues/679) after #673. See [Examples](manual/examples.md#cross_backend_hellomuro).

## Cross-backend odd-even sorting demo (book checked; U32 orderedness under AllPairsLeiSound; crossings tested, not certified)

[`examples/cross_backend_sort.muro`](examples/cross_backend_sort.muro) implements odd-even transposition sort over `U32` elements and compiles its single-pass vector kernel `passVec` (`gfold2u32` in `std:gpu.muro`) through Muro's existing Elixir, C, Rust, and WGSL (GPU via `wgpu`) emitters. `mix muro.check` accepts the book with zero axioms and zero holes (which means no postulates or unfinished terms, not that every theorem is unconditional). Unconditionally proved for every `List U32`: length preservation, permutation (`Perm U32`), and multiplicity (`countU32`), with relating lemmas `perm-implies-length` and `perm-implies-countU32`. The per-pass 0-1 diagonal progress invariant (`evenPassB-posDiag`, `oddPassB-posDiag`, `oeRunB-posDiag`) and `oeSortB-sorted` are proved for Boolean lists (`List Bool`) and are not conjuncts of `SortSpecU32`. `OrderedToNat`, `OrderedU32`, and stacked `sortU32-spec` are formally proved given the comparator-soundness hypothesis `AllPairsLeiSound`; among general full sorting specifications, only `sortU32-val8-spec` is unconditional, discharging `AllPairsLeiSound` for lists over `Val8` (the eight values `0, 1, 3, 7, 19, 42, 99, 255`, not all 8-bit values), with `demo-sort-spec` as its single demo instance. `passVec` agreement is bounded: one pass at lengths `0..5` for arbitrary `U32` elements and checksums, unconditional full-run equations to `sortU32` at lengths `2..4` (`passVec-N-runs-eq-sortU32`, while `passVec-N-sort-spec` still takes `AllPairsLeiSound`), plus the eight closed hops of the 8-element default demo.

The BEAM controller in [`scripts/cross_backend_sort.exs`](scripts/cross_backend_sort.exs) traverses `BEAM -> C -> Rust -> GPU (WGSL) -> BEAM` one pass per hop, looping around the ring until `n` passes have run (falling back across `BEAM -> C -> Rust` when no GPU adapter is present or `--no-gpu` is passed, and failing nonzero when `--gpu` is passed without an adapter), checks `MCS1` v1 wire round-trips at every crossing, compares every hop against `Muro.IR.Eval`, and checks that the final output returned to BEAM is sorted and a permutation of the input:

```
mix run scripts/cross_backend_sort.exs
mix run scripts/cross_backend_sort.exs --gpu
mix run scripts/cross_backend_sort.exs --no-gpu
mix run scripts/cross_backend_sort.exs --elems 9,3,7,1,3
```

The emitted code and the wire crossings between backends are **tested, not certified** (tracked in [#679](https://github.com/murolang/muro/issues/679) after #673). See [Examples](manual/examples.md#cross_backend_sortmuro).

## Built with muro

- **[muro-http](https://github.com/murolang/muro-http).** HTTP/1.1 core (classifier, connection, response bytes) as muro books, served from C. Hello-world in [`bench/perf3-2026-11-23.md`](https://github.com/murolang/muro-http/blob/main/bench/perf3-2026-11-23.md): 4 workers, keep-alive GET, 128 connections, 6-byte `hello`, median of three 5-second runs, 0 errors: 236,145 req/s, nginx 1.30.7 at 221,140, h2o 2.3.0-DEV at 243,011. About 7% ahead of nginx and about 3% behind h2o. CI runs ASan/UBSan and a libFuzzer smoke test.
- **[muro_plug](https://github.com/murolang/muro_plug).** Plug and Phoenix on Thousand Island: HTTP/1.1, TLS, WebSockets, permessage-deflate. The checked step book decides each HTTP/1.1 protocol fact. Not yet on Hex.
- **[muro_visor](https://hex.pm/packages/muro_visor)** 0.5.2. Read-only explorer for a checked book. Source is `ui/` in this repository.
- **[muro-beam](https://github.com/doctorcorral/muro-beam).** A virtual machine for `.mbi` images. Early design.

## How we know the checker is right

What is proved is a fragment of Agda Check. The program you run is the Elixir checker, an unproved mirror of that procedure. You never install Agda. `muro check` is the whole interface.

For that fragment (functions, data, pairs, equality, streams), `check-sound` says `ok`, on a fragment term, over a `GoodSig`, yields `Chk`: `chk` (a derivation of the checked term), `chk′` (a derivation of a different term; the only constructor is `chk′ (⇐-conv D ≈-refl)` in `inferConv-sound`, the image of an `inf′`. `infer-sound` does build `inf′`, and only for a pair whose component is `inf′`), or `miss` (a premise is not at the type its rule requires). In the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence, `no-spec-def-in-run` forbids a spec definition in a run, and `no-evid-def-in-run` forbids an evidence definition in a run. `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no spec-headed subject. On the declarative judgment the same facts are `no-spec-head-⊨`, `def-allowed-⊨`, `no-erased-var-⊨`, and `at-mode-⊨`. On `Muro.Frag`, `infer-frag` and `check-frag` say the checker refuses a spec head outside spec. Emit omits spec and evidence by construction and by emit tests. That omission is trusted, and it is separate from the wall.

Consistency is `Empty-nf` (and `Empty-nf⊨` for `⊨`): no closed normal evidence term has type Empty, for every signature. Closed evidence either progresses or exposes `NatClash σ` (`progress-raw⇐`), for every signature. Under `ClashFree σ`, closed evidence makes progress (`progress-⇐`). A reduction step keeps the type of closed evidence of Empty when the signature is `WfSig` (`preservation-σ`). The checker refuses a λ unfold at a declared family. `Muro.FamilyGap` records that refusal (`checker-rejects-familyBook`) and that the λ `three-zeros` has no `⊨` derivation (`three-zeros-untyped`). `uncons` of that λ is untyped (`wrap-tail-untyped`). The accepted step is the source pair (`⇐-unfS` when the seed infers, `⇐-unfC` when the seed is checked at the head of the family product). `WfSig` still needs `Real` (every body is `chk`), because `check-sound` can still return `miss`. `FragSig` is a trusted hypothesis of `WfData` (`checkDatas-sound`). `checkSig` does not derive `FragSig`. `GoodSig` is the hypothesis `Muro.Soundness` uses. The checker does not compare names. Index types are never `⊢`-checked. `Empty-evid` is not proved. `Empty-evid-from` needs `Normalising`, a named parameter, not a postulate. Do not cite `Empty-evid`.

A legal prefix of a finite session is formally proved as a Brzozowski derivative in Agda (`Muro.Deriv`, `--safe --without-K`). The finite protocol covers `end`, `send`, `recv`, `choose`, `branch`, a dependent payload, an evidence bound, an indexed bit, and `pcase`. `legal⇔residual`, `δ-sound`, `δ-complete`, `accept-complete`, `δ*-++`, `leg-prefix`, `δ-dual`, `δ*-dual`, `accept-dual`, and `leg-dual⇔` are that class. Each residual is an instantiation of a strict position (`positions`, `δ*-closed`, `δ-smaller`). A dependent `Nat` instantiates later lengths and evidence bounds. A guarded recursive session of `end`, `send`, `recv`, `choose`, and `branch` has that derivative formally proved on a finite table (`Muro.DerivRec`, `--safe --without-K --guardedness`): `Leg t ms i` if and only if the residual node exists, and every residual is an index of that table. `Muro.DerivAdeq` denotes a node of that table as a coinductive protocol (`leg∞-~`). Where every edge stays inside the table and the index is in range, that `Leg` is legality on the denotation (`leg⇔∞`), and a successful `δ*` is the node the word reaches (`δ*-denote`). A variable in `Muro.Rec` restores the mu-frame of its binder and drops frames the path pushed later. The old jump kept the caller's environment, which is not substitution of a mu-binder under a shadowed name. A process variable restores the same frame (`pcont`, `shadow-proc`). The session IR lander used to keep a `rec` from one arm of a choice or a case in scope on the next arm. Each arm now starts from the bindings at that node. `compiled` (`compiled-leg⇔∞`, `compiled-accept⇔∞`) says every successful closed elaboration of the derivative fragment (end, send, recv, choose, branch, and guarded rec) is bisimilar to `unfold`. The six closed protocols are that theorem, including a jump out of a fresh binder (`nest-node`), two names on one node (`flat-node`), and the rebinding `shadowS` (`shadow-node`). On the recursive table an inert slot is not the unfolding of a dependent, evidence, indexed, or case head (`inert-not-unfold`). `embed` (with `embedArms` and `dual∞-embed`) embeds every finite `Proto` constructor into `∞Proto`, and `prefix⇔∞` identifies `Muro.Prefix.Leg ms S` with `Leg∞ ms (embed S)` for every finite `S`. The residual of a guarded `rec` is not a strictly smaller protocol. Guarded `rec` together with a dependent payload, an evidence bound, an indexed bit, or a `case` remains open in `Muro.DerivRec`. The running Elixir checker computes these derivatives in `lib/muro/deriv.ex` and uses them in `lib/muro/prefix.ex` and `lib/muro/trace.ex` (instantiating a received `Nat` into later vector lengths and evidence bounds, restoring lexical mu-frames, and checking live NDJSON streams with `muro trace --live`), and `make agda-agree` (`mix muro.agree --deriv`) cross-checks residuals, compiled tables, and acceptance against compiled Agda (`Muro.Agree.Deriv` and `Muro.Agree.DerivRec`) in CI; the Elixir mirror is cross-checked rather than formally proved equivalent or extracted.

Structural descent, including mutual shared positions, is checked, and evaluation termination is not proved. `⊢` does not track `RecSt`. For one definition whose block is exactly `[self]`, whose signature is `GoodSig` (`FragSig` plus constructor telescopes `GoodSig.tel`, needed for `match` on declared data; `mData-needs-tel`), and whose body is in `InWalk`, an accepting check yields the `At` walk (`accepted-single`); outside `mData` (`hasMData iw ≡ false`), `FragSig` alone suffices (`accepted-single-frag`). The certificate is `DefDescends` and `CallsA`: every maximal call in that walk passes a smaller variable. `callBelowA` and `calls-wf` are separate facts about every walk of a signature (`app-fun-<`, `app-arg-<`) and do not use acceptance. `Muro.DescentWF` lifts `NoEarlier` (`checkRecGo-descend`, `blockCallsA`, `member-descends`), proves `reaches-trans`, `component-nodup`, `component-eq`, `findPos-ok`, `sharedArgs-aligned`, and `argsOf-nonErased` for mutual components (`accepted-block`, `accepted-block-frag`, `accepted-component`, `accepted-component-frag`), and proves unconditionally (`nonLeadLam-refused` and `boomSig-refused` show `checkSig!` refuses non-leading callback `λ`s) that syntactic inter-definition calls `BlockCall` strictly decrease the computed measure `callMeasure (callAt i a) = (tmSize a , i)` in `Lex<` (`lex-acc`, `blockCall-lex<`, `blockCall-acc`, `blockCall-wf`, `accepted-component-wf`, `accepted-component-frag-wf`, `accepted-single-wf`, `accepted-single-frag-wf`). `InWalk` covers every inductive former of `Muro.Frag` except the `F32` scalars (`f-f32ty`, `f-f32`) and path, Kan, and interval terms (`f-ivl`, `f-i0`, `f-i1`, `f-pathP`, `f-plam`, `f-papp`, `f-coe`, `f-hcom`), including `match` on declared data, constructor spines, `Nat`/`Unit`/`Empty` recursors, nullary `WBool`, products, pairs, `let` (`letp`), identity, `rfl`, and `rewrite`; coinductive forms (ν, unfold, `uncons`) stay with `Muro.Productive`, and path, Kan, and interval terms, other machine words, `I64`, `F32` scalars, and `Tensor` stay outside. There is still no proof of evaluation termination, head or strong normalisation, or `Empty-evid`. `accepted-productive` is finite-depth observations under `checkSig`. It is not head normalisation, and it is not descent termination. Fuel bounds `whnf`, conversion, and `isData` only. Running out of fuel is a refusal: sound on an `ok` answer, and incomplete. Temporal checks of a meeting that marks a party `may fail` are Elixir model checking. The Agda temporal modules exclude `may fail`. Family-formula search and choreography-family formulas are Elixir model checking. CI checks the Agda tree under `--safe --without-K`, with no postulates, on every push to main. See [How we know the checker is right](manual/proofs.md) and [Limits](manual/limits.md).

Elaboration of a run into the shared IR is proved for a closed fragment (`toIR-preserves`, `toIR-runs`, `toIR-closures`, and the erasure facts on that fragment, including `erased-arg-irr`). No emit backend is proved. There is no verified compilation. The IR backends (`c`, `rust`, `zig`, `asm`, `js`, `go`, `lean`, `haskell`, `v`, `bend`) are differential-tested. The emitters that walk the source, including the default Elixir backend, are trusted and covered by emit tests. The WGSL backend is trusted generated code, covered by emit tests. After the proved fragment, tests and trust take over. A Lean `rfl` check is the Lean kernel on the emitted equation. It is not a proof that Muro emit is correct. Bend's checker accepting the file is Bend's check. It is not a proof that Muro emit is correct. The stage-by-stage table is [Trusted Computing Base](manual/proofs.md#trusted-computing-base).

A separate algebra, `agda/Muro/Own/`, proves fractional buffer permissions on a sidecar heap beside the closed-run image. `auth-comp` says the two maps of an `Auth` derivation compose, and `reader-excludes-write` says a live reader does not coexist with a writer. The IR has no store. That proof is not a theorem about emitted code, and the checker is unchanged. See [Ownership](manual/ownership.md).

## Docs

The book is [`manual/`](manual/index.md). [muro-lang.dev/docs](https://muro-lang.dev/docs) renders it. The list is [`manual/manifest.yml`](manual/manifest.yml).

- **Start.** [Start](https://muro-lang.dev/docs/start) · [For agents](https://muro-lang.dev/docs/for-agents) · [Examples](https://muro-lang.dev/docs/examples)
- **Language.** [Marks](https://muro-lang.dev/docs/marks) · [The wall](https://muro-lang.dev/docs/wall) · [Terms](https://muro-lang.dev/docs/language) · [Grammar](https://muro-lang.dev/docs/grammar) · [Library](https://muro-lang.dev/docs/library) · [Reals](https://muro-lang.dev/docs/reals) · [GPU](https://muro-lang.dev/docs/gpu)
- **Protocols.** [Sessions](https://muro-lang.dev/docs/sessions) · [Traces](https://muro-lang.dev/docs/trace) · [Temporal](https://muro-lang.dev/docs/temporal) · [Choreography](https://muro-lang.dev/docs/choreography) · [State machines](https://muro-lang.dev/docs/fsm)
- **Backends.** [Emit](https://muro-lang.dev/docs/emit) · [GPU](https://muro-lang.dev/docs/gpu) · [Go](https://muro-lang.dev/docs/go) · [Haskell](https://muro-lang.dev/docs/haskell) · [V](https://muro-lang.dev/docs/v) · [Bend](https://muro-lang.dev/docs/bend) · [MBI](https://muro-lang.dev/docs/mbi)
- **Reference.** [Run](https://muro-lang.dev/docs/run) · [Limits](https://muro-lang.dev/docs/limits) · [How we know](https://muro-lang.dev/docs/proofs) · [Ownership](https://muro-lang.dev/docs/ownership)

## Contributing

Two jobs. Do not mix them.

| You want to… | Do this |
| --- | --- |
| Write a program | Add a `.muro` file. Check it with `mix muro.check`. Do not change the kernel. |
| Change the type theory | Follow [Extending](manual/extending.md). Agda first, then the matching Elixir. |

```
mise install
mix deps.get
mix test
mix muro.check
mix muro.check examples/half_ok.muro
```

Kernel only, Agda 2.8+ and standard library 2.3:

```
git clone --depth 1 --branch v2.3 https://github.com/agda/agda-stdlib.git vendor/agda-stdlib
make agda
```

`Muro.Lexer.tokenize/1` returns `{kind, start, stop}` spans. A rejected snippet still yields spans, and joining them gives the source back. `Muro.MakeupLexer` maps them to Makeup tags (`"muro"`, `.muro`) when the app starts. `Muro.Check.check_sig/2` returns `:ok` or every definition error, in book order. Names: Muro, theory MuroTT, files `.muro`, Elixir `Muro.Check` / `Muro.Emit` / `Muro.Parser`, Agda `Muro.*`.

Agents follow [`manual/for-agents.md`](manual/for-agents.md). If this file and that page disagree, that page wins.
