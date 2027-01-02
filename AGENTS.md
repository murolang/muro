# AGENTS.md

<!-- muro:what-is:start -->
Muro is a programming language for programs that come with proofs. A .muro file holds three kinds of definition: spec (what something means), evidence (a proof about a program) and run (the program). `muro check` accepts the file or names each definition that fails; nothing is inferred. Proofs are checked at compile time and gone at run time: only run definitions are compiled, to Elixir, C, Rust, Zig, Go or JavaScript, among other targets. Muro also checks protocols between processes (sessions, choreographies, and temporal properties such as leads_to). It is designed for AI agents to write and for people to review.
<!-- muro:what-is:end -->

The canonical contract is [`manual/for-agents.md`](manual/for-agents.md). If this file and that page ever disagree, that page wins.

## Core loop

- Copy syntax from `examples/`, not from memory. Type every binder. Write every motive.
- `mix muro.check path.muro` exits 0, or exits 1 and names each failure at `line:col`, in book order.
- `out of fuel` is not acceptance. Raise `--fuel` and check again.
- Emit only after a check. `mix muro.emit path.muro --backend <name>` compiles `run` definitions. Spec and evidence stay out of that output.
- In the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence, `no-spec-def-in-run` forbids a spec definition in a run, and `no-evid-def-in-run` forbids an evidence definition in a run. `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no spec-headed subject. On the declarative judgment the same facts are `no-spec-head-⊨`, `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, `no-evid-def-in-run-⊨`, and `no-erased-var-⊨`, and `at-mode-⊨` is a spec head in a position listed by `AtMode` (`Muro.Wall.Mode`). On the fragment `check-sound` covers, `infer-frag` and `check-frag` (`Muro.Wall.Frag`) say the checker refuses a spec head outside spec. Emit's omission of spec and evidence is by construction and tests, trusted rather than proved.

## Two jobs. Do not mix them.

### Job A: write a Muro program

Do:
- Write a `.muro` file against [`manual/grammar.md`](manual/grammar.md). Put it in `examples/` unless you are asked otherwise.
- **Copy syntax from `examples/`, not from memory.**
- Type every binder. Write every motive.
- Use only the tags `run`, `run internal`, `spec` and `evidence`.
- `pred`, `plus`, `inj-suc`, `plus_suc`, `sym` and `cong` are already in scope (`lib/muro/prelude.muro`). If you redefine one, your definition replaces it, and any prelude definition that refers to it is dropped.
- The ordinary library is `import "std:<file>.muro"` ([Library](manual/library.md)). Do not copy `List`, `Maybe`, or `Bool` into a new file, and do not add those names to the prelude. Do not copy `Either`, `left`, or `right` into a book that imports `std:classical.muro`. That import already declares them ([Library](manual/library.md#classicalmuro)).
- Use `?` only while a term is unfinished. A hole always fails, and it prints `expected` and `context` for you to fill. `mix muro.fill` replaces a `?` that is the whole body of one definition. A `?` is not an axiom.
- An axiom is `axiom NAME : evidence TYPE`, with no body. Only that declaration is an axiom. What it may prove, what `mix muro.check` prints, and the refusal of a `run` that reaches one are in [The wall](manual/wall.md#axioms) and [Library](manual/library.md#classicalmuro).
- Read every error. Parse and check errors start with `line:col`, and the failing definitions are listed in book order.
- For a library with `param` entries, check it through a file that supplies the params (see [Params](manual/language.md#params)).

Do not:
- Edit `agda/`, `lib/muro/*.ex` or `lib/mix/tasks/`.
- Invent tags, implicits, metavariables or tactics.
- Promote a spec to evidence, or evidence to run.
- Add a fourth term representation.

### Job B: change the type theory

Follow [`manual/extending.md`](manual/extending.md). The order is mandatory: Agda syntax → subst → check → `make agda` → Elixir mirror → `mix test` and `mix muro.check`. If you are doing Job A, you are not doing Job B.

## Commands

```
mix deps.get
mix test
mix muro.check                              # built-in half_ok book
mix muro.check path.muro                    # one or more files
mix muro.check a.muro b.muro                # printed in that order; exit 1 if any is refused
mix muro.check --fuel 20000 path.muro       # after "out of fuel"; the bound applies to every file
mix muro.check --expect-refused NAME [--against PATH] path.muro
mix muro.check --certificate path.muro path.core path.core.cert.muro
mix muro.check --json path.muro              # one JSON document, schema muro.check/v1
mix muro.check --max-states 2000000 path.muro  # after "more than N reachable states"
mix muro.check --family-search full path.muro  # every non-lemma formula on the full search (default is cone)
mix muro.run path.muro DEF [ARGS...]        # check the book, evaluate a public run on literals, print value
mix muro.run examples/ramanujan.muro ramanujanAt 120 16 160 --decimal 40  # outward-rounded interval bounds
mix muro.mutate path.muro                   # which evidence constrains each run
mix muro.mutate path.muro --only half --json
mix muro.mutate path.muro --evidence [--only NAME] [--max-mutants N] [--timeout-ms N]  # mutate model/specification evidence definitions and report theorem breaks and survivors
mix muro.synth path.muro                    # version space or numeric CEGAR/CEGIS; exit 0 is the checked homomorphism
mix muro.synth path.muro --on traces        # finite-state version-space search; default for non-numeric step books
mix muro.synth path.muro --on numeric --out out.muro  # CEGAR/CEGIS numeric policy synthesis (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
mix muro.synth path.muro --out out.muro --oracle trace
mix muro.fill path.muro --def name          # fill one ? body by search; the checker decides
mix muro.trace path.muro trace.ndjson       # check a recorded NDJSON trace (sessions via Muro.Deriv, choreographies via Muro.Choreo.advance/2)
mix muro.trace path.muro --live             # check live NDJSON messages on stdin; --save-state / --load-state persist muro.trace.state/v1
mix muro.trace --generate path.muro         # write valid traces; --limit 16, --max-steps 32
mix muro.lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]          # lower pure Rust into a Muro book; stdout or -o
mix muro.lower --from beam FILE.beam ... --spec SPEC.exs [--check]      # lower BEAM gen_server to Muro and check interleavings
mix muro.lower --from beam v1.beam --to v2.beam --spec spec.exs         # check OTP code_change/3 hot-upgrade interleavings
mix muro.lower --from beam FILE.beam ... [--print-muro] [-o OUT.muro]   # write the checked lowered BEAM book to stdout or -o
mix muro.lsp [--fuel N] [--debounce MS]     # start the stdio Language Server Protocol server
mix muro.words [--json]                     # list reserved and contextual words (muro.words/v1 JSON with --json)
mix muro --version                          # the copy that ran
mix muro.init                               # muro.exs and priv/muro/
mix muro.emit path.muro --backend family-json   # the hold graph as JSON; a written doc is "doc" on the rule
mix muro.emit path.muro --backend family-json --no-judge   # the same JSON, no family graph searched; each formula is "not judged"
mix muro.emit path.muro --backend mermaid       # one flowchart per keyed family, and one sequence diagram per family of a choreography; a doc is the node label
mix muro.emit path.muro --backend go            # <stem>.go: those machines, monitors, dispatchers, runs, streams, and data; a jump into another session and a case on a run; --package sets the clause
mix muro.emit path.muro --backend lean          # <stem>.lean: Lean 4 core only, data and total runs, session machines, choreography monitors, keyed families, each closed evidence equation a theorem checked by rfl in Lean's kernel, which is not a proof that Muro emit is correct; --namespace sets the namespace
mix muro.emit path.muro --backend haskell       # <stem>.hs: one Safe module, strict data and strict runs, Nat as Natural, a guarded stream as a lazy tail, a session as a phantom channel; --haskell-linear emits %1 for a linear binder; a choreography, a keyed family, a temporal formula, a conformance, a meeting, and an F32 or machine run are refused
mix muro.emit path.muro --backend v            # <stem>.v: one V module, data, runs, Nat as a checked u64, a session as a step function; a choreography, a keyed family, and a temporal formula are refused
mix muro.emit path.muro --backend bend          # <stem>.bend: one Bend 2 file, data as Data types, runs as total defs, Nat as Nat, U32 as U32; a closed Nat above 4294967295 is refused; a binder used twice on one path is marked + when its type is Data; bend --check-only accepting the file is Bend's checker, not a proof that Muro emit is correct; a stream, a session, a choreography, a keyed family, a temporal formula, a conformance, a meeting, U8, U64, I64, F32, and bytes are refused
mix muro.emit path.muro --backend cobol         # <stem>.cob: one free-format GnuCOBOL file; each exported run is a subprogram (IS RECURSIVE with LOCAL-STORAGE when recursive, WORKING-STORAGE otherwise), and an internal run it calls is a paragraph; Nat is a checked 64-bit binary word and machine words are native binary; a slice or a string is a length plus a fixed buffer of 4096 octets (a longer literal is refused at emit time; a concatenation past that stops the process with status 1); a session, a choreography, a keyed family, a temporal formula, a stream, a lambda, a fold, an F32 operator, polymorphic data, indexed data, and recursive data are refused
mix muro.emit path.muro --backend rattle        # <stem>.rt: one Rattle module mirroring --backend rust (Drop on value types, linear protocol states, no unchecked arithmetic, raw slice indexing, or narrowing as casts); --contracts adds #[total] and AnTT requires/ensures blocks; --out DIR scaffolds a Bazel and AnTT crate
mix muro.emit path.muro --backend verilog       # <stem>.v: combinational Verilog-2001 modules over WBool, U8, U32, U64, I64, all-nullary data, Opt, pairs, non-recursive single-constructor records or unboxed data, and statically sized vectors; guarded shifts and unrolled vector folds; --explain lists every refused run; trusted generated code, no verified compilation
mix muro.emit path.muro --backend exunit       # ExUnit suite on stdout; a param library is accepted
mix muro.emit path.muro --backend exunit --imports  # also that book's direct imports
mix muro.emit path.muro --backend python    # <module>.py and <module>.pyi: runs a host can call; the stem folds as pytest imports it; a stdlib module or a hard keyword is <name>_muro (string.muro is string_muro.py); values match the pytest literals
mix muro.emit path.muro --backend pytest       # pytest module on stdout; the same equations, plus order tests for sessions, choreographies, and keyed families
mix muro.emit path.muro --backend pytest --checker-only  # the order checker alone; standard library only
mix muro.emit path.muro --backend rust-test    # Rust tests on stdout; the same equations
mix muro.emit path.muro --backend csharp-test  # C# xUnit file on stdout; the same equations
mix muro.emit path.muro --backend fsharp-test  # F# xUnit file on stdout; the same equations
mix muro.gen                                 # write the modules the manifest names
mix muro.gen --check                         # fail when a committed module and its book disagree
mix muro.gen --skip-check                    # write without type-checking; the caller already checked; a [[refused]] entry is still checked
mix muro.deps.get                            # fetch muro_deps/ and write muro.lock
make agda                                   # Job B only; needs vendor/agda-stdlib v2.3. Serial, unless -j.
```

`mix muro.synth` supports two procedures via `--on`: `traces` (finite-state version-space search discovering features from `step`; a `Feature` the book declares is an optional hint, and a state name is not a feature) and `numeric` (CEGAR/CEGIS synthesis over generic linear features for numeric box environments, certified under [CSH-RL](https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)). When `--on` is omitted, a book defining the numeric box interface selects `numeric`, and any other book defining `step` selects `traces`. A book with no `step` and no observations is refused, and the message does not name a flag. Accepted values for `--on` are `numeric` and `traces`.

`mix muro.fill path.muro --def name` writes a body for a definition whose body is `?`. It tries terms in order of size. A run is kept when the book's closed equations about that name still check. Evidence is kept when the type checks. A spec is kept the same way. It is a search. It is not `mix muro.synth`. See [Fill](manual/fill.md).

`mix muro.trace path.muro trace.ndjson` checks one session (via `Muro.Deriv`) or one choreography (`Muro.Choreo.advance/2`) against a recorded NDJSON trace. `mix muro.trace path.muro --live` reads NDJSON lines from stdin and reports each decision and remaining protocol immediately; `--save-state` and `--load-state` persist validated `muro.trace.state/v1` JSON between runs. `mix muro.trace --generate path.muro` writes traces of that protocol. See [Traces](manual/trace.md).

`mix muro.check --json path.muro` writes one JSON document on standard output and leaves standard error empty. The schema is `muro.check/v1`. A definition may include `doc`, `equation`, and `refutes`. The file includes `docs` for a clause that names a definition from another file, a `std:` book, or the prelude. The entry's `book` is that file's path, the `std:` id such as `std:bool.muro`, or `prelude`. `--fuel` applies. `--json` does not combine with `--expect-refused` or `--against`. Exit codes are unchanged. See [Check JSON](manual/check-json.md).

The archive installs those tasks in any directory: `mix archive.install hex muro`. A pinned version: `mix archive.install hex muro 0.29.66`. From a checkout: `mix archive.build && mix archive.install muro-0.29.66.ez`. From GitHub: `mix archive.install github murolang/muro`. Inside a project that depends on muro, the project's copy runs after `app.start`. Inside any other project, or outside a project, the archive's copy runs and the host is neither compiled nor started. A script run with `mix run --no-start` does not see the archive; use the Mix tasks. A project without Elixir installs the self-contained executable: `mise use -g github:murolang/muro@0.29.66`. See [The executable](manual/binary.md).

Success from `mix muro.check`: a `Muro v…` line, then `All terms check. Design rule: evidence never becomes a run.` A keyed family prints `family <name>: <meeting> per key of <kind>`, and a family marked `may redeliver` prints that mark on the same line. A family marked `may revert` prints that mark after it. The printed order is fixed. A family of a choreography prints `family <name>: <choreography> per key`. A family rule may name constructors of the kind: `held while <kind> unresolved`, `held until <kind> resolved`, a comma list, and a repeated `held` to mix the two. A finished constructor rule on a family marked `may revert` may end `, never reverted`. `revert` of a resolved row of that kind is `{:error, {:one_way, id}}` before `held_by`, and the checker prints no extra line for the trailer. A step that is not a constructor is `<name> once, held until <kind> resolved for every key`, or `<name> once` with no hold, which is open from the start and prints `<name>: once, open from the start`. `doc "…"` may follow a constructor's type, and it may follow `once` before the comma. The string is one line: LF, CR, U+0085, U+2028, and U+2029 are refused raw and as any `\u{…}` spelling. It is not interpolated. The checker line and every code backend ignore it. The family JSON outline and the Mermaid diagram keep it. muro_visor shows a constructor doc as the column heading and the node tooltip, and a once-step doc on the band. `doc "` after a constructor type and after `once` is one doc. A book clause is `doc <name> "…"`, the same string, erased like those two. `def doc` is a definition. For the held form the checker prints that line and `<name>: an empty closed set opens it`. `opened <step>` and `resolved <step>` name the step. `member k` is membership. `close_keys/1` closes the key set. There is no reopen. `some_resolved k kind` is one resolved instance of that kind. A temporal declaration prints one line per declaration. Matching `always` formulas and `for every key` obligations are discharged without search by the hold-rule lemmas in `agda/Muro/Family/Unified.agda`, printing `holds by the hold rule (<lemma>)`. Under `--family-search cone` (the default), a remaining `always` formula decided on its smaller model prints `temporal <name>: holds in N reachable states of its smaller model, M transitions`. Each `for every key` obligation is discharged by `Muro.Family.Unified.once-every-obligation` and prints `<step>: for every key holds by the hold rule (Muro.Family.Unified.once-every-obligation)`. A searched formula whose unguarded positive `resolved k B` atom names a `B` with fewer than 2 instances on some key of the script prints `<name>: depends on script instance count (...)`, naming `B` and each such key with its count. See [Temporal](manual/temporal.md#a-smaller-model-for-each-formula). A formula that says `relies idempotent init`, `relies in order`, or `relies dense`, and holds, prints `<name>: depends on contract idempotent init`, `in order`, or `dense` on the next line. `may redeliver` and `may revert` are not that line. Those lines are in book order. See [State machines](manual/fsm.md#an-external-contract). A choreography prints one line per projected pair. A definition the entry file reaches that depends on an axiom prints `<name>: depends on <File.axiom>`. An imported definition the entry file does not reach is silent. All of them sit between the version and that sentence, families and temporal declarations first, then choreography, then the axiom lines. A book with none of them prints the two lines. A book that imports packages then prints one `conforms to <name> <version> (sha256 <hash>)` line per package. See [Packages](manual/packages.md). The default Elixir emit and `--backend go` both emit a family with a `for every key` step or a once step with no hold.

## Emit

Emit only after a successful check. Spec and evidence are omitted; arguments that exist only for the checker are dropped.

```
mix muro.emit path.muro                     # Elixir (default); module name from the file stem; carries runs, repr codecs, and order checks (sessions, choreographies, keyed families, with `snapshot/1` and `waiting_on/2`) in one module
mix muro.emit path.muro --backend core [--module NAME] [--validate]  # <stem>.core directly from Muro.IR for OTP :from_core; --validate writes <stem>.core.cert.muro and reports three-state coverage
mix muro.emit path.muro --backend exunit    # ExUnit suite on stdout; test module is the stem plus Test
mix muro.emit path.muro --backend pytest    # pytest module on stdout; the same equations, plus order tests for sessions, choreographies, and keyed families
mix muro.emit path.muro --backend pytest --checker-only  # the order checker alone; standard library only
mix muro.emit path.muro --backend rust-test # Rust tests on stdout; the same equations
mix muro.emit path.muro --backend csharp-test # C# xUnit file on stdout; the same equations
mix muro.emit path.muro --backend fsharp-test # F# xUnit file on stdout; the same equations
mix muro.emit path.muro --backend c --prefix TEXT  # <name>.h and <name>.c; a Nat run is also a NIF
mix muro.emit path.muro --backend rust      # <name>.rs; each session is a typed step in pub mod muro__sessions, and each role of a choreography is a typed machine in pub mod muro__choreographies
mix muro.emit path.muro --backend rust --runtime-module crate::muro_rt --emit-runtime
mix muro.emit path.muro --backend rattle    # <name>.rt; --contracts adds #[total] and AnTT requires/ensures blocks; --out DIR scaffolds a Bazel and AnTT crate
mix muro.emit path.muro --fuel 5000000
mix muro.emit path.muro --backend zig       # <name>.zig
mix muro.emit path.muro --backend asm       # <name>.s, Cortex-M0, a Peano Nat book, a zero-heap protocol book (Nat as a checked 64-bit word with pinned plus/times/max/min/minus/compare, I64 in the U64 layout, and Bytes/Slice runs reaching bytesCat taking a caller-provided (p, cap) buffer in r0/r1 and trapping via muro_trap on overflow), or an arena-backed protocol book when using multi-constructor or recursive boxed data, pairs, or polymorphic 64-bit slots (muro_alloc, muro_reset, muro_arena_init), plus session steppers; a session outside the fragment is omitted. Static buffer bounds are written as `@ buffer` comments and printed as `asm: buffer` on stderr. A refusal is `asm:scope: run <name>: <reason>`. --explain lists every run whose refusal is `asm:scope`; a `c:string` refusal is returned before that listing. --asm-skip-unsupported skips a run outside the fragment. --asm-prefix TEXT prepends TEXT to every symbol that file defines
mix muro.emit path.muro --backend js        # <name>.mjs, <name>.d.ts, and <name>.d.mts; node runs the module. A cross is create(host)
mix muro.emit path.muro --backend python    # <module>.py and <module>.pyi: runs a host can call; the stem folds as pytest imports it; a stdlib module or a hard keyword is <name>_muro (string.muro is string_muro.py); values match the pytest literals
mix muro.emit path.muro --backend go        # <stem>.go: sessions, monitors, dispatchers, runs, streams, and data; a jump into another session and a case on a run
mix muro.emit path.muro --backend haskell   # <stem>.hs: one Safe module; strict runs; Nat as Natural; a lazy stream tail; a session as a phantom channel; --haskell-linear emits %1 for a linear binder; a choreography, a keyed family, a temporal formula, a conformance, a meeting, and an F32 or machine run are refused
mix muro.emit path.muro --backend v         # <stem>.v: one V module; data, runs, Nat as a checked u64, a session as a step function; a choreography, a keyed family, and a temporal formula are refused
mix muro.emit path.muro --backend bend      # <stem>.bend: one Bend 2 file; data as Data types; runs as total defs; Nat as Nat; U32 as U32; a closed Nat above 4294967295 is refused; a binder used twice on one path is marked + when its type is Data; bend --check-only accepting the file is Bend's checker, not a proof that Muro emit is correct; a stream, a session, a choreography, a keyed family, a temporal formula, a conformance, a meeting, U8, U64, I64, F32, and bytes are refused
mix muro.emit path.muro --backend cobol     # <stem>.cob: one free-format GnuCOBOL file; each exported run is a subprogram (WORKING-STORAGE unless recursive), and an internal run it calls is a paragraph; Nat is a checked 64-bit binary word and machine words are native binary; a slice or a string is a length plus a fixed buffer of 4096 octets (a longer literal is refused at emit time; a concatenation past that stops the process with status 1); polymorphic data, indexed data, and recursive data are refused
mix muro.emit path.muro --backend family-json # the hold graph as JSON; a written doc is "doc" on the rule
mix muro.emit path.muro --backend family-json --no-judge # no family graph searched; each formula is "not judged"
mix muro.emit path.muro --backend mermaid   # one flowchart per keyed family, and one sequence diagram per family of a choreography; a doc is the node label
mix muro.emit path.muro --backend mbi       # <stem>.mbi, exactly one graded run; a run it calls is a closed definition
mix muro.emit path.muro --backend wgsl      # U32, U8, and F32 element kernels on stdout; --out DIR writes kernels and a wgpu crate
mix muro.emit path.muro --backend verilog   # <stem>.v: combinational Verilog-2001 modules (Slice 1); --explain lists every refused run; trusted generated code, no verified compilation
```

```elixir
{:ok, src} = Muro.emit_file("examples/your_file.muro", Foo)   # Elixir source
{:ok, files} = Muro.emit_core("examples/your_file.muro", validate: true)  # .core and .core.cert.muro
{:ok, summary} = Muro.verify_certificate("examples/your_file.muro", "examples/your_file.core", "examples/your_file.core.cert.muro")
{:ok, files} = Muro.emit_c("examples/your_file.muro")         # .h and .c, then the Nat NIF paths
{:ok, files} = Muro.emit_rust("examples/your_file.muro")      # .rs
{:ok, files} = Muro.emit_rust("examples/your_file.muro", runtime: "crate::muro_rt", emit_runtime: true, fuel: 5_000_000)
{:ok, files} = Muro.emit_rattle("examples/your_file.muro")    # .rt (also accepts contracts: true, out: "out", runtime: ..., emit_runtime: true)
{:ok, %{source: src}} = Muro.emit_rust_test("examples/your_file.muro")
{:ok, %{source: src}} = Muro.emit_csharp_test("examples/your_file.muro")
{:ok, %{source: src}} = Muro.emit_fsharp_test("examples/your_file.muro")
{:ok, files} = Muro.emit_zig("examples/your_file.muro")       # .zig
{:ok, files} = Muro.emit_asm("examples/your_file.muro")       # .s
{:ok, files} = Muro.emit_js("examples/your_file.muro")        # .mjs, .d.ts, and .d.mts
{:ok, files} = Muro.emit_python("examples/your_file.muro")    # <module>.py and <module>.pyi
{:ok, files} = Muro.emit_go("examples/your_file.muro")        # <stem>.go
{:ok, files} = Muro.emit_lean("examples/your_file.muro")      # <stem>.lean
{:ok, files} = Muro.emit_haskell("examples/your_file.muro")   # <stem>.hs
{:ok, files} = Muro.emit_v("examples/your_file.muro")         # <stem>.v
{:ok, files} = Muro.emit_bend("examples/your_file.muro")      # <stem>.bend
{:ok, files} = Muro.emit_cobol("examples/your_file.muro")     # <stem>.cob
{:ok, files} = Muro.emit_mbi("examples/your_file.muro")       # <stem>.mbi for muro-beam
{:ok, text} = Muro.emit_wgsl("examples/gpu_kernels.muro")     # U32, U8, and F32 element kernels and the session image
{:ok, paths} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: "out")  # kernels and a wgpu crate
{:ok, files} = Muro.emit_verilog("examples/verilog_alu.muro") # <stem>.v combinational Verilog-2001 modules (Slice 1)
{:ok, src} = Muro.emit_family_json("examples/your_file.muro") # hold graph as JSON
{:ok, src} = Muro.emit_mermaid("examples/your_file.muro")     # hold graph as Mermaid
```

A `repr` makes `mix muro.emit` also write `decode_<type>/1`, `decode_<type>/2`, and `encode_<type>/2`. Decode returns `{:ok, value, table}`. Encode takes that table. `--backend js` and `--backend go` write the same pair in their own shape (Go: `Decode<T>` and `Encode<T>`, in `lib/muro/emit/go_repr.ex`). `--backend python` writes `decode_<type>` and `encode_<type>`, and the decoded value is the pytest shape, including an evidence field as `None`, `map_of` as a dict, and `interned string`, `timestamp`, `timestamp minutes`, and `integer string`. See [Host representations](manual/repr.md) and [Python](manual/python.md).

`--backend exunit` prints one test module for the book's closed equations. `--backend pytest` prints one pytest module for those same equations, and, when the book has a session, a choreography, or a keyed family, the order checker and one order test per protocol. `--checker-only` prints that checker alone. The module imports only the standard library. A pytest entry may set `checker:` to a `.py` path. `mix muro.gen` writes the checker there, the test file imports it, and `mix muro.gen --check` compares both files. Without `checker:`, the checker stays in the test file. `--backend rust-test` prints one Rust test file for those same equations. `--backend csharp-test` prints one C# xUnit file for those same equations. `--backend fsharp-test` prints one F# xUnit file for those same equations. A file of unsupplied `param`s is accepted only by these five backends. `--imports` also collects the files that book imports directly, and it is an error with any other backend. The tests call an implementation the host names. With no `--impl`, a C# fact that reduces on both sides compares the two normal forms, and a param or a side that does not reduce is a call of the file stem. An F# fact does the same, and the call names an F# module. See [Closed equations as tests](manual/exunit.md), [Pytest](manual/pytest.md), [Rust tests](manual/rust-test.md), [C# tests](manual/csharp-test.md), and [F# tests](manual/fsharp-test.md).

The C backend refuses some terms that the Elixir backend accepts. `U8`, `U32`, `U64`, and `I64` are passed by value. A type `F32` with no operator, `Tensor`, `addt`, and `packI` are refused as `c:machine: run <name>`. An F32 operator on this backend is `c:machine in <def> (<op>)`. The table of every backend is [Machine numbers](manual/machine.md#f32-and-tensor). Unapplied lambdas, definitions passed as values and calls of local functions are refused as `c:lambda: run <name>`, because C has no closures. A raw `ν`, `Always` or `~` inside a `run` is refused as `c:stream: run <name>`. Allocation goes through `muro__ALLOC`, which is `malloc` unless you define it. `Nat` in C is `uint64_t` (`muro__nat`). In Rust and Zig it is `u64` (`muro__Nat`). `suc` and a library `plus` trap at 2^64−1. Inside a NIF, overflow of `suc`, `plus`, or `str_len` raises `ArgumentError` via `longjmp`; standalone C aborts. A numeral that does not fit is refused. A book that stays in the Nat fragment still uses a Peano arena. In the protocol image `Nat` is a checked 64-bit word: `suc`, the library `plus`, and the standard `times` trap on overflow past 2^64-1. An exported run of `Nat` arguments and a `Nat` result is a NIF; that build defines `muro__ALLOC` as one block and resets it when the call returns. The NIF passes the integer in and returns the integer. The Rust backend prints the same image and refuses a term the C backend refuses, except an unboxed value in a pair, a stream, or an `Opt`. A data type whose constructors are all nullary is a plain `Copy` enum, not an `Arc` wrapper. `--runtime-module PATH` writes the book as `use PATH::*;` in place of its own copy of the runtime, so books emitted with the same path share `muro__slice` and the other runtime types. `--emit-runtime` also writes that module beside the book. `--fuel N` is how far the checker reduces before emit, and every backend takes it. A session in the book is also a typed, consuming step in `pub mod muro__sessions`, and each role of a choreography is a typed machine in `pub mod muro__choreographies`. `rustc` translates that text. The Zig backend prints that same image and refuses a term the C backend refuses. A function takes `muro__allocator` first only if it allocates, directly or through a call; a function without it returns a plain type; a function with it returns an error union. `zig` translates that text. The Cortex-M backend prints the Nat fragment or a zero-heap protocol fragment of that image (words, including `I64` in the `U64` layout, `Nat` as a checked 64-bit word, all-nullary data, `Opt` of a one-word payload or of `U64` or `I64`, slices, `bytesCat` into a caller-provided output buffer, unboxed products, and flat single-constructor boxed data). `suc`, the library `plus`, the standard `times`, and `bytesCat` trap on overflow via `muro_trap` in that protocol image. An exported `Bytes` or `Slice` run that reaches `bytesCat` takes a hidden leading `(out_p, out_cap)` slice in `r0`/`r1`, returns the resulting slice in `r0`/`r1`, and reports any static buffer bound in an `@ buffer` comment and an `asm: buffer` line on stderr; runs that do not reach `bytesCat` keep their existing ABI, and exported runs with another result type that reach `bytesCat` are refused (`bytesCat requires a Bytes or Slice result`). Without `--asm-skip-unsupported`, a run outside that fragment refuses the book (`asm:scope: run <name>: <reason>`, `c:string: run <name>`). `--explain` lists every run whose refusal is `asm:scope`. A `c:string` refusal is returned before that listing. With the flag, each such run is skipped, and an emitted run or session that calls a skipped run refuses the book. `--asm-prefix TEXT` prepends TEXT to every symbol that file defines, joined as written. It also prints a zero-heap stepper for each session whose payloads are Nat, Bit, Unit, or all-nullary data. A session outside that fragment is omitted with a comment that names the reason, and the runs are still printed. The assembler translates that text. See [Emit](manual/emit.md).

## Committed modules

`mix muro.gen` writes a module from a manifest (`muro.exs`, a `:muro` key in `mix.exs`, or `muro.toml`) into the path the manifest names. One invocation type-checks each book once and emits every target of that book from that copy, including a C target's `.c` and `.h`. The module name is the manifest's alias, passed to `Muro.emit_file/3`. C, Rust, Zig, JavaScript, Python, Go, assembly, COBOL, OTP, MBI, pytest, Rust test, C# test, F# test, family JSON, and Mermaid entries name a target and no module. A Python target ends with `.py` and writes the `.pyi` beside it. `mix muro.gen --check` compares that stub. A `kind: :pytest` entry also emits order tests when the book has a session, a choreography, or a keyed family. `checker:` on that entry writes the order checker to its own `.py` path, which imports only the standard library, and the test file imports it. `mix muro.gen --check` compares that file with the test file. Without `checker:`, the checker stays in the test file. The header comment and the target rules are unchanged. A `:rust` entry may set `runtime:` to a Rust path such as `"crate::muro_rt"`. `kind: :rust_runtime` writes the shared runtime module at a `.rs` target and may omit the module. In `muro.toml` that entry's `backend` is `rust-runtime`. A family JSON target ends with `.json`. A Mermaid target ends with `.mmd`. A pytest target ends with `.py`. A Rust test target ends with `.rs`. A C# test target ends with `.cs`. An F# test target ends with `.fs`. An OTP target ends with `.ex`. An MBI target ends with `.mbi`. A Go target ends with `.go`. A V target ends with `.v`. A COBOL target ends with `.cob`. A JavaScript entry also writes the `.d.ts` and the `.d.mts` beside the `.mjs`. Both carry the same declarations. The file starts with a header that names the book, the Muro version, the book sha256, and the body sha256, except an `.mbi` image, which is written without that header, and a family JSON file, which is valid JSON and carries that provenance in a top-level `generated_by` object. A Mermaid file uses `%% ` comments. Do not edit a generated file by hand. The `.muro` file is the source. Run `mix muro.gen` after changing it. `mix muro.gen --check` fails when the committed file and the book disagree. `--skip-check` does not type-check the module books; a `[[refused]]` entry is still checked. `--check --skip-check` still compares bytes. The default type-checks. `muro:` must equal the running version. `mix muro.init` creates the manifest and prints a note that points at `muro skills add`. It does not write `AGENTS.md` or the skill files. See [Committed modules](manual/gen.md).

A `[[refused]]` entry names a book that must be refused. `breaks` is the requirement, or a list of requirements, that must fail. Every other declaration must check. `against`, when set, requires that requirement's formula to be the same in both books after parsing. `muro gen` and `muro gen --check` print `refused as expected: <book> (<names>)` and emit nothing for the entry. `muro check --expect-refused NAME [--against PATH] path.muro` is the same check.

## Pitfalls seen in practice

- **A multi-line `match` used as an argument needs parentheses.** Wrap the whole `match … | … => …` in `( … )`.
- **Reusing an affine variable inside a recursive `def` can be reported as `recursive call does not descend on a smaller argument`.** Before you change your recursion, check whether a non-reusable variable is used twice.
- **`match` branches must follow the order the constructors were declared in.**
- **Erased guards cannot rule out `run` branches.** An `evidence` or erased argument does not make a branch of a `run` term unreachable. Encode the invariant in a run-mode indexed type instead (see [Indexed data](manual/indexed.md)).
- **A long chain of `suc` is slow** to check. A closed numeral is a machine integer. Emitted Elixir carries every `Nat` as an integer, and a closed application of the library runs `pred`, `plus`, `times`, `max`, `min`, `minus`, `quot`, `rem`, and `compare`, as well as `Le` from `std:le.muro`, reduces as an integer in the checker without spending fuel in proportion to the value. `toNat` of a `U8`, `U32`, `U64`, or `I64` residue is that integer, and word operations on it do not spend fuel in proportion to the value (see [Machine numbers](manual/machine.md)).
- **`out of fuel` is not acceptance, and it is not a type error.** The checker gave up reducing. Raise `--fuel` and check again.

## Releasing

Merging a version bump to main is the publish. Once the Elixir CI job on that commit is green, the `Hex and tag` job in CI publishes the `mix.exs` version to Hex unless that version is already there, pushes the annotated tag `vX.Y.Z` if it is missing, and then builds the self-contained binaries. A push that does not bump the version succeeds without moving an existing tag and without building the binaries. The publish does not wait for Agda or muro_visor, and the binary job does not delay the Hex publish. `muro_visor` is not published this way: Hex stages it, and it still needs 2FA.

The first publish through this workflow needs the repository secret `HEX_API_KEY`. Generate a key with `mix hex.user key generate --key-name muro-ci --permission api:write` and add it as `HEX_API_KEY` on murolang/muro. A missing secret fails the publish job with a clear error and does not print the key.

## Manual

[Start](manual/start.md) · [Marks](manual/marks.md) · [The wall](manual/wall.md) · [Terms](manual/language.md) · [Sessions](manual/sessions.md) · [Choreography](manual/choreography.md) · [Identity](manual/identity.md) · [Data](manual/data.md) · [Indexed data](manual/indexed.md) · [Streams](manual/streams.md) · [Either and Dec](manual/either.md) · [Machine numbers](manual/machine.md) · [Emit](manual/emit.md) · [GPU](manual/gpu.md) · [MBI images](manual/mbi.md) · [State machines](manual/fsm.md) · [Go](manual/go.md) · [Lean](manual/lean.md) · [Haskell](manual/haskell.md) · [V](manual/v.md) · [Bend](manual/bend.md) · [COBOL](manual/cobol.md) · [Rattle](manual/rattle.md) · [Verilog](manual/verilog.md) · [Python](manual/python.md) · [Mutation](manual/mutate.md) · [Synthesis](manual/synth.md) · [Fill](manual/fill.md) · [Traces](manual/trace.md) · [Run](manual/run.md) · [BEAM lowering](manual/beam.md) · [Core Erlang semantics](manual/core-erlang.md) · [Check JSON](manual/check-json.md) · [Language server](manual/lsp.md) · [Closed equations as tests](manual/exunit.md) · [Pytest](manual/pytest.md) · [Rust tests](manual/rust-test.md) · [C# tests](manual/csharp-test.md) · [F# tests](manual/fsharp-test.md) · [Committed modules](manual/gen.md) · [The executable](manual/binary.md) · [Host representations](manual/repr.md) · [Packages](manual/packages.md) · [Library](manual/library.md) · [Reals](manual/reals.md) · [Grammar](manual/grammar.md) · [Examples](manual/examples.md) · [CSHRL](manual/cshrl.md) · [For agents](manual/for-agents.md) · [Extending](manual/extending.md) · [How we know the checker is right](manual/proofs.md) · [Ownership](manual/ownership.md) · [Limits](manual/limits.md)

Machine-readable index: [`manual/manifest.yml`](manual/manifest.yml). Canonical book: `examples/half_ok.muro`. Evidence Cauchy real and absolute projection onto F32: `examples/real_proj.muro`. The statement is [Reals](manual/reals.md).
