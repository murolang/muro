defmodule Mix.Tasks.Muro.Emit do
  use Mix.Task

  @shortdoc "Emit run definitions and order checks as Elixir, or emit C, Rust, Rattle, Zig, JavaScript, Python, Lean, Haskell, V, Bend, COBOL, Cortex-M assembly, or combinational Verilog, a session as OTP, Go, or V, a cross as a call, closed equations as ExUnit, pytest, Rust tests, C# tests, or F# tests, the hold graph as JSON or Mermaid, exactly one graded run as an .mbi image, or U32, U8, and F32 element kernels as WGSL and a wgpu crate"

  @moduledoc """
  Emit the `run` definitions of a `.muro` file.

      mix muro.emit path.muro
      mix muro.emit path.muro --backend elixir
      mix muro.emit path.muro --backend core
      mix muro.emit path.muro --backend core --module NAME
      mix muro.emit path.muro --backend core --validate
      mix muro.emit path.muro --backend c
      mix muro.emit path.muro --backend rust
      mix muro.emit path.muro --backend rattle
      mix muro.emit path.muro --backend rattle --contracts
      mix muro.emit path.muro --backend rattle --out DIR
      mix muro.emit path.muro --backend zig
      mix muro.emit path.muro --backend lean
      mix muro.emit path.muro --backend haskell
      mix muro.emit path.muro --backend haskell --haskell-linear
      mix muro.emit path.muro --backend v
      mix muro.emit path.muro --backend bend
      mix muro.emit path.muro --backend js
      mix muro.emit path.muro --backend python
      mix muro.emit path.muro --backend go
      mix muro.emit path.muro --backend asm
      mix muro.emit http.muro --backend asm --asm-prefix http_
      mix muro.emit ws.muro --backend asm --asm-skip-unsupported --asm-prefix ws_
      mix muro.emit path.muro --backend otp
      mix muro.emit path.muro --backend exunit
      mix muro.emit path.muro --backend pytest
      mix muro.emit path.muro --backend pytest --checker-only
      mix muro.emit path.muro --backend rust-test
      mix muro.emit path.muro --backend csharp-test
      mix muro.emit path.muro --backend fsharp-test
      mix muro.emit path.muro --backend family-json
      mix muro.emit path.muro --backend family-json --no-judge
      mix muro.emit path.muro --backend mermaid
      mix muro.emit path.muro --backend mbi
      mix muro.emit path.muro --backend wgsl
      mix muro.emit path.muro --backend wgsl --out DIR
      mix muro.emit path.muro --backend verilog
      mix muro.emit path.muro --backend verilog --explain
      mix muro.emit path.muro --node a
      mix muro.emit path.muro --fuel 5000000
      mix muro.emit path.muro --backend rust --runtime-module crate::muro_rt --emit-runtime

  The default backend is Elixir, the same text as `Muro.emit_file/3`.
  The module name is the file stem (`half_ok.muro` becomes `HalfOk`).
  When the book has a session, a choreography, a choreography family,
  or a keyed family that the order checker can prepare, the same module
  carries those order checks beside the runs and `repr` codecs (with
  `down` for a `may fail` meeting). Public order-check functions are
  `init/2`, `step/4`, `down/3`, `done?/2`, `expected/2`, `trace/4`,
  `g_*`, and `cf_*`. Runs keep their names; a colliding order-check
  name takes `_2`, `_3`, ... deterministically (`done_2?` for a `?`
  predicate). Private order-check helpers use the `muro_order_` prefix.
  Books without emittable protocols keep their run-only output.

  `--backend wgsl` prints the U32, U8, and F32 element kernels and the Rust
  session image. With `--out DIR` it writes `DIR/kernels/<name>.wgsl`
  and a wgpu crate and prints those paths. A run outside that fragment
  is a comment that names the definition. It is not approximated.
  The WGSL backend is trusted generated code, covered by emit tests.
  There is no verified compilation.
  `--out` with any backend other than `wgsl` or `rattle` is refused.

  `--backend verilog` writes `<name>.v` next to the file and prints that
  path: one combinational Verilog-2001 module per exported `run` in the
  Slice 1 fragment (`WBool`, `U8`, `U32`, `U64`, `I64`, all-nullary data,
  `Opt` of any fragment type, pairs, non-recursive single-constructor
  records and `unboxed data`, and unrolled structural folds over
  statically sized vectors). `divi` and `remi` fold to an `Opt` constant
  when both operands are closed word literals of the same kind (`wnone`
  for a zero divisor and for `I64` minimum divided by `-1`). Everything
  else (`F32`, `String`, dynamic `Slice` or `Bytes`, heap allocation,
  closures, unbounded or data-dependent recursion, and any other division
  or remainder, including a variable dividend with a literal divisor) is
  refused by name (`verilog:scope: run <name>: <reason>`) and nothing is
  written.
  `--explain` lists every refused exported run in book order and writes
  no file. The Verilog backend is trusted generated code, covered by
  emit tests. There is no verified compilation.

  `--backend exunit` prints one ExUnit module for the book's closed
  equations, the same text as `Muro.emit_exunit/3`. The test module is
  the file stem plus `Test` (`rounding.muro` is `RoundingTest`). The
  implementation it calls by default is the stem module (`Rounding`).
  The suite reads `Application.get_env(:muro, TestModule, DefaultImpl)`
  in `setup_all`. The key is the test module. Skipped equations are
  listed on standard error, then a line `N tests, M skipped`. Standard
  output is only the module. `--node` with this backend is refused.

  `--backend pytest` prints one pytest module for those same equations.
  The implementation it calls by default is the file stem (`rounding`).
  `--impl` bakes another Python module into the file. `MURO_IMPL_<STEM>`
  selects a module when the tests run. A book with a session, a
  choreography, or a keyed family also carries the order checker and
  one order test per protocol in that module. `--checker-only` prints
  that checker alone. The module imports only the standard library,
  and nothing is written. A book with no session, choreography, or
  keyed family is refused, and a graph the checker cannot prepare is
  refused. The equation module is not printed. `--impl` and
  `--imports` do not change the checker. Without the flag, a graph the checker
  cannot prepare leaves the equation module and prints
  `pytest: order checks not emitted:` on standard error. Skipped
  equations are listed on standard error, then a line
  `N tests, M skipped`. `N` counts the order tests with the equation
  tests. Standard output is only the module. `--node` with this
  backend is refused.

  `--backend rust-test` prints one Rust test file for those same
  equations. The tests call the emitted `<stem>.rs` beside that file.
  `--impl` bakes another Rust path into the file. The path is fixed
  when the file is written. Skipped equations are listed on standard
  error, then a line `N tests, M skipped`. Standard output is only the
  test file. `--node` with this backend is refused.

  `--backend csharp-test` prints one C# xUnit file for those same
  equations. With no `--impl`, a fact that reduces on both sides
  compares the two normal forms, and a param or a side that does not
  reduce is a call of the file stem. `--impl` names a C# type and the
  left-hand side is a call of that type. The type is fixed when the
  file is written. `--namespace NAME` wraps the test class in a
  file-scoped `namespace NAME;` declaration; absent, no namespace is
  emitted. Skipped equations
  are listed on standard error, then a line `N tests, M skipped`.
  Standard output is only the test file. `--node` with this backend is
  refused.

  `--backend fsharp-test` prints one F# xUnit file for those same
  equations. With no `--impl`, a fact that reduces on both sides
  compares the two normal forms, and a param or a side that does not
  reduce is a call of the file stem. `--impl` names an F# module and
  the left-hand side is a call of that module. The module is fixed
  when the file is written. `--namespace NAME` prefixes the top-level
  module declaration as `module NAME.<stem>Tests`; absent, the file
  starts with `module <stem>Tests`. Skipped equations are listed on
  standard error, then a line `N tests, M skipped`. Standard output
  is only the test file. `--node` with this backend is refused.

  `--fuel N` is how far the checker reduces each definition before the
  book is emitted, as for `muro check --fuel`. N is a positive integer.
  A book that runs out of fuel is refused and nothing is written. Every
  backend takes it. A book that a manifest checks with `fuel:` is emitted
  by hand with the same `--fuel`.

  `--backend rust --runtime-module PATH` writes the book as `use PATH::*;`
  in place of its own copy of the runtime. PATH is a Rust path such as
  `crate::muro_rt`. Books written with the same PATH share one
  `muro__slice`, `muro__Nat`, `muro__Erased`, `muro__Pair`, `muro__Stream`,
  and `muro__str`, so a slice passes from one book to the next with no
  copy. `--emit-runtime` also writes that module beside the book, named
  after the last segment of PATH (`crate::muro_rt` is `muro_rt.rs`); it is
  the same text for every book. Without `--runtime-module`, the file is
  self-contained, as before. Another backend refuses both flags.

  A file with `param`s is refused by every backend except `exunit`,
  `pytest`, `rust-test`, `csharp-test`, and `fsharp-test`. Those five
  check the params as assumptions and emit the closed equations.
  `--imports` with any of them also collects the closed equations of
  the files this book imports directly. It is an error with any other
  backend. Absent, the suite is this file only.

  `--backend c` writes `<name>.h` and `<name>.c` next to the file and
  prints those paths. A `run` stream is emitted. Tensors are refused.
  An exported `Nat` run is also a NIF.

  `--backend rust` writes `<name>.rs` next to the file and prints that
  path. It emits `run` and `run internal`, and a session in the same
  book is a typed step the host drives, in `pub mod muro__sessions`.
  `rustc` translates it. There is no verified compilation. After the proved fragment, tests and trust take over.

  `--backend rattle` writes `<name>.rt` next to the file and prints that
  path. By default the file mirrors the Rust image (closed runs, typed
  sessions in `pub mod muro__sessions`, and typed choreography roles in
  `pub mod muro__choreographies`, plus `--runtime-module` and
  `--emit-runtime`), adapted to Rattle's explicit `Drop` / linear
  ownership rules and overflow-free arithmetic and indexing helpers.
  `--contracts` adds `#[total]` and AnTT `requires` and `ensures`
  blocks from proved evidence when preconditions are satisfiable and
  each body operation stays in range; when no run gains a contract, the
  bytes match the default output. `--out DIR` writes a Rattle crate at
  `DIR` (`BUILD.bazel`, `src/lib.rt`, `specs/Lib.antt`,
  `proofs/Lib.antt`, and `proofs/Invariants.antt`). There is no verified
  compilation. After the proved fragment, tests and trust take over.

  `--backend lean` writes `<name>.lean` next to the file and prints that
  path: Lean 4 core only, `data` as `inductive` types, runs as total
  `def`s, a session as a state machine, a choreography as a monitor, a
  keyed family as a dispatcher, and each closed `evidence` equation as
  a `theorem … := rfl` that Lean's kernel checks. That check is the
  host kernel, not a proof that Muro emit is correct. A step returns
  `Except`. `--namespace` sets the namespace. A stream is refused.

  `--backend haskell` writes `<name>.hs` next to the file and prints that
  path: one `Safe` module, `data` as strict algebraic types, runs as
  strict functions, `Nat` as `Numeric.Natural.Natural`, and a guarded
  stream as a lazy tail. A session in the supported fragment is a
  phantom channel indexed by a promoted protocol. The host drives an
  in-memory pair of endpoints. A recursive session unfolds one step.
  `--haskell-linear` emits a `%1` arrow for a binder muro grades as
  linear. An affine or graded binder stays an ordinary arrow. GHC
  linear means exactly once. Muro affine means at most once. The muro
  checker remains the enforcement. A choreography, a keyed family, a
  temporal formula, a conformance, a meeting, an F32 or machine run,
  and a session outside that fragment are refused. There is no verified compilation. After the proved
  fragment, tests and trust take over.

  `--backend zig` writes `<name>.zig` next to the file and prints that
  path. A function takes `muro__allocator` first only if it allocates, directly or through a call; a function without it returns a plain type; a function with it returns an error union. `zig` translates it. There is no verified compilation. After the proved fragment, tests and trust take over.

  `--backend js` writes `<name>.mjs`, `<name>.d.ts`, and `<name>.d.mts`
  next to the file and prints those paths. The two declaration files
  carry the same text. `node` runs the module. A lambda is a
  JavaScript closure. A self-tail call is a loop, and other named
  recursion is trampolined. At the host boundary `I64` is a signed
  bigint. There is no verified compilation. After the proved fragment, tests and trust take over.

  `--backend python` writes `<module>.py` next to the file and prints
  that path. The module name is the file stem folded the way pytest
  imports it (`word-kind.muro` is `word_kind.py`). A hard keyword, or a
  folded name that is a standard-library module, is `<name>_muro`
  (`string.muro` is `string_muro.py`, `class.muro` is `class_muro.py`).
  `MURO_IMPL_<STEM>` overrides the pytest import and is the book stem.
  Each run is a function. Values match the pytest literals. A self-tail
  call is a loop, and other named recursion is trampolined. A `repr`
  writes `decode_<type>` and `encode_<type>`. The file imports only the
  standard library. There is no verified compilation. After the proved
  fragment, tests and trust take over.

  `--backend go` writes `<name>.go` next to the file and prints that
  path. The file is one package for the sessions, the choreography
  monitors, the keyed families, and the run functions. `--package`
  sets the package clause. Absent, the name comes from the book stem.
  A book with no session, no choreography, and no run is refused.
  The file imports only the standard library. `go test` runs it.
  There is no verified compilation. After the proved fragment, tests and trust take over.

  `--backend v` writes `<name>.v` next to the file and prints that
  path. The file is one V module. Data is an enum, a struct, or a sum.
  Runs are functions. `Nat` is a checked `u64`. A slice shares its
  bytes. A run that builds bytes appends to a caller `mut []u8`.
  `--v-module` sets the module clause. Absent, the name comes from
  the book stem. A session is a step function. A choreography, a
  keyed family, and a temporal formula are refused. `v test` runs it.
  `--contracts` writes `requires` and `ensures` from proved evidence
  about a run when the emitted body is a straight return that
  `v verify` checks. Casts in that body stay in range under the
  `requires` lines, and arithmetic stays inside each result type.
  A bounded search keeps the requires lines only when a concrete
  assignment of the parameters makes every one true, under the width,
  signedness, and overflow rules of the V types. A slice length is at
  least 0. When that search finds no such assignment, the run is
  emitted without a contract.
  A `noti` of a `U8` drops the contract the same way. V promotes `~`
  of a `u8` or a `u16` to a signed int, and those bits are not the
  unsigned residue. `noti` of a `U32` or a `U64` stays.
  A call, including a wrapping helper or a shift helper, and a cast
  outside the result type, leave that run as it is without the flag.
  An `I64` literal in a clause is its signed value, and the minimum
  is `i64(-9223372036854775808)`. The file then needs a V that accepts
  those clauses. `v verify` checks them. That solver, and the
  translation, are independent of muro's proof check. A `requires`
  is also checked when the program runs, and a caller that violates
  it stops. Passing `-prod` erases the clauses. Without the flag the
  file is unchanged. When no run gains a clause, the bytes match that
  file.
  There is no verified compilation. After the proved fragment, tests and trust take over.

  `--backend bend` writes `<name>.bend` next to the file and prints that
  path: one Bend 2 file, data as Data types, runs as total defs, `Nat`
  as `Nat`, and `U32` as `U32`. A closed Nat above 4294967295 is
  refused. A binder used twice on one path is marked `+` when its type
  is Data. `bend --check-only` accepting the file is Bend's checker,
  not a proof that Muro emit is correct. A stream, a session, a
  choreography, a keyed family, a temporal formula, a conformance, a
  meeting, `U8`, `U64`, `I64`, `F32`, and bytes are refused. This
  backend is not a `muro gen` kind.

  `--backend cobol` writes `<name>.cob` next to the file and prints
  that path. The file is free-format GnuCOBOL. Each run is a subprogram
  (`IS RECURSIVE` with `LOCAL-STORAGE` when recursive; `WORKING-STORAGE`
  for non-recursive and self-tail-recursive runs). `Nat` is a checked
  64-bit binary word and machine words are native binary. A slice or a
  string is a length plus a fixed buffer of 4096 octets. A longer
  literal is refused at emit time. A concatenation past that stops the
  process with status 1. A session, a choreography, a keyed family, a
  temporal formula, a stream, a lambda, a fold, an F32 operator,
  polymorphic data, indexed data, and recursive data are refused. `cobc -free` translates the file.
  There is no verified compilation. After the proved fragment, tests and trust take over.

  `--backend asm` writes `<name>.s` next to the file and prints that
  path. The text is Thumb for Cortex-M0, for a closed `Nat` run, a
  zero-heap protocol run, or an arena-backed protocol run using
  multi-constructor or recursive boxed `data`, pairs, or polymorphic
  64-bit slots (`muro_alloc`, `muro_reset`, `muro_arena_init`, trapping
  via `muro_trap` on exhaustion; zero-heap books emit no arena). In
  the protocol image, an exported `Bytes` or `Slice` run that reaches
  `bytesCat` takes a caller-provided output slice `(out_p, out_cap)` as
  a hidden leading argument in `r0`/`r1`, writes pieces left to right
  through `muro_bytes_put` (trapping via `muro_trap` when capacity is
  exceeded), and returns the resulting slice in `r0`/`r1`. Runs that do
  not reach `bytesCat` keep their existing ABI unchanged, and exported
  runs with another result type that reach `bytesCat` are refused
  (`bytesCat requires a Bytes or Slice result`). Static buffer bounds
  are emitted as `@ buffer <name>: ...` comments in `<name>.s` and
  printed as `asm: buffer <name>: ...` on standard error. Each session
  in the stepper fragment is a zero-heap step function the host calls
  with a state word and an event. A session outside that fragment is
  omitted with a comment that names the reason, and the runs are still
  written. The assembler translates it.

  `--asm-skip-unsupported` emits the runs that fit that fragment and
  skips each run that does not. A skipped run is a comment,
  `@ skipped: <name>: <reason>`, and one line on standard error,
  `asm: skipped <name>: <reason>`, in book order. Use it when a
  protocol book also has a run outside the fragment, such as a run
  whose result has layout Unit. The instructions of an emitted run are the ones a
  strict emit writes for that run. Nothing is emitted for a skipped
  run, not a label and not a symbol. Its name stays reserved for
  generated-step numbering, so a generated step never takes it. An emitted run, a fold
  step, a stream step, or a session that calls a skipped run refuses the
  book and names the caller, the callee, and the reason. Nothing is
  written. A book whose every run is skipped is refused. Without the
  flag, one run outside the fragment still refuses the whole book.
  The message is `asm:scope: run <name>: <reason>`, the first such
  run in book order, and the reason is the check that failed.
  Spec and evidence stay omitted. Proofs are unchanged.

  `--explain` (with `--backend asm` or `--backend verilog`) prints one
  refusal line per run outside the fragment, in book order, and writes
  no file. Absent, only the first line is printed. A book inside the
  fragment emits the same file either way. With `--backend asm` and
  `--asm-skip-unsupported`, each skipped run is already named, and
  `--explain` does not change that file.

  `--asm-prefix TEXT` prepends TEXT to every symbol the file defines,
  including the Nat runtime, protocol helpers, and session labels.
  TEXT is joined as written: `ws_` yields `ws_has`. A local label
  `.Lname` becomes `.LTEXTname` and stays local. A symbol is renamed
  only where a symbol stands (a label, a `.global` or `.type` or
  `.size` operand, a `.word` term, a `.section` name or comdat group, a
  branch target, an `=` term, the label of `ldr` or `adr`). A mnemonic,
  a register, and any other directive operand, such as `unified`,
  `cortex-m0`, `%progbits`, or `comdat`, are never renamed. The file's
  weak COMDAT literals keep their names so books with the same bytes
  share one copy: `muro_b_<64 hex digits of the SHA-256 of the bytes>`
  and `muro_empty_bytes`. It must match
  `^[A-Za-z_][A-Za-z0-9_]*$`. The file defines every symbol it
  mentions, so a host symbol such as `Reset_Handler` is not imported;
  it stays in the host file. Two books with different prefixes can be
  assembled separately and linked, even when both define `has`.
  Without the option the file is the same bytes as before.

  There is no verified compilation. After the proved fragment, tests and trust take over.

  `--backend otp` writes `<stem>_otp.ex` next to the file and prints
  that path. Each conforming process is a GenServer, and so is each
  reading. The server talks to one peer. The message carries the
  value. The place stays on the reading. The BEAM runs that server.
  The server is trusted generated code, covered by emit tests. There is no verified compilation.

  `--backend core` writes `<stem>.core` next to the file directly from
  `Muro.IR` (`closures: false`) for compilation by OTP `:from_core`,
  and prints that path. `--module NAME` overrides the Core Erlang
  module atom while keeping the `<stem>.core` output path. With
  `--validate`, it also builds and checks
  `<stem>.core.cert.muro` by proof by reflection against
  `core-erlang/kernel.muro` and `core-erlang/validate.muro` before
  writing any file, reporting per-function coverage on standard error
  in three states (`validated`, `validated_conditional`, and
  `tested_only`), and failing closed with no output written if any
  in-scope function fails validation. The `.core` bytes are identical
  with and without `--validate`.

  `--backend family-json` prints the hold graph of each family as JSON
  on standard output. Nothing is written next to the book. The text
  ends with one newline. The shape is the one the State machines page
  and the Emit page describe. A book with no family prints an object
  whose only key is `families` and whose value is an empty array.
  Each formula over a family has the verdict and counts `muro check`
  prints, read from that check: the family graph is built once.

  `--no-judge` with `--backend family-json` or `--backend mermaid`
  checks the book without searching any family graph. A formula over
  a family is walked and not decided, and a `for every key` step's
  obligation is not searched. family-json writes each `temporals`
  entry with `result` `"not judged"` and null `detail`, `states`, and
  `transitions`. mermaid prints the same diagrams. Other backends
  refuse the flag.

  `--backend mermaid` prints that same graph as Mermaid on standard
  output. A keyed family is one `flowchart`. A family of a
  choreography is one `sequenceDiagram`. Nothing is written next to
  the book.

  `--backend mbi` writes `<stem>.mbi` next to the file and prints that
  path only when exactly one exported run erases. The binder grades
  stay. muro-beam loads that file. It is not Erlang BEAM bytecode.
  Data, a pair, a word, or a stream is refused. A run the entry
  calls is a definition in the image. A name that is not a run, and
  two definitions that call each other, are refused.
  Zero exported runs, and more than one, are refused. A refusal
  writes nothing and prints no path. An image already beside the book
  stays byte for byte, including when the book has no exported run.
  muro-beam checks the image again. Writing the file is not that
  check. A manifest entry may use `kind: :mbi`, or a top-level
  `backend` of `mbi`. That entry names a `.mbi` target and may omit
  the module. The image is written without a gen header.
  `--backend beam` is refused. See the MBI images page.

  `--node` writes `<stem>_node.ex` next to the file and prints that
  path. `place.muro` with `--node a` is `place_node.ex`. Each `cross`
  is one call to the scheme, registered on that node, after a monitor
  of the same name. A `read cross` calls the scheme its endpoint
  names. A `stay` emits no call. The payload stays on the session.
  The BEAM runs the call. The call is trusted generated code, covered by emit tests. There is no verified compilation.

  A NIF (`--backend c` on an exported `Nat` run) is built when the
  working directory is the loaded Mix project. It needs `elixir_make`.
  Without it, the task stops and names the dependency to add. Outside
  that directory the task writes the `.h` and the `.c` only, the same
  files as the executable.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Emit.run(args))
  end
end
