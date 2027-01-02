defmodule Muro.CLI.Emit do
  @moduledoc false

  @doc false
  def switches, do: Enum.map(options(), &{&1.name, &1.type})

  @doc false
  def options do
    [
      %{
        name: :backend,
        type: :string,
        value: "NAME",
        default: "elixir",
        doc:
          "Which emitter to run. Spec and evidence are omitted. The executable writes no NIF: c is the header and the source only.",
        lines: [
          "elixir  one module on stdout: runs, repr codecs, and order checks",
          "core    <stem>.core beside the book; --validate writes a certificate",
          "c       <stem>.h and <stem>.c beside the book",
          "rust    <stem>.rs beside the book",
          "rattle  <stem>.rt beside the book, or a Rattle crate in --out DIR",
          "zig     <stem>.zig beside the book",
          "js      <stem>.mjs, <stem>.d.ts, and <stem>.d.mts beside the book",
          "python  <module>.py beside the book; the stem folds as pytest imports it",
          "go      <stem>.go beside the book",
          "lean    <stem>.lean beside the book, Lean 4 core only",
          "haskell <stem>.hs beside the book, one Safe module",
          "v       <stem>.v beside the book, one V module",
          "bend    <stem>.bend beside the book, one Bend 2 file",
          "cobol   <stem>.cob beside the book, free-format GnuCOBOL",
          "asm     <stem>.s, Thumb for Cortex-M0",
          "otp     <stem>_otp.ex, a GenServer per process",
          "exunit    one ExUnit module for the closed equations",
          "pytest    equations and order tests; --checker-only prints the checker",
          "rust-test one Rust test file for the closed equations",
          "csharp-test one C# xUnit file for the closed equations",
          "fsharp-test one F# xUnit file for the closed equations",
          "family-json the hold graph of each family, as JSON, on standard output",
          "mermaid  one flowchart per keyed family, or one sequence diagram",
          "mbi       <stem>.mbi beside the book, exactly one graded run",
          "wgsl    U32, U8, and F32 element kernels and a wgpu crate in --out DIR",
          "verilog <stem>.v beside the book, combinational Verilog-2001 modules"
        ]
      },
      %{
        name: :out,
        type: :string,
        value: "DIR",
        default: "none",
        doc:
          "With --backend wgsl, write kernels/<name>.wgsl and a wgpu crate at DIR. Absent, wgsl prints the kernel text and the Rust session image and writes no directory. With --backend rattle, write a Rattle crate (BUILD.bazel, src/lib.rt, specs/Lib.antt, proofs/Lib.antt, proofs/Invariants.antt) at DIR. Absent, rattle writes <stem>.rt beside the book. Other backends refuse the flag."
      },
      %{
        name: :node,
        type: :string,
        value: "NAME",
        default: "none",
        doc:
          "With the elixir backend, write <stem>_node.ex beside the book: one call for each cross, registered on that node. A stay emits no call. Other backends refuse the flag."
      },
      %{
        name: :checker_only,
        type: :boolean,
        default: "false",
        doc:
          "With --backend pytest, print only the order checker. The module imports the standard library and nothing else. trace, g_trace, cf_trace, and f_trace are the same functions the pytest module calls. A book with no session, choreography, or keyed family is refused: pytest: no order checker: <path> has no session, choreography, or keyed family. A graph the checker cannot prepare is refused with that graph's message. The equation module is not printed, and nothing is written. --impl and --imports do not change the checker. Other backends refuse the flag. Absent, the pytest module keeps the checker inline."
      },
      %{
        name: :imports,
        type: :boolean,
        default: "false",
        doc:
          "With --backend exunit, --backend pytest, --backend rust-test, --backend csharp-test, or --backend fsharp-test, also collect the closed equations of the files this book imports directly. It is an error with any other backend. Absent, the suite is this file only."
      },
      %{
        name: :impl,
        type: :string,
        value: "MODULE",
        default: "the file stem",
        doc:
          "With --backend pytest, the Python module the tests import. Each segment is an identifier and not a keyword. Absent, the module is the file stem folded to an identifier, or <name>_muro when that name is a standard-library module or a hard keyword. MURO_IMPL_<STEM> overrides it when the tests run, and that does not change the file. The variable is the book stem, so string.muro is MURO_IMPL_STRING. With --backend rust-test, a Rust path the tests call. Each segment is an identifier, a path keyword (crate, self, super, Self), or r# plus an identifier. Absent, the tests call the emitted <stem>.rs beside the test file. The Rust path is fixed in the file. With --backend csharp-test, a C# type the tests call, optionally prefixed with global::. Each segment is an identifier that is not a keyword, or @ plus an identifier. Absent, a fact that reduces on both sides compares the two normal forms, and a param or a side that does not reduce is a call of the file stem. The type is fixed in the file. With --backend fsharp-test, an F# module the tests call. Each segment is an identifier that is not a keyword, or a double-backticked identifier. Absent, a fact that reduces on both sides compares the two normal forms, and a param or a side that does not reduce is a call of the file stem. The module is fixed in the file. Other backends refuse the flag."
      },
      %{
        name: :prefix,
        type: :string,
        value: "TEXT",
        default: "",
        doc:
          "With --backend c, prepend TEXT to every run the host calls and to that book's session entry points. TEXT is a C identifier, and it includes the separator, as in admit_. Other backends refuse the flag. Absent, the C names are unchanged."
      },
      %{
        name: :fuel,
        type: :integer,
        value: "N",
        default: "the checker default",
        doc:
          "How far the checker reduces, for each definition, before the book is emitted. N is a positive integer. A book that runs out of fuel is refused. Raise N and emit again. Every backend accepts it."
      },
      %{
        name: :runtime_module,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "With --backend rust or --backend rattle, a path such as crate::muro_rt. The book is written as use PATH::*; and does not carry its own copy of the runtime, so books emitted with the same PATH share muro__slice, muro__Nat, and the other runtime types, and a value passes between them without a copy. Each segment is an identifier, r# plus an identifier, or a path keyword, and the last segment is not crate, self, super, or Self. Other backends refuse the flag. Absent, the file is self-contained."
      },
      %{
        name: :emit_runtime,
        type: :boolean,
        default: "false",
        doc:
          "With --backend rust or --backend rattle and --runtime-module, also write the runtime module beside the book, named after the last segment of PATH (crate::muro_rt is muro_rt.rs for rust and muro_rt.rt for rattle). The types, helpers, and fields are pub, so PATH may name a module in another crate. It is an error without --runtime-module."
      },
      %{
        name: :no_judge,
        type: :boolean,
        default: "false",
        doc:
          "With --backend family-json or --backend mermaid, check the book without searching any family graph. A temporal formula over a family is walked and not decided, and a for every key step's obligation is not searched. family-json writes each temporals entry with result \"not judged\" and null states and transitions, and every other field as it would. mermaid prints the same text. Run muro check for the verdicts. Other backends refuse the flag."
      },
      %{
        name: :namespace,
        type: :string,
        value: "NAME",
        default: "the book stem (lean), or none (csharp-test, fsharp-test)",
        doc:
          "With --backend lean, the Lean namespace that holds every definition. NAME is one or more dot-separated identifiers, none a Lean keyword. Absent, it is the book stem in UpperCamel: keyed-release.muro is KeyedRelease. With --backend csharp-test, wrap the test class in a file-scoped `namespace NAME;` declaration. Each segment is a C# identifier that is not a keyword, or @ plus an identifier. Absent, no namespace is emitted. With --backend fsharp-test, prefix the top-level module declaration as `module NAME.<stem>Tests`. Each segment is an F# identifier that is not a keyword, or a double-backticked identifier. Absent, the file starts with `module <stem>Tests`. Other backends refuse the flag."
      },
      %{
        name: :package,
        type: :string,
        value: "NAME",
        default: "the book stem",
        doc:
          "With --backend go, the package clause. NAME matches ^[a-z][a-z0-9_]*$ and is not a Go keyword or a predeclared identifier. Other backends refuse the flag. Absent, the package is the book stem: lowercased, with a character outside that set replaced by an underscore."
      },
      %{
        name: :v_module,
        type: :string,
        value: "NAME",
        default: "the book stem",
        doc:
          "With --backend v, the module clause. NAME matches ^[a-z][a-z0-9_]*$ and is neither a V keyword nor a primitive type name. Other backends refuse the flag. Absent, the module is the book stem: lowercased, with a character outside that set replaced by an underscore."
      },
      %{
        name: :contracts,
        type: :boolean,
        default: "false",
        doc:
          "With --backend v or --backend rattle, write requires and ensures on a pub fn from proved evidence about that run. With --backend rattle, a contracted function is also marked #[total] and its clauses use AnTT syntax (requires { ... } and ensures { result ... }); with --out DIR, those clauses sit in src/lib.rt beside specs/ and proofs/. With --backend v, the evidence is axiom-free and has no hole. Its binders are the run's parameters, then zero or more hypotheses, then an identity whose left side is that run applied to those parameters, once. A hypothesis is a WBool fact, c ≡ wtrue or c ≡ wfalse. wtrue is a requires line. wfalse is requires !(c). The conclusion is ensures result == rhs for U8, U32, U64, I64, or Nat, and ensures result or ensures !result when the result is WBool and the right side is wtrue or wfalse. The right side uses parameters, word literals, addi, subi, muli, eqi, lti, lei, andi, ori, xori, and noti on U8, U32, and U64, a shift by a literal count below the width, sliceLen, and a widening cast among U8, U32, and U64. Proofs with the same hypothesis list share one requires block, and their ensures lines stay in book order. When the lists differ, the unique longest list is the one written. Two different lists of that length write no contract for that run. A shorter list is not copied under the longer requires. An evidence that reaches an axiom, a hypothesis that is not one of those WBool facts, a conclusion outside that table, a run that builds bytes, and a parameter that is not a word, Nat, or Slice, is emitted without a contract. A contract is attached when the emitted body is a straight return that v verify checks under the clauses. Casts in that body are in range once the requires lines are assumed, and each arithmetic operator stays inside its result type. A bounded search keeps the requires lines only when a concrete assignment of the parameters makes every one true, under the width, signedness, and overflow rules of the V types. A slice length is at least 0. When that search finds no such assignment, the run is emitted without a contract. A noti of a U8 drops the contract the same way. V promotes ~ of a u8 or a u16 to a signed int, and those bits are not the unsigned residue. noti of a U32 or a U64 stays. A run whose body calls another function, including a wrapping helper or a shift helper, is emitted without a contract. A run whose body casts a value outside the result type is emitted without a contract. An I64 literal in a clause is its signed value, from i64(-9223372036854775808) through i64(9223372036854775807). A skipped run is the same text as without the flag. The clauses sit between the return type and the body. The file then needs a V that accepts requires and ensures. v verify checks the clauses and the arithmetic obligations. That solver, and this translation, are independent of muro's proof check. A requires is also checked when the program runs, and a caller that violates it stops. Passing -prod erases the clauses. Without this flag the file is unchanged. When no run gains a clause, the bytes match the file without the flag, and that file is the one V 0.5.2 accepts. Other backends refuse the flag."
      },
      %{
        name: :haskell_linear,
        type: :boolean,
        default: "false",
        doc:
          "With --backend haskell, emit a %1 arrow for each binder muro grades as linear. An affine binder and a graded binder stay ordinary arrows. GHC linear means exactly once. Muro affine means at most once. The muro checker remains the enforcement. This flag is an independent cross-check. Other backends refuse it. Absent, the module does not enable LinearTypes."
      },
      %{
        name: :asm_skip_unsupported,
        type: :boolean,
        default: "false",
        doc:
          "With --backend asm, emit the runs that fit the Cortex-M0 fragment and skip each run that does not. A skipped run is one comment in the assembly file, `@ skipped: <name>: <reason>`, and one line on standard error, `asm: skipped <name>: <reason>`, in book order. The reason is `asm:scope: run <name>: <detail>`, naming the construct that is outside the fragment, or `c:string: run <name>` or `c:lambda: run <name>` when that is the refusal. Use it when a protocol book also carries a run outside the fragment, such as a run whose result has layout `Unit`, and you are linking several books into one firmware image. The instructions of an emitted run are the ones a strict emit writes for that run. Nothing is emitted for a skipped run, not a label and not a symbol. Its name stays reserved for generated-step numbering, so a generated step never takes it. An emitted run, a fold step, a stream step, or a session that calls a skipped run refuses the book. The message names the caller, the callee, and the reason, and nothing is written. A book whose every run is skipped is refused. Proofs are unchanged: spec and evidence are still omitted. Absent, one run outside the fragment refuses the whole book. The message names the first such run in book order. Other backends refuse the flag."
      },
      %{
        name: :asm_prefix,
        type: :string,
        value: "TEXT",
        default: "none",
        doc:
          "With --backend asm, prepend TEXT to every symbol this file defines, including the Nat runtime, the protocol helpers, and session labels. TEXT is joined as written, with no extra character: pass ws_ to get ws_has. It must match ^[A-Za-z_][A-Za-z0-9_]*$. A local label .Lname becomes .LTEXTname, so it stays out of the symbol table. A symbol is renamed only where a symbol stands: a label, a .global, .type, .size or .word operand, a .section name or comdat group, a branch target, a term after =, and the label of ldr or adr. A mnemonic, a register, and any other directive operand (unified, cortex-m0, %progbits, comdat) are never renamed, so a run may be named after one. The weak COMDAT literals keep their names so books with the same bytes share one copy: muro_b_<64 hex digits of the SHA-256 of the bytes>, and muro_empty_bytes. The file defines every symbol it mentions, so it imports nothing for the host to provide. Reset_Handler and the vector table stay in the host file under those names. Use a different TEXT for each book so two images can be assembled separately and linked, even when both define has, hasToken, or lower. Absent, the names are unchanged and the file is the same bytes as before. Other backends refuse the flag."
      },
      %{
        name: :explain,
        type: :boolean,
        default: "false",
        doc:
          "With --backend asm (without --asm-skip-unsupported) or --backend verilog, a book outside the fragment is refused with one line per refused run, in book order, and writes no file. Each line is `asm:scope: run <name>: <detail>` or `verilog:scope: run <name>: <detail>`. Absent, the refusal is only the first of those lines. A book inside the fragment emits the same file either way. With --backend asm --asm-skip-unsupported the skipped runs are already listed, and this flag does not change that file. Other backends refuse the flag."
      },
      %{
        name: :module,
        type: :string,
        value: "NAME",
        default: "the book stem",
        doc:
          "With --backend core, the Core Erlang module atom. NAME is a non-empty UTF-8 string of at most 255 characters without control characters. Absent, the module atom is the book stem. The output path stays <stem>.core beside the book. Other backends refuse the flag."
      },
      %{
        name: :validate,
        type: :boolean,
        default: "false",
        doc:
          "With --backend core, build and verify an erasable sidecar certificate <stem>.core.cert.muro by proof by reflection against core-erlang/kernel.muro and core-erlang/validate.muro before writing any file. Coverage is printed on standard error per run definition as validated, validated_conditional (naming tested_only callees), or tested_only (with the core:scope reason). Closures, streams, machine words, strings, bytes, slices, F32, and tensors are classified tested_only before validation. A validation failure on an in-scope run is an emitter bug: it exits 1 and writes neither <stem>.core nor <stem>.core.cert.muro. The .core bytes are identical with and without --validate. Other backends refuse the flag."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro emit reads one .muro file, checks it, and emits run definitions. Spec and evidence are omitted. elixir, the default, prints one module on standard output and writes no file. When the book has a session, a choreography, a choreography family, or a keyed family that the order checker can prepare, the same module carries those order checks beside the run functions and repr codecs (and down for a may fail meeting). Public order-check functions are init/2, step/4, down/3, done?/2, expected/2, trace/4, g_*, and cf_*; runs keep their names, and a colliding order-check name takes _2, _3, ... deterministically. Books without emittable protocols keep their run-only output. core writes <stem>.core beside the book from Muro.IR for OTP :from_core; --validate checks the emitted Core Erlang against Muro.IR by reflection in Muro and writes <stem>.core.cert.muro beside it, reporting each run as validated, validated_conditional, or tested_only, and failing closed without writing output if any in-scope run fails validation. c, rust, rattle, zig, and asm write a file beside the book and print that path. rattle writes <stem>.rt beside the book by default (homogeneous with rust, with explicit Drop derives, linear protocol states, and overflow-free arithmetic and indexing helpers); --contracts adds #[total] and AnTT requires and ensures blocks from proved evidence when satisfiable and in range, and --out DIR writes a Rattle crate (BUILD.bazel, src/lib.rt, specs/Lib.antt, proofs/Lib.antt, proofs/Invariants.antt). In Zig, a function takes `muro__allocator` first only if it allocates, directly or through a call; a Zig function without it returns a plain type, and a Zig function with it returns an error union. js writes <stem>.mjs, <stem>.d.ts, and <stem>.d.mts beside the book and prints those paths. The two declaration files carry the same text. .d.mts is the file TypeScript attaches to an import of the .mjs. .d.ts is the file an extensionless import reads. python writes <module>.py beside the book and prints that path. The module name is the file stem folded the way pytest imports it, so word-kind.muro is word_kind.py. A hard keyword, or a folded name that is a standard-library module, is <name>_muro, so string.muro is string_muro.py and class.muro is class_muro.py. MURO_IMPL_<STEM> overrides the pytest import and is the book stem. Each run is a function. Values match the pytest literals. A self-tail call is a loop, and other named recursion is trampolined. A repr writes decode_<type> and encode_<type>. A session, a choreography, a keyed family, a temporal formula, a stream, and an F32 or machine run are refused. The file imports only the standard library. go writes <stem>.go beside the book and prints that path: one package for the sessions, the choreography monitors, the keyed families, and the run functions. lean writes <stem>.lean beside the book and prints that path: Lean 4 core only, data as inductive types, runs as total defs, each closed evidence equation as rfl, which Lean's kernel checks. That check is the host kernel, not a proof that Muro emit is correct. The same file also emits a session, a choreography monitor, and a keyed family as a total step that returns Except. A small finite machine has a decide theorem. lean refuses a stream. haskell writes <stem>.hs beside the book and prints that path: one Safe module, data as strict algebraic types, runs as strict functions, Nat as Natural, and a guarded stream as a lazy tail.

      A session in the supported fragment is a phantom channel indexed by a promoted protocol. The host drives an in-memory pair of endpoints. A recursive session unfolds one step. --haskell-linear emits a %1 arrow for a binder muro grades as linear. An affine or graded binder stays an ordinary arrow. The muro checker remains the enforcement. It refuses a choreography, a keyed family, a temporal formula, a conformance, a meeting, an F32 or machine run, and a session outside that fragment. v writes <stem>.v beside the book and prints that path: one module, data as enums and structs, runs as functions, Nat as a checked u64, and a session as a step function. A choreography, a keyed family, and a temporal formula are refused. A slice shares its bytes. A run that builds bytes appends to a caller buffer. bend writes <stem>.bend beside the book and prints that path: one Bend 2 file, data as Data types, runs as total defs, Nat as Nat, and U32 as U32. A closed Nat above 4294967295 is refused. A binder used twice on one path is marked + when its type is Data. bend --check-only accepting the file is Bend's checker, not a proof that Muro emit is correct. A stream, a session, a choreography, a keyed family, a temporal formula, a conformance, a meeting, U8, U64, I64, F32, and bytes are refused. cobol writes <stem>.cob beside the book and prints that path. The file is free-format GnuCOBOL. Recursive runs are IS RECURSIVE subprograms with LOCAL-STORAGE; non-recursive and self-tail-recursive runs use WORKING-STORAGE. Nat is a checked 64-bit binary word and machine words are native binary. A slice or a string is a length plus a fixed buffer of 4096 octets. A longer literal is refused at emit time. A concatenation past that stops the process with status 1. A session, a choreography, a keyed family, a temporal formula, a stream, a lambda, a fold, an F32 operator, polymorphic data, indexed data, and recursive data are refused. --contracts, with --backend v, writes requires and ensures from proved evidence about a run when the emitted body is a straight return that v verify checks. Casts in that body stay in range under the requires lines, and arithmetic stays inside each result type. A bounded search keeps the requires lines only when a concrete assignment of the parameters makes every one true, under the width, signedness, and overflow rules of the V types. A slice length is at least 0. When that search finds no such assignment, the run is emitted without a contract. A noti of a U8 drops the contract the same way. V promotes ~ of a u8 or a u16 to a signed int, and those bits are not the unsigned residue. noti of a U32 or a U64 stays. A call, including a wrapping helper or a shift helper, and a cast outside the result type, leave that run as it is without the flag. An I64 literal in a clause is its signed value, and the minimum is i64(-9223372036854775808). The file then needs a V that accepts those clauses. v verify checks them. V's solver and this translation are independent of muro's proof check. A requires is also checked when the program runs, and a caller that violates it stops. Passing -prod erases the clauses. Without the flag the file is unchanged. When no run gains a clause, the bytes are the same as without the flag. Other backends refuse the flag. The executable does not load a Mix project, so c writes the .h and the .c only and does not build a NIF. otp writes a GenServer for each conforming process. exunit prints one ExUnit module for the book's closed equations. pytest prints one pytest module for those same equations. A book with a session, a choreography, or a keyed family also gets the order checker and one order test per protocol in that same module. --checker-only prints that checker alone. The module imports only the standard library, and nothing is written. A book with no such protocol is refused, and a graph the checker cannot prepare is refused. The equation module is not printed. rust-test prints one Rust test file for those same equations. csharp-test prints one C# xUnit file for those same equations. fsharp-test prints one F# xUnit file for those same equations. family-json prints the hold graph of each family as JSON on standard output, with each temporal formula over that family and the verdict muro check prints. With --no-judge, no family graph is searched and each formula is "not judged". mermaid prints that graph as Mermaid: one flowchart per keyed family, and one sequence diagram per family of a choreography. mbi writes <stem>.mbi beside the book only when exactly one exported run erases, and prints that path. The binder grades stay. A refusal writes nothing and prints no path. An image already beside the book stays byte for byte, including when the book has no exported run and when it has more than one. muro-beam loads that file. It is not Erlang BEAM bytecode. Data, a pair, a word, or a stream is refused. A run the entry calls is a definition in the image. A name that is not a run, and two definitions that call each other, are refused. Zero exported runs, and more than one, are refused. muro-beam checks the image again. Writing the file is not that check. wgsl prints the U32, U8, and F32 element kernels and the Rust session image. With --out DIR it writes DIR/kernels and a wgpu crate and prints those paths. A run outside that fragment is a comment that names the definition. It is not approximated. The WGSL backend is trusted generated code, covered by emit tests. verilog writes <stem>.v beside the book and prints that path: one combinational Verilog-2001 module per exported run in the Slice 1 fragment (WBool, U8, U32, U64, I64, all-nullary data, Opt of any fragment type, pairs, non-recursive single-constructor records or unboxed data, and unrolled structural folds over statically sized vectors). divi and remi fold to an Opt constant when both operands are closed word literals of the same kind (wnone for a zero divisor and for I64 minimum divided by -1). Everything else (F32, String, Slice, Bytes, heap allocation, closures, unbounded or data-dependent recursion, and any other division or remainder, including a variable dividend with a literal divisor) is refused by name as verilog:scope: run <name>: <detail> and writes no file. --explain with --backend verilog prints every refused run in book order. The Verilog backend is trusted generated code, covered by emit tests. --asm-skip-unsupported, with --backend asm, writes the runs that fit the Cortex-M0 fragment and skips the rest: one comment in the file and one line on standard error per skipped run. The reason names the run and the construct. An emitted run or session that calls a skipped run refuses the book and names both, and a book whose every run is skipped is refused. In the Cortex-M0 protocol image, books using only zero-heap layouts emit no arena, while books using multi-constructor or recursive boxed data, pairs, or polymorphic 64-bit slots bump-allocate through muro_alloc, muro_reset, and muro_arena_init (trapping via muro_trap on exhaustion). In the Cortex-M0 protocol image, an exported Bytes or Slice run that reaches bytesCat takes a caller-provided output slice (p, cap) in r0/r1, returns the written slice in r0/r1, traps via muro_trap on capacity overflow, and reports any static buffer bound as an @ buffer comment and an asm: buffer line on standard error; an exported run with another result type that reaches bytesCat is refused. --explain, with --backend asm, prints one asm:scope line per run outside the fragment, in book order, and writes no file. Absent, the refusal names only the first such run. A book inside the fragment emits the same file either way. --asm-prefix TEXT prepends TEXT to every symbol that file defines (a local .Lname becomes .LTEXTname, and the weak COMDAT literals muro_b_<digest> and muro_empty_bytes keep their names), joined as written, so http_has and ws_has can be linked into one image. The assembly file imports no host symbol. Nothing here is a proof that the host translation is the book. There is no verified compilation. After the proved fragment, tests and trust take over.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro emit path.muro [--backend NAME] [--node NAME] [--imports]",
          "    [--prefix TEXT] [--impl MODULE] [--package NAME] [--namespace NAME]",
          "    [--v-module NAME] [--contracts] [--fuel N] [--runtime-module PATH]",
          "    [--emit-runtime] [--no-judge] [--out DIR] [--haskell-linear]",
          "    [--asm-skip-unsupported] [--asm-prefix TEXT] [--explain]",
          "    [--checker-only] [--validate] [--module NAME]"
        ])
      ),
      Muro.CLI.Text.section(
        "ARGUMENTS",
        Muro.CLI.Text.arguments([
          {"path.muro", "Required. The book to emit."}
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples(
          [
            {"muro emit book.muro", "Print the Elixir module."},
            {"muro emit book.muro --backend core", "Write book.core beside the book."},
            {"muro emit book.muro --backend rust", "Write book.rs beside the book."},
            {"muro emit book.muro --backend rattle", "Write book.rt beside the book."},
            {"muro emit book.muro --backend rattle --contracts",
             "Write book.rt with #[total], requires, and ensures from proved evidence."},
            {"muro emit book.muro --backend rattle --out out",
             "Write a Rattle crate (BUILD.bazel, src/lib.rt, specs/, proofs/) under out."},
            {"muro emit book.muro --backend rust --fuel 5000000", "Raise the checker's fuel."},
            {"muro emit book.muro --backend rust --runtime-module crate::rt",
             "Write book.rs as use crate::rt::*; add --emit-runtime to write rt.rs."},
            {"muro emit book.muro --backend zig", "Write book.zig beside the book."},
            {"muro emit book.muro --backend js", "Write book.mjs, book.d.ts, and book.d.mts."},
            {"muro emit book.muro --backend python",
             "Write book.py beside the book. A stdlib or keyword stem is <stem>_muro.py."},
            {"muro emit book.muro --backend go", "Write book.go beside the book."},
            {"muro emit book.muro --backend lean", "Write book.lean beside the book."},
            {"muro emit book.muro --backend haskell", "Write book.hs beside the book."},
            {"muro emit book.muro --backend v", "Write book.v beside the book."},
            {"muro emit book.muro --backend v --contracts",
             "Write book.v with requires and ensures from proved evidence."},
            {"muro emit book.muro --backend bend", "Write book.bend beside the book."},
            {"muro emit book.muro --backend haskell --haskell-linear",
             "Write book.hs with a %1 arrow for each linear binder."},
            {"muro emit book.muro --backend c", "Write book.h and book.c. No NIF."},
            {"muro emit book.muro --backend exunit", "Print an ExUnit module."},
            {"muro emit book.muro --backend pytest",
             "Print equation tests, and order tests when the book has a protocol."},
            {"muro emit book.muro --backend pytest --checker-only",
             "Print the order checker. The module imports only the standard library."},
            {"muro emit book.muro --backend rust-test", "Print a Rust test file."},
            {"muro emit book.muro --backend csharp-test", "Print a C# xUnit file."},
            {"muro emit book.muro --backend fsharp-test", "Print an F# xUnit file."},
            {"muro emit book.muro --backend family-json", "Print the hold graph as JSON."},
            {"muro emit book.muro --backend family-json --no-judge",
             "Print the hold graph as JSON without searching the family graph."},
            {"muro emit book.muro --backend mermaid", "Print the hold graph as Mermaid."},
            {"muro emit book.muro --backend mbi", "Write book.mbi beside the book."},
            {"muro emit book.muro --backend wgsl --out out",
             "Write kernels and a wgpu crate under out."},
            {"muro emit book.muro --backend verilog",
             "Write combinational Verilog-2001 modules to book.v beside the book."},
            {"muro emit book.muro --backend verilog --explain",
             "Name every run outside the combinational Verilog fragment."},
            {"muro emit http.muro --backend asm --asm-prefix http_",
             "Prefix every symbol so this book can be linked beside another."},
            {"muro emit ws.muro --backend asm --asm-skip-unsupported --asm-prefix ws_",
             "Skip a run outside the fragment, prefix the rest, and link ws_has beside http_has."},
            {"muro emit book.muro --backend asm --explain",
             "Name every run outside the Cortex-M0 fragment."}
          ],
          "\n\n"
        )
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0",
           "The module was printed, or the files were written. mbi writes one .mbi and prints its path. Writing it is not acceptance."},
          {"1",
           "The book does not check, an .mbi image refuses a run, the backend is unknown, the path is missing or not exactly one, or a flag does not apply."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre([
          "https://muro-lang.dev/docs/emit",
          "https://muro-lang.dev/docs/python",
          "https://muro-lang.dev/docs/exunit",
          "https://muro-lang.dev/docs/pytest",
          "https://muro-lang.dev/docs/rust-test",
          "https://muro-lang.dev/docs/csharp-test",
          "https://muro-lang.dev/docs/fsharp-test",
          "https://muro-lang.dev/docs/gpu",
          "https://muro-lang.dev/docs/verilog",
          "https://muro-lang.dev/docs/haskell",
          "https://muro-lang.dev/docs/v",
          "https://muro-lang.dev/docs/bend",
          "https://muro-lang.dev/docs/cobol",
          "https://muro-lang.dev/docs/rattle"
        ])
      )
    ])
  end

  @doc false
  def run(args, opts \\ []) do
    nif = Keyword.get(opts, :nif, :auto)
    {parsed, paths, invalid} = OptionParser.parse(args, strict: switches())

    cond do
      invalid != [] ->
        {:raise, "", "unknown option: #{inspect(invalid)}"}

      true ->
        backend = Keyword.get(parsed, :backend, "elixir")
        node = Keyword.get(parsed, :node)
        imports? = Keyword.get(parsed, :imports, false)
        prefix = Keyword.get(parsed, :prefix)
        impl = Keyword.get(parsed, :impl)
        package = Keyword.get(parsed, :package)
        v_module = Keyword.get(parsed, :v_module)
        contracts? = Keyword.get(parsed, :contracts, false)
        namespace = Keyword.get(parsed, :namespace)
        runtime = Keyword.get(parsed, :runtime_module)
        emit_runtime? = Keyword.get(parsed, :emit_runtime, false)
        fuel = Keyword.get(parsed, :fuel)
        no_judge? = Keyword.get(parsed, :no_judge, false)
        out = Keyword.get(parsed, :out)
        linear? = Keyword.get(parsed, :haskell_linear, false)
        asm_skip? = Keyword.get(parsed, :asm_skip_unsupported, false)
        asm_prefix = Keyword.get(parsed, :asm_prefix)
        checker_only? = Keyword.get(parsed, :checker_only, false)
        explain? = Keyword.get(parsed, :explain, false)
        validate? = Keyword.get(parsed, :validate, false)
        core_module = Keyword.get(parsed, :module)

        cond do
          fuel != nil and fuel <= 0 ->
            {:raise, "", "--fuel must be a positive integer"}

          validate? and backend != "core" ->
            {:raise, "", "--validate is only valid with --backend core"}

          core_module != nil and backend != "core" ->
            {:raise, "", "--module is only valid with --backend core"}

          core_module != nil and Muro.Emit.Core.check_module_name(core_module) != :ok ->
            {:error, message} = Muro.Emit.Core.check_module_name(core_module)
            {:raise, "", message}

          (runtime != nil or emit_runtime?) and backend not in ["rust", "rattle"] ->
            {:raise, "",
             "--runtime-module and --emit-runtime are only valid with --backend rust or --backend rattle"}

          no_judge? and backend not in ["family-json", "mermaid"] ->
            {:raise, "",
             "--no-judge is only valid with --backend family-json or --backend mermaid"}

          linear? and backend != "haskell" ->
            {:raise, "", "--haskell-linear is only valid with --backend haskell"}

          asm_skip? and backend != "asm" ->
            {:raise, "", "--asm-skip-unsupported is only valid with --backend asm"}

          asm_prefix != nil and backend != "asm" ->
            {:raise, "", "--asm-prefix is only valid with --backend asm"}

          explain? and backend not in ["asm", "verilog"] ->
            {:raise, "", "--explain is only valid with --backend asm or --backend verilog"}

          asm_prefix != nil && Muro.Emit.Asm.prefix_error(asm_prefix) != :ok ->
            {:error, message} = Muro.Emit.Asm.prefix_error(asm_prefix)
            {:raise, "", message}

          emit_runtime? and runtime in [nil, ""] ->
            {:raise, "", "--emit-runtime needs --runtime-module"}

          runtime != nil and backend == "rust" and not Muro.Emit.Rust.runtime_path?(runtime) ->
            {:raise, "", Muro.Emit.Rust.runtime_path_msg(runtime)}

          runtime != nil and backend == "rattle" and not Muro.Emit.Rattle.runtime_path?(runtime) ->
            {:raise, "", Muro.Emit.Rattle.runtime_path_msg(runtime)}

          namespace != nil and backend not in ["lean", "csharp-test", "fsharp-test"] ->
            {:raise, "",
             "--namespace is only valid with --backend lean, --backend csharp-test, or --backend fsharp-test"}

          out not in [nil, ""] and backend not in ["wgsl", "rattle"] ->
            {:raise, "", "--out is only valid with --backend wgsl or --backend rattle"}

          v_module not in [nil, ""] and backend != "v" ->
            {:raise, "", "--v-module is only valid with --backend v"}

          contracts? and backend not in ["v", "rattle"] ->
            {:raise, "", "--contracts is only valid with --backend v or --backend rattle"}

          checker_only? and backend != "pytest" ->
            {:raise, "", "--checker-only is only valid with --backend pytest"}

          true ->
            fo =
              if(fuel, do: [fuel: fuel], else: []) ++
                if(namespace != nil, do: [namespace: namespace], else: []) ++
                if(runtime, do: [runtime: runtime, emit_runtime: emit_runtime?], else: []) ++
                if(no_judge?, do: [judge: false], else: []) ++
                if(v_module not in [nil, ""], do: [module: v_module], else: []) ++
                if(core_module != nil, do: [module: core_module], else: []) ++
                if(contracts?, do: [contracts: true], else: []) ++
                if(linear?, do: [linear: true], else: []) ++
                if(asm_skip?, do: [skip_unsupported: true], else: []) ++
                if(explain?, do: [explain: true], else: []) ++
                if(validate?, do: [validate: true], else: []) ++
                if(is_binary(asm_prefix), do: [prefix: asm_prefix], else: [])

            case paths do
              [path] ->
                emit(
                  path,
                  backend,
                  node,
                  imports?,
                  nif,
                  prefix,
                  impl,
                  package,
                  out,
                  checker_only?,
                  fo
                )

              _other ->
                {:raise, "", "expected one path"}
            end
        end
    end
  end

  defp emit(path, backend, node, imports?, nif, prefix, impl, package, out, checker_only?, fo) do
    cond do
      backend == "beam" ->
        {:raise, "",
         "--backend beam is refused. Use --backend mbi. The file is the .mbi image muro-beam loads, not Erlang BEAM bytecode."}

      imports? and backend not in ["exunit", "pytest", "rust-test", "csharp-test", "fsharp-test"] ->
        {:raise, "",
         "--imports is only valid with --backend exunit, --backend pytest, --backend rust-test, --backend csharp-test, or --backend fsharp-test"}

      impl not in [nil, ""] and
          backend not in ["pytest", "rust-test", "csharp-test", "fsharp-test"] ->
        {:raise, "",
         "--impl is only valid with --backend pytest, --backend rust-test, --backend csharp-test, or --backend fsharp-test"}

      prefix not in [nil, ""] and backend != "c" ->
        {:raise, "", "--prefix is only valid with --backend c"}

      package not in [nil, ""] and backend != "go" ->
        {:raise, "", "--package is only valid with --backend go"}

      backend == "v" and is_nil(node) ->
        files(Muro.emit_v(path, fo))

      backend == "exunit" and is_nil(node) ->
        emit_exunit(path, imports?, fo)

      backend == "pytest" and is_nil(node) ->
        emit_pytest(path, imports?, impl, checker_only?, fo)

      backend == "rust-test" and is_nil(node) ->
        emit_rust_test(path, imports?, impl, fo)

      backend == "csharp-test" and is_nil(node) ->
        emit_csharp_test(path, imports?, impl, fo)

      backend == "fsharp-test" and is_nil(node) ->
        emit_fsharp_test(path, imports?, impl, fo)

      backend == "c" and is_nil(node) ->
        emit_c(path, nif, prefix, fo)

      backend == "go" and is_nil(node) ->
        emit_go(path, package, fo)

      backend == "lean" and is_nil(node) ->
        files(Muro.emit_lean(path, fo))

      backend == "haskell" and is_nil(node) ->
        files(Muro.emit_haskell(path, fo))

      backend == "bend" and is_nil(node) ->
        files(Muro.emit_bend(path, fo))

      backend == "cobol" and is_nil(node) ->
        files(Muro.emit_cobol(path, fo))

      backend == "rattle" and is_nil(node) ->
        opts = if out in [nil, ""], do: fo, else: Keyword.put(fo, :out, out)
        files(Muro.emit_rattle(path, opts))

      backend == "python" and is_nil(node) ->
        files(Muro.emit_python(path, fo))

      backend == "wgsl" and is_nil(node) ->
        emit_wgsl(path, out, fo)

      backend == "verilog" and is_nil(node) ->
        files(Muro.emit_verilog(path, fo))

      true ->
        dispatch(path, backend, node, nif, fo)
    end
  end

  defp emit_wgsl(path, out, fo) do
    opts = if out in [nil, ""], do: fo, else: Keyword.put(fo, :out, out)

    case Muro.emit_wgsl(path, opts) do
      {:ok, text} when is_binary(text) ->
        nl = if String.ends_with?(text, "\n"), do: "", else: "\n"
        {:ok, text <> nl, ""}

      {:ok, paths} when is_list(paths) ->
        files({:ok, paths})

      {:error, message} ->
        {:raise, "", message}
    end
  end

  defp emit_go(path, package, fo) do
    opts = if package in [nil, ""], do: fo, else: [package: package] ++ fo
    files(Muro.emit_go(path, opts))
  end

  defp emit_exunit(path, imports?, fo) do
    opts = fo ++ if(imports?, do: [imports: true], else: [])

    case Muro.emit_exunit(path, Muro.Emit.exunit_module(path), opts) do
      {:ok, %{source: src, skips: skips, tests: n}} ->
        stderr =
          Enum.map_join(skips, fn skip ->
            "skipped #{skip.name} (#{skip.file}:#{skip.line}): #{skip.reason}\n"
          end) <> "#{n} tests, #{length(skips)} skipped\n"

        {:ok, Muro.CLI.ensure_nl(src), stderr}

      {:error, message} ->
        {:raise, "", message}
    end
  end

  defp emit_pytest(path, imports?, impl, checker_only?, fo) do
    cond do
      is_binary(impl) and impl != "" and not Muro.Emit.Pytest.module_name?(impl) ->
        {:raise, "", "--impl must be a Python module name, got: #{inspect(impl)}"}

      checker_only? ->
        case Muro.emit_pytest_checker(path, fo) do
          {:ok, src} ->
            nl = if String.ends_with?(src, "\n"), do: "", else: "\n"
            {:ok, src <> nl, ""}

          {:error, message} ->
            {:raise, "", message}
        end

      true ->
        opts = fo ++ if(imports?, do: [imports: true], else: [])
        opts = if is_binary(impl) and impl != "", do: Keyword.put(opts, :impl, impl), else: opts

        case Muro.emit_pytest(path, opts) do
          {:ok, %{source: src, skips: skips, tests: n, order: order}} ->
            note =
              case order do
                {:skipped, message} -> "pytest: order checks not emitted: #{message}\n"
                _other -> ""
              end

            stderr =
              Enum.map_join(skips, fn skip ->
                "skipped #{skip.name} (#{skip.file}:#{skip.line}): #{skip.reason}\n"
              end) <> note <> "#{n} tests, #{length(skips)} skipped\n"

            {:ok, Muro.CLI.ensure_nl(src), stderr}

          {:error, message} ->
            {:raise, "", message}
        end
    end
  end

  defp emit_rust_test(path, imports?, impl, fo) do
    cond do
      is_binary(impl) and impl != "" and not Muro.Emit.RustTest.module_path?(impl) ->
        {:raise, "", "--impl must be a Rust path, got: #{inspect(impl)}"}

      true ->
        opts = fo ++ if(imports?, do: [imports: true], else: [])
        opts = if is_binary(impl) and impl != "", do: Keyword.put(opts, :impl, impl), else: opts

        case Muro.emit_rust_test(path, opts) do
          {:ok, %{source: src, skips: skips, tests: n}} ->
            stderr =
              Enum.map_join(skips, fn skip ->
                "skipped #{skip.name} (#{skip.file}:#{skip.line}): #{skip.reason}\n"
              end) <> "#{n} tests, #{length(skips)} skipped\n"

            {:ok, Muro.CLI.ensure_nl(src), stderr}

          {:error, message} ->
            {:raise, "", message}
        end
    end
  end

  defp emit_csharp_test(path, imports?, impl, fo) do
    namespace = Keyword.get(fo, :namespace)

    cond do
      is_binary(impl) and impl != "" and not Muro.Emit.CSharpTest.type_name?(impl) ->
        {:raise, "", "--impl must be a C# type name, got: #{inspect(impl)}"}

      not is_nil(namespace) and not Muro.Emit.CSharpTest.namespace_name?(namespace) ->
        {:raise, "", "--namespace must be a C# namespace name, got: #{inspect(namespace)}"}

      true ->
        opts = fo ++ if(imports?, do: [imports: true], else: [])
        opts = if is_binary(impl) and impl != "", do: Keyword.put(opts, :impl, impl), else: opts

        case Muro.emit_csharp_test(path, opts) do
          {:ok, %{source: src, skips: skips, tests: n}} ->
            stderr =
              Enum.map_join(skips, fn skip ->
                "skipped #{skip.name} (#{skip.file}:#{skip.line}): #{skip.reason}\n"
              end) <> "#{n} tests, #{length(skips)} skipped\n"

            {:ok, Muro.CLI.ensure_nl(src), stderr}

          {:error, message} ->
            {:raise, "", message}
        end
    end
  end

  defp emit_fsharp_test(path, imports?, impl, fo) do
    namespace = Keyword.get(fo, :namespace)

    cond do
      is_binary(impl) and impl != "" and not Muro.Emit.FSharpTest.module_name?(impl) ->
        {:raise, "", "--impl must be an F# module name, got: #{inspect(impl)}"}

      not is_nil(namespace) and not Muro.Emit.FSharpTest.namespace_name?(namespace) ->
        {:raise, "", "--namespace must be an F# namespace name, got: #{inspect(namespace)}"}

      true ->
        opts = fo ++ if(imports?, do: [imports: true], else: [])
        opts = if is_binary(impl) and impl != "", do: Keyword.put(opts, :impl, impl), else: opts

        case Muro.emit_fsharp_test(path, opts) do
          {:ok, %{source: src, skips: skips, tests: n}} ->
            stderr =
              Enum.map_join(skips, fn skip ->
                "skipped #{skip.name} (#{skip.file}:#{skip.line}): #{skip.reason}\n"
              end) <> "#{n} tests, #{length(skips)} skipped\n"

            {:ok, Muro.CLI.ensure_nl(src), stderr}

          {:error, message} ->
            {:raise, "", message}
        end
    end
  end

  defp dispatch(path, "elixir", node, _nif, fo) when is_binary(node) do
    case node_atom(node) do
      {:ok, atom} ->
        case Muro.emit_node(path, atom, fo) do
          {:ok, files} -> {:ok, Muro.CLI.join_lines(files), ""}
          {:error, message} -> {:raise, "", message}
        end

      {:error, message} ->
        {:raise, "", message}
    end
  end

  defp dispatch(_path, _backend, node, _nif, _fo) when not is_nil(node) do
    {:raise, "", "--node writes the placement calls"}
  end

  defp dispatch(path, "elixir", nil, _nif, fo) do
    case Muro.emit_file(path, Muro.Emit.elixir_module(path), fo) do
      {:ok, src} -> {:ok, src <> "\n", ""}
      {:error, message} -> {:raise, "", message}
    end
  end

  defp dispatch(path, "core", nil, _nif, fo) do
    validate? = Keyword.get(fo, :validate, false)

    case Muro.emit_core_report(path, fo) do
      {:ok, paths, coverage} ->
        stderr =
          if validate? do
            coverage
            |> Enum.map(fn c ->
              "core: coverage: " <> Muro.Emit.Core.Scope.format_coverage_entry(c)
            end)
            |> Muro.CLI.join_lines()
          else
            ""
          end

        {:ok, Muro.CLI.join_lines(paths), stderr}

      {:error, message} ->
        {:raise, "", message}
    end
  end

  defp dispatch(path, "rust", nil, _nif, fo) do
    files(Muro.emit_rust(path, fo))
  end

  defp dispatch(path, "zig", nil, _nif, fo) do
    files(Muro.emit_zig(path, fo))
  end

  defp dispatch(path, "js", nil, _nif, fo) do
    files(Muro.emit_js(path, fo))
  end

  defp dispatch(path, "asm", nil, _nif, fo) do
    case Muro.emit_asm(path, fo) do
      {:ok, paths} ->
        stderr =
          paths
          |> Enum.flat_map(fn p -> p |> File.read!() |> Muro.Emit.Asm.buffer_notes() end)
          |> Muro.CLI.join_lines()

        {:ok, Muro.CLI.join_lines(paths), stderr}

      {:error, message} ->
        {:raise, "", message}
    end
  end

  defp dispatch(path, "otp", nil, _nif, fo) do
    files(Muro.emit_otp(path, fo))
  end

  # The image is written only when exactly one exported run erases.
  # Exit 0 prints that path. A refusal writes nothing and leaves a file
  # already beside the book byte for byte, so stdout stays empty.
  defp dispatch(path, "mbi", nil, _nif, fo) do
    case Muro.emit_mbi(path, fo) do
      {:ok, paths} ->
        {:ok, Muro.CLI.join_lines(paths), ""}

      {:error, message} ->
        {:raise, "", message}
    end
  end

  defp dispatch(path, "family-json", nil, _nif, fo) do
    case Muro.emit_family_json(path, fo) do
      {:ok, src} -> {:ok, src, ""}
      {:error, message} -> {:raise, "", message}
    end
  end

  defp dispatch(path, "mermaid", nil, _nif, fo) do
    case Muro.emit_mermaid(path, fo) do
      {:ok, src} -> {:ok, src, ""}
      {:error, message} -> {:raise, "", message}
    end
  end

  defp dispatch(_path, other, nil, _nif, _fo) do
    {:raise, "", "unknown backend: #{other}"}
  end

  defp emit_c(path, nif, prefix, fo) do
    opts = [nif: nif?(nif)] ++ fo
    opts = if prefix in [nil, ""], do: opts, else: Keyword.put(opts, :c_prefix, prefix)

    case Muro.emit_c(path, opts) do
      {:ok, files} -> {:ok, Muro.CLI.join_lines(files), ""}
      {:error, message} -> {:raise, "", message}
    end
  end

  defp files({:ok, paths}), do: {:ok, Muro.CLI.join_lines(paths), ""}
  defp files({:error, message}), do: {:raise, "", message}

  defp nif?(:force), do: true
  defp nif?(:auto), do: mix_project_cwd?()

  # The executable does not load a host project, so this is false there
  # and `--backend c` writes only the `.h` and the `.c`. Inside `mix`,
  # the loaded project contains the working directory and the NIF is built.
  defp mix_project_cwd? do
    case Mix.Project.get() do
      nil ->
        false

      _project ->
        cwd = Path.expand(File.cwd!())
        root = Mix.Project.project_file() |> Path.dirname() |> Path.expand()
        cwd == root or String.starts_with?(cwd, root <> "/")
    end
  end

  defp node_atom(name) do
    if name =~ ~r/^[A-Za-z_][A-Za-z0-9_@.-]*$/ do
      {:ok, String.to_atom(name)}
    else
      {:error, "expected a node name"}
    end
  end
end
