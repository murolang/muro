defmodule Muro do
  @moduledoc """
  Muro is an explicit affine dependent type theory: Elixir checks it, Agda specifies
  it, only run terms run.

  In the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence
  and `no-evid-def-in-run` forbids an evidence definition in a run.
  `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no
  spec-headed subject. Emit's omission of
  spec and evidence is by construction and tests, trusted rather than proved.
  """

  alias Muro.{Emit, Grade, Load, Prelude}

  @doc """
  Parse and check a `.muro` file. Options: `fuel: n` (see `Muro.Check.check_sig/2`).

  The prelude is in scope behind the file. A name the file defines replaces
  the prelude's. `import "path"` loads that file, relative to this one, and
  brings its declarations into scope. `import "pkg:name/file.muro"` loads
  that file from `muro_deps/`. `import "std:file.muro"` loads a book of the
  ordinary library compiled into the compiler. `root:` is the project root;
  when it is omitted, the nearest ancestor with `muro.exs` or `mix.exs` is
  used.
  """
  def check_file(path, opts \\ []) do
    with {:ok, _} <- Load.file(path, opts), do: :ok
  end

  @doc """
  `conforms to <package> <version> (sha256 <hash>)` for each package
  `path` loaded, in name order. The hash covers the package files this
  book loaded, not the whole package. `{:ok, []}` when the book imports
  no package. `{:error, message}` when the book does not check.
  """
  def conforms(path, opts \\ []) do
    case Load.open(path, opts) do
      {:ok, _book, lines} -> {:ok, lines}
      {:error, _} = err -> err
    end
  end

  @doc """
  Emit the `run` definitions of `path` as an Elixir module named `module`.

  When the book has a session, a choreography, a choreography family,
  or a keyed family that the order checker can prepare, the same module
  also carries those order checks beside the runs and `repr` codecs
  (and `down` for a `may fail` meeting). Public order-check functions
  are `init/2`, `step/4`, `down/3`, `done?/2`, `expected/2`, `trace/4`,
  `g_*`, and `cf_*`, taking `_2`, `_3`, ... deterministically if a run
  already uses a name. Books without emittable protocols keep their
  run-only output.

  `module` is the name in the source (`MyApp.Billing.Rounding` is
  `defmodule MyApp.Billing.Rounding`). It is not taken from the file
  stem. `opts` accepts `fuel: n`, `root:`, and `book:` (the label
  printed in an order-check step). A book that does not check returns
  `{:error, message}` and no module.
  Definitions imported from a package are inlined the same way as
  definitions imported from a file.
  """
  def emit_file(path, module, opts \\ []) when is_atom(module) do
    with {:ok, book} <- checked_book(path, opts),
         :ok <- Emit.refuse_elixir_may_fail(book, path, opts),
         :ok <- refuse_elixir_f32(book),
         :ok <- refuse_elixir_buf(book) do
      try do
        {:ok, Emit.emit_module(module, book, Keyword.put(opts, :path, path))}
      rescue
        e in [Emit.WordKindError] -> {:error, Exception.message(e)}
      end
    end
  end

  # A kept run that calls a dropped F32 operator would be a live call
  # of a function the module does not define. The line names the caller.
  defp refuse_elixir_f32(book) do
    case Emit.F32Refuse.prepare(Muro.Grade.erase_book(book), :elixir) do
      {:error, msg} -> {:error, msg}
      {:ok, _, _} -> :ok
    end
  end

  defp refuse_elixir_buf(book) do
    case Emit.BufRefuse.prepare(book, :elixir) do
      {:error, msg} -> {:error, msg}
      :ok -> :ok
    end
  end

  @doc """
  Emit the closed equations of `path` as an ExUnit module named `module`.

  `module` is the test module (`MyApp.RoundingTest`). The implementation
  under test defaults to the name `mix muro.emit` would give the book,
  unless `opts` sets `impl:`. `opts` also accepts `fuel:`, `root:`, and
  `book:` (the path printed in test names; relative, `/` separators).

  Returns `{:ok, %{source: source, skips: skips, tests: n}}`. `skips`
  are the equations the suite lists and does not run. A book that does
  not check returns `{:error, message}` and no module.

  This entry point, `emit_pytest/2`, `emit_rust_test/2`,
  `emit_csharp_test/2`, and `emit_fsharp_test/2` load with `params: :open`.
  A `param` nobody supplied is an assumption, so a library of params can
  be the suite. Every other backend still refuses that library.
  `imports: true` also collects closed equations from the files this
  book imports directly. The default is `false`.

  The bytes compare emitted shapes. Host data arrives with `repr` (#131),
  in `Muro.Emit.emit_closed/2`.
  """
  def emit_exunit(path, module, opts \\ []) when is_atom(module) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    load_opts = [fuel: fuel, root: Keyword.get(opts, :root), params: :open]

    with {:ok, book} <- Load.file(path, load_opts) do
      Emit.ExUnitSuite.render(
        path,
        module,
        Grade.erase_book(book),
        Keyword.put(opts, :fuel, fuel)
      )
    end
  end

  @doc """
  Emit the closed equations of `path` as a pytest module.

  The implementation defaults to the file stem (`rounding.muro` calls
  `rounding.round`), unless `opts` sets `impl:` to a Python module
  name. `opts` also accepts `fuel:`, `root:`, `book:`, and `imports:`.

  Returns `{:ok, %{source: source, skips: skips, tests: n, order: order, checker: nil}}`.
  `skips` are the equations the suite lists and does not run. `tests`
  counts those equations and, when the book has a session, a
  choreography, or a keyed family, one order test per protocol.
  `order` is `:none`, `:emitted`, or `{:skipped, message}`. `checker`
  is nil: this function keeps the checker in `source` when it emits
  one. `emit_pytest_checker/2` returns that module alone. A book
  that does not check returns `{:error, message}` and no module.

  This loads with `params: :open`, the same way `emit_exunit/3` does.
  `imports: true` also collects closed equations from the files this
  book imports directly. The default is `false`.

  Values are the literals `Muro.Emit.Pytest.print_value/2` prints.
  """
  def emit_pytest(path, opts \\ []) when is_binary(path) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    load_opts = [fuel: fuel, root: Keyword.get(opts, :root), params: :open]

    with {:ok, book} <- Load.file(path, load_opts) do
      Emit.Pytest.render(path, Grade.erase_book(book), Keyword.put(opts, :fuel, fuel))
    end
  end

  @doc """
  Emit the order checker of `path` as one Python module.

  The module imports only the standard library. `trace`, `g_trace`,
  `cf_trace`, and `f_trace` are the functions the pytest module calls.
  `opts` accepts `fuel:`, `root:`, and `book:`. `imports:` and `impl:`
  do not change the module.

  Returns `{:ok, source}` when the book has a session, a choreography,
  or a keyed family and the checker can be prepared. A book with none
  of those returns `{:error, message}` and no module. A graph the
  checker cannot prepare returns `{:error, message}` and no module.
  A book that does not check returns `{:error, message}`.

  This loads with `params: :open`, the same way `emit_pytest/2` does.
  """
  def emit_pytest_checker(path, opts \\ []) when is_binary(path) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
    load_opts = [fuel: fuel, root: Keyword.get(opts, :root), params: :open]

    with {:ok, book} <- Load.file(path, load_opts) do
      book = Grade.erase_book(book)

      if Emit.Pytest.protocol?(book) do
        case Emit.PytestOrder.render(book, path, Keyword.put(opts, :fuel, fuel)) do
          {:ok, src, _protocols} -> {:ok, src}
          {:error, message} -> {:error, message}
        end
      else
        label = Keyword.get(opts, :book, path)

        {:error,
         "pytest: no order checker: #{label} has no session, choreography, or keyed family"}
      end
    end
  end

  @doc """
  Emit the closed equations of `path` as a Rust test file.

  The tests call the emitted `<stem>.rs` beside that file, unless
  `opts` sets `impl:` to a Rust path. `opts` also accepts `fuel:`,
  `root:`, `book:`, and `imports:`.

  Returns `{:ok, %{source: source, skips: skips, tests: n}}`. `skips`
  are the equations the suite lists and does not run. A book that does
  not check returns `{:error, message}` and no file.

  This loads with `params: :open`, the same way `emit_pytest/2` does.
  `imports: true` also collects closed equations from the files this
  book imports directly. The default is `false`.

  Values are the expressions `Muro.Emit.RustTest.print_value/3` prints.
  """
  def emit_rust_test(path, opts \\ []) when is_binary(path) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    load_opts = [fuel: fuel, root: Keyword.get(opts, :root), params: :open]

    with {:ok, book} <- Load.file(path, load_opts) do
      Emit.RustTest.render(path, Grade.erase_book(book), Keyword.put(opts, :fuel, fuel))
    end
  end

  @doc """
  Emit the closed equations of `path` as a C# xUnit file.

  With no `impl:`, a fact that reduces on both sides compares the two
  normal forms, and that file names no host type. A param equation,
  or a side that does not reduce to a value, still names a host type
  (the file stem, unless `impl:` names one). Every framework reference
  and `impl:` call is written `global::`. `impl:` names a C# type and
  the left-hand side is a call of that type. `namespace:` wraps the
  test class in a file-scoped `namespace NAME;` declaration. `opts`
  also accepts `fuel:`, `root:`, `book:`, and `imports:`.

  Returns `{:ok, %{source: source, skips: skips, tests: n}}`. `skips`
  are the equations the suite lists and does not run. A book that does
  not check returns `{:error, message}` and no file.

  This loads with `params: :open`, the same way `emit_rust_test/2` does.
  `imports: true` also collects closed equations from the files this
  book imports directly. The default is `false`.

  Values are the expressions `Muro.Emit.CSharpTest.print_value/2` prints.
  """
  def emit_csharp_test(path, opts \\ []) when is_binary(path) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    load_opts = [fuel: fuel, root: Keyword.get(opts, :root), params: :open]

    with {:ok, book} <- Load.file(path, load_opts) do
      Emit.CSharpTest.render(path, Grade.erase_book(book), Keyword.put(opts, :fuel, fuel))
    end
  end

  @doc """
  Emit the closed equations of `path` as an F# xUnit file.

  With no `impl:`, a fact that reduces on both sides compares the two
  normal forms, and that file names no host module. A param equation,
  or a side that does not reduce to a value, still names a host module
  (the file stem, unless `impl:` names one). Every framework reference
  and `impl:` call is written `global.`. `impl:` names an F# module
  and the left-hand side is a call of that module. `namespace:`
  prefixes the module declaration as `module NAME.<stem>Tests`. `opts`
  also accepts `fuel:`, `root:`, `book:`, and `imports:`.

  Returns `{:ok, %{source: source, skips: skips, tests: n}}`. `skips`
  are the equations the suite lists and does not run. A book that does
  not check returns `{:error, message}` and no file.

  This loads with `params: :open`, the same way `emit_csharp_test/2` does.
  `imports: true` also collects closed equations from the files this
  book imports directly. The default is `false`.

  Values are the expressions `Muro.Emit.FSharpTest.print_value/2` prints.
  """
  def emit_fsharp_test(path, opts \\ []) when is_binary(path) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    load_opts = [fuel: fuel, root: Keyword.get(opts, :root), params: :open]

    with {:ok, book} <- Load.file(path, load_opts) do
      Emit.FSharpTest.render(path, Grade.erase_book(book), Keyword.put(opts, :fuel, fuel))
    end
  end

  @doc """
  Write `<name>.h` and `<name>.c` next to `path` for its run definitions.
  A session in the book is also a pure step: state and event in, next
  state and action out. A `run` stream is a seed, an environment, and a
  step. Machine tensors are refused (`c:machine`). A session the machine
  cannot represent is refused (`c:session`).

  An exported run whose live arguments and result are `Nat` is also a NIF.
  `elixir_make` builds `priv/<name>.so`, and `<name>.ex` loads it.
  Without `elixir_make`, that NIF is refused before any file is written.
  `nif: false` writes the `.h` and the `.c` and does not build a NIF.
  The C bytes are the same either way.
  """
  def emit_c(path, opts \\ []) do
    nif? = Keyword.get(opts, :nif, true)
    prefix = Keyword.get(opts, :c_prefix, "")
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)

    with {:ok, book} <- checked_book(path, opts),
         {:ok, header, source, sigs} <-
           Emit.C.prepare(book, stem, path: path, c_prefix: prefix) do
      if nif?, do: Emit.Nif.ensure_make!(sigs), else: :ok
      # Claimed for every run, before `nat_export?` drops internal and non-Nat runs.
      names = Emit.elixir_names(book)
      sigs = Enum.map(sigs, &Map.put(&1, :elixir, Map.fetch!(names, &1.source)))
      h = Path.join(dir, stem <> ".h")
      c = Path.join(dir, stem <> ".c")
      File.write!(h, header)
      File.write!(c, source)
      extra = if nif?, do: Emit.Nif.build(dir, stem, sigs), else: []
      {:ok, [h, c | extra]}
    end
  end

  @doc """
  Write `<name>.rs` next to `path` for its run definitions.
  A session in the book is also a typed step, in `pub mod muro__sessions`,
  and each role of a choreography is a typed machine, in
  `pub mod muro__choreographies`.
  `rustc` translates that file. There is no verified compilation. After the proved fragment, tests and trust take over.

  `runtime: "crate::muro_rt"` writes a book that is `use crate::muro_rt::*;`
  in place of its own copy of the runtime (`Muro.Emit.Rust.runtime_source/0`).
  Books written that way share `muro__slice` and the other runtime types.
  `emit_runtime: true` also writes that module beside the book, named
  after the last segment of the path (`muro_rt.rs`). It needs `runtime:`.
  Absent, the file is self-contained. `fuel: N` is how far the checker
  reduces each definition before the book is emitted, as for
  `muro check --fuel`.
  """
  def emit_rust(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    runtime = Keyword.get(opts, :runtime)
    emit_runtime? = Keyword.get(opts, :emit_runtime, false)

    with :ok <- rust_runtime_opts(runtime, emit_runtime?),
         {:ok, book} <- checked_book(path, opts),
         {:ok, source} <- Emit.Rust.render(book, stem, runtime: runtime) do
      rs = Path.join(dir, stem <> ".rs")
      File.write!(rs, source)

      if emit_runtime? do
        rt = Path.join(dir, Emit.Rust.runtime_file(runtime))
        File.write!(rt, Emit.Rust.runtime_source())
        {:ok, [rs, rt]}
      else
        {:ok, [rs]}
      end
    end
  end

  defp rust_runtime_opts(nil, true),
    do: {:error, "--emit-runtime needs --runtime-module, the path the books use"}

  defp rust_runtime_opts(nil, _emit?), do: :ok

  defp rust_runtime_opts(path, _emit?) do
    if Emit.Rust.runtime_path?(path), do: :ok, else: {:error, Emit.Rust.runtime_path_msg(path)}
  end

  @doc """
  Write `<name>.rt` next to `path` for its run definitions, or a full
  Rattle crate at `out:` (`BUILD.bazel`, `src/lib.rt`, `specs/Lib.antt`,
  `proofs/Lib.antt`, `proofs/Invariants.antt`).

  By default, `<name>.rt` is homogeneous with `emit_rust/2`: closed runs,
  typed session steps in `pub mod muro__sessions`, and typed choreography
  role machines in `pub mod muro__choreographies`, adapted to Rattle's
  explicit `Drop` / linear-by-default ownership rules and overflow-free
  arithmetic and indexing helpers.

  `runtime: "crate::muro_rt"` writes `use crate::muro_rt::*;` in place of
  the embedded runtime, and `emit_runtime: true` also writes `muro_rt.rt`
  beside the module (or under `src/` when `out:` is set).

  `contracts: true` (`--contracts`) attaches `#[total]` and AnTT
  `requires { ... }` / `ensures { ... }` contracts from proved,
  axiom-free, hole-free evidence when preconditions are satisfiable and
  the body stays in range. When no run gains a contract, the bytes match
  the default output.
  """
  def emit_rattle(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    runtime = Keyword.get(opts, :runtime)
    emit_runtime? = Keyword.get(opts, :emit_runtime, false)
    contracts? = Keyword.get(opts, :contracts, false) == true
    out = Keyword.get(opts, :out)

    with :ok <- rattle_runtime_opts(runtime, emit_runtime?),
         {:ok, raw_book} <- Load.file(path, opts) do
      erased = raw_book |> Prelude.for_emit() |> Grade.erase_book()

      render_opts =
        [runtime: runtime] ++
          if(contracts?, do: [contracts: true, raw_book: raw_book], else: [])

      case out do
        out_dir when is_binary(out_dir) and out_dir != "" ->
          Emit.Rattle.Crate.write(
            raw_book,
            erased,
            path,
            out_dir,
            render_opts ++ [emit_runtime: emit_runtime?]
          )

        _ ->
          with {:ok, source} <- Emit.Rattle.render(erased, stem, render_opts) do
            rt_file = Path.join(dir, stem <> ".rt")
            File.write!(rt_file, source)

            if emit_runtime? do
              shared = Path.join(dir, Emit.Rattle.runtime_file(runtime))
              File.write!(shared, Emit.Rattle.runtime_source())
              {:ok, [rt_file, shared]}
            else
              {:ok, [rt_file]}
            end
          end
      end
    end
  end

  defp rattle_runtime_opts(nil, true),
    do: {:error, "--emit-runtime needs --runtime-module, the path the books use"}

  defp rattle_runtime_opts(nil, _emit?), do: :ok

  defp rattle_runtime_opts(path, _emit?) do
    if Emit.Rattle.runtime_path?(path),
      do: :ok,
      else: {:error, Emit.Rattle.runtime_path_msg(path)}
  end

  @doc """
  Write `<name>.go` next to `path`.

  The file is one package: each session, each choreography monitor,
  each keyed family, and each run function. `package:` is the package
  clause. Absent, the name comes from the book stem. The file imports
  only the standard library. `go test` runs it. There is no verified compilation. After the proved
  fragment, tests and trust take over.
  """
  def emit_go(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    package = Keyword.get(opts, :package)

    with :ok <- Emit.Go.check_package(package),
         {:ok, book} <- checked_book(path, opts),
         {:ok, source} <- Emit.Go.render(book, path, package: package) do
      file = Path.join(dir, stem <> ".go")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Emit the U32 and U8 fragment of `path`, and F32 element kernels, as WGSL.

  Without `out:`, returns `{:ok, text}`: each accepted kernel, a comment
  for each refused run, and the Rust session image. With `out: dir`,
  writes `dir/kernels/<name>.wgsl` and a wgpu crate at `dir`
  (`Cargo.toml` and `src/lib.rs`) and returns `{:ok, paths}`.
  A run outside the fragment is named in a comment and is not approximated.
  """
  def emit_wgsl(path, opts \\ []) do
    stem = Path.basename(path, ".muro")

    with {:ok, book} <- checked_book(path, opts) do
      case Keyword.get(opts, :out) do
        nil -> Emit.Wgsl.render(book, stem)
        dir when is_binary(dir) -> Emit.Wgsl.write(book, stem, dir)
      end
    end
  end

  @doc """
  Write `<name>.lean` next to `path`: one Lean 4 file that needs Lean 4
  core only. `data` types are `inductive`s, runs are total `def`s, a
  session or a choreography monitor is a total `step` returning `Except`,
  and a keyed family is a dispatcher. A closed `evidence` equation is a
  `theorem … := rfl` the Lean kernel checks. That check is the host
  kernel, not a proof that Muro emit is correct. `opts` may set `namespace:`;
  absent, it is the file stem in UpperCamel. A stream is refused.
  """
  def emit_lean(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)

    with :ok <- Emit.Lean.check_namespace(Keyword.get(opts, :namespace)),
         {:ok, book} <- checked_book(path, opts),
         {:ok, source} <-
           Emit.Lean.render(book, path, Keyword.take(opts, [:namespace, :fuel, :root])) do
      file = Path.join(dir, stem <> ".lean")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Write `<name>.hs` next to `path`: one Haskell module that needs only
  `base`. `data` types are strict algebraic types, runs are strict
  functions, `Nat` is `Numeric.Natural.Natural`, and a guarded stream
  is a lazy tail. A session in the supported fragment is a phantom
  channel indexed by a promoted protocol. The host drives two `IORef`
  queues. A choreography, a keyed family, a temporal formula, a
  conformance, a meeting, an F32 or machine run, and a session outside
  that fragment are refused.

  `linear: true` (`--haskell-linear`) emits a `%1` arrow for a binder
  this checker grades as linear. An affine binder and a graded binder
  stay ordinary arrows. The default does not enable `LinearTypes`.
  The muro checker remains the enforcement. This mode is an independent
  cross-check.
  """
  def emit_haskell(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    linear = Keyword.get(opts, :linear, false) == true
    render_opts = if linear, do: [linear: true], else: []

    with {:ok, book} <- haskell_book(path, opts, linear),
         {:ok, source} <- Emit.Haskell.render(book, path, render_opts) do
      file = Path.join(dir, stem <> ".hs")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Write `<name>.cob` next to `path`: one free-format GnuCOBOL file.
  Each run is a subprogram (`IS RECURSIVE` with `LOCAL-STORAGE` when
  recursive; `WORKING-STORAGE` for non-recursive and self-tail-recursive
  runs). `Nat` is a checked 64-bit binary word and machine words are
  native binary fields. A slice or a string is a length plus a fixed
  buffer of 4096 octets. A longer literal is refused at emit time. A
  concatenation past that stops the process with status 1. A session,
  a choreography, a keyed family, a temporal formula, a stream, a
  lambda, a fold, an F32 operator, polymorphic data, indexed data, or
  recursive data is refused.
  """
  def emit_cobol(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)

    with {:ok, book} <- checked_book(path, opts),
         {:ok, source} <- Emit.Cobol.render(book, path, []) do
      file = Path.join(dir, stem <> ".cob")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Write `<name>.v` next to `path`: one V module. Data, runs, and a
  session stepper are emitted. `Nat` is a checked `u64`. A slice shares
  its bytes. A run that builds bytes appends to a caller `mut []u8`.
  `opts` may set `module:`; absent, it is the file stem. `contracts: true`
  adds `requires` and `ensures` from proved evidence when the emitted
  body is a straight return that `v verify` checks. A bounded search
  keeps the requires lines only when a concrete assignment of the
  parameters makes every one true. When it finds none, that run is
  emitted without a contract. A `noti` of a `U8` is omitted: V promotes
  `~` of a `u8` or a `u16` to a signed int. A choreography,
  a keyed family, or a temporal formula is refused.
  """
  def emit_v(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    module = Keyword.get(opts, :module)

    with :ok <- Emit.V.check_module(module),
         {:ok, book} <- checked_book(path, opts),
         {:ok, render_opts} <- v_render_opts(path, opts, module),
         {:ok, source} <- Emit.V.render(book, path, render_opts) do
      file = Path.join(dir, stem <> ".v")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Write `<name>.bend` next to `path`: one Bend 2 file. Data types are
  `type` declarations and runs are total `def`s. `Nat` is Bend's `Nat`
  and `U32` is Bend's `U32`. A closed literal is `0n` through
  `4294967295n`. A literal above that, and `suc` of a literal that
  would pass it, is refused. A binder used twice on one path is marked
  `+` when its type is Data. A stream, a session, a choreography, a
  keyed family, a temporal formula, a conformance, a meeting, `U8`,
  `U64`, `I64`, `F32`, and bytes are refused.

  `bend --check-only` accepting the file is Bend's checker. It is not a
  proof that Muro emit is correct.
  """
  def emit_bend(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)

    with {:ok, book} <- bend_book(path, opts),
         {:ok, source} <- Emit.Bend.render(book, path) do
      file = Path.join(dir, stem <> ".bend")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Write `<name>.zig` next to `path` for its run definitions.
  A function takes `muro__allocator` first only if it allocates, directly or through a call; a function without it returns a plain type; a function with it returns an error union.
  `zig` translates that file. There is no verified compilation. After the proved fragment, tests and trust take over.
  """
  def emit_zig(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)

    with {:ok, book} <- checked_book(path, opts),
         {:ok, source} <- Emit.Zig.render(book, stem) do
      file = Path.join(dir, stem <> ".zig")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Write `<name>.mjs`, `<name>.d.ts`, and `<name>.d.mts` next to `path`.
  The two declaration files carry the same text. `.d.mts` is the file
  TypeScript attaches to an import of the `.mjs`. `.d.ts` is the file
  an extensionless import reads. Runs are functions.
  A session endpoint is a synchronous stepper. A `repr` emits
  `decode_<type>` and `encode_<type>` beside the runs. An exported run
  also emits `<name>__js` when its arguments and result are host values.
  That function takes and returns JavaScript values and calls `<name>`.
  `node` runs the module.
  There is no verified compilation. After the proved fragment, tests and trust take over.
  """
  def emit_js(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    render_opts = [path: path] ++ Keyword.take(opts, [:book, :root])

    with {:ok, book} <- checked_book(path, opts),
         {:ok, source, types} <- Emit.JS.render(book, stem, render_opts) do
      mjs = Path.join(dir, stem <> ".mjs")
      dts = Path.join(dir, stem <> ".d.ts")
      dmts = Path.join(dir, stem <> ".d.mts")
      File.write!(mjs, source)
      File.write!(dts, types)
      File.write!(dmts, types)
      {:ok, [mjs, dts, dmts]}
    end
  end

  @doc """
  Write `<module>.py` and `<module>.pyi` next to `path`.

  The file name is the stem folded the way pytest imports it
  (`word-kind.muro` is `word_kind.py`). A hard keyword, or a folded
  name that is a standard-library module, is `<name>_muro`
  (`string.muro` is `string_muro.py`, `class.muro` is `class_muro.py`).
  Each run is a function. Values
  match the pytest literals. A `repr` writes `decode_<type>` and
  `encode_<type>`. The `.pyi` names the same functions. A dataclass
  there records field order. The running value stays a tuple. The
  module imports only the standard library.
  There is no verified compilation. After the proved fragment, tests and trust take over.
  """
  def emit_python(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)

    with {:ok, book} <- checked_book(path, opts),
         {:ok, source, stub} <- Emit.Python.render(book, stem) do
      file = Path.join(dir, Emit.Pytest.python_module(path) <> ".py")
      pyi = Path.rootname(file) <> ".pyi"
      File.write!(file, source)
      File.write!(pyi, stub)
      {:ok, [file, pyi]}
    end
  end

  @doc """
  Write `<name>.s` next to `path` for a closed Nat run or a zero-heap protocol run.

  `skip_unsupported: true` omits each run outside that fragment.
  `explain: true` lists every run outside that fragment. The refusal
  names the first such run without the flag.
  `prefix:` is prepended to every symbol that file defines.
  The assembler translates that file. There is no verified compilation. After the proved fragment, tests and trust take over.
  """
  def emit_asm(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    render_opts = Keyword.take(opts, [:skip_unsupported, :prefix, :lowering, :explain])

    with {:ok, book} <- checked_book(path, opts),
         {:ok, source} <- Emit.Asm.render(book, stem, render_opts) do
      s = Path.join(dir, stem <> ".s")
      File.write!(s, source)
      {:ok, [s]}
    end
  end

  @doc """
  Write `<name>.v` next to `path`: one combinational Verilog-2001 module per
  exported `run` in the closed combinational Verilog fragment.

  Supported port and value types are `WBool`, `U8`, `U32`, `U64`, `I64`,
  all-nullary `data`, `Opt` of any fragment type, pairs, non-recursive
  single-constructor records and `unboxed data`, and statically sized
  inductive vectors folded by unrolled structural recursion. `divi` and
  `remi` of two closed word literals of the same kind fold to an `Opt`
  constant. Every other division or remainder is refused by name, as is
  everything else (`verilog:scope: run <name>: <reason>`), and nothing is
  written.
  `explain: true` lists every refused exported run in book order.

  The Verilog backend is trusted generated code, covered by emit tests.
  There is no verified compilation.
  """
  def emit_verilog(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    render_opts = Keyword.take(opts, [:explain]) |> Keyword.put(:entry, path)

    with {:ok, book} <- checked_book(path, opts),
         {:ok, source} <- Emit.Verilog.render(book, stem, render_opts) do
      file = Path.join(dir, stem <> ".v")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  The hold graph of each family in `path`, as JSON.

  The text is the object `Muro.Emit.FamilyOutline.json/1` describes,
  and it ends with one newline. Nothing is written next to the book.
  A book that does not check returns `{:error, message}`. Each formula
  is written with the verdict and counts that check printed, so the
  family graph is not searched a second time.

  `judge: false` judges no formula over a family. The book is checked
  without searching any family graph: a formula over a family is walked
  and not decided, and a `for every key` step's obligation is not
  searched. Every `temporals` entry is `"not judged"` with null counts.
  The rest of the check, and the rest of the text, are unchanged. Run
  `muro check` for the verdicts.
  """
  def emit_family_json(path, opts \\ []) do
    {judge, opts} = judge_opt(opts)

    with {:ok, book} <- checked_book(path, opts ++ judge) do
      if judge == [] do
        Emit.FamilyOutline.json(book, verdicts: Muro.Check.family_verdicts())
      else
        Emit.FamilyOutline.json(book, judge: false)
      end
    end
  end

  @doc """
  The hold graph of each family in `path`, as Mermaid.

  The text is the diagrams `Muro.Emit.FamilyOutline.mermaid/1`
  describes, and it ends with one newline. Nothing is written next
  to the book. A book that does not check returns `{:error, message}`.
  `judge: false` checks the book without searching any family graph,
  as `emit_family_json/2` does. The diagrams carry no verdict, so the
  text is the same.
  """
  def emit_mermaid(path, opts \\ []) do
    {judge, opts} = judge_opt(opts)

    with {:ok, book} <- checked_book(path, opts ++ judge) do
      Emit.FamilyOutline.mermaid(book)
    end
  end

  # `judge: false` reaches `Muro.Check.check_sig/2` through the load.
  # Any other value is the default, which judges every formula.
  defp judge_opt(opts) do
    case Keyword.pop(opts, :judge, true) do
      {false, rest} -> {[judge: false], rest}
      {_, rest} -> {[], rest}
    end
  end

  @doc """
  Write `<stem>.core` next to `path` for its `run` definitions, emitted
  directly from `Muro.IR` (`closures: false`) for OTP `:from_core`.

  With `validate: true`, also builds and verifies `<stem>.core.cert.muro`
  by proof by reflection against `core-erlang/kernel.muro` and
  `core-erlang/validate.muro` before writing any file. A validation
  failure on an in-scope definition is an emitter bug: it returns
  `{:error, message}` and writes neither `<stem>.core` nor
  `<stem>.core.cert.muro`. The `.core` bytes are identical with and
  without `validate: true`.
  """
  def emit_core(path, opts \\ []) when is_binary(path) and is_list(opts) do
    case emit_core_report(path, opts) do
      {:ok, paths, _coverage} -> {:ok, paths}
      {:error, message} -> {:error, message}
    end
  end

  @doc """
  Same as `emit_core/2`, returning `{:ok, paths, coverage}` where
  `coverage` lists each `run` definition in book order with its three-state
  coverage status (`:validated`, `:validated_conditional`, or `:tested_only`).
  """
  def emit_core_report(path, opts \\ []) when is_binary(path) and is_list(opts) do
    validate? = Keyword.get(opts, :validate, false)
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    core_path = Path.join(dir, stem <> ".core")
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
    root = Keyword.get(opts, :root)
    load_opts = [fuel: fuel] ++ if(is_binary(root), do: [root: root], else: [])

    with {:ok, raw_book} <- Load.file(path, load_opts),
         {:ok, rendered} <- Emit.Core.render(raw_book, stem, opts) do
      if validate? do
        cert_opts = [fuel: fuel, root: root, raw_book: raw_book]

        case Emit.Core.Cert.build_and_verify(path, core_path, rendered.source, cert_opts) do
          {:ok, cert_source, coverage} ->
            cert_path = core_path <> ".cert.muro"
            File.write!(core_path, rendered.source)
            File.write!(cert_path, cert_source)
            {:ok, [core_path, cert_path], coverage}

          {:error, message} ->
            {:error, message}
        end
      else
        File.write!(core_path, rendered.source)
        {:ok, [core_path], rendered.analysis.coverage}
      end
    end
  end

  @doc """
  Verify an on-disk Core Erlang sidecar certificate `<cert_path>` against
  `<book_path>` and `<core_path>`.

  Checks SHA-256 provenance headers, re-elaborates `<book_path>` to
  `Muro.IR`, re-parses `<core_path>` to `CMod`, checks exact structural
  agreement with the quoted certificate terms and theorem statements,
  forbids axioms and holes, and type-checks `<cert_path>` with `Muro.Check`.
  """
  def verify_certificate(book_path, core_path, cert_path, opts \\ [])
      when is_binary(book_path) and is_binary(core_path) and is_binary(cert_path) do
    Emit.Core.Cert.verify(book_path, core_path, cert_path, opts)
  end

  @doc """
  Write `<stem>_otp.ex` next to `path`. Each conforming process is a
  GenServer that talks to one peer pid. A `read` is that same
  process. The place stays on the reading. The BEAM runs that
  server. The server is trusted generated code, covered by emit tests. There is no verified compilation.
  """
  def emit_otp(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)

    with {:ok, book} <- checked_book(path, opts),
         {:ok, source} <- Emit.Otp.render(book, stem) do
      file = Path.join(dir, stem <> "_otp.ex")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Write `<stem>_node.ex` next to `path`. Each `cross` is one
  `GenServer.call({name, node}, {:muro_read, scheme}, timeout)`.
  A `move cross` names the scheme. A `read cross` uses the scheme
  the endpoint names. `name` is that scheme, registered on `node`.
  The monitor of that name is installed first. A `stay` emits no
  call. The payload stays on the session. The BEAM runs the call.
  The call is trusted generated code, covered by emit tests. There is no verified compilation.
  """
  def emit_node(path, node, opts \\ []) when is_atom(node) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)

    with {:ok, book} <- checked_book(path, opts),
         {:ok, source} <- Emit.Node.render(book, stem, node) do
      file = Path.join(dir, stem <> "_node.ex")
      File.write!(file, source)
      {:ok, [file]}
    end
  end

  @doc """
  Write `<stem>.mbi` next to `path` only when exactly one exported
  run erases: a function, an application, zero, successor, or a match
  on Nat, with the binder's grade kept. A Π erases as `gpi` when it is
  the term. A run the entry calls is a closed definition in the image.
  Data, a pair, a word, or a stream is refused. A name that is not a
  run, and two definitions that call each other, are refused. An
  unknown grade is refused. muro-beam loads the image and checks it
  again. The file is not Erlang BEAM bytecode. Writing the file is
  not that check.

  `run internal` is not exported. Spec, evidence, data, and sessions
  are omitted. The file is written only when exactly one exported run
  erases. Any refusal leaves an image already at that path byte for
  byte: nothing is written, truncated, or deleted. Zero exported runs
  is `mbi:entry`. More than one exported run is an error, including
  when one body erases, and the error names the other runs. When every
  exported run fails, the message is those reasons. A book that does
  not check writes nothing and leaves a previous image byte for byte.
  On success the bytes are written to a temporary file in the same
  directory and renamed over the image, so the path holds the previous
  file or the whole image. `opts` is `fuel:` and `root:`, as in
  `check_file/2`. A manifest entry may use `kind: :mbi`, or a
  top-level `backend` of `mbi`. That entry names a `.mbi` target and
  may omit the module. The image is written without a gen header.
  """
  def emit_mbi(path, opts \\ []) do
    stem = Path.basename(path, ".muro")
    dir = Path.dirname(path)
    file = Path.join(dir, stem <> ".mbi")

    with {:ok, book} <- Load.file(path, opts) do
      case Emit.Mbi.render(Prelude.for_emit(book), opts) do
        {:ok, image, ""} ->
          write_image(file, image)
          {:ok, [file]}

        # One body erased and another exported run remains. The image
        # is not written, so a previous file stays byte for byte.
        {:ok, _image, refused} ->
          {:error, refused}

        # No exported run (`mbi:entry`), a body that does not erase, or
        # any other refusal. A previous file stays byte for byte.
        {:error, message} ->
          {:error, message}
      end
    end
  end

  # Same directory as `file`, so the rename is atomic on that filesystem.
  # A refusal never calls this. `File.rm/1` drops a temporary left behind
  # when the write or the rename raises, and does nothing after a rename.
  defp write_image(file, image) do
    tmp =
      file <> "." <> Integer.to_string(System.unique_integer([:positive])) <> ".tmp"

    try do
      File.write!(tmp, image)
      File.rename!(tmp, file)
    after
      File.rm(tmp)
    end
  end

  defp checked_book(path, opts) do
    with {:ok, book} <- Load.file(path, opts) do
      {:ok, book |> Prelude.for_emit() |> Grade.erase_book()}
    end
  end

  # The default call stays `[module: module]`, including `module: nil`.
  # Contracts are collected from the named book, before grades are erased.
  defp v_render_opts(path, opts, module) do
    base = [module: module]

    if Keyword.get(opts, :contracts) == true do
      case Load.file(path, opts) do
        {:ok, raw} -> {:ok, Keyword.put(base, :contracts, Emit.V.Contracts.collect(raw))}
        {:error, _} = err -> err
      end
    else
      {:ok, base}
    end
  end

  # Default emission erases grades before `render/3`, which erases again.
  # Linear mode keeps the grades: `render/3` calls `for_emit` a second
  # time and turns an exact 1 into `:linear`. Affine and graded binders
  # stay `:affine`.
  defp haskell_book(path, opts, true) do
    with {:ok, book} <- Load.file(path, opts) do
      {:ok, Prelude.for_emit(book)}
    end
  end

  defp haskell_book(path, opts, false), do: checked_book(path, opts)

  # Grades stay on the book. `render/2` calls `for_emit` again, which
  # is idempotent, and reads `:reuse` against `:linear` and `:affine`.
  defp bend_book(path, opts) do
    with {:ok, book} <- Load.file(path, opts) do
      {:ok, Prelude.for_emit(book)}
    end
  end
end
