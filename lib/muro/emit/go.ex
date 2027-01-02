defmodule Muro.Emit.Go do
  @moduledoc """
  Go image of a book.

  Sessions, choreography monitors, and keyed families come from
  `Muro.Emit.Fsm`. Run functions, streams, and data types are
  `Muro.Emit.Go.Pure`: the closure image of `Muro.IR`, a sealed
  interface per data type, `MuroStream` for a stream, and `math/big`
  for `Nat`. A book of data and nothing else is that file. A jump to
  another session or a dual is lowered when a jump to this session
  alone is refused. A case on one run argument calls that run.
  """

  alias Muro.Emit.Fsm
  alias Muro.Emit.Go.Choreo
  alias Muro.Emit.Go.Family
  alias Muro.Emit.Go.Match
  alias Muro.Emit.Go.Pure
  alias Muro.Emit.Go.Session
  alias Muro.Emit.Name

  @keywords ~w(break default func interface select case defer go map struct chan else goto package switch const fallthrough if range type continue for import return var)
  @predeclared ~w(any bool byte comparable complex64 complex128 error false float32 float64 int int8 int16 int32 int64 rune string true uint uint8 uint16 uint32 uint64 uintptr iota nil append cap clear close complex copy delete imag len make max min new panic print println real recover)
  @reserved ~w(IllegalTransitionError ErrIllegalTransition ArgumentError ErrArgument FamilyError ErrFamily ErrDuplicate ErrDeparted ErrUnknown ErrHeld ErrOpened ErrResolved ErrWithdrawn ErrHeldBy ErrLive ErrKind ErrBadState ErrIndex ErrUnmarked ErrUnfinished Value Event Send Recv Phase PhaseOpen PhaseHeld PhaseResolved Outcome OutcomeResolve OutcomeRerun Released Row Unit Nat Bit0 Bit1 Con Pair Record Vec Pick0 Pick1 String Error)
  # Package-level helpers the preludes define that are not in `@reserved`.
  @helpers ~w(muroIllegal muroEvent muroClone muroNat muroDown muroSortRecord muroWire valKind valUnit valNat valBit0 valBit1 valCon valPair valRecord valVec valPick0 valPick1)

  @doc false
  def render(book, path, opts \\ []) when is_list(book) and is_binary(path) and is_list(opts) do
    case Muro.Emit.BufRefuse.prepare(book, :go) do
      {:error, msg} ->
        {:error, msg}

      :ok ->
        render_f32(book, path, opts)
    end
  end

  defp render_f32(book, path, opts) do
    gfold2_plans = Muro.Emit.Gfold2.plans(book)

    case Muro.Emit.F32Refuse.prepare(book, :go) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, notes} ->
        case render_book(book, path, opts, gfold2_plans) do
          {:ok, src} -> {:ok, Muro.Emit.F32Refuse.banner(:go, notes) <> src}
          other -> other
        end
    end
  end

  defp render_book(book, path, opts, gfold2_plans)
       when is_list(book) and is_binary(path) and is_list(opts) do
    package = Keyword.get(opts, :package)

    with :ok <- check_package(package) do
      case Fsm.prepare(book, path, Keyword.take(opts, [:root, :fuel])) do
        {:ok, plan} ->
          build(book, path, plan, package, gfold2_plans)

        {:error, msg} ->
          if no_session?(msg) and has_run?(book) do
            build_runs(book, path, package, gfold2_plans)
          else
            {:error, msg}
          end
      end
    end
  end

  @doc false
  def initial_used(engine?) when is_boolean(engine?), do: seed(engine?)

  defp no_session?(msg) when is_binary(msg), do: String.ends_with?(msg, "has no session to emit")
  defp no_session?(_), do: false

  # A data declaration is enough: the file is the sealed types and their
  # constructors. A book with neither data nor a run nor a repr stays
  # `<file> has no session to emit`.
  defp has_run?(book) do
    Enum.any?(book, fn item ->
      Map.get(item, :mode) == :run or Map.get(item, :kind) == :repr or
        Muro.Emit.QuotientRaw.user_data?(item)
    end)
  end

  @doc false
  def camel(source) when is_binary(source) do
    parts =
      source
      |> String.split(~r/[^0-9A-Za-z]+/, trim: true)
      |> Enum.map(fn part ->
        {first, rest} = String.split_at(part, 1)
        String.upcase(first) <> rest
      end)

    base = if parts == [], do: "X", else: Enum.join(parts)
    if base =~ ~r/^[0-9]/, do: "X" <> base, else: base
  end

  @doc false
  def package_of(stem) when is_binary(stem) do
    base =
      stem
      |> String.downcase()
      |> String.replace(~r/[^a-z0-9_]/, "_")
      |> String.replace(~r/_+/, "_")
      |> String.trim("_")

    base = if base == "" or base =~ ~r/^[0-9]/, do: "p_" <> base, else: base
    if reserved_ident?(base), do: base <> "_k", else: base
  end

  @doc false
  def surface_idents, do: @keywords ++ @predeclared

  @doc false
  def check_package(nil), do: :ok

  def check_package(name) when is_binary(name) do
    if name =~ ~r/^[a-z][a-z0-9_]*$/ and not reserved_ident?(name) do
      :ok
    else
      {:error, "go: package name"}
    end
  end

  def check_package(_), do: {:error, "go: package name"}

  defp build(book, path, plan, package, gfold2_plans) do
    package = package || package_of(Path.basename(path, ".muro"))
    marked = Enum.any?(book, &Muro.Fail.marked?/1)
    decls = book |> Muro.Emit.QuotientRaw.prune(funs: []) |> Muro.Session.payload_decls()
    reprs = for %{kind: :repr, name: name} <- book, do: name

    ctx = %{
      decls: decls,
      reprs: reprs,
      match: Match.empty(),
      marked: marked,
      fails: if(marked, do: Fsm.failure_table(book, plan), else: %{})
    }

    with {:ok, sessions, ctx} <- compile_sessions(plan, ctx),
         {:ok, families} <- compile_families(plan, book),
         {:ok, globals, ctx} <- compile_globals(plan, ctx),
         {:ok, cfams} <- compile_cfams(plan, globals) do
      preambles = Map.new(plan.cfams, &{&1.plan, &1.preamble})

      {sessions, families, globals, cfams, ctx, used} =
        claim_file(sessions, families, globals, cfams, ctx, preambles)

      case maybe_wires(book, sessions, used, gfold2_plans) do
        {:error, msg} ->
          {:error, msg}

        {:ok, runs, wire_src, wire_needs} ->
          assemble(
            book,
            package,
            sessions,
            families,
            globals,
            cfams,
            ctx,
            used,
            preambles,
            runs,
            wire_src,
            wire_needs,
            gfold2_plans
          )
      end
    end
  end

  defp assemble(
         book,
         package,
         sessions,
         families,
         globals,
         cfams,
         ctx,
         used,
         preambles,
         runs,
         wire_src,
         wire_needs,
         gfold2_plans
       ) do
    {session_src, needs} = render_sessions(sessions, used, runs)
    {global_src, gneeds} = render_globals(globals, preambles)
    {family_src, fneeds} = render_families(families)
    {cfam_src, cneeds} = render_cfams(cfams)

    match_src = Match.source(ctx.match)

    needs =
      needs
      |> MapSet.union(gneeds)
      |> MapSet.union(fneeds)
      |> MapSet.union(cneeds)
      |> MapSet.union(wire_needs)
      |> maybe(:argument, Enum.any?(sessions, fn {image, _} -> image.params != [] end))
      |> maybe(:event, sessions != [])
      |> maybe(:value, sessions != [] or globals != [] or cfams != [])
      |> maybe(:illegal, sessions != [] or globals != [] or cfams != [])
      |> maybe(:sort, families != [] or cfams != [])
      |> maybe(:nat, String.contains?(match_src, "muroNat("))

    case Pure.compile(book, used, gfold2_plans) do
      {:error, msg} ->
        {:error, msg}

      pure ->
        {needs, kind, extra} =
          case pure do
            :skip ->
              {needs, :session, ""}

            {:ok, src, pneeds} ->
              needs =
                needs
                |> maybe(:big, :big in pneeds)
                |> maybe(:utf8, :utf8 in pneeds)
                |> MapSet.union(MapSet.filter(pneeds, &match?({:pkg, _}, &1)))

              {needs, :mixed, src}
          end

        body =
          [
            prelude(needs),
            match_src,
            session_src,
            global_src,
            if(families == [], do: "", else: Family.engine()),
            family_src,
            cfam_src,
            wire_src,
            extra
          ]
          |> Enum.reject(&(&1 == ""))
          |> Enum.join("\n")

        {:ok, tighten(header(package, kind) <> "\n" <> imports(needs) <> "\n" <> body)}
    end
  end

  defp build_runs(book, path, package, gfold2_plans) do
    package = package || package_of(Path.basename(path, ".muro"))

    case Pure.compile(book, initial_used(false), gfold2_plans) do
      {:ok, src, needs} ->
        {:ok, tighten(pure_header(package) <> "\n" <> pure_imports(needs) <> "\n" <> src)}

      :skip ->
        {:error, "#{path} has no session to emit"}

      {:error, msg} ->
        {:error, msg}
    end
  end

  defp compile_sessions(plan, ctx) do
    world = session_world(plan)

    pairs =
      Enum.map(plan.sessions, fn sess ->
        {sess, Map.fetch!(plan.opened, sess.name)}
      end)

    Enum.reduce_while(pairs, {:ok, [], ctx}, fn {sess, entry}, {:ok, acc, ctx} ->
      case Session.compile(sess, entry, ctx, world) do
        {:error, msg} ->
          {:halt, {:error, msg}}

        {:ok, image} ->
          {:cont, {:ok, acc ++ [image], %{ctx | match: image.match}}}
      end
    end)
  end

  defp compile_families(plan, book) do
    Enum.reduce_while(plan.families, {:ok, []}, fn family, {:ok, acc} ->
      case Family.compile(family, book) do
        {:error, msg} ->
          {:halt, {:error, msg}}

        {:ok, image} ->
          {:cont, {:ok, acc ++ [image]}}
      end
    end)
  end

  defp compile_globals(plan, ctx) do
    Enum.reduce_while(plan.globals, {:ok, [], ctx}, fn global, {:ok, acc, ctx} ->
      case Choreo.compile(global, ctx.match, ctx.decls, ctx.reprs) do
        {:error, msg} ->
          {:halt, {:error, msg}}

        {:ok, image, match} ->
          {:cont, {:ok, acc ++ [image], %{ctx | match: match}}}
      end
    end)
  end

  defp compile_cfams(plan, globals) do
    by_name = Map.new(globals, &{&1.name, &1})

    Enum.reduce_while(plan.cfams, {:ok, []}, fn cfam, {:ok, acc} ->
      case Map.fetch(by_name, cfam.plan) do
        :error ->
          {:halt, {:error, "go: unsupported protocol"}}

        {:ok, image} ->
          row = %{name: cfam.name, plan: cfam.plan, start: image.start}
          {:cont, {:ok, acc ++ [row]}}
      end
    end)
  end

  # `used` is every package-level name, claimed in one pass before render.
  # Sessions, then families, then monitors, then families of a choreography,
  # then match functions. Parameters are claimed later, against that set
  # and against earlier parameters. Keywords and predeclared identifiers
  # are in the set, so `string` and `nil` become `string_2` and `nil_2`.
  # The family engine's names are in the set only when a keyed family is.
  defp claim_file(sessions, families, globals, cfams, ctx, preambles) do
    used = seed(families != [])

    {sessions, used} =
      Enum.map_reduce(sessions, used, fn image, used ->
        {names, used} = Session.package_names(image, camel(image.name), used)
        {{image, names}, used}
      end)

    {families, used} =
      Enum.map_reduce(families, used, fn image, used ->
        {names, used} = Family.package_names(image, camel(image.name), used)
        {{image, names}, used}
      end)

    {globals, used} =
      Enum.map_reduce(globals, used, fn image, used ->
        pre = Map.get(preambles, image.name)
        {names, used} = Choreo.package_names(image, camel(image.name), pre != nil, used)
        {{image, names}, used}
      end)

    monitors = Map.new(globals, fn {image, names} -> {image.name, names} end)

    {cfams, used} =
      Enum.map_reduce(cfams, used, fn row, used ->
        {names, used} = Choreo.family_names(row, camel(row.name), used)
        monitor = Map.fetch!(monitors, row.plan)
        {Map.merge(row, %{names: names, monitor_names: monitor}), used}
      end)

    {used, renames} = claim_match(ctx.match, used)
    ctx = %{ctx | match: Match.rename(ctx.match, renames)}
    sessions = Enum.map(sessions, &rename_session(&1, renames))
    globals = Enum.map(globals, &rename_choreo(&1, renames))
    {sessions, families, globals, cfams, ctx, used}
  end

  defp seed(false) do
    MapSet.new(@keywords ++ @predeclared ++ @reserved ++ @helpers)
  end

  defp seed(true), do: MapSet.union(seed(false), Family.engine_idents())

  defp claim_match(match, used) do
    Enum.reduce(match.order, {used, %{}}, fn key, {used, renames} ->
      {name, _src} = match.fns[key]
      {chosen, used} = Name.claim(name, used)
      renames = if chosen == name, do: renames, else: Map.put(renames, name, chosen)
      {used, renames}
    end)
  end

  defp rename_session({image, names}, renames) when map_size(renames) == 0, do: {image, names}

  defp rename_session({image, names}, renames) do
    states = Enum.map(image.states, &rename_state(&1, renames))
    {%{image | states: states}, names}
  end

  defp rename_state(st, renames) do
    st
    |> Map.update!(:match, &rename_match(&1, renames))
    |> Map.update!(:fail, &rename_fail(&1, renames))
  end

  defp rename_match({name, rest}, renames) when is_binary(name) do
    {Map.get(renames, name, name), rest}
  end

  defp rename_match(other, _renames), do: other

  defp rename_fail(%{match: match} = fail, renames) when is_map(fail) do
    %{fail | match: rename_match(match, renames)}
  end

  defp rename_fail(fail, _renames), do: fail

  defp rename_choreo({image, names}, renames) when map_size(renames) == 0, do: {image, names}

  defp rename_choreo({image, names}, renames) do
    nodes =
      Enum.map(image.nodes, fn node ->
        if is_binary(node.match) do
          %{node | match: Map.get(renames, node.match, node.match)}
        else
          node
        end
      end)

    {%{image | nodes: nodes}, names}
  end

  defp render_sessions(sessions, taken, runs) do
    Enum.reduce(sessions, {"", MapSet.new(), taken}, fn {image, names}, {src, needs, taken} ->
      {piece, more, _match, taken} = Session.render(image, names, taken, runs)
      {src <> piece <> "\n", MapSet.union(needs, more), taken}
    end)
    |> then(fn {src, needs, _taken} -> {src, needs} end)
  end

  # Templates and duals for the jump fallback. The checked image is
  # preferred. The unchecked image still names every session and dual
  # when the check refuses a protocol this backend lowers itself.
  defp session_world(plan) do
    image =
      case Muro.IR.Session.lower(plan.book, plan.path) do
        {:ok, ir} ->
          ir

        _ ->
          case Fsm.image(plan.book, plan.path) do
            {:ok, image} -> image
            _ -> nil
          end
      end

    case image do
      %{sessions: sessions, duals: duals} ->
        %{
          templates: Map.new(sessions, &{&1.name, {&1.params, &1.proto}}),
          duals: duals
        }

      _ ->
        nil
    end
  end

  defp maybe_wires(book, sessions, used, gfold2_plans) do
    images = Enum.map(sessions, fn {image, _} -> image end)

    if Enum.any?(images, &image_run_case?/1) do
      case Pure.bind(book, used, gfold2_plans) do
        {:ok, env} ->
          build_wires(env, images)

        :skip ->
          {:error, "go: run case"}

        {:error, msg} ->
          {:error, msg}
      end
    else
      {:ok, nil, "", MapSet.new()}
    end
  end

  defp build_wires(env, images) do
    fnames = images |> Enum.flat_map(&image_runs/1) |> Enum.uniq()

    Enum.reduce_while(fnames, {:ok, %{}, []}, fn fname, {:ok, funs, lays} ->
      case Pure.run_call(env, fname) do
        {:ok, spec} ->
          {:cont, {:ok, Map.put(funs, fname, spec), lays ++ [spec.lay]}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:error, _} = err ->
        err

      {:ok, funs, lays} ->
        case Pure.wires(env, lays) do
          {:ok, src, conv, needs} ->
            funs =
              Map.new(funs, fn {fname, spec} ->
                {fname, Map.put(spec, :conv, Map.fetch!(conv, spec.lay))}
              end)

            {:ok, %{funs: funs}, src, needs}

          {:error, _} = err ->
            err
        end
    end
  end

  defp image_run_case?(image) do
    Enum.any?(image.states, fn st ->
      dest_run?(st.dest) or dest_run?(st.left) or dest_run?(st.right)
    end)
  end

  defp image_runs(image) do
    Enum.flat_map(image.states, fn st ->
      runs_of(st.dest) ++ runs_of(st.left) ++ runs_of(st.right)
    end)
  end

  defp dest_run?(dest), do: runs_of(dest) != []

  defp runs_of({:case, {:run, fname, _}, arms, _}) when is_binary(fname) do
    [fname | Enum.flat_map(arms, fn {_, dest} -> runs_of(dest) end)]
  end

  defp runs_of({:case, _, arms, _}), do: Enum.flat_map(arms, fn {_, dest} -> runs_of(dest) end)
  defp runs_of(_), do: []

  defp render_globals(globals, preambles) do
    Enum.reduce(globals, {"", MapSet.new()}, fn {image, names}, {src, needs} ->
      {piece, more} = Choreo.render_monitor(image, names, Map.get(preambles, image.name))
      {src <> piece <> "\n", MapSet.union(needs, more)}
    end)
  end

  defp render_families(families) do
    Enum.reduce(families, {"", MapSet.new()}, fn {image, names}, {src, needs} ->
      {piece, more} = Family.render(image, names)
      {src <> piece <> "\n", MapSet.union(needs, more)}
    end)
  end

  defp render_cfams(cfams) do
    Enum.reduce(cfams, {"", MapSet.new()}, fn row, {src, needs} ->
      {piece, more} = Choreo.render_family(row, row.names, row.monitor_names)
      {src <> piece <> "\n", MapSet.union(needs, more)}
    end)
  end

  defp maybe(needs, _flag, false), do: needs
  defp maybe(needs, flag, true), do: MapSet.put(needs, flag)

  defp header(package, :session) do
    version = Application.spec(:muro, :vsn) |> to_string()

    """
    // Code generated by muro #{version}. DO NOT EDIT.

    // Package #{package} is a session, choreography, and keyed-family image.
    // Callers own each value. One session, monitor, or dispatcher is not
    // safe for concurrent use: synchronize, or give each goroutine its own value.
    package #{package}
    """
  end

  defp header(package, :mixed) do
    version = Application.spec(:muro, :vsn) |> to_string()

    """
    // Code generated by muro #{version}. DO NOT EDIT.

    // Package #{package} is a session, choreography, keyed-family, and run image.
    // Callers own each value. One session, monitor, or dispatcher is not
    // safe for concurrent use: synchronize, or give each goroutine its own value.
    // A run returns the value and an error. A nil data value is an error.
    package #{package}
    """
  end

  defp pure_header(package) do
    version = Application.spec(:muro, :vsn) |> to_string()

    """
    // Code generated by muro #{version}. DO NOT EDIT.

    // Package #{package} is a run and data image.
    // A run returns the value and an error. A nil data value is an error.
    // Callers own each value. The functions do not panic on a bad value.
    package #{package}
    """
  end

  defp imports(needs) do
    mods =
      ["\"errors\"", "\"fmt\""]
      |> then(fn mods -> if(:sort in needs, do: mods ++ ["\"sort\""], else: mods) end)
      |> then(fn mods -> if(:big in needs, do: mods ++ ["\"math/big\""], else: mods) end)
      |> then(fn mods -> if(:utf8 in needs, do: mods ++ ["\"unicode/utf8\""], else: mods) end)
      |> Kernel.++(pkg_mods(needs))
      |> Enum.uniq()
      |> Enum.sort()

    import_block(mods)
  end

  defp pure_imports(needs) do
    mods =
      ["\"errors\""]
      |> then(fn mods -> if(:big in needs, do: mods ++ ["\"math/big\""], else: mods) end)
      |> then(fn mods -> if(:utf8 in needs, do: mods ++ ["\"unicode/utf8\""], else: mods) end)
      |> Kernel.++(pkg_mods(needs))
      |> Enum.uniq()
      |> Enum.sort()

    case mods do
      [one] -> "import " <> one <> "\n"
      _ -> import_block(mods)
    end
  end

  defp pkg_mods(needs), do: for({:pkg, p} <- needs, do: "\"" <> p <> "\"")

  defp import_block(mods) do
    lines = Enum.map_join(mods, "\n", &("\t" <> &1))
    "import (\n" <> lines <> "\n)\n"
  end

  defp prelude(needs) do
    [
      if(:illegal in needs, do: illegal_prelude(), else: ""),
      if(:argument in needs, do: argument_prelude(), else: ""),
      if(:value in needs, do: value_prelude(), else: ""),
      if(:event in needs, do: event_prelude(), else: ""),
      if(:clone in needs, do: clone_prelude(), else: ""),
      if(:nat in needs, do: nat_prelude(), else: ""),
      if(:down in needs, do: down_prelude(), else: ""),
      if(:wire in needs, do: wire_prelude(), else: "")
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
  end

  defp illegal_prelude do
    """
    // ErrIllegalTransition is the sentinel for a refused step.
    var ErrIllegalTransition = errors.New("muro: illegal transition")

    // IllegalTransitionError is a refused step. Unwrap returns ErrIllegalTransition.
    type IllegalTransitionError struct {
    \tMachine  string
    \tState    string
    \tExpected string
    \tEvent    string
    }

    // Error describes the refused step.
    func (e *IllegalTransitionError) Error() string {
    \tif e == nil {
    \t\treturn "muro: illegal transition"
    \t}
    \treturn fmt.Sprintf("muro: illegal transition in %s at %s expected %s got %s", e.Machine, e.State, e.Expected, e.Event)
    }

    // Unwrap returns ErrIllegalTransition.
    func (e *IllegalTransitionError) Unwrap() error {
    \tif e == nil {
    \t\treturn nil
    \t}
    \treturn ErrIllegalTransition
    }

    func muroIllegal(machine, state, expected, event string) error {
    \treturn &IllegalTransitionError{Machine: machine, State: state, Expected: expected, Event: event}
    }
    """
  end

  defp argument_prelude do
    """
    // ErrArgument is the sentinel for a constructor argument that is not a nat.
    var ErrArgument = errors.New("muro: argument")

    // ArgumentError is a refused constructor argument. Unwrap returns ErrArgument.
    type ArgumentError struct {
    \tMessage string
    }

    // Error returns the message.
    func (e *ArgumentError) Error() string {
    \tif e == nil || e.Message == "" {
    \t\treturn "muro: argument"
    \t}
    \treturn e.Message
    }

    // Unwrap returns ErrArgument.
    func (e *ArgumentError) Unwrap() error {
    \tif e == nil {
    \t\treturn nil
    \t}
    \treturn ErrArgument
    }
    """
  end

  defp value_prelude do
    """
    type valKind uint8

    const (
    \tvalUnit valKind = iota
    \tvalNat
    \tvalBit0
    \tvalBit1
    \tvalCon
    \tvalPair
    \tvalRecord
    \tvalVec
    \tvalPick0
    \tvalPick1
    )

    // Value is one payload. Constructors do not panic: a value that does not
    // match the protocol is refused by Step.
    type Value struct {
    \tk      valKind
    \tn      int
    \ttag    string
    \tnames  []string
    \tfields []Value
    }

    // String returns a short description of the value.
    func (v Value) String() string {
    \tswitch v.k {
    \tcase valUnit:
    \t\treturn "unit"
    \tcase valNat:
    \t\treturn fmt.Sprintf("nat %d", v.n)
    \tcase valBit0:
    \t\treturn "b0"
    \tcase valBit1:
    \t\treturn "b1"
    \tcase valPick0:
    \t\treturn "pick0"
    \tcase valPick1:
    \t\treturn "pick1"
    \tcase valCon:
    \t\treturn "con " + v.tag
    \tcase valPair:
    \t\treturn "pair"
    \tcase valRecord:
    \t\treturn "record"
    \tcase valVec:
    \t\treturn "vec"
    \tdefault:
    \t\treturn "value"
    \t}
    }

    // Unit is the unit payload.
    func Unit() Value { return Value{k: valUnit} }

    // Nat is a natural number. A negative argument is not a nat, and Step refuses it.
    func Nat(n int) Value { return Value{k: valNat, n: n} }

    // Bit0 is the bit 0.
    func Bit0() Value { return Value{k: valBit0} }

    // Bit1 is the bit 1.
    func Bit1() Value { return Value{k: valBit1} }

    // Pick0 is the left choice.
    func Pick0() Value { return Value{k: valPick0} }

    // Pick1 is the right choice.
    func Pick1() Value { return Value{k: valPick1} }

    // Con is one constructor applied to fields.
    func Con(tag string, fields ...Value) Value {
    \treturn Value{k: valCon, tag: tag, fields: append([]Value(nil), fields...)}
    }

    // Pair is an ordered pair.
    func Pair(a, b Value) Value {
    \treturn Value{k: valPair, fields: []Value{a, b}}
    }

    // Record sorts fields by name. A length mismatch does not panic; Step refuses it.
    func Record(names []string, fields []Value) Value {
    \tns, fs := muroSortRecord(names, fields)
    \treturn Value{k: valRecord, names: ns, fields: fs}
    }

    // Vec is a list of values.
    func Vec(fields ...Value) Value {
    \treturn Value{k: valVec, fields: append([]Value(nil), fields...)}
    }

    func muroSortRecord(names []string, fields []Value) ([]string, []Value) {
    \tns := append([]string(nil), names...)
    \tfs := append([]Value(nil), fields...)
    \tif len(ns) != len(fs) {
    \t\treturn ns, fs
    \t}
    \tfor i := 1; i < len(ns); i++ {
    \t\tname, field := ns[i], fs[i]
    \t\tj := i
    \t\tfor j > 0 && ns[j-1] > name {
    \t\t\tns[j], fs[j] = ns[j-1], fs[j-1]
    \t\t\tj--
    \t\t}
    \t\tns[j], fs[j] = name, field
    \t}
    \treturn ns, fs
    }
    """
  end

  defp event_prelude do
    """
    // Event is a send or a receive. The set is closed: only Send and Recv
    // implement the unexported method.
    type Event interface {
    \tisEvent()
    \tString() string
    }

    // Send is an output event.
    type Send struct {
    \tValue Value
    }

    func (Send) isEvent() {}

    // String returns the event.
    func (e Send) String() string { return "send " + e.Value.String() }

    // Recv is an input event.
    type Recv struct {
    \tValue Value
    }

    func (Recv) isEvent() {}

    // String returns the event.
    func (e Recv) String() string { return "recv " + e.Value.String() }

    func muroEvent(ev Event) string {
    \tif ev == nil {
    \t\treturn "nil"
    \t}
    \treturn ev.String()
    }
    """
  end

  defp clone_prelude do
    """
    func muroClone(env map[string]Value) map[string]Value {
    \tif env == nil {
    \t\treturn map[string]Value{}
    \t}
    \tout := make(map[string]Value, len(env))
    \tfor k, v := range env {
    \t\tout[k] = v
    \t}
    \treturn out
    }
    """
  end

  defp nat_prelude do
    """
    func muroNat(env map[string]Value, name string) (int, bool) {
    \tif env == nil {
    \t\treturn 0, false
    \t}
    \tv, ok := env[name]
    \tif !ok || v.k != valNat || v.n < 0 {
    \t\treturn 0, false
    \t}
    \treturn v.n, true
    }
    """
  end

  defp wire_prelude do
    """
    // muroWire reports whether v is the constructor tag with n fields.
    func muroWire(v Value, tag string, n int) bool {
    \treturn v.k == valCon && v.tag == tag && len(v.fields) == n
    }
    """
  end

  defp down_prelude do
    """
    func muroDown(reason *Value) string {
    \tif reason == nil {
    \t\treturn "down"
    \t}
    \treturn "down " + reason.String()
    }
    """
  end

  defp reserved_ident?(name), do: name in @keywords or name in @predeclared

  defp tighten(src) do
    src
    |> String.replace(~r/[ \t]+\n/, "\n")
    |> String.replace(~r/\n{3,}/, "\n\n")
    |> String.trim_trailing()
    |> Kernel.<>("\n")
  end
end
