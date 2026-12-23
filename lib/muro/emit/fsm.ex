defmodule Muro.Emit.Fsm do
  @moduledoc """
  Emit each session as a pure state machine.

  The module is data and functions. It starts no process and names no
  transport. The host threads the state through `init`, `send`, and
  `recv`. A book that marks a party also has `down/1` and `down/2`.
  `down/1` takes a failure arm that binds no reason. `down/2` takes one
  that does, and checks the reason the host supplies. Where the protocol
  has no failure arm, `down` is an error. A book that does not mark a
  party emits no `down`.

  A keyed family that checks is one more child. `new/0` starts it.
  `arrive/4` takes the key, the constructor, and the creation index.
  `resolved/2` drops that open instance and lists the instances that
  opening releases. The state keeps the live instances of each key,
  and the id of a live instance records its key. `finish` on that
  child names the family: it takes the session to `done` and then
  either resolves the instance or leaves it unresolved for another
  session. `check_trace/1` replays those steps, a rerun, and the
  session steps of an instance. `skip_below/2` sets one floor for every
  key. An arrival at or below that floor is the departed refusal. Each
  end of the meeting has `finish`
  too. One family on that end resolves, or reruns, through this child.
  Two families on that end do not: the error names `finish` on the
  family child. The child does not run the meeting. This child is
  generated code. It is not an Agda proof.

  A choreography that checks is one more child, the monitor of the
  whole global type. `init/0` starts it. `step/4` takes a message with
  a Unit payload, `step/5` a message with its value, and `choose/3` the
  label of a choice. The monitor follows the written order: the next
  event is the next interaction written, even when two interactions
  share no role (`agda/Muro/ChoreoPrefix.agda`). A `seen` session of a
  choreography is the projection, and it is a session child like any
  other. A `seen` of a talk is refused.

  A family of a choreography that checks is one more child, the monitor
  replicated per key. `init/0` starts it. `step_shared/4`,
  `step_shared/5`, and `choose_shared/3` take the shared preamble, once.
  `step/5`, `step/6`, and `choose/4` take one key's event, and are
  refused until the preamble is done.
  """

  alias Muro.{Ast, Emit, Session}

  # Private runs share this module with the interpreter. The reserved
  # names are every function and attribute the template defines, read
  # from the template text. The child endpoint is a nested module.
  @doc false
  def reserved_funs, do: Muro.Emit.Helpers.fsm()

  @doc """
  Elixir source for `module`, one child per session of `book`.

  `path` is the book that was loaded. `opts` accepts `book:` (the label
  printed in a step) and `root:` (how an imported session's file is
  shown). A relative `path` with no `book:` is that path, with `/`
  separators, so the text does not depend on the working directory.
  """
  def render(book, path, module, opts \\ []) when is_list(book) and is_atom(module) do
    case plan(book, path, opts) do
      {:ok, st} -> {:ok, source(module, book, st)}
      {:error, _} = err -> err
    end
  end

  @doc """
  Names, signatures, layouts, and clause heads of the state machine
  `render/4` writes. The clauses are the strings `child/4` places in
  each nested module, taken from the opened sessions. No source is written.
  """
  def outline(book, path, module, opts \\ []) when is_list(book) and is_atom(module) do
    with {:ok, st} <- plan(book, path, opts) do
      {:ok, fsm_outline(module, book, st)}
    end
  end

  @doc false
  def image(book, path, opts \\ []) when is_list(book) do
    # Session images only: a choreography's monitor is not a session, so
    # its planning does not decide whether the sessions have an image.
    case plan_sessions(book, path, opts) do
      {:ok, %{sessions: []} = st} ->
        {:error, "#{st.label} has no session to emit"}

      {:ok, st} ->
        sessions =
          Enum.map(st.sessions, fn sess ->
            entry = Map.fetch!(st.opened, sess.name)

            %{
              name: sess.name,
              params: Enum.map(entry.params, &to_string/1),
              proto: entry.proto,
              end_step: entry.end_step,
              file: entry.file,
              line: entry.line
            }
          end)

        duals =
          Map.new(dual_templates(st), fn {name, {params, proto}} ->
            {name, {Enum.map(params, &to_string/1), proto}}
          end)

        {:ok,
         %{
           sessions: sessions,
           duals: duals,
           decls: Session.payload_decls(st.book),
           reprs: repr_names(st.book),
           runs: st.runs |> MapSet.to_list() |> Enum.sort()
         }}

      {:error, _} = err ->
        err
    end
  end

  # The Go backend renders this plan. It does not rebuild the protocol
  # tree, the choreography monitor, or the family readiness check.
  @doc false
  def prepare(book, path, opts \\ []) when is_list(book) do
    plan(book, path, opts)
  end

  # Step string to the failure arm zipped onto that protocol node.
  # `{why, skeleton}`. `why` is `nil` or `{type, name}`. The skeleton is
  # what `Session.carry_kept/3` returns.
  @doc false
  def failure_table(book, st) when is_list(book) and is_map(st) do
    fail_tables(book, st)
  end

  # The dual of each session a protocol jumps to with `dual`. The
  # pytest order checker reads this. Emitting Elixir does not.
  @doc false
  def dual_table(st) when is_map(st), do: dual_templates(st)

  @choreo_api ~w(g_init g_step g_done? g_expected g_trace)
  @cfam_api ~w(cf_init cf_shared cf_step cf_expected_shared cf_expected cf_done? cf_keys cf_trace)
  @all_api ~w(
    init step down done? expected trace
    g_init g_step g_done? g_expected g_trace
    cf_init cf_shared cf_step cf_expected_shared cf_expected cf_done? cf_keys cf_trace
  )

  defp fsm_api do
    Map.new(@all_api, fn key -> {key, "muro_fsm_" <> key} end)
  end

  # Public order-check function names for the combined Elixir module.
  # The base names drop the `muro_fsm_` prefix (`init`, `step`, `down`,
  # `done?`, `expected`, `trace`, `g_*`, `cf_*`). Each active name is
  # claimed against `used` (emitted runs, repr codecs, and helpers) in a
  # fixed order, taking `_2`, `_3`, ... on a clash so runs keep their names.
  @doc false
  def order_api(book, st, used) when is_list(book) and is_map(st) do
    marked? = Enum.any?(book, &Muro.Fail.marked?/1)

    keys =
      ["init", "step"] ++
        if(marked?, do: ["down"], else: []) ++
        ["done?", "expected", "trace"] ++
        if(st.globals != [], do: @choreo_api, else: []) ++
        if(st.cfams != [], do: @cfam_api, else: [])

    {api, _used} =
      Enum.reduce(keys, {%{}, used}, fn key, {map, used} ->
        {chosen, used} = claim_order_name(key, used)
        {Map.put(map, key, chosen), used}
      end)

    api
  end

  defp claim_order_name(base, used) do
    if String.ends_with?(base, "?") do
      if MapSet.member?(used, base) do
        stem = String.trim_trailing(base, "?")
        bump_pred(stem, 2, used)
      else
        {base, MapSet.put(used, base)}
      end
    else
      Muro.Emit.Name.claim(base, used)
    end
  end

  defp bump_pred(stem, i, used) do
    candidate = stem <> "_" <> Integer.to_string(i) <> "?"

    if MapSet.member?(used, candidate) do
      bump_pred(stem, i + 1, used)
    else
      {candidate, MapSet.put(used, candidate)}
    end
  end

  # Order checks (session stepper, choreography monitor, choreography
  # family, keyed family dispatcher) rendered to live inside the combined
  # Elixir module beside the book's runs and repr codecs.
  @doc false
  def order_checks(module, book, st, names, opts \\ [])
      when is_atom(module) and is_list(book) and is_map(st) and is_map(names) and is_list(opts) do
    used = Keyword.get(opts, :used, MapSet.new())
    clashes = Keyword.get(opts, :kernel_clashes, [])
    api = order_api(book, st, used)
    duals = dual_templates(st)
    reprs = repr_names(book)
    parent = inspect(module)
    marked? = Enum.any?(book, &Muro.Fail.marked?/1)

    interp =
      interpreter(module, st, names, reprs, duals,
        mode: :elixir,
        api: api,
        priv: "muro_order_",
        marked: marked?,
        kernel_clashes: clashes
      )

    child_blocks =
      [
        children(module, st, api),
        global_children(parent, st, api),
        cfam_children(parent, st, api),
        family_source(module, st, api)
      ]
      |> Enum.map(&restore_kernel(&1, clashes))

    parts =
      [
        "# Order checks. The transport stays with the host.",
        interp
        | child_blocks
      ]
      |> Enum.map(&String.trim/1)
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n\n")

    parts
    |> gate(marked?)
    |> region("choreo", st.globals != [])
    |> region("cfam", st.cfams != [])
    |> region("fsm_host", false)
    |> clean_spacing()
  end

  defp restore_kernel(src, []), do: src

  defp restore_kernel(src, _clashes) do
    Regex.replace(~r/^(defmodule [A-Za-z0-9_]+ do\n)/m, src, "\\1  import Kernel\n")
  end

  defp clean_spacing(src) do
    src
    |> String.replace(~r/[ \t]+$/m, "")
    |> String.replace(~r/\n{3,}/, "\n\n")
  end

  defp plan(book, path, opts) do
    with {:ok, st} <- plan_sessions(book, path, opts),
         {:ok, globals} <- plan_globals(st) do
      st =
        st
        |> Map.put(:families, ready_families(book))
        |> Map.put(:globals, globals)
        |> Map.put(:cfams, ready_cfams(book, globals))

      {:ok, st}
    end
  end

  # A book with a choreography and no session still has a child: the
  # monitor of that choreography.
  defp plan_sessions(book, path, opts) do
    label = book_label(path, opts)
    sessions = Enum.filter(book, &(Map.get(&1, :kind) == :session))
    choreos = Enum.filter(book, &(Map.get(&1, :kind) == :choreography))

    case {sessions, choreos} do
      {[], []} ->
        {:error, "#{label} has no session to emit"}

      _ ->
        st = %{
          book: book,
          sessions: sessions,
          index: Map.new(Enum.with_index(sessions), fn {sess, i} -> {sess.name, {i, sess}} end),
          opened: %{},
          stack: [],
          runs: MapSet.new(),
          results: %{},
          path: path,
          root: Keyword.get(opts, :root, File.cwd!()),
          label: label
        }

        open_all(sessions, st)
    end
  end

  # ---- choreography monitor ----------------------------------------------
  #
  # One child per choreography that checks. The monitor follows the
  # written order: the next legal event is the next interaction written
  # in the global type, or the choice it reaches. Roles and labels are
  # atoms (`Emit.elixir_atom_name/1`). A message keeps its payload type.
  defp plan_globals(st) do
    st.book
    |> Enum.filter(&(Map.get(&1, :kind) == :choreography))
    |> Enum.reduce_while({:ok, []}, fn chor, {:ok, acc} ->
      case plan_global(chor, st) do
        {:ok, global} -> {:cont, {:ok, acc ++ [global]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp plan_global(%{name: name, body: body} = chor, st) do
    file = session_file(chor, st)
    line = line_of(chor)
    where = "#{file}:#{line} choreography #{name}"

    ctx = %{
      st: st,
      subst: %{},
      where: where,
      counts: %{msg: 0, choice: 0}
    }

    with {:ok, _lines} <- choreo_ok(Muro.Choreo.check_decl(chor, st.book), where),
         {:ok, tree, _ctx} <- label_global(body, ctx) do
      {:ok, %{name: name, file: file, line: line, tree: tree, end_step: "#{where}: end"}}
    end
  end

  defp choreo_ok({:ok, lines}, _where), do: {:ok, lines}
  defp choreo_ok({:error, msg}, where), do: {:error, "#{where}: #{msg}"}

  defp label_global(:end, ctx), do: {:ok, {:end, "#{ctx.where}: end"}, ctx}

  defp label_global({:comm, a, b, l, ty, cont}, ctx) do
    case support_ty(ty, ctx) do
      :ok ->
        {n, ctx} = count(ctx, :msg)
        step = "#{ctx.where}: #{ordinal(n)} #{Muro.Choreo.show_message(a, b, l, ty)}"

        with {:ok, cont, ctx} <- label_global(cont, ctx) do
          {:ok, {:msg, step, g_atom(a), g_atom(b), g_atom(l), ty, cont}, ctx}
        end

      {:error, reason} ->
        {:error, "#{ctx.where}: #{reason}"}
    end
  end

  defp label_global({:choice, p, branches}, ctx) do
    {n, ctx} = count(ctx, :choice)
    step = "#{ctx.where}: #{ordinal(n)} #{p} chooses"

    result =
      Enum.reduce_while(branches, {:ok, [], ctx}, fn {l, g}, {:ok, acc, ctx} ->
        case label_global(g, ctx) do
          {:ok, g, ctx} -> {:cont, {:ok, acc ++ [{g_atom(l), g}], ctx}}
          {:error, _} = err -> {:halt, err}
        end
      end)

    with {:ok, arms, ctx} <- result do
      {:ok, {:pick, step, g_atom(p), arms}, ctx}
    end
  end

  defp count(ctx, kind) do
    n = Map.fetch!(ctx.counts, kind) + 1
    {n, %{ctx | counts: Map.put(ctx.counts, kind, n)}}
  end

  defp g_atom(name), do: String.to_atom(Emit.elixir_atom_name(name))

  # Sessions claim first, then families, then choreographies.
  defp global_mods(st) do
    used =
      st.sessions
      |> Enum.map(& &1.name)
      |> Emit.elixir_modules()
      |> Map.values()
      |> Kernel.++(Enum.map(family_mods(st), &elem(&1, 1)))
      |> MapSet.new()

    {mods, _} =
      Enum.map_reduce(st.globals, used, fn global, used ->
        {mod, used} = Muro.Emit.Name.claim(Emit.elixir_alias(global.name), used)
        {{global, mod}, used}
      end)

    mods
  end

  # ---- a family of a choreography ------------------------------------------
  #
  # One child per family of a choreography that checks. It reads the
  # tree of that choreography's monitor. The preamble is the steps of
  # that tree reached through shared steps only, named by their step.
  defp ready_cfams(book, globals) do
    book
    |> Enum.filter(&(Map.get(&1, :kind) == :family and Map.get(&1, :key) == nil))
    |> Enum.filter(&(Muro.ChoreoFamily.check(book, &1) == :ok))
    |> Enum.flat_map(fn fam ->
      plan = fam.meeting
      chor = Enum.find(book, &match?(%{kind: :choreography, name: ^plan}, &1))

      case Enum.find(globals, &(&1.name == fam.meeting)) do
        nil ->
          []

        global ->
          shared = Enum.map(Map.get(chor, :shared, []), &g_atom/1)
          [%{name: fam.name, plan: fam.meeting, preamble: preamble_steps(global.tree, shared)}]
      end
    end)
  end

  defp preamble_steps({:msg, step, a, b, _l, _ty, cont}, shared) do
    if a in shared and b in shared, do: [step | preamble_steps(cont, shared)], else: []
  end

  defp preamble_steps({:pick, step, p, arms}, shared) do
    if p in shared do
      [step | Enum.flat_map(arms, fn {_label, g} -> preamble_steps(g, shared) end)]
    else
      []
    end
  end

  defp preamble_steps({:end, _step}, _shared), do: []

  # Sessions claim first, then families, then choreographies, then
  # families of a choreography.
  defp cfam_mods(st) do
    used =
      st.sessions
      |> Enum.map(& &1.name)
      |> Emit.elixir_modules()
      |> Map.values()
      |> Kernel.++(Enum.map(family_mods(st), &elem(&1, 1)))
      |> Kernel.++(Enum.map(global_mods(st), &elem(&1, 1)))
      |> MapSet.new()

    {mods, _} =
      Enum.map_reduce(st.cfams, used, fn cfam, used ->
        {mod, used} = Muro.Emit.Name.claim(Emit.elixir_alias(cfam.name), used)
        {{cfam, mod}, used}
      end)

    mods
  end

  defp cfam_clauses(cfams) do
    Enum.flat_map(cfams, fn {cfam, camel} ->
      key = inspect(cfam.name)

      [
        "defmodule #{camel} do",
        "def init",
        "def step_shared(state, from, to, label)",
        "def step_shared(state, from, to, label, value)",
        "def choose_shared(state, role, label)",
        "def step(state, key, from, to, label)",
        "def step(state, key, from, to, label, value)",
        "def choose(state, key, role, label)",
        "muro_fsm_cf_expected_shared(#{key}, state)",
        "muro_fsm_cf_expected(#{key}, state, key)",
        "muro_fsm_cf_done?(#{key}, state, key)",
        "muro_fsm_cf_keys(#{key}, state)",
        "def check_trace(trace)",
        "def check_trace(trace, opts)"
      ]
    end)
  end

  defp cfam_children(parent, st, api) do
    st
    |> cfam_mods()
    |> Enum.map_join("\n\n", fn {cfam, camel} -> cfam_child(parent, camel, cfam, api) end)
  end

  defp cfam_child(parent, camel, %{name: name, plan: plan}, api) do
    key = inspect(name)
    cf_init = Map.get(api, "cf_init", "cf_init")
    cf_shared = Map.get(api, "cf_shared", "cf_shared")
    cf_step = Map.get(api, "cf_step", "cf_step")
    cf_expected_shared = Map.get(api, "cf_expected_shared", "cf_expected_shared")
    cf_expected = Map.get(api, "cf_expected", "cf_expected")
    cf_done = Map.get(api, "cf_done?", "cf_done?")
    cf_keys = Map.get(api, "cf_keys", "cf_keys")
    cf_trace = Map.get(api, "cf_trace", "cf_trace")

    """
    defmodule #{camel} do
      @moduledoc \"\"\"
      Family `#{name}`: one run of choreography `#{plan}` per key, in the
      order it is written. The shared preamble is `step_shared/4`,
      `step_shared/5`, and `choose_shared/3`, once for every key. A key
      steps with `step/5` (a Unit payload), `step/6`, and `choose/4`
      after the preamble is done. Keys are compared with ==. The state is
      opaque: thread it, compare it with ==, and do not depend on its shape.
      \"\"\"

      def init, do: #{parent}.#{cf_init}(#{key})

      def step_shared(state, from, to, label) do
        #{parent}.#{cf_shared}(#{key}, state, {from, to, label})
      end

      def step_shared(state, from, to, label, value) do
        #{parent}.#{cf_shared}(#{key}, state, {from, to, label, value})
      end

      def choose_shared(state, role, label) do
        #{parent}.#{cf_shared}(#{key}, state, {role, label})
      end

      def step(state, key, from, to, label) do
        #{parent}.#{cf_step}(#{key}, state, key, {from, to, label})
      end

      def step(state, key, from, to, label, value) do
        #{parent}.#{cf_step}(#{key}, state, key, {from, to, label, value})
      end

      def choose(state, key, role, label) do
        #{parent}.#{cf_step}(#{key}, state, key, {role, label})
      end

      def expected_shared(state), do: #{parent}.#{cf_expected_shared}(#{key}, state)

      def shared_done?(state), do: expected_shared(state) == :done

      def expected(state, key), do: #{parent}.#{cf_expected}(#{key}, state, key)

      def done?(state, key), do: #{parent}.#{cf_done}(#{key}, state, key)

      def keys(state), do: #{parent}.#{cf_keys}(#{key}, state)

      def check_trace(trace), do: #{parent}.#{cf_trace}(#{key}, trace, false)

      def check_trace(trace, opts) when is_list(opts) do
        #{parent}.#{cf_trace}(#{key}, trace, Keyword.get(opts, :complete) == true)
      end
    end
    """
  end

  defp global_clauses(globals) do
    Enum.flat_map(globals, fn {global, camel} ->
      key = inspect(global.name)

      [
        "defmodule #{camel} do",
        "def init",
        "def step(state, from, to, label)",
        "def step(state, from, to, label, value)",
        "def choose(state, role, label)",
        "muro_fsm_g_done?(#{key}, state)",
        "muro_fsm_g_expected(#{key}, state)",
        "def check_trace(trace)",
        "def check_trace(trace, opts)",
        global.end_step
      ]
    end)
  end

  defp global_children(parent, st, api) do
    st
    |> global_mods()
    |> Enum.map_join("\n\n", fn {global, camel} ->
      global_child(parent, camel, global.name, api)
    end)
  end

  defp global_child(parent, camel, key, api) do
    g_init = Map.get(api, "g_init", "g_init")
    g_step = Map.get(api, "g_step", "g_step")
    g_done = Map.get(api, "g_done?", "g_done?")
    g_expected = Map.get(api, "g_expected", "g_expected")
    g_trace = Map.get(api, "g_trace", "g_trace")

    """
    defmodule #{camel} do
      @moduledoc \"\"\"
      The whole of choreography `#{key}`, in the order it is written. A
      message is `step/4` (a Unit payload) or `step/5`. A choice is
      `choose/3`. The state is opaque: thread it, compare it with ==,
      and do not depend on its shape.
      \"\"\"

      def init, do: #{parent}.#{g_init}(#{inspect(key)})

      def step(state, from, to, label) do
        #{parent}.#{g_step}(#{inspect(key)}, state, {from, to, label})
      end

      def step(state, from, to, label, value) do
        #{parent}.#{g_step}(#{inspect(key)}, state, {from, to, label, value})
      end

      def choose(state, role, label) do
        #{parent}.#{g_step}(#{inspect(key)}, state, {role, label})
      end

      def done?(state), do: #{parent}.#{g_done}(#{inspect(key)}, state)

      def expected(state), do: #{parent}.#{g_expected}(#{inspect(key)}, state)

      def check_trace(trace), do: #{parent}.#{g_trace}(#{inspect(key)}, trace, false)

      def check_trace(trace, opts) when is_list(opts) do
        #{parent}.#{g_trace}(#{inspect(key)}, trace, Keyword.get(opts, :complete) == true)
      end
    end
    """
  end

  defp fsm_outline(module, book, st) do
    aliases = Emit.elixir_modules(Enum.map(st.sessions, & &1.name))

    signatures =
      Enum.map(st.sessions, fn sess ->
        entry = Map.fetch!(st.opened, sess.name)

        %{
          source: sess.name,
          name: Map.fetch!(aliases, sess.name),
          layout: entry.proto,
          param_layouts: entry.params,
          params: Enum.map(entry.params, &to_string/1),
          ret: entry.end_step,
          export: true
        }
      end)

    fams = family_mods(st)
    globals = global_mods(st)
    cfams = cfam_mods(st)
    ends = session_dispatchers(st)

    clauses =
      Enum.flat_map(st.sessions, fn sess ->
        camel = Map.fetch!(aliases, sess.name)
        entry = Map.fetch!(st.opened, sess.name)
        key = sess.name

        init =
          if entry.params == [] do
            ["muro_fsm_init(#{inspect(key)}, [])"]
          else
            []
          end

        [
          "defmodule #{camel} do",
          "def unquote(:send)(state, value)",
          "muro_fsm_step(#{inspect(key)}, :send, state, value)",
          "def recv(state, value)",
          "muro_fsm_step(#{inspect(key)}, :recv, state, value)"
        ] ++
          down_clauses(book, key) ++
          finish_heads(Map.get(ends, key)) ++
          [
            "muro_fsm_done?(#{inspect(key)}, state)",
            "muro_fsm_expected(#{inspect(key)}, state)",
            entry.end_step
          ] ++ init
      end)

    %{
      names:
        [inspect(module) | Map.values(aliases)]
        |> Enum.uniq()
        |> Kernel.++(Enum.map(fams, &elem(&1, 1)))
        |> Kernel.++(Enum.map(globals, &elem(&1, 1)))
        |> Kernel.++(Enum.map(cfams, &elem(&1, 1))),
      elixir: Emit.elixir_names(book),
      signatures: signatures,
      layouts:
        Enum.map(signatures, &%{name: &1.source, layout: &1.layout, params: &1.param_layouts}),
      clauses: clauses ++ family_clauses(fams) ++ global_clauses(globals) ++ cfam_clauses(cfams)
    }
  end

  defp finish_heads(nil), do: []

  defp finish_heads(_cams) do
    [
      "def finish(session_state, family_state, id)",
      "def finish(session_state, step, family_state, id)",
      "def finish(session_state, family_state, id, outcome)",
      "def finish(session_state, step, family_state, id, outcome)"
    ]
  end

  defp down_clauses(book, key) do
    if Enum.any?(book, &Muro.Fail.marked?/1) do
      [
        "def down(state)",
        "def down(state, reason)",
        "muro_fsm_down(#{inspect(key)}, state, nil)"
      ]
    else
      []
    end
  end

  defp book_label(path, opts) do
    case Keyword.get(opts, :book) do
      book when is_binary(book) ->
        String.replace(book, "\\", "/")

      _ ->
        norm = path |> to_string() |> String.replace("\\", "/")

        if String.starts_with?(norm, "/") or Regex.match?(~r/\A[A-Za-z]:\//, norm),
          do: Path.basename(norm),
          else: norm
    end
  end

  defp open_all(sessions, st) do
    Enum.reduce_while(sessions, {:ok, st}, fn sess, {:ok, st} ->
      case ensure(sess.name, st) do
        {:ok, st} -> {:cont, {:ok, st}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp ensure(name, st) do
    cond do
      Map.has_key?(st.opened, name) ->
        {:ok, st}

      name in st.stack ->
        {:error, cycle_msg(name, st)}

      true ->
        case Map.fetch(st.index, name) do
          :error ->
            {:error, missing_msg(name, st)}

          {:ok, {_i, sess}} ->
            st = %{st | stack: [name | st.stack]}

            case open_session(sess, st) do
              {:ok, entry, st} ->
                st = %{st | stack: tl(st.stack), opened: Map.put(st.opened, name, entry)}
                {:ok, st}

              {:error, _} = err ->
                err
            end
        end
    end
  end

  defp cycle_msg(name, st) do
    {file, line} = place(name, st)
    "#{file}:#{line} session #{name}: dual cycle"
  end

  defp missing_msg(name, st) do
    "#{st.label}: session #{name}: unknown session #{name}"
  end

  defp open_session(sess, st) do
    file = session_file(sess, st)
    line = line_of(sess)
    params = Map.get(sess, :params, [])

    ctx = %{
      st: st,
      self: sess.name,
      index: session_index(sess.name, st),
      file: file,
      line: line,
      name: sess.name,
      guarded: false,
      subst: Map.new(params, &{&1, {:var, &1}}),
      bound: %{},
      counts: %{send: 0, recv: 0, choose: 0, branch: 0, other: 0}
    }

    case label(sess.proto, ctx) do
      {:ok, proto, ctx} ->
        entry = %{
          params: params,
          proto: proto,
          file: file,
          line: line,
          end_step: "#{file}:#{line} session #{sess.name}: end"
        }

        {:ok, entry, ctx.st}

      {:error, _} = err ->
        err
    end
  end

  defp session_index(name, st) do
    case Map.fetch(st.index, name) do
      {:ok, {i, _}} -> i
      :error -> nil
    end
  end

  defp session_file(sess, st) do
    if is_binary(Map.get(sess, :file)) do
      Emit.ExUnitSuite.display_for(sess, %{path: st.path, display: st.label, root: st.root})
    else
      st.label
    end
  end

  defp place(name, st) do
    case Map.fetch(st.index, name) do
      {:ok, {_i, sess}} -> {session_file(sess, st), line_of(sess)}
      :error -> {st.label, 0}
    end
  end

  defp line_of(%{loc: {line, _col}}) when is_integer(line), do: line
  defp line_of(_), do: 0

  defp label(:end, ctx) do
    {:ok, {:end, "#{ctx.file}:#{ctx.line} session #{ctx.name}: end"}, ctx}
  end

  defp label({:send, ty, cont}, ctx) do
    with :ok <- support(ty, ctx) do
      {step, ctx} = note(ctx, Session.step_proto({:send, ty, :end}))
      ctx = guard(ctx)

      with {:ok, cont, ctx} <- label(cont, ctx) do
        {:ok, {:send, step, ty, cont}, ctx}
      end
    end
  end

  defp label({:recv, ty, cont}, ctx) do
    with :ok <- support(ty, ctx) do
      {step, ctx} = note(ctx, Session.step_proto({:recv, ty, :end}))
      ctx = guard(ctx)

      with {:ok, cont, ctx} <- label(cont, ctx) do
        {:ok, {:recv, step, ty, cont}, ctx}
      end
    end
  end

  defp label({:dsend, name, ty, cont}, ctx) do
    bind_comm(:dsend, name, ty, cont, ctx)
  end

  defp label({:drecv, name, ty, cont}, ctx) do
    bind_comm(:drecv, name, ty, cont, ctx)
  end

  defp label({:esend, name, bound, cont}, ctx) do
    ev_comm(:esend, name, bound, cont, ctx)
  end

  defp label({:erecv, name, bound, cont}, ctx) do
    ev_comm(:erecv, name, bound, cont, ctx)
  end

  defp label({:isend, name, left, right}, ctx) do
    ix_comm(:isend, name, left, right, ctx)
  end

  defp label({:irecv, name, left, right}, ctx) do
    ix_comm(:irecv, name, left, right, ctx)
  end

  defp label({:choose, left, right}, ctx) do
    arm_comm(:choose, left, right, ctx)
  end

  defp label({:branch, left, right}, ctx) do
    arm_comm(:branch, left, right, ctx)
  end

  defp label({:rec, name, body}, ctx) do
    case label(body, ctx) do
      {:ok, body, ctx} ->
        if rec_guarded?(body, name) do
          {:ok, {:rec, name, body}, ctx}
        else
          {:error, blame(ctx, "unguarded rec")}
        end

      {:error, _} = err ->
        err
    end
  end

  defp label({:svar, name}, ctx), do: {:ok, {:svar, name}, ctx}

  defp label({:case, scrut, arms}, ctx) do
    with {:ok, ctx} <- call_ok(scrut, ctx),
         {:ok, arms, ctx} <- label_arms(arms, ctx) do
      {:ok, {:case, scrut, arms}, ctx}
    end
  end

  defp label({:sess, name, args}, ctx) do
    cond do
      name == ctx.self and not ctx.guarded ->
        {:error, blame(ctx, "unguarded session call")}

      name == ctx.self ->
        with {:ok, args, ctx} <- ev_args(args, ctx) do
          {:ok, {:sjump, name, args}, ctx}
        end

      name in ctx.st.stack ->
        {:error, blame(ctx, "dual cycle")}

      later?(name, ctx) ->
        {:error, blame(ctx, "session declared later")}

      true ->
        inline(name, args, ctx)
    end
  end

  defp label({:dual, ref}, ctx) do
    with {:ok, labeled, ctx} <- refer(ref, ctx) do
      {:ok, dualize(labeled, ctx), ctx}
    end
  end

  # A talk's `seen` stays refused. A choreography's `seen` is the
  # projection, already in the vocabulary of a session, and it is
  # labelled as that session.
  defp label({:seen, p, q, name}, ctx) do
    book = ctx.st.book

    cond do
      Enum.any?(book, &match?(%{kind: :talk, name: ^name}, &1)) ->
        {:error, blame(ctx, "seen is not a state machine")}

      chor = Enum.find(book, &match?(%{kind: :choreography, name: ^name}, &1)) ->
        case Muro.Choreo.session(chor.roles, chor.body, p, q, book) do
          {:ok, proto} -> label(proto, ctx)
          {:error, msg} -> {:error, blame(ctx, msg)}
        end

      true ->
        {:error, blame(ctx, "seen is not a state machine")}
    end
  end

  defp label(_other, ctx), do: {:error, blame(ctx, "ill-formed protocol")}

  defp bind_comm(tag, name, ty, cont, ctx) do
    with :ok <- support(ty, ctx) do
      node = {tag, name, ty, :end}
      {step, ctx} = note(ctx, Session.step_proto(node))
      ctx = ctx |> guard() |> bind_name(name, ty)

      with {:ok, cont, ctx} <- label(cont, ctx) do
        {:ok, {tag, step, name, ty, cont}, ctx}
      end
    end
  end

  defp ev_comm(tag, name, bound, cont, ctx) do
    with :ok <- bound_ok(bound, ctx) do
      node = {tag, name, bound, :end}
      {step, ctx} = note(ctx, Session.step_proto(node))
      # The checker does not put an evidence name in scope for a later
      # length or jump. The runtime still stores the nat it checked.
      ctx = guard(ctx)
      ctx = %{ctx | bound: Map.put(ctx.bound, name, :nat)}

      with {:ok, cont, ctx} <- label(cont, ctx) do
        {:ok, {tag, step, name, bound, cont}, ctx}
      end
    end
  end

  defp ix_comm(tag, name, left, right, ctx) do
    node = {tag, name, :end, :end}
    {step, ctx} = note(ctx, Session.step_proto(node))
    ctx = ctx |> guard() |> bind_name(name, :bit)

    with {:ok, left, ctx} <- label(left, ctx),
         {:ok, right, ctx} <- label(right, ctx) do
      {:ok, {tag, step, name, left, right}, ctx}
    end
  end

  defp arm_comm(tag, left, right, ctx) do
    node = {tag, :end, :end}
    {step, ctx} = note(ctx, Session.step_proto(node))
    ctx = guard(ctx)

    with {:ok, left, ctx} <- label(left, ctx),
         {:ok, right, ctx} <- label(right, ctx) do
      {:ok, {tag, step, left, right}, ctx}
    end
  end

  defp label_arms(arms, ctx) do
    Enum.reduce_while(arms, {:ok, [], ctx}, fn {tag, proto}, {:ok, acc, ctx} ->
      case label(proto, ctx) do
        {:ok, proto, ctx} -> {:cont, {:ok, acc ++ [{tag, proto}], ctx}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp guard(ctx), do: %{ctx | guarded: true}

  defp bound_ok(bound, ctx) do
    case support_ix(bound, ctx, "bound #{show_ix(bound)}") do
      :ok -> :ok
      {:error, reason} -> {:error, blame(ctx, reason)}
    end
  end

  defp bind_name(ctx, name, ty) do
    subst =
      case ty do
        :nat -> Map.put(ctx.subst, name, {:var, name})
        _ -> Map.delete(ctx.subst, name)
      end

    %{ctx | subst: subst, bound: Map.put(ctx.bound, name, ty)}
  end

  defp note(ctx, action) do
    kind = action_kind(action)
    n = Map.fetch!(ctx.counts, kind) + 1
    ctx = %{ctx | counts: Map.put(ctx.counts, kind, n)}
    step = "#{ctx.file}:#{ctx.line} session #{ctx.name}: #{ordinal(n)} #{action}"
    {step, ctx}
  end

  defp action_kind("send" <> _), do: :send
  defp action_kind("recv" <> _), do: :recv
  defp action_kind("choose" <> _), do: :choose
  defp action_kind("branch" <> _), do: :branch
  defp action_kind(_), do: :other

  @doc false
  # The ordinal a step of a choreography is numbered with. `Muro.IR.Session`
  # numbers a participant's steps the same way.
  def ordinal(1), do: "first"
  def ordinal(2), do: "second"
  def ordinal(3), do: "third"

  def ordinal(n) when is_integer(n) and n > 3 do
    "#{n}#{ordinal_suffix(n)}"
  end

  defp ordinal_suffix(n) when is_integer(n) do
    mod100 = rem(n, 100)
    mod10 = rem(n, 10)

    cond do
      mod100 in 11..13 -> "th"
      mod10 == 1 -> "st"
      mod10 == 2 -> "nd"
      mod10 == 3 -> "rd"
      true -> "th"
    end
  end

  defp later?(name, ctx) do
    case Map.fetch(ctx.st.index, name) do
      {:ok, {i, _}} -> is_integer(ctx.index) and i > ctx.index
      :error -> false
    end
  end

  defp inline(name, args, ctx) do
    with {:ok, st} <- ensure(name, ctx.st),
         {:ok, args, ctx} <- ev_args(args, %{ctx | st: st}) do
      entry = Map.fetch!(ctx.st.opened, name)

      if length(entry.params) == length(args) do
        subst = Map.new(Enum.zip(entry.params, args))
        {:ok, subst_p(entry.proto, subst), ctx}
      else
        {:error, blame(ctx, "wrong number of session arguments")}
      end
    end
  end

  defp refer(name, ctx) when is_binary(name) do
    if name in ctx.st.stack or name == ctx.self do
      {:error, blame(ctx, "dual cycle")}
    else
      with {:ok, st} <- ensure(name, ctx.st) do
        entry = Map.fetch!(st.opened, name)
        {:ok, entry.proto, %{ctx | st: st}}
      end
    end
  end

  defp refer({:sess, name, args}, ctx) do
    if name in ctx.st.stack or name == ctx.self do
      {:error, blame(ctx, "dual cycle")}
    else
      with {:ok, st} <- ensure(name, ctx.st),
           {:ok, args, ctx} <- ev_args(args, %{ctx | st: st}) do
        entry = Map.fetch!(ctx.st.opened, name)

        if length(entry.params) == length(args) do
          subst = Map.new(Enum.zip(entry.params, args))
          {:ok, subst_p(entry.proto, subst), ctx}
        else
          {:error, blame(ctx, "wrong number of session arguments")}
        end
      end
    end
  end

  defp refer(_, ctx), do: {:error, blame(ctx, "unknown session")}

  defp dualize(labeled, ctx) do
    stripped = strip(labeled)
    dualed = Session.dual(stripped)
    zip_dual(dualed, labeled, %{file: ctx.file, line: ctx.line, name: ctx.name})
  end

  defp strip({:end, _}), do: :end
  defp strip({:send, _, ty, c}), do: {:send, ty, strip(c)}
  defp strip({:recv, _, ty, c}), do: {:recv, ty, strip(c)}
  defp strip({:dsend, _, name, ty, c}), do: {:dsend, name, ty, strip(c)}
  defp strip({:drecv, _, name, ty, c}), do: {:drecv, name, ty, strip(c)}
  defp strip({:esend, _, name, bound, c}), do: {:esend, name, bound, strip(c)}
  defp strip({:erecv, _, name, bound, c}), do: {:erecv, name, bound, strip(c)}
  defp strip({:isend, _, name, l, r}), do: {:isend, name, strip(l), strip(r)}
  defp strip({:irecv, _, name, l, r}), do: {:irecv, name, strip(l), strip(r)}
  defp strip({:choose, _, l, r}), do: {:choose, strip(l), strip(r)}
  defp strip({:branch, _, l, r}), do: {:branch, strip(l), strip(r)}
  defp strip({:rec, name, body}), do: {:rec, name, strip(body)}
  defp strip({:svar, name}), do: {:svar, name}
  defp strip({:sjump, target, args}), do: {:sjump, target, args}

  defp strip({:case, scrut, arms}) do
    {:case, scrut, Enum.map(arms, fn {tag, proto} -> {tag, strip(proto)} end)}
  end

  defp zip_dual(:end, {:end, step}, meta), do: {:end, rewrite_step(step, meta)}

  defp zip_dual({:recv, ty, c1}, {:send, step, _, c2}, meta) do
    {:recv, rewrite_step(step, meta), ty, zip_dual(c1, c2, meta)}
  end

  defp zip_dual({:send, ty, c1}, {:recv, step, _, c2}, meta) do
    {:send, rewrite_step(step, meta), ty, zip_dual(c1, c2, meta)}
  end

  defp zip_dual({:drecv, name, ty, c1}, {:dsend, step, _, _, c2}, meta) do
    {:drecv, rewrite_step(step, meta), name, ty, zip_dual(c1, c2, meta)}
  end

  defp zip_dual({:dsend, name, ty, c1}, {:drecv, step, _, _, c2}, meta) do
    {:dsend, rewrite_step(step, meta), name, ty, zip_dual(c1, c2, meta)}
  end

  defp zip_dual({:erecv, name, bound, c1}, {:esend, step, _, _, c2}, meta) do
    {:erecv, rewrite_step(step, meta), name, bound, zip_dual(c1, c2, meta)}
  end

  defp zip_dual({:esend, name, bound, c1}, {:erecv, step, _, _, c2}, meta) do
    {:esend, rewrite_step(step, meta), name, bound, zip_dual(c1, c2, meta)}
  end

  defp zip_dual({:irecv, name, l1, r1}, {:isend, step, _, l2, r2}, meta) do
    {:irecv, rewrite_step(step, meta), name, zip_dual(l1, l2, meta), zip_dual(r1, r2, meta)}
  end

  defp zip_dual({:isend, name, l1, r1}, {:irecv, step, _, l2, r2}, meta) do
    {:isend, rewrite_step(step, meta), name, zip_dual(l1, l2, meta), zip_dual(r1, r2, meta)}
  end

  defp zip_dual({:branch, l1, r1}, {:choose, step, l2, r2}, meta) do
    {:branch, rewrite_step(step, meta), zip_dual(l1, l2, meta), zip_dual(r1, r2, meta)}
  end

  defp zip_dual({:choose, l1, r1}, {:branch, step, l2, r2}, meta) do
    {:choose, rewrite_step(step, meta), zip_dual(l1, l2, meta), zip_dual(r1, r2, meta)}
  end

  defp zip_dual({:rec, name, b1}, {:rec, _, b2}, meta) do
    {:rec, name, zip_dual(b1, b2, meta)}
  end

  defp zip_dual({:svar, name}, {:svar, _}, _meta), do: {:svar, name}

  defp zip_dual({:sjump, target, args}, {:sjump, _, _}, _meta) do
    {:sjump, target, args}
  end

  defp zip_dual({:case, scrut, arms1}, {:case, _, arms2}, meta) do
    arms =
      Enum.zip(arms1, arms2)
      |> Enum.map(fn {{tag, p1}, {_tag, p2}} -> {tag, zip_dual(p1, p2, meta)} end)

    {:case, scrut, arms}
  end

  defp rewrite_step(step, %{file: file, line: line, name: name}) do
    action =
      case String.split(step, ": ", parts: 2) do
        [_prefix, action] -> flip_action(action)
        _ -> "end"
      end

    "#{file}:#{line} session #{name}: #{action}"
  end

  defp flip_action("end"), do: "end"

  defp flip_action(action) do
    case String.split(action, " ", parts: 3) do
      [ord, "send"] -> ord <> " recv"
      [ord, "recv"] -> ord <> " send"
      [ord, "send", rest] -> ord <> " recv " <> rest
      [ord, "recv", rest] -> ord <> " send " <> rest
      [ord, "choose"] -> ord <> " branch"
      [ord, "branch"] -> ord <> " choose"
      [ord, "choose", rest] -> ord <> " branch " <> rest
      [ord, "branch", rest] -> ord <> " choose " <> rest
      _ -> action
    end
  end

  # A `rec` whose body can reach its own variable without an action
  # would unfold forever. The refusal is at emit time.
  defp rec_guarded?(proto, name), do: rec_hits?(proto, name, false)

  defp rec_hits?({:svar, name}, name, guarded), do: guarded
  defp rec_hits?({:svar, _}, _name, _guarded), do: true
  defp rec_hits?({:rec, _, body}, name, guarded), do: rec_hits?(body, name, guarded)
  defp rec_hits?({:send, _, _, c}, name, _), do: rec_hits?(c, name, true)
  defp rec_hits?({:recv, _, _, c}, name, _), do: rec_hits?(c, name, true)
  defp rec_hits?({:dsend, _, _, _, c}, name, _), do: rec_hits?(c, name, true)
  defp rec_hits?({:drecv, _, _, _, c}, name, _), do: rec_hits?(c, name, true)
  defp rec_hits?({:esend, _, _, _, c}, name, _), do: rec_hits?(c, name, true)
  defp rec_hits?({:erecv, _, _, _, c}, name, _), do: rec_hits?(c, name, true)

  defp rec_hits?({:isend, _, _, l, r}, name, _),
    do: rec_hits?(l, name, true) and rec_hits?(r, name, true)

  defp rec_hits?({:irecv, _, _, l, r}, name, _),
    do: rec_hits?(l, name, true) and rec_hits?(r, name, true)

  defp rec_hits?({:choose, _, l, r}, name, _),
    do: rec_hits?(l, name, true) and rec_hits?(r, name, true)

  defp rec_hits?({:branch, _, l, r}, name, _),
    do: rec_hits?(l, name, true) and rec_hits?(r, name, true)

  defp rec_hits?({:sjump, _, _}, _name, guarded), do: guarded
  defp rec_hits?(:end, _name, _), do: true
  defp rec_hits?({:end, _}, _name, _), do: true

  defp rec_hits?({:case, _, arms}, name, guarded) do
    Enum.all?(arms, fn {_tag, proto} -> rec_hits?(proto, name, guarded) end)
  end

  defp rec_hits?(_, _, _), do: true

  # A run of more than one field is not an emitted call.
  defp call_ok({:run, fname, _last, earlier}, ctx) when is_list(earlier) do
    {:error, blame(ctx, "cannot call run #{fname}")}
  end

  defp call_ok({:run, fname, scrut}, ctx) do
    case Map.get(ctx.bound, scrut) do
      nil ->
        {:error, blame(ctx, "cannot call run #{fname}")}

      ty ->
        case run_shape(fname, ctx.st.book) do
          {:ok, dom, cod} ->
            if dom == ty do
              st = %{
                ctx.st
                | runs: MapSet.put(ctx.st.runs, fname),
                  results: Map.put(ctx.st.results, fname, cod)
              }

              {:ok, %{ctx | st: st}}
            else
              {:error, blame(ctx, "cannot call run #{fname}")}
            end

          :error ->
            {:error, blame(ctx, "cannot call run #{fname}")}
        end
    end
  end

  defp call_ok(_scrut, ctx), do: {:ok, ctx}

  defp run_shape(fname, book) do
    case Enum.find(Emit.run_defs(book), &(&1.name == fname)) do
      nil ->
        :error

      dfn ->
        with {:ok, ty} <- Ast.to_db(dfn.type),
             {:ok, dom, cod} <- live_one(ty),
             {:ok, dom} <- as_pay(dom, book),
             {:ok, cod} <- as_pay(cod, book),
             true <- tag_type?(cod, book) do
          {:ok, dom, cod}
        else
          _ -> :error
        end
    end
  end

  defp live_one({:pi, :erased, _, _, body}), do: live_one(body)

  defp live_one({:pi, _, dom, _, body}) do
    if more_live?(body), do: :error, else: {:ok, dom, drop_erased(body)}
  end

  defp live_one(_), do: :error

  defp more_live?({:pi, :erased, _, _, body}), do: more_live?(body)
  defp more_live?({:pi, _, _, _, _}), do: true
  defp more_live?(_), do: false

  defp drop_erased({:pi, :erased, _, _, body}), do: drop_erased(body)
  defp drop_erased(ty), do: ty

  defp as_pay(:nat, _book), do: {:ok, :nat}
  defp as_pay(:bit, _book), do: {:ok, :bit}
  defp as_pay(:unit, _book), do: {:ok, :unit}

  defp as_pay({:prod, a, b}, book) do
    with {:ok, a} <- as_pay(a, book), {:ok, b} <- as_pay(b, book) do
      {:ok, {:pair, a, b}}
    end
  end

  defp as_pay({:def, name}, book) do
    if data?(name, book), do: {:ok, {:dat, name, []}}, else: :error
  end

  defp as_pay({:app, _, _} = term, book) do
    {head, args} = spine(term, [])

    case head do
      {:def, name} ->
        if data?(name, book) do
          with {:ok, args} <- map_pay(args, book) do
            {:ok, {:dat, name, args}}
          end
        else
          :error
        end

      _ ->
        :error
    end
  end

  defp as_pay(_, _), do: :error

  defp map_pay(args, book) do
    Enum.reduce_while(args, {:ok, []}, fn arg, {:ok, acc} ->
      case as_pay(arg, book) do
        {:ok, ty} -> {:cont, {:ok, acc ++ [ty]}}
        :error -> {:halt, :error}
      end
    end)
  end

  defp tag_type?(:bit, _book), do: true
  defp tag_type?({:dat, name, _}, book), do: data?(name, book)
  defp tag_type?(_, _), do: false

  defp data?(name, book) do
    Enum.any?(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(head, acc), do: {head, acc}

  defp support(ty, ctx) do
    case support_ty(ty, ctx) do
      :ok -> :ok
      {:error, reason} -> {:error, blame(ctx, reason)}
    end
  end

  defp support_ty(:nat, _ctx), do: :ok
  defp support_ty(:bit, _ctx), do: :ok
  defp support_ty(:unit, _ctx), do: :ok

  defp support_ty({:pair, a, b}, ctx) do
    with :ok <- support_ty(a, ctx), do: support_ty(b, ctx)
  end

  defp support_ty({:rec, fields}, ctx) when is_list(fields) do
    Enum.reduce_while(fields, :ok, fn {_name, ty}, :ok ->
      case support_ty(ty, ctx) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp support_ty({:vec, elem, ix}, ctx) do
    with :ok <- support_ty(elem, ctx) do
      support_ix(ix, ctx, "vector length #{show_ix(ix)}")
    end
  end

  defp support_ty({:dat, name, args}, ctx) when is_binary(name) and is_list(args) do
    decls = Session.payload_decls(ctx.st.book)

    if Map.has_key?(decls, name) do
      Enum.reduce_while(args, :ok, fn ty, :ok ->
        case support_ty(ty, ctx) do
          :ok -> {:cont, :ok}
          {:error, _} = err -> {:halt, err}
        end
      end)
    else
      {:error, "payload #{name} is not supported"}
    end
  end

  defp support_ty(other, _ctx), do: {:error, "payload #{inspect(other)} is not supported"}

  defp support_ix({:lit, n}, _ctx, _what) when is_integer(n) and n >= 0, do: :ok

  defp support_ix({:var, name}, ctx, what) do
    if Map.has_key?(ctx.subst, name), do: :ok, else: {:error, "cannot evaluate #{what}"}
  end

  defp support_ix({:suc, inner}, ctx, what), do: support_ix(inner, ctx, what)
  defp support_ix(_other, _ctx, what), do: {:error, "cannot evaluate #{what}"}

  defp ev_args(args, ctx) do
    Enum.reduce_while(args, {:ok, [], ctx}, fn arg, {:ok, acc, ctx} ->
      case ev_arg(arg, ctx) do
        {:ok, exp} -> {:cont, {:ok, acc ++ [exp], ctx}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp ev_arg({:lit, n}, _ctx) when is_integer(n) and n >= 0, do: {:ok, {:lit, n}}
  defp ev_arg({:lit, n}, ctx), do: {:error, blame(ctx, "cannot evaluate argument #{n}")}

  defp ev_arg({:var, name}, ctx) do
    case Map.get(ctx.subst, name) do
      {:lit, n} ->
        {:ok, {:lit, n}}

      {:var, v} ->
        {:ok, {:var, v}}

      nil ->
        case Session.eval_run(to_string(name), [], ctx.st.book) do
          n when is_integer(n) and n >= 0 -> {:ok, {:lit, n}}
          _ -> {:error, blame(ctx, "cannot evaluate argument #{name}")}
        end
    end
  end

  defp ev_arg({:suc, inner}, ctx) do
    case ev_arg(inner, ctx) do
      {:ok, {:lit, n}} -> {:ok, {:lit, n + 1}}
      {:ok, other} -> {:ok, {:suc, other}}
      {:error, _} = err -> err
    end
  end

  defp ev_arg({:con, name, args} = arg, ctx) do
    with {:ok, args, _ctx} <- ev_args(args, ctx) do
      if Enum.all?(args, &match?({:lit, _}, &1)) do
        vals = Enum.map(args, fn {:lit, n} -> n end)

        case Session.eval_run(name, vals, ctx.st.book) do
          n when is_integer(n) and n >= 0 ->
            {:ok, {:lit, n}}

          _ ->
            {:error, blame(ctx, "cannot evaluate argument #{show_ix(arg)}")}
        end
      else
        {:error, blame(ctx, "cannot evaluate argument #{show_ix(arg)}")}
      end
    end
  end

  defp ev_arg(other, ctx), do: {:error, blame(ctx, "cannot evaluate argument #{show_ix(other)}")}

  defp show_ix({:lit, n}), do: "#{n}"
  defp show_ix({:var, name}), do: "#{name}"
  defp show_ix({:suc, inner}), do: "(suc #{show_ix(inner)})"
  defp show_ix({:con, name, []}), do: "#{name}"

  defp show_ix({:con, name, args}) do
    "(#{name} #{Enum.map_join(args, " ", &show_ix/1)})"
  end

  defp show_ix(other), do: inspect(other)

  defp blame(ctx, reason), do: "#{ctx.file}:#{ctx.line} session #{ctx.name}: #{reason}"

  defp subst_p({:end, step}, _sub), do: {:end, step}
  defp subst_p({:send, step, ty, c}, sub), do: {:send, step, subst_ty(ty, sub), subst_p(c, sub)}
  defp subst_p({:recv, step, ty, c}, sub), do: {:recv, step, subst_ty(ty, sub), subst_p(c, sub)}

  defp subst_p({:dsend, step, name, ty, c}, sub) do
    {:dsend, step, name, subst_ty(ty, sub), subst_p(c, sub)}
  end

  defp subst_p({:drecv, step, name, ty, c}, sub) do
    {:drecv, step, name, subst_ty(ty, sub), subst_p(c, sub)}
  end

  defp subst_p({:esend, step, name, bound, c}, sub) do
    {:esend, step, name, subst_ix(bound, sub), subst_p(c, sub)}
  end

  defp subst_p({:erecv, step, name, bound, c}, sub) do
    {:erecv, step, name, subst_ix(bound, sub), subst_p(c, sub)}
  end

  defp subst_p({:isend, step, name, l, r}, sub) do
    {:isend, step, name, subst_p(l, sub), subst_p(r, sub)}
  end

  defp subst_p({:irecv, step, name, l, r}, sub) do
    {:irecv, step, name, subst_p(l, sub), subst_p(r, sub)}
  end

  defp subst_p({:choose, step, l, r}, sub), do: {:choose, step, subst_p(l, sub), subst_p(r, sub)}
  defp subst_p({:branch, step, l, r}, sub), do: {:branch, step, subst_p(l, sub), subst_p(r, sub)}
  defp subst_p({:rec, name, body}, sub), do: {:rec, name, subst_p(body, sub)}
  defp subst_p({:svar, name}, _sub), do: {:svar, name}

  defp subst_p({:sjump, target, args}, sub),
    do: {:sjump, target, Enum.map(args, &subst_ix(&1, sub))}

  defp subst_p({:case, scrut, arms}, sub) do
    {:case, scrut, Enum.map(arms, fn {tag, proto} -> {tag, subst_p(proto, sub)} end)}
  end

  defp subst_p(other, _sub), do: other

  defp subst_ty({:pair, a, b}, sub), do: {:pair, subst_ty(a, sub), subst_ty(b, sub)}

  defp subst_ty({:rec, fields}, sub) when is_list(fields) do
    {:rec, Enum.map(fields, fn {name, ty} -> {name, subst_ty(ty, sub)} end)}
  end

  defp subst_ty({:vec, elem, ix}, sub), do: {:vec, subst_ty(elem, sub), subst_ix(ix, sub)}

  defp subst_ty({:dat, name, args}, sub) do
    {:dat, name, Enum.map(args, &subst_ty(&1, sub))}
  end

  defp subst_ty(ty, _sub), do: ty

  defp subst_ix({:lit, n}, _sub), do: {:lit, n}

  defp subst_ix({:var, name}, sub) do
    case Map.get(sub, name) do
      nil -> {:var, name}
      exp -> exp
    end
  end

  defp subst_ix({:suc, inner}, sub) do
    case subst_ix(inner, sub) do
      {:lit, n} -> {:lit, n + 1}
      other -> {:suc, other}
    end
  end

  defp subst_ix(other, _sub), do: other

  # A failure arm is not a protocol step. The step string of the receive
  # records the arm the conforming process wrote, so `down` can take it.
  defp fail_tables(book, st) do
    Enum.reduce(book, %{}, fn
      %{kind: :conform, session: session, proc: proc}, acc when not is_nil(proc) ->
        case sess_name(session) do
          name when is_binary(name) ->
            case Map.fetch(st.opened, name) do
              {:ok, %{proto: proto}} -> Map.merge(acc, zip_fail(proto, proc, book, %{}))
              _ -> acc
            end

          _ ->
            acc
        end

      _, acc ->
        acc
    end)
  end

  defp sess_name(name) when is_binary(name), do: name
  defp sess_name({:sess, name, _}) when is_binary(name), do: name
  defp sess_name(_), do: nil

  defp zip_fail(proto, {:on_fail, recv, reason, arm}, book, acc) do
    acc = record_arm(proto, reason, arm, book, acc)
    zip_fail(proto, recv, book, acc)
  end

  defp zip_fail({:recv, _, _, cont}, {:get, _, _, proc}, book, acc),
    do: zip_fail(cont, proc, book, acc)

  defp zip_fail({:drecv, _, _, _, cont}, {:get, _, _, proc}, book, acc),
    do: zip_fail(cont, proc, book, acc)

  defp zip_fail({:erecv, _, _, _, cont}, {:get, _, _, proc}, book, acc),
    do: zip_fail(cont, proc, book, acc)

  defp zip_fail({:send, _, _, cont}, {:put, _, _, proc}, book, acc),
    do: zip_fail(cont, proc, book, acc)

  defp zip_fail({:dsend, _, _, _, cont}, {:put, _, _, proc}, book, acc),
    do: zip_fail(cont, proc, book, acc)

  defp zip_fail({:esend, _, _, _, cont}, {:put, _, _, proc}, book, acc),
    do: zip_fail(cont, proc, book, acc)

  defp zip_fail({:isend, _, _, left, _}, {:put, _, :b0, proc}, book, acc),
    do: zip_fail(left, proc, book, acc)

  defp zip_fail({:isend, _, _, _, right}, {:put, _, :b1, proc}, book, acc),
    do: zip_fail(right, proc, book, acc)

  defp zip_fail({:choose, _, left, _}, {:pick0, proc}, book, acc),
    do: zip_fail(left, proc, book, acc)

  defp zip_fail({:choose, _, _, right}, {:pick1, proc}, book, acc),
    do: zip_fail(right, proc, book, acc)

  defp zip_fail({:branch, _, left, right}, {:cover, p, q}, book, acc) do
    zip_fail(right, q, book, zip_fail(left, p, book, acc))
  end

  defp zip_fail({:irecv, _, _, left, right}, {:iget, _, p, q}, book, acc) do
    zip_fail(right, q, book, zip_fail(left, p, book, acc))
  end

  defp zip_fail({:rec, _, body}, {:rec, _, proc}, book, acc),
    do: zip_fail(body, proc, book, acc)

  defp zip_fail({:case, _, parmas}, {:match, _, arms}, book, acc) do
    Enum.reduce(Enum.zip(arms, parmas), acc, fn {arm, {_tag, proto}}, acc ->
      zip_fail(proto, Session.arm_body(arm), book, acc)
    end)
  end

  defp zip_fail(proto, {:match, _, arms}, book, acc) do
    Enum.reduce(arms, acc, fn arm, acc ->
      zip_fail(proto, Session.arm_body(arm), book, acc)
    end)
  end

  defp zip_fail({:svar, _}, _proc, _book, acc), do: acc
  defp zip_fail({:sjump, _, _}, _proc, _book, acc), do: acc
  defp zip_fail({:end, _}, _proc, _book, acc), do: acc
  defp zip_fail(_proto, _proc, _book, acc), do: acc

  defp record_arm(proto, reason, arm, book, acc) do
    case arm_step(proto) do
      step when is_binary(step) ->
        why = arm_reason(reason)

        ctx =
          case why do
            {_ty, name} when is_atom(name) -> %{name => true}
            _ -> %{}
          end

        Map.put(acc, step, {why, Session.carry_kept(arm, book, ctx)})

      _ ->
        acc
    end
  end

  defp arm_step({:recv, step, _, _}), do: step
  defp arm_step({:drecv, step, _, _, _}), do: step
  defp arm_step({:erecv, step, _, _, _}), do: step
  defp arm_step({:branch, step, _, _}), do: step
  defp arm_step({:irecv, step, _, _, _}), do: step
  defp arm_step(_), do: nil

  defp arm_reason(nil), do: nil
  defp arm_reason({ty, name}) when is_atom(name), do: {ty, name}
  defp arm_reason(_), do: nil

  # ---- source --------------------------------------------------------------

  defp source(module, book, st) do
    runs = close_runs(st.runs, book)
    duals = dual_templates(st)
    names = Emit.elixir_names(book)
    run_src = Emit.emit_private_runs(book, MapSet.to_list(runs))
    codec = repr_source(book, names)
    reprs = repr_names(book)
    api = fsm_api()
    marked? = Enum.any?(book, &Muro.Fail.marked?/1)

    text =
      """
      defmodule #{inspect(module)} do
        @moduledoc false
        # Generated by Muro - a session endpoint is a state machine. The transport stays with the host.

      #{indent(run_src, 2)}

      #{indent(codec, 2)}

      #{indent(interpreter(module, st, names, reprs, duals, mode: :fsm, api: api, priv: "muro_fsm_", marked: marked?), 2)}

      #{indent(hosts(book), 2)}

      #{indent(children(module, st, api), 2)}

      #{indent(global_children(inspect(module), st, api), 2)}

      #{indent(cfam_children(inspect(module), st, api), 2)}
      end
      """

    text =
      case family_source(module, st, api) do
        "" ->
          text

        disp ->
          trimmed = String.trim_trailing(text)

          String.replace_suffix(trimmed, "end", String.trim_trailing(disp) <> "\nend") <>
            "\n"
      end

    text
    |> gate(marked?)
    |> region("choreo", st.globals != [])
    |> region("cfam", st.cfams != [])
    |> region("fsm_host", true)
    |> Code.format_string!()
    |> IO.iodata_to_binary()
    |> Kernel.<>("\n")
  end

  # `#||fail` regions are the may-fail image. A book with no mark drops
  # them before formatting, so the text matches an emitter with no `down`.
  defp gate(src, true), do: strip_marker(src, "fail")

  defp gate(src, false), do: drop_region(src, "fail")

  defp region(src, name, true), do: strip_marker(src, name)
  defp region(src, name, false), do: drop_region(src, name)

  defp drop_region(src, name) do
    Regex.replace(~r/^[ \t]*#\|\|#{name}\n.*?^[ \t]*#\|\|\/#{name}\n/ms, src, "")
  end

  defp strip_marker(src, name) do
    src
    |> String.replace(~r/^[ \t]*#\|\|#{name}\n/m, "")
    |> String.replace(~r/^[ \t]*#\|\|\/#{name}\n/m, "")
  end

  defp repr_source(book, names) do
    case Muro.Repr.elixir(book, names) do
      "" -> ""
      codec -> codec
    end
  end

  defp repr_names(book) do
    book
    |> Enum.filter(&(Map.get(&1, :kind) == :repr))
    |> Enum.map(& &1.name)
  end

  defp close_runs(seeds, book) do
    grow = fn names ->
      Enum.reduce(names, names, fn name, acc ->
        case Enum.find(Emit.run_defs(book), &(&1.name == name)) do
          nil ->
            acc

          dfn ->
            case Ast.to_db(dfn.body) do
              {:ok, body} -> run_refs(body, book, acc)
              _ -> acc
            end
        end
      end)
    end

    fix(seeds, grow)
  end

  defp fix(set, grow) do
    next = grow.(set)
    if MapSet.equal?(next, set), do: set, else: fix(next, grow)
  end

  defp run_refs({:app, _, _} = term, book, acc) do
    {head, args} = spine(term, [])

    acc =
      case head do
        {:def, name} ->
          if run_name?(name, book), do: MapSet.put(acc, name), else: acc

        _ ->
          acc
      end

    Enum.reduce([head | args], acc, &run_refs(&1, book, &2))
  end

  defp run_refs({:def, name}, book, acc) do
    if run_name?(name, book), do: MapSet.put(acc, name), else: acc
  end

  defp run_refs(term, book, acc) when is_tuple(term) do
    term |> Tuple.to_list() |> Enum.reduce(acc, &run_refs(&1, book, &2))
  end

  defp run_refs(term, book, acc) when is_list(term) do
    Enum.reduce(term, acc, &run_refs(&1, book, &2))
  end

  defp run_refs(_, _, acc), do: acc

  defp run_name?(name, book) do
    Emit.run_defs(book) |> Enum.any?(&(&1.name == name)) and
      not Enum.any?(book, fn
        %{kind: :data, ctors: ctors} -> Enum.any?(ctors, &(&1.name == name))
        _ -> false
      end)
  end

  defp dual_templates(st) do
    needed =
      st.opened
      |> Map.values()
      |> Enum.reduce(MapSet.new(), fn entry, acc -> dual_targets(entry.proto, acc) end)

    Map.new(needed, fn name ->
      entry = Map.fetch!(st.opened, name)
      meta = %{file: entry.file, line: entry.line, name: name}
      proto = zip_dual(Session.dual(strip(entry.proto)), entry.proto, meta)
      {name, {entry.params, proto}}
    end)
  end

  defp dual_targets({:sjump, {:dual, name}, _}, acc) when is_binary(name),
    do: MapSet.put(acc, name)

  defp dual_targets({:sjump, _, _}, acc), do: acc
  defp dual_targets({:end, _}, acc), do: acc
  defp dual_targets({:svar, _}, acc), do: acc
  defp dual_targets({:rec, _, body}, acc), do: dual_targets(body, acc)
  defp dual_targets({:send, _, _, c}, acc), do: dual_targets(c, acc)
  defp dual_targets({:recv, _, _, c}, acc), do: dual_targets(c, acc)
  defp dual_targets({:dsend, _, _, _, c}, acc), do: dual_targets(c, acc)
  defp dual_targets({:drecv, _, _, _, c}, acc), do: dual_targets(c, acc)
  defp dual_targets({:esend, _, _, _, c}, acc), do: dual_targets(c, acc)
  defp dual_targets({:erecv, _, _, _, c}, acc), do: dual_targets(c, acc)
  defp dual_targets({:isend, _, _, l, r}, acc), do: dual_targets(r, dual_targets(l, acc))
  defp dual_targets({:irecv, _, _, l, r}, acc), do: dual_targets(r, dual_targets(l, acc))
  defp dual_targets({:choose, _, l, r}, acc), do: dual_targets(r, dual_targets(l, acc))
  defp dual_targets({:branch, _, l, r}, acc), do: dual_targets(r, dual_targets(l, acc))

  defp dual_targets({:case, _, arms}, acc) do
    Enum.reduce(arms, acc, fn {_tag, proto}, acc -> dual_targets(proto, acc) end)
  end

  defp dual_targets(_, acc), do: acc

  defp interpreter(_module, st, names, reprs, duals, opts) do
    mode = Keyword.get(opts, :mode, :fsm)
    api = Keyword.get(opts, :api, fsm_api())
    priv = Keyword.get(opts, :priv, "muro_fsm_")
    marked? = Keyword.get(opts, :marked, false)
    clashes = Keyword.get(opts, :kernel_clashes, [])

    sessions =
      Enum.map(st.sessions, fn sess ->
        entry = Map.fetch!(st.opened, sess.name)
        {sess.name, {entry.params, entry.proto}}
      end)

    ends =
      Map.new(st.sessions, fn sess ->
        entry = Map.fetch!(st.opened, sess.name)
        {sess.name, entry.end_step}
      end)

    decls = Session.payload_decls(st.book)
    safe = safe_maps(decls)
    globals = Enum.map(st.globals, &{&1.name, &1.tree})
    g_ends = Enum.map(st.globals, &{&1.name, &1.end_step})
    cfams = Enum.map(st.cfams, &{&1.name, {&1.plan, &1.preamble}})

    template = """
    @doc false
    def muro_fsm_init(key, args) do
      #||fsm_host
      _ = muro_fsm_host(key)
      #||/fsm_host

      case muro_fsm_nats(key, args) do
        :ok ->
          {params, proto} = Map.fetch!(muro_fsm_templates(), key)
          env = Map.new(Enum.zip(params, args))
          muro_fsm_expose(%{k: key, p: proto, e: env, r: %{}, s: muro_fsm_end(key)})

        {:error, msg} ->
          raise ArgumentError, msg
      end
    end

    @doc false
    def muro_fsm_step(key, dir, state, value) when dir in [:send, :recv] do
      case muro_fsm_prep(key, state) do
        {:ok, st} ->
          case muro_fsm_expose(st) do
            %{p: {:end, step}} -> {:error, {:unexpected, step, :done, value}}
            %{p: {:stuck, step}} -> {:error, {:unexpected, step, :done, value}}
            #||fail
            %{p: {:left, step}} -> {:error, {:unexpected, step, :stop, value}}
            %{p: {:arm, _}} = st -> muro_fsm_arm_step(dir, st, value)
            #||/fail
            st -> muro_fsm_act(dir, st, value)
          end

        :bad ->
          {:error, {:unexpected, muro_fsm_end(key), :done, value}}
      end
    end

    def muro_fsm_step(key, _dir, _state, value) do
      {:error, {:unexpected, muro_fsm_end(key), :done, value}}
    end

    #||fail
    @doc false
    def muro_fsm_down(key, state, reason) do
      shown = muro_fsm_down_value(reason)

      case muro_fsm_prep(key, state) do
        {:ok, st} ->
          case muro_fsm_expose(st) do
            %{p: {:end, step}} ->
              {:error, {:unexpected, step, :done, shown}}

            %{p: {:stuck, step}} ->
              {:error, {:unexpected, step, :done, shown}}

            %{p: {:left, step}} ->
              {:error, {:unexpected, step, :stop, shown}}

            %{p: {:arm, {:fail_at, _recv, need, arm}}} = st ->
              muro_fsm_take_down(st, need, arm, reason)

            st ->
              case muro_fsm_fail_at(st) do
                {need, arm} -> muro_fsm_take_down(st, need, arm, reason)
                :none -> {:error, {:unexpected, st.s, muro_fsm_expect(st), shown}}
              end
          end

        :bad ->
          {:error, {:unexpected, muro_fsm_end(key), :done, shown}}
      end
    end

    #||/fail
    @doc false
    def muro_fsm_done?(key, state) do
      case muro_fsm_prep(key, state) do
        {:ok, st} -> match?(%{p: {:end, _}}, muro_fsm_expose(st))
        :bad -> false
      end
    end

    @doc false
    def muro_fsm_expected(key, state) do
      case muro_fsm_prep(key, state) do
        {:ok, st} -> muro_fsm_expect(muro_fsm_expose(st))
        :bad -> :done
      end
    end

    @doc false
    def muro_fsm_trace(key, args, trace, complete?) when is_list(trace) do
      case muro_fsm_nats(key, args) do
        :ok ->
          muro_fsm_walk(muro_fsm_init(key, args), trace, 0, key, complete?)

        {:error, msg} ->
          raise ArgumentError, msg
      end
    end

    defp muro_fsm_walk(state, [], index, key, true) do
      if muro_fsm_done?(key, state) do
        :ok
      else
        {:error, {index, {:incomplete, muro_fsm_at(state), muro_fsm_expected(key, state)}}}
      end
    end

    defp muro_fsm_walk(_state, [], _index, _key, false), do: :ok

    defp muro_fsm_walk(state, [{dir, value} | rest], index, key, complete?) when dir in [:send, :recv] do
      case muro_fsm_step(key, dir, state, value) do
        {:ok, next} -> muro_fsm_walk(next, rest, index + 1, key, complete?)
        {:error, reason} -> {:error, {index, reason}}
      end
    end

    #||fail
    defp muro_fsm_walk(state, [:down | rest], index, key, complete?) do
      case muro_fsm_down(key, state, nil) do
        {:ok, next} -> muro_fsm_walk(next, rest, index + 1, key, complete?)
        {:error, reason} -> {:error, {index, reason}}
      end
    end

    defp muro_fsm_walk(state, [{:down, value} | rest], index, key, complete?) do
      case muro_fsm_down(key, state, {:reason, value}) do
        {:ok, next} -> muro_fsm_walk(next, rest, index + 1, key, complete?)
        {:error, reason} -> {:error, {index, reason}}
      end
    end

    #||/fail
    defp muro_fsm_walk(state, [other | _rest], index, key, _complete?) do
      {:error, {index, {:unexpected, muro_fsm_at(state), muro_fsm_expected(key, state), other}}}
    end

    defp muro_fsm_at(state) do
      case muro_fsm_expose(state) do
        %{s: step} when is_binary(step) -> step
        _ -> muro_fsm_end(state.k)
      end
    end

    defp muro_fsm_nats(key, args) when is_list(args) do
      case Map.get(muro_fsm_templates(), key) do
        {params, _proto} when length(params) == length(args) ->
          muro_fsm_nat_args(key, args, 1)

        _ ->
          {:error, "session " <> key <> ": check_trace requires args: [...]"}
      end
    end

    defp muro_fsm_nats(key, _args) do
      {:error, "session " <> key <> ": check_trace requires args: [...]"}
    end

    defp muro_fsm_nat_args(_key, [], _i), do: :ok

    defp muro_fsm_nat_args(key, [arg | rest], i) do
      if is_integer(arg) and arg >= 0 do
        muro_fsm_nat_args(key, rest, i + 1)
      else
        {:error, "session " <> key <> ": argument " <> Integer.to_string(i) <> " is not a nat"}
      end
    end

    defp muro_fsm_prep(key, %{k: key, p: _, e: env, r: rec, s: step} = st)
         when is_map(env) and is_map(rec) and is_binary(step) do
      {:ok, st}
    end

    defp muro_fsm_prep(_key, _state), do: :bad

    defp muro_fsm_expose(st), do: muro_fsm_expose(st, [])

    defp muro_fsm_expose(%{p: {:rec, name, body}} = st, seen) do
      muro_fsm_expose(%{st | p: body, r: Map.put(st.r, name, body)}, seen)
    end

    defp muro_fsm_expose(%{p: {:svar, name}} = st, seen) do
      mark = {:svar, name}

      cond do
        mark in seen ->
          %{st | p: {:stuck, st.s}}

        true ->
          case Map.get(st.r, name) do
            nil -> %{st | p: {:stuck, st.s}}
            body -> muro_fsm_expose(%{st | p: body}, [mark | seen])
          end
      end
    end

    defp muro_fsm_expose(%{p: {:sjump, target, args}} = st, seen) do
      mark = {:jump, target, args}

      cond do
        mark in seen ->
          %{st | p: {:stuck, st.s}}

        true ->
          case muro_fsm_enter(target, args, st.e) do
            {:ok, proto, env} ->
              muro_fsm_expose(%{st | p: proto, e: env, r: %{}}, [mark | seen])

            :error ->
              %{st | p: {:stuck, st.s}}
          end
      end
    end

    defp muro_fsm_expose(%{p: {:case, _, _}} = st, _seen), do: %{st | p: {:stuck, st.s}}
    defp muro_fsm_expose(%{p: {:end, step}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:send, step, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:recv, step, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:dsend, step, _, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:drecv, step, _, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:esend, step, _, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:erecv, step, _, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:isend, step, _, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:irecv, step, _, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:choose, step, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:branch, step, _, _}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:stuck, step}} = st, _seen), do: %{st | s: step}
    #||fail
    defp muro_fsm_expose(%{p: {:left, step}} = st, _seen), do: %{st | s: step}
    defp muro_fsm_expose(%{p: {:arm, _}} = st, _seen), do: st
    #||/fail
    defp muro_fsm_expose(st, _seen), do: st

    defp muro_fsm_enter(name, args, env) when is_binary(name) do
      muro_fsm_open(muro_fsm_templates(), name, args, env)
    end

    defp muro_fsm_enter({:dual, name}, args, env) when is_binary(name) do
      muro_fsm_open(muro_fsm_duals(), name, args, env)
    end

    defp muro_fsm_enter(_, _, _), do: :error

    defp muro_fsm_open(table, name, args, env) do
      case Map.get(table, name) do
        {params, proto} ->
          case muro_fsm_vals(args, env) do
            {:ok, vals} when length(vals) == length(params) ->
              {:ok, proto, Map.new(Enum.zip(params, vals))}

            _ ->
              :error
          end

        _ ->
          :error
      end
    end

    defp muro_fsm_vals(args, env) do
      Enum.reduce_while(args, {:ok, []}, fn arg, {:ok, acc} ->
        case muro_fsm_ix(arg, env) do
          {:ok, n} -> {:cont, {:ok, acc ++ [n]}}
          :error -> {:halt, :error}
        end
      end)
    end

    defp muro_fsm_ix({:lit, n}, _env) when is_integer(n) and n >= 0, do: {:ok, n}

    defp muro_fsm_ix({:var, name}, env) do
      case Map.get(env, name) do
        n when is_integer(n) and n >= 0 -> {:ok, n}
        _ -> :error
      end
    end

    defp muro_fsm_ix({:suc, inner}, env) do
      case muro_fsm_ix(inner, env) do
        {:ok, n} -> {:ok, n + 1}
        :error -> :error
      end
    end

    defp muro_fsm_ix(_, _), do: :error

    defp muro_fsm_act(dir, %{p: proto, s: step} = st, value) do
      case {dir, proto} do
        {:send, {:send, ^step, ty, cont}} ->
          muro_fsm_payload_step(st, ty, cont, value, step, nil)

        {:recv, {:recv, ^step, ty, cont}} ->
          muro_fsm_payload_step(st, ty, cont, value, step, nil)

        {:send, {:dsend, ^step, name, ty, cont}} ->
          muro_fsm_payload_step(st, ty, cont, value, step, name)

        {:recv, {:drecv, ^step, name, ty, cont}} ->
          muro_fsm_payload_step(st, ty, cont, value, step, name)

        {:send, {:esend, ^step, name, bound, cont}} ->
          muro_fsm_evidence(st, name, bound, cont, value, step)

        {:recv, {:erecv, ^step, name, bound, cont}} ->
          muro_fsm_evidence(st, name, bound, cont, value, step)

        {:send, {:isend, ^step, name, left, right}} ->
          muro_fsm_index(st, name, left, right, value, step)

        {:recv, {:irecv, ^step, name, left, right}} ->
          muro_fsm_index(st, name, left, right, value, step)

        {:send, {:choose, ^step, left, right}} ->
          muro_fsm_pick(st, left, right, value, step, :send)

        {:recv, {:branch, ^step, left, right}} ->
          muro_fsm_pick(st, left, right, value, step, :recv)

        _ ->
          {:error, {:unexpected, step, muro_fsm_expect(st), value}}
      end
    end

    defp muro_fsm_payload_step(st, ty, cont, value, step, name) do
      case muro_fsm_take(ty, value, st.e) do
        {:ok, wire} ->
          dir = muro_fsm_comm_dir(st.p)
          st = if is_nil(name), do: st, else: %{st | e: Map.put(st.e, name, wire)}
          muro_fsm_continue(%{st | p: cont}, name, value, ty, dir)

        :error ->
          {:error, {:unexpected, step, muro_fsm_expect_ty(st, ty), value}}
      end
    end

    defp muro_fsm_comm_dir({:send, _, _, _}), do: :send
    defp muro_fsm_comm_dir({:dsend, _, _, _, _}), do: :send
    defp muro_fsm_comm_dir(_), do: :recv

    defp muro_fsm_continue(st, name, host_value, ty, dir) do
      case muro_fsm_quiet(st, []) do
        %{p: {:case, scrut, arms}} = st2 ->
          muro_fsm_arm(st2, name, host_value, ty, scrut, arms, dir)

        st2 ->
          {:ok, muro_fsm_expose(st2)}
      end
    end

    defp muro_fsm_quiet(%{p: {:rec, name, body}} = st, seen) do
      muro_fsm_quiet(%{st | p: body, r: Map.put(st.r, name, body)}, seen)
    end

    defp muro_fsm_quiet(%{p: {:svar, name}} = st, seen) do
      mark = {:svar, name}

      cond do
        mark in seen ->
          %{st | p: {:stuck, st.s}}

        true ->
          case Map.get(st.r, name) do
            nil -> %{st | p: {:stuck, st.s}}
            body -> muro_fsm_quiet(%{st | p: body}, [mark | seen])
          end
      end
    end

    defp muro_fsm_quiet(%{p: {:sjump, target, args}} = st, seen) do
      mark = {:jump, target, args}

      cond do
        mark in seen ->
          %{st | p: {:stuck, st.s}}

        true ->
          case muro_fsm_enter(target, args, st.e) do
            {:ok, proto, env} ->
              muro_fsm_quiet(%{st | p: proto, e: env, r: %{}}, [mark | seen])

            :error ->
              %{st | p: {:stuck, st.s}}
          end
      end
    end

    defp muro_fsm_quiet(st, _seen), do: st

    defp muro_fsm_arm(st, name, host_value, ty, scrut, arms, dir) do
      scrut_name =
        case scrut do
          {:name, n} -> n
          {:run, _, _, earlier} when is_list(earlier) -> nil
          {:run, _, n} -> n
          _ -> nil
        end

      expected = muro_fsm_dir_ty(dir, ty, st.e)

      cond do
        scrut_name != name ->
          {:error, {:unexpected, st.s, expected, host_value}}

        true ->
          case muro_fsm_select(scrut, host_value, ty, arms, st) do
            {:ok, proto} -> {:ok, muro_fsm_expose(%{st | p: proto})}
            :error -> {:error, {:unexpected, st.s, expected, host_value}}
          end
      end
    end

    defp muro_fsm_dir_ty(:send, ty, env), do: {:send, muro_fsm_desc(muro_fsm_subst(ty, env))}
    defp muro_fsm_dir_ty(_dir, ty, env), do: {:recv, muro_fsm_desc(muro_fsm_subst(ty, env))}

    # The arm is the constructor of the wire value just stored under the
    # scrutinee, or of the run applied to that value.
    defp muro_fsm_select({:name, name}, _host, ty, arms, st) do
      muro_fsm_by_tag(muro_fsm_result_tag(Map.get(st.e, name), ty), arms)
    end

    defp muro_fsm_select({:run, _, _, earlier}, _, _, _, _) when is_list(earlier), do: :error

    defp muro_fsm_select({:run, fname, name}, _host, ty, arms, st) do
      ty = muro_fsm_subst(ty, st.e)

      case muro_fsm_to_emitted(Map.get(st.e, name), ty) do
        {:ok, arg} ->
          muro_fsm_by_tag(muro_fsm_emitted_arm(muro_fsm_call(fname, arg), arms), arms)

        :error ->
          :error
      end
    end

    defp muro_fsm_select(_, _, _, _, _), do: :error

    defp muro_fsm_by_tag(nil, _arms), do: :error

    defp muro_fsm_by_tag(tag, arms) when is_binary(tag) do
      case Enum.find_value(arms, fn
             {^tag, proto} -> proto
             _ -> nil
           end) do
        nil -> :error
        proto -> {:ok, proto}
      end
    end

    defp muro_fsm_by_tag(_, _), do: :error

    defp muro_fsm_evidence(st, name, bound, cont, value, step) do
      desc = muro_fsm_bound_desc(bound, st.e)

      expected =
        case st.p do
          {:erecv, _, _, _, _} -> {:recv, desc}
          _ -> {:send, desc}
        end

      case muro_fsm_take(:nat, value, st.e) do
        {:ok, n} ->
          case muro_fsm_ix(bound, st.e) do
            {:ok, max} when is_integer(n) and n <= max ->
              {:ok, muro_fsm_expose(%{st | e: Map.put(st.e, name, n), p: cont})}

            _ ->
              {:error, {:unexpected, step, expected, value}}
          end

        _ ->
          {:error, {:unexpected, step, expected, value}}
      end
    end

    defp muro_fsm_index(st, name, left, right, value, step) do
      case value do
        :b0 ->
          {:ok, muro_fsm_expose(%{st | e: Map.put(st.e, name, :b0), p: left})}

        :b1 ->
          {:ok, muro_fsm_expose(%{st | e: Map.put(st.e, name, :b1), p: right})}

        _ ->
          {:error, {:unexpected, step, muro_fsm_expect(st), value}}
      end
    end

    defp muro_fsm_pick(st, left, right, {:pick, bit}, _step, _dir) when bit in [:b0, :b1] do
      cont = if bit == :b0, do: left, else: right
      {:ok, muro_fsm_expose(%{st | p: cont})}
    end

    defp muro_fsm_pick(st, _left, _right, value, step, _dir) do
      {:error, {:unexpected, step, muro_fsm_expect(st), value}}
    end

    #||fail
    defp muro_fsm_down_value(nil), do: :down
    defp muro_fsm_down_value({:reason, value}), do: value

    defp muro_fsm_fail_at(%{s: step}) do
      case Map.get(muro_fsm_fails(), step) do
        {need, arm} -> {need, arm}
        _ -> :none
      end
    end

    defp muro_fsm_take_down(st, nil, arm, nil), do: muro_fsm_apply_arm(st, arm)

    defp muro_fsm_take_down(st, nil, _arm, {:reason, value}) do
      {:error, {:unexpected, st.s, :down, value}}
    end

    defp muro_fsm_take_down(st, {ty, name}, arm, {:reason, value}) when is_atom(name) do
      case muro_fsm_take(ty, value, st.e) do
        {:ok, wire} ->
          muro_fsm_apply_arm(%{st | e: Map.put(st.e, name, wire)}, arm)

        :error ->
          {:error, {:unexpected, st.s, {:down, muro_fsm_desc(muro_fsm_subst(ty, st.e))}, value}}
      end
    end

    defp muro_fsm_take_down(st, {ty, _name}, _arm, nil) do
      {:error, {:unexpected, st.s, {:down, muro_fsm_desc(muro_fsm_subst(ty, st.e))}, :down}}
    end

    defp muro_fsm_apply_arm(st, {:pick, name, arms}) when is_atom(name) do
      muro_fsm_apply_bound(st, name, arms)
    end

    defp muro_fsm_apply_arm(st, {:split, name, arms}) when is_atom(name) do
      muro_fsm_apply_bound(st, name, arms)
    end

    defp muro_fsm_apply_arm(st, :finish) do
      {:ok, muro_fsm_expose(%{st | p: {:end, muro_fsm_end(st.k)}})}
    end

    defp muro_fsm_apply_arm(st, :leave) do
      {:ok, %{st | p: {:left, st.s}}}
    end

    defp muro_fsm_apply_arm(st, skel) do
      {:ok, %{st | p: {:arm, skel}}}
    end

    defp muro_fsm_apply_bound(st, name, arms) do
      case Map.fetch(st.e, name) do
        :error ->
          {:error, {:unexpected, st.s, :down, name}}

        {:ok, value} ->
          case muro_fsm_arm_pick(value, arms) do
            {:ok, next, pairs} ->
              muro_fsm_apply_arm(%{st | e: muro_fsm_store_arm(st.e, pairs)}, next)

            :error ->
              {:error, {:unexpected, st.s, :down, value}}
          end
      end
    end

    defp muro_fsm_store_arm(env, pairs) do
      Enum.reduce(pairs, env, fn
        {:_, _value}, env -> env
        {name, value}, env when is_atom(name) -> Map.put(env, name, value)
        _, env -> env
      end)
    end

    defp muro_fsm_arm_step(dir, %{p: {:arm, {:fail_at, recv, _, _}}} = st, value) do
      muro_fsm_arm_step(dir, %{st | p: {:arm, recv}}, value)
    end

    defp muro_fsm_arm_step(dir, %{p: {:arm, skel}, s: step} = st, value) do
      case {dir, skel} do
        {:send, {:say, raw, next}} ->
          case muro_fsm_arm_value(raw, st.e) do
            {:ok, ^value} ->
              {:ok, muro_fsm_arm_next(st, next)}

            _ ->
              {:error, {:unexpected, step, muro_fsm_arm_expect(skel, st.e), value}}
          end

        {:recv, {:hear, ty, name, next}} ->
          case muro_fsm_take(ty, value, st.e) do
            {:ok, wire} ->
              e = if name == :_, do: st.e, else: Map.put(st.e, name, wire)
              {:ok, muro_fsm_arm_next(%{st | e: e}, next)}

            :error ->
              {:error,
               {:unexpected, step, {:recv, muro_fsm_desc(muro_fsm_subst(ty, st.e))}, value}}
          end

        {:send, {:choose, bit, next}} when value == {:pick, bit} ->
          {:ok, muro_fsm_arm_next(st, next)}

        {:recv, {:offer, left, right}} ->
          case value do
            {:pick, :b0} -> {:ok, muro_fsm_arm_next(st, left)}
            {:pick, :b1} -> {:ok, muro_fsm_arm_next(st, right)}
            _ -> {:error, {:unexpected, step, {:recv_pick, [:b0, :b1]}, value}}
          end

        {:recv, {:index, name, left, right}} ->
          case value do
            bit when bit in [:b0, :b1] ->
              e = if name == :_, do: st.e, else: Map.put(st.e, name, bit)
              next = if bit == :b0, do: left, else: right
              {:ok, muro_fsm_arm_next(%{st | e: e}, next)}

            _ ->
              {:error, {:unexpected, step, {:recv, :bit}, value}}
          end

        _ ->
          {:error, {:unexpected, step, muro_fsm_arm_expect(skel, st.e), value}}
      end
    end

    defp muro_fsm_arm_next(st, :finish) do
      muro_fsm_expose(%{st | p: {:end, muro_fsm_end(st.k)}})
    end

    defp muro_fsm_arm_next(st, :leave), do: %{st | p: {:left, st.s}}
    defp muro_fsm_arm_next(st, {:loop, _, body}), do: %{st | p: {:arm, body}}
    defp muro_fsm_arm_next(st, next), do: %{st | p: {:arm, next}}

    defp muro_fsm_arm_expect({:fail_at, recv, _, _}, env), do: muro_fsm_arm_expect(recv, env)
    defp muro_fsm_arm_expect(:finish, _env), do: :done
    defp muro_fsm_arm_expect(:leave, _env), do: :stop

    defp muro_fsm_arm_expect({:say, raw, _}, env) do
      case muro_fsm_arm_value(raw, env) do
        {:ok, value} -> {:send, muro_fsm_arm_desc(value)}
        :error -> {:send, :nat}
      end
    end

    defp muro_fsm_arm_expect({:hear, ty, _, _}, env) do
      {:recv, muro_fsm_desc(muro_fsm_subst(ty, env))}
    end

    defp muro_fsm_arm_expect({:choose, bit, _}, _env), do: {:send_pick, [bit]}
    defp muro_fsm_arm_expect({:offer, _, _}, _env), do: {:recv_pick, [:b0, :b1]}
    defp muro_fsm_arm_expect({:index, _, _, _}, _env), do: {:recv, :bit}
    defp muro_fsm_arm_expect({:pick, _, _}, _env), do: :stuck
    defp muro_fsm_arm_expect({:split, _, _}, _env), do: :stuck
    defp muro_fsm_arm_expect(_, _), do: :stuck

    defp muro_fsm_arm_value({:var, name}, env) do
      case Map.get(env, name) do
        nil -> :error
        value -> {:ok, value}
      end
    end

    defp muro_fsm_arm_value(value, _env), do: {:ok, value}

    # A constructor arm binds its fields. A split on one of those fields
    # is the nested match. A numeral arm is the decimal spelling. `_`
    # is the arm that remains. `{:ok, next, pairs}` carries the bindings.
    defp muro_fsm_arm_pick(value, arms) do
      fields = muro_fsm_wire_fields(value)
      names = for {:arm, c, _, _} <- arms, is_binary(c), do: c
      tag = muro_fsm_fail_tag(value, names)

      named =
        if is_binary(tag) do
          Enum.find_value(arms, fn
            {:arm, c, _, _} = arm when c == tag -> muro_fsm_open_arm(arm, tag, fields)
            _ -> nil
          end)
        end

      cond do
        named != nil ->
          named

        value == :b0 ->
          case arms do
            [next | _] -> {:ok, muro_fsm_bare_arm(next), []}
            _ -> :error
          end

        value == :b1 ->
          case arms do
            [_, next | _] -> {:ok, muro_fsm_bare_arm(next), []}
            _ -> :error
          end

        true ->
          muro_fsm_positional(value, arms) || muro_fsm_fail_wild(arms, fields)
      end
    end

    defp muro_fsm_fail_tag(value, names) do
      raw =
        cond do
          is_atom(value) -> Atom.to_string(value)
          is_integer(value) and value >= 0 -> Integer.to_string(value)
          is_tuple(value) and tuple_size(value) >= 1 and is_atom(elem(value, 0)) ->
            Atom.to_string(elem(value, 0))

          true ->
            nil
        end

      case raw do
        tag when is_binary(tag) ->
          case muro_fsm_source_ctor(names, tag) do
            {:ok, name} -> name
            :error -> tag
          end

        _ ->
          nil
      end
    end

    # The safe map is `elixir_atom_name` for a constructor whose host
    # atom differs from its source name. The host atom wins when both
    # name this declaration. A label that is itself a constructor stays.
    defp muro_fsm_source_ctor(names, label) when is_binary(label) do
      mapped = Map.get(muro_fsm_safe_to_source(), label, label)

      cond do
        mapped in names -> {:ok, mapped}
        label in names -> {:ok, label}
        true -> :error
      end
    end

    # A positional list is one arm per constructor, in declaration order.
    # The order is on the payload declaration. A named arm does not use it.
    defp muro_fsm_positional(value, arms) when is_list(arms) do
      if muro_fsm_bare_arms(arms) do
        case muro_fsm_fail_tag(value, []) do
          tag when is_binary(tag) ->
            case muro_fsm_order_hit(tag, length(arms)) do
              {_order, _name, i} when is_integer(i) ->
                case Enum.at(arms, i) do
                  nil -> nil
                  arm -> {:ok, muro_fsm_bare_arm(arm), []}
                end

              _ ->
                nil
            end

          _ ->
            nil
        end
      end
    end

    defp muro_fsm_positional(_, _), do: nil

    defp muro_fsm_bare_arms(arms) do
      Enum.all?(arms, fn
        {:arm, ctor, _, _} when is_binary(ctor) -> false
        _ -> true
      end)
    end

    defp muro_fsm_order_hit(tag, n) when is_binary(tag) and is_integer(n) do
      Enum.find_value(Map.values(muro_fsm_decls()), fn
        %{order: order} when is_list(order) and length(order) == n ->
          case muro_fsm_source_ctor(order, tag) do
            {:ok, name} -> {order, name, Enum.find_index(order, &(&1 == name))}
            :error -> nil
          end

        _ ->
          nil
      end)
    end

    defp muro_fsm_fail_wild(arms, fields) do
      Enum.find_value(arms, fn
        {:arm, "_", binders, body} when is_list(binders) and length(binders) == length(fields) ->
          {:ok, body, Enum.zip(binders, fields)}

        _ ->
          nil
      end) || :error
    end

    defp muro_fsm_open_arm({:arm, ctor, binders, {:split, name, inner}}, expected, fields)
         when is_binary(ctor) and is_list(binders) and is_list(fields) and is_atom(name) and
                is_list(inner) do
      pairs = Enum.zip(binders, fields)

      cond do
        ctor != expected ->
          :error

        length(binders) != length(fields) ->
          :error

        true ->
          case List.keyfind(pairs, name, 0) do
            {^name, value} ->
              case muro_fsm_arm_pick(value, inner) do
                {:ok, next, extra} -> {:ok, next, pairs ++ extra}
                :error -> :error
              end

            nil ->
              :error
          end
      end
    end

    defp muro_fsm_open_arm({:arm, ctor, binders, {:pick, name, inner}}, expected, fields)
         when is_binary(ctor) and is_list(binders) and is_atom(name) and is_list(inner) do
      if name in binders do
        muro_fsm_open_arm({:arm, ctor, binders, {:split, name, inner}}, expected, fields)
      else
        cond do
          ctor != expected -> :error
          length(binders) != length(fields) -> :error
          true -> {:ok, {:pick, name, inner}, Enum.zip(binders, fields)}
        end
      end
    end

    defp muro_fsm_open_arm({:arm, ctor, binders, body}, expected, fields)
         when is_binary(ctor) and is_list(binders) and is_list(fields) do
      cond do
        ctor != expected -> :error
        length(binders) != length(fields) -> :error
        true -> {:ok, body, Enum.zip(binders, fields)}
      end
    end

    defp muro_fsm_open_arm(arm, _expected, _fields), do: {:ok, muro_fsm_bare_arm(arm), []}

    defp muro_fsm_bare_arm({:arm, _, _, next}), do: next
    defp muro_fsm_bare_arm(next), do: next

    defp muro_fsm_arm_desc(n) when is_integer(n) and n >= 0, do: :nat
    defp muro_fsm_arm_desc(bit) when bit in [:b0, :b1], do: :bit
    defp muro_fsm_arm_desc(:tt), do: :unit
    defp muro_fsm_arm_desc(_), do: :nat

    #||/fail
    defp muro_fsm_expect(%{p: {:end, _}}), do: :done
    defp muro_fsm_expect(%{p: {:stuck, _}}), do: :done

    defp muro_fsm_expect(%{p: {:send, _, ty, _}, e: env}) do
      {:send, muro_fsm_desc(muro_fsm_subst(ty, env))}
    end

    defp muro_fsm_expect(%{p: {:recv, _, ty, _}, e: env}) do
      {:recv, muro_fsm_desc(muro_fsm_subst(ty, env))}
    end

    defp muro_fsm_expect(%{p: {:dsend, _, _, ty, _}, e: env}) do
      {:send, muro_fsm_desc(muro_fsm_subst(ty, env))}
    end

    defp muro_fsm_expect(%{p: {:drecv, _, _, ty, _}, e: env}) do
      {:recv, muro_fsm_desc(muro_fsm_subst(ty, env))}
    end

    defp muro_fsm_expect(%{p: {:esend, _, _, bound, _}, e: env}) do
      {:send, muro_fsm_bound_desc(bound, env)}
    end

    defp muro_fsm_expect(%{p: {:erecv, _, _, bound, _}, e: env}) do
      {:recv, muro_fsm_bound_desc(bound, env)}
    end

    defp muro_fsm_expect(%{p: {:isend, _, _, _, _}}), do: {:send, :bit}
    defp muro_fsm_expect(%{p: {:irecv, _, _, _, _}}), do: {:recv, :bit}
    defp muro_fsm_expect(%{p: {:choose, _, _, _}}), do: {:send_pick, [:b0, :b1]}
    defp muro_fsm_expect(%{p: {:branch, _, _, _}}), do: {:recv_pick, [:b0, :b1]}
    #||fail
    defp muro_fsm_expect(%{p: {:left, _}}), do: :stop
    defp muro_fsm_expect(%{p: {:arm, skel}, e: env}), do: muro_fsm_arm_expect(skel, env)
    #||/fail
    defp muro_fsm_expect(_), do: :done

    defp muro_fsm_expect_ty(st, ty) do
      case st.p do
        {:send, _, _, _} -> {:send, muro_fsm_desc(muro_fsm_subst(ty, st.e))}
        {:dsend, _, _, _, _} -> {:send, muro_fsm_desc(muro_fsm_subst(ty, st.e))}
        {:esend, _, _, _, _} -> {:send, muro_fsm_desc(muro_fsm_subst(ty, st.e))}
        {:isend, _, _, _, _} -> {:send, :bit}
        _ -> {:recv, muro_fsm_desc(muro_fsm_subst(ty, st.e))}
      end
    end

    defp muro_fsm_bound_desc(bound, env) do
      n =
        case muro_fsm_ix(bound, env) do
          {:ok, n} -> n
          :error -> 0
        end

      inner = {:nat_at_most, n}
      if "Nat" in muro_fsm_reprs(), do: {:repr, inner, "Nat"}, else: inner
    end

    __MURO_TAKE__

    __MURO_FROM_HOST__

    defp muro_fsm_payload?(:nat, n) when is_integer(n) and n >= 0, do: true
    defp muro_fsm_payload?(:bit, bit) when bit in [:b0, :b1], do: true
    defp muro_fsm_payload?(:unit, :tt), do: true
    defp muro_fsm_payload?({:pair, a, b}, {x, y}), do: muro_fsm_payload?(a, x) and muro_fsm_payload?(b, y)

    defp muro_fsm_payload?({:rec, fields}, map) when is_list(fields) and is_map(map) do
      names = Enum.map(fields, fn {name, _} -> name end)

      Enum.sort(Map.keys(map)) == Enum.sort(names) and
        Enum.all?(fields, fn {name, ty} -> muro_fsm_payload?(ty, Map.get(map, name)) end)
    end

    defp muro_fsm_payload?({:vec, elem, {:lit, n}}, list)
         when is_list(list) and is_integer(n) and n >= 0 do
      length(list) == n and Enum.all?(list, &muro_fsm_payload?(elem, &1))
    end

    defp muro_fsm_payload?({:dat, name, args}, value) when is_list(args) do
      case Map.get(muro_fsm_decls(), name) do
        %{np: n, ctors: ctors} when length(args) == n ->
          muro_fsm_dat?(ctors, name, args, value)

        _ ->
          false
      end
    end

    defp muro_fsm_payload?(_, _), do: false

    defp muro_fsm_dat?(ctors, _name, _args, value) when is_atom(value) do
      case muro_fsm_wire_tag(ctors, value) do
        nil -> false
        tag -> Map.get(ctors, tag) == []
      end
    end

    defp muro_fsm_dat?(ctors, dname, args, value) when is_tuple(value) and tuple_size(value) >= 1 do
      fields = muro_fsm_wire_fields(value)

      case muro_fsm_wire_tag(ctors, value) do
        nil ->
          false

        tag ->
          case Map.get(ctors, tag) do
            tmpl when is_list(tmpl) and length(tmpl) == length(fields) ->
              Enum.zip(tmpl, fields)
              |> Enum.all?(fn {field, got} ->
                muro_fsm_payload?(muro_fsm_inst(field, dname, args), got)
              end)

            _ ->
              false
          end
      end
    end

    defp muro_fsm_dat?(_, _, _, _), do: false

    defp muro_fsm_inst({:par, i}, _name, args), do: Enum.at(args, i)

    defp muro_fsm_inst({:pair, a, b}, name, args) do
      {:pair, muro_fsm_inst(a, name, args), muro_fsm_inst(b, name, args)}
    end

    defp muro_fsm_inst({:rec, fields}, name, args) when is_list(fields) do
      {:rec, Enum.map(fields, fn {field, ty} -> {field, muro_fsm_inst(ty, name, args)} end)}
    end

    defp muro_fsm_inst({:vec, elem, ix}, name, args) do
      {:vec, muro_fsm_inst(elem, name, args), ix}
    end

    defp muro_fsm_inst({:self, ts}, name, args) do
      {:dat, name, Enum.map(ts, &muro_fsm_inst(&1, name, args))}
    end

    defp muro_fsm_inst({:dat, name, ts}, dname, args) do
      {:dat, name, Enum.map(ts, &muro_fsm_inst(&1, dname, args))}
    end

    defp muro_fsm_inst(ty, _name, _args), do: ty

    defp muro_fsm_subst({:pair, a, b}, env), do: {:pair, muro_fsm_subst(a, env), muro_fsm_subst(b, env)}

    defp muro_fsm_subst({:rec, fields}, env) when is_list(fields) do
      {:rec, Enum.map(fields, fn {name, ty} -> {name, muro_fsm_subst(ty, env)} end)}
    end

    defp muro_fsm_subst({:vec, elem, ix}, env) do
      {:vec, muro_fsm_subst(elem, env), muro_fsm_subst_ix(ix, env)}
    end

    defp muro_fsm_subst({:dat, name, args}, env) do
      {:dat, name, Enum.map(args, &muro_fsm_subst(&1, env))}
    end

    defp muro_fsm_subst(ty, _env), do: ty

    defp muro_fsm_subst_ix({:var, name}, env) do
      case Map.get(env, name) do
        n when is_integer(n) and n >= 0 -> {:lit, n}
        _ -> {:var, name}
      end
    end

    defp muro_fsm_subst_ix({:suc, inner}, env) do
      case muro_fsm_subst_ix(inner, env) do
        {:lit, n} -> {:lit, n + 1}
        other -> {:suc, other}
      end
    end

    defp muro_fsm_subst_ix(ix, _env), do: ix

    defp muro_fsm_desc(:nat) do
      if "Nat" in muro_fsm_reprs(), do: {:repr, :nat, "Nat"}, else: :nat
    end

    defp muro_fsm_desc(:bit), do: :bit
    defp muro_fsm_desc(:unit), do: :unit
    defp muro_fsm_desc({:pair, a, b}), do: {:pair, muro_fsm_desc(a), muro_fsm_desc(b)}

    defp muro_fsm_desc({:rec, fields}) when is_list(fields) do
      {:record, Enum.map(fields, fn {name, ty} -> {name, muro_fsm_desc(ty)} end)}
    end

    defp muro_fsm_desc({:vec, elem, {:lit, n}}) when is_integer(n) do
      {:vec, muro_fsm_desc(elem), n}
    end

    defp muro_fsm_desc({:vec, elem, _}), do: {:vec, muro_fsm_desc(elem), 0}

    defp muro_fsm_desc({:dat, name, []}) do
      shown = {:data, name, []}
      if name in muro_fsm_reprs(), do: {:repr, shown, name}, else: shown
    end

    defp muro_fsm_desc({:dat, name, args}) when is_list(args) do
      {:data, name, Enum.map(args, &muro_fsm_desc/1)}
    end

    defp muro_fsm_desc(other), do: other

    defp muro_fsm_to_emitted(n, :nat) when is_integer(n) and n >= 0, do: {:ok, n}
    defp muro_fsm_to_emitted(_, :nat), do: :error
    defp muro_fsm_to_emitted(bit, :bit) when bit in [:b0, :b1], do: {:ok, bit}
    defp muro_fsm_to_emitted(:tt, :unit), do: {:ok, :tt}

    defp muro_fsm_to_emitted({x, y}, {:pair, a, b}) do
      case muro_fsm_to_emitted(x, a) do
        {:ok, x} ->
          case muro_fsm_to_emitted(y, b) do
            {:ok, y} -> {:ok, {x, y}}
            other -> other
          end

        other ->
          other
      end
    end

    defp muro_fsm_to_emitted(map, {:rec, fields}) when is_list(fields) and is_map(map) do
      muro_fsm_emit_rec(fields, map, [])
    end

    defp muro_fsm_to_emitted(list, {:vec, elem, _ix}) when is_list(list) do
      muro_fsm_emit_list(list, elem, [])
    end

    defp muro_fsm_to_emitted(value, {:dat, name, args}) when is_list(args) do
      muro_fsm_emit_dat(value, name, args)
    end

    defp muro_fsm_to_emitted(_, _), do: :error

    defp muro_fsm_emit_dat(value, name, args) do
      case Map.get(muro_fsm_decls(), name) do
        %{ctors: ctors} ->
          tag = muro_fsm_wire_tag(ctors, value)
          fields = muro_fsm_wire_fields(value)

          case tag && Map.get(ctors, tag) do
            tmpl when is_list(tmpl) and length(tmpl) == length(fields) ->
              muro_fsm_emit_fields(tmpl, fields, name, args, tag)

            _ ->
              :error
          end

        _ ->
          :error
      end
    end

    defp muro_fsm_emit_rec([], _map, acc), do: {:ok, Map.new(acc)}

    defp muro_fsm_emit_rec([{name, ty} | rest], map, acc) do
      case muro_fsm_to_emitted(Map.get(map, name), ty) do
        {:ok, conv} -> muro_fsm_emit_rec(rest, map, [{name, conv} | acc])
        other -> other
      end
    end

    defp muro_fsm_emit_list([], _elem, acc), do: {:ok, :lists.reverse(acc)}

    defp muro_fsm_emit_list([item | rest], elem, acc) do
      case muro_fsm_to_emitted(item, elem) do
        {:ok, conv} -> muro_fsm_emit_list(rest, elem, [conv | acc])
        other -> other
      end
    end

    defp muro_fsm_emit_fields(tmpl, fields, dname, args, tag) do
      zipped = Enum.zip(tmpl, fields)

      Enum.reduce_while(zipped, {:ok, []}, fn {field, got}, {:ok, acc} ->
        case muro_fsm_to_emitted(got, muro_fsm_inst(field, dname, args)) do
          {:ok, conv} -> {:cont, {:ok, acc ++ [conv]}}
          other -> {:halt, other}
        end
      end)
      |> case do
        {:ok, conv} -> {:ok, muro_fsm_pack(tag, conv, :emitted)}
        other -> other
      end
    end

    __MURO_FROM_EMITTED__

    defp muro_fsm_tag(value) when is_atom(value), do: Atom.to_string(value)

    defp muro_fsm_tag(value) when is_tuple(value) and tuple_size(value) >= 1 do
      tag = elem(value, 0)
      if is_atom(tag), do: Atom.to_string(tag), else: nil
    end

    defp muro_fsm_tag(_), do: nil

    # Host boundary only. The safe map is `elixir_atom_name` for a
    # constructor whose host atom differs from its source name. Prefer
    # that source name when it is a constructor of THIS declaration,
    # otherwise the raw spelling when that spelling is one. Do not call
    # this on a stored source tag. The source name `muro__iszdon` is the
    # host atom of `is-on`, so a second pass would select `is-on`.
    defp muro_fsm_source_tag(ctors, value) when is_map(ctors) do
      case muro_fsm_tag(value) do
        nil ->
          nil

        raw ->
          mapped = Map.get(muro_fsm_safe_to_source(), raw, raw)

          cond do
            Map.has_key?(ctors, mapped) -> mapped
            Map.has_key?(ctors, raw) -> raw
            true -> nil
          end
      end
    end

    # A stored tag is already the source constructor. The atom's name is
    # that constructor. The safe map is not consulted.
    defp muro_fsm_wire_tag(ctors, value) when is_map(ctors) do
      case muro_fsm_tag(value) do
        nil -> nil
        raw -> if Map.has_key?(ctors, raw), do: raw, else: nil
      end
    end

    defp muro_fsm_wire(tag, []), do: String.to_atom(tag)

    defp muro_fsm_wire(tag, fields) when is_list(fields) do
      List.to_tuple([String.to_atom(tag) | fields])
    end

    # A run returns a host atom. Decode it once, against this case's arms.
    defp muro_fsm_emitted_arm(value, arms) when is_list(arms) do
      case muro_fsm_tag(value) do
        nil ->
          nil

        raw ->
          mapped = Map.get(muro_fsm_safe_to_source(), raw, raw)
          names = Enum.map(arms, fn {tag, _} -> tag end)

          cond do
            mapped in names -> mapped
            raw in names -> raw
            true -> nil
          end
      end
    end

    defp muro_fsm_wire_fields(value) when is_atom(value), do: []

    defp muro_fsm_wire_fields(value) when is_tuple(value) and tuple_size(value) >= 1 do
      [_tag | fields] = Tuple.to_list(value)
      fields
    end

    defp muro_fsm_wire_fields(_), do: []

    # The environment holds a source tag. This does not decode a host atom.
    defp muro_fsm_result_tag(value, {:dat, name, _args}) when is_binary(name) do
      case Map.get(muro_fsm_decls(), name) do
        %{ctors: ctors} when is_map(ctors) -> muro_fsm_wire_tag(ctors, value)
        _ -> nil
      end
    end

    defp muro_fsm_result_tag(bit, :bit) when bit in [:b0, :b1], do: Atom.to_string(bit)
    defp muro_fsm_result_tag(_value, _ty), do: nil

    defp muro_fsm_pack(tag, [], :emitted) do
      String.to_atom(Map.get(muro_fsm_source_to_safe(), tag, tag))
    end

    defp muro_fsm_pack(tag, fields, :emitted) do
      atom = String.to_atom(Map.get(muro_fsm_source_to_safe(), tag, tag))
      List.to_tuple([atom | fields])
    end

    __MURO_CALLS__

    defp muro_fsm_templates, do: __MURO_TEMPLATES__

    #||fail
    # An empty literal map makes Map.get always return nil.
    defp muro_fsm_fails, do: :maps.from_list(__MURO_FAILS__)

    #||/fail
    defp muro_fsm_duals, do: __MURO_DUALS__

    defp muro_fsm_ends, do: __MURO_ENDS__

    defp muro_fsm_end(key), do: Map.get(muro_fsm_ends(), key, "")

    # An empty literal map makes Map.get always return its default.
    defp muro_fsm_decls, do: :maps.from_list(__MURO_DECLS__)

    defp muro_fsm_reprs, do: __MURO_REPRS__

    #||choreo
    # A choreography is one global tree. The state is the rest of it.
    # The next event is the next interaction in the written order.
    defp muro_fsm_globals, do: :maps.from_list(__MURO_GLOBALS__)

    defp muro_fsm_g_ends, do: :maps.from_list(__MURO_G_ENDS__)

    defp muro_fsm_g_end(key), do: Map.get(muro_fsm_g_ends(), key, "")

    @doc false
    def muro_fsm_g_init(key), do: %{k: key, g: Map.fetch!(muro_fsm_globals(), key)}

    @doc false
    def muro_fsm_g_step(key, state, event) do
      case muro_fsm_g_prep(key, state) do
        {:ok, g} -> muro_fsm_g_take(key, g, event)
        :bad -> {:error, {:unexpected, muro_fsm_g_end(key), :done, event}}
      end
    end

    @doc false
    def muro_fsm_g_done?(key, state) do
      match?({:ok, {:end, _}}, muro_fsm_g_prep(key, state))
    end

    @doc false
    def muro_fsm_g_expected(key, state) do
      case muro_fsm_g_prep(key, state) do
        {:ok, g} -> muro_fsm_g_expect(g)
        :bad -> :done
      end
    end

    @doc false
    def muro_fsm_g_trace(key, trace, complete?) when is_list(trace) do
      muro_fsm_g_walk(key, muro_fsm_g_init(key), trace, 0, complete?)
    end

    def muro_fsm_g_trace(_key, other, _complete?), do: {:error, {:trace, other}}

    defp muro_fsm_g_walk(key, state, [], index, true) do
      case muro_fsm_g_prep(key, state) do
        {:ok, {:end, _}} -> :ok
        {:ok, g} -> {:error, {index, {:incomplete, elem(g, 1), muro_fsm_g_expect(g)}}}
        :bad -> {:error, {index, {:incomplete, muro_fsm_g_end(key), :done}}}
      end
    end

    defp muro_fsm_g_walk(_key, _state, [], _index, false), do: :ok

    defp muro_fsm_g_walk(key, state, [event | rest], index, complete?) do
      case muro_fsm_g_step(key, state, event) do
        {:ok, next} -> muro_fsm_g_walk(key, next, rest, index + 1, complete?)
        {:error, reason} -> {:error, {index, reason}}
      end
    end

    defp muro_fsm_g_prep(key, %{k: key, g: g} = state) when map_size(state) == 2 do
      if muro_fsm_g_node?(g), do: {:ok, g}, else: :bad
    end

    defp muro_fsm_g_prep(_key, _state), do: :bad

    defp muro_fsm_g_node?({:end, step}) when is_binary(step), do: true

    defp muro_fsm_g_node?({:msg, step, a, b, l, _ty, _cont})
         when is_binary(step) and is_atom(a) and is_atom(b) and is_atom(l),
         do: true

    defp muro_fsm_g_node?({:pick, step, p, [_, _ | _]}) when is_binary(step) and is_atom(p),
      do: true

    defp muro_fsm_g_node?(_), do: false

    defp muro_fsm_g_take(_key, {:end, step}, event), do: {:error, {:unexpected, step, :done, event}}

    defp muro_fsm_g_take(key, {:msg, step, a, b, l, ty, cont} = g, event) do
      with {^a, ^b, ^l, value} <- muro_fsm_g_message(event),
           {:ok, _wire} <- muro_fsm_take(ty, value, %{}) do
        {:ok, %{k: key, g: cont}}
      else
        _ -> {:error, {:unexpected, step, muro_fsm_g_expect(g), event}}
      end
    end

    defp muro_fsm_g_take(key, {:pick, step, p, arms} = g, event) do
      with {^p, label} <- event,
           {_, next} <- List.keyfind(arms, label, 0) do
        {:ok, %{k: key, g: next}}
      else
        _ -> {:error, {:unexpected, step, muro_fsm_g_expect(g), event}}
      end
    end

    defp muro_fsm_g_message({a, b, l}), do: {a, b, l, :tt}
    defp muro_fsm_g_message({a, b, l, value}), do: {a, b, l, value}
    defp muro_fsm_g_message(_), do: :none

    defp muro_fsm_g_expect({:end, _}), do: :done
    defp muro_fsm_g_expect({:msg, _, a, b, l, ty, _}), do: {:message, a, b, l, muro_fsm_desc(ty)}

    defp muro_fsm_g_expect({:pick, _, p, arms}) do
      {:choose, p, Enum.map(arms, fn {label, _} -> label end)}
    end

    #||/choreo

    #||cfam
    # A family of a choreography is one tree per key. The shared preamble
    # is stepped once, before any key. A key that has not stepped is at
    # the end of the preamble. The state is the rest of the preamble and
    # the rest of each key's tree.
    defp muro_fsm_cfams, do: :maps.from_list(__MURO_CFAMS__)

    defp muro_fsm_cf_plan(fam), do: elem(Map.fetch!(muro_fsm_cfams(), fam), 0)

    @doc false
    def muro_fsm_cf_init(fam) do
      %{f: fam, s: Map.fetch!(muro_fsm_globals(), muro_fsm_cf_plan(fam)), k: %{}}
    end

    @doc false
    def muro_fsm_cf_shared(fam, state, event) do
      case muro_fsm_cf_prep(fam, state) do
        {:ok, plan, pre, s, keys} ->
          if muro_fsm_cf_pre?(pre, s) do
            case muro_fsm_g_take(plan, s, event) do
              {:ok, %{g: next}} -> {:ok, %{f: fam, s: next, k: keys}}
              {:error, _} = err -> err
            end
          else
            {:error, {:unexpected, elem(s, 1), :done, event}}
          end

        :bad ->
          {:error, {:unexpected, muro_fsm_g_end(muro_fsm_cf_plan(fam)), :done, event}}
      end
    end

    @doc false
    def muro_fsm_cf_step(fam, state, key, event) do
      case muro_fsm_cf_at(fam, state, key) do
        {:ok, plan, s, keys, g} ->
          case muro_fsm_g_take(plan, g, event) do
            {:ok, %{g: next}} -> {:ok, %{f: fam, s: s, k: Map.put(keys, key, next)}}
            {:error, reason} -> {:error, {:key, key, reason}}
          end

        {:preamble, s} ->
          {:error, {:key, key, {:preamble, elem(s, 1), muro_fsm_g_expect(s), event}}}

        :bad ->
          plan = muro_fsm_cf_plan(fam)
          {:error, {:key, key, {:unexpected, muro_fsm_g_end(plan), :done, event}}}
      end
    end

    @doc false
    def muro_fsm_cf_expected_shared(fam, state) do
      case muro_fsm_cf_prep(fam, state) do
        {:ok, _plan, pre, s, _keys} ->
          if muro_fsm_cf_pre?(pre, s), do: muro_fsm_g_expect(s), else: :done

        :bad ->
          :done
      end
    end

    @doc false
    def muro_fsm_cf_expected(fam, state, key) do
      case muro_fsm_cf_at(fam, state, key) do
        {:ok, _plan, _s, _keys, g} -> muro_fsm_g_expect(g)
        {:preamble, s} -> {:shared, muro_fsm_g_expect(s)}
        :bad -> :done
      end
    end

    @doc false
    def muro_fsm_cf_done?(fam, state, key) do
      match?({:ok, _, _, _, {:end, _}}, muro_fsm_cf_at(fam, state, key))
    end

    @doc false
    def muro_fsm_cf_keys(fam, state) do
      case muro_fsm_cf_prep(fam, state) do
        {:ok, _plan, _pre, _s, keys} -> Enum.sort(Map.keys(keys))
        :bad -> []
      end
    end

    @doc false
    def muro_fsm_cf_trace(fam, trace, complete?) when is_list(trace) do
      muro_fsm_cf_walk(fam, muro_fsm_cf_init(fam), trace, 0, complete?)
    end

    def muro_fsm_cf_trace(_fam, other, _complete?), do: {:error, {:trace, other}}

    defp muro_fsm_cf_walk(fam, state, [], index, true) do
      case muro_fsm_cf_open(fam, state) do
        nil -> :ok
        open -> {:error, {index, open}}
      end
    end

    defp muro_fsm_cf_walk(_fam, _state, [], _index, false), do: :ok

    defp muro_fsm_cf_walk(fam, state, [event | rest], index, complete?) do
      result =
        case event do
          {:shared, ev} -> muro_fsm_cf_shared(fam, state, ev)
          {:key, key, ev} -> muro_fsm_cf_step(fam, state, key, ev)
          other -> {:error, {:event, other}}
        end

      case result do
        {:ok, next} -> muro_fsm_cf_walk(fam, next, rest, index + 1, complete?)
        {:error, reason} -> {:error, {index, reason}}
      end
    end

    # The first part of the run that has not reached its end: the
    # preamble, then each key that has stepped, in key order.
    defp muro_fsm_cf_open(fam, state) do
      {:ok, _plan, pre, s, keys} = muro_fsm_cf_prep(fam, state)

      if muro_fsm_cf_pre?(pre, s) do
        {:incomplete, :shared, elem(s, 1), muro_fsm_g_expect(s)}
      else
        keys
        |> Enum.sort()
        |> Enum.find_value(fn
          {_key, {:end, _}} -> nil
          {key, g} -> {:incomplete, {:key, key}, elem(g, 1), muro_fsm_g_expect(g)}
        end)
      end
    end

    defp muro_fsm_cf_at(fam, state, key) do
      case muro_fsm_cf_prep(fam, state) do
        {:ok, plan, pre, s, keys} ->
          g = Map.get(keys, key, s)

          cond do
            muro_fsm_cf_pre?(pre, s) -> {:preamble, s}
            muro_fsm_g_node?(g) -> {:ok, plan, s, keys, g}
            true -> :bad
          end

        :bad ->
          :bad
      end
    end

    defp muro_fsm_cf_prep(fam, %{f: fam, s: s, k: keys} = state)
         when map_size(state) == 3 and is_map(keys) do
      case Map.fetch(muro_fsm_cfams(), fam) do
        {:ok, {plan, pre}} -> if muro_fsm_g_node?(s), do: {:ok, plan, pre, s, keys}, else: :bad
        :error -> :bad
      end
    end

    defp muro_fsm_cf_prep(_fam, _state), do: :bad

    defp muro_fsm_cf_pre?(pre, g), do: :lists.member(elem(g, 1), pre)

    #||/cfam

    defp muro_fsm_source_to_safe, do: :maps.from_list(__MURO_SOURCE_TO_SAFE__)

    defp muro_fsm_safe_to_source, do: :maps.from_list(__MURO_SAFE_TO_SOURCE__)

    # One host decode, at this boundary. The result is a source tag.
    # `muro_fsm_payload?` and `muro_fsm_to_emitted` read that tag and do
    # not decode it again.
    __MURO_ADMIT_NAT__
    defp muro_fsm_admit(:bit, bit) when bit in [:b0, :b1], do: {:ok, bit}
    defp muro_fsm_admit(:bit, _), do: :error
    defp muro_fsm_admit(:unit, :tt), do: {:ok, :tt}
    defp muro_fsm_admit(:unit, _), do: :error

    defp muro_fsm_admit({:pair, a, b}, {x, y}) do
      case muro_fsm_from_host(a, x) do
        {:ok, x} ->
          case muro_fsm_from_host(b, y) do
            {:ok, y} -> {:ok, {x, y}}
            :error -> :error
          end

        :error ->
          :error
      end
    end

    defp muro_fsm_admit({:rec, fields}, map) when is_list(fields) and is_map(map) do
      muro_fsm_host_rec(fields, map, [])
    end

    defp muro_fsm_admit({:vec, elem, _ix}, list) when is_list(list) do
      muro_fsm_host_list(list, elem, [])
    end

    defp muro_fsm_admit({:dat, name, args}, value) when is_binary(name) and is_list(args) do
      muro_fsm_host_dat(name, args, value)
    end

    defp muro_fsm_admit(_ty, value), do: {:ok, value}

    defp muro_fsm_host_list([], _elem, acc), do: {:ok, :lists.reverse(acc)}

    defp muro_fsm_host_list([item | rest], elem, acc) do
      case muro_fsm_from_host(elem, item) do
        {:ok, wire} -> muro_fsm_host_list(rest, elem, [wire | acc])
        :error -> :error
      end
    end

    defp muro_fsm_host_rec([], _map, acc), do: {:ok, Map.new(acc)}

    defp muro_fsm_host_rec([{name, ty} | rest], map, acc) do
      case muro_fsm_from_host(ty, Map.get(map, name)) do
        {:ok, wire} -> muro_fsm_host_rec(rest, map, [{name, wire} | acc])
        :error -> :error
      end
    end

    defp muro_fsm_host_dat(name, args, value) do
      case Map.get(muro_fsm_decls(), name) do
        %{ctors: ctors} ->
          tag = muro_fsm_source_tag(ctors, value)
          fields = muro_fsm_wire_fields(value)

          case tag && Map.get(ctors, tag) do
            tmpl when is_list(tmpl) and length(tmpl) == length(fields) ->
              muro_fsm_host_fields(tmpl, fields, name, args, tag, [])

            _ ->
              :error
          end

        _ ->
          :error
      end
    end

    defp muro_fsm_host_fields([], _fields, _dname, _args, tag, acc) do
      {:ok, muro_fsm_wire(tag, :lists.reverse(acc))}
    end

    defp muro_fsm_host_fields([field | tmpl], [got | fields], dname, args, tag, acc) do
      ty = muro_fsm_inst(field, dname, args)

      case muro_fsm_from_host(ty, got) do
        {:ok, wire} -> muro_fsm_host_fields(tmpl, fields, dname, args, tag, [wire | acc])
        :error -> :error
      end
    end
    """

    template =
      template
      |> gate(marked?)
      |> region("choreo", st.globals != [])
      |> region("cfam", st.cfams != [])
      |> region("fsm_host", mode == :fsm)
      |> rewrite_fixed(mode, api, priv, clashes)

    replacements = [
      {"__MURO_TAKE__", rewrite_fixed(take_fun(reprs), mode, api, priv, clashes)},
      {"__MURO_FROM_HOST__", from_host_rendered(reprs, mode, api, priv, clashes)},
      {"__MURO_FROM_EMITTED__", rewrite_fixed(from_emitted(reprs), mode, api, priv, clashes)},
      {"__MURO_ADMIT_NAT__", rewrite_fixed(admit_nat(reprs), mode, api, priv, clashes)},
      {"__MURO_CALLS__", calls(st, names, priv)},
      {"__MURO_TEMPLATES__", table(Map.new(sessions))},
      {"__MURO_FAILS__", lit(Enum.sort(Map.to_list(fail_tables(st.book, st))))},
      {"__MURO_DUALS__", lit(duals)},
      {"__MURO_ENDS__", table(ends)},
      {"__MURO_DECLS__", lit(Enum.sort(Map.to_list(decls)))},
      {"__MURO_REPRS__", lit(reprs)},
      {"__MURO_GLOBALS__", lit(Enum.sort(globals))},
      {"__MURO_G_ENDS__", lit(Enum.sort(g_ends))},
      {"__MURO_CFAMS__", lit(Enum.sort(cfams))},
      {"__MURO_SOURCE_TO_SAFE__", lit(Enum.sort(Map.to_list(safe.to)))},
      {"__MURO_SAFE_TO_SOURCE__", lit(Enum.sort(Map.to_list(safe.from)))}
    ]

    Enum.reduce(replacements, template, fn {marker, value}, acc ->
      String.replace(acc, marker, value)
    end)
  end

  defp rewrite_fixed(src, :fsm, _api, _priv, _clashes), do: src

  defp rewrite_fixed(src, :elixir, api, priv, clashes) do
    src
    |> rename_order_idents(api, priv)
    |> qualify_kernel_clashes(clashes)
  end

  defp rename_order_idents(src, api, priv) do
    Regex.replace(~r/\bmuro_fsm_([a-z0-9_]+[?!]?)/, src, fn _whole, rest ->
      case Map.fetch(api, rest) do
        {:ok, name} -> name
        :error -> priv <> rest
      end
    end)
  end

  @kernel_guard_funs ~w(
    elem is_atom is_binary is_integer is_list is_map is_nil is_tuple
    length map_size tuple_size
  )a

  defp qualify_kernel_clashes(src, []), do: src

  defp qualify_kernel_clashes(src, clashes) do
    names = MapSet.new(clashes, &elem(&1, 0))

    src =
      Enum.reduce(@kernel_guard_funs, src, fn fun, acc ->
        if MapSet.member?(names, fun) do
          Regex.replace(~r/(?<!\.)\b#{fun}\(/, acc, "Kernel.#{fun}(")
        else
          acc
        end
      end)

    src =
      if MapSet.member?(names, :raise) do
        Regex.replace(~r/(?<!\.)\braise ArgumentError, /, src, "Kernel.raise ArgumentError, ")
      else
        src
      end

    if {:if, 2} in clashes do
      Regex.replace(~r/(?<!\.)\bif /, src, "Kernel.if ")
    else
      src
    end
  end

  defp from_host_rendered(reprs, :fsm, _api, _priv, _clashes), do: from_host(reprs)

  defp from_host_rendered([], :elixir, api, priv, clashes) do
    rewrite_fixed(from_host([]), :elixir, api, priv, clashes)
  end

  defp from_host_rendered(reprs, :elixir, api, priv, clashes) do
    clauses =
      Enum.map(reprs, fn name ->
        fun = "decode_" <> snake(name)

        from_host_clause(name)
        |> rewrite_fixed(:elixir, api, priv, clashes)
        |> String.replace("__MURO_REPR_FUN__", fun)
        |> String.replace("__MURO_REPR_NAME__", inspect(name))
      end)

    fallback = rewrite_fixed(from_host([]), :elixir, api, priv, clashes)

    "# This is the only place that knows decode_<type>/1 returns {:ok, value, table}.\n" <>
      "# A type with no repr is admitted below: one host decode, then a source tag.\n" <>
      Enum.join(clauses, "\n") <> "\n" <> fallback
  end

  defp from_host_clause("Nat") do
    """
    defp muro_fsm_from_host(:nat, value) do
      case __MURO_REPR_FUN__(value) do
        {:ok, decoded, _table} ->
          case muro_fsm_from_emitted(decoded, :nat) do
            {:ok, wire} -> {:ok, wire}
            _ -> :error
          end

        _ ->
          :error
      end
    end
    """
  end

  defp from_host_clause(_name) do
    """
    defp muro_fsm_from_host({:dat, __MURO_REPR_NAME__, []}, value) do
      case __MURO_REPR_FUN__(value) do
        {:ok, decoded, _table} ->
          case muro_fsm_from_emitted(decoded, {:dat, __MURO_REPR_NAME__, []}) do
            {:ok, wire} -> {:ok, wire}
            _ -> :error
          end

        _ ->
          :error
      end
    end
    """
  end

  defp take_fun(_reprs) do
    """
    defp muro_fsm_take(ty, value, env) do
      ty = muro_fsm_subst(ty, env)

      case muro_fsm_from_host(ty, value) do
        {:ok, wire} -> if muro_fsm_payload?(ty, wire), do: {:ok, wire}, else: :error
        _ -> :error
      end
    end
    """
  end

  # The only generated function that matches decode's `{:ok, decoded, table}`
  # is `muro_fsm_from_host/2`. A book with no repr still decodes a host
  # tag once, in `muro_fsm_admit`. The table is dropped.
  #
  # When Nat has a repr, `from_host` handles `:nat` and does not call
  # `admit` with it. Emitting those clauses anyway is a dead clause on
  # Elixir 1.20.
  defp admit_nat(reprs) do
    if "Nat" in reprs do
      ""
    else
      """
      defp muro_fsm_admit(:nat, n) when is_integer(n) and n >= 0, do: {:ok, n}
      defp muro_fsm_admit(:nat, _), do: :error
      """
    end
  end

  defp from_host([]) do
    """
    defp muro_fsm_from_host(ty, value), do: muro_fsm_admit(ty, value)
    """
  end

  defp from_host(reprs) do
    clauses =
      Enum.map(reprs, fn name ->
        fun = "decode_" <> snake(name)

        cond do
          name == "Nat" ->
            """
            defp muro_fsm_from_host(:nat, value) do
              case #{fun}(value) do
                {:ok, decoded, _table} ->
                  case muro_fsm_from_emitted(decoded, :nat) do
                    {:ok, wire} -> {:ok, wire}
                    _ -> :error
                  end

                _ ->
                  :error
              end
            end
            """

          true ->
            """
            defp muro_fsm_from_host({:dat, #{inspect(name)}, []}, value) do
              case #{fun}(value) do
                {:ok, decoded, _table} ->
                  case muro_fsm_from_emitted(decoded, {:dat, #{inspect(name)}, []}) do
                    {:ok, wire} -> {:ok, wire}
                    _ -> :error
                  end

                _ ->
                  :error
              end
            end
            """
        end
      end)

    """
    # This is the only place that knows decode_<type>/1 returns {:ok, value, table}.
    # A type with no repr is admitted below: one host decode, then a source tag.
    #{Enum.join(clauses, "\n")}
    defp muro_fsm_from_host(ty, value), do: muro_fsm_admit(ty, value)
    """
  end

  defp from_emitted([]), do: ""

  defp from_emitted(_reprs) do
    """
    defp muro_fsm_from_emitted(n, :nat) when is_integer(n) and n >= 0, do: {:ok, n}
    defp muro_fsm_from_emitted(_, :nat), do: :error
    defp muro_fsm_from_emitted(bit, :bit) when bit in [:b0, :b1], do: {:ok, bit}
    defp muro_fsm_from_emitted(:tt, :unit), do: {:ok, :tt}

    defp muro_fsm_from_emitted({x, y}, {:pair, a, b}) do
      case muro_fsm_from_emitted(x, a) do
        {:ok, x} ->
          case muro_fsm_from_emitted(y, b) do
            {:ok, y} -> {:ok, {x, y}}
            _ -> :error
          end

        _ ->
          :error
      end
    end

    defp muro_fsm_from_emitted(map, {:rec, fields}) when is_list(fields) and is_map(map) do
      muro_fsm_unemit_rec(fields, map, [])
    end

    defp muro_fsm_from_emitted(list, {:vec, elem, _ix}) when is_list(list) do
      muro_fsm_unemit_list(list, elem, [])
    end

    defp muro_fsm_from_emitted(value, {:dat, name, args}) when is_list(args) do
      case Map.get(muro_fsm_decls(), name) do
        %{ctors: ctors} ->
          tag = muro_fsm_source_tag(ctors, value)
          fields = muro_fsm_wire_fields(value)

          case tag && Map.get(ctors, tag) do
            tmpl when is_list(tmpl) and length(tmpl) == length(fields) ->
              muro_fsm_unemit(tmpl, fields, name, args, tag, [])

            _ ->
              :error
          end

        _ ->
          :error
      end
    end

    defp muro_fsm_from_emitted(_, _), do: :error

    defp muro_fsm_unemit_rec([], _map, acc), do: {:ok, Map.new(acc)}

    defp muro_fsm_unemit_rec([{name, ty} | rest], map, acc) do
      case muro_fsm_from_emitted(Map.get(map, name), ty) do
        {:ok, wire} -> muro_fsm_unemit_rec(rest, map, [{name, wire} | acc])
        _ -> :error
      end
    end

    defp muro_fsm_unemit_list([], _elem, acc), do: {:ok, :lists.reverse(acc)}

    defp muro_fsm_unemit_list([item | rest], elem, acc) do
      case muro_fsm_from_emitted(item, elem) do
        {:ok, wire} -> muro_fsm_unemit_list(rest, elem, [wire | acc])
        _ -> :error
      end
    end

    defp muro_fsm_unemit([], _fields, _dname, _args, tag, acc) do
      {:ok, muro_fsm_wire(tag, :lists.reverse(acc))}
    end

    defp muro_fsm_unemit([field | tmpl], [got | fields], dname, args, tag, acc) do
      ty = muro_fsm_inst(field, dname, args)

      case muro_fsm_from_emitted(got, ty) do
        {:ok, wire} -> muro_fsm_unemit(tmpl, fields, dname, args, tag, [wire | acc])
        _ -> :error
      end
    end
    """
  end

  # `to` is source constructor → host atom, and `from` is the inverse.
  # Both are `elixir_atom_name/1`. A pair is stored only when the two
  # spellings differ, so an unescaped constructor is the identity.
  defp safe_maps(decls) do
    pairs =
      Enum.flat_map(decls, fn {_name, %{ctors: ctors}} ->
        Enum.flat_map(ctors, fn {ctor, _fields} ->
          safe = Emit.elixir_atom_name(ctor)

          if safe == ctor, do: [], else: [{ctor, safe}]
        end)
      end)

    %{
      to: Map.new(pairs),
      from: Map.new(pairs, fn {ctor, safe} -> {safe, ctor} end)
    }
  end

  defp calls(st, names, priv) do
    clauses =
      st.results
      |> Enum.sort_by(fn {fname, _cod} -> fname end)
      |> Enum.map(fn {fname, _cod} ->
        fun = Map.fetch!(names, fname)
        "defp #{priv}call(#{inspect(fname)}, arg), do: #{fun}(arg)"
      end)

    fallback = String.replace(call_fallback(), "muro_fsm_call", "#{priv}call")
    Enum.join(clauses ++ [fallback], "\n")
  end

  defp call_fallback do
    """
    defp muro_fsm_call(_fname, _arg), do: :error
    """
    |> String.trim()
  end

  defp snake(name), do: Muro.Repr.snake_ident(name)

  defp hosts(book) do
    names = Emit.elixir_names(book)

    clauses =
      Enum.map(Emit.run_defs(book), fn %{name: name} ->
        host = Map.fetch!(names, name)
        "defp muro_fsm_host(#{inspect(name)}), do: #{inspect(String.to_atom(host))}"
      end)

    Enum.join(clauses ++ [host_fallback()], "\n")
  end

  defp host_fallback do
    """
    defp muro_fsm_host(_name), do: nil
    """
    |> String.trim()
  end

  # A book with a choreography and no session has no session table. An
  # empty literal map would make every lookup a type warning.
  defp table(map) when map_size(map) == 0, do: ":maps.from_list([])"
  defp table(map), do: lit(map)

  # Since OTP 26 a small map with atom keys iterates in atom-table order,
  # which depends on what the VM loaded first. Sorting the keys keeps the
  # emitted text the same in every VM.
  defp lit(term), do: Muro.Emit.Order.inspect(term)

  defp children(module, st, api) do
    parent = inspect(module)
    aliases = Emit.elixir_modules(Enum.map(st.sessions, & &1.name))
    ends = session_dispatchers(st)

    mods =
      Enum.map(st.sessions, fn sess ->
        camel = Map.fetch!(aliases, sess.name)
        entry = Map.fetch!(st.opened, sess.name)
        child(module, parent, camel, sess.name, entry.params, Map.get(ends, sess.name), api)
      end)

    Enum.join(mods, "\n\n")
  end

  defp child(module, parent, camel, key, params, finish, api) do
    step = Map.fetch!(api, "step")
    down = Map.get(api, "down", "down")
    done = Map.fetch!(api, "done?")
    expected = Map.fetch!(api, "expected")

    """
    defmodule #{camel} do
      @moduledoc \"\"\"
      One end of session `#{key}`. The state is opaque: thread it, compare it
      with ==, and do not depend on its shape.#{finish_blurb(finish)}
      \"\"\"

    #{indent(init_fun(parent, key, params, api), 2)}

      def unquote(:send)(state, value) do
        #{parent}.#{step}(#{inspect(key)}, :send, state, value)
      end

      def recv(state, value) do
        #{parent}.#{step}(#{inspect(key)}, :recv, state, value)
      end

      #||fail
      def down(state) do
        #{parent}.#{down}(#{inspect(key)}, state, nil)
      end

      def down(state, reason) do
        #{parent}.#{down}(#{inspect(key)}, state, {:reason, reason})
      end

      #||/fail
      def done?(state), do: #{parent}.#{done}(#{inspect(key)}, state)

      def expected(state), do: #{parent}.#{expected}(#{inspect(key)}, state)

    #{indent(trace_fun(parent, key, params, api), 2)}

    #{indent(finish_src(module, parent, key, finish, api), 2)}
    end
    """
  end

  defp init_fun(parent, key, [], api) do
    init = Map.fetch!(api, "init")

    """
    def init, do: #{parent}.#{init}(#{inspect(key)}, [])
    """
    |> String.trim()
  end

  defp init_fun(parent, key, params, api) do
    init = Map.fetch!(api, "init")
    args = Enum.map(1..length(params), &"a#{&1}")
    guard = Enum.map_join(args, " and ", &"is_integer(#{&1}) and #{&1} >= 0")

    body =
      Enum.with_index(args, 1)
      |> Enum.map(fn {arg, i} ->
        msg = "session #{key}: argument #{i} is not a nat"
        "not (is_integer(#{arg}) and #{arg} >= 0) -> raise ArgumentError, #{inspect(msg)}"
      end)

    last = "session #{key}: argument #{length(args)} is not a nat"

    body = Enum.join(body ++ ["true -> raise ArgumentError, #{inspect(last)}"], "\n")

    """
    def init(#{Enum.join(args, ", ")}) when #{guard} do
      #{parent}.#{init}(#{inspect(key)}, [#{Enum.join(args, ", ")}])
    end

    def init(#{Enum.join(args, ", ")}) do
      cond do
        #{body}
      end
    end
    """
  end

  defp trace_fun(parent, key, [], api) do
    trace = Map.fetch!(api, "trace")

    """
    def check_trace(trace) when is_list(trace) do
      #{parent}.#{trace}(#{inspect(key)}, [], trace, false)
    end

    def check_trace(trace, opts) when is_list(trace) and is_list(opts) do
      #{parent}.#{trace}(#{inspect(key)}, [], trace, Keyword.get(opts, :complete) == true)
    end
    """
  end

  defp trace_fun(parent, key, _params, api) do
    trace = Map.fetch!(api, "trace")
    msg = "session #{key}: check_trace requires args: [...]"

    """
    def check_trace(trace, opts) when is_list(trace) and is_list(opts) do
      case Keyword.fetch(opts, :args) do
        {:ok, args} when is_list(args) ->
          #{parent}.#{trace}(#{inspect(key)}, args, trace, Keyword.get(opts, :complete) == true)

        _ ->
          raise ArgumentError, #{inspect(msg)}
      end
    end
    """
  end

  defp indent(code, n) do
    pad = String.duplicate(" ", n)

    code
    |> String.trim_trailing()
    |> String.split("\n")
    |> Enum.map_join("\n", fn
      "" -> ""
      line -> pad <> line
    end)
  end

  # A family that checks becomes one pure child. Resolved instances
  # leave. Live instances sit under their key, and a live id records
  # that key. `finish` on the family child names that family. `:resolve`
  # drops the instance. `:rerun` keeps the row and does not walk the
  # key. `finish` on a meeting end does the same when one family uses
  # that session. Two families on one end return the family-child form
  # and do not resolve. `check_trace` replays the dispatcher, a rerun,
  # and those session steps. An id the child did not return is an error
  # tuple, and the call does not raise.
  defp ready_families(book) do
    book
    |> Enum.filter(&(Map.get(&1, :kind) == :family and Map.get(&1, :key) != nil))
    |> Enum.filter(&family_ready?(book, &1))
    |> Enum.map(fn family ->
      family
      |> Map.put(:waiver, Muro.Contract.waiver_of(book, family.name))
      |> Map.put(:in_order, Muro.Contract.entry(book, family.name, :in_order))
      |> Map.put(:dense, Muro.Contract.entry(book, family.name, :dense))
    end)
  end

  defp family_ready?(book, family) do
    Muro.Family.check_decl(book, family, nil) == :ok
  end

  defp family_mods(st) do
    used =
      st.sessions
      |> Enum.map(& &1.name)
      |> Emit.elixir_modules()
      |> Map.values()
      |> MapSet.new()

    {mods, _} =
      Enum.map_reduce(st.families, used, fn fam, used ->
        {mod, used} = Muro.Emit.Name.claim(Emit.elixir_alias(fam.name), used)
        {{fam, mod}, used}
      end)

    mods
  end

  defp family_clauses(fams) do
    Enum.flat_map(fams, fn {fam, camel} ->
      revert =
        if Map.get(fam, :revert, false) do
          ["def revert(state, id)"]
        else
          []
        end

      [
        "defmodule #{camel} do",
        "def new",
        "def arrive(state, key, kind, index)",
        "def resolved(state, id)",
        "def withdraw(state, id)",
        "def waiting_on(state, id)",
        "def snapshot(state)"
      ] ++
        revert ++
        [
          "def skip(state, key, index)",
          "def drop_key(state, key)"
        ] ++
        once_clause(fam) ++
        [
          "def skip_below(state, index)",
          "def finish(state, id, session_state)",
          "def finish(state, id, session_state, step)",
          "def finish(state, id, session_state, outcome)",
          "def finish(state, id, session_state, step, outcome)",
          "def check_trace(trace)"
        ]
    end)
  end

  defp finish_blurb(nil), do: ""

  defp finish_blurb([_camel]) do
    " `finish/3`, `finish/4`, and `finish/5` take this end to `done` and resolve the family instance. The outcome `:rerun` leaves that instance unresolved."
  end

  defp finish_blurb(_cams) do
    " Where more than one family uses this end, `finish` returns `{:error, {:family, names, form}}` once the session is at `done` and does not resolve. `form` is `finish(family_state, id, session_state, step)` on the family child."
  end

  defp finish_src(_module, _parent, _key, nil, _api), do: ""

  # `muro_fsm_step/4` and `muro_fsm_down/3` return `{:ok, _}` or
  # `{:error, _}`. `landed` and `stepped` match those two shapes. A
  # further clause is unused, and `mix compile --warnings-as-errors`
  # refuses it on Elixir 1.18 and 1.20.
  defp finish_src(module, parent, key, camels, api) do
    shown = inspect(key)
    step = Map.fetch!(api, "step")
    down = Map.get(api, "down", "down")
    done = Map.fetch!(api, "done?")
    expected = Map.fetch!(api, "expected")

    """
    def finish(session_state, family_state, id) do
      case ended(session_state) do
        {:ok, _} -> commit(family_state, id, :resolve)
        {:error, reason} -> {:error, reason}
      end
    end

    def finish(session_state, family_state, id, outcome)
        when is_map(family_state) and is_integer(id) and outcome in [:resolve, :rerun] do
      case ended(session_state) do
        {:ok, _} -> commit(family_state, id, outcome)
        {:error, reason} -> {:error, reason}
      end
    end

    def finish(session_state, family_state, id, outcome)
        when is_map(family_state) and is_integer(id) do
      _ = {session_state, family_state, id}
      {:error, {:outcome, outcome}}
    end

    def finish(session_state, step, family_state, id) do
      finish(session_state, step, family_state, id, :resolve)
    end

    def finish(session_state, step, family_state, id, outcome) when outcome in [:resolve, :rerun] do
      case land(session_state, step) do
        {:ok, _} -> commit(family_state, id, outcome)
        {:error, reason} -> {:error, reason}
      end
    end

    def finish(_session_state, _step, _family_state, _id, outcome) do
      {:error, {:outcome, outcome}}
    end

    #{finish_commit(module, camels)}
    defp ended(session_state) do
      if #{parent}.#{done}(#{shown}, session_state) do
        {:ok, session_state}
      else
        {:error, {:unfinished, #{parent}.#{expected}(#{shown}, session_state)}}
      end
    end

    defp land(session_state, {:send, value}) do
      landed(#{parent}.#{step}(#{shown}, :send, session_state, value))
    end

    defp land(session_state, {:recv, value}) do
      landed(#{parent}.#{step}(#{shown}, :recv, session_state, value))
    end

    #||fail
    defp land(session_state, :down) do
      landed(#{parent}.#{down}(#{shown}, session_state, nil))
    end

    defp land(session_state, {:down, reason}) do
      landed(#{parent}.#{down}(#{shown}, session_state, {:reason, reason}))
    end

    #||/fail
    defp land(_session_state, other), do: {:error, {:step, other}}

    defp landed({:ok, next}) do
      if #{parent}.#{done}(#{shown}, next) do
        {:ok, next}
      else
        {:error, {:unfinished, #{parent}.#{expected}(#{shown}, next)}}
      end
    end

    defp landed({:error, reason}), do: {:error, reason}
    """
  end

  # `parent.Commands` is not a call when `parent` is not an alias
  # (`:"Elixir.CSess.1".Commands` does not parse). The child atom does.
  defp finish_commit(module, [camel]) do
    child = inspect(Module.concat(module, camel))

    """
    defp commit(family_state, id, :resolve), do: #{child}.resolved(family_state, id)
    defp commit(family_state, id, :rerun), do: #{child}.retain(family_state, id)
    """
  end

  defp finish_commit(_module, camels) do
    names = Enum.map_join(camels, ", ", &inspect(String.to_atom(&1)))

    """
    defp commit(family_state, id, outcome) do
      _ = {family_state, id, outcome}
      {:error, {:family, [#{names}], "finish(family_state, id, session_state, step)"}}
    end
    """
  end

  defp family_source(module, st, api) do
    parent = inspect(module)

    st
    |> family_mods()
    |> Enum.map_join("\n\n", fn {fam, camel} ->
      dispatcher(fam, camel, parent, family_parties(st, fam), api)
    end)
  end

  defp session_dispatchers(st) do
    Enum.reduce(family_mods(st), %{}, fn {fam, camel}, acc ->
      Enum.reduce(family_parties(st, fam), acc, fn {_atom, session, _arity}, acc ->
        Map.update(acc, session, [camel], fn cams ->
          if camel in cams, do: cams, else: cams ++ [camel]
        end)
      end)
    end)
  end

  defp family_parties(st, %{meeting: meeting}) do
    case Enum.find(st.book, &match?(%{kind: :meet, name: ^meeting}, &1)) do
      %{left: left, right: right} ->
        [left, right]
        |> Enum.flat_map(&party_of(st, &1))
        |> Enum.uniq_by(&elem(&1, 0))

      _ ->
        []
    end
  end

  defp party_of(st, conform) when is_binary(conform) do
    case Enum.find(st.book, &match?(%{kind: :conform, name: ^conform}, &1)) do
      %{session: session} ->
        case session_name(session) do
          nil ->
            []

          name ->
            case st.opened[name] do
              %{params: params} when is_list(params) ->
                [{String.to_atom(Emit.elixir_atom_name(conform)), name, length(params)}]

              _ ->
                []
            end
        end

      _ ->
        []
    end
  end

  defp party_of(_st, _conform), do: []

  defp session_name(name) when is_binary(name), do: name
  defp session_name({:sess, name, _args}) when is_binary(name), do: name
  defp session_name(_session), do: nil

  # Same results as `finish_src`: no catch-all on `landed`.
  # `finish` on the family child names the family. `:resolve` is
  # `resolved`. `:rerun` reads that one open row and returns the same
  # state, so a held row of the key stays held. It does not call
  # `take_released`. The session key is the one this meeting's ends use.
  defp family_finish(parent, parties, api) do
    sessions =
      parties
      |> Enum.map(fn {_atom, session, _arity} -> session end)
      |> Enum.uniq()

    keys = Enum.map_join(sessions, ", ", &inspect/1)
    step = Map.fetch!(api, "step")
    down = Map.get(api, "down", "down")
    done = Map.fetch!(api, "done?")
    expected = Map.fetch!(api, "expected")

    """
    def finish(state, id, session_state) do
      close(state, id, session_state, :resolve)
    end

    def finish(state, id, session_state, :resolve) do
      close(state, id, session_state, :resolve)
    end

    def finish(state, id, session_state, :rerun) do
      close(state, id, session_state, :rerun)
    end

    def finish(state, id, session_state, outcome) when is_atom(outcome) and outcome != :down do
      _ = {state, id, session_state}
      {:error, {:outcome, outcome}}
    end

    def finish(state, id, session_state, step) do
      step_close(state, id, session_state, step, :resolve)
    end

    def finish(state, id, session_state, step, outcome) when outcome in [:resolve, :rerun] do
      step_close(state, id, session_state, step, outcome)
    end

    def finish(state, id, session_state, step, outcome) do
      _ = {state, id, session_state, step}
      {:error, {:outcome, outcome}}
    end

    @doc false
    def retain(state, id) do
      with {:ok, st} <- read(state),
           {:ok, key, index} <- locate(st, id),
           {:ok, rows} <- rows_of(st, key),
           {:ok, _kind} <- open_row(rows, index, id, st) do
        {:ok, [], st}
      else
        {:error, reason} -> {:error, reason}
      end
    end

    defp close(state, id, session_state, outcome) do
      case ended(session_state) do
        {:ok, _} -> apply_outcome(state, id, outcome)
        {:error, reason} -> {:error, reason}
      end
    end

    defp step_close(state, id, session_state, step, outcome) do
      case land(session_state, step) do
        {:ok, _} -> apply_outcome(state, id, outcome)
        {:error, reason} -> {:error, reason}
      end
    end

    defp apply_outcome(state, id, :resolve), do: resolved(state, id)
    defp apply_outcome(state, id, :rerun), do: retain(state, id)

    defp session_key(%{k: key}) when is_binary(key), do: key
    defp session_key(_state), do: nil

    defp ended(session_state) do
      case session_key(session_state) do
        key when key in [#{keys}] ->
          if #{parent}.#{done}(key, session_state) do
            {:ok, session_state}
          else
            {:error, {:unfinished, #{parent}.#{expected}(key, session_state)}}
          end

        _ ->
          {:error, {:session, session_state}}
      end
    end

    defp land(session_state, step) do
      case session_key(session_state) do
        key when key in [#{keys}] -> land_at(key, session_state, step)
        _ -> {:error, {:session, session_state}}
      end
    end

    defp land_at(key, session_state, {:send, value}) do
      landed(key, #{parent}.#{step}(key, :send, session_state, value))
    end

    defp land_at(key, session_state, {:recv, value}) do
      landed(key, #{parent}.#{step}(key, :recv, session_state, value))
    end

    #||fail
    defp land_at(key, session_state, :down) do
      landed(key, #{parent}.#{down}(key, session_state, nil))
    end

    defp land_at(key, session_state, {:down, reason}) do
      landed(key, #{parent}.#{down}(key, session_state, {:reason, reason}))
    end

    #||/fail
    defp land_at(_key, _session_state, other), do: {:error, {:step, other}}

    defp landed(key, {:ok, next}) do
      if #{parent}.#{done}(key, next) do
        {:ok, next}
      else
        {:error, {:unfinished, #{parent}.#{expected}(key, next)}}
      end
    end

    defp landed(_key, {:error, reason}), do: {:error, reason}
    """
  end

  defp party_clauses(parties) do
    lines =
      Enum.map(parties, fn {atom, session, arity} ->
        "defp party(#{inspect(atom)}), do: {#{inspect(session)}, #{arity}}"
      end)

    Enum.join(lines ++ ["defp party(_party), do: :error"], "\n")
  end

  # Same results as `finish_src`: no catch-all on `stepped`.
  defp dispatcher(family, camel, parent, parties, api) do
    init = Map.fetch!(api, "init")
    step = Map.fetch!(api, "step")
    down = Map.get(api, "down", "down")
    done = Map.fetch!(api, "done?")

    rules =
      family.rules
      |> Enum.flat_map(fn
        %{hold: {:once, _}} -> []
        rule -> [rule_clause(rule)]
      end)
      |> Enum.join("\n")

    clauses = party_clauses(parties)

    src = """
    defmodule #{camel} do
      @moduledoc \"\"\"
      Dispatcher for family `#{family.name}`. The state is opaque: thread it
      and compare it with ==. The key is compared with ==. A call fetches
      that key and does not walk the other keys. `arrive` takes the creation
      index. A kind that is never held opens on arrival. A kind held while
      an earlier instance is unresolved stays held until every earlier
      arrived instance of its key is resolved. A kind held while any other
      instance of its key is open stays held until no other instance of that
      key is open. The instance does not hold itself. A held instance is not
      open, so it does not hold another. When several held instances could
      open, the least creation index opens. An instance that has not
      arrived is not unresolved. `resolved` drops an open instance and lists
      the instances this resolution opens. `withdraw` drops a held instance
      without opening it, and lists the instances that release does. An open
      id is `{:error, {:opened, id}}`. An id that has resolved or been
      withdrawn is `{:error, {:resolved, id}}`. An id this child never
      returned is `{:error, {:unknown, id}}`. The call does not raise. The
      live rows are the open and held instances. Ids come from one counter
      and are not reused, so an id below the counter that is not live has
      left. `withdraw` tells that id from an id this child never returned.
      `resolved` of an id that has left is `{:error, {:unknown, id}}`, as it
      was before `withdraw`. Per key, `departed` stores a prefix `P` and a
      map of creation indices strictly above `P`. `P` starts at -1. The
      state also stores one `floor`, starting at -1. An index has left when
      it is at or below `floor`, at or below `P`, or in that map. `arrive`
      of that index is `{:error, {:departed, key, index}}`, for an init and
      for a signal, including a first arrival the floor covers. On departure
      an index above the floor joins the map, folding from `max(P, floor)`,
      and `P` advances while `P + 1` is in the map. A departure at or below
      the floor writes nothing. A later first arrival of an earlier index
      above the floor is accepted. Above the floor the record is exact.
      While `floor` stays -1, memory is O(departed instances) per key, and
      O(keys + permanent gaps) only when indices are dense per key or holes
      are skipped. `skip_below` raises the floor, drops gap entries at or
      below it, and deletes a key that then holds nothing above it. Memory
      is then O(keys with a departure above the floor + gap entries above
      the floor). `skip_below` above the floor walks every key's departed
      record, O(keys) per call, so call it periodically, not on every
      event. A restarted host can call `skip_below` with a persisted
      low-water mark, the greatest index such that every index at or below
      it has left. The highest finished index is not that mark: after an
      out-of-order finish it refuses an earlier unfinished index.
      `skip` marks an index departed. `skip` and `skip_below`
      with an index at or below the floor return the same state and do not
      read or validate the per-key departed record. `skip` still checks the
      live row first. A malformed record is reported by the next call that
      reads it. `drop_key` deletes one key's prefix and map when that key
      has no live row. The floor stays. `finish` takes this
      family's state, the id, and one end's session. `:resolve` drops the
      instance. `:rerun` keeps the row and every held row of its key. It
      reads that one row and does not walk the key. `check_trace` replays
      arrivals, resolutions, withdrawals, skips, drops, `skip_below`,
      reruns, and the session steps of an open instance. A rerun clears
      that id's session, so the next step starts again. `snapshot/1`
      lists every retained row in creation order.#{family_extra_doc(family)}
      \"\"\"

      def new, do: %{n: 0, by: %{}, id: %{}, departed: %{}, floor: -1}

      def arrive(state, key, kind, index) do
        with {:ok, st} <- read(state),
             :ok <- index_ok(index),
             {:ok, hold} <- hold_of(kind),
             {:ok, rows} <- rows_of(st, key),
             :ok <- fresh(rows, key, index, st),
             {:ok, phase} <- phase_of(rows, hold, index, st) do
          id = st.n
          rows = Map.put(rows, index, {id, kind, phase})
          next = %{st | n: id + 1, by: Map.put(st.by, key, rows), id: Map.put(st.id, id, {key, index})}
          {phase, id, next}
        else
          {:error, reason} -> {:error, reason}
        end
      end

      def resolved(state, id) do
        with {:ok, st} <- read(state),
             {:ok, key, index} <- locate(st, id),
             {:ok, rows} <- rows_of(st, key),
             {:ok, _kind} <- open_row(rows, index, id, st),
             {:ok, released, rows} <- take_released(Map.delete(rows, index), key, st),
             {:ok, departed} <- remember_map(st, key, index) do
          by = if rows == %{}, do: Map.delete(st.by, key), else: Map.put(st.by, key, rows)
          next = %{st | by: by, id: Map.delete(st.id, id), departed: departed}
          {:ok, released, next}
        else
          {:error, reason} -> {:error, reason}
        end
      end

      def withdraw(state, id) do
        with {:ok, st} <- read(state),
             {:ok, key, index, _kind, rows} <- held_only(st, id),
             {:ok, released, rows} <- take_released(Map.delete(rows, index), key, st),
             {:ok, departed} <- remember_map(st, key, index) do
          by = if rows == %{}, do: Map.delete(st.by, key), else: Map.put(st.by, key, rows)
          next = %{st | by: by, id: Map.delete(st.id, id), departed: departed}
          {:ok, released, next}
        else
          {:error, reason} -> {:error, reason}
        end
      end

      #{waiting_src(family)}
      #{snapshot_src(family)}
      def skip(state, key, index) do
        with {:ok, st} <- read(state),
             :ok <- index_ok(index),
             {:ok, rows} <- rows_of(st, key),
             :ok <- not_live(rows, key, index, st) do
          cond do
            index <= st.floor ->
              {:ok, st}

            true ->
              case record(st, key) do
                {:error, reason} ->
                  {:error, reason}

                {:ok, {prefix, gaps}} ->
                  case store_departure(st.departed, key, prefix, gaps, st.floor, index) do
                    :already -> {:ok, st}
                    {:ok, departed} -> {:ok, %{st | departed: departed}}
                  end
              end
          end
        else
          {:error, reason} -> {:error, reason}
        end
      end

      def drop_key(state, key) do
        with {:ok, st} <- read(state),
             {:ok, rows} <- rows_of(st, key),
             :ok <- idle(rows, key) do
          {:ok, %{st | departed: Map.delete(st.departed, key)}}
        else
          {:error, reason} -> {:error, reason}
        end
      end

      def skip_below(state, index) do
        with {:ok, st} <- read(state),
             :ok <- index_ok(index) do
          if index <= st.floor do
            {:ok, st}
          else
            case compact_departed(st, index) do
              {:ok, departed} -> {:ok, %{st | departed: departed, floor: index}}
              {:error, reason} -> {:error, reason}
            end
          end
        else
          {:error, reason} -> {:error, reason}
        end
      end

    #{indent(family_finish(parent, parties, api), 2)}

      def check_trace(trace) when is_list(trace), do: walk(new(), %{}, trace, 0)
      def check_trace(other), do: {:error, {:trace, other}}

      #{rules}
      defp rule(_kind), do: :error

      defp read(%{n: n, by: by, id: ids, departed: departed, floor: floor} = st)
           when is_integer(n) and n >= 0 and is_map(by) and is_map(ids) and is_map(departed) and
                  is_integer(floor) and floor >= -1 do
        {:ok, st}
      end

      defp read(other), do: {:error, {:state, other}}

      defp index_ok(index) when is_integer(index) and index >= 0, do: :ok
      defp index_ok(index), do: {:error, {:index, index}}

      defp hold_of(kind) do
        case rule(kind) do
          :error -> {:error, {:kind, kind}}
          hold -> {:ok, hold}
        end
      end

      defp rows_of(st, key) do
        case Map.fetch(st.by, key) do
          :error -> {:ok, %{}}
          {:ok, rows} when is_map(rows) -> {:ok, rows}
          {:ok, _} -> {:error, {:state, st}}
        end
      end

      defp fresh(rows, key, index, st) do
        case Map.fetch(rows, index) do
          {:ok, {id, kind, phase}}
          when is_integer(id) and id >= 0 and is_atom(kind) and phase in [:open, :held] ->
            {:error, {:duplicate, key, index}}

          {:ok, _} ->
            {:error, {:state, st}}

          :error ->
            case record(st, key) do
              {:error, reason} ->
                {:error, reason}

              {:ok, {prefix, gaps}} ->
                if index <= st.floor or index <= prefix or Map.has_key?(gaps, index) do
                  {:error, {:departed, key, index}}
                else
                  :ok
                end
            end
        end
      end

      #{phase_bodies(family)}

      defp locate(st, id) do
        case Map.fetch(st.id, id) do
          {:ok, {key, index}} when is_integer(index) and index >= 0 -> {:ok, key, index}
          {:ok, _} -> {:error, {:state, st}}
          :error -> {:error, {:unknown, id}}
        end
      end

      defp held_only(st, id) do
        case Map.fetch(st.id, id) do
          {:ok, {key, index}} when is_integer(index) and index >= 0 ->
            case Map.fetch(st.by, key) do
              {:ok, rows} when is_map(rows) ->
                case Map.fetch(rows, index) do
                  {:ok, {^id, kind, :held}} when is_atom(kind) -> {:ok, key, index, kind, rows}
                  {:ok, {^id, _kind, :open}} -> {:error, {:opened, id}}
                  _ -> {:error, {:state, st}}
                end

              _ ->
                {:error, {:state, st}}
            end

          {:ok, _} ->
            {:error, {:state, st}}

          :error ->
            if left?(st, id), do: {:error, {:resolved, id}}, else: {:error, {:unknown, id}}
        end
      end

      # Ids are handed out from the counter and never reused, so an id
      # below it that is not live has left. The id map does not keep it.
      # The creation index is remembered by `remember_map`.
      defp left?(st, id), do: is_integer(id) and id >= 0 and id < st.n

      # `P` is -1 when the key has no record. Every index `i` with
      # `i <= floor` has departed, and so has every `i <= P`. `gaps`
      # holds departed indices strictly above `P`. A missing key is
      # that empty record. `P` advances only while `P + 1` is already
      # in that map. A departure above the floor folds from
      # `max(P, floor)`, so a dense run above the floor stays one
      # prefix. While `floor` stays -1, indices must be dense per key
      # or the host must skip the holes. A global sequence leaves a
      # gap at every index that belongs to another key, so `P` stays
      # put and the map grows with every finished instance.
      # `skip_below` drops what the floor covers. Memory is then
      # O(keys with a departure above the floor + gap entries above
      # the floor).
      defp record(st, key) do
        case Map.fetch(st.departed, key) do
          :error ->
            {:ok, {-1, %{}}}

          {:ok, {prefix, gaps}} when is_integer(prefix) and prefix >= -1 and is_map(gaps) ->
            if gaps_ok?(prefix, gaps), do: {:ok, {prefix, gaps}}, else: {:error, {:state, st}}

          _ ->
            {:error, {:state, st}}
        end
      end

      defp gaps_ok?(prefix, gaps) do
        Enum.all?(gaps, fn
          {ix, _} when is_integer(ix) and ix > prefix -> true
          _ -> false
        end)
      end

      defp remember_map(st, key, index) do
        cond do
          index <= st.floor ->
            {:ok, st.departed}

          true ->
            case record(st, key) do
              {:error, reason} ->
                {:error, reason}

              {:ok, {prefix, gaps}} ->
                case store_departure(st.departed, key, prefix, gaps, st.floor, index) do
                  :already -> {:error, {:state, st}}
                  {:ok, departed} -> {:ok, departed}
                end
            end
        end
      end

      defp compact_departed(st, floor) do
        Enum.reduce_while(st.departed, {:ok, %{}}, fn {key, rec}, {:ok, acc} ->
          case squash_record(rec, floor, st) do
            {:error, reason} -> {:halt, {:error, reason}}
            :drop -> {:cont, {:ok, acc}}
            {:keep, kept} -> {:cont, {:ok, Map.put(acc, key, kept)}}
          end
        end)
      end

      defp squash_record({prefix, gaps}, floor, st)
           when is_integer(prefix) and prefix >= -1 and is_map(gaps) do
        if gaps_ok?(prefix, gaps) do
          case pack(prefix, gaps, floor) do
            :drop -> :drop
            kept -> {:keep, kept}
          end
        else
          {:error, {:state, st}}
        end
      end

      defp squash_record(_rec, _floor, st), do: {:error, {:state, st}}

      # A prefix below the floor is raised to the floor. Gaps at or
      # below that prefix are dropped, then `P` folds. A record with
      # nothing strictly above the floor is dropped.
      defp pack(prefix, gaps, floor) do
        prefix = if prefix < floor, do: floor, else: prefix
        gaps = Map.filter(gaps, fn {ix, _} -> ix > prefix end)
        {prefix, gaps} = fold_prefix(prefix, gaps)

        if prefix <= floor and map_size(gaps) == 0 do
          :drop
        else
          {prefix, gaps}
        end
      end

      defp store_departure(departed, key, prefix, gaps, floor, index) do
        case pack(prefix, gaps, floor) do
          :drop ->
            {prefix, gaps} = fold_prefix(floor, %{index => true})
            {:ok, Map.put(departed, key, {prefix, gaps})}

          {prefix, gaps} ->
            if index <= prefix or Map.has_key?(gaps, index) do
              :already
            else
              {prefix, gaps} = fold_prefix(prefix, Map.put(gaps, index, true))
              {:ok, Map.put(departed, key, {prefix, gaps})}
            end
        end
      end

      defp fold_prefix(prefix, gaps) do
        next = prefix + 1

        if Map.has_key?(gaps, next) do
          fold_prefix(next, Map.delete(gaps, next))
        else
          {prefix, gaps}
        end
      end

      defp not_live(rows, key, index, st) do
        case Map.fetch(rows, index) do
          :error ->
            :ok

          {:ok, {id, kind, phase}}
          when is_integer(id) and id >= 0 and is_atom(kind) and phase in [:open, :held] ->
            {:error, {:duplicate, key, index}}

          {:ok, _} ->
            {:error, {:state, st}}
        end
      end

      defp idle(rows, _key) when map_size(rows) == 0, do: :ok
      defp idle(_rows, key), do: {:error, {:live, key}}

      defp open_row(rows, index, id, st) do
        case Map.fetch(rows, index) do
          {:ok, {^id, kind, :open}} when is_atom(kind) -> {:ok, kind}
          {:ok, {^id, kind, :held}} when is_atom(kind) -> {:error, {:held, id}}
          _ -> {:error, {:state, st}}
        end
      end

      defp take_released(rows, key, st) do
        case scan(rows) do
          :bad ->
            {:error, {:state, st}}

          :ok ->
            case held_rows(rows) do
              :bad ->
                {:error, {:state, st}}

              held ->
                released =
                  held
                  |> Enum.filter(fn {ix, _id, kind} -> not blocked?(rows, kind, ix) end)
                  |> one_of_any()
                  |> Enum.sort_by(fn {ix, id, _kind} -> {ix, id} end)

                rows =
                  Enum.reduce(released, rows, fn {ix, id, kind}, rows ->
                    Map.put(rows, ix, {id, kind, :open})
                  end)

                list = Enum.map(released, fn {_ix, id, kind} -> {id, key, kind} end)
                {:ok, list, rows}
            end
        end
      end

      #{held_body(family)}

      defp scan(rows) do
        if Enum.all?(rows, &row_ok?/1), do: :ok, else: :bad
      end

      defp row_ok?({ix, {id, kind, phase}})
           when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) and
                  phase in [:open, :held],
           do: true

      defp row_ok?(_row), do: false

      #{blocked_body(family)}
      #{one_body(family)}

      defp walk(disp, seen, [], _i), do: leaked(disp, seen)

      defp walk(disp, seen, [{:arrive, key, kind, index} | rest], i) do
        case arrive(disp, key, kind, index) do
          {:error, reason} -> {:error, {i, reason}}
          {_phase, _id, disp} -> walk(disp, seen, rest, i + 1)
        end
      end

      defp walk(disp, seen, [{:resolved, id} | rest], i) do
        case resolve_step(disp, seen, id) do
          {:ok, disp, seen} -> walk(disp, seen, rest, i + 1)
          {:error, reason} -> {:error, {i, reason}}
        end
      end

      defp walk(disp, seen, [{:rerun, id} | rest], i) do
        case rerun_step(disp, seen, id) do
          {:ok, disp, seen} -> walk(disp, seen, rest, i + 1)
          {:error, reason} -> {:error, {i, reason}}
        end
      end

      defp walk(disp, seen, [{:withdraw, id} | rest], i) do
        case withdraw(disp, id) do
          {:ok, _released, disp} -> walk(disp, seen, rest, i + 1)
          {:error, reason} -> {:error, {i, reason}}
        end
      end

      defp walk(disp, seen, [{:skip, key, index} | rest], i) do
        case skip(disp, key, index) do
          {:ok, disp} -> walk(disp, seen, rest, i + 1)
          {:error, reason} -> {:error, {i, reason}}
        end
      end

      defp walk(disp, seen, [{:drop, key} | rest], i) do
        case drop_key(disp, key) do
          {:ok, disp} -> walk(disp, seen, rest, i + 1)
          {:error, reason} -> {:error, {i, reason}}
        end
      end

      defp walk(disp, seen, [{:skip_below, index} | rest], i) do
        case skip_below(disp, index) do
          {:ok, disp} -> walk(disp, seen, rest, i + 1)
          {:error, reason} -> {:error, {i, reason}}
        end
      end

      defp walk(disp, seen, [{party, id, action} | rest], i) when is_atom(party) do
        case live(disp, id) do
          {:error, reason} ->
            {:error, {i, reason}}

          {:ok, :held, _key, _kind} ->
            {:error, {i, {:held, id}}}

          {:ok, :open, _key, _kind} ->
            case step_end(seen, party, id, action) do
              {:ok, sess} -> walk(disp, Map.put(seen, {id, party}, sess), rest, i + 1)
              {:error, reason} -> {:error, {i, reason}}
            end
        end
      end

      defp walk(_disp, _seen, [other | _rest], i), do: {:error, {i, {:step, other}}}

      defp resolve_step(disp, seen, id) do
        sessions = sessions_of(seen, id)

        cond do
          sessions == [] ->
            commit(disp, seen, id)

          settled?(sessions) ->
            commit(disp, drop_id(seen, id), id)

          true ->
            {:error, {:unfinished, id}}
        end
      end

      defp sessions_of(seen, id) do
        for {{^id, _party}, sess} <- seen, do: sess
      end

      defp settled?(sessions), do: sessions != [] and Enum.all?(sessions, &at_done?/1)

      defp commit(disp, seen, id) do
        case resolved(disp, id) do
          {:ok, _released, disp} -> {:ok, disp, seen}
          {:error, reason} -> {:error, reason}
        end
      end

      defp rerun_step(disp, seen, id) do
        case retain(disp, id) do
          {:ok, [], disp} ->
            if settled?(sessions_of(seen, id)) do
              {:ok, disp, drop_id(seen, id)}
            else
              {:error, {:unfinished, id}}
            end

          {:error, reason} ->
            {:error, reason}
        end
      end

      defp drop_id(seen, id) do
        Map.reject(seen, fn {{i, _party}, _sess} -> i == id end)
      end

      defp step_end(seen, party, id, action) do
        case party(party) do
          :error ->
            {:error, {:party, party}}

          {session, arity} ->
            prev = Map.get(seen, {id, party})

            cond do
              is_nil(prev) and arity != 0 ->
                {:error, {:session_args, party}}

              true ->
                state =
                  case prev do
                    nil -> #{parent}.#{init}(session, [])
                    {_session, stored} -> stored
                  end

                case apply_end(session, state, action) do
                  {:ok, next} -> {:ok, {session, next}}
                  {:error, reason} -> {:error, reason}
                end
            end
        end
      end

      defp apply_end(session, state, {:send, value}) do
        stepped(#{parent}.#{step}(session, :send, state, value))
      end

      defp apply_end(session, state, {:recv, value}) do
        stepped(#{parent}.#{step}(session, :recv, state, value))
      end

      #||fail
      defp apply_end(session, state, :down) do
        stepped(#{parent}.#{down}(session, state, nil))
      end

      defp apply_end(session, state, {:down, reason}) do
        stepped(#{parent}.#{down}(session, state, {:reason, reason}))
      end

      #||/fail
      defp apply_end(_session, _state, other), do: {:error, {:step, other}}

      defp stepped({:ok, next}), do: {:ok, next}
      defp stepped({:error, reason}), do: {:error, reason}

      defp at_done?({session, state}), do: #{parent}.#{done}(session, state)

      defp live(disp, id) do
        case Map.fetch(disp.id, id) do
          {:ok, {key, index}} when is_integer(index) and index >= 0 ->
            case Map.fetch(disp.by, key) do
              {:ok, rows} when is_map(rows) ->
                case Map.fetch(rows, index) do
                  {:ok, {^id, kind, phase}} when is_atom(kind) and phase in [:open, :held] ->
                    {:ok, phase, key, kind}

                  _ ->
                    {:error, {:state, disp}}
                end

              _ ->
                {:error, {:state, disp}}
            end

          {:ok, _} ->
            {:error, {:state, disp}}

          :error ->
            {:error, {:unknown, id}}
        end
      end

      defp leaked(disp, seen) do
        ids =
          seen
          |> Enum.map(fn {{id, _party}, _sess} -> id end)
          |> Enum.uniq()
          |> Enum.filter(fn id ->
            settled?(sessions_of(seen, id)) and match?({:ok, _phase, _key, _kind}, live(disp, id))
          end)
          |> Enum.sort()

        case ids do
          [] ->
            :ok

          [id | _] ->
            case live(disp, id) do
              {:ok, _phase, key, kind} -> {:error, {:unresolved, id, key, kind}}
              {:error, reason} -> {:error, reason}
            end
        end
      end

      #{clauses}#{until_helpers(family)}
    end
    """

    finish_dispatcher(src, family)
  end

  # `apply_contracts` matches the call text above. Named kinds rewrite
  # those calls afterwards. `until` also records a per-key fact map.
  # A family with no named rule keeps the text `apply_contracts` returns.
  # `may revert` is a last pass. An unmarked family returns that text
  # unchanged, including its bytes.
  defp finish_dispatcher(src, family) do
    src = apply_contracts(src, family)
    src = if named_family?(family), do: name_calls(src), else: src
    src = if until_family?(family), do: until_fields(src), else: src
    src = if Map.get(family, :revert, false), do: apply_revert(src, family), else: src
    if once_family?(family), do: apply_once(src, family), else: src
  end

  defp once_family?(family) do
    Enum.any?(family.rules, &match?(%{hold: {:once, _}}, &1))
  end

  # A `for every key` step. A once step with no hold is open from the
  # start: it has no `close_keys/1` and does not freeze `drop_key/2`.
  defp held_once_family?(family) do
    Enum.any?(family.rules, &match?(%{hold: {:once, %{until: until}}} when is_binary(until), &1))
  end

  # Runs only when the family has a `for every key` step, after `until`
  # and `may revert` have rewritten the child. The needles are that
  # text, before the module is formatted. A family without the step
  # never reaches here, so its dispatcher stays byte-identical.
  # `until_status`, `until_ready?`, and `add_until` exist only in the
  # named-hold helpers. A family of `never`, `earlier`, or `any` holds
  # has none of them.
  defp apply_once(src, family) do
    {n, once_map} = once_boot(family)

    src
    |> replace_once(
      "def new, do: %{n: 0, by: %{}, id: %{}, departed: %{}, floor: -1, kinds: %{}}",
      "def new, do: %{n: #{n}, by: %{}, id: %{}, departed: %{}, floor: -1, kinds: %{}, closed: false, members: %{}, once: #{once_map}}"
    )
    |> replace_once(
      "defp read(%{n: n, by: by, id: ids, departed: departed, floor: floor, kinds: kinds} = st)\n       when is_integer(n) and n >= 0 and is_map(by) and is_map(ids) and is_map(departed) and\n              is_map(kinds) and is_integer(floor) and floor >= -1 do",
      "defp read(%{n: n, by: by, id: ids, departed: departed, floor: floor, kinds: kinds, closed: closed, members: members, once: once} = st)\n       when is_integer(n) and n >= 0 and is_map(by) and is_map(ids) and is_map(departed) and\n              is_map(kinds) and is_boolean(closed) and is_map(members) and is_map(once) and is_integer(floor) and floor >= -1 do"
    )
    |> replace_once(
      "  def arrive(state, key, kind, index) do\n    with {:ok, st} <- read(state),\n         :ok <- index_ok(index),",
      "  def arrive(state, key, kind, index) do\n    with {:ok, st} <- read(state),\n         {:ok, st} <- admit(st, key),\n         :ok <- index_ok(index),"
    )
    |> replace_once(
      "  def resolved(state, id) do\n    with {:ok, st} <- read(state),\n",
      "  def resolved(state, id) do\n    with {:ok, st} <- read(state) do\n      if once_id?(st, id), do: resolve_once(st, id), else: resolve_row(state, id)\n    else\n      {:error, reason} -> {:error, reason}\n    end\n  end\n\n  defp resolve_row(state, id) do\n    with {:ok, st} <- read(state),\n"
    )
    |> open_release(family)
    |> replace_once(
      "    {:ok, st} -> explain(st, id)\n",
      "    {:ok, st} -> if once_id?(st, id), do: waiting_once(st, id), else: explain(st, id)\n"
    )
    |> replace_once(
      "defp snap(st) do\n  with {:ok, live} <- snap_live(st),\n       {:ok, gone} <- snap_gone(st, live) do\n    {:ok, live ++ gone}\n",
      "defp snap(st) do\n  with {:ok, live} <- snap_live(st),\n       {:ok, gone} <- snap_gone(st, live),\n       {:ok, once_rows} <- snap_once(st) do\n    {:ok, once_rows ++ live ++ gone}\n"
    )
    |> rewrite_named_once(family)
    |> replace_once(
      "  defp walk(disp, seen, [{:drop, key} | rest], i) do\n    case drop_key(disp, key) do\n      {:ok, disp} -> walk(disp, seen, rest, i + 1)\n      {:error, reason} -> {:error, {i, reason}}\n    end\n  end",
      "  defp walk(disp, seen, [{:drop, key} | rest], i) do\n    case drop_key(disp, key) do\n      {:ok, disp} -> walk(disp, seen, rest, i + 1)\n      {:ok, _released, disp} -> walk(disp, seen, rest, i + 1)\n      {:error, reason} -> {:error, {i, reason}}\n    end\n  end"
    )
    |> close_walk(family)
    |> replace_once(
      "`waiting_on` names what still blocks a held id.",
      "`waiting_on` names what still blocks a held id." <> once_doc(family)
    )
    |> revert_once_head(family)
    |> insert_before_module_end(once_runtime(family))
  end

  defp close_walk(src, family) do
    if held_once_family?(family) do
      replace_once(
        src,
        "  defp walk(_disp, _seen, [other | _rest], i), do: {:error, {i, {:step, other}}}",
        "  defp walk(disp, seen, [{:close_keys} | rest], i) do\n    case close_keys(disp) do\n      {:ok, disp} -> walk(disp, seen, rest, i + 1)\n      {:ok, _released, disp} -> walk(disp, seen, rest, i + 1)\n      {:error, reason} -> {:error, {i, reason}}\n    end\n  end\n\n  defp walk(_disp, _seen, [other | _rest], i), do: {:error, {i, {:step, other}}}"
      )
    else
      src
    end
  end

  # The held text is the sentence this dispatcher always carried.
  defp once_doc(family) do
    held =
      if held_once_family?(family),
        do:
          " `close_keys/1` closes the key set. A new key after that is `{:error, {:closed, key}}`. A key that already arrived may still arrive. An empty set opens the once step. There is no reopen.",
        else: ""

    unheld =
      if unheld_once?(family),
        do:
          " A once step with no hold is open from the start and needs no `close_keys/1`. A row held until it opens when it resolves." <>
            if(Map.get(family, :revert, false),
              do:
                " `revert` of that resolved step is `{:error, {:held_by, ids}}` while a row of any key that waits for it is open or resolved.",
              else: ""
            ),
        else: ""

    held <> unheld
  end

  # A once step with no hold is open from the start and does not
  # freeze the key set. A family without one keeps the line it had.
  defp frozen_line(family) do
    if unheld_once?(family),
      do: "    {_id, {_name, until, phase}} -> until != nil and phase in [:open, :resolved]",
      else: "    {_id, {_name, _until, phase}} -> phase in [:open, :resolved]"
  end

  defp unheld_once?(family) do
    Enum.any?(family.rules, &match?(%{hold: {:once, %{until: nil}}}, &1))
  end

  # A once step with no hold is not a row. On a `may revert` family,
  # `revert` of its id is `revert_once/2`, and every other id is the
  # row revert, which is the text a family without such a step keeps.
  defp revert_once_head(src, family) do
    if Map.get(family, :revert, false) and unheld_once?(family) do
      replace_once(
        src,
        "  def revert(state, id) do\n    with {:ok, st} <- read(state),\n         {:ok, key, index, kind, phase, rows} <- revert_row(st, id) do",
        "  def revert(state, id) do\n    with {:ok, st} <- read(state) do\n      if unheld_id?(st, id), do: revert_once(st, id), else: revert_keyed(state, id)\n    else\n      {:error, reason} -> {:error, reason}\n    end\n  end\n\n  defp revert_keyed(state, id) do\n    with {:ok, st} <- read(state),\n         {:ok, key, index, kind, phase, rows} <- revert_row(st, id) do"
      )
    else
      src
    end
  end

  # A named hold waits on a kind fact. An once step of that name counts
  # once it has resolved. Those three helpers are absent when the family
  # has no named hold, and `replace_once` would raise.
  defp rewrite_named_once(src, family) do
    if named_family?(family) do
      src
      |> replace_once(
        "if Enum.all?(kinds, &Map.has_key?(facts, &1)), do: :clear, else: :blocked",
        "if Enum.all?(kinds, &(once_met?(st, &1) or Map.has_key?(facts, &1))), do: :clear, else: :blocked"
      )
      |> replace_once(
        "facts -> Enum.all?(kinds, &Map.has_key?(facts, &1))",
        "facts -> Enum.all?(kinds, &(once_met?(st, &1) or Map.has_key?(facts, &1)))"
      )
      |> replace_once(
        "if Map.has_key?(facts, kind) or kind in kinds do",
        "if once_met?(st, kind) or Map.has_key?(facts, kind) or kind in kinds do"
      )
    else
      src
    end
  end

  # `may revert` rewrites resolve, withdraw, and drop_key before this
  # runs. A family without the mark still has to open the step when the
  # last member resolves or is dropped, so those two texts are separate.
  defp open_release(src, family) do
    if Map.get(family, :revert, false) do
      src
      |> replace_once(
        "{:ok, next} -> {:ok, released, next}",
        "{:ok, next} ->\n          case open_ready(next) do\n            {:ok, more, next} -> {:ok, released ++ more, next}\n            {:ok, next} -> {:ok, released, next}\n          end"
      )
      |> replace_once(
        "{:ok, released, rows} <- take_released(rows, key, st) do\n      next = %{st | by: Map.put(st.by, key, rows)}\n      {:ok, released, next}",
        "{:ok, released, rows} <- take_released(rows, key, st) do\n      next = %{st | by: Map.put(st.by, key, rows)}\n\n      case open_ready(next) do\n        {:ok, more, next} -> {:ok, released ++ more, next}\n        {:ok, next} -> {:ok, released, next}\n      end"
      )
      |> replace_once(
        "            [] ->\n              rows = Map.put(rows, index, {id, kind, :open})\n              st = %{st | by: Map.put(st.by, key, rows)}\n              {:ok, forget_kind(st, key, kind)}\n\n            ids ->\n              {:error, {:held_by, ids}}",
        "            ids when is_list(ids) ->\n              ids = once_lock_ids(st, kind) ++ ids\n\n              if ids == [] do\n                rows = Map.put(rows, index, {id, kind, :open})\n                st = %{st | by: Map.put(st.by, key, rows)}\n                {:ok, forget_kind(st, key, kind)}\n              else\n                {:error, {:held_by, ids}}\n              end"
      )
      |> replace_once(
        "  def drop_key(state, key) do\n    with {:ok, st} <- read(state),\n         {:ok, rows} <- rows_of(st, key),\n         :ok <- idle(rows, key, st),\n         {:ok, next} <- forget_key(st, key, rows) do\n      {:ok, next}\n    else\n      {:error, reason} -> {:error, reason}\n    end\n  end",
        once_close_fun(family) <>
          "  def drop_key(state, key) do\n    with {:ok, st} <- read(state) do\n      if once_frozen?(st) do\n        {:ok, st}\n      else\n        with {:ok, rows} <- rows_of(st, key),\n             :ok <- idle(rows, key, st),\n             {:ok, next} <- forget_key(st, key, rows) do\n          open_ready(%{next | members: Map.delete(next.members, key)})\n        else\n          {:error, reason} -> {:error, reason}\n        end\n      end\n    else\n      {:error, reason} -> {:error, reason}\n    end\n  end"
      )
    else
      src
      |> replace_once(
        "      next = %{mark_kind(st, key, kind) | by: by, id: Map.delete(st.id, id), departed: departed}\n      {:ok, released, next}",
        "      next = %{mark_kind(st, key, kind) | by: by, id: Map.delete(st.id, id), departed: departed}\n" <>
          plain_open_ready()
      )
      |> replace_once(
        "      next = %{st | by: by, id: Map.delete(st.id, id), departed: departed}\n      {:ok, released, next}",
        "      next = %{st | by: by, id: Map.delete(st.id, id), departed: departed}\n" <>
          plain_open_ready()
      )
      |> replace_once(plain_drop_old(), once_close_fun(family) <> plain_drop_new())
    end
  end

  defp plain_open_ready do
    Enum.join(
      [
        "      case open_ready(next) do",
        "        {:ok, more, next} -> {:ok, released ++ more, next}",
        "        {:ok, next} -> {:ok, released, next}",
        "      end"
      ],
      "\n"
    )
  end

  defp plain_drop_old do
    Enum.join(
      [
        "  def drop_key(state, key) do",
        "    with {:ok, st} <- read(state),",
        "         {:ok, rows} <- rows_of(st, key),",
        "         :ok <- idle(rows, key) do",
        "      {:ok, %{st | departed: Map.delete(st.departed, key), kinds: Map.delete(st.kinds, key)}}",
        "    else",
        "      {:error, reason} -> {:error, reason}",
        "    end",
        "  end"
      ],
      "\n"
    )
  end

  defp plain_drop_new do
    Enum.join(
      [
        "  def drop_key(state, key) do",
        "    with {:ok, st} <- read(state) do",
        "      if once_frozen?(st) do",
        "        {:ok, st}",
        "      else",
        "        with {:ok, rows} <- rows_of(st, key),",
        "             :ok <- idle(rows, key) do",
        "          next = %{st | departed: Map.delete(st.departed, key), kinds: Map.delete(st.kinds, key), members: Map.delete(st.members, key)}",
        "          open_ready(next)",
        "        else",
        "          {:error, reason} -> {:error, reason}",
        "        end",
        "      end",
        "    else",
        "      {:error, reason} -> {:error, reason}",
        "    end",
        "  end"
      ],
      "\n"
    )
  end

  defp once_boot(family) do
    steps =
      for %{ctor: name, hold: {:once, %{until: until}}} <- family.rules do
        {String.to_atom(Emit.elixir_atom_name(name)),
         until && String.to_atom(Emit.elixir_atom_name(until))}
      end

    body =
      steps
      |> Enum.with_index()
      |> Enum.map_join(", ", fn {{name, until}, id} ->
        phase = if is_nil(until), do: :open, else: :held
        "#{id} => {#{inspect(name)}, #{inspect(until)}, #{inspect(phase)}}"
      end)

    {length(steps), "%{#{body}}"}
  end

  defp once_close_fun(family) do
    if held_once_family?(family), do: once_close_text(), else: ""
  end

  defp once_close_text do
    Enum.join(
      [
        "  def close_keys(state) do",
        "    with {:ok, st} <- read(state) do",
        "      if st.closed do",
        "        {:ok, st}",
        "      else",
        "        open_ready(%{st | closed: true})",
        "      end",
        "    else",
        "      {:error, reason} -> {:error, reason}",
        "    end",
        "  end",
        ""
      ],
      "\n"
    )
  end

  defp once_runtime(family) do
    # `once_met?` is the named-hold wait. A family with no named hold
    # never calls it, so emitting it would be an unused function.
    # `once_lock_ids` is the revert guard. A family without the mark
    # has no `revert`, so emitting the helper would be an unused function.
    met =
      if named_family?(family) do
        [
          "defp once_met?(st, name) do",
          "  Enum.any?(st.once, fn",
          "    {_id, {^name, _until, :resolved}} -> true",
          "    _ -> false",
          "  end)",
          "end",
          ""
        ]
      else
        []
      end

    lock =
      if Map.get(family, :revert, false) do
        [
          "defp once_lock_ids(st, kind) do",
          "  st.once",
          "  |> Enum.filter(fn",
          "    {_id, {_name, ^kind, phase}} -> phase in [:open, :resolved]",
          "    _ -> false",
          "  end)",
          "  |> Enum.map(fn {id, _} -> id end)",
          "  |> Enum.sort()",
          "end",
          ""
        ]
      else
        []
      end

    Enum.join(
      [
        "defp admit(%{members: members} = st, key) when is_map(members) do",
        "  cond do",
        "    Map.has_key?(members, key) -> {:ok, st}",
        "    st.closed -> {:error, {:closed, key}}",
        "    true -> {:ok, %{st | members: Map.put(members, key, true)}}",
        "  end",
        "end",
        "",
        "defp once_id?(st, id), do: is_map(st.once) and Map.has_key?(st.once, id)",
        "",
        "defp once_frozen?(st) do",
        "  Enum.any?(st.once, fn",
        frozen_line(family),
        "    _ -> false",
        "  end)",
        "end",
        ""
      ] ++
        met ++
        lock ++
        held_runtime(family) ++
        revert_once_runtime(family) ++
        [
          "defp resolve_once(st, id) do",
          "  case Map.get(st.once, id) do",
          "    {_name, _until, :held} ->",
          "      {:error, {:held, id}}",
          "",
          "    {_name, _until, :resolved} ->",
          "      {:error, {:resolved, id}}",
          "",
          "    {name, until, :open} ->",
          "      st = %{st | once: Map.put(st.once, id, {name, until, :resolved})}",
          "      release_ready(st)",
          "",
          "    _ ->",
          "      {:error, {:state, st}}",
          "  end",
          "end",
          "",
          "defp release_ready(st) do",
          "  Enum.reduce_while(Enum.sort(Map.keys(st.by)), {:ok, [], st}, fn key, {:ok, acc, st} ->",
          "    case take_released(Map.fetch!(st.by, key), key, st) do",
          "      {:ok, released, rows} ->",
          "        {:cont, {:ok, acc ++ released, %{st | by: Map.put(st.by, key, rows)}}}",
          "",
          "      {:error, reason} ->",
          "        {:halt, {:error, reason}}",
          "    end",
          "  end)",
          "end",
          "",
          "defp waiting_once(st, id) do",
          "  case Map.get(st.once, id) do",
          "    {_name, _until, :open} ->",
          "      {:error, {:opened, id}}",
          "",
          "    {_name, _until, :resolved} ->",
          "      {:error, {:resolved, id}}",
          "",
          "    {_name, until, :held} ->",
          "      keys =",
          "        st.members",
          "        |> Enum.reject(fn {key, _} -> member_done?(st, key, until) end)",
          "        |> Enum.map(fn {key, _} -> key end)",
          "        |> Enum.sort()",
          "",
          "      {:ok, %{closed: st.closed, keys: keys}}",
          "",
          "    _ ->",
          "      {:error, {:state, st}}",
          "  end",
          "end",
          "",
          "defp snap_once(st) do",
          "  Enum.reduce_while(Enum.sort(Map.keys(st.once)), {:ok, []}, fn id, {:ok, acc} ->",
          "    case Map.get(st.once, id) do",
          "      {name, _until, phase}",
          "      when is_atom(name) and is_integer(id) and id >= 0 and id < st.n and",
          "             phase in [:held, :open, :resolved] ->",
          "        row = %{id: id, key: :once, kind: name, index: 0, phase: phase}",
          "",
          "        if phase == :held do",
          "          case waiting_once(st, id) do",
          "            {:ok, why} when is_map(why) -> {:cont, {:ok, [Map.put(row, :waiting_on, why) | acc]}}",
          "            _ -> {:halt, :bad}",
          "          end",
          "        else",
          "          {:cont, {:ok, [row | acc]}}",
          "        end",
          "",
          "      _ ->",
          "        {:halt, :bad}",
          "    end",
          "  end)",
          "  |> case do",
          "    {:ok, acc} -> {:ok, Enum.reverse(acc)}",
          "    other -> other",
          "  end",
          "end"
        ],
      "\n"
    )
  end

  # The key-set machinery of a `for every key` step.
  defp held_runtime(family) do
    common = [
      "defp open_ready(%{closed: false} = st), do: {:ok, st}",
      "",
      "defp open_ready(%{once: once, closed: true} = st) when is_map(once) do",
      "  ready =",
      "    once",
      "    |> Enum.filter(fn",
      "      {_id, {_name, until, :held}} -> members_ready?(st, until)",
      "      _ -> false",
      "    end)",
      "    |> Enum.sort_by(fn {id, _} -> id end)",
      "",
      "  case ready do",
      "    [] ->",
      "      {:ok, st}",
      "",
      "    _ ->",
      "      once =",
      "        Enum.reduce(ready, st.once, fn {id, {name, until, :held}}, acc ->",
      "          Map.put(acc, id, {name, until, :open})",
      "        end)",
      "",
      "      released = Enum.map(ready, fn {id, {name, _until, _phase}} -> {id, :once, name} end)",
      "      {:ok, released, %{st | once: once}}",
      "  end",
      "end",
      "",
      "defp members_ready?(st, kind) do",
      "  Enum.all?(st.members, fn {key, _} -> member_done?(st, key, kind) end)",
      "end",
      ""
    ]

    # With no `for every key` step the set never closes, so no member is
    # read. The stub keeps `open_ready` and `waiting_once` one text.
    done =
      if held_once_family?(family) do
        [
          "defp member_done?(st, key, kind) do",
          "  case kinds_entry(st, key) do",
          "    facts when is_map(facts) -> Map.has_key?(facts, kind) or resolved_kept?(st, key, kind)",
          "    _ -> false",
          "  end",
          "end",
          "",
          "defp resolved_kept?(st, key, kind) do",
          "  case Map.get(st.by, key) do",
          "    rows when is_map(rows) ->",
          "      Enum.any?(rows, fn",
          "        {_ix, {_id, ^kind, :resolved}} -> true",
          "        _ -> false",
          "      end)",
          "",
          "    _ ->",
          "      false",
          "  end",
          "end",
          ""
        ]
      else
        ["defp member_done?(_st, _key, _kind), do: false", ""]
      end

    common ++ done
  end

  # `revert` of a once step with no hold. A resolved one goes back to
  # open while no row that waits `until` it is open or resolved.
  defp revert_once_runtime(family) do
    if Map.get(family, :revert, false) and unheld_once?(family) do
      one_way =
        for %{ctor: ctor, one_way: true, hold: {:once, _}} <- family.rules,
            do: String.to_atom(Emit.elixir_atom_name(ctor))

      waiters =
        for %{ctor: name, hold: {:once, %{until: nil}}} <- family.rules do
          atom = String.to_atom(Emit.elixir_atom_name(name))

          kinds =
            for %{ctor: ctor, hold: {:named, %{until: until}}} <- family.rules,
                name in until,
                do: String.to_atom(Emit.elixir_atom_name(ctor))

          "defp once_waiting_kinds(#{inspect(atom)}), do: #{Muro.Emit.Order.inspect(kinds)}"
        end

      guard =
        if one_way == [],
          do: [],
          else: [
            "      name in #{Muro.Emit.Order.inspect(one_way)} -> {:error, {:one_way, id}}",
            ""
          ]

      [
        "defp unheld_id?(st, id), do: match?({_name, nil, _phase}, Map.get(st.once, id))",
        "",
        "defp revert_once(st, id) do",
        "  case Map.get(st.once, id) do",
        "    {_name, nil, :open} ->",
        "      {:error, {:opened, id}}",
        "",
        "    {name, nil, :resolved} ->",
        "      cond do"
      ] ++
        guard ++
        [
          "        true ->",
          "          case once_waiters(st, name) do",
          "            [] -> {:ok, %{st | once: Map.put(st.once, id, {name, nil, :open})}}",
          "            ids -> {:error, {:held_by, ids}}",
          "          end",
          "      end",
          "",
          "    _ ->",
          "      {:error, {:state, st}}",
          "  end",
          "end",
          "",
          "defp once_waiters(st, name) do",
          "  kinds = once_waiting_kinds(name)",
          "",
          "  st.by",
          "  |> Enum.flat_map(fn {_key, rows} ->",
          "    Enum.flat_map(rows, fn",
          "      {_ix, {id, kind, phase}} -> if kind in kinds and phase in [:open, :resolved], do: [id], else: []",
          "      _ -> []",
          "    end)",
          "  end)",
          "  |> Enum.sort()",
          "end",
          ""
        ] ++ waiters ++ ["defp once_waiting_kinds(_name), do: []", ""]
    else
      []
    end
  end

  defp insert_before_module_end(src, extra) do
    src = String.trim_trailing(src, "\n")
    suffix = "\nend"

    if String.ends_with?(src, suffix) do
      String.replace_suffix(src, suffix, "\n" <> extra <> suffix) <> "\n"
    else
      raise "dispatcher does not end with end"
    end
  end

  # Joined lines, not a heredoc: a heredoc would be scanned as a host
  # helper and `revert` would reserve a run name. The needles are the
  # text after the dispatcher heredoc has dropped its four spaces, and
  # after `until` and the contracts have run.
  defp apply_revert(src, family) do
    until = until_family?(family)

    src
    |> replace_once(
      "{:ok, key, index, _kind, rows} <- held_only(st, id),",
      "{:ok, key, index, kind, rows} <- held_only(st, id),"
    )
    |> replace_once(resolved_old(until), resolved_new(until))
    |> replace_once(withdraw_tail(), withdraw_tail_new())
    |> replace_once(drop_old(until), drop_new())
    |> replace_once(idle_old(), idle_new())
    |> replace_once(floor_keep(), floor_prune())
    |> replace_once(open_held(), open_held_resolved())
    |> replace_once(held_open(), held_open_resolved())
    |> replace_once(live_arm(), live_arm_resolved())
    |> replace_once(explain_open(), explain_open_resolved())
    |> replace_every(occupy_kind(), occupy_kind_resolved())
    |> replace_if(occupy_live(), occupy_live_resolved())
    |> replace_once(row_phase(), row_phase_resolved())
    |> replace_if(earlier_halt(), earlier_halt_resolved())
    |> replace_if(while_halt(), while_halt_resolved())
    |> replace_if(scan_halt(), scan_halt_resolved())
    |> replace_if(any_held(), any_held_resolved())
    |> replace_once(held_open_row(), held_open_row_resolved())
    |> replace_if(lower_live_phase(), lower_live_phase_resolved())
    |> replace_once(walk_tail(), walk_tail_revert())
    |> replace_once(skip_head(), revert_fun(family) <> skip_head())
    |> replace_once(leaked_head(), revert_helpers(family) <> leaked_head())
    |> replace_once(revert_doc_anchor(), revert_doc(family))
  end

  defp resolved_old(true) do
    Enum.join(
      [
        "         {:ok, kind} <- open_row(rows, index, id, st),",
        "         {:ok, released, rows} <- take_released(Map.delete(rows, index), key, mark_kind(st, key, kind)),",
        "         {:ok, departed} <- remember_map(st, key, index) do",
        "      by = if rows == %{}, do: Map.delete(st.by, key), else: Map.put(st.by, key, rows)",
        "      next = %{mark_kind(st, key, kind) | by: by, id: Map.delete(st.id, id), departed: departed}"
      ],
      "\n"
    )
  end

  defp resolved_old(false) do
    Enum.join(
      [
        "         {:ok, _kind} <- open_row(rows, index, id, st),",
        "         {:ok, released, rows} <- take_released(Map.delete(rows, index), key, st),",
        "         {:ok, departed} <- remember_map(st, key, index) do",
        "      by = if rows == %{}, do: Map.delete(st.by, key), else: Map.put(st.by, key, rows)",
        "      next = %{st | by: by, id: Map.delete(st.id, id), departed: departed}"
      ],
      "\n"
    )
  end

  defp resolved_new(true) do
    Enum.join(
      [
        "         {:ok, kind} <- open_row(rows, index, id, st),",
        "         st = mark_kind(st, key, kind),",
        "         rows = Map.put(rows, index, {id, kind, :resolved}),",
        "         {:ok, released, rows} <- take_released(rows, key, st) do",
        "      next = %{st | by: Map.put(st.by, key, rows)}"
      ],
      "\n"
    )
  end

  defp resolved_new(false) do
    Enum.join(
      [
        "         {:ok, kind} <- open_row(rows, index, id, st),",
        "         rows = Map.put(rows, index, {id, kind, :resolved}),",
        "         {:ok, released, rows} <- take_released(rows, key, st) do",
        "      next = %{st | by: Map.put(st.by, key, rows)}"
      ],
      "\n"
    )
  end

  defp withdraw_tail do
    Enum.join(
      [
        "      by = if rows == %{}, do: Map.delete(st.by, key), else: Map.put(st.by, key, rows)",
        "      next = %{st | by: by, id: Map.delete(st.id, id), departed: departed}",
        "      {:ok, released, next}"
      ],
      "\n"
    )
  end

  defp withdraw_tail_new do
    Enum.join(
      [
        "      by = if rows == %{}, do: Map.delete(st.by, key), else: Map.put(st.by, key, rows)",
        "      case note_withdrawn(%{st | by: by, id: Map.delete(st.id, id), departed: departed}, id, key, index, kind) do",
        "        {:ok, next} -> {:ok, released, next}",
        "        {:error, reason} -> {:error, reason}",
        "      end"
      ],
      "\n"
    )
  end

  defp drop_old(true) do
    Enum.join(
      [
        "         :ok <- idle(rows, key) do",
        "      {:ok, %{st | departed: Map.delete(st.departed, key), kinds: Map.delete(st.kinds, key)}}"
      ],
      "\n"
    )
  end

  defp drop_old(false) do
    Enum.join(
      [
        "         :ok <- idle(rows, key) do",
        "      {:ok, %{st | departed: Map.delete(st.departed, key)}}"
      ],
      "\n"
    )
  end

  defp drop_new do
    Enum.join(
      [
        "         :ok <- idle(rows, key, st),",
        "         {:ok, next} <- forget_key(st, key, rows) do",
        "      {:ok, next}"
      ],
      "\n"
    )
  end

  defp idle_old do
    Enum.join(
      [
        "  defp idle(rows, _key) when map_size(rows) == 0, do: :ok",
        "  defp idle(_rows, key), do: {:error, {:live, key}}"
      ],
      "\n"
    )
  end

  defp idle_new do
    Enum.join(
      [
        "  defp idle(rows, key, st) do",
        "    Enum.reduce_while(rows, :ok, fn",
        "      {_ix, {id, kind, :resolved}}, :ok",
        "      when is_integer(id) and id >= 0 and is_atom(kind) ->",
        "        {:cont, :ok}",
        "",
        "      {_ix, {_id, _kind, phase}}, :ok when phase in [:open, :held] ->",
        "        {:halt, {:error, {:live, key}}}",
        "",
        "      _, :ok ->",
        "        {:halt, {:error, {:state, st}}}",
        "    end)",
        "  end",
        ""
      ],
      "\n"
    )
  end

  defp floor_keep,
    do: "          {:ok, departed} -> {:ok, %{st | departed: departed, floor: index}}"

  defp floor_prune, do: "          {:ok, departed} -> prune_resolved(st, index, departed)"

  defp open_held do
    Enum.join(
      [
        "      {:ok, {^id, kind, :held}} when is_atom(kind) -> {:error, {:held, id}}",
        "      _ -> {:error, {:state, st}}"
      ],
      "\n"
    )
  end

  defp open_held_resolved do
    Enum.join(
      [
        "      {:ok, {^id, kind, :held}} when is_atom(kind) -> {:error, {:held, id}}",
        "      {:ok, {^id, kind, :resolved}} when is_atom(kind) -> {:error, {:resolved, id}}",
        "      _ -> {:error, {:state, st}}"
      ],
      "\n"
    )
  end

  defp held_open do
    Enum.join(
      [
        "              {:ok, {^id, _kind, :open}} -> {:error, {:opened, id}}",
        "              _ -> {:error, {:state, st}}"
      ],
      "\n"
    )
  end

  defp held_open_resolved do
    Enum.join(
      [
        "              {:ok, {^id, _kind, :open}} -> {:error, {:opened, id}}",
        "              {:ok, {^id, _kind, :resolved}} -> {:error, {:resolved, id}}",
        "              _ -> {:error, {:state, st}}"
      ],
      "\n"
    )
  end

  defp live_arm do
    Enum.join(
      [
        "              {:ok, {^id, kind, phase}} when is_atom(kind) and phase in [:open, :held] ->",
        "                {:ok, phase, key, kind}"
      ],
      "\n"
    )
  end

  defp live_arm_resolved do
    Enum.join(
      [
        "              {:ok, {^id, kind, :resolved}} when is_atom(kind) ->",
        "                {:error, {:resolved, id}}",
        "",
        "              {:ok, {^id, kind, phase}} when is_atom(kind) and phase in [:open, :held] ->",
        "                {:ok, phase, key, kind}"
      ],
      "\n"
    )
  end

  # `waiting_on` is built in its own heredoc, then spliced into the
  # dispatcher. The open clause keeps twelve spaces.
  defp explain_open do
    Enum.join(
      [
        "            {:ok, {^id, kind, :open}} when is_atom(kind) ->",
        "              {:error, {:opened, id}}"
      ],
      "\n"
    )
  end

  defp explain_open_resolved do
    Enum.join(
      [
        "            {:ok, {^id, kind, :open}} when is_atom(kind) ->",
        "              {:error, {:opened, id}}",
        "",
        "            {:ok, {^id, kind, :resolved}} when is_atom(kind) ->",
        "              {:error, {:unknown, id}}"
      ],
      "\n"
    )
  end

  defp occupy_kind do
    "      when is_integer(id) and id >= 0 and is_atom(kind) and phase in [:open, :held] ->"
  end

  defp occupy_kind_resolved do
    "      when is_integer(id) and id >= 0 and is_atom(kind) and phase in [:open, :held, :resolved] ->"
  end

  defp occupy_live do
    "      when is_integer(id) and id >= 0 and is_atom(live) and phase in [:open, :held] ->"
  end

  defp occupy_live_resolved do
    "      when is_integer(id) and id >= 0 and is_atom(live) and phase in [:open, :held, :resolved] ->"
  end

  defp row_phase, do: "              phase in [:open, :held],\n       do: true"

  defp row_phase_resolved,
    do: "              phase in [:open, :held, :resolved],\n       do: true"

  # These scans are joined, then spliced. They keep the indent they
  # were written with. A resolved row continues. It is not unresolved.
  defp earlier_halt do
    Enum.join(
      [
        "             phase in [:open, :held] ->",
        "        if ix < index, do: {:cont, :blocked}, else: {:cont, acc}",
        "",
        "      _ ->",
        "        {:halt, :bad}"
      ],
      "\n"
    )
  end

  defp earlier_halt_resolved, do: resolved_cont(earlier_halt())

  defp while_halt do
    Enum.join(
      [
        "             phase in [:open, :held] ->",
        "        if kind in kinds, do: {:cont, :blocked}, else: {:cont, acc}",
        "",
        "      _ ->",
        "        {:halt, :bad}"
      ],
      "\n"
    )
  end

  defp while_halt_resolved, do: resolved_cont(while_halt())

  defp scan_halt do
    Enum.join(
      [
        "             phase in [:open, :held] ->",
        "        case keep.(ix, id, kind, phase) do",
        "          nil -> {:cont, acc}",
        "          hit -> {:cont, [hit | acc]}",
        "        end",
        "",
        "      _ ->",
        "        {:halt, :bad}"
      ],
      "\n"
    )
  end

  defp scan_halt_resolved, do: resolved_cont(scan_halt())

  defp resolved_cont(halt) do
    String.replace(
      halt,
      "\n      _ ->\n        {:halt, :bad}",
      Enum.join(
        [
          "",
          "      {ix, {id, kind, :resolved}}",
          "      when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) ->",
          "        {:cont, acc}",
          "",
          "      _ ->",
          "        {:halt, :bad}"
        ],
        "\n"
      )
    )
  end

  defp any_held do
    Enum.join(
      [
        "      {ix, {id, kind, :held}}",
        "      when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) ->",
        "        {:cont, acc}"
      ],
      "\n"
    )
  end

  defp any_held_resolved do
    any_held() <>
      "\n\n" <>
      Enum.join(
        [
          "      {ix, {id, kind, :resolved}}",
          "      when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) ->",
          "        {:cont, acc}"
        ],
        "\n"
      )
  end

  defp held_open_row do
    Enum.join(
      [
        "    {_ix, {_id, _kind, :open}}, acc ->",
        "      {:cont, acc}",
        "",
        "    _, _ ->",
        "      {:halt, :bad}"
      ],
      "\n"
    )
  end

  defp held_open_row_resolved do
    Enum.join(
      [
        "    {_ix, {_id, _kind, :open}}, acc ->",
        "      {:cont, acc}",
        "",
        "    {_ix, {_id, _kind, :resolved}}, acc ->",
        "      {:cont, acc}",
        "",
        "    _, _ ->",
        "      {:halt, :bad}"
      ],
      "\n"
    )
  end

  defp lower_live_phase do
    "          when is_integer(ix) and ix < index and phase in [:open, :held] ->"
  end

  defp lower_live_phase_resolved do
    "          when is_integer(ix) and ix < index and phase in [:open, :held, :resolved] ->"
  end

  defp walk_tail do
    "  defp walk(_disp, _seen, [other | _rest], i), do: {:error, {i, {:step, other}}}"
  end

  defp walk_tail_revert do
    Enum.join(
      [
        "  defp walk(disp, seen, [{:revert, id} | rest], i) do",
        "    case revert(disp, id) do",
        "      {:ok, disp} -> walk(disp, drop_id(seen, id), rest, i + 1)",
        "      {:error, reason} -> {:error, {i, reason}}",
        "    end",
        "  end",
        "",
        walk_tail()
      ],
      "\n"
    )
  end

  defp skip_head, do: "  def skip(state, key, index) do"
  defp leaked_head, do: "  defp leaked(disp, seen) do"

  defp revert_doc_anchor, do: "so the next step starts again."

  # The sentence is part of the emitted module. A family with no
  # `never reverted` rule keeps the text this function used to return.
  defp revert_doc(family) do
    base =
      "so the next step starts again. A family marked `may revert` keeps a resolved row until `drop_key` or `skip_below` prunes it. `revert` puts that row back to `:open` on the same id. The kind's fact is removed when no resolved row of that key and kind remains. A same-key open or resolved row that was held behind it refuses the call with `{:error, {:held_by, ids}}`. `check_trace` accepts `{:revert, id}` and drops that id's session."

    case one_way_atoms(family) do
      [] ->
        base

      _atoms ->
        base <>
          " A kind marked `never reverted` is `{:error, {:one_way, id}}` before that check."
    end
  end

  defp one_way_atoms(family) do
    for %{ctor: ctor, one_way: true} <- family.rules do
      String.to_atom(Emit.elixir_atom_name(ctor))
    end
  end

  # No one-way kind: the function text is the one an unmarked `may revert`
  # family already emitted. The guard is a wrapper around that same
  # `case`, so the `for every key` rewrite still finds its needle.
  defp revert_fun(family) do
    case one_way_atoms(family) do
      [] -> revert_fun_body()
      atoms -> revert_fun_one_way(atoms)
    end
  end

  defp revert_fun_one_way(atoms) do
    list = Enum.map_join(atoms, ", ", &inspect/1)

    Enum.join(
      [
        "  def revert(state, id) do",
        "    with {:ok, st} <- read(state),",
        "         {:ok, key, index, kind, phase, rows} <- revert_row(st, id) do",
        "      case phase do",
        "        :open ->",
        "          {:error, {:opened, id}}",
        "",
        "        :held ->",
        "          {:error, {:held, id}}",
        "",
        "        :resolved ->",
        "          if kind in [#{list}] do",
        "            {:error, {:one_way, id}}",
        "          else",
        "          case blocking(rows, index, id, kind) do",
        "            :bad ->",
        "              {:error, {:state, st}}",
        "",
        "            [] ->",
        "              rows = Map.put(rows, index, {id, kind, :open})",
        "              st = %{st | by: Map.put(st.by, key, rows)}",
        "              {:ok, forget_kind(st, key, kind)}",
        "",
        "            ids ->",
        "              {:error, {:held_by, ids}}",
        "          end",
        "          end",
        "      end",
        "    else",
        "      {:error, reason} -> {:error, reason}",
        "    end",
        "  end",
        "",
        ""
      ],
      "\n"
    )
  end

  defp revert_fun_body do
    Enum.join(
      [
        "  def revert(state, id) do",
        "    with {:ok, st} <- read(state),",
        "         {:ok, key, index, kind, phase, rows} <- revert_row(st, id) do",
        "      case phase do",
        "        :open ->",
        "          {:error, {:opened, id}}",
        "",
        "        :held ->",
        "          {:error, {:held, id}}",
        "",
        "        :resolved ->",
        "          case blocking(rows, index, id, kind) do",
        "            :bad ->",
        "              {:error, {:state, st}}",
        "",
        "            [] ->",
        "              rows = Map.put(rows, index, {id, kind, :open})",
        "              st = %{st | by: Map.put(st.by, key, rows)}",
        "              {:ok, forget_kind(st, key, kind)}",
        "",
        "            ids ->",
        "              {:error, {:held_by, ids}}",
        "          end",
        "      end",
        "    else",
        "      {:error, reason} -> {:error, reason}",
        "    end",
        "  end",
        "",
        ""
      ],
      "\n"
    )
  end

  defp revert_helpers(family) do
    Enum.join(
      [
        revert_row_src(),
        "",
        blocking_src(family),
        "",
        forget_src(),
        "",
        ""
      ],
      "\n"
    )
  end

  defp revert_row_src do
    Enum.join(
      [
        "  defp revert_row(st, id) do",
        "    case Map.fetch(st.id, id) do",
        "      {:ok, {key, index}} when is_integer(index) and index >= 0 ->",
        "        case Map.fetch(st.by, key) do",
        "          {:ok, rows} when is_map(rows) ->",
        "            case Map.fetch(rows, index) do",
        "              {:ok, {^id, kind, phase}}",
        "              when is_atom(kind) and phase in [:open, :held, :resolved] ->",
        "                {:ok, key, index, kind, phase, rows}",
        "",
        "              _ ->",
        "                {:error, {:state, st}}",
        "            end",
        "",
        "          _ ->",
        "            {:error, {:state, st}}",
        "        end",
        "",
        "      {:ok, _} ->",
        "        {:error, {:state, st}}",
        "",
        "      :error ->",
        "        if withdrawn_id?(st, id) do",
        "          {:error, {:withdrawn, id}}",
        "        else",
        "          {:error, {:unknown, id}}",
        "        end",
        "    end",
        "  end",
        "",
        "  defp withdrawn_id?(st, id) do",
        "    case Map.get(st, :withdrawn) do",
        "      %{^id => {_key, index}} when is_integer(index) -> true",
        "      %{^id => {_key, index, kind}} when is_integer(index) and is_atom(kind) -> true",
        "      _ -> false",
        "    end",
        "  end"
      ],
      "\n"
    )
  end

  defp blocking_src(family) do
    holds = hold_list(family)
    ranked = Enum.any?(holds, &(&1 in [:earlier, :any]))
    named = Enum.any?(holds, &match?({:named, _}, &1))
    ix = if ranked, do: "ix", else: "_ix"
    index = if ranked, do: "index", else: "_index"
    kind = if named, do: "kind", else: "_kind"

    arms =
      holds
      |> Enum.flat_map(fn
        :never ->
          ["      :never -> false"]

        :earlier ->
          ["      :earlier -> ix > index"]

        :any ->
          ["      :any -> ix > index"]

        {:named, _} ->
          ["      {:named, %{while: while, until: until}} -> kind in while or kind in until"]

        _ ->
          []
      end)
      |> Enum.uniq()

    # A family whose holds are only `never` cannot block a revert.
    # `blocks_revert?` then returns `false` or `:bad`, and a `true` arm
    # is a warning.
    verdict =
      if ranked or named do
        [
          "              :bad -> {:halt, :bad}",
          "              true -> {:cont, [{ix, oid} | acc]}",
          "              false -> {:cont, acc}"
        ]
      else
        [
          "              :bad -> {:halt, :bad}",
          "              false -> {:cont, acc}"
        ]
      end

    Enum.join(
      [
        "  defp blocking(rows, index, id, kind) do",
        "    rows",
        "    |> Enum.reduce_while([], fn",
        "      {ix, {oid, okind, phase}}, acc",
        "      when is_integer(ix) and is_integer(oid) and is_atom(okind) and",
        "             phase in [:open, :held, :resolved] ->",
        "        cond do",
        "          oid == id or phase not in [:open, :resolved] ->",
        "            {:cont, acc}",
        "",
        "          true ->",
        "            case blocks_revert?(ix, index, okind, kind) do",
        Enum.join(verdict, "\n"),
        "            end",
        "        end",
        "",
        "      _, _ ->",
        "        {:halt, :bad}",
        "    end)",
        "    |> case do",
        "      :bad ->",
        "        :bad",
        "",
        "      hits ->",
        "        hits |> Enum.sort() |> Enum.map(fn {_ix, oid} -> oid end)",
        "    end",
        "  end",
        "",
        "  # `any` names no kind. A later creation index was held behind an",
        "  # earlier one. The earlier row does not block the later one.",
        "  # Only the holds this family returns are clauses. A heredoc would",
        "  # reserve the name, and a dead clause is a warning.",
        "  defp blocks_revert?(#{ix}, #{index}, other, #{kind}) do",
        "    case rule(other) do",
        Enum.join(arms, "\n"),
        "      _ -> :bad",
        "    end",
        "  end"
      ],
      "\n"
    )
  end

  defp forget_src do
    Enum.join(
      [
        "  defp forget_kind(st, key, kind) do",
        "    case Map.fetch(st, :kinds) do",
        "      {:ok, kinds} when is_map(kinds) ->",
        "        if resolved_left?(st, key, kind) do",
        "          st",
        "        else",
        "          %{st | kinds: drop_kind(kinds, key, kind)}",
        "        end",
        "",
        "      _ ->",
        "        st",
        "    end",
        "  end",
        "",
        "  defp resolved_left?(st, key, kind) do",
        "    case Map.get(st.by, key) do",
        "      rows when is_map(rows) ->",
        "        Enum.any?(rows, fn",
        "          {_ix, {_id, ^kind, :resolved}} -> true",
        "          _ -> false",
        "        end)",
        "",
        "      _ ->",
        "        false",
        "    end",
        "  end",
        "",
        "  defp drop_kind(kinds, key, kind) do",
        "    case Map.get(kinds, key) do",
        "      inner when is_map(inner) ->",
        "        inner = Map.delete(inner, kind)",
        "        if inner == %{}, do: Map.delete(kinds, key), else: Map.put(kinds, key, inner)",
        "",
        "      _ ->",
        "        Map.delete(kinds, key)",
        "    end",
        "  end",
        "",
        "  defp forget_key(st, key, rows) do",
        "    ids =",
        "      Enum.reduce(rows, st.id, fn",
        "        {_ix, {id, _kind, :resolved}}, ids when is_integer(id) -> Map.delete(ids, id)",
        "        _, ids -> ids",
        "      end)",
        "",
        "    st = %{st | id: ids, by: Map.delete(st.by, key), departed: Map.delete(st.departed, key)}",
        "",
        "    with {:ok, st} <- forget_key_kinds(st, key) do",
        "      forget_key_withdrawn(st, key)",
        "    end",
        "  end",
        "",
        "  defp forget_key_kinds(st, key) do",
        "    case Map.fetch(st, :kinds) do",
        "      :error -> {:ok, st}",
        "      {:ok, kinds} when is_map(kinds) -> {:ok, %{st | kinds: Map.delete(kinds, key)}}",
        "      {:ok, _} -> {:error, {:state, st}}",
        "    end",
        "  end",
        "",
        "  defp forget_key_withdrawn(st, key) do",
        "    case Map.fetch(st, :withdrawn) do",
        "      :error ->",
        "        {:ok, st}",
        "",
        "      {:ok, withdrawn} when is_map(withdrawn) ->",
        "        kept =",
        "          Map.reject(withdrawn, fn",
        "            {_id, {^key, _index}} -> true",
        "            {_id, {^key, _index, _kind}} -> true",
        "            _ -> false",
        "          end)",
        "",
        "        if map_size(kept) == map_size(withdrawn) do",
        "          {:ok, st}",
        "        else",
        "          {:ok, %{st | withdrawn: kept}}",
        "        end",
        "",
        "      {:ok, _} ->",
        "        {:error, {:state, st}}",
        "    end",
        "  end",
        "",
        "  defp note_withdrawn(st, id, key, index, kind) do",
        "    case Map.get(st, :withdrawn, %{}) do",
        "      withdrawn when is_map(withdrawn) ->",
        "        {:ok, Map.put(st, :withdrawn, Map.put(withdrawn, id, {key, index, kind}))}",
        "",
        "      _ ->",
        "        {:error, {:state, st}}",
        "    end",
        "  end",
        "",
        "  defp prune_resolved(st, floor, departed) do",
        "    st = %{st | departed: departed, floor: floor}",
        "",
        "    case drop_resolved_rows(st, floor) do",
        "      {:ok, st} -> prune_withdrawn_ids(st, floor)",
        "      {:error, reason} -> {:error, reason}",
        "    end",
        "  end",
        "",
        "  defp drop_resolved_rows(st, floor) do",
        "    Enum.reduce_while(st.by, {:ok, st}, fn",
        "      {key, rows}, {:ok, st} when is_map(rows) ->",
        "        {drop, keep} =",
        "          Enum.split_with(rows, fn",
        "            {ix, {id, kind, :resolved}}",
        "            when is_integer(ix) and ix <= floor and is_integer(id) and is_atom(kind) ->",
        "              true",
        "",
        "            _ ->",
        "              false",
        "          end)",
        "",
        "        if drop == [] do",
        "          {:cont, {:ok, st}}",
        "        else",
        "          ids = Enum.reduce(drop, st.id, fn {_ix, {id, _, _}}, ids -> Map.delete(ids, id) end)",
        "",
        "          by =",
        "            if keep == [] do",
        "              Map.delete(st.by, key)",
        "            else",
        "              Map.put(st.by, key, Map.new(keep))",
        "            end",
        "",
        "          st = %{st | id: ids, by: by}",
        "",
        "          st =",
        "            Enum.reduce(drop, st, fn {_ix, {_id, kind, _}}, st -> forget_kind(st, key, kind) end)",
        "",
        "          {:cont, {:ok, st}}",
        "        end",
        "",
        "      _, {:ok, st} ->",
        "        {:halt, {:error, {:state, st}}}",
        "    end)",
        "  end",
        "",
        "  defp prune_withdrawn_ids(st, floor) do",
        "    case Map.fetch(st, :withdrawn) do",
        "      :error ->",
        "        {:ok, st}",
        "",
        "      {:ok, withdrawn} when is_map(withdrawn) ->",
        "        kept =",
        "          Map.reject(withdrawn, fn",
        "            {_id, {_key, ix}} when is_integer(ix) and ix <= floor -> true",
        "            {_id, {_key, ix, _kind}} when is_integer(ix) and ix <= floor -> true",
        "            _ -> false",
        "          end)",
        "",
        "        if map_size(kept) == map_size(withdrawn) do",
        "          {:ok, st}",
        "        else",
        "          {:ok, %{st | withdrawn: kept}}",
        "        end",
        "",
        "      {:ok, _} ->",
        "        {:error, {:state, st}}",
        "    end",
        "  end"
      ],
      "\n"
    )
  end

  defp name_calls(src) do
    src
    |> replace_once("phase_of(rows, hold, index, st)", "phase_of(rows, hold, index, st, key)")
    |> replace_once("not blocked?(rows, kind, ix)", "not blocked?(rows, kind, ix, st, key)")
  end

  defp until_fields(src) do
    src
    |> replace_once(
      "def new, do: %{n: 0, by: %{}, id: %{}, departed: %{}, floor: -1}",
      "def new, do: %{n: 0, by: %{}, id: %{}, departed: %{}, floor: -1, kinds: %{}}"
    )
    |> replace_once(
      "defp read(%{n: n, by: by, id: ids, departed: departed, floor: floor} = st)\n       when is_integer(n) and n >= 0 and is_map(by) and is_map(ids) and is_map(departed) and\n              is_integer(floor) and floor >= -1 do",
      "defp read(%{n: n, by: by, id: ids, departed: departed, floor: floor, kinds: kinds} = st)\n       when is_integer(n) and n >= 0 and is_map(by) and is_map(ids) and is_map(departed) and\n              is_map(kinds) and is_integer(floor) and floor >= -1 do"
    )
    |> replace_once(
      Enum.join(
        [
          "{:ok, _kind} <- open_row(rows, index, id, st),",
          "         {:ok, released, rows} <- take_released(Map.delete(rows, index), key, st),",
          "         {:ok, departed} <- remember_map(st, key, index) do",
          "      by = if rows == %{}, do: Map.delete(st.by, key), else: Map.put(st.by, key, rows)",
          "      next = %{st | by: by, id: Map.delete(st.id, id), departed: departed}"
        ],
        "\n"
      ),
      Enum.join(
        [
          "{:ok, kind} <- open_row(rows, index, id, st),",
          "         {:ok, released, rows} <- take_released(Map.delete(rows, index), key, mark_kind(st, key, kind)),",
          "         {:ok, departed} <- remember_map(st, key, index) do",
          "      by = if rows == %{}, do: Map.delete(st.by, key), else: Map.put(st.by, key, rows)",
          "      next = %{mark_kind(st, key, kind) | by: by, id: Map.delete(st.id, id), departed: departed}"
        ],
        "\n"
      )
    )
    |> replace_once(
      "{:ok, %{st | departed: Map.delete(st.departed, key)}}",
      "{:ok, %{st | departed: Map.delete(st.departed, key), kinds: Map.delete(st.kinds, key)}}"
    )
  end

  # The heredoc above is the 0.22.22 dispatcher. No contract, and
  # `may redeliver` alone, return that text unchanged. `idempotent init`
  # splices three exact phrases. `dense` without `in order` splices the
  # gap check onto that same `fresh` and keeps `{prefix, gaps}`.
  # `in order` replaces the departed record with `{seen, prefix}` and
  # does not also run the waiver splice: one `fresh` carries the waiver,
  # the late arrival, and the gap. `skip` drops that entry's run-time
  # check. A live row of an index stays a duplicate, so one index is
  # never two live rows.
  defp apply_contracts(src, family) do
    in_order = order_mode(family)
    dense = dense_mode(family)
    waiver = waiver_mode(family)

    cond do
      in_order != :none ->
        apply_in_order(src, in_order, dense, waiver)

      waiver != :none or dense == :assert ->
        src = apply_waiver(src, waiver)
        if dense == :assert, do: apply_dense(src), else: src

      true ->
        src
    end
  end

  defp order_mode(%{in_order: %{skip: true}}), do: :skip
  defp order_mode(%{in_order: %{skip: false}}), do: :assert
  defp order_mode(_family), do: :none

  defp dense_mode(%{dense: %{skip: true}}), do: :skip
  defp dense_mode(%{dense: %{skip: false}}), do: :assert
  defp dense_mode(_family), do: :none

  defp waiver_mode(%{waiver: %{skip: true}}), do: :skip
  defp waiver_mode(%{waiver: %{skip: false}}), do: :assert
  defp waiver_mode(_family), do: :none

  defp apply_waiver(src, :none), do: src

  defp apply_waiver(src, mode) do
    src
    |> replace_once(fresh_call(:none), fresh_call(mode))
    |> replace_once(fresh_block(:none), fresh_block(mode))
    |> replace_once(already_clause(:none), already_clause(mode))
  end

  defp replace_once(src, old, new) do
    case String.split(src, old, parts: 3) do
      [pre, post] -> pre <> new <> post
      _ -> raise "dispatcher is missing a unique #{inspect(old)}"
    end
  end

  defp replace_every(src, old, new) do
    if String.contains?(src, old) do
      String.replace(src, old, new)
    else
      raise "dispatcher is missing #{inspect(old)}"
    end
  end

  defp replace_if(src, old, new), do: String.replace(src, old, new)

  defp fresh_call(:none), do: ":ok <- fresh(rows, key, index, st),"
  defp fresh_call(_mode), do: ":ok <- fresh(rows, key, index, st, kind),"

  defp already_clause(:skip), do: ":already -> {:ok, st.departed}"
  defp already_clause(_mode), do: ":already -> {:error, {:state, st}}"

  # Post-dedent text of the 0.22.22 `fresh/4`, and the waiver variants.
  # Joined lines, not a heredoc: a heredoc here would be scanned as a
  # host helper.
  defp fresh_block(:none) do
    Enum.join(
      [
        "  defp fresh(rows, key, index, st) do",
        "    case Map.fetch(rows, index) do",
        "      {:ok, {id, kind, phase}}",
        "      when is_integer(id) and id >= 0 and is_atom(kind) and phase in [:open, :held] ->",
        "        {:error, {:duplicate, key, index}}",
        "",
        "      {:ok, _} ->",
        "        {:error, {:state, st}}",
        "",
        "      :error ->",
        "        case record(st, key) do",
        "          {:error, reason} ->",
        "            {:error, reason}",
        "",
        "          {:ok, {prefix, gaps}} ->",
        "            if index <= st.floor or index <= prefix or Map.has_key?(gaps, index) do",
        "              {:error, {:departed, key, index}}",
        "            else",
        "              :ok",
        "            end",
        "        end",
        "    end",
        "  end",
        ""
      ],
      "\n"
    )
  end

  defp fresh_block(mode) do
    live =
      if mode == :skip do
        ["        {:error, {:duplicate, key, index}}"]
      else
        [
          "        if kind == :init and live == :init do",
          "          {:error, {:contract, :idempotent_init, key, index}}",
          "        else",
          "          {:error, {:duplicate, key, index}}",
          "        end"
        ]
      end

    departed =
      if mode == :skip do
        [
          "            if kind == :init do",
          "              :ok",
          "            else",
          "              {:error, {:departed, key, index}}",
          "            end"
        ]
      else
        [
          "            if kind == :init do",
          "              {:error, {:contract, :idempotent_init, key, index}}",
          "            else",
          "              {:error, {:departed, key, index}}",
          "            end"
        ]
      end

    Enum.join(
      [
        "  defp fresh(rows, key, index, st, kind) do",
        "    case Map.fetch(rows, index) do",
        "      {:ok, {id, live, phase}}",
        "      when is_integer(id) and id >= 0 and is_atom(live) and phase in [:open, :held] ->"
      ] ++
        live ++
        [
          "",
          "      {:ok, _} ->",
          "        {:error, {:state, st}}",
          "",
          "      :error ->",
          "        case record(st, key) do",
          "          {:error, reason} ->",
          "            {:error, reason}",
          "",
          "          {:ok, {prefix, gaps}} ->",
          "            if index <= st.floor or index <= prefix or Map.has_key?(gaps, index) do"
        ] ++
        departed ++
        [
          "            else",
          "              :ok",
          "            end",
          "        end",
          "    end",
          "  end",
          ""
        ],
      "\n"
    )
  end

  # `in order` does not call `apply_waiver/2`. One `fresh` carries the
  # waiver, the late arrival, and a dense gap, and the departed record
  # becomes `{seen, prefix}`.
  defp apply_in_order(src, order, dense, waiver) do
    src
    |> replace_once(arrive_chain(), arrive_chain_order())
    |> replace_once(fresh_block(:none), waterline_fresh(order, dense, waiver))
    |> replace_once(skip_gaps(), skip_waterline())
    |> replace_span(gaps_record_start(), not_live_start(), waterline_record())
    |> replace_span(gaps_doc_start(), finish_doc_start(), waterline_doc(order, dense))
  end

  defp apply_dense(src) do
    src
    |> replace_once(dense_ok(), dense_gap())
    |> replace_once(record_start(), index_gap_fun() <> record_start())
  end

  defp replace_span(src, start_marker, end_marker, new) do
    case String.split(src, start_marker, parts: 2) do
      [pre, rest] ->
        case String.split(rest, end_marker, parts: 2) do
          [_old, post] ->
            pre <> new <> end_marker <> post

          _ ->
            raise "dispatcher is missing the end of #{inspect(start_marker)}"
        end

      _ ->
        raise "dispatcher is missing #{inspect(start_marker)}"
    end
  end

  defp arrive_chain do
    Enum.join(
      [
        "         :ok <- fresh(rows, key, index, st),",
        "         {:ok, phase} <- phase_of(rows, hold, index, st) do",
        "      id = st.n",
        "      rows = Map.put(rows, index, {id, kind, phase})",
        "      next = %{st | n: id + 1, by: Map.put(st.by, key, rows), id: Map.put(st.id, id, {key, index})}"
      ],
      "\n"
    )
  end

  defp arrive_chain_order do
    Enum.join(
      [
        "         {:ok, departed} <- fresh(rows, key, index, st, kind),",
        "         {:ok, phase} <- phase_of(rows, hold, index, st) do",
        "      id = st.n",
        "      rows = Map.put(rows, index, {id, kind, phase})",
        "      next = %{st | n: id + 1, by: Map.put(st.by, key, rows), id: Map.put(st.id, id, {key, index}), departed: departed}"
      ],
      "\n"
    )
  end

  defp skip_gaps do
    Enum.join(
      [
        "            {:ok, {prefix, gaps}} ->",
        "              case store_departure(st.departed, key, prefix, gaps, st.floor, index) do",
        "                :already -> {:ok, st}",
        "                {:ok, departed} -> {:ok, %{st | departed: departed}}",
        "              end"
      ],
      "\n"
    )
  end

  defp skip_waterline do
    Enum.join(
      [
        "            {:ok, {seen, prefix}} ->",
        "              if index <= prefix do",
        "                {:ok, st}",
        "              else",
        "                {:ok, %{st | departed: Map.put(st.departed, key, {max(seen, index), index})}}",
        "              end"
      ],
      "\n"
    )
  end

  defp gaps_record_start, do: "  # `P` is -1 when the key has no record."
  defp not_live_start, do: "  defp not_live(rows, key, index, st) do\n"
  defp gaps_doc_start, do: "Per key, `departed` stores a prefix `P`"
  defp finish_doc_start, do: "`finish` takes this"
  defp record_start, do: "  defp record(st, key) do\n"

  defp dense_ok do
    Enum.join(
      [
        "            else",
        "              :ok",
        "            end"
      ],
      "\n"
    )
  end

  defp dense_gap do
    Enum.join(
      [
        "            else",
        "              if index_gap?(rows, prefix, gaps, index) do",
        "                {:error, {:contract, :dense, key, index}}",
        "              else",
        "                :ok",
        "              end",
        "            end"
      ],
      "\n"
    )
  end

  defp index_gap_fun do
    Enum.join(
      [
        "  defp index_gap?(rows, prefix, gaps, index) do",
        "    if index > prefix + 1 do",
        "      Enum.any?((prefix + 1)..(index - 1)//1, fn j ->",
        "        not Map.has_key?(gaps, j) and not Map.has_key?(rows, j)",
        "      end)",
        "    else",
        "      false",
        "    end",
        "  end",
        "",
        ""
      ],
      "\n"
    )
  end

  defp waterline_fresh(order, dense, waiver) do
    kind = if waiver == :none, do: "_kind", else: "kind"

    live_body =
      if waiver == :assert do
        [
          "        if kind == :init and live == :init do",
          "          {:error, {:contract, :idempotent_init, key, index}}",
          "        else",
          "          {:error, {:duplicate, key, index}}",
          "        end"
        ]
      else
        ["        {:error, {:duplicate, key, index}}"]
      end

    covered =
      cond do
        waiver == :assert ->
          [
            "                if kind == :init do",
            "                  {:error, {:contract, :idempotent_init, key, index}}",
            "                else",
            "                  {:error, {:departed, key, index}}",
            "                end"
          ]

        waiver == :skip ->
          [
            "                if kind == :init do",
            "                  {:ok, note_arrival(st.departed, key, seen, prefix, index)}",
            "                else",
            "                  {:error, {:departed, key, index}}",
            "                end"
          ]

        true ->
          ["                {:error, {:departed, key, index}}"]
      end

    late =
      if order == :assert do
        [
          "              index <= seen ->",
          "                {:error, {:contract, :in_order, key, index}}"
        ]
      else
        []
      end

    gap =
      if dense == :assert do
        [
          "              index > seen + 1 ->",
          "                {:error, {:contract, :dense, key, index}}"
        ]
      else
        []
      end

    Enum.join(
      [
        "  defp fresh(rows, key, index, st, #{kind}) do",
        "    case Map.fetch(rows, index) do",
        "      {:ok, {id, live, phase}}",
        "      when is_integer(id) and id >= 0 and is_atom(live) and phase in [:open, :held] ->"
      ] ++
        live_body ++
        [
          "",
          "      {:ok, _} ->",
          "        {:error, {:state, st}}",
          "",
          "      :error ->",
          "        case record(st, key) do",
          "          {:error, reason} ->",
          "            {:error, reason}",
          "",
          "          {:ok, {seen, prefix}} ->",
          "            cond do",
          "              index <= st.floor or index <= prefix ->"
        ] ++
        covered ++
        late ++
        gap ++
        [
          "              true ->",
          "                {:ok, note_arrival(st.departed, key, seen, prefix, index)}",
          "            end",
          "        end",
          "    end",
          "  end",
          ""
        ],
      "\n"
    )
  end

  defp waterline_record do
    Enum.join(
      [
        "  # `{seen, prefix}` replaces the gap map. `seen` is the highest",
        "  # accepted index, or -1. `prefix` is the waterline: every index",
        "  # at or below it has departed. A missing key is `{-1, -1}`.",
        "  # `seen` is at least `prefix`. An out-of-order departure, while a",
        "  # smaller index of the key is still live, does not move `prefix`",
        "  # and is not stored on its own. A later arrival of that index is",
        "  # the in-order refusal while the check is on. When nothing smaller",
        "  # is live, `prefix` jumps to the departing index and the range",
        "  # below it, including holes, has left. `skip` raises both numbers",
        "  # to that index. A live row below the new waterline stays live,",
        "  # and leaving it writes nothing. `skip_below` raises `prefix` to",
        "  # the floor and drops a key whose `seen` is then covered.",
        "  defp record(st, key) do",
        "    case Map.fetch(st.departed, key) do",
        "      :error ->",
        "        {:ok, {-1, -1}}",
        "",
        "      {:ok, {seen, prefix}}",
        "      when is_integer(seen) and seen >= -1 and is_integer(prefix) and prefix >= -1 and",
        "             seen >= prefix ->",
        "        {:ok, {seen, prefix}}",
        "",
        "      _ ->",
        "        {:error, {:state, st}}",
        "    end",
        "  end",
        "",
        "  defp note_arrival(departed, key, seen, prefix, index) do",
        "    Map.put(departed, key, {max(seen, index), prefix})",
        "  end",
        "",
        "  defp remember_map(st, key, index) do",
        "    cond do",
        "      index <= st.floor ->",
        "        {:ok, st.departed}",
        "",
        "      true ->",
        "        case record(st, key) do",
        "          {:error, reason} ->",
        "            {:error, reason}",
        "",
        "          {:ok, {seen, prefix}} ->",
        "            if index <= prefix do",
        "              {:ok, st.departed}",
        "            else",
        "              prefix =",
        "                if index == prefix + 1 or not lower_live?(st, key, index) do",
        "                  index",
        "                else",
        "                  prefix",
        "                end",
        "",
        "              {:ok, Map.put(st.departed, key, {seen, prefix})}",
        "            end",
        "        end",
        "    end",
        "  end",
        "",
        "  defp lower_live?(st, key, index) do",
        "    case Map.get(st.by, key) do",
        "      rows when is_map(rows) ->",
        "        Enum.any?(rows, fn",
        "          {ix, {_id, _kind, phase}}",
        "          when is_integer(ix) and ix < index and phase in [:open, :held] ->",
        "            true",
        "",
        "          _ ->",
        "            false",
        "        end)",
        "",
        "      _ ->",
        "        false",
        "    end",
        "  end",
        "",
        "  defp compact_departed(st, floor) do",
        "    Enum.reduce_while(st.departed, {:ok, %{}}, fn {key, rec}, {:ok, acc} ->",
        "      case squash_record(rec, floor, st) do",
        "        {:error, reason} -> {:halt, {:error, reason}}",
        "        :drop -> {:cont, {:ok, acc}}",
        "        {:keep, kept} -> {:cont, {:ok, Map.put(acc, key, kept)}}",
        "      end",
        "    end)",
        "  end",
        "",
        "  defp squash_record({seen, prefix}, floor, _st)",
        "       when is_integer(seen) and seen >= -1 and is_integer(prefix) and prefix >= -1 and",
        "              seen >= prefix do",
        "    prefix = if prefix < floor, do: floor, else: prefix",
        "",
        "    if seen <= floor do",
        "      :drop",
        "    else",
        "      {:keep, {seen, prefix}}",
        "    end",
        "  end",
        "",
        "  defp squash_record(_rec, _floor, st), do: {:error, {:state, st}}",
        "",
        ""
      ],
      "\n"
    )
  end

  defp waterline_doc(order, dense) do
    late =
      if order == :assert do
        [
          "  An index above the waterline and at or below `seen` is",
          "  `{:error, {:contract, :in_order, key, index}}`."
        ]
      else
        [
          "  The in-order check is off. An index above the waterline and at",
          "  or below `seen` is accepted."
        ]
      end

    gap =
      if dense == :assert do
        [
          "  An index above `seen + 1` is",
          "  `{:error, {:contract, :dense, key, index}}`."
        ]
      else
        []
      end

    Enum.join(
      [
        "Per key, `departed` stores `{seen, prefix}`. `seen` is the highest",
        "  accepted creation index, or -1. `prefix` is the waterline: every",
        "  index at or below it has departed. Both start at -1. A missing key",
        "  is that pair. There is no map of departed indices. `seen` is at",
        "  least `prefix`. The state also stores one `floor`, starting at -1.",
        "  An index at or below `floor` or `prefix` has left."
      ] ++
        late ++
        gap ++
        [
          "  On departure the waterline jumps to that index when no live row",
          "  of the key has a smaller index, and the indices in between have",
          "  left. A departure that still has a smaller live row does not move",
          "  the waterline, and that index is not stored on its own. A later",
          "  arrival of it is refused while the in-order check is on, and it",
          "  is accepted when the check is off. `skip` raises `seen` and",
          "  `prefix` to that index. A live row below the new waterline stays",
          "  live, and when it leaves the departure writes nothing.",
          "  `skip_below` raises `prefix` up to the floor and drops a key",
          "  whose `seen` is then at or below the floor. `seen` above the floor",
          "  is kept. `drop_key` deletes one key's pair when that key has no",
          "  live row. The floor stays. "
        ],
      "\n"
    )
  end

  # `hold_of` only passes a hold this family's `rule` returns. A clause for
  # any other hold is unused, and Elixir 1.20 rejects the generated module.
  defp phase_bodies(family) do
    if named_family?(family), do: named_phase_bodies(family), else: classic_phase_bodies(family)
  end

  defp classic_phase_bodies(family) do
    holds = hold_list(family)

    clauses =
      Enum.map(holds, fn
        :never ->
          "defp phase_of(_rows, :never, _index, _st), do: {:ok, :open}"

        :earlier ->
          earlier_phase()

        :any ->
          any_phase()

        hold ->
          "defp phase_of(_rows, #{inspect(hold)}, _index, st), do: {:error, {:state, st}}"
      end)

    helpers =
      Enum.flat_map(holds, fn
        :earlier -> [earlier_scan()]
        :any -> [any_scan()]
        _ -> []
      end)

    case clauses do
      [] -> "defp phase_of(_rows, _hold, _index, st), do: {:error, {:state, st}}"
      _ -> Enum.join(clauses ++ helpers, "\n\n")
    end
  end

  # A clause for a hold `rule` never returns is dead, and Elixir rejects it.
  # These bodies are joined, not heredocs: a heredoc is scanned as a host
  # helper, and `blocked?` would then reserve a run name.
  defp blocked_body(family) do
    if named_family?(family), do: named_blocked_body(family), else: classic_blocked_body(family)
  end

  defp classic_blocked_body(family) do
    arms =
      Enum.flat_map(hold_list(family), fn
        :earlier ->
          [
            Enum.join(
              [
                "    :earlier ->",
                "      Enum.any?(rows, fn {ix, {_id, _kind, phase}} ->",
                "        ix < index and phase in [:open, :held]",
                "      end)"
              ],
              "\n"
            )
          ]

        :any ->
          [
            Enum.join(
              [
                "    :any ->",
                "      Enum.any?(rows, fn {ix, {_id, _kind, phase}} ->",
                "        ix != index and phase == :open",
                "      end)"
              ],
              "\n"
            )
          ]

        _ ->
          []
      end)

    if arms == [] do
      "defp blocked?(_rows, _kind, _index), do: true"
    else
      Enum.join(
        [
          "defp blocked?(rows, kind, index) do",
          "  case rule(kind) do",
          Enum.join(arms, "\n"),
          "    _ ->",
          "      true",
          "  end",
          "end"
        ],
        "\n"
      )
    end
  end

  # At most one `any` instance of a key opens. The least creation index
  # wins. A release that also opens some other kind leaves the `any` rows
  # held: opening that other kind is an open instance of the key.
  defp one_body(family) do
    if :any in hold_list(family) do
      Enum.join(
        [
          "defp one_of_any(released) do",
          "  case Enum.split_with(released, fn {_ix, _id, kind} -> rule(kind) == :any end) do",
          "    {[], rest} ->",
          "      rest",
          "",
          "    {anys, rest} ->",
          "      keep = Enum.min_by(anys, fn {ix, id, _kind} -> {ix, id} end)",
          "      if rest == [], do: [keep], else: rest",
          "  end",
          "end"
        ],
        "\n"
      )
    else
      "defp one_of_any(released), do: released"
    end
  end

  defp hold_list(family) do
    family.rules
    |> Enum.flat_map(fn
      %{hold: {:once, _}} -> []
      %{hold: hold} -> [hold]
    end)
    |> Enum.uniq()
  end

  # A heredoc here would be scanned as a parent helper. `earlier?` is a
  # child function, and a `?` name is not a run.
  defp earlier_phase do
    Enum.join(
      [
        "defp phase_of(rows, :earlier, index, st) do",
        "  case earlier?(rows, index) do",
        "    :clear -> {:ok, :open}",
        "    :blocked -> {:ok, :held}",
        "    :bad -> {:error, {:state, st}}",
        "  end",
        "end"
      ],
      "\n"
    )
  end

  defp any_phase do
    Enum.join(
      [
        "defp phase_of(rows, :any, index, st) do",
        "  case any_open?(rows, index) do",
        "    :clear -> {:ok, :open}",
        "    :blocked -> {:ok, :held}",
        "    :bad -> {:error, {:state, st}}",
        "  end",
        "end"
      ],
      "\n"
    )
  end

  defp any_scan do
    Enum.join(
      [
        "defp any_open?(rows, index) do",
        "  Enum.reduce_while(rows, :clear, fn entry, acc ->",
        "    case entry do",
        "      {ix, {id, kind, :open}}",
        "      when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) ->",
        "        if ix != index, do: {:cont, :blocked}, else: {:cont, acc}",
        "",
        "      {ix, {id, kind, :held}}",
        "      when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) ->",
        "        {:cont, acc}",
        "",
        "      _ ->",
        "        {:halt, :bad}",
        "    end",
        "  end)",
        "end"
      ],
      "\n"
    )
  end

  defp earlier_scan do
    Enum.join(
      [
        "defp earlier?(rows, index) do",
        "  Enum.reduce_while(rows, :clear, fn entry, acc ->",
        "    case entry do",
        "      {ix, {id, kind, phase}}",
        "      when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) and",
        "             phase in [:open, :held] ->",
        "        if ix < index, do: {:cont, :blocked}, else: {:cont, acc}",
        "",
        "      _ ->",
        "        {:halt, :bad}",
        "    end",
        "  end)",
        "end"
      ],
      "\n"
    )
  end

  defp held_body(family) do
    holds = hold_list(family)

    if :earlier in holds or :any in holds or named_family?(family) do
      Enum.join(
        [
          "defp held_rows(rows) do",
          "  Enum.reduce_while(rows, [], fn",
          "    {ix, {id, kind, :held}}, acc ->",
          "      if #{held_pred(holds)},",
          "        do: {:cont, [{ix, id, kind} | acc]},",
          "        else: {:halt, :bad}",
          "",
          "    {_ix, {_id, _kind, :open}}, acc ->",
          "      {:cont, acc}",
          "",
          "    _, _ ->",
          "      {:halt, :bad}",
          "  end)",
          "end"
        ],
        "\n"
      )
    else
      Enum.join(
        [
          "defp held_rows(rows) do",
          "  Enum.reduce_while(rows, [], fn",
          "    {_ix, {_id, _kind, :held}}, _acc ->",
          "      {:halt, :bad}",
          "",
          "    {_ix, {_id, _kind, :open}}, acc ->",
          "      {:cont, acc}",
          "",
          "    _, _ ->",
          "      {:halt, :bad}",
          "  end)",
          "end"
        ],
        "\n"
      )
    end
  end

  defp held_pred(holds) do
    named = Enum.any?(holds, &match?({:named, _}, &1))

    classic =
      cond do
        :earlier in holds and :any in holds -> "rule(kind) in [:earlier, :any]"
        :earlier in holds -> "rule(kind) == :earlier"
        :any in holds -> "rule(kind) == :any"
        true -> nil
      end

    cond do
      named and classic != nil -> "(#{classic} or match?({:named, _}, rule(kind)))"
      named -> "match?({:named, _}, rule(kind))"
      true -> classic
    end
  end

  defp rule_clause(%{ctor: ctor, hold: {:named, %{while: while, until: until}}}) do
    atom = String.to_atom(Emit.elixir_atom_name(ctor))

    "defp rule(#{inspect(atom)}), do: {:named, %{while: #{emit_atoms(while)}, until: #{emit_atoms(until)}}}"
  end

  defp rule_clause(%{ctor: ctor, hold: hold}) do
    atom = String.to_atom(Emit.elixir_atom_name(ctor))
    "defp rule(#{inspect(atom)}), do: #{Muro.Emit.Order.inspect(hold)}"
  end

  defp emit_atoms(names) do
    names
    |> Enum.map(&String.to_atom(Emit.elixir_atom_name(&1)))
    |> Muro.Emit.Order.inspect()
  end

  defp named_family?(family) do
    Enum.any?(family.rules, &match?({:named, _}, &1.hold))
  end

  defp until_family?(family) do
    Enum.any?(family.rules, fn
      %{hold: {:named, %{until: until}}} -> until != []
      %{hold: {:once, _}} -> true
      _ -> false
    end)
  end

  defp once_clause(family) do
    if held_once_family?(family), do: ["def close_keys(state)"], else: []
  end

  defp family_extra_doc(family) do
    cond do
      until_family?(family) ->
        "\n  A named kind is held while an arrived instance of a listed kind is unresolved, or until a listed kind has resolved at least once for that key. One resolution is enough, and it stays in `kinds` after the row leaves. `withdraw` does not record it. `drop_key` deletes that key's facts. `waiting_on` names what still blocks a held id."

      named_family?(family) ->
        "\n  A named kind is held while an arrived instance of a listed kind is unresolved. None arrived is not a hold. `waiting_on` names what still blocks a held id."

      true ->
        ""
    end
  end

  defp named_phase_bodies(family) do
    holds = hold_list(family)
    classic = Enum.reject(holds, &match?({:named, _}, &1))

    clauses =
      Enum.map(classic, fn
        :never ->
          "defp phase_of(_rows, :never, _index, _st, _key), do: {:ok, :open}"

        :earlier ->
          named_earlier_phase()

        :any ->
          named_any_phase()
      end)

    helpers =
      Enum.flat_map(classic, fn
        :earlier -> [earlier_scan()]
        :any -> [any_scan()]
        _ -> []
      end)

    Enum.join(
      clauses ++ [named_phase(until_family?(family))] ++ helpers ++ [while_clear_src()],
      "\n\n"
    )
  end

  defp named_earlier_phase do
    Enum.join(
      [
        "defp phase_of(rows, :earlier, index, st, _key) do",
        "  case earlier?(rows, index) do",
        "    :clear -> {:ok, :open}",
        "    :blocked -> {:ok, :held}",
        "    :bad -> {:error, {:state, st}}",
        "  end",
        "end"
      ],
      "\n"
    )
  end

  defp named_any_phase do
    Enum.join(
      [
        "defp phase_of(rows, :any, index, st, _key) do",
        "  case any_open?(rows, index) do",
        "    :clear -> {:ok, :open}",
        "    :blocked -> {:ok, :held}",
        "    :bad -> {:error, {:state, st}}",
        "  end",
        "end"
      ],
      "\n"
    )
  end

  defp named_phase(true) do
    Enum.join(
      [
        "defp phase_of(rows, {:named, %{while: while, until: until}}, _index, st, key) do",
        "  case named_status(rows, while, until, st, key) do",
        "    :clear -> {:ok, :open}",
        "    :blocked -> {:ok, :held}",
        "    :bad -> {:error, {:state, st}}",
        "  end",
        "end",
        "",
        "defp named_status(rows, while, until, st, key) do",
        "  case while_clear?(rows, while) do",
        "    :bad ->",
        "      :bad",
        "",
        "    while_status ->",
        "      case until_status(st, key, until) do",
        "        :bad -> :bad",
        "        :blocked -> :blocked",
        "        :clear -> while_status",
        "      end",
        "  end",
        "end",
        "",
        "defp until_status(st, key, kinds) do",
        "  case kinds_entry(st, key) do",
        "    :bad ->",
        "      :bad",
        "",
        "    facts ->",
        "      if Enum.all?(kinds, &Map.has_key?(facts, &1)), do: :clear, else: :blocked",
        "  end",
        "end"
      ],
      "\n"
    )
  end

  defp named_phase(false) do
    Enum.join(
      [
        "defp phase_of(rows, {:named, %{while: while, until: _until}}, _index, st, _key) do",
        "  case while_clear?(rows, while) do",
        "    :clear -> {:ok, :open}",
        "    :blocked -> {:ok, :held}",
        "    :bad -> {:error, {:state, st}}",
        "  end",
        "end"
      ],
      "\n"
    )
  end

  defp while_clear_src do
    Enum.join(
      [
        "defp while_clear?(rows, kinds) do",
        "  Enum.reduce_while(rows, :clear, fn entry, acc ->",
        "    case entry do",
        "      {ix, {id, kind, phase}}",
        "      when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) and",
        "             phase in [:open, :held] ->",
        "        if kind in kinds, do: {:cont, :blocked}, else: {:cont, acc}",
        "",
        "      _ ->",
        "        {:halt, :bad}",
        "    end",
        "  end)",
        "end"
      ],
      "\n"
    )
  end

  defp named_blocked_body(family) do
    arms =
      Enum.flat_map(hold_list(family), fn
        :earlier ->
          [
            Enum.join(
              [
                "    :earlier ->",
                "      Enum.any?(rows, fn {ix, {_id, _kind, phase}} ->",
                "        ix < index and phase in [:open, :held]",
                "      end)"
              ],
              "\n"
            )
          ]

        :any ->
          [
            Enum.join(
              [
                "    :any ->",
                "      Enum.any?(rows, fn {ix, {_id, _kind, phase}} ->",
                "        ix != index and phase == :open",
                "      end)"
              ],
              "\n"
            )
          ]

        {:named, _} ->
          []

        _ ->
          []
      end)

    named_arm =
      if until_family?(family) do
        Enum.join(
          [
            "    {:named, %{while: while, until: until}} ->",
            "      while_live?(rows, while) or not until_ready?(st, key, until)"
          ],
          "\n"
        )
      else
        Enum.join(
          [
            "    {:named, %{while: while, until: until}} ->",
            "      while_live?(rows, while) or until != []"
          ],
          "\n"
        )
      end

    ready =
      if until_family?(family) do
        Enum.join(
          [
            "",
            "defp until_ready?(st, key, kinds) do",
            "  case kinds_entry(st, key) do",
            "    :bad -> false",
            "    facts -> Enum.all?(kinds, &Map.has_key?(facts, &1))",
            "  end",
            "end"
          ],
          "\n"
        )
      else
        ""
      end

    head = if until_family?(family), do: "st, key", else: "_st, _key"
    holds = hold_list(family)
    index = if :earlier in holds or :any in holds, do: "index", else: "_index"

    Enum.join(
      [
        "defp blocked?(rows, kind, #{index}, #{head}) do",
        "  case rule(kind) do",
        Enum.join(arms ++ [named_arm], "\n"),
        "    _ ->",
        "      true",
        "  end",
        "end",
        "",
        "defp while_live?(rows, kinds) do",
        "  Enum.any?(rows, fn",
        "    {_ix, {_id, kind, phase}} -> phase in [:open, :held] and kind in kinds",
        "    _ -> false",
        "  end)",
        "end",
        ready
      ],
      "\n"
    )
  end

  defp until_helpers(family) do
    if until_family?(family) do
      kinds =
        family.rules
        |> Enum.flat_map(fn
          %{hold: {:named, %{until: until}}} -> until
          %{hold: {:once, %{until: until}}} when is_binary(until) -> [until]
          _ -> []
        end)
        |> Enum.uniq()

      clauses =
        Enum.map(kinds, fn name ->
          atom = String.to_atom(Emit.elixir_atom_name(name))
          "defp records?(#{inspect(atom)}), do: true"
        end)

      # Only once steps with no hold: no kind is recorded, and a
      # `records?` that is always false would be a dead branch.
      mark =
        if kinds == [] do
          ["defp mark_kind(st, _key, _kind), do: st", ""]
        else
          [
            "defp records?(_kind), do: false",
            "",
            "defp mark_kind(st, key, kind) do",
            "  if records?(kind) do",
            "    got = Map.get(st.kinds, key, %{})",
            "    inner = if is_map(got), do: got, else: %{}",
            "    %{st | kinds: Map.put(st.kinds, key, Map.put(inner, kind, true))}",
            "  else",
            "    st",
            "  end",
            "end",
            ""
          ]
        end

      "\n" <>
        Enum.join(
          clauses ++
            mark ++
            entry_src(kinds, family),
          "\n"
        )
    else
      ""
    end
  end

  # `kinds_entry` is read by a named hold and by a `for every key`
  # step. A family whose only until is a once step with no hold, and
  # that has no named rule, never reads it.
  defp entry_src(kinds, family) do
    if kinds == [] and not named_family?(family) do
      []
    else
      [
        "defp kinds_entry(st, key) do",
        "  case Map.fetch(st, :kinds) do",
        "    :error ->",
        "      %{}",
        "",
        "    {:ok, kinds} when is_map(kinds) ->",
        "      case Map.get(kinds, key, %{}) do",
        "        got when is_map(got) -> got",
        "        _ -> :bad",
        "      end",
        "",
        "    _ ->",
        "      :bad",
        "  end",
        "end"
      ]
    end
  end

  # Joined lines. A heredoc here would be scanned as a host helper.
  # The phase list is written for this family, so `may revert` does not
  # rewrite it: an unmarked child must not contain the resolved phase.
  defp snapshot_src(family) do
    phases =
      if Map.get(family, :revert, false) do
        "[:open, :held, :resolved]"
      else
        "[:open, :held]"
      end

    Enum.join(
      [
        "def snapshot(state) do",
        "  case read(state) do",
        "    {:ok, st} ->",
        "      case snap(st) do",
        "        {:ok, rows} -> Enum.sort_by(rows, & &1.id)",
        "        :bad -> {:error, {:state, st}}",
        "      end",
        "",
        "    {:error, reason} ->",
        "      {:error, reason}",
        "  end",
        "end",
        "",
        "defp snap(st) do",
        "  with {:ok, live} <- snap_live(st),",
        "       {:ok, gone} <- snap_gone(st, live) do",
        "    {:ok, live ++ gone}",
        "  else",
        "    _ -> :bad",
        "  end",
        "end",
        "",
        "defp snap_live(st) do",
        "  Enum.reduce_while(st.by, {:ok, []}, fn",
        "    {key, rows}, {:ok, acc} when is_map(rows) ->",
        "      case snap_key(st, key, rows, acc) do",
        "        {:ok, acc} -> {:cont, {:ok, acc}}",
        "        :bad -> {:halt, :bad}",
        "      end",
        "",
        "    _, {:ok, _} ->",
        "      {:halt, :bad}",
        "  end)",
        "end",
        "",
        "defp snap_key(st, key, rows, acc) do",
        "  phases = #{phases}",
        "",
        "  Enum.reduce_while(rows, {:ok, acc}, fn",
        "    {index, {id, kind, phase}}, {:ok, acc} ->",
        "      cond do",
        "        not (is_integer(index) and index >= 0 and is_integer(id) and id >= 0 and id < st.n and",
        "               is_atom(kind) and phase in phases) ->",
        "          {:halt, :bad}",
        "",
        "        Enum.any?(acc, &(&1.id == id)) ->",
        "          {:halt, :bad}",
        "",
        "        phase == :held ->",
        snapshot_held(family),
        "",
        "        true ->",
        "          row = %{id: id, key: key, kind: kind, index: index, phase: phase}",
        "          {:cont, {:ok, [row | acc]}}",
        "      end",
        "",
        "    _, {:ok, _} ->",
        "      {:halt, :bad}",
        "  end)",
        "end",
        "",
        "defp snap_gone(st, live) do",
        "  case Map.fetch(st, :withdrawn) do",
        "    :error ->",
        "      {:ok, []}",
        "",
        "    {:ok, withdrawn} when is_map(withdrawn) ->",
        "      live_ids = MapSet.new(Enum.map(live, & &1.id))",
        "",
        "      Enum.reduce_while(withdrawn, {:ok, []}, fn",
        "        {id, {key, index, kind}}, {:ok, acc}",
        "        when is_integer(id) and id >= 0 and id < st.n and is_integer(index) and index >= 0 and",
        "               is_atom(kind) ->",
        "          cond do",
        "            MapSet.member?(live_ids, id) or Enum.any?(acc, &(&1.id == id)) ->",
        "              {:halt, :bad}",
        "",
        "            true ->",
        "              row = %{id: id, key: key, kind: kind, index: index, phase: :withdrawn}",
        "              {:cont, {:ok, [row | acc]}}",
        "          end",
        "",
        "        _, {:ok, _} ->",
        "          {:halt, :bad}",
        "      end)",
        "",
        "    _ ->",
        "      :bad",
        "  end",
        "end"
      ],
      "\n"
    ) <> "\n"
  end

  # A family of only `never held` cannot explain a held row. Calling
  # `explain/2` there makes the success clause unreachable, and the
  # compiler warns. A held row of that family is a bad state.
  defp snapshot_held(family) do
    holds = hold_list(family)

    if :earlier in holds or :any in holds or named_family?(family) do
      Enum.join(
        [
          "          case explain(st, id) do",
          "            {:ok, why} when is_map(why) ->",
          "              row = %{id: id, key: key, kind: kind, index: index, phase: phase, waiting_on: why}",
          "              {:cont, {:ok, [row | acc]}}",
          "",
          "            _ ->",
          "              {:halt, :bad}",
          "          end"
        ],
        "\n"
      )
    else
      "          {:halt, :bad}"
    end
  end

  defp waiting_src(family) do
    holds = hold_list(family)
    earlier = :earlier in holds
    any = :any in holds
    named = named_family?(family)
    until = until_family?(family)

    arms =
      []
      |> then_arm(earlier, earlier_arm())
      |> then_arm(any, any_arm())
      |> then_arm(named, named_arm())

    helpers =
      []
      |> then_arm(earlier, earlier_wait_src())
      |> then_arm(any, any_wait_src())
      |> then_arm(named, named_wait_src(until))
      |> then_arm(earlier or any or named, scan_rows_src())

    Enum.join(
      [explain_src(arms, named, earlier or any, earlier or any or named) | helpers],
      "\n\n"
    ) <> "\n"
  end

  defp then_arm(list, true, arm), do: list ++ [arm]
  defp then_arm(list, false, _arm), do: list

  defp explain_src(arms, named, uses_index, uses_rows) do
    # A family of only `never held` has no held row it can explain.
    # `wait_parts` would return `:bad` on every kind, and the success
    # clause would be rejected as unreachable.
    held =
      if arms == [] do
        """
                    {:ok, {^id, kind, :held}} when is_atom(kind) ->
                      {:error, {:state, st}}\
        """
      else
        """
                    {:ok, {^id, kind, :held}} when is_atom(kind) ->
                      case wait_parts(st, key, index, kind, rows) do
                        :bad ->
                          {:error, {:state, st}}

                        {kinds, pairs} ->
                          if kinds == [] and pairs == [] do
                            {:error, {:state, st}}
                          else
                            ids =
                              pairs
                              |> Enum.uniq()
                              |> Enum.sort()
                              |> Enum.map(fn {_ix, id} -> id end)

                            {:ok, %{kinds: kinds, ids: ids}}
                          end
                      end\
        """
      end

    head = """
    def waiting_on(state, id) do
      case read(state) do
        {:ok, st} -> explain(st, id)
        {:error, reason} -> {:error, reason}
      end
    end

    defp explain(st, id) do
      case Map.fetch(st.id, id) do
        {:ok, {key, index}} when is_integer(index) and index >= 0 ->
          case Map.fetch(st.by, key) do
            {:ok, rows} when is_map(rows) ->
              case Map.fetch(rows, index) do
                {:ok, {^id, kind, :open}} when is_atom(kind) ->
                  {:error, {:opened, id}}

    #{held}

                _ ->
                  {:error, {:state, st}}
              end

            _ ->
              {:error, {:state, st}}
          end

        {:ok, _} ->
          {:error, {:state, st}}

        :error ->
          {:error, {:unknown, id}}
      end
    end\
    """

    if arms == [] do
      head
    else
      args = if named, do: "st, key", else: "_st, _key"
      index = if uses_index, do: "index", else: "_index"
      rows = if uses_rows, do: "rows", else: "_rows"
      body = Enum.join(arms, "\n") <> "\n    _ ->\n      :bad"

      head <>
        """

        defp wait_parts(#{args}, #{index}, kind, #{rows}) do
          case rule(kind) do
        #{body}
          end
        end\
        """
    end
  end

  defp earlier_arm do
    Enum.join(
      [
        "    :earlier ->",
        "      earlier_wait(rows, index)"
      ],
      "\n"
    )
  end

  defp any_arm do
    Enum.join(
      [
        "    :any ->",
        "      any_wait(rows, index)"
      ],
      "\n"
    )
  end

  defp named_arm do
    Enum.join(
      [
        "    {:named, %{while: while, until: until}} ->",
        "      named_wait(st, key, rows, while, until)"
      ],
      "\n"
    )
  end

  defp earlier_wait_src do
    Enum.join(
      [
        "defp earlier_wait(rows, index) do",
        "  case scan_rows(rows, fn ix, id, kind, phase ->",
        "         if ix < index and phase in [:open, :held], do: {ix, id, kind}, else: nil",
        "       end) do",
        "    :bad ->",
        "      :bad",
        "",
        "    hits ->",
        "      hits = Enum.sort_by(hits, fn {ix, id, _kind} -> {ix, id} end)",
        "      kinds = hits |> Enum.map(fn {_ix, _id, kind} -> kind end) |> Enum.uniq()",
        "      pairs = Enum.map(hits, fn {ix, id, _kind} -> {ix, id} end)",
        "      {kinds, pairs}",
        "  end",
        "end"
      ],
      "\n"
    )
  end

  defp any_wait_src do
    Enum.join(
      [
        "defp any_wait(rows, index) do",
        "  case scan_rows(rows, fn ix, id, kind, phase ->",
        "         if ix != index and phase == :open, do: {ix, id, kind}, else: nil",
        "       end) do",
        "    :bad ->",
        "      :bad",
        "",
        "    hits ->",
        "      hits = Enum.sort_by(hits, fn {ix, id, _kind} -> {ix, id} end)",
        "      kinds = hits |> Enum.map(fn {_ix, _id, kind} -> kind end) |> Enum.uniq()",
        "      pairs = Enum.map(hits, fn {ix, id, _kind} -> {ix, id} end)",
        "      {kinds, pairs}",
        "  end",
        "end"
      ],
      "\n"
    )
  end

  # One definition. A family that has both `earlier` and `any` would
  # otherwise emit `scan_rows` twice.
  defp scan_rows_src do
    Enum.join(
      [
        "defp scan_rows(rows, keep) do",
        "  Enum.reduce_while(rows, [], fn entry, acc ->",
        "    case entry do",
        "      {ix, {id, kind, phase}}",
        "      when is_integer(ix) and ix >= 0 and is_integer(id) and id >= 0 and is_atom(kind) and",
        "             phase in [:open, :held] ->",
        "        case keep.(ix, id, kind, phase) do",
        "          nil -> {:cont, acc}",
        "          hit -> {:cont, [hit | acc]}",
        "        end",
        "",
        "      _ ->",
        "        {:halt, :bad}",
        "    end",
        "  end)",
        "end"
      ],
      "\n"
    )
  end

  defp named_wait_src(false) do
    Enum.join(
      [
        "defp named_wait(_st, _key, rows, while_kinds, _until) do",
        "  gather_while(rows, while_kinds)",
        "end",
        "",
        gather_while_src(),
        "",
        live_pairs_src()
      ],
      "\n"
    )
  end

  defp named_wait_src(true) do
    Enum.join(
      [
        "defp named_wait(st, key, rows, while_kinds, until_kinds) do",
        "  case gather_while(rows, while_kinds) do",
        "    :bad ->",
        "      :bad",
        "",
        "    {kinds, pairs} ->",
        "      add_until(st, key, rows, until_kinds, kinds, pairs)",
        "  end",
        "end",
        "",
        "defp add_until(st, key, rows, until_kinds, kinds, pairs) do",
        "  case kinds_entry(st, key) do",
        "    :bad ->",
        "      :bad",
        "",
        "    facts ->",
        "      Enum.reduce_while(until_kinds, {kinds, pairs}, fn kind, {kinds, pairs} ->",
        "        if Map.has_key?(facts, kind) or kind in kinds do",
        "          {:cont, {kinds, pairs}}",
        "        else",
        "          case live_pairs(rows, kind) do",
        "            :bad -> {:halt, :bad}",
        "            hits -> {:cont, {kinds ++ [kind], pairs ++ hits}}",
        "          end",
        "        end",
        "      end)",
        "  end",
        "end",
        "",
        gather_while_src(),
        "",
        live_pairs_src()
      ],
      "\n"
    )
  end

  defp gather_while_src do
    Enum.join(
      [
        "defp gather_while(rows, kinds) do",
        "  Enum.reduce_while(kinds, {[], []}, fn kind, {acc, pairs} ->",
        "    case live_pairs(rows, kind) do",
        "      :bad -> {:halt, :bad}",
        "      [] -> {:cont, {acc, pairs}}",
        "      hits -> {:cont, {acc ++ [kind], pairs ++ hits}}",
        "    end",
        "  end)",
        "end"
      ],
      "\n"
    )
  end

  defp live_pairs_src do
    Enum.join(
      [
        "defp live_pairs(rows, want) do",
        "  case scan_rows(rows, fn ix, id, kind, phase ->",
        "         if kind == want and phase in [:open, :held], do: {ix, id}, else: nil",
        "       end) do",
        "    :bad -> :bad",
        "    hits -> Enum.sort(hits)",
        "  end",
        "end"
      ],
      "\n"
    )
  end
end
