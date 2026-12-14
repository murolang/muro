# Live comparison of the order checker inside --backend pytest with --backend fsm.
defmodule Muro.PytestOrderCompare do
  @moduledoc false
  @drive Path.expand("fixtures/pytest_order/drive.py", __DIR__)

  def run do
    dir = Path.join(System.tmp_dir!(), "muro-pyfsm-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    Process.put(:py_out, dir)

    {comp, traces, fails} =
      Enum.reduce(scenarios(), {0, 0, 0}, fn {path, ops}, {c, t, f} ->
        case run(path, ops) do
          {:ok, cc, tt} ->
            IO.puts("OK #{path} comparisons=#{cc} traces=#{tt}")
            {c + cc, t + tt, f}

          {:mismatch, cc, tt} ->
            IO.puts("FAIL #{path} after #{cc} comparisons")
            {c + cc, t + tt, f + 1}

          {:error, msg} ->
            IO.puts("ERR #{path} #{msg}")
            {c, t, f + 1}
        end
      end)

    IO.puts("TOTAL comparisons=#{comp} traces=#{traces} book_fails=#{fails}")

    {comp, traces, fails}
  end

  defp python do
    case System.get_env("MURO_PYTEST_PYTHON") do
      bin when is_binary(bin) and bin != "" -> bin
      _other -> System.find_executable("python3") || "python3"
    end
  end

  defp out_root, do: Process.get(:py_out)

  defp scenarios do
    [
      {"examples/meet.muro", meet_ops()},
      {"examples/ping.muro", ping_ops()},
      {"examples/indexed.muro", indexed_ops()},
      {"examples/recursive.muro", recursive_ops()},
      {"examples/session-calls.muro", calls_ops()},
      {"examples/release-plan.muro", plan_ops()},
      {"examples/two-phase-commit.muro", tpc_ops()},
      {"test/fixtures/pytest_order/build.muro", build_ops()},
      {"examples/keyed-release.muro", release_ops()},
      {"examples/keyed-slots.muro", slots_ops()},
      {"examples/release-rollout.muro", rollout_ops()},
      {"test/fixtures/pytest_order/ord.muro", ord_ops()},
      {"test/fixtures/pytest_order/redeliver.muro", redeliver_ops()}
    ]
  end

  defp run(path, ops) do
    n = System.unique_integer([:positive])
    parent = Module.concat(FsmPy, "B#{n}")
    py_path = Path.join(out_root(), "b#{n}.py")

    with {:ok, ex_src} <- Muro.emit_fsm(path, parent),
         {:ok, %{source: py_src, order: :emitted}} <- Muro.emit_pytest(path),
         :ok <- header(py_src),
         :ok <- compile_py(py_src, py_path),
         :ok <- load(ex_src, parent) do
      port = open_port(py_path)

      try do
        ready = rpc(port, nil)
        if ready != {:ok, "ready"}, do: throw({:bad_ready, ready})

        {comp, traces} =
          Enum.reduce(ops, {0, 0}, fn op, {c, t} -> play(port, parent, op, c, t) end)

        {:ok, comp, traces}
      catch
        :mismatch ->
          {:mismatch, Process.get(:cmp, 0), Process.get(:tr, 0)}

        {:bad_ready, ready} ->
          {:error, "ready #{inspect(ready)}"}

        kind, value ->
          {:error, Exception.format(kind, value, __STACKTRACE__)}
      after
        close_port(port)
        purge(parent)
      end
    else
      {:error, msg} -> {:error, msg}
      other -> {:error, inspect(other, limit: 5)}
    end
  end

  defp play(port, parent, op, comp, traces) do
    traces = traces + if op.op in ["trace", "g_trace", "cf_trace", "f_trace"], do: 1, else: 0
    ex = elixir_call(parent, op)

    py =
      case rpc(port, Map.drop(op, [:note])) do
        {:ok, value} -> {:ok, value}
        {:raise, exc, msg} -> {:raise, exc, msg}
      end

    left = normalize_ex(ex)
    right = normalize_py(py)

    if left != right do
      IO.puts("MISMATCH #{op.op} #{op[:name] || op[:session]}")
      IO.puts("EX #{inspect(left, limit: 40, printable_limit: 400)}")
      IO.puts("PY #{inspect(right, limit: 40, printable_limit: 400)}")
      Process.put(:cmp, comp)
      Process.put(:tr, traces)
      throw(:mismatch)
    end

    {comp + 1, traces}
  end

  defp elixir_call(parent, %{op: "init", name: name, args: args} = op) do
    call(fn -> apply(parent, :muro_fsm_init, [name, args]) end, op)
  end

  defp elixir_call(parent, %{op: "step"} = op) do
    call(
      fn ->
        apply(parent, :muro_fsm_step, [op.name, String.to_atom(op.dir), state(op), op.value])
      end,
      op
    )
  end

  defp elixir_call(parent, %{op: "down"} = op) do
    reason = if Map.has_key?(op, :reason), do: {:reason, op.reason}, else: nil
    call(fn -> apply(parent, :muro_fsm_down, [op.name, state(op), reason]) end, op)
  end

  defp elixir_call(parent, %{op: "expected"} = op) do
    call(fn -> apply(parent, :muro_fsm_expected, [op.name, state(op)]) end, op)
  end

  defp elixir_call(parent, %{op: "done"} = op) do
    call(fn -> apply(parent, :muro_fsm_done?, [op.name, state(op)]) end, op)
  end

  defp elixir_call(parent, %{op: "trace"} = op) do
    args = Map.get(op, :args, [])

    call(
      fn -> apply(parent, :muro_fsm_trace, [op.name, args, op.events, op[:complete] == true]) end,
      op
    )
  end

  defp elixir_call(parent, %{op: "g_init"} = op) do
    call(fn -> apply(parent, :muro_fsm_g_init, [op.name]) end, op)
  end

  defp elixir_call(parent, %{op: "g_step"} = op) do
    call(fn -> apply(parent, :muro_fsm_g_step, [op.name, state(op), op.event]) end, op)
  end

  defp elixir_call(parent, %{op: "g_expected"} = op) do
    call(fn -> apply(parent, :muro_fsm_g_expected, [op.name, state(op)]) end, op)
  end

  defp elixir_call(parent, %{op: "g_done"} = op) do
    call(fn -> apply(parent, :muro_fsm_g_done?, [op.name, state(op)]) end, op)
  end

  defp elixir_call(parent, %{op: "g_trace"} = op) do
    call(
      fn -> apply(parent, :muro_fsm_g_trace, [op.name, op.events, op[:complete] == true]) end,
      op
    )
  end

  defp elixir_call(parent, %{op: "cf_init"} = op) do
    call(fn -> apply(parent, :muro_fsm_cf_init, [op.name]) end, op)
  end

  defp elixir_call(parent, %{op: "cf_shared"} = op) do
    call(fn -> apply(parent, :muro_fsm_cf_shared, [op.name, state(op), op.event]) end, op)
  end

  defp elixir_call(parent, %{op: "cf_step"} = op) do
    call(fn -> apply(parent, :muro_fsm_cf_step, [op.name, state(op), op.key, op.event]) end, op)
  end

  defp elixir_call(parent, %{op: "cf_expected_shared"} = op) do
    call(fn -> apply(parent, :muro_fsm_cf_expected_shared, [op.name, state(op)]) end, op)
  end

  defp elixir_call(parent, %{op: "cf_expected"} = op) do
    call(fn -> apply(parent, :muro_fsm_cf_expected, [op.name, state(op), op.key]) end, op)
  end

  defp elixir_call(parent, %{op: "cf_done"} = op) do
    call(fn -> apply(parent, :muro_fsm_cf_done?, [op.name, state(op), op.key]) end, op)
  end

  defp elixir_call(parent, %{op: "cf_keys"} = op) do
    call(fn -> apply(parent, :muro_fsm_cf_keys, [op.name, state(op)]) end, op)
  end

  defp elixir_call(parent, %{op: "cf_trace"} = op) do
    call(
      fn -> apply(parent, :muro_fsm_cf_trace, [op.name, op.events, op[:complete] == true]) end,
      op
    )
  end

  defp elixir_call(parent, %{op: "f_new"} = op) do
    call(fn -> fam(parent, op.name).new() end, op)
  end

  defp elixir_call(parent, %{op: "f_arrive"} = op) do
    call(fn -> fam(parent, op.name).arrive(state(op), op.key, op.kind, op.index) end, op)
  end

  defp elixir_call(parent, %{op: "f_resolved"} = op) do
    call(fn -> fam(parent, op.name).resolved(state(op), op.id) end, op)
  end

  defp elixir_call(parent, %{op: "f_withdraw"} = op) do
    call(fn -> fam(parent, op.name).withdraw(state(op), op.id) end, op)
  end

  defp elixir_call(parent, %{op: "f_waiting_on"} = op) do
    call(fn -> fam(parent, op.name).waiting_on(state(op), op.id) end, op)
  end

  defp elixir_call(parent, %{op: "f_snapshot"} = op) do
    call(fn -> fam(parent, op.name).snapshot(state(op)) end, op)
  end

  defp elixir_call(parent, %{op: "f_skip"} = op) do
    call(fn -> fam(parent, op.name).skip(state(op), op.key, op.index) end, op)
  end

  defp elixir_call(parent, %{op: "f_drop_key"} = op) do
    call(fn -> fam(parent, op.name).drop_key(state(op), op.key) end, op)
  end

  defp elixir_call(parent, %{op: "f_skip_below"} = op) do
    call(fn -> fam(parent, op.name).skip_below(state(op), op.index) end, op)
  end

  defp elixir_call(parent, %{op: "f_trace"} = op) do
    call(fn -> fam(parent, op.name).check_trace(op.events) end, op)
  end

  defp elixir_call(parent, %{op: "finish"} = op) do
    call(
      fn ->
        mod = sess(parent, op.session)
        outcome = String.to_atom(op[:outcome] || "resolve")
        sess_st = Process.get({:st, op.sess})
        fam_st = Process.get({:st, op.fam})

        if Map.has_key?(op, :step) do
          mod.finish(sess_st, op.step, fam_st, op.id, outcome)
        else
          mod.finish(sess_st, fam_st, op.id, outcome)
        end
      end,
      op
    )
  end

  defp elixir_call(parent, %{op: "f_finish"} = op) do
    call(
      fn ->
        mod = fam(parent, op.name)
        outcome = String.to_atom(op[:outcome] || "resolve")
        sess_st = Process.get({:st, op.sess})
        fam_st = Process.get({:st, op.fam})

        if Map.has_key?(op, :step) do
          mod.finish(fam_st, op.id, sess_st, op.step, outcome)
        else
          mod.finish(fam_st, op.id, sess_st, outcome)
        end
      end,
      op
    )
  end

  defp call(fun, op) do
    try do
      value = fun.()
      remember(op, value)
      {:ok, value}
    rescue
      error -> {:raise, error.__struct__, Exception.message(error)}
    end
  end

  defp remember(op, value) do
    save = op[:save]
    if is_binary(save), do: put_saved(op.op, save, value)
  end

  defp put_saved(op, save, value) when op in ["init", "g_init", "cf_init", "f_new"] do
    Process.put({:st, save}, value)
  end

  defp put_saved(op, save, {:ok, st})
       when op in [
              "step",
              "down",
              "g_step",
              "cf_shared",
              "cf_step",
              "f_skip",
              "f_drop_key",
              "f_skip_below"
            ] do
    Process.put({:st, save}, st)
  end

  defp put_saved("f_arrive", save, {phase, _id, st}) when phase in [:open, :held] do
    Process.put({:st, save}, st)
  end

  defp put_saved(op, save, {:ok, _rel, st})
       when op in ["f_resolved", "f_withdraw", "finish", "f_finish"] do
    Process.put({:st, save}, st)
  end

  defp put_saved(_op, _save, _value), do: :ok

  defp state(%{sid: sid}) when is_binary(sid), do: Process.get({:st, sid})
  defp state(%{raw: raw}), do: raw

  defp fam(parent, name), do: Module.concat(parent, Muro.Emit.elixir_alias(name))
  defp sess(parent, name), do: Module.concat(parent, Muro.Emit.elixir_alias(name))

  defp normalize_ex({:ok, value}), do: {:ok, view(value)}
  defp normalize_ex({:raise, _exc, msg}), do: {:raise, msg}

  # The driver already replaced state maps with the :state sentinel.
  defp normalize_py({:ok, value}), do: {:ok, value}
  defp normalize_py({:raise, _exc, msg}), do: {:raise, msg}

  defp view(nil), do: nil
  defp view(true), do: true
  defp view(false), do: false
  defp view(:tt), do: nil
  defp view(atom) when is_atom(atom), do: Atom.to_string(atom)
  defp view(n) when is_integer(n), do: n
  defp view(bin) when is_binary(bin), do: bin

  defp view(tuple) when is_tuple(tuple),
    do: tuple |> Tuple.to_list() |> Enum.map(&view/1) |> List.to_tuple()

  defp view(list) when is_list(list), do: Enum.map(list, &view/1)

  defp view(map) when is_map(map) do
    if state?(map), do: :state, else: Map.new(map, fn {k, v} -> {view(k), view(v)} end)
  end

  defp view(other), do: {:other, other}

  defp state?(map) do
    keys = map |> Map.keys() |> MapSet.new()

    MapSet.subset?(MapSet.new([:k, :p, :e, :r, :s]), keys) or
      MapSet.subset?(MapSet.new([:n, :by, :id, :departed, :floor]), keys) or
      keys == MapSet.new([:k, :g]) or keys == MapSet.new([:f, :s, :k])
  end

  # Host values. :tt is the unit the Elixir host sends. Python receives None.
  defp tag(nil), do: %{t: "none"}
  defp tag(:tt), do: %{t: "none"}
  defp tag(atom) when is_atom(atom), do: %{t: "str", v: Atom.to_string(atom)}
  defp tag(n) when is_integer(n), do: %{t: "int", v: n}
  defp tag(bin) when is_binary(bin), do: %{t: "str", v: bin}

  defp tag(tuple) when is_tuple(tuple),
    do: %{t: "tuple", v: tuple |> Tuple.to_list() |> Enum.map(&tag/1)}

  defp tag(list) when is_list(list), do: %{t: "list", v: Enum.map(list, &tag/1)}

  defp tag(map) when is_map(map) do
    %{t: "dict", v: Enum.map(map, fn {k, v} -> [tag(k), tag(v)] end)}
  end

  defp load(src, parent) do
    mods = Code.compile_string(src)
    if Enum.any?(mods, &match?({^parent, _}, &1)), do: :ok, else: {:error, "parent missing"}
  end

  defp header(src) do
    first =
      src
      |> String.split("\n")
      |> Enum.find(fn line -> line != "" and not String.starts_with?(line, "#") end)

    if String.contains?(src, "# Generated by Muro. Evidence never becomes a run.\n") and
         first == "from __future__ import annotations" do
      :ok
    else
      {:error, "header #{inspect(first)}"}
    end
  end

  defp compile_py(src, path) do
    File.write!(path, src)
    {out, code} = System.cmd(python(), ["-m", "py_compile", path], stderr_to_stdout: true)
    if code == 0, do: ast(path), else: {:error, out}
  end

  defp ast(path) do
    {out, code} =
      System.cmd(
        python(),
        [
          "-c",
          "import ast, pathlib, sys; ast.parse(pathlib.Path(sys.argv[1]).read_text(), feature_version=(3, 9))",
          path
        ],
        stderr_to_stdout: true
      )

    if code == 0, do: :ok, else: {:error, out}
  end

  defp open_port(path) do
    Port.open({:spawn_executable, python()}, [
      :binary,
      :exit_status,
      :stderr_to_stdout,
      {:args, [@drive, path]},
      {:line, 400_000}
    ])
  end

  defp close_port(port) do
    if Port.info(port), do: Port.close(port)
  end

  defp rpc(port, nil) do
    decode(recv(port))
  end

  defp rpc(port, cmd) do
    Port.command(port, encode(tag_cmd(cmd)) <> "\n")
    decode(recv(port))
  end

  @tag_fields ~w(args value events event key kind index id reason step raw)a

  defp tag_cmd(cmd) do
    Enum.reduce(@tag_fields, cmd, fn field, acc ->
      if Map.has_key?(acc, field), do: Map.update!(acc, field, &tag/1), else: acc
    end)
  end

  defp recv(port) do
    receive do
      {^port, {:data, {:eol, line}}} -> line
      {^port, {:data, {:noeol, part}}} -> part <> recv(port)
      {^port, {:exit_status, code}} -> throw({:python_exit, code})
    after
      30_000 -> throw(:python_timeout)
    end
  end

  defp decode(line) do
    case :json.decode(line) do
      %{"ok" => true, "value" => value} -> {:ok, detag_json(value)}
      %{"ok" => false, "exc" => exc, "msg" => msg} -> {:raise, exc, msg}
      other -> {:raise, "bad-reply", inspect(other)}
    end
  end

  defp detag_json(%{"t" => "none"}), do: nil
  defp detag_json(%{"t" => "bool", "v" => v}), do: v
  defp detag_json(%{"t" => "int", "v" => n}), do: n
  defp detag_json(%{"t" => "str", "v" => s}), do: s

  defp detag_json(%{"t" => "tuple", "v" => xs}),
    do: xs |> Enum.map(&detag_json/1) |> List.to_tuple()

  defp detag_json(%{"t" => "list", "v" => xs}), do: Enum.map(xs, &detag_json/1)

  defp detag_json(%{"t" => "dict", "v" => pairs}) do
    Map.new(pairs, fn [k, v] -> {detag_json(k), detag_json(v)} end)
  end

  defp detag_json(%{"t" => "state"}), do: :state
  defp detag_json(other), do: other

  defp encode(term), do: IO.iodata_to_binary(enc(term))
  defp enc(nil), do: "null"
  defp enc(true), do: "true"
  defp enc(false), do: "false"
  defp enc(n) when is_integer(n), do: Integer.to_string(n)
  defp enc(bin) when is_binary(bin), do: json_string(bin)
  defp enc(list) when is_list(list), do: [?[, Enum.map_intersperse(list, ?,, &enc/1), ?]]

  defp enc(map) when is_map(map) do
    pairs =
      Enum.map_intersperse(map, ?,, fn {k, v} -> [enc_key(k), ?:, enc(v)] end)

    [?{, pairs, ?}]
  end

  defp enc_key(k) when is_atom(k), do: json_string(Atom.to_string(k))
  defp enc_key(k) when is_binary(k), do: json_string(k)

  defp json_string(bin) do
    body =
      bin
      |> String.to_charlist()
      |> Enum.map(fn
        ?" ->
          ~c(\")

        ?\\ ->
          ~c(\\\)
        ?\n -> ~c(\\n)

        ?\r ->
          ~c(\\r)

        ?\t ->
          ~c(\\t)

        c when c < 32 ->
          ~c(\\u) ++ String.to_charlist(Integer.to_string(c, 16) |> String.pad_leading(4, "0"))

        c ->
          [c]
      end)

    [?", body, ?"]
  end

  defp purge(parent) do
    prefix = "Elixir." <> Atom.to_string(parent)

    for {mod, _} <- :code.all_loaded(),
        name = Atom.to_string(mod),
        String.starts_with?(name, prefix) do
      :code.purge(mod)
      :code.delete(mod)
    end

    :code.purge(parent)
    :code.delete(parent)
  end

  # --- books ---

  defp meet_ops do
    box = {:b0, %{"x" => 0, "y" => 0}}

    []
    |> init("ping")
    |> expect("ping", "p")
    |> done("ping", "p")
    |> step("ping", "p", :recv, -1, nil)
    |> step("ping", "p", :send, :b0, nil)
    |> step("ping", "p", :recv, 0, "p")
    |> expect("ping", "p")
    |> step("ping", "p", :send, 1, "p")
    |> done("ping", "p")
    |> expect("ping", "p")
    |> step("ping", "p", :recv, 0, nil)
    |> step_raw("ping", :send, 1)
    |> trace("ping", [])
    |> trace("ping", [{:recv, 0}])
    |> trace("ping", [{:recv, 0}, {:send, 1}], complete: true)
    |> trace("ping", [{:recv, 0}], complete: true)
    |> trace("ping", [{:recv, 0}, {:recv, :b0}])
    |> trace("ping", [{:recv, 0}, {:send, 1}, {:send, 0}])
    |> init("back", "b")
    |> step("back", "b", :send, 1, "b")
    |> step("back", "b", :recv, 1, "b")
    |> done("back", "b")
    |> trace("back", [{:send, 1}, {:recv, 1}], complete: true)
    |> init("box", "x")
    |> expect("box", "x")
    |> step("box", "x", :send, %{}, nil)
    |> step("box", "x", :send, box, "x")
    |> done("box", "x")
    |> init("sized", "z")
    |> step("sized", "z", :recv, 2, "z")
    |> expect("sized", "z")
    |> step("sized", "z", :send, [0], nil)
    |> step("sized", "z", :send, [0, 0], "z")
    |> done("sized", "z")
    |> init("window", "w")
    |> step("window", "w", :recv, 8, "w")
    |> expect("window", "w")
    |> step("window", "w", :send, 9, nil)
    |> step("window", "w", :send, 8, "w")
    |> done("window", "w")
    |> init("grant-end", "g")
    |> step("grant-end", "g", :send, 8, "g")
    |> expect("grant-end", "g")
    |> step("grant-end", "g", :recv, 9, nil)
    |> step("grant-end", "g", :recv, 0, "g")
    |> init("choice", "c")
    |> expect("choice", "c")
    |> step("choice", "c", :send, :b0, nil)
    |> step("choice", "c", :send, {:pick, :b0}, "c")
    |> done("choice", "c")
    |> init("choice", "c2")
    |> step("choice", "c2", :send, {:pick, :b1}, "c2")
    |> expect("choice", "c2")
    |> init("offered", "o")
    |> expect("offered", "o")
    |> step("offered", "o", :recv, {:pick, :b1}, "o")
    |> expect("offered", "o")
  end

  defp ping_ops do
    []
    |> init("ping")
    |> step("ping", "p", :recv, 3, "p")
    |> step("ping", "p", :send, 4, "p")
    |> trace("ping", [{:recv, 3}, {:send, 4}], complete: true)
    |> init("pick", "k")
    |> step("pick", "k", :send, {:pick, :b1}, "k")
    |> expect("pick", "k")
    |> init("both-arms", "a")
    |> step("both-arms", "a", :recv, {:pick, :b0}, "a")
    |> done("both-arms", "a")
  end

  defp indexed_ops do
    []
    |> init("route")
    |> expect("route", "p")
    |> step("route", "p", :recv, {:pick, :b0}, nil)
    |> step("route", "p", :recv, :b0, "p")
    |> expect("route", "p")
    |> step("route", "p", :send, 1, "p")
    |> init("route", "q")
    |> step("route", "q", :recv, :b1, "q")
    |> expect("route", "q")
    |> trace("route", [{:recv, :b0}, {:send, 7}], complete: true)
    |> trace("echo-bit", [{:recv, :b1}, {:send, :b1}], complete: true)
  end

  defp recursive_ops do
    []
    |> init("loop")
    |> step("loop", "p", :recv, 1, "p")
    |> step("loop", "p", :send, 1, "p")
    |> step("loop", "p", :recv, 2, "p")
    |> step("loop", "p", :send, 2, "p")
    |> done("loop", "p")
    |> trace("loop", [{:recv, 1}, {:send, 1}, {:recv, 2}])
    |> trace("loop", [{:recv, 1}, {:send, 1}, {:recv, 2}, {:send, 2}], complete: true)
    |> trace("echo", [{:recv, :b0}, {:recv, 4}, {:send, 4}, {:recv, :b1}], complete: true)
    |> trace("echo", [{:recv, :b0}, {:recv, 4}], complete: true)
  end

  defp calls_ops do
    []
    |> init_args("nums", [1], "n")
    |> expect("nums", "n")
    |> trace("nums", [{:send, 4}], args: [1], complete: true)
    |> init_args("nums", [-1], nil)
    |> trace("nums", [{:send, 4}], complete: true)
    |> trace("three", [{:send, [0, 0, 0]}], complete: true)
    |> trace("three", [{:send, [0, 0]}])
    |> init_args("stream", [0], "s")
    |> expect("stream", "s")
    |> step("stream", "s", :send, 1, nil)
    |> step("stream", "s", :send, 0, "s")
    |> expect("stream", "s")
    |> step("stream", "s", :send, 1, "s")
    |> expect("stream", "s")
    |> init("nums-back", "b")
    |> expect("nums-back", "b")
  end

  defp plan_ops do
    good = [
      {:release, :front, :deploy},
      {:front, :release, :deployed},
      {:release, :worker, :deploy},
      {:worker, :release, :deployed}
    ]

    []
    |> g_init("plan")
    |> g_expect("plan", "g")
    |> g_done("plan", "g")
    |> g_step("plan", "g", {:worker, :release, :deployed}, nil)
    |> g_step("plan", "g", {:release, :front, :deploy}, "g")
    |> g_expect("plan", "g")
    |> g_trace("plan", good, complete: true)
    |> g_trace("plan", Enum.take(good, 2), complete: true)
    |> g_trace("plan", good ++ [{:release, :front, :deploy}])
    |> g_trace("plan", :nope)
  end

  defp tpc_ops do
    good = [
      {:coordinator, :alice, :prepare},
      {:coordinator, :bob, :prepare},
      {:alice, :coordinator, :vote},
      {:bob, :coordinator, :vote},
      {:coordinator, :commit},
      {:coordinator, :alice, :commit},
      {:coordinator, :bob, :commit}
    ]

    bad = [
      {:coordinator, :alice, :prepare},
      {:coordinator, :bob, :prepare},
      {:coordinator, :abort}
    ]

    []
    |> g_trace("two-phase-commit", good, complete: true)
    |> g_trace("two-phase-commit", bad)
    |> g_trace("two-phase-commit", Enum.drop(good, -1), complete: true)
    |> g_init("two-phase-commit", "g")
    |> g_steps("two-phase-commit", "g", Enum.take(good, 5))
    |> g_expect("two-phase-commit", "g")
    |> g_done("two-phase-commit", "g")
  end

  defp build_ops do
    good = [
      {:builder, :pages, :render},
      {:builder, :index, :restore},
      {:builder, :fresh},
      {:builder, :index, :merge}
    ]

    bad = [
      {:builder, :pages, :render},
      {:builder, :fresh},
      {:builder, :index, :merge}
    ]

    pinned = [
      {:builder, :pages, :render},
      {:builder, :index, :restore},
      {:builder, :pinned},
      {:builder, :index, :keep}
    ]

    []
    |> g_trace("build", good, complete: true)
    |> g_trace("build", bad)
    |> g_trace("build", pinned, complete: true)
    |> g_trace("build", Enum.take(good, 2), complete: true)
    |> g_trace("build", good ++ [{:builder, :fresh}])
    |> cf_init("run")
    |> cf_expect_shared("run", "c")
    |> cf_step("run", "c", "site", {:builder, :pages, :render}, "c")
    |> cf_trace(
      "run",
      [
        {:key, "site", {:builder, :pages, :render}},
        {:key, "site", {:builder, :index, :restore}},
        {:key, "site", {:builder, :fresh}},
        {:key, "site", {:builder, :index, :merge}}
      ],
      complete: true
    )
  end

  defp release_ops do
    trace = [
      {:arrive, "a", :front, 0},
      {:arrive, "a", :schema, 1},
      {:arrive, "a", :worker, 2},
      {:arrive, "a", :cleanup, 3},
      {:resolved, 0},
      {:resolved, 1},
      {:resolved, 2},
      {:resolved, 3}
    ]

    []
    |> f_new("rollout")
    |> f_arrive("rollout", "f", "a", :front, 0, "f")
    |> f_arrive("rollout", "f", "a", :schema, 1, "f")
    |> f_arrive("rollout", "f", "a", :worker, 2, "f")
    |> f_waiting("rollout", "f", 2)
    |> f_snap("rollout", "f")
    |> f_arrive("rollout", "f", "a", :cleanup, 3, "f")
    |> f_resolved("rollout", "f", 0, "f")
    |> f_resolved("rollout", "f", 1, "f")
    |> f_snap("rollout", "f")
    |> f_resolved("rollout", "f", 2, "f")
    |> f_resolved("rollout", "f", 3, "f")
    |> f_trace("rollout", trace)
    |> f_trace("rollout", [{:resolved, 4}])
    |> f_trace("rollout", :nope)
    |> f_new("rollout", "e")
    |> f_arrive("rollout", "e", "a", :nope, 0, nil)
    |> f_arrive("rollout", "e", "a", :front, -1, nil)
    |> f_arrive("rollout", "e", "a", :front, 0, "e")
    |> f_arrive("rollout", "e", "a", :schema, 0, nil)
    |> f_resolved("rollout", "e", 0, "e")
    |> f_arrive("rollout", "e", "a", :front, 0, nil)
    |> f_resolved("rollout", "e", 0, nil)
    |> f_arrive_raw("rollout")
    |> f_skip("rollout", "e", "b", 3, "e")
    |> f_drop("rollout", "e", "a", nil)
    |> f_new("rollout", "d")
    |> f_skip("rollout", "d", "a", 1, "d")
    |> f_drop("rollout", "d", "a", "d")
    |> f_skip_below("rollout", "d", 1, "d")
    |> f_arrive("rollout", "d", "a", :front, 1, nil)
    |> f_arrive("rollout", "d", "a", :front, 2, "d")
    |> init("task-work", "s")
    |> step("task-work", "s", :send, :ok, "s")
    |> done("task-work", "s")
    |> f_new("rollout", "m")
    |> f_arrive("rollout", "m", "a", :front, 0, "m")
    |> finish("task-work", "s", "m", 0, "m")
    |> f_trace("rollout", [{:arrive, "a", :front, 0}, {:task, 0, {:send, :ok}}, {:resolved, 0}])
    |> f_trace("rollout", [{:arrive, "a", :front, 0}, {:task, 0, {:send, :ok}}])
    |> f_trace("rollout", [{:arrive, "a", :front, 0}, {:rerun, 0}])
    |> f_trace("rollout", [{:arrive, "a", :worker, 0}, {:resolved, 0}])
  end

  defp slots_ops do
    []
    |> f_new("slots")
    |> f_arrive("slots", "f", "a", :init, 0, "f")
    |> f_arrive("slots", "f", "a", :signal, 1, "f")
    |> f_waiting("slots", "f", 1)
    |> f_snap("slots", "f")
    |> f_arrive("slots", "f", "b", :init, 0, "f")
    |> f_resolved("slots", "f", 0, "f")
    |> f_resolved("slots", "f", 1, "f")
    |> f_resolved("slots", "f", 2, "f")
    |> f_trace("slots", [
      {:arrive, "a", :init, 0},
      {:arrive, "a", :signal, 1},
      {:arrive, "b", :init, 0},
      {:resolved, 0},
      {:resolved, 1},
      {:resolved, 2}
    ])
    |> f_new("slots", "h")
    |> f_arrive("slots", "h", "a", :signal, 0, "h")
    |> f_withdraw("slots", "h", 0, "h")
    |> f_arrive("slots", "h", "a", :signal, 0, nil)
    |> init("server-wait", "s")
    |> down("server-wait", "s", "s")
    |> done("server-wait", "s")
    |> init("task-work", "t")
    |> down("task-work", "t", nil)
    |> f_new("slots", "m")
    |> f_arrive("slots", "m", "a", :init, 0, "m")
    |> f_trace("slots", [{:arrive, "a", :init, 0}, {:server, 0, :down}, {:resolved, 0}])
    |> trace("server-wait", [:down], complete: true)
    |> trace("task-work", [{:send, :ok}], complete: true)
  end

  defp rollout_ops do
    shared = [
      {:shared, {:release, :registry, :publish}},
      {:shared, {:registry, :release, :published}}
    ]

    one = [
      {:key, "s", {:release, :front, :deploy}},
      {:key, "s", {:front, :release, :deployed}},
      {:key, "s", {:release, :worker, :deploy}},
      {:key, "s", {:worker, :release, :deployed}},
      {:key, "s", {:release, :keep}},
      {:key, "s", {:release, :front, :keep}},
      {:key, "s", {:release, :worker, :keep}}
    ]

    []
    |> cf_init("rollout")
    |> cf_expect_shared("rollout", "c")
    |> cf_step("rollout", "c", "s", {:release, :front, :deploy}, nil)
    |> cf_expect("rollout", "c", "s")
    |> cf_shared("rollout", "c", {:release, :registry, :publish}, "c")
    |> cf_shared("rollout", "c", {:registry, :release, :published}, "c")
    |> cf_expect_shared("rollout", "c")
    |> cf_shared("rollout", "c", {:release, :front, :deploy}, nil)
    |> cf_step("rollout", "c", "s", {:release, :front, :deploy}, "c")
    |> cf_keys("rollout", "c")
    |> cf_done("rollout", "c", "s")
    |> cf_expect("rollout", "c", "s")
    |> cf_trace("rollout", shared ++ one, complete: true)
    |> cf_trace("rollout", shared, complete: true)
    |> cf_trace("rollout", one)
    |> cf_trace("rollout", shared ++ one ++ [{:key, "s", {:release, :keep}}])
    |> cf_trace("rollout", :nope)
    |> g_trace(
      "plan",
      [
        {:release, :registry, :publish},
        {:registry, :release, :published},
        {:release, :front, :deploy},
        {:front, :release, :deployed},
        {:release, :worker, :deploy},
        {:worker, :release, :deployed},
        {:release, :undo},
        {:release, :worker, :undo},
        {:release, :front, :undo}
      ],
      complete: true
    )
  end

  defp ord_ops do
    []
    |> init("line")
    |> step("line", "p", :send, 0, nil)
    |> step("line", "p", :recv, 0, "p")
    |> step("line", "p", :recv, 0, "p")
    |> step("line", "p", :recv, 0, "p")
    |> done("line", "p")
    |> init("fork")
    |> step("fork", "p", :recv, :b1, "p")
    |> step("fork", "p", :recv, 0, "p")
    |> init("pick", "k")
    |> step("pick", "k", :send, {:pick, :b1}, "k")
    |> step("pick", "k", :recv, 0, "k")
    |> init("loop")
    |> step("loop", "p", :recv, 1, "p")
    |> step("loop", "p", :send, 1, "p")
    |> trace("loop", [{:recv, 1}, {:send, 1}, {:recv, 2}, {:send, 2}], complete: true)
  end

  defp redeliver_ops do
    []
    |> f_new("slots")
    |> f_arrive("slots", "f", "a", :init, 0, "f")
    |> f_resolved("slots", "f", 0, "f")
    |> f_trace("slots", [{:arrive, "a", :init, 0}, {:resolved, 0}])
  end

  # builders

  defp init(ops, name, save \\ "p"), do: ops ++ [%{op: "init", name: name, args: [], save: save}]

  defp init_args(ops, name, args, save) do
    op = %{op: "init", name: name, args: args}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp expect(ops, name, sid), do: ops ++ [%{op: "expected", name: name, sid: sid}]
  defp done(ops, name, sid), do: ops ++ [%{op: "done", name: name, sid: sid}]

  defp step(ops, name, sid, dir, value, save) do
    op = %{op: "step", name: name, sid: sid, dir: Atom.to_string(dir), value: value}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp step_raw(ops, name, dir, value) do
    ops ++ [%{op: "step", name: name, raw: :nope, dir: Atom.to_string(dir), value: value}]
  end

  defp down(ops, name, sid, save) do
    op = %{op: "down", name: name, sid: sid}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp trace(ops, name, events, opts \\ []) do
    op = %{op: "trace", name: name, events: events, complete: Keyword.get(opts, :complete, false)}

    op =
      if Keyword.has_key?(opts, :args), do: Map.put(op, :args, Keyword.get(opts, :args)), else: op

    ops ++ [op]
  end

  defp g_init(ops, name, save \\ "g"), do: ops ++ [%{op: "g_init", name: name, save: save}]
  defp g_expect(ops, name, sid), do: ops ++ [%{op: "g_expected", name: name, sid: sid}]
  defp g_done(ops, name, sid), do: ops ++ [%{op: "g_done", name: name, sid: sid}]

  defp g_step(ops, name, sid, event, save) do
    op = %{op: "g_step", name: name, sid: sid, event: event}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp g_steps(ops, name, sid, events) do
    Enum.reduce(events, ops, fn event, acc -> g_step(acc, name, sid, event, sid) end)
  end

  defp g_trace(ops, name, events, opts \\ []) do
    ops ++
      [
        %{
          op: "g_trace",
          name: name,
          events: events,
          complete: Keyword.get(opts, :complete, false)
        }
      ]
  end

  defp cf_init(ops, name, save \\ "c"), do: ops ++ [%{op: "cf_init", name: name, save: save}]

  defp cf_expect_shared(ops, name, sid),
    do: ops ++ [%{op: "cf_expected_shared", name: name, sid: sid}]

  defp cf_shared(ops, name, sid, event, save) do
    op = %{op: "cf_shared", name: name, sid: sid, event: event}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp cf_step(ops, name, sid, key, event, save) do
    op = %{op: "cf_step", name: name, sid: sid, key: key, event: event}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp cf_expect(ops, name, sid, key),
    do: ops ++ [%{op: "cf_expected", name: name, sid: sid, key: key}]

  defp cf_done(ops, name, sid, key), do: ops ++ [%{op: "cf_done", name: name, sid: sid, key: key}]
  defp cf_keys(ops, name, sid), do: ops ++ [%{op: "cf_keys", name: name, sid: sid}]

  defp cf_trace(ops, name, events, opts \\ []) do
    ops ++
      [
        %{
          op: "cf_trace",
          name: name,
          events: events,
          complete: Keyword.get(opts, :complete, false)
        }
      ]
  end

  defp f_new(ops, name, save \\ "f"), do: ops ++ [%{op: "f_new", name: name, save: save}]

  defp f_arrive(ops, name, sid, key, kind, index, save) do
    op = %{op: "f_arrive", name: name, sid: sid, key: key, kind: kind, index: index}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp f_arrive_raw(ops, name) do
    ops ++ [%{op: "f_arrive", name: name, raw: :nope, key: "a", kind: :front, index: 0}]
  end

  defp f_resolved(ops, name, sid, id, save) do
    op = %{op: "f_resolved", name: name, sid: sid, id: id}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp f_withdraw(ops, name, sid, id, save) do
    op = %{op: "f_withdraw", name: name, sid: sid, id: id}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp f_waiting(ops, name, sid, id),
    do: ops ++ [%{op: "f_waiting_on", name: name, sid: sid, id: id}]

  defp f_snap(ops, name, sid), do: ops ++ [%{op: "f_snapshot", name: name, sid: sid}]

  defp f_skip(ops, name, sid, key, index, save) do
    op = %{op: "f_skip", name: name, sid: sid, key: key, index: index}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp f_drop(ops, name, sid, key, save) do
    op = %{op: "f_drop_key", name: name, sid: sid, key: key}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp f_skip_below(ops, name, sid, index, save) do
    op = %{op: "f_skip_below", name: name, sid: sid, index: index}
    ops ++ [if(save, do: Map.put(op, :save, save), else: op)]
  end

  defp f_trace(ops, name, events), do: ops ++ [%{op: "f_trace", name: name, events: events}]

  defp finish(ops, session, sess, fam, id, save) do
    ops ++ [%{op: "finish", session: session, sess: sess, fam: fam, id: id, save: save}]
  end
end

defmodule Muro.EmitPytestOrderTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 600_000

  @golden Path.expand("fixtures/pytest_order/golden", __DIR__)
  @build "test/fixtures/pytest_order/build.muro"
  @restore "build.muro:1 choreography build: second builder -> index : restore"

  test "the checker inside the pytest module matches the elixir fsm" do
    assert {comp, traces, 0} = Muro.PytestOrderCompare.run()
    assert comp >= 238
    assert traces >= 50
    IO.puts("order checker compared comparisons=#{comp} traces=#{traces}")
  end

  test "equation-only books stay byte-identical and record order none" do
    for {path, golden} <- [
          {"examples/half_ok.muro", "half_ok.py"},
          {"examples/nats.muro", "nats.py"},
          {"examples/pair.muro", "pair.py"},
          {"examples/repr.muro", "repr.py"}
        ] do
      assert {:ok, %{source: src, order: :none}} = Muro.emit_pytest(path)
      assert src == File.read!(Path.join(@golden, golden))
      refute src =~ "from __future__ import annotations"
      refute src =~ "def trace("

      assert {:ok, out, err} = Muro.CLI.Emit.run([path, "--backend", "pytest"])
      assert String.trim_trailing(out) == String.trim_trailing(src)
      refute err =~ "order checks not emitted"
    end
  end

  test "a graph the checker cannot prepare keeps the equation module and notes it" do
    for {path, golden, message} <- [
          {"examples/talk.muro", "refusal-talk.py",
           "examples/talk.muro:6 session ping: seen is not a state machine"},
          {"examples/value-protocols.muro", "refusal-value-protocols.py",
           "pytest: case on a run"},
          {"examples/field-choice.muro", "refusal-field-choice.py", "pytest: case on a run"},
          {"examples/keyed-rollback.muro", "refusal-keyed-rollback.py",
           "pytest: may revert in rollout"},
          {"examples/keyed-publish.muro", "refusal-keyed-publish.py",
           "pytest: may revert in rollout"},
          {"test/fixtures/pytest_order/once.muro", "refusal-once.py",
           "pytest: for every key in rollout"},
          {"test/fixtures/pytest_order/contract.muro", "refusal-contract.py",
           "pytest: family contract in slots"},
          {"test/fixtures/pytest_order/repr_session.muro", "refusal-repr_session.py",
           "pytest: repr payload"}
        ] do
      assert {:ok, %{source: src, order: {:skipped, ^message}}} = Muro.emit_pytest(path)
      assert src == File.read!(Path.join(@golden, golden))
      refute src =~ "from __future__ import annotations"

      assert {:ok, out, err} = Muro.CLI.Emit.run([path, "--backend", "pytest"])
      assert String.trim_trailing(out) == String.trim_trailing(src)
      assert err =~ "pytest: order checks not emitted: #{message}\n"
    end
  end

  test "a parametrized session is in the checker and has no order test" do
    assert {:ok, %{source: src, order: :emitted}} =
             Muro.emit_pytest("examples/session-calls.muro")

    assert src =~ "def trace("
    assert src =~ "def test_order_ack("
    refute src =~ "def test_order_nums("
    refute src =~ "def test_order_flag("
    assert first_statement(src) == "from __future__ import annotations"
  end

  test "a recorded build trace passes, and fresh before restore names the step" do
    src = build_source()

    assert {:ok, %{tests: 2, skips: [], order: :emitted}} =
             Muro.emit_pytest(@build, book: "build.muro", impl: "host")

    compile_39(src)

    good = """
    def build_events():
        return [
            ("builder", "pages", "render"),
            ("builder", "index", "restore"),
            ("builder", "fresh"),
            ("builder", "index", "merge"),
        ]

    def run_events():
        return [
            ("key", "site", ("builder", "pages", "render")),
            ("key", "site", ("builder", "index", "restore")),
            ("key", "site", ("builder", "fresh")),
            ("key", "site", ("builder", "index", "merge")),
        ]
    """

    assert {0, out} = pytest(src, good)
    assert out =~ "2 passed"
    refute out =~ @restore

    bad = """
    def build_events():
        return [
            ("builder", "pages", "render"),
            ("builder", "fresh"),
            ("builder", "index", "merge"),
            ("builder", "index", "restore"),
        ]

    def run_events():
        return [
            ("key", "site", ("builder", "pages", "render")),
            ("key", "site", ("builder", "index", "restore")),
            ("key", "site", ("builder", "fresh")),
            ("key", "site", ("builder", "index", "merge")),
        ]
    """

    assert {code, failed} = pytest(src, bad)
    assert code != 0
    assert failed =~ @restore
  end

  test "a missing recorder skips, and a session and a family pass and fail" do
    src = build_source()
    assert {0, skipped} = pytest(src, "def unused():\n    return []\n")
    assert skipped =~ "host does not export build_events"
    assert skipped =~ "host does not export run_events"

    ping = emit!("examples/ping.muro", book: "ping.muro", impl: "host")

    assert {0, passed} =
             pytest(ping, "def ping_events():\n    return [(\"recv\", 3), (\"send\", 4)]\n")

    assert passed =~ "passed"

    assert {code, failed} =
             pytest(ping, "def ping_events():\n    return [(\"send\", 4), (\"recv\", 3)]\n")

    assert code != 0
    assert failed =~ "ping.muro ping"

    family = emit!("examples/keyed-release.muro", book: "keyed-release.muro", impl: "host")

    good = """
    def rollout_events():
        return [
            ("arrive", "a", "front", 0),
            ("task", 0, ("send", "ok")),
            ("resolved", 0),
        ]
    """

    assert {0, ok_family} = pytest(family, good)
    assert ok_family =~ "passed"

    bad = """
    def rollout_events():
        return [("arrive", "a", "worker", 0), ("resolved", 0)]
    """

    assert {code, bad_family} = pytest(family, bad)
    assert code != 0
    assert bad_family =~ "keyed-release.muro rollout"
  end

  test "python refuses a session book" do
    assert {:raise, "", "c:session in ping (session)"} =
             Muro.CLI.Emit.run(["examples/ping.muro", "--backend", "python"])

    assert_raise Mix.Error, ~r/c:session in ping \(session\)/, fn ->
      Mix.Tasks.Muro.Emit.run(["examples/ping.muro", "--backend", "python"])
    end

    refute File.regular?("examples/ping.py")
  end

  test "gen writes the checker and the order tests for a pytest entry" do
    dir = Path.join(System.tmp_dir!(), "muro-pytest-gen-#{System.unique_integer([:positive])}")
    File.mkdir_p!(Path.join(dir, "priv/muro"))
    File.cp!("examples/ping.muro", Path.join(dir, "priv/muro/ping.muro"))
    on_exit(fn -> File.rm_rf(dir) end)
    version = Mix.Tasks.Muro.version()

    File.write!(Path.join(dir, "muro.exs"), """
    [
      muro: "#{version}",
      modules: [
        {"priv/muro/ping.muro", "test/ping_test.py", [kind: :pytest, impl: "host"]}
      ]
    ]
    """)

    {:ok, manifest} = Muro.Manifest.load(dir)
    assert {:ok, ["written test/ping_test.py"]} = Muro.Gen.generate(manifest, dir, version)
    text = File.read!(Path.join(dir, "test/ping_test.py"))
    assert text =~ "from __future__ import annotations"
    assert text =~ "def trace("
    assert text =~ "def test_order_ping("
    assert text =~ "Generated by Muro #{version} from priv/muro/ping.muro"
  end

  defp build_source do
    emit!(@build, book: "build.muro", impl: "host")
  end

  defp emit!(path, opts) do
    assert {:ok, %{source: src, order: :emitted}} = Muro.emit_pytest(path, opts)
    src
  end

  defp first_statement(src) do
    src
    |> String.split("\n")
    |> Enum.find(fn line -> line != "" and not String.starts_with?(line, "#") end)
  end

  defp compile_39(src) do
    dir = tmp()
    path = Path.join(dir, "book_test.py")
    File.write!(path, src)

    {out, code} = System.cmd(python(), ["-m", "py_compile", path], stderr_to_stdout: true)
    assert code == 0, out

    {out, code} =
      System.cmd(
        python(),
        [
          "-c",
          "import ast, pathlib, sys; ast.parse(pathlib.Path(sys.argv[1]).read_text(), feature_version=(3, 9))",
          path
        ],
        stderr_to_stdout: true
      )

    assert code == 0, out
  end

  defp pytest(src, host) do
    dir = tmp()
    File.write!(Path.join(dir, "book_test.py"), src)
    File.write!(Path.join(dir, "host.py"), host)

    {out, code} =
      System.cmd(python(), ["-m", "pytest", "-q", "-rs", "book_test.py"],
        cd: dir,
        stderr_to_stdout: true,
        env: [{"PYTHONPATH", dir}]
      )

    {code, out}
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro-pytest-order-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf(dir) end)
    dir
  end

  defp python do
    case System.get_env("MURO_PYTEST_PYTHON") do
      bin when is_binary(bin) and bin != "" -> bin
      _other -> System.find_executable("python3") || "python3"
    end
  end
end
