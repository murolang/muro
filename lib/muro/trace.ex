defmodule Muro.Trace do
  @moduledoc """
  Check NDJSON traces and live incoming messages against one session or one
  choreography, inspect remaining protocols and allowed next transitions,
  save and restore checker state, and generate valid traces.

  A session decides conformance through `Muro.Deriv`:

    * Finite protocols (`end`, `send`, `recv`, `dsend`, `drecv`, `esend`,
      `erecv`, `isend`, `irecv`, `choose`, `branch`, and `case`) step with
      `Muro.Deriv.delta/3`.
    * Closed guarded recursive protocols in the `DerivRec` fragment (`end`,
      `send`, `recv`, `choose`, `branch`, `rec`, and `svar`) compile with
      `Muro.Deriv.elab_c/2` and `Muro.Deriv.load/1` and step with
      `Muro.Deriv.delta_rec/4`.
    * Surface extensions outside those two Agda fragments (named
      continuations, parameterised session jumps, and guarded `rec` combined
      with dependent, evidence, indexed, or `case` heads) step with
      `Muro.Deriv.expose_ext/6` and `Muro.Deriv.delta_ext/4`.

  Explicit cases outside `Muro.Deriv`:

    * Affine channel abandonment (`action: "stop"` on an unmarked or `%0`
      session).
    * Omitted optional NDJSON payloads on non-evidence, non-selecting
      session actions (synthesizing a witness for non-dependent payloads,
      and leaving an omitted dependent `Nat` binder uninstantiated so any
      later evidence bound or vector length naming it is refused by
      `Muro.Deriv`).
    * Choreographies, which continue to step `Muro.Choreo.advance/2` in the
      written order.

  Saved state uses the safe JSON schema `"muro.trace.state/v1"`, tied to
  the protocol by name, kind, and SHA-256 fingerprint, and validated on
  restore by replaying every recorded event through the same stepper.
  A refusal never mutates checker state. The manual page is
  `manual/trace.md`.
  """

  alias Muro.{Check, Choreo, Deriv, Load, Session}

  @state_schema "muro.trace.state/v1"
  @top_state_keys ["instances", "kind", "line", "protocol", "protocol_sha256", "schema"]
  @inst_state_keys ["done", "events", "expected", "id", "remaining", "stopped"]
  @event_entry_keys ["event", "line"]

  defstruct [
    :kind,
    :name,
    :proto,
    :mult,
    :book,
    :decls,
    :roles,
    :catalog,
    :engine_init,
    :fingerprint,
    line: 0,
    events: 0,
    instances: %{},
    order: [],
    actions: MapSet.new(),
    branches: MapSet.new()
  ]

  @type t :: %__MODULE__{}

  def default_limit, do: 16
  def default_max_steps, do: 32
  def state_schema, do: @state_schema

  # ------------------------------------------------------------------------
  # Incremental, resumable API
  # ------------------------------------------------------------------------

  @doc """
  Start an incremental trace checker for one session or choreography in
  `spec_path`.

  Options:

    * `:protocol` - protocol name when the book declares more than one.
    * `:fuel` - checker fuel (default `Muro.Check.default_fuel()`).
  """
  def start(spec_path, opts \\ []) when is_binary(spec_path) and is_list(opts) do
    prepare(spec_path, opts)
  end

  @doc """
  Feed one decoded NDJSON event object into `state`.

  Returns `{:ok, next_state, info}` on acceptance, where `info` reports
  the instance `id`, `line`, `engine`, formatted `remaining` protocol,
  underlying `residual`, allowed `expected` transitions, `done`, and
  `stopped`.

  Returns `{:error, refusal}` on refusal or a malformed event object.
  `state` is unchanged after a refusal.
  """
  def step(%__MODULE__{} = state, event, opts \\ []) when is_map(event) and is_list(opts) do
    line = Keyword.get(opts, :line, state.line + 1)

    case id_of(event) do
      {:error, msg} ->
        inst = Map.get(state.instances, "", fresh_inst(state))
        {expected, remaining} = inspect_expected_and_remaining(state, inst)

        {:error,
         %{
           id: "",
           line: line,
           reason: msg,
           observed: event,
           expected: expected,
           remaining: remaining,
           prefix: inst.hist ++ [{line, event}]
         }}

      {:ok, id} ->
        inst = Map.get(state.instances, id, fresh_inst(state))

        case take_event(state, inst, %{line: line, id: id, obj: event}) do
          {:ok, inst2, cover, engine_tag} ->
            order =
              if Map.has_key?(state.instances, id), do: state.order, else: state.order ++ [id]

            next_state = %{
              state
              | instances: Map.put(state.instances, id, inst2),
                order: order,
                events: state.events + 1,
                actions: put_cover(state.actions, cover.action),
                branches: put_cover(state.branches, cover.branch),
                line: max(state.line, line)
            }

            info = step_info(next_state, id, line, inst2, engine_tag)
            {:ok, next_state, info}

          {:error, reason, expected, remaining, observed} ->
            {:error,
             %{
               id: id,
               line: line,
               reason: reason,
               observed: observed,
               expected: expected,
               remaining: remaining,
               prefix: inst.hist ++ [{line, observed}]
             }}
        end
    end
  end

  @doc """
  Feed one raw NDJSON line into `state`.

  Blank lines and `#` comment lines advance the line counter and return
  `{:skip, next_state}`. A valid accepted event returns
  `{:ok, next_state, info}`. A malformed line or protocol refusal returns
  `{:error, detail, next_state}`, where `next_state` advances only the
  line counter and keeps all instance states, counts, and coverage
  unchanged.
  """
  def step_line(%__MODULE__{} = state, raw_line) when is_binary(raw_line) do
    line_no = state.line + 1
    clean = strip_one_eol(raw_line)
    trimmed = String.trim(clean)
    bumped = %{state | line: line_no}

    cond do
      String.contains?(clean, "\n") ->
        {:error, %{type: :malformed, line: line_no, reason: "expected a single line", raw: clean},
         bumped}

      trimmed == "" or String.starts_with?(trimmed, "#") ->
        {:skip, bumped}

      true ->
        case JSON.decode(clean) do
          {:ok, obj} when is_map(obj) ->
            case id_of(obj) do
              {:error, msg} ->
                {:error, %{type: :malformed, line: line_no, reason: msg, raw: clean}, bumped}

              {:ok, _id} ->
                case step(state, obj, line: line_no) do
                  {:ok, next_state, info} ->
                    {:ok, next_state, info}

                  {:error, refusal} ->
                    {:error, Map.put(refusal, :type, :refusal), bumped}
                end
            end

          {:ok, _} ->
            {:error, %{type: :malformed, line: line_no, reason: "expected an object", raw: clean},
             bumped}

          {:error, _} ->
            {:error, %{type: :malformed, line: line_no, reason: "malformed JSON", raw: clean},
             bumped}
        end
    end
  end

  @doc """
  Return the legal next transitions for instance `id` (default `""`).
  """
  def expected(%__MODULE__{} = state, id \\ "") when is_binary(id) do
    inst = Map.get(state.instances, id, fresh_inst(state))

    case expose_inst(state, inst) do
      {:ok, head, inst_exp} -> {:ok, expected_from_head(head, inst_exp, state)}
      {:error, msg} -> {:error, msg}
    end
  end

  @doc """
  Inspect the remaining protocol for instance `id` (default `""`).
  """
  def remaining(%__MODULE__{} = state, id \\ "") when is_binary(id) do
    inst = Map.get(state.instances, id, fresh_inst(state))

    case expose_inst(state, inst) do
      {:ok, head, inst_exp} ->
        {:ok,
         %{
           id: id,
           engine: inst_exp.engine,
           text: format_remaining(head, inst_exp),
           residual: residual_of(head, inst_exp),
           expected: expected_from_head(head, inst_exp, state),
           done: head == :end and not inst_exp.stopped,
           stopped: inst_exp.stopped
         }}

      {:error, msg} ->
        {:error, msg}
    end
  end

  @doc """
  True when instance `id` (default `""`) has reached `end` without stopping.
  """
  def done?(%__MODULE__{} = state, id \\ "") when is_binary(id) do
    inst = Map.get(state.instances, id, fresh_inst(state))
    at_end?(state, inst)
  end

  @doc """
  Build the summary, coverage, and completeness report for `state`.
  """
  def report(%__MODULE__{} = state, opts \\ []) when is_list(opts) do
    violation = Keyword.get(opts, :violation)
    had_error = Keyword.get(opts, :had_error, false)

    pairs =
      cond do
        state.order == [] and violation == nil ->
          [{"", fresh_inst(state)}]

        violation != nil ->
          order =
            if Map.has_key?(state.instances, violation.id) do
              state.order
            else
              state.order ++ [violation.id]
            end

          Enum.map(order, fn id ->
            {id, Map.get(state.instances, id, fresh_inst(state))}
          end)

        true ->
          Enum.map(state.order, fn id -> {id, Map.fetch!(state.instances, id)} end)
      end

    build_report(state, pairs, violation, had_error, opts)
  end

  @doc """
  Serialize `state` to a safe, versioned JSON-compatible map
  (`schema: "muro.trace.state/v1"`).
  """
  def save(%__MODULE__{} = state) do
    instances =
      Enum.map(state.order, fn id ->
        inst = Map.fetch!(state.instances, id)
        serialize_instance(state, id, inst)
      end)

    {:ok,
     %{
       "schema" => @state_schema,
       "protocol" => state.name,
       "kind" => kind_name(state.kind),
       "protocol_sha256" => state.fingerprint,
       "line" => state.line,
       "instances" => instances
     }}
  end

  @doc """
  Write `save(state)` as UTF-8 JSON to `path` atomically.
  """
  def save_file(%__MODULE__{} = state, path) when is_binary(path) do
    with {:ok, data} <- save(state) do
      json = JSON.encode!(data) <> "\n"
      dir = Path.dirname(path)
      tmp = "#{path}.tmp.#{System.unique_integer([:positive, :monotonic])}"

      with :ok <- File.mkdir_p(dir),
           :ok <- File.write(tmp, json),
           :ok <- File.rename(tmp, path) do
        :ok
      else
        {:error, reason} ->
          _ = File.rm(tmp)
          {:error, "cannot write state file #{path}: #{:file.format_error(reason)}"}
      end
    end
  end

  @doc """
  Validate and restore saved state (a map or JSON binary) against
  `spec_or_state` (either a `.muro` file path or an existing `%Muro.Trace{}`).

  Rejects malformed JSON, unsupported schemas, state saved for a different
  protocol or modified protocol body, tampered snapshots, duplicate
  instance ids, or any recorded event that `Muro.Deriv` (or
  `Muro.Choreo.advance/2` for choreographies) refuses.
  """
  def restore(spec_or_state, saved, opts \\ [])

  def restore(spec_path, saved, opts) when is_binary(spec_path) and is_list(opts) do
    with {:ok, base} <- start(spec_path, opts) do
      restore(base, saved, opts)
    end
  end

  def restore(%__MODULE__{} = base, saved, _opts) when is_binary(saved) do
    case JSON.decode(saved) do
      {:ok, map} when is_map(map) -> restore(base, map, [])
      {:ok, _} -> {:error, "invalid state: expected an object"}
      {:error, _} -> {:error, "invalid state: malformed JSON"}
    end
  end

  def restore(%__MODULE__{} = base, saved, _opts) when is_map(saved) do
    fresh_base = reset_state(base)

    with :ok <- validate_top_keys(saved),
         :ok <- validate_header(fresh_base, saved),
         {:ok, top_line} <- validate_non_neg_int(saved["line"], "line"),
         {:ok, raw_instances} <- validate_list(saved["instances"], "instances"),
         {:ok, restored} <- replay_saved_instances(fresh_base, raw_instances, top_line) do
      {:ok, %{restored | line: top_line}}
    end
  end

  def restore(%__MODULE__{}, _saved, _opts), do: {:error, "invalid state: expected an object"}

  @doc """
  Read a saved state JSON file from `path` and validate it with `restore/3`.
  """
  def restore_file(spec_or_state, path, opts \\ []) when is_binary(path) and is_list(opts) do
    case File.read(path) do
      {:ok, text} -> restore(spec_or_state, text, opts)
      {:error, _} -> {:error, "missing state file #{path}"}
    end
  end

  # ------------------------------------------------------------------------
  # Batch checking and live streaming
  # ------------------------------------------------------------------------

  @doc """
  Check `trace` against the protocol in `spec_path`.

  `trace` is a path, `"-"`, or `{:text, binary}`. Returns `{:ok, report}`,
  `{:error, report}` when the trace was stepped and refused, or
  `{:error, message}` when the book, the protocol, the state file, or the
  trace file could not be read.
  """
  def check(spec_path, trace, opts \\ []) when is_binary(spec_path) and is_list(opts) do
    with {:ok, state0} <- boot_state(spec_path, opts),
         {:ok, text} <- read_trace(trace),
         {:ok, events, total_lines} <- parse_lines(text, state0.line) do
      judge(state0, events, total_lines, opts)
    end
  end

  @doc """
  Run live NDJSON checking line by line from an input stream, writing and
  flushing each event's outcome immediately before waiting for the next line.

  Options:

    * `:protocol` - protocol name when the book declares more than one.
    * `:fuel` - checker fuel (default `Muro.Check.default_fuel()`).
    * `:json` - emit one JSON object per line on stdout (NDJSON) and keep
      stderr empty.
    * `:complete` - require every instance to reach `end` by EOF.
    * `:require_all_actions` - require every static action to be observed.
    * `:require_all_branches` - require every static branch to be observed.
    * `:load_state` - restore saved state from this path before reading.
    * `:save_state` - save valid checker state to this path at EOF.
    * `:input` - IO device or 0-arity reader function (default `:stdio`).
    * `:output` - IO device or 1-arity writer function (default `:stdio`).
    * `:err_output` - IO device or 1-arity writer function (default `:stderr`).

  Returns `{:ok, report}` when no refusal, malformed line, incomplete
  instance, or coverage miss occurred, `{:error, report}` when checking
  finished with one or more refusals/failures, or `{:error, message}` on
  startup or state I/O error.
  """
  def live(spec_path, opts \\ []) when is_binary(spec_path) and is_list(opts) do
    input = Keyword.get(opts, :input, :stdio)
    output = Keyword.get(opts, :output, :stdio)
    err_output = Keyword.get(opts, :err_output, :stderr)
    json? = Keyword.get(opts, :json, false)

    with {:ok, state0} <- boot_state(spec_path, opts) do
      {final_state, had_error} =
        live_loop(state0, false, input, output, err_output, json?)

      with :ok <- maybe_save_state(final_state, opts[:save_state]) do
        {status, rep} = report(final_state, Keyword.put(opts, :had_error, had_error))
        emit_live_summary(rep, json?, output, err_output)
        {status, rep}
      end
    end
  end

  @doc """
  Write valid NDJSON traces for the protocol in `spec_path`.

  The same book and the same bounds write the same text.
  """
  def generate(spec_path, opts \\ []) when is_binary(spec_path) and is_list(opts) do
    limit = Keyword.get(opts, :limit, default_limit())
    budget = Keyword.get(opts, :max_steps, default_max_steps())

    with {:ok, state} <- start(spec_path, opts),
         {:ok, traces} <- explore(state, fresh_inst(state), [], budget, MapSet.new(), [], limit) do
      {:ok, render(traces)}
    else
      {:error, msg} -> {:error, msg}
    end
  end

  # ------------------------------------------------------------------------
  # Startup, selection, engine compilation, and protocol fingerprinting
  # ------------------------------------------------------------------------

  defp boot_state(spec_path, opts) do
    case opts[:load_state] do
      nil -> start(spec_path, opts)
      path when is_binary(path) -> restore_file(spec_path, path, opts)
    end
  end

  defp maybe_save_state(_state, nil), do: :ok
  defp maybe_save_state(state, path) when is_binary(path), do: save_file(state, path)

  defp prepare(path, opts) do
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())

    with {:ok, book} <- Load.file(path, fuel: fuel),
         {:ok, picked} <- select(book, opts[:protocol]) do
      assemble(book, picked)
    end
  end

  defp select(book, name) do
    protocols = protocols(book)
    families = for d <- book, Map.get(d, :kind) == :family, do: d.name

    cond do
      is_binary(name) ->
        matches = Enum.filter(protocols, fn {n, _} -> n == name end)

        cond do
          match?([_, _ | _], matches) ->
            {:error, "protocol #{name} is a session and a choreography"}

          matches == [] and name in families ->
            {:error, name <> " is a family\n" <> candidate_block(protocols)}

          matches == [] ->
            {:error, "unknown protocol #{name}\n" <> candidate_block(protocols)}

          true ->
            {:ok, hd(matches)}
        end

      protocols == [] ->
        {:error, "no session or choreography"}

      match?([_], protocols) ->
        {:ok, hd(protocols)}

      true ->
        {:error, "--protocol is required\n" <> candidate_block(protocols)}
    end
  end

  defp protocols(book) do
    for d <- book,
        kind = Map.get(d, :kind),
        kind in [:session, :choreography],
        do: {d.name, kind}
  end

  defp candidate_block(protocols) do
    lines =
      Enum.map(protocols, fn {name, kind} ->
        "  #{name} (#{kind_name(kind)})"
      end)

    "candidates:\n" <> Enum.join(lines, "\n")
  end

  defp kind_name(:session), do: "session"
  defp kind_name(:choreography), do: "choreography"

  defp assemble(book, {name, :session}) do
    decl = Enum.find(book, &(Map.get(&1, :kind) == :session and &1.name == name))

    cond do
      Map.get(decl, :params, []) != [] ->
        {:error, "session #{name} takes parameters"}

      true ->
        case Check.open_session(book, name) do
          {:ok, opened} ->
            case guard_runs(opened.proto) do
              :run ->
                {:error, "session #{name}: a case on a run is not a trace event"}

              :off ->
                with {:ok, engine_init} <- init_engine(:session, opened.proto, name) do
                  decls = Deriv.decls(book)
                  catalog = walk_session(opened.proto, [], empty_cat())
                  fp = session_fingerprint(name, opened.mult, opened.proto, decls, book)

                  {:ok,
                   %__MODULE__{
                     kind: :session,
                     name: name,
                     proto: opened.proto,
                     mult: opened.mult,
                     book: book,
                     decls: decls,
                     roles: [],
                     catalog: catalog,
                     engine_init: engine_init,
                     fingerprint: fp
                   }}
                end
            end

          {:error, msg} ->
            {:error, msg}
        end
    end
  end

  defp assemble(book, {name, :choreography}) do
    decl = Enum.find(book, &(Map.get(&1, :kind) == :choreography and &1.name == name))
    catalog = walk_choreo(decl.body, [], empty_cat())
    fp = choreo_fingerprint(name, decl.roles, decl.body)

    {:ok,
     %__MODULE__{
       kind: :choreography,
       name: name,
       proto: decl.body,
       mult: :affine,
       book: book,
       decls: %{},
       roles: decl.roles,
       catalog: catalog,
       engine_init: {:choreography, decl.body},
       fingerprint: fp
     }}
  end

  defp init_engine(:session, proto, name) do
    cond do
      Deriv.finite?(proto) ->
        {:ok, {:finite, proto}}

      Deriv.rec_table_fragment?(proto) ->
        case Deriv.elab_c([], proto) do
          {:good, cexp} ->
            case Deriv.load(cexp) do
              {:ok, {table, entry}} ->
                slot_meta = build_slot_meta(cexp, proto)
                {:ok, {:rec_table, table, entry, slot_meta}}

              :none ->
                {:error, "invalid recursive protocol #{name}"}
            end

          :bad_unguarded ->
            {:error, "unguarded session call"}

          {:bad_free, x} ->
            {:error, "free session variable #{x}"}
        end

      true ->
        {:ok, {:ext, proto, [], start_scope_of(proto, name)}}
    end
  end

  defp session_fingerprint(name, mult, proto, decls, book) do
    jumps = collect_reachable_sessions(proto, book, %{})

    term = {:muro_trace_session_v1, name, mult, proto, decls, jumps}

    :crypto.hash(:sha256, :erlang.term_to_binary(term, [:deterministic]))
    |> Base.encode16(case: :lower)
  end

  defp choreo_fingerprint(name, roles, body) do
    term = {:muro_trace_choreo_v1, name, roles, body}

    :crypto.hash(:sha256, :erlang.term_to_binary(term, [:deterministic]))
    |> Base.encode16(case: :lower)
  end

  defp collect_reachable_sessions(proto, book, acc) do
    targets =
      proto
      |> session_targets([])
      |> Enum.map(&jump_name/1)
      |> Enum.uniq()

    Enum.reduce(targets, acc, fn target, acc ->
      if Map.has_key?(acc, target) do
        acc
      else
        case Enum.find(book, &(Map.get(&1, :kind) == :session and &1.name == target)) do
          nil ->
            acc

          sess ->
            entry = %{
              params: Map.get(sess, :params, []),
              proto: sess.proto,
              mult: Map.get(sess, :mult, :affine)
            }

            acc = Map.put(acc, target, entry)
            collect_reachable_sessions(sess.proto, book, acc)
        end
      end
    end)
  end

  defp session_targets({:sjump, target, _args}, acc), do: [target | acc]
  defp session_targets({:sess, target, _args}, acc), do: [target | acc]
  defp session_targets({:dual, name}, acc) when is_binary(name), do: [name | acc]
  defp session_targets({:dual, inner}, acc), do: session_targets(inner, acc)

  defp session_targets(term, acc) when is_tuple(term) do
    Enum.reduce(Tuple.to_list(term), acc, &session_targets/2)
  end

  defp session_targets(terms, acc) when is_list(terms) do
    Enum.reduce(terms, acc, &session_targets/2)
  end

  defp session_targets(_other, acc), do: acc

  defp reset_state(%__MODULE__{} = state) do
    %{
      state
      | line: 0,
        events: 0,
        instances: %{},
        order: [],
        actions: MapSet.new(),
        branches: MapSet.new()
    }
  end

  defp fresh_inst(%__MODULE__{engine_init: {:finite, proto}, name: name}) do
    %{
      engine: :finite,
      proto: proto,
      table: nil,
      idx: nil,
      slot_meta: nil,
      frames: [],
      pos: [],
      pos_frames: [],
      scope: name,
      omitted: MapSet.new(),
      stopped: false,
      hist: []
    }
  end

  defp fresh_inst(%__MODULE__{engine_init: {:rec_table, table, entry, slot_meta}, name: name}) do
    pos = Map.fetch!(slot_meta, entry).pos

    %{
      engine: :rec_table,
      proto: nil,
      table: table,
      idx: entry,
      slot_meta: slot_meta,
      frames: [],
      pos: pos,
      pos_frames: [],
      scope: name,
      omitted: MapSet.new(),
      stopped: false,
      hist: []
    }
  end

  defp fresh_inst(%__MODULE__{engine_init: {:ext, proto, frames, scope}}) do
    %{
      engine: :ext,
      proto: proto,
      table: nil,
      idx: nil,
      slot_meta: nil,
      frames: frames,
      pos: [],
      pos_frames: [],
      scope: scope,
      omitted: MapSet.new(),
      stopped: false,
      hist: []
    }
  end

  defp fresh_inst(%__MODULE__{engine_init: {:choreography, body}, name: name}) do
    %{
      engine: :choreography,
      proto: body,
      table: nil,
      idx: nil,
      slot_meta: nil,
      frames: [],
      pos: [],
      pos_frames: [],
      scope: name,
      omitted: MapSet.new(),
      stopped: false,
      hist: []
    }
  end

  # Mirror `Muro.Deriv.compile_c/3`'s exact slot allocation order to attach
  # each `DerivRec` slot index to its static coverage position and source AST.
  defp build_slot_meta(cexp, proto) do
    {meta, _next_idx} = walk_slot_meta(cexp, proto, [], %{}, 0)
    meta
  end

  defp walk_slot_meta({:c_var, _}, _proto, _pos, meta, next_idx), do: {meta, next_idx}

  defp walk_slot_meta({:c_emb, g}, proto, pos, meta, next_idx) do
    {_recs, core} = strip_leading_recs(proto)
    meta = Map.put(meta, next_idx, %{pos: pos, proto: proto})
    walk_slot_g(g, core, pos, meta, next_idx + 1)
  end

  defp walk_slot_meta({:c_mu, _xs, g}, proto, pos, meta, next_idx) do
    {_recs, core} = strip_leading_recs(proto)
    meta = Map.put(meta, next_idx, %{pos: pos, proto: proto})
    walk_slot_g(g, core, pos, meta, next_idx + 1)
  end

  defp walk_slot_g(:g_end, _core, _pos, meta, next_idx), do: {meta, next_idx}

  defp walk_slot_g({:g_send, _a, c}, {:send, _ty, s}, pos, meta, next_idx) do
    walk_slot_meta(c, s, pos ++ [:k], meta, next_idx)
  end

  defp walk_slot_g({:g_recv, _a, c}, {:recv, _ty, s}, pos, meta, next_idx) do
    walk_slot_meta(c, s, pos ++ [:k], meta, next_idx)
  end

  defp walk_slot_g({:g_choose, c, d}, {:choose, s, t}, pos, meta, next_idx) do
    {meta, next_idx} = walk_slot_meta(c, s, pos ++ [0], meta, next_idx)
    walk_slot_meta(d, t, pos ++ [1], meta, next_idx)
  end

  defp walk_slot_g({:g_branch, c, d}, {:branch, s, t}, pos, meta, next_idx) do
    {meta, next_idx} = walk_slot_meta(c, s, pos ++ [0], meta, next_idx)
    walk_slot_meta(d, t, pos ++ [1], meta, next_idx)
  end

  defp walk_slot_g(_g, _core, _pos, meta, next_idx), do: {meta, next_idx}

  defp strip_leading_recs({:rec, name, body}) do
    {names, core} = strip_leading_recs(body)
    {[name | names], core}
  end

  defp strip_leading_recs(other), do: {[], other}

  defp empty_cat, do: %{actions: [], branches: []}

  defp guard_runs(:end), do: :off
  defp guard_runs({:svar, _}), do: :off
  defp guard_runs({:sjump, _, _}), do: :off
  defp guard_runs({:case, {:run, _, _}, _}), do: :run
  defp guard_runs({:case, {:run, _, _, _}, _}), do: :run

  defp guard_runs({:case, scrut, arms}) do
    if guard_runs(scrut) == :run or Enum.any?(arms, fn {_, body} -> guard_runs(body) == :run end) do
      :run
    else
      :off
    end
  end

  defp guard_runs(term) when is_tuple(term) do
    if Enum.any?(Tuple.to_list(term), &(guard_runs(&1) == :run)), do: :run, else: :off
  end

  defp guard_runs(term) when is_list(term) do
    if Enum.any?(term, &(guard_runs(&1) == :run)), do: :run, else: :off
  end

  defp guard_runs(_), do: :off

  # Positions are the static address of a step. `rec` stays at its
  # position. A send or recv continues at `pos ++ [:k]`. A choice arm
  # `i` continues at `pos ++ [i]`. An `svar` or `sjump` is a back edge.
  defp walk_session({:rec, _name, body}, pos, cat), do: walk_session(body, pos, cat)
  defp walk_session({:svar, _}, _pos, cat), do: cat
  defp walk_session({:sjump, _, _}, _pos, cat), do: cat
  defp walk_session(:end, _pos, cat), do: cat

  defp walk_session({:choose, left, right}, pos, cat) do
    cat
    |> add_branch({pos, 0}, "choose 0")
    |> add_branch({pos, 1}, "choose 1")
    |> then_walk(left, pos ++ [0])
    |> then_walk(right, pos ++ [1])
  end

  defp walk_session({:branch, left, right}, pos, cat) do
    cat
    |> add_branch({pos, 0}, "branch 0")
    |> add_branch({pos, 1}, "branch 1")
    |> then_walk(left, pos ++ [0])
    |> then_walk(right, pos ++ [1])
  end

  defp walk_session({:isend, name, left, right}, pos, cat) do
    text = Session.step_proto({:isend, name, left, right})

    cat
    |> add_action(pos, text)
    |> add_branch({pos, 0}, text <> " 0")
    |> add_branch({pos, 1}, text <> " 1")
    |> then_walk(left, pos ++ [0])
    |> then_walk(right, pos ++ [1])
  end

  defp walk_session({:irecv, name, left, right}, pos, cat) do
    text = Session.step_proto({:irecv, name, left, right})

    cat
    |> add_action(pos, text)
    |> add_branch({pos, 0}, text <> " 0")
    |> add_branch({pos, 1}, text <> " 1")
    |> then_walk(left, pos ++ [0])
    |> then_walk(right, pos ++ [1])
  end

  defp walk_session({tag, name, ty, {:case, {:name, name}, arms}}, pos, cat)
       when tag in [:dsend, :drecv, :esend, :erecv] do
    text = action_text({tag, name, ty, :end})
    case_pos = pos ++ [:k]

    arms
    |> Enum.with_index()
    |> Enum.reduce(add_action(cat, pos, text), fn {{label, body}, i}, cat ->
      cat
      |> add_branch({case_pos, i}, text <> " " <> to_string(label))
      |> then_walk(body, case_pos ++ [i])
    end)
  end

  defp walk_session({tag, ty, cont}, pos, cat) when tag in [:send, :recv] do
    cat
    |> add_action(pos, action_text({tag, ty, :end}))
    |> then_walk(cont, pos ++ [:k])
  end

  defp walk_session({tag, name, ty, cont}, pos, cat)
       when tag in [:dsend, :drecv, :esend, :erecv] do
    cat
    |> add_action(pos, action_text({tag, name, ty, :end}))
    |> then_walk(cont, pos ++ [:k])
  end

  defp walk_session(_other, _pos, cat), do: cat

  defp then_walk(cat, proto, pos), do: walk_session(proto, pos, cat)

  defp action_text(proto), do: Session.step_proto(proto)

  defp walk_choreo(:end, _pos, cat), do: cat

  defp walk_choreo({:comm, a, b, label, ty, cont}, pos, cat) do
    cat
    |> add_action(pos, Choreo.show_message(a, b, label, ty))
    |> then_walk_g(cont, pos ++ [:k])
  end

  defp walk_choreo({:choice, role, branches}, pos, cat) do
    branches
    |> Enum.with_index()
    |> Enum.reduce(cat, fn {{label, body}, i}, cat ->
      cat
      |> add_branch({pos, i}, "#{role} chooses #{label}")
      |> then_walk_g(body, pos ++ [i])
    end)
  end

  defp then_walk_g(cat, proto, pos), do: walk_choreo(proto, pos, cat)

  defp add_action(cat, id, text), do: %{cat | actions: cat.actions ++ [%{id: id, text: text}]}

  defp add_branch(cat, id, text), do: %{cat | branches: cat.branches ++ [%{id: id, text: text}]}

  # ------------------------------------------------------------------------
  # Batch reading and line parsing
  # ------------------------------------------------------------------------

  defp read_trace("-") do
    case IO.read(:stdio, :eof) do
      :eof -> {:ok, ""}
      data when is_binary(data) -> {:ok, data}
    end
  end

  defp read_trace({:text, data}) when is_binary(data), do: {:ok, data}

  defp read_trace(path) when is_binary(path) do
    case File.read(path) do
      {:ok, data} -> {:ok, data}
      {:error, _} -> {:error, "missing file #{path}"}
    end
  end

  defp parse_lines(text, base_line) do
    raw_lines = split_trace_lines(text)
    total = length(raw_lines)

    res =
      raw_lines
      |> Enum.with_index(base_line + 1)
      |> Enum.reduce_while({:ok, []}, fn {line, n}, {:ok, acc} ->
        cond do
          String.trim(line) == "" ->
            {:cont, {:ok, acc}}

          String.starts_with?(String.trim_leading(line), "#") ->
            {:cont, {:ok, acc}}

          true ->
            case JSON.decode(line) do
              {:ok, obj} when is_map(obj) ->
                case id_of(obj) do
                  {:ok, id} -> {:cont, {:ok, acc ++ [%{line: n, id: id, obj: obj}]}}
                  {:error, msg} -> {:halt, {:error, "line #{n}: #{msg}"}}
                end

              {:ok, _} ->
                {:halt, {:error, "line #{n}: expected an object"}}

              {:error, _} ->
                {:halt, {:error, "line #{n}: malformed JSON"}}
            end
        end
      end)

    case res do
      {:ok, events} -> {:ok, events, base_line + total}
      {:error, _} = err -> err
    end
  end

  defp split_trace_lines(""), do: []

  defp split_trace_lines(text) do
    text
    |> strip_one_eol()
    |> String.split(~r/\r?\n/)
  end

  defp strip_one_eol(text) do
    cond do
      String.ends_with?(text, "\r\n") -> String.replace_suffix(text, "\r\n", "")
      String.ends_with?(text, "\n") -> String.replace_suffix(text, "\n", "")
      true -> text
    end
  end

  defp id_of(obj) do
    case Map.fetch(obj, "id") do
      :error -> {:ok, ""}
      {:ok, id} when is_binary(id) -> {:ok, id}
      {:ok, _} -> {:error, "id must be a string"}
    end
  end

  defp judge(state0, events, total_lines, opts) do
    {final_state, violation} =
      Enum.reduce_while(events, {state0, nil}, fn row, {st, nil} ->
        case step(st, row.obj, line: row.line) do
          {:ok, st2, _info} ->
            {:cont, {st2, nil}}

          {:error, refusal} ->
            {:halt, {st, refusal}}
        end
      end)

    final_state =
      if violation == nil do
        %{final_state | line: max(final_state.line, total_lines)}
      else
        final_state
      end

    with :ok <- maybe_save_state(final_state, opts[:save_state]) do
      report(final_state, Keyword.put(opts, :violation, violation))
    end
  end

  defp put_cover(set, nil), do: set
  defp put_cover(set, id), do: MapSet.put(set, id)

  # ------------------------------------------------------------------------
  # Live line-by-line loop
  # ------------------------------------------------------------------------

  defp live_loop(state, had_error, input, output, err_output, json?) do
    case read_live_line(input) do
      :eof ->
        {state, had_error}

      {:error, reason} ->
        line_no = state.line + 1
        msg = "input read error: #{inspect(reason)}"
        emit_live_malformed(line_no, msg, json?, output, err_output)
        {%{state | line: line_no}, true}

      line when is_binary(line) ->
        case step_line(state, line) do
          {:skip, next_state} ->
            live_loop(next_state, had_error, input, output, err_output, json?)

          {:ok, next_state, info} ->
            emit_live_ok(info, json?, output)
            live_loop(next_state, had_error, input, output, err_output, json?)

          {:error, %{type: :malformed} = err, next_state} ->
            emit_live_malformed(err.line, err.reason, json?, output, err_output)
            live_loop(next_state, true, input, output, err_output, json?)

          {:error, %{type: :refusal} = refusal, next_state} ->
            emit_live_refusal(refusal, json?, output, err_output)
            live_loop(next_state, true, input, output, err_output, json?)
        end
    end
  end

  defp read_live_line(reader) when is_function(reader, 0), do: reader.()
  defp read_live_line(device), do: IO.read(device, :line)

  defp write_live(writer, text) when is_function(writer, 1), do: writer.(text)
  defp write_live(device, text), do: IO.write(device, text)

  defp emit_live_ok(info, true, output) do
    obj = %{
      "type" => "step",
      "ok" => true,
      "line" => info.line,
      "id" => info.id,
      "engine" => Atom.to_string(info.engine),
      "remaining" => info.remaining,
      "expected" => info.expected,
      "done" => info.done,
      "stopped" => info.stopped
    }

    write_live(output, JSON.encode!(obj) <> "\n")
  end

  defp emit_live_ok(info, false, output) do
    tag = if info.id == "", do: "", else: " [#{info.id}]"

    tail =
      cond do
        info.done -> " | done"
        true -> " | expected: " <> Enum.join(info.expected, ", ")
      end

    line = "line #{info.line}#{tag}: ok | remaining: #{info.remaining}#{tail}\n"
    write_live(output, line)
  end

  defp emit_live_refusal(refusal, true, output, _err_output) do
    obj = %{
      "type" => "step",
      "ok" => false,
      "line" => refusal.line,
      "id" => refusal.id,
      "observed" => refusal.observed,
      "remaining" => refusal.remaining,
      "expected" => refusal.expected,
      "prefix" =>
        Enum.map(refusal.prefix, fn {line, event} ->
          %{"line" => line, "event" => event}
        end)
    }

    obj = if refusal.reason, do: Map.put(obj, "reason", refusal.reason), else: obj
    write_live(output, JSON.encode!(obj) <> "\n")
  end

  defp emit_live_refusal(refusal, false, _output, err_output) do
    tag = if refusal.id == "", do: "", else: " [#{refusal.id}]"

    why =
      if is_binary(refusal.reason),
        do: refusal.reason,
        else: "observed #{encode(refusal.observed)}"

    line =
      "line #{refusal.line}#{tag}: refused: #{why} | remaining: #{refusal.remaining} | expected: " <>
        Enum.join(refusal.expected, ", ") <> "\n"

    write_live(err_output, line)
  end

  defp emit_live_malformed(line_no, reason, true, output, _err_output) do
    obj = %{
      "type" => "error",
      "ok" => false,
      "line" => line_no,
      "reason" => reason
    }

    write_live(output, JSON.encode!(obj) <> "\n")
  end

  defp emit_live_malformed(line_no, reason, false, _output, err_output) do
    write_live(err_output, "line #{line_no}: #{reason}\n")
  end

  defp emit_live_summary(rep, true, output, _err_output) do
    decoded = JSON.decode!(rep.json)
    summary = Map.put(decoded, "type", "summary")
    write_live(output, JSON.encode!(summary) <> "\n")
  end

  defp emit_live_summary(rep, false, output, err_output) do
    write_live(output, rep.text)

    if rep.stderr != "" do
      write_live(err_output, rep.stderr <> "\n")
    end
  end

  # ------------------------------------------------------------------------
  # Event reading
  # ------------------------------------------------------------------------

  defp take_event(state, inst, row) do
    case read_event(state, row.obj, row.line) do
      {:error, reason} ->
        {expected, remaining} = inspect_expected_and_remaining(state, inst)
        {:error, reason, expected, remaining, row.obj}

      {:ok, ev} ->
        case step_instance(state, inst, ev) do
          {:ok, inst2, cover, engine_tag} ->
            {:ok, %{inst2 | hist: inst.hist ++ [{row.line, row.obj}]}, cover, engine_tag}

          {:error, reason, expected, remaining} ->
            {:error, reason, expected, remaining, row.obj}
        end
    end
  end

  defp read_event(%{kind: :session}, obj, line) do
    with {:ok, action} <- need_string(obj, "action", line),
         {:ok, role} <- need_string(obj, "role", line),
         {:ok, label} <- optional_label(obj, line) do
      {:ok,
       %{
         action: action,
         role: role,
         label: label,
         payload: Map.get(obj, "payload"),
         has_payload: Map.has_key?(obj, "payload"),
         line: line
       }}
    else
      {:error, msg} -> {:error, msg}
    end
  end

  defp read_event(%{kind: :choreography}, obj, line) do
    with {:ok, action} <- need_string(obj, "action", line) do
      if action == "choose" do
        with {:ok, role} <- need_string(obj, "role", line),
             {:ok, label} <- need_label(obj, line) do
          {:ok, %{kind: :choose, action: action, role: role, label: label, line: line}}
        end
      else
        with {:ok, from} <- message_from(obj, line),
             {:ok, to} <- need_string(obj, "to", line) do
          {:ok, %{kind: :msg, action: action, from: from, to: to, line: line}}
        end
      end
    end
  end

  defp message_from(obj, _line) do
    has_from = Map.has_key?(obj, "from")
    has_role = Map.has_key?(obj, "role")
    from = Map.get(obj, "from")
    role = Map.get(obj, "role")

    cond do
      has_from and not is_binary(from) ->
        {:error, "from must be a string"}

      has_role and not is_binary(role) ->
        {:error, "role must be a string"}

      has_from and has_role and from != role ->
        {:error, "from and role disagree"}

      has_from ->
        {:ok, from}

      has_role ->
        {:ok, role}

      true ->
        {:error, "missing from"}
    end
  end

  defp need_string(obj, key, _line) do
    case Map.fetch(obj, key) do
      :error -> {:error, "missing #{key}"}
      {:ok, value} when is_binary(value) -> {:ok, value}
      {:ok, _} -> {:error, "#{key} must be a string"}
    end
  end

  defp optional_label(obj, _line) do
    case Map.fetch(obj, "label") do
      :error -> {:ok, nil}
      {:ok, value} -> label_text(value)
    end
  end

  defp need_label(obj, _line) do
    case Map.fetch(obj, "label") do
      :error -> {:error, "missing label"}
      {:ok, value} -> label_text(value)
    end
  end

  defp label_text(n) when is_integer(n) and n >= 0, do: {:ok, Integer.to_string(n)}
  defp label_text(text) when is_binary(text), do: {:ok, text}
  defp label_text(_), do: {:error, "label must be a string"}

  # ------------------------------------------------------------------------
  # Session stepping through `Muro.Deriv` and choreography stepping through
  # `Muro.Choreo.advance/2`
  # ------------------------------------------------------------------------

  defp step_instance(%{kind: :session} = state, inst, ev) do
    case expose_inst(state, inst) do
      {:error, msg} ->
        {:error, msg, ["end"], "end"}

      {:ok, head, inst_exp} ->
        session_step(state, inst_exp, head, ev)
    end
  end

  defp step_instance(%{kind: :choreography} = state, inst, ev) do
    # Choreographies are outside `Muro.Deriv` and explicitly keep
    # `Muro.Choreo.advance/2` in the written order.
    choreo_step(state, inst, ev)
  end

  defp session_step(state, inst, head, ev) do
    cond do
      ev.role != state.name ->
        {:error, "wrong role #{ev.role}", expected_from_head(head, inst, state),
         format_remaining(head, inst)}

      inst.stopped ->
        {:error, nil, ["end"], "stopped"}

      head == :end ->
        {:error, nil, ["end"], "end"}

      ev.action == "stop" and state.mult == :linear ->
        {:error, "linear channel abandoned", expected_from_head(head, inst, state),
         format_remaining(head, inst)}

      ev.action == "stop" ->
        # Explicit trace-level affine abandonment (outside `Muro.Deriv`).
        {:ok, %{inst | stopped: true}, %{action: nil, branch: nil}, :stop}

      ev.action not in ["send", "recv", "choose", "branch"] ->
        {:error, "unknown action #{ev.action}", expected_from_head(head, inst, state),
         format_remaining(head, inst)}

      true ->
        step_session_deriv(state, inst, head, ev)
    end
  end

  defp step_session_deriv(state, inst, head, ev) do
    case event_to_deriv(head, ev, state.decls) do
      {:bad_event, reason} ->
        {:error, reason, expected_from_head(head, inst, state), format_remaining(head, inst)}

      {:omitted_dep_nat, dir, tag, name, cont} ->
        # Explicit NDJSON omitted-payload case for dependent `Nat`:
        # verify the head direction and type with `Muro.Deriv.delta/3`,
        # advance to `cont` without instantiating `name`, and record `name`
        # as omitted so any later evidence bound or vector length naming it
        # is refused by `Muro.Deriv`.
        case Deriv.delta({:say, dir, :any, {:nat, 0}}, {tag, name, :nat, :end}, state.decls) do
          {:ok, :end} ->
            meta = %{arm_idx: nil, omitted_name: name, bound_name: nil}
            inst2 = apply_deriv_step(inst, head, cont, inst.frames, meta)
            {:ok, inst2, cover_for(head, inst.pos, meta), inst.engine}

          :none ->
            reason = diagnose_deriv_refusal(head, ev, inst, state)
            {:error, reason, expected_from_head(head, inst, state), format_remaining(head, inst)}
        end

      {:move, mv, meta} ->
        case run_deriv(inst, head, mv, state.decls) do
          {:ok, inst2} ->
            inst2 = finalize_deriv_inst(inst, inst2, head, meta)
            {:ok, inst2, cover_for(head, inst.pos, meta), inst.engine}

          :none ->
            reason = diagnose_deriv_refusal(head, ev, inst, state)
            {:error, reason, expected_from_head(head, inst, state), format_remaining(head, inst)}
        end
    end
  end

  defp run_deriv(%{engine: :finite, proto: proto} = inst, _head, mv, decls) do
    case Deriv.delta(mv, proto, decls) do
      {:ok, residual} -> {:ok, %{inst | proto: residual}}
      :none -> :none
    end
  end

  defp run_deriv(%{engine: :rec_table, table: table, idx: idx} = inst, _head, mv, decls) do
    case Deriv.delta_rec(table, mv, idx, decls) do
      {:ok, next_idx} ->
        next_pos = Map.fetch!(inst.slot_meta, next_idx).pos
        {:ok, %{inst | idx: next_idx, pos: next_pos}}

      :none ->
        :none
    end
  end

  defp run_deriv(%{engine: :ext, frames: frames} = inst, head, mv, decls) do
    case Deriv.delta_ext(mv, head, frames, decls) do
      {:ok, residual, frames2} -> {:ok, %{inst | proto: residual, frames: frames2}}
      :none -> :none
    end
  end

  defp finalize_deriv_inst(_before, %{engine: :rec_table} = after_inst, _head, _meta) do
    after_inst
  end

  defp finalize_deriv_inst(before, after_inst, head, meta) do
    next_pos = advance_pos(head, before.pos, meta.arm_idx)
    omitted = update_omitted(before.omitted, meta)
    %{after_inst | pos: next_pos, omitted: omitted}
  end

  defp apply_deriv_step(inst, head, residual, frames2, meta) do
    next_pos = advance_pos(head, inst.pos, meta.arm_idx)
    omitted = update_omitted(inst.omitted, meta)
    %{inst | proto: residual, frames: frames2, pos: next_pos, omitted: omitted}
  end

  defp update_omitted(omitted, %{omitted_name: name}) when name != nil do
    MapSet.put(omitted, to_string(name))
  end

  defp update_omitted(omitted, %{bound_name: name}) when name != nil do
    MapSet.delete(omitted, to_string(name))
  end

  defp update_omitted(omitted, _meta), do: omitted

  defp advance_pos({:choose, _, _}, pos, arm) when arm in [0, 1], do: pos ++ [arm]
  defp advance_pos({:branch, _, _}, pos, arm) when arm in [0, 1], do: pos ++ [arm]
  defp advance_pos({:isend, _, _, _}, pos, arm) when arm in [0, 1], do: pos ++ [arm]
  defp advance_pos({:irecv, _, _, _}, pos, arm) when arm in [0, 1], do: pos ++ [arm]

  defp advance_pos({tag, name, _, {:case, {:name, name}, _}}, pos, arm)
       when tag in [:dsend, :drecv, :esend, :erecv] and is_integer(arm) do
    pos ++ [:k, arm]
  end

  defp advance_pos(_head, pos, _arm), do: pos ++ [:k]

  defp cover_for({:choose, _, _}, pos, %{arm_idx: arm}) when arm in [0, 1],
    do: %{action: nil, branch: {pos, arm}}

  defp cover_for({:branch, _, _}, pos, %{arm_idx: arm}) when arm in [0, 1],
    do: %{action: nil, branch: {pos, arm}}

  defp cover_for({:isend, _, _, _}, pos, %{arm_idx: arm}) when arm in [0, 1],
    do: %{action: pos, branch: {pos, arm}}

  defp cover_for({:irecv, _, _, _}, pos, %{arm_idx: arm}) when arm in [0, 1],
    do: %{action: pos, branch: {pos, arm}}

  defp cover_for({tag, name, _, {:case, {:name, name}, _}}, pos, %{arm_idx: arm})
       when tag in [:dsend, :drecv, :esend, :erecv] and is_integer(arm) do
    %{action: pos, branch: {pos ++ [:k], arm}}
  end

  defp cover_for(_head, pos, _meta), do: %{action: pos, branch: nil}

  # ------------------------------------------------------------------------
  # Translating NDJSON events into `Muro.Deriv` moves
  # ------------------------------------------------------------------------

  defp event_to_deriv(head, %{action: action} = ev, _decls)
       when action in ["choose", "branch"] do
    dir = if action == "choose", do: :send, else: :recv
    expected_tag = if action == "choose", do: :choose, else: :branch

    if match?({^expected_tag, _, _}, head) do
      case select_choice_bit(ev) do
        {:ok, :b0} ->
          {:move, {:sel, dir, :b0}, %{arm_idx: 0, bound_name: nil, omitted_name: nil}}

        {:ok, :b1} ->
          {:move, {:sel, dir, :b1}, %{arm_idx: 1, bound_name: nil, omitted_name: nil}}

        {:error, reason} ->
          {:bad_event, reason}

        :none ->
          {:move, {:sel, dir, :invalid}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
      end
    else
      {:move, {:sel, dir, :invalid}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
    end
  end

  defp event_to_deriv(head, %{action: action} = ev, decls) when action in ["send", "recv"] do
    dir = if action == "send", do: :send, else: :recv

    if head_dir(head) != dir do
      {:move, {:say, dir, :any, :invalid}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
    else
      decode_head_move(head, dir, ev, decls)
    end
  end

  defp select_choice_bit(ev) do
    cond do
      ev.has_payload and ev.payload not in [0, 1] ->
        {:error, "payload must be 0 or 1"}

      ev.has_payload and ev.label != nil and ev.label != Integer.to_string(ev.payload) ->
        {:error, "label and payload disagree"}

      ev.label == "0" ->
        {:ok, :b0}

      ev.label == "1" ->
        {:ok, :b1}

      ev.label == nil and ev.has_payload and ev.payload === 0 ->
        {:ok, :b0}

      ev.label == nil and ev.has_payload and ev.payload === 1 ->
        {:ok, :b1}

      true ->
        :none
    end
  end

  defp head_dir({:send, _, _}), do: :send
  defp head_dir({:dsend, _, _, _}), do: :send
  defp head_dir({:esend, _, _, _}), do: :send
  defp head_dir({:isend, _, _, _}), do: :send
  defp head_dir({:choose, _, _}), do: :send
  defp head_dir({:recv, _, _}), do: :recv
  defp head_dir({:drecv, _, _, _}), do: :recv
  defp head_dir({:erecv, _, _, _}), do: :recv
  defp head_dir({:irecv, _, _, _}), do: :recv
  defp head_dir({:branch, _, _}), do: :recv
  defp head_dir(_), do: nil

  defp decode_head_move({tag, name, _, _}, dir, ev, _decls) when tag in [:isend, :irecv] do
    case decode_bit_selecting(ev) do
      {:ok, :b0} ->
        {:move, {:say, dir, :any, :b0}, %{arm_idx: 0, bound_name: name, omitted_name: nil}}

      {:ok, :b1} ->
        {:move, {:say, dir, :any, :b1}, %{arm_idx: 1, bound_name: name, omitted_name: nil}}

      {:error, reason} ->
        {:bad_event, reason}

      :none ->
        {:move, {:say, dir, :any, :missing}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
    end
  end

  defp decode_head_move({tag, name, bound, {:case, {:name, name}, arms}}, dir, ev, _decls)
       when tag in [:esend, :erecv] do
    cond do
      ev.has_payload and nat_payload?(ev.payload) ->
        n = ev.payload
        str = Integer.to_string(n)

        case bound do
          {:lit, w} when is_integer(w) and n > w ->
            # Let `Muro.Deriv` refuse the out-of-bound value directly so the
            # bound diagnostic takes precedence over any label mismatch.
            {:move, {:say, dir, :any, {:nat, n}},
             %{arm_idx: nil, bound_name: nil, omitted_name: nil}}

          {:lit, _w} ->
            if ev.label != nil and ev.label != str do
              {:bad_event, "label and payload disagree"}
            else
              arm_idx = find_arm_index(arms, str)

              {:move, {:say, dir, :any, {:nat, n}},
               %{arm_idx: arm_idx, bound_name: nil, omitted_name: nil}}
            end

          _ ->
            {:move, {:say, dir, :any, {:nat, n}},
             %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
        end

      ev.has_payload ->
        {:move, {:say, dir, :any, :invalid}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}

      is_binary(ev.label) ->
        case parse_canonical_nat(ev.label) do
          {:ok, n} ->
            arm_idx = find_arm_index(arms, ev.label)

            {:move, {:say, dir, :any, {:nat, n}},
             %{arm_idx: arm_idx, bound_name: nil, omitted_name: nil}}

          :error ->
            {:move, {:say, dir, :any, :invalid},
             %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
        end

      true ->
        {:move, {:say, dir, :any, :missing}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
    end
  end

  defp decode_head_move({tag, _name, _bound, _cont}, dir, ev, _decls)
       when tag in [:esend, :erecv] do
    cond do
      ev.has_payload and nat_payload?(ev.payload) ->
        {:move, {:say, dir, :any, {:nat, ev.payload}},
         %{arm_idx: nil, bound_name: nil, omitted_name: nil}}

      ev.has_payload ->
        {:move, {:say, dir, :any, :invalid}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}

      true ->
        {:move, {:say, dir, :any, :missing}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
    end
  end

  defp decode_head_move({tag, name, ty, {:case, {:name, name}, arms}}, dir, ev, decls)
       when tag in [:dsend, :drecv] do
    case decode_case_value(ty, ev, decls) do
      {:ok, val, label} ->
        arm_idx = find_arm_index(arms, label)

        {:move, {:say, dir, :any, val}, %{arm_idx: arm_idx, bound_name: name, omitted_name: nil}}

      {:error, reason} ->
        {:bad_event, reason}

      :none ->
        {:move, {:say, dir, :any, :missing}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
    end
  end

  defp decode_head_move({tag, name, :nat, cont}, dir, %{has_payload: false}, _decls)
       when tag in [:dsend, :drecv] do
    {:omitted_dep_nat, dir, tag, name, cont}
  end

  defp decode_head_move({tag, name, ty, _cont}, dir, ev, decls) when tag in [:dsend, :drecv] do
    decode_payload_move(ty, dir, ev, decls, name)
  end

  defp decode_head_move({tag, ty, _cont}, dir, ev, decls) when tag in [:send, :recv] do
    decode_payload_move(ty, dir, ev, decls, nil)
  end

  defp decode_head_move(_head, dir, _ev, _decls) do
    {:move, {:say, dir, :any, :invalid}, %{arm_idx: nil, bound_name: nil, omitted_name: nil}}
  end

  defp decode_payload_move(ty, dir, ev, decls, bound_name) do
    meta = %{arm_idx: nil, bound_name: bound_name, omitted_name: nil}

    if ev.has_payload do
      case json_to_val(ev.payload, ty, ev.label, decls) do
        {:ok, val} -> {:move, {:say, dir, :any, val}, meta}
        {:error, reason} -> {:bad_event, reason}
      end
    else
      case witness_val(ty, decls, MapSet.new()) do
        {:ok, val} -> {:move, {:say, dir, :any, val}, meta}
        :none -> {:move, {:say, dir, :any, :uninhabited}, meta}
      end
    end
  end

  defp decode_bit_selecting(ev) do
    cond do
      ev.has_payload and ev.payload not in [0, 1] ->
        {:error, "payload must be 0 or 1"}

      ev.has_payload and ev.label != nil and ev.label != Integer.to_string(ev.payload) ->
        {:error, "label and payload disagree"}

      ev.has_payload and ev.payload === 0 ->
        {:ok, :b0}

      ev.has_payload and ev.payload === 1 ->
        {:ok, :b1}

      ev.label == "0" ->
        {:ok, :b0}

      ev.label == "1" ->
        {:ok, :b1}

      true ->
        :none
    end
  end

  defp decode_case_value(:bit, ev, _decls) do
    case decode_bit_case(ev) do
      {:ok, :b0} -> {:ok, :b0, "b0"}
      {:ok, :b1} -> {:ok, :b1, "b1"}
      other -> other
    end
  end

  defp decode_case_value({:dat, dname, targs} = ty, ev, decls) do
    cond do
      is_binary(ev.label) ->
        decode_labeled_data(dname, targs, ev.label, ev, decls)

      ev.has_payload ->
        case json_to_val(ev.payload, ty, nil, decls) do
          {:ok, {:con, cname, _} = val} -> {:ok, val, to_string(cname)}
          {:error, reason} -> {:error, reason}
        end

      true ->
        :none
    end
  end

  defp decode_case_value(_ty, _ev, _decls), do: :none

  defp decode_bit_case(ev) do
    lbl_bit =
      case ev.label do
        "b0" -> :b0
        "b1" -> :b1
        nil -> nil
        _ -> :invalid
      end

    pay_bit =
      cond do
        not ev.has_payload -> nil
        ev.payload === 0 -> :b0
        ev.payload === 1 -> :b1
        true -> :invalid
      end

    cond do
      pay_bit == :invalid ->
        {:error, "payload must be 0 or 1"}

      lbl_bit == :invalid ->
        :none

      lbl_bit != nil and pay_bit != nil and lbl_bit != pay_bit ->
        {:error, "label and payload disagree"}

      lbl_bit != nil ->
        {:ok, lbl_bit}

      pay_bit != nil ->
        {:ok, pay_bit}

      true ->
        :none
    end
  end

  defp decode_labeled_data(dname, targs, label, ev, decls) do
    case Map.get(decls, to_string(dname)) do
      %{ctors: ctors} ->
        case Map.fetch(ctors, label) do
          {:ok, field_tmpls} ->
            if ev.has_payload do
              case json_to_val(ev.payload, {:dat, dname, targs}, nil, decls) do
                {:ok, {:con, cname, _} = val} ->
                  if to_string(cname) == label do
                    {:ok, val, label}
                  else
                    {:error, "label and payload disagree"}
                  end

                {:error, reason} ->
                  {:error, reason}
              end
            else
              with {:ok, args} <- witness_ctor_fields(dname, targs, field_tmpls, decls) do
                {:ok, {:con, label, args}, label}
              else
                :none -> :none
              end
            end

          :error ->
            # Unknown constructor name: pass it through so `Muro.Deriv` refuses it.
            {:ok, {:con, label, []}, label}
        end

      _ ->
        {:ok, {:con, label, []}, label}
    end
  end

  defp json_to_val(val, :nat, _label, _decls) do
    if nat_payload?(val), do: {:ok, {:nat, val}}, else: {:error, "payload must be a nat"}
  end

  defp json_to_val(val, {:bnat, _w}, _label, _decls) do
    if nat_payload?(val), do: {:ok, {:nat, val}}, else: {:error, "payload must be a nat"}
  end

  defp json_to_val(val, :bit, label, _decls) do
    cond do
      val in [0, 1] and label in [nil, Integer.to_string(val)] ->
        {:ok, if(val == 0, do: :b0, else: :b1)}

      val in [0, 1] ->
        {:error, "label and payload disagree"}

      true ->
        {:error, "payload must be 0 or 1"}
    end
  end

  defp json_to_val(nil, :unit, _label, _decls), do: {:ok, :tt}
  defp json_to_val(_val, :unit, _label, _decls), do: {:error, "payload must be null"}

  defp json_to_val([a, b], {:pair, ta, tb}, _label, decls) do
    with {:ok, va} <- json_to_val(a, ta, nil, decls),
         {:ok, vb} <- json_to_val(b, tb, nil, decls) do
      {:ok, {:tup, va, vb}}
    end
  end

  defp json_to_val(_val, {:pair, _, _}, _label, _decls),
    do: {:error, "payload must be a 2-element list"}

  defp json_to_val(map, {:rec, fields}, _label, decls) when is_map(map) and is_list(fields) do
    names = Enum.map(fields, fn {n, _} -> to_string(n) end)

    if Enum.sort(Map.keys(map)) != Enum.sort(names) do
      {:error, "record payload fields do not match"}
    else
      fields
      |> Enum.reduce_while({:ok, []}, fn {fname, fty}, {:ok, acc} ->
        case json_to_val(Map.fetch!(map, to_string(fname)), fty, nil, decls) do
          {:ok, v} -> {:cont, {:ok, [{fname, v} | acc]}}
          {:error, _} = err -> {:halt, err}
        end
      end)
      |> case do
        {:ok, rev} -> {:ok, {:rec, Enum.reverse(rev)}}
        {:error, _} = err -> err
      end
    end
  end

  defp json_to_val(_val, {:rec, _}, _label, _decls), do: {:error, "payload must be an object"}

  defp json_to_val(list, {:vec, ety, _e}, _label, decls) when is_list(list) do
    res =
      Enum.reduce_while(list, {:ok, []}, fn item, {:ok, acc} ->
        case json_to_val(item, ety, nil, decls) do
          {:ok, v} ->
            if Deriv.fits?(v, ety, decls) do
              {:cont, {:ok, [v | acc]}}
            else
              {:halt, {:error, "vector element does not inhabit element type"}}
            end

          {:error, _} = err ->
            {:halt, err}
        end
      end)

    case res do
      {:ok, []} ->
        case witness_val(ety, decls, MapSet.new()) do
          {:ok, w} -> {:ok, {:rep, {:nat, 0}, w}}
          :none -> {:ok, {:rep, {:nat, 0}, :uninhabited}}
        end

      {:ok, vals} ->
        {:ok, {:rep, {:nat, length(vals)}, hd(Enum.reverse(vals))}}

      {:error, _} = err ->
        err
    end
  end

  defp json_to_val(_val, {:vec, _, _}, _label, _decls), do: {:error, "payload must be a list"}

  defp json_to_val(cname, {:dat, _dname, _targs}, _label, _decls) when is_binary(cname) do
    {:ok, {:con, cname, []}}
  end

  defp json_to_val([cname | raw_args], {:dat, dname, targs}, _label, decls)
       when is_binary(cname) do
    decode_data_args(dname, targs, cname, raw_args, decls)
  end

  defp json_to_val(%{"ctor" => cname} = map, {:dat, dname, targs}, _label, decls)
       when is_binary(cname) do
    extra = Map.keys(map) -- ["ctor", "args"]

    cond do
      extra != [] ->
        bad_key = hd(Enum.sort(extra))
        bad_key_str = if is_binary(bad_key), do: bad_key, else: inspect(bad_key)
        {:error, "unexpected constructor payload key #{bad_key_str}"}

      Map.has_key?(map, "args") and not is_list(map["args"]) ->
        {:error, "constructor args must be a list"}

      true ->
        decode_data_args(dname, targs, cname, Map.get(map, "args", []), decls)
    end
  end

  defp json_to_val(_val, {:dat, _, _}, _label, _decls),
    do: {:error, "payload does not match data type"}

  defp json_to_val(_val, _ty, _label, _decls), do: {:error, "invalid payload"}

  defp decode_data_args(dname, targs, cname, raw_args, decls) do
    case Map.get(decls, to_string(dname)) do
      %{ctors: ctors} ->
        case Map.fetch(ctors, cname) do
          {:ok, field_tmpls} when length(field_tmpls) == length(raw_args) ->
            Enum.zip(field_tmpls, raw_args)
            |> Enum.reduce_while({:ok, []}, fn {tmpl, raw}, {:ok, acc} ->
              fty = inst_tmpl(tmpl, dname, targs)

              case json_to_val(raw, fty, nil, decls) do
                {:ok, v} -> {:cont, {:ok, [v | acc]}}
                {:error, _} = err -> {:halt, err}
              end
            end)
            |> case do
              {:ok, rev} -> {:ok, {:con, cname, Enum.reverse(rev)}}
              {:error, _} = err -> err
            end

          _ ->
            # Let `Muro.Deriv` refuse unknown constructor or wrong arity.
            {:ok, {:con, cname, List.duplicate(:invalid, length(raw_args))}}
        end

      _ ->
        {:ok, {:con, cname, []}}
    end
  end

  defp witness_val(:nat, _decls, _seen), do: {:ok, {:nat, 0}}

  defp witness_val({:bnat, w}, _decls, _seen) when is_integer(w) and w >= 0,
    do: {:ok, {:nat, 0}}

  defp witness_val(:bit, _decls, _seen), do: {:ok, :b0}
  defp witness_val(:unit, _decls, _seen), do: {:ok, :tt}

  defp witness_val({:pair, a, b}, decls, seen) do
    with {:ok, va} <- witness_val(a, decls, seen),
         {:ok, vb} <- witness_val(b, decls, seen) do
      {:ok, {:tup, va, vb}}
    end
  end

  defp witness_val({:rec, fields}, decls, seen) when is_list(fields) do
    fields
    |> Enum.reduce_while({:ok, []}, fn {fname, fty}, {:ok, acc} ->
      case witness_val(fty, decls, seen) do
        {:ok, v} -> {:cont, {:ok, [{fname, v} | acc]}}
        :none -> {:halt, :none}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, {:rec, Enum.reverse(rev)}}
      :none -> :none
    end
  end

  defp witness_val({:vec, ety, {:lit, n}}, decls, seen) when is_integer(n) and n >= 0 do
    with {:ok, elem} <- witness_val(ety, decls, seen) do
      {:ok, {:rep, {:nat, n}, elem}}
    end
  end

  defp witness_val({:vec, _ety, _e}, _decls, _seen), do: :none

  defp witness_val({:dat, dname, targs}, decls, seen) do
    key = {to_string(dname), targs}

    if MapSet.member?(seen, key) do
      :none
    else
      seen2 = MapSet.put(seen, key)

      case Map.get(decls, to_string(dname)) do
        %{order: order, ctors: ctors} ->
          Enum.find_value(order, :none, fn cname ->
            tmpls = Map.fetch!(ctors, cname)

            case witness_ctor_fields(dname, targs, tmpls, decls, seen2) do
              {:ok, args} -> {:ok, {:con, cname, args}}
              :none -> nil
            end
          end)

        _ ->
          :none
      end
    end
  end

  defp witness_val(_, _decls, _seen), do: :none

  defp witness_ctor_fields(dname, targs, tmpls, decls, seen \\ MapSet.new()) do
    tmpls
    |> Enum.reduce_while({:ok, []}, fn tmpl, {:ok, acc} ->
      fty = inst_tmpl(tmpl, dname, targs)

      case witness_val(fty, decls, seen) do
        {:ok, v} -> {:cont, {:ok, [v | acc]}}
        :none -> {:halt, :none}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      :none -> :none
    end
  end

  defp inst_tmpl({:par, i}, _dname, targs), do: Enum.at(targs, i)

  defp inst_tmpl({:pair, a, b}, dname, targs),
    do: {:pair, inst_tmpl(a, dname, targs), inst_tmpl(b, dname, targs)}

  defp inst_tmpl({:rec, fields}, dname, targs),
    do: {:rec, Enum.map(fields, fn {f, t} -> {f, inst_tmpl(t, dname, targs)} end)}

  defp inst_tmpl({:vec, e, ix}, dname, targs), do: {:vec, inst_tmpl(e, dname, targs), ix}

  defp inst_tmpl({:self, args}, dname, targs),
    do: {:dat, dname, Enum.map(args, &inst_tmpl(&1, dname, targs))}

  defp inst_tmpl({:dat, other, args}, dname, targs),
    do: {:dat, other, Enum.map(args, &inst_tmpl(&1, dname, targs))}

  defp inst_tmpl(ty, _dname, _targs), do: ty

  defp find_arm_index(arms, label) do
    Enum.find_index(arms, fn {arm_label, _} -> to_string(arm_label) == label end)
  end

  defp nat_payload?(n), do: is_integer(n) and n >= 0

  defp parse_canonical_nat(str) when is_binary(str) do
    case Integer.parse(str) do
      {n, ""} when n >= 0 ->
        if Integer.to_string(n) == str, do: {:ok, n}, else: :error

      _ ->
        :error
    end
  end

  defp parse_canonical_nat(_), do: :error

  # ------------------------------------------------------------------------
  # Refusal diagnostics (only reached after `Muro.Deriv` returns `:none`)
  # ------------------------------------------------------------------------

  defp diagnose_deriv_refusal(head, ev, inst, state) do
    dir = action_dir(ev.action)

    cond do
      head_dir(head) != dir ->
        nil

      ev.action in ["choose", "branch"] ->
        nil

      true ->
        diagnose_payload_head(head, ev, inst, state.decls)
    end
  end

  defp action_dir("send"), do: :send
  defp action_dir("choose"), do: :send
  defp action_dir("recv"), do: :recv
  defp action_dir("branch"), do: :recv
  defp action_dir(_), do: nil

  defp diagnose_payload_head({tag, name, bound, cont}, ev, inst, _decls)
       when tag in [:esend, :erecv] do
    case bound do
      {:var, missing} ->
        cond do
          ev.has_payload and not nat_payload?(ev.payload) ->
            "payload must be a nat"

          MapSet.member?(inst.omitted, to_string(missing)) ->
            "payload for #{missing} required by evidence bound"

          true ->
            "the bound of #{name} is not a number"
        end

      {:lit, w} when is_integer(w) and w >= 0 ->
        cond do
          ev.has_payload and not nat_payload?(ev.payload) ->
            "payload must be a nat"

          ev.has_payload and ev.payload > w ->
            "payload #{ev.payload} is above the bound #{w}"

          not ev.has_payload ->
            case cont do
              {:case, {:name, ^name}, _} ->
                case parse_canonical_nat(ev.label) do
                  {:ok, n} when n > w -> "payload #{n} is above the bound #{w}"
                  _ -> nil
                end

              _ ->
                "payload required"
            end

          true ->
            nil
        end

      _ ->
        "the bound of #{name} is not a number"
    end
  end

  defp diagnose_payload_head({tag, {:vec, _ety, e} = ty, _}, ev, inst, decls)
       when tag in [:send, :recv] do
    diagnose_vec(e, ev, inst) || diagnose_nested_vec(ty, ev, inst, decls)
  end

  defp diagnose_payload_head({tag, _name, {:vec, _ety, e} = ty, _}, ev, inst, decls)
       when tag in [:dsend, :drecv] do
    diagnose_vec(e, ev, inst) || diagnose_nested_vec(ty, ev, inst, decls)
  end

  defp diagnose_payload_head({tag, ty, _}, ev, inst, decls) when tag in [:send, :recv] do
    diagnose_nested_vec(ty, ev, inst, decls)
  end

  defp diagnose_payload_head({tag, _name, ty, _}, ev, inst, decls) when tag in [:dsend, :drecv] do
    diagnose_nested_vec(ty, ev, inst, decls)
  end

  defp diagnose_payload_head(_head, _ev, _inst, _decls), do: nil

  defp diagnose_vec({:lit, n}, %{has_payload: true, payload: list}, _inst) when is_list(list) do
    if length(list) != n do
      "vector length #{length(list)} does not match expected length #{n}"
    else
      nil
    end
  end

  defp diagnose_vec({:var, missing}, %{has_payload: true, payload: list}, inst)
       when is_list(list) do
    diagnose_open_vec_var(missing, inst)
  end

  defp diagnose_vec({:var, missing}, %{has_payload: false}, inst) do
    diagnose_open_vec_var(missing, inst)
  end

  defp diagnose_vec(_e, _ev, _inst), do: nil

  defp diagnose_open_vec_var(missing, inst) do
    if MapSet.member?(inst.omitted, to_string(missing)) do
      "payload for #{missing} required by vector length"
    else
      "vector length #{missing} is not known"
    end
  end

  defp diagnose_nested_vec(ty, ev, inst, decls) do
    case open_vec_var_in_ty(ty, ev, decls, MapSet.new()) do
      {:ok, missing} -> diagnose_open_vec_var(missing, inst)
      :none -> nil
    end
  end

  defp open_vec_var_in_ty({:vec, _ety, {:var, missing}}, _ev, _decls, _seen),
    do: {:ok, missing}

  defp open_vec_var_in_ty({:vec, ety, _e}, _ev, decls, seen),
    do: open_vec_var_in_ty(ety, nil, decls, seen)

  defp open_vec_var_in_ty({:pair, a, b}, ev, decls, seen) do
    {ea, eb} =
      case ev do
        %{has_payload: true, payload: [pa, pb]} ->
          {%{has_payload: true, payload: pa, label: nil},
           %{has_payload: true, payload: pb, label: nil}}

        _ ->
          {nil, nil}
      end

    case open_vec_var_in_ty(a, ea, decls, seen) do
      {:ok, _} = found -> found
      :none -> open_vec_var_in_ty(b, eb, decls, seen)
    end
  end

  defp open_vec_var_in_ty({:rec, fields}, ev, decls, seen) when is_list(fields) do
    Enum.find_value(fields, :none, fn {fname, fty} ->
      sub_ev =
        case ev do
          %{has_payload: true, payload: map} when is_map(map) ->
            case Map.fetch(map, to_string(fname)) do
              {:ok, fv} -> %{has_payload: true, payload: fv, label: nil}
              :error -> nil
            end

          _ ->
            nil
        end

      case open_vec_var_in_ty(fty, sub_ev, decls, seen) do
        {:ok, _} = found -> found
        :none -> nil
      end
    end)
  end

  defp open_vec_var_in_ty({:dat, dname, targs}, ev, decls, seen) do
    key = {to_string(dname), targs}

    if MapSet.member?(seen, key) do
      :none
    else
      seen2 = MapSet.put(seen, key)

      case Map.get(decls, to_string(dname)) do
        %{order: order, ctors: ctors} ->
          case chosen_ctor(ev) do
            {:ctor, cname, :any} ->
              case Map.fetch(ctors, cname) do
                {:ok, tmpls} ->
                  open_vec_var_in_tmpls(dname, targs, tmpls, nil, decls, seen2)

                :error ->
                  :none
              end

            {:ctor, cname, raw_args} when is_list(raw_args) ->
              case Map.fetch(ctors, cname) do
                {:ok, tmpls} when length(raw_args) == length(tmpls) ->
                  open_vec_var_in_tmpls(dname, targs, tmpls, raw_args, decls, seen2)

                _ ->
                  :none
              end

            :none when order != [] ->
              vars =
                Enum.map(order, fn cname ->
                  open_vec_var_in_tmpls(dname, targs, Map.fetch!(ctors, cname), nil, decls, seen2)
                end)

              if Enum.all?(vars, &match?({:ok, _}, &1)), do: hd(vars), else: :none

            :none ->
              :none
          end

        _ ->
          :none
      end
    end
  end

  defp open_vec_var_in_ty(_ty, _ev, _decls, _seen), do: :none

  defp open_vec_var_in_tmpls(dname, targs, tmpls, nil, decls, seen) do
    Enum.find_value(tmpls, :none, fn tmpl ->
      fty = inst_tmpl(tmpl, dname, targs)

      case open_vec_var_in_ty(fty, nil, decls, seen) do
        {:ok, _} = found -> found
        :none -> nil
      end
    end)
  end

  defp open_vec_var_in_tmpls(dname, targs, tmpls, raw_args, decls, seen) when is_list(raw_args) do
    Enum.zip(tmpls, raw_args)
    |> Enum.find_value(:none, fn {tmpl, raw} ->
      fty = inst_tmpl(tmpl, dname, targs)
      sub_ev = %{has_payload: true, payload: raw, label: nil}

      case open_vec_var_in_ty(fty, sub_ev, decls, seen) do
        {:ok, _} = found -> found
        :none -> nil
      end
    end)
  end

  defp chosen_ctor(%{has_payload: true, payload: cname}) when is_binary(cname),
    do: {:ctor, cname, []}

  defp chosen_ctor(%{has_payload: true, payload: [cname | raw_args]}) when is_binary(cname),
    do: {:ctor, cname, raw_args}

  defp chosen_ctor(%{has_payload: true, payload: %{"ctor" => cname} = map})
       when is_binary(cname) do
    args = Map.get(map, "args", [])
    if is_list(args), do: {:ctor, cname, args}, else: :none
  end

  defp chosen_ctor(%{has_payload: false, label: label}) when is_binary(label),
    do: {:ctor, label, :any}

  defp chosen_ctor(_), do: :none

  # ------------------------------------------------------------------------
  # Exposure through `Muro.Deriv`
  # ------------------------------------------------------------------------

  defp expose_inst(_state, %{stopped: true} = inst), do: {:ok, :stopped, inst}

  defp expose_inst(_state, %{engine: :finite, proto: proto} = inst), do: {:ok, proto, inst}

  defp expose_inst(_state, %{engine: :rec_table, table: table, idx: idx} = inst) do
    case Deriv.lookup_slot(table, idx) do
      {:ok, slot} -> {:ok, slot_to_head(slot), inst}
      :none -> {:error, "invalid protocol state"}
    end
  end

  defp expose_inst(state, %{engine: :ext} = inst) do
    opener = fn target, args -> open_jump(state.book, target, args) end

    case Deriv.expose_ext(inst.proto, inst.frames, %{}, [], opener, 10_000) do
      {:error, msg} ->
        {:error, msg}

      {:ok, head, frames1} ->
        {pos1, pos_frames1, scope1} =
          sync_ext_meta(inst.proto, inst.pos, inst.pos_frames, inst.scope, state.book)

        inst1 = %{
          inst
          | proto: head,
            frames: frames1,
            pos: pos1,
            pos_frames: pos_frames1,
            scope: scope1
        }

        {:ok, head, inst1}
    end
  end

  defp expose_inst(_state, %{engine: :choreography, proto: proto} = inst) do
    {:ok, proto, inst}
  end

  # Follow only the leading `rec` / `svar` / `sjump` chain that
  # `Muro.Deriv.expose_ext/6` just accepted so static coverage positions
  # and generation loop scopes stay in lockstep with lexical mu-frame restoration.
  defp sync_ext_meta({:rec, _, _} = proto, pos, pos_frames, scope, book) do
    {names, inner} = collect_recs(proto, [])

    case inner do
      :end ->
        {pos, pos_frames, scope}

      {:svar, _} ->
        sync_ext_meta(inner, pos, pos_frames, scope, book)

      {:sjump, target, args} ->
        sync_ext_jump(target, args, book)

      {:sess, target, args} ->
        sync_ext_jump(target, args, book)

      _head ->
        {pos, [{names, pos} | pos_frames], scope}
    end
  end

  defp sync_ext_meta({:svar, name}, pos, pos_frames, scope, _book) do
    case restore_pos_frame(name, pos_frames) do
      {:ok, restored, saved_pos} -> {saved_pos, restored, scope}
      :none -> {pos, pos_frames, scope}
    end
  end

  defp sync_ext_meta({:sjump, target, args}, _pos, _pos_frames, _scope, book) do
    sync_ext_jump(target, args, book)
  end

  defp sync_ext_meta({:sess, target, args}, _pos, _pos_frames, _scope, book) do
    sync_ext_jump(target, args, book)
  end

  defp sync_ext_meta(_head, pos, pos_frames, scope, _book), do: {pos, pos_frames, scope}

  defp sync_ext_jump(target, args, book) do
    case open_jump(book, target, args) do
      {:ok, proto} -> sync_ext_meta(proto, [], [], target, book)
      {:error, _} -> {[], [], target}
    end
  end

  defp collect_recs({:rec, name, body}, names), do: collect_recs(body, [name | names])
  defp collect_recs(other, names), do: {names, other}

  defp restore_pos_frame(_name, []), do: :none

  defp restore_pos_frame(name, [{names, saved_pos} = frame | rest]) do
    if Enum.any?(names, &(to_string(&1) == to_string(name))) do
      {:ok, [frame | rest], saved_pos}
    else
      restore_pos_frame(name, rest)
    end
  end

  defp open_jump(book, {:dual, target}, args) do
    with {:ok, proto} <- open_jump(book, target, args) do
      {:ok, Session.dual(proto)}
    end
  end

  defp open_jump(book, target, args) do
    case Session.open_applied(book, to_string(target), args) do
      {:ok, %{proto: proto}} -> {:ok, proto}
      {:error, _} = err -> err
    end
  end

  defp slot_to_head(:s_end), do: :end
  defp slot_to_head({:s_send, ty, _}), do: {:send, ty, :end}
  defp slot_to_head({:s_recv, ty, _}), do: {:recv, ty, :end}
  defp slot_to_head({:s_choose, _, _}), do: {:choose, :end, :end}
  defp slot_to_head({:s_branch, _, _}), do: {:branch, :end, :end}
  defp slot_to_head(:s_inert), do: :end

  # ------------------------------------------------------------------------
  # Choreography stepping (`Muro.Choreo.advance/2`, explicit outside `Muro.Deriv`)
  # ------------------------------------------------------------------------

  defp choreo_step(state, inst, ev) do
    cond do
      inst.proto == :end ->
        {:error, nil, ["end"], "end"}

      ev.kind == :choose ->
        if ev.role in state.roles do
          advance_choice(inst, ev)
        else
          {:error, "unknown role #{ev.role}", choreo_expected(inst.proto),
           format_choreo(inst.proto)}
        end

      true ->
        case Enum.find([ev.from, ev.to], &(&1 not in state.roles)) do
          nil ->
            advance_msg(inst, ev)

          name ->
            {:error, "unknown role #{name}", choreo_expected(inst.proto),
             format_choreo(inst.proto)}
        end
    end
  end

  defp advance_choice(inst, ev) do
    case inst.proto do
      {:choice, role, branches} ->
        case Enum.find_index(branches, fn {label, _} -> label == ev.label and role == ev.role end) do
          nil ->
            {:error, nil, choreo_expected(inst.proto), format_choreo(inst.proto)}

          i ->
            case Choreo.advance(inst.proto, {:pick, ev.role, ev.label}) do
              {:ok, next} ->
                {:ok, %{inst | proto: next, pos: inst.pos ++ [i]},
                 %{action: nil, branch: {inst.pos, i}}, :choreography}

              :no ->
                {:error, nil, choreo_expected(inst.proto), format_choreo(inst.proto)}
            end
        end

      _ ->
        {:error, nil, choreo_expected(inst.proto), format_choreo(inst.proto)}
    end
  end

  defp advance_msg(inst, ev) do
    ty =
      case inst.proto do
        {:comm, a, b, label, ty, _}
        when a == ev.from and b == ev.to and label == ev.action ->
          ty

        _ ->
          :unit
      end

    case Choreo.advance(inst.proto, {:msg, ev.from, ev.to, ev.action, ty}) do
      {:ok, next} ->
        {:ok, %{inst | proto: next, pos: inst.pos ++ [:k]}, %{action: inst.pos, branch: nil},
         :choreography}

      :no ->
        {:error, nil, choreo_expected(inst.proto), format_choreo(inst.proto)}
    end
  end

  # ------------------------------------------------------------------------
  # Expected transitions and remaining protocol formatting
  # ------------------------------------------------------------------------

  defp step_info(state, id, line, inst, engine_tag) do
    case expose_inst(state, inst) do
      {:ok, head, inst_exp} ->
        %{
          id: id,
          line: line,
          engine: engine_tag,
          remaining: format_remaining(head, inst_exp),
          residual: residual_of(head, inst_exp),
          expected: expected_from_head(head, inst_exp, state),
          done: head == :end and not inst_exp.stopped,
          stopped: inst_exp.stopped
        }

      {:error, _msg} ->
        # A jump whose argument was omitted stays resting until the next step.
        %{
          id: id,
          line: line,
          engine: engine_tag,
          remaining: format_session_proto(inst.proto),
          residual: inst.proto,
          expected: [],
          done: false,
          stopped: inst.stopped
        }
    end
  end

  defp inspect_expected_and_remaining(state, inst) do
    case expose_inst(state, inst) do
      {:ok, head, inst_exp} ->
        {expected_from_head(head, inst_exp, state), format_remaining(head, inst_exp)}

      {:error, _} ->
        {["end"], "end"}
    end
  end

  defp expected_of(state, inst) do
    case expose_inst(state, inst) do
      {:ok, head, inst_exp} -> expected_from_head(head, inst_exp, state)
      {:error, _} -> ["end"]
    end
  end

  defp expected_from_head(_head, %{stopped: true}, _state), do: ["end"]
  defp expected_from_head(head, %{engine: :choreography}, _state), do: choreo_expected(head)

  defp expected_from_head(:end, _inst, _state), do: ["end"]

  defp expected_from_head(head, _inst, state) do
    lines = session_expected_lines(head)

    lines =
      if state.mult == :affine do
        lines ++ ["stop"]
      else
        lines
      end

    if lines == [], do: ["end"], else: lines
  end

  defp session_expected_lines({:send, ty, _}), do: [Session.step_proto({:send, ty, :end})]
  defp session_expected_lines({:recv, ty, _}), do: [Session.step_proto({:recv, ty, :end})]

  defp session_expected_lines({tag, name, ty, {:case, {:name, name}, arms}})
       when tag in [:dsend, :drecv] do
    base = Session.step_proto({tag, name, ty, :end})
    Enum.map(arms, fn {label, _} -> "#{base} #{label}" end)
  end

  defp session_expected_lines({tag, name, bound, {:case, {:name, name}, arms}})
       when tag in [:esend, :erecv] do
    base = Session.step_proto({tag, name, bound, :end})
    Enum.map(arms, fn {label, _} -> "#{base} #{label}" end)
  end

  defp session_expected_lines({tag, name, ty, _}) when tag in [:dsend, :drecv] do
    [Session.step_proto({tag, name, ty, :end})]
  end

  defp session_expected_lines({tag, name, bound, _}) when tag in [:esend, :erecv] do
    [Session.step_proto({tag, name, bound, :end})]
  end

  defp session_expected_lines({tag, _, _, _} = head) when tag in [:isend, :irecv] do
    base = Session.step_proto(head)
    ["#{base} 0", "#{base} 1"]
  end

  defp session_expected_lines({:choose, _, _}), do: ["choose 0", "choose 1"]
  defp session_expected_lines({:branch, _, _}), do: ["branch 0", "branch 1"]
  defp session_expected_lines(_), do: []

  defp choreo_expected(:end), do: ["end"]
  defp choreo_expected({:comm, a, b, label, ty, _}), do: [Choreo.show_message(a, b, label, ty)]

  defp choreo_expected({:choice, role, branches}) do
    Enum.map(branches, fn {label, _} -> "#{role} chooses #{label}" end)
  end

  defp choreo_expected(_), do: ["end"]

  defp residual_of(_head, %{stopped: true}), do: :stopped

  defp residual_of(_head, %{engine: :rec_table, table: table, idx: idx}),
    do: {:slot, idx, Enum.at(table, idx)}

  defp residual_of(head, _inst), do: head

  defp format_remaining(_head, %{stopped: true}), do: "stopped"
  defp format_remaining(:end, %{stopped: false}), do: "end"

  defp format_remaining(_head, %{engine: :rec_table, idx: idx, slot_meta: slot_meta}) do
    slot_meta |> Map.fetch!(idx) |> Map.fetch!(:proto) |> format_session_proto()
  end

  defp format_remaining(head, %{engine: :choreography}), do: format_choreo(head)
  defp format_remaining(head, _inst), do: format_session_proto(head)

  defp format_session_proto(:end), do: "end"
  defp format_session_proto(:stopped), do: "stopped"
  defp format_session_proto({:send, ty, s}), do: "send #{show_pay_atom(ty)} #{paren_proto(s)}"
  defp format_session_proto({:recv, ty, s}), do: "recv #{show_pay_atom(ty)} #{paren_proto(s)}"

  defp format_session_proto({:dsend, name, ty, s}) do
    "send (#{name} : #{show_pay(ty)}) #{paren_proto(s)}"
  end

  defp format_session_proto({:drecv, name, ty, s}) do
    "recv (#{name} : #{show_pay(ty)}) #{paren_proto(s)}"
  end

  defp format_session_proto({:esend, name, e, s}) do
    "send (#{name} : Nat) {#{name} ≤ #{show_ix(e)}} #{paren_proto(s)}"
  end

  defp format_session_proto({:erecv, name, e, s}) do
    "recv (#{name} : Nat) {#{name} ≤ #{show_ix(e)}} #{paren_proto(s)}"
  end

  defp format_session_proto({:isend, name, s, t}) do
    "send (#{name} : Bit) on #{paren_proto(s)} #{paren_proto(t)}"
  end

  defp format_session_proto({:irecv, name, s, t}) do
    "recv (#{name} : Bit) on #{paren_proto(s)} #{paren_proto(t)}"
  end

  defp format_session_proto({:choose, s, t}), do: "choose #{paren_proto(s)} #{paren_proto(t)}"
  defp format_session_proto({:branch, s, t}), do: "branch #{paren_proto(s)} #{paren_proto(t)}"
  defp format_session_proto({:rec, name, body}), do: "rec #{name}. #{format_session_proto(body)}"
  defp format_session_proto({:svar, name}), do: "#{name}"

  defp format_session_proto({:sjump, target, args}) do
    head =
      case target do
        {:dual, n} -> "dual #{n}"
        n -> "#{n}"
      end

    case args do
      [] -> head
      _ -> "#{head} #{Enum.map_join(args, " ", &show_ix/1)}"
    end
  end

  defp format_session_proto({:sess, name, args}) do
    case args do
      [] -> "#{name}"
      _ -> "#{name} #{Enum.map_join(args, " ", &show_ix/1)}"
    end
  end

  defp format_session_proto({:case, {:name, n}, arms}) do
    body = Enum.map_join(arms, " ", fn {c, s} -> "| #{c} => #{format_session_proto(s)}" end)
    "case #{n} #{body}"
  end

  defp format_session_proto({:case, scrut, arms}) do
    body = Enum.map_join(arms, " ", fn {c, s} -> "| #{c} => #{format_session_proto(s)}" end)
    "case #{inspect(scrut)} #{body}"
  end

  defp format_session_proto(other), do: Session.step_proto(other)

  defp paren_proto(:end), do: "end"
  defp paren_proto({:svar, _} = s), do: format_session_proto(s)
  defp paren_proto({:sjump, _, []} = s), do: format_session_proto(s)
  defp paren_proto({:sess, _, []} = s), do: format_session_proto(s)
  defp paren_proto(s), do: "(#{format_session_proto(s)})"

  defp show_pay(:nat), do: "Nat"
  defp show_pay({:bnat, _}), do: "Nat"
  defp show_pay(:bit), do: "Bit"
  defp show_pay(:unit), do: "Unit"
  defp show_pay({:pair, a, b}), do: "#{show_pay_atom(a)} * #{show_pay_atom(b)}"
  defp show_pay({:rec, []}), do: "{}"

  defp show_pay({:rec, fields}) do
    inner = Enum.map_join(fields, ", ", fn {name, ty} -> "#{name} : #{show_pay(ty)}" end)
    "{#{inner}}"
  end

  defp show_pay({:vec, elem, e}), do: "Vec #{show_pay_atom(elem)} #{show_ix(e)}"
  defp show_pay({:dat, name, []}), do: "#{name}"

  defp show_pay({:dat, name, args}) do
    "#{name} #{Enum.map_join(args, " ", &show_pay_atom/1)}"
  end

  defp show_pay(other), do: inspect(other)

  defp show_pay_atom({:pair, _, _} = ty), do: "(#{show_pay(ty)})"
  defp show_pay_atom({:vec, _, _} = ty), do: "(#{show_pay(ty)})"
  defp show_pay_atom({:dat, _, [_ | _]} = ty), do: "(#{show_pay(ty)})"
  defp show_pay_atom(ty), do: show_pay(ty)

  defp show_ix({:lit, n}), do: "#{n}"
  defp show_ix({:var, name}), do: "#{name}"
  defp show_ix({:suc, e}), do: "(suc #{show_ix(e)})"

  defp show_ix({:call, f, args}) when is_list(args) do
    case args do
      [] -> "#{f}"
      _ -> "(#{f} #{Enum.map_join(args, " ", &show_ix/1)})"
    end
  end

  defp show_ix(other), do: inspect(other)

  defp format_choreo(:end), do: "end"

  defp format_choreo({:comm, a, b, label, ty, :end}) do
    Choreo.show_message(a, b, label, ty)
  end

  defp format_choreo({:comm, a, b, label, ty, cont}) do
    Choreo.show_message(a, b, label, ty) <> "; " <> format_choreo(cont)
  end

  defp format_choreo({:choice, role, branches}) do
    labels = Enum.map_join(branches, " | ", fn {label, _} -> label end)
    "#{role} chooses #{labels}"
  end

  defp format_choreo(other), do: inspect(other)

  # ------------------------------------------------------------------------
  # State serialization and validated restore (`muro.trace.state/v1`)
  # ------------------------------------------------------------------------

  defp serialize_instance(state, id, inst) do
    {remaining_str, expected_list, done?} =
      case expose_inst(state, inst) do
        {:ok, head, inst_exp} ->
          {format_remaining(head, inst_exp), expected_from_head(head, inst_exp, state),
           head == :end and not inst_exp.stopped}

        {:error, _} ->
          {format_session_proto(inst.proto), [], false}
      end

    %{
      "id" => id,
      "events" =>
        Enum.map(inst.hist, fn {line, obj} ->
          %{"line" => line, "event" => obj}
        end),
      "remaining" => remaining_str,
      "expected" => expected_list,
      "done" => done?,
      "stopped" => inst.stopped
    }
  end

  defp validate_top_keys(map) do
    keys = map |> Map.keys() |> Enum.sort()

    cond do
      not Enum.all?(keys, &is_binary/1) ->
        {:error, "invalid state: keys must be strings"}

      keys != @top_state_keys ->
        missing = @top_state_keys -- keys
        extra = keys -- @top_state_keys

        cond do
          missing != [] -> {:error, "invalid state: missing #{Enum.join(missing, ", ")}"}
          extra != [] -> {:error, "invalid state: unexpected #{Enum.join(extra, ", ")}"}
        end

      true ->
        :ok
    end
  end

  defp validate_header(base, saved) do
    cond do
      saved["schema"] != @state_schema ->
        {:error, "invalid state: unsupported schema #{inspect(saved["schema"])}"}

      not is_binary(saved["protocol"]) ->
        {:error, "invalid state: protocol must be a string"}

      saved["protocol"] != base.name ->
        {:error, "state protocol mismatch: expected #{base.name}, got #{saved["protocol"]}"}

      not is_binary(saved["kind"]) ->
        {:error, "invalid state: kind must be a string"}

      saved["kind"] != kind_name(base.kind) ->
        {:error, "state kind mismatch: expected #{kind_name(base.kind)}, got #{saved["kind"]}"}

      not is_binary(saved["protocol_sha256"]) ->
        {:error, "invalid state: protocol_sha256 must be a string"}

      saved["protocol_sha256"] != base.fingerprint ->
        {:error, "state is for a different protocol definition (fingerprint mismatch)"}

      true ->
        :ok
    end
  end

  defp validate_non_neg_int(n, _field) when is_integer(n) and n >= 0, do: {:ok, n}

  defp validate_non_neg_int(_v, field),
    do: {:error, "invalid state: #{field} must be a non-negative integer"}

  defp validate_list(list, _field) when is_list(list), do: {:ok, list}
  defp validate_list(_v, field), do: {:error, "invalid state: #{field} must be a list"}

  defp replay_saved_instances(base, raw_instances, top_line) do
    Enum.reduce_while(raw_instances, {:ok, base, MapSet.new(), MapSet.new()}, fn entry,
                                                                                 {:ok, st,
                                                                                  seen_ids,
                                                                                  seen_lines} ->
      case validate_and_replay_instance(st, entry, top_line, seen_ids, seen_lines) do
        {:ok, st2, seen_ids2, seen_lines2} -> {:cont, {:ok, st2, seen_ids2, seen_lines2}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, st, _seen_ids, _seen_lines} -> {:ok, st}
      {:error, _} = err -> err
    end
  end

  defp validate_and_replay_instance(_st, entry, _top_line, _seen_ids, _seen_lines)
       when not is_map(entry) do
    {:error, "invalid state: instance entry must be an object"}
  end

  defp validate_and_replay_instance(st, entry, top_line, seen_ids, seen_lines) do
    keys = entry |> Map.keys() |> Enum.sort()

    cond do
      keys != @inst_state_keys ->
        {:error, "invalid state: malformed instance entry"}

      not is_binary(entry["id"]) ->
        {:error, "invalid state: instance id must be a string"}

      MapSet.member?(seen_ids, entry["id"]) ->
        {:error, "invalid state: duplicate instance id #{inspect(entry["id"])}"}

      not is_list(entry["events"]) or entry["events"] == [] ->
        {:error, "invalid state: instance #{inspect(entry["id"])} must have at least one event"}

      not is_binary(entry["remaining"]) ->
        {:error, "invalid state: instance #{inspect(entry["id"])} remaining must be a string"}

      not is_list(entry["expected"]) or not Enum.all?(entry["expected"], &is_binary/1) ->
        {:error,
         "invalid state: instance #{inspect(entry["id"])} expected must be a list of strings"}

      not is_boolean(entry["done"]) ->
        {:error, "invalid state: instance #{inspect(entry["id"])} done must be a boolean"}

      not is_boolean(entry["stopped"]) ->
        {:error, "invalid state: instance #{inspect(entry["id"])} stopped must be a boolean"}

      true ->
        inst_id = entry["id"]

        with {:ok, st2, seen_lines2} <-
               replay_instance_events(st, inst_id, entry["events"], top_line, seen_lines),
             :ok <- verify_instance_snapshot(st2, inst_id, entry) do
          {:ok, st2, MapSet.put(seen_ids, inst_id), seen_lines2}
        end
    end
  end

  defp replay_instance_events(st, inst_id, events, top_line, seen_lines) do
    Enum.reduce_while(events, {:ok, st, 0, seen_lines}, fn item,
                                                           {:ok, cur_st, prev_line, lines_set} ->
      cond do
        not is_map(item) or Enum.sort(Map.keys(item)) != @event_entry_keys ->
          {:halt,
           {:error, "invalid state: malformed event entry for instance #{inspect(inst_id)}"}}

        not is_integer(item["line"]) or item["line"] < 1 or item["line"] > top_line ->
          {:halt,
           {:error, "invalid state: event line out of range for instance #{inspect(inst_id)}"}}

        item["line"] <= prev_line ->
          {:halt,
           {:error, "invalid state: event lines must increase for instance #{inspect(inst_id)}"}}

        MapSet.member?(lines_set, item["line"]) ->
          {:halt, {:error, "invalid state: duplicate event line #{item["line"]}"}}

        not is_map(item["event"]) ->
          {:halt, {:error, "invalid state: event payload must be an object"}}

        true ->
          case id_of(item["event"]) do
            {:ok, ^inst_id} ->
              case step(cur_st, item["event"], line: item["line"]) do
                {:ok, next_st, _info} ->
                  {:cont, {:ok, next_st, item["line"], MapSet.put(lines_set, item["line"])}}

                {:error, refusal} ->
                  why = refusal.reason || "refused"

                  {:halt,
                   {:error,
                    "invalid state: instance #{inspect(inst_id)} event at line #{item["line"]} is not legal (#{why})"}}
              end

            {:ok, other} ->
              {:halt,
               {:error,
                "invalid state: event at line #{item["line"]} belongs to instance #{inspect(other)}, not #{inspect(inst_id)}"}}

            {:error, msg} ->
              {:halt, {:error, "invalid state: line #{item["line"]}: #{msg}"}}
          end
      end
    end)
    |> case do
      {:ok, next_st, _last_line, lines_set} -> {:ok, next_st, lines_set}
      {:error, _} = err -> err
    end
  end

  defp verify_instance_snapshot(state, inst_id, saved_entry) do
    inst = Map.fetch!(state.instances, inst_id)
    replayed = serialize_instance(state, inst_id, inst)

    if replayed["remaining"] == saved_entry["remaining"] and
         replayed["expected"] == saved_entry["expected"] and
         replayed["done"] == saved_entry["done"] and
         replayed["stopped"] == saved_entry["stopped"] do
      :ok
    else
      {:error,
       "invalid state: instance #{inspect(inst_id)} snapshot disagrees with replayed protocol state"}
    end
  end

  # ------------------------------------------------------------------------
  # Reports (text, stderr, and JSON)
  # ------------------------------------------------------------------------

  defp build_report(state, instances, violation, had_error, opts) do
    finished = Enum.count(instances, fn {_id, inst} -> at_end?(state, inst) end)
    total = length(instances)
    act_hit = Enum.count(state.catalog.actions, &MapSet.member?(state.actions, &1.id))
    br_hit = Enum.count(state.catalog.branches, &MapSet.member?(state.branches, &1.id))

    stats = %{
      events: state.events,
      instances: total,
      actions: {act_hit, length(state.catalog.actions)},
      branches: {br_hit, length(state.catalog.branches)},
      finished: {finished, total}
    }

    missing_actions =
      if violation == nil and opts[:require_all_actions] do
        for item <- state.catalog.actions,
            not MapSet.member?(state.actions, item.id),
            do: item.text
      else
        []
      end

    missing_branches =
      if violation == nil and opts[:require_all_branches] do
        for item <- state.catalog.branches,
            not MapSet.member?(state.branches, item.id),
            do: item.text
      else
        []
      end

    incomplete =
      if violation == nil and opts[:complete] do
        for {id, inst} <- instances, not at_end?(state, inst) do
          %{id: id, expected: expected_of(state, inst), prefix: inst.hist}
        end
      else
        []
      end

    ok =
      not had_error and violation == nil and incomplete == [] and missing_actions == [] and
        missing_branches == []

    body = %{
      text: stats_text(state, stats),
      stderr: stderr_text(violation, incomplete, missing_actions, missing_branches),
      json:
        json_text(
          state,
          stats,
          ok,
          violation,
          incomplete,
          missing_actions,
          missing_branches,
          opts
        )
    }

    if ok, do: {:ok, body}, else: {:error, body}
  end

  defp at_end?(_state, %{stopped: true}), do: false

  defp at_end?(state, inst) do
    case expose_inst(state, inst) do
      {:ok, :end, %{stopped: false}} -> true
      _ -> false
    end
  end

  defp stats_text(state, stats) do
    {a, at} = stats.actions
    {b, bt} = stats.branches
    {f, ft} = stats.finished

    """
    protocol: #{state.name} (#{kind_name(state.kind)})
    events: #{stats.events}
    instances: #{stats.instances}
    actions: #{a}/#{at}
    branches: #{b}/#{bt}
    finished: #{f}/#{ft}
    """
  end

  defp stderr_text(nil, [], [], []), do: ""

  defp stderr_text(violation, incomplete, actions, branches) do
    parts =
      [violation_text(violation), incomplete_text(incomplete), coverage_text(actions, branches)]
      |> Enum.reject(&(&1 == ""))

    Enum.join(parts, "\n")
  end

  defp violation_text(nil), do: ""

  defp violation_text(v) do
    head =
      cond do
        is_binary(v.reason) -> "line #{v.line}: #{v.reason}"
        true -> "line #{v.line}: observed #{encode(v.observed)}"
      end

    head <>
      "\nobserved: #{encode(v.observed)}\nexpected:\n" <>
      indent_lines(v.expected) <> "\nprefix:\n" <> prefix_lines(v.prefix)
  end

  defp incomplete_text([]), do: ""

  defp incomplete_text(rows) do
    Enum.map_join(rows, "\n", fn row ->
      "incomplete: instance #{inspect(row.id)}\nexpected:\n" <>
        indent_lines(row.expected) <> "\nprefix:\n" <> prefix_lines(row.prefix)
    end)
  end

  defp coverage_text([], []), do: ""

  defp coverage_text(actions, branches) do
    parts = []

    parts =
      if actions == [] do
        parts
      else
        parts ++ ["actions not covered:\n" <> indent_lines(actions)]
      end

    parts =
      if branches == [] do
        parts
      else
        parts ++ ["branches not covered:\n" <> indent_lines(branches)]
      end

    Enum.join(parts, "\n")
  end

  defp indent_lines([]), do: ""

  defp indent_lines(lines) do
    Enum.map_join(lines, "\n", &("  " <> &1))
  end

  defp prefix_lines([]), do: ""

  defp prefix_lines(rows) do
    Enum.map_join(rows, "\n", fn {line, obj} ->
      "  line #{line}: #{encode(obj)}"
    end)
  end

  defp encode(obj), do: JSON.encode!(obj)

  defp json_text(state, stats, ok, violation, incomplete, actions, branches, _opts) do
    {a, at} = stats.actions
    {b, bt} = stats.branches
    {f, ft} = stats.finished

    obj = %{
      "ok" => ok,
      "protocol" => state.name,
      "kind" => kind_name(state.kind),
      "events" => stats.events,
      "instances" => stats.instances,
      "actions" => %{"covered" => a, "total" => at},
      "branches" => %{"covered" => b, "total" => bt},
      "finished" => %{"done" => f, "total" => ft}
    }

    obj =
      if violation do
        extra = %{
          "line" => violation.line,
          "observed" => violation.observed,
          "expected" => violation.expected,
          "prefix" =>
            Enum.map(violation.prefix, fn {line, event} ->
              %{"line" => line, "event" => event}
            end)
        }

        extra = if violation.reason, do: Map.put(extra, "reason", violation.reason), else: extra
        Map.merge(obj, extra)
      else
        obj
      end

    obj =
      if incomplete == [] do
        obj
      else
        Map.put(obj, "incomplete", Enum.map(incomplete, &incomplete_json/1))
      end

    obj = if actions == [], do: obj, else: Map.put(obj, "actions_not_covered", actions)
    obj = if branches == [], do: obj, else: Map.put(obj, "branches_not_covered", branches)
    JSON.encode!(obj) <> "\n"
  end

  defp incomplete_json(row) do
    %{
      "id" => row.id,
      "expected" => row.expected,
      "prefix" =>
        Enum.map(row.prefix, fn {line, event} -> %{"line" => line, "event" => event} end)
    }
  end

  # ------------------------------------------------------------------------
  # Trace generation reusing the same incremental derivative stepper
  # ------------------------------------------------------------------------

  # Generation stops a path when it repeats a step: the same arm at the
  # same position of the same session. An sjump opens the target and
  # restarts pos at [], so the position alone does not tell two sessions
  # apart. The scope is the session whose body is current. A
  # {:dual, name} target stays distinct from name, so a jump from one
  # end to the other is not a repeat. A self-call jumps to the session
  # it is already in, so it repeats and the path stops.
  defp loop_key(inst, step), do: {Map.get(inst, :scope), inst.pos, step.arm}

  defp start_scope_of(proto, name) do
    case proto |> jump_targets([]) |> Enum.uniq() do
      [target] -> target
      _ -> name
    end
  end

  defp jump_name({:dual, name}), do: to_string(name)
  defp jump_name(name), do: to_string(name)

  defp jump_targets({:sjump, target, _args}, acc), do: [target | acc]

  defp jump_targets(term, acc) when is_tuple(term) do
    Enum.reduce(Tuple.to_list(term), acc, &jump_targets/2)
  end

  defp jump_targets(terms, acc) when is_list(terms) do
    Enum.reduce(terms, acc, &jump_targets/2)
  end

  defp jump_targets(_other, acc), do: acc

  defp explore(_state, _inst, _acc, _budget, _seen, traces, limit) when length(traces) >= limit do
    {:ok, traces}
  end

  defp explore(state, inst, acc, budget, seen, traces, limit) do
    case expose_inst(state, inst) do
      {:error, msg} ->
        {:error, msg}

      {:ok, head, inst_exp} ->
        cond do
          head == :end ->
            {:ok, traces ++ [Enum.reverse(acc)]}

          budget <= 0 ->
            {:ok, traces ++ [Enum.reverse(acc)]}

          true ->
            steps = gen_steps(state, head)

            fresh =
              Enum.reject(steps, fn step -> MapSet.member?(seen, loop_key(inst_exp, step)) end)

            if fresh == [] do
              {:ok, traces ++ [Enum.reverse(acc)]}
            else
              Enum.reduce_while(fresh, {:ok, traces}, fn step, {:ok, traces} ->
                if length(traces) >= limit do
                  {:halt, {:ok, traces}}
                else
                  case drive(state, inst_exp, step.event) do
                    {:error, msg} ->
                      {:halt, {:error, "generate: #{msg}"}}

                    {:ok, inst2} ->
                      seen2 = MapSet.put(seen, loop_key(inst_exp, step))

                      case explore(
                             state,
                             inst2,
                             [step.event | acc],
                             budget - 1,
                             seen2,
                             traces,
                             limit
                           ) do
                        {:ok, traces} -> {:cont, {:ok, traces}}
                        {:error, _} = err -> {:halt, err}
                      end
                  end
                end
              end)
            end
        end
    end
  end

  defp drive(state, inst, event) do
    ev = generated_event(state, event)

    case step_instance(state, inst, ev) do
      {:ok, inst2, _cover, _engine_tag} -> {:ok, inst2}
      {:error, reason, _expected, _remaining} -> {:error, reason || "refused"}
    end
  end

  defp generated_event(%{kind: :session} = state, event) do
    %{
      action: event["action"],
      role: event["role"] || state.name,
      label: event["label"],
      payload: Map.get(event, "payload"),
      has_payload: Map.has_key?(event, "payload"),
      line: 0
    }
  end

  defp generated_event(%{kind: :choreography}, event) do
    if event["action"] == "choose" do
      %{
        kind: :choose,
        action: "choose",
        role: event["role"],
        label: event["label"],
        line: 0
      }
    else
      %{
        kind: :msg,
        action: event["action"],
        from: event["from"],
        to: event["to"],
        line: 0
      }
    end
  end

  defp gen_steps(%{kind: :choreography}, head) do
    case head do
      {:comm, a, b, label, ty, _} ->
        event = %{"from" => a, "to" => b, "action" => label}
        event = maybe_pay(event, ty)
        [%{arm: :act, event: event}]

      {:choice, role, branches} ->
        Enum.with_index(branches, fn {label, _}, i ->
          %{arm: i, event: %{"action" => "choose", "role" => role, "label" => label}}
        end)

      _ ->
        []
    end
  end

  defp gen_steps(%{kind: :session, name: name}, head) do
    case head do
      {:send, ty, _} ->
        [%{arm: :act, event: plain_gen_event(name, "send", ty)}]

      {:recv, ty, _} ->
        [%{arm: :act, event: plain_gen_event(name, "recv", ty)}]

      {:dsend, binder, _ty, {:case, {:name, binder}, arms}} ->
        case_gen_events(name, "send", arms)

      {:drecv, binder, _ty, {:case, {:name, binder}, arms}} ->
        case_gen_events(name, "recv", arms)

      {:esend, binder, _bound, {:case, {:name, binder}, arms}} ->
        case_gen_events(name, "send", arms)

      {:erecv, binder, _bound, {:case, {:name, binder}, arms}} ->
        case_gen_events(name, "recv", arms)

      {:dsend, _binder, ty, _} ->
        [%{arm: :act, event: plain_gen_event(name, "send", ty)}]

      {:drecv, _binder, ty, _} ->
        [%{arm: :act, event: plain_gen_event(name, "recv", ty)}]

      {:esend, _binder, _bound, _} ->
        [%{arm: :act, event: %{"role" => name, "action" => "send", "payload" => 0}}]

      {:erecv, _binder, _bound, _} ->
        [%{arm: :act, event: %{"role" => name, "action" => "recv", "payload" => 0}}]

      {:isend, _binder, _, _} ->
        bit_gen_events(name, "send")

      {:irecv, _binder, _, _} ->
        bit_gen_events(name, "recv")

      {:choose, _, _} ->
        choice_gen_events(name, "choose")

      {:branch, _, _} ->
        choice_gen_events(name, "branch")

      _ ->
        []
    end
  end

  defp plain_gen_event(name, verb, :nat), do: %{"role" => name, "action" => verb, "payload" => 0}

  defp plain_gen_event(name, verb, {:bnat, _}),
    do: %{"role" => name, "action" => verb, "payload" => 0}

  defp plain_gen_event(name, verb, :bit),
    do: %{"role" => name, "action" => verb, "label" => "0", "payload" => 0}

  defp plain_gen_event(name, verb, _ty), do: %{"role" => name, "action" => verb}

  defp case_gen_events(name, verb, arms) do
    Enum.with_index(arms, fn {label, _body}, i ->
      label = to_string(label)
      event = %{"role" => name, "action" => verb, "label" => label}

      event =
        case parse_canonical_nat(label) do
          {:ok, n} -> Map.put(event, "payload", n)
          :error -> event
        end

      %{arm: i, event: event}
    end)
  end

  defp bit_gen_events(name, verb) do
    [
      %{arm: 0, event: %{"role" => name, "action" => verb, "label" => "0", "payload" => 0}},
      %{arm: 1, event: %{"role" => name, "action" => verb, "label" => "1", "payload" => 1}}
    ]
  end

  defp choice_gen_events(name, verb) do
    [
      %{arm: 0, event: %{"role" => name, "action" => verb, "label" => "0"}},
      %{arm: 1, event: %{"role" => name, "action" => verb, "label" => "1"}}
    ]
  end

  defp maybe_pay(event, :nat), do: Map.put(event, "payload", 0)
  defp maybe_pay(event, :bit), do: Map.put(event, "payload", 0)
  defp maybe_pay(event, _), do: event

  defp render(traces) do
    traces
    |> Enum.with_index(1)
    |> Enum.map_join("\n\n", fn {events, i} ->
      id = Integer.to_string(i)
      body = Enum.map_join(events, "\n", fn event -> JSON.encode!(Map.put(event, "id", id)) end)
      header = "# trace #{i}"
      if body == "", do: header, else: header <> "\n" <> body
    end)
    |> Kernel.<>("\n")
  end
end
