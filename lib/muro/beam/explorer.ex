defmodule Muro.Beam.Explorer do
  @moduledoc """
  Bounded breadth-first explorer over OTP `gen_server` / `GenServer` client
  interleavings (and optional hot code upgrades via `code_change/3`), executing
  each callback transition by normalizing the lowered Muro book with
  `Muro.Check.normalize/3`.

  Semantics:
  - One server process; callbacks run one at a time to completion.
  - A `cast` is enqueued in the server mailbox and the client stays ready.
  - A `call` is enqueued in the server mailbox and the client blocks until the
    server runs `handle_call/3` and delivers its reply.
  - Mailbox order is per-sender FIFO; scheduling across clients and server
    dispatch is free.
  - When an `:upgrade_to` target module is provided, an OTP hot upgrade
    (`sys:suspend` -> `sys:change_code` -> `sys:resume`) may fire at any
    quiescent server point between callbacks, invoking target
    `code_change(old_vsn, state, extra)` while preserving the pending FIFO
    mailbox and any blocked synchronous callers, then continuing all subsequent
    callbacks on the target module.
  - `invariant` is checked after `init/1`, after `code_change/3`, and after
    every callback (`upgrade.invariant` overrides `invariant` after upgrade, and
    `upgrade.migrates` checks `(old_state, new_state)` across `code_change/3`).
  - Optional `expect` patterns on calls are checked on delivery of the reply.
  - `ensures` is checked at every complete run (empty mailbox and every client
    finished; in upgrade mode, `ensures` is checked on pre-upgrade complete
    runs and `upgrade.ensures || ensures` on upgraded complete runs).
  - BFS guarantees that any reported violation trace is a shortest counterexample
    in the explored transition graph.
  """

  alias Muro.Beam.{Lower, Reader, Reduction, Spec, World}

  @default_max_states 100_000

  @default_upgrade %{
    module: nil,
    old_vsn: :undefined,
    extra: [],
    invariant: nil,
    ensures: nil,
    migrates: nil
  }

  @doc "Default reachable-state bound."
  def default_max_states, do: @default_max_states

  @doc """
  Explore all interleavings of `spec` against `lowered` (and optional
  `:upgrade_to` target module) within `:max_states` and `:fuel`.

  Returns:
  - `{:ok, report}` when every reachable state satisfies the invariant, every
    call reply matches its `expect` pattern, every `code_change/3` step
    satisfies `migrates`, and every complete run satisfies `ensures`.
  - `{:violation, report}` with a shortest BFS trace when a property fails.
  - `{:error, message}` when evaluation fails (such as `out of fuel`), module
    names disagree, `code_change/3` is missing on an upgrade target, or
    `--max-states` is exceeded.
  """
  def check(lowered, spec, opts \\ []) when is_map(lowered) and is_map(spec) do
    file = Map.get(spec, :file, Map.get(lowered, :file, "spec"))
    upgrade_to = Keyword.get(opts, :upgrade_to)

    cond do
      is_list(Map.get(spec, :servers)) ->
        {:error,
         "#{file}: spec starts several servers; pass every module .beam to muro lower --from beam"}

      world?(lowered, spec, upgrade_to) and upgrade?(spec, opts) ->
        {:error,
         "#{file}: hot upgrade with handle_info, terminate, timers, timeouts, monitors, links, exits, From, or effects is not supported"}

      world?(lowered, spec, upgrade_to) ->
        World.check(lowered, spec, opts)

      true ->
        check_classic(lowered, spec, opts)
    end
  end

  defp world?(lowered, spec, upgrade_to) do
    Lower.needs_world?(lowered) or
      spec_world?(spec) or
      (is_map(upgrade_to) and Lower.needs_world?(upgrade_to))
  end

  defp spec_world?(spec) do
    Map.get(spec, :may_crash, false) == true or
      Enum.any?(Map.get(spec, :clients, []), fn client ->
        Enum.any?(client.steps, &step_world?/1)
      end)
  end

  defp step_world?({:info, _}), do: true
  defp step_world?({:info, _, _}), do: true
  defp step_world?({:call, _, %{expect_exit: pat}}) when not is_nil(pat), do: true
  defp step_world?({:call, _, _, _}), do: true
  defp step_world?({:cast, _, _}), do: true
  defp step_world?({:client_exit, _}), do: true
  defp step_world?({:client_crash, _}), do: true
  defp step_world?({:exit_signal, _}), do: true
  defp step_world?({:exit_signal, _, _}), do: true
  defp step_world?({:branch, left, right}), do: steps_world?(left) or steps_world?(right)

  defp step_world?({:if_reply, _, _, then_s, else_s}),
    do: steps_world?(then_s) or steps_world?(else_s)

  defp step_world?({:case_reply, clauses}) do
    Enum.any?(clauses, fn {_, _, steps} -> steps_world?(steps) end)
  end

  defp step_world?({:repeat, body}), do: steps_world?(body)
  defp step_world?({:loop, body}), do: steps_world?(body)

  defp step_world?(_), do: false

  defp steps_world?(steps), do: Enum.any?(steps, &step_world?/1)

  defp upgrade?(spec, opts) do
    not is_nil(Keyword.get(opts, :upgrade_to)) or not is_nil(Map.get(spec, :upgrade))
  end

  defp check_classic(lowered, spec, opts) do
    fuel = Keyword.get(opts, :fuel, Lower.default_fuel())
    max_states = Keyword.get(opts, :max_states, @default_max_states)
    upgrade_to = Keyword.get(opts, :upgrade_to)
    upgrade_cfg = Map.get(spec, :upgrade) || @default_upgrade
    upgrade_mod = if is_nil(upgrade_to), do: nil, else: upgrade_to.module

    with {:ok, reduction_mode} <- Reduction.parse_mode(Keyword.get(opts, :reduction, :auto)),
         :ok <- check_module_match(lowered, spec),
         :ok <- check_upgrade_target(upgrade_to, upgrade_cfg, Map.get(spec, :file, lowered.file)),
         {:ok, init_res} <- Lower.eval_init(lowered, spec.init, fuel) do
      eval_cache = %{{:init, spec.init} => init_res}

      case init_res.value do
        {:beam_error, err} ->
          init_step = %{
            kind: :init,
            arg: spec.init,
            state: {:beam_error, err},
            clause: init_res.clause
          }

          {:violation,
           build_violation(
             lowered.module,
             upgrade_mod,
             [init_step],
             "init/1 raised #{err}",
             {:beam_error, err},
             1,
             0,
             eval_cache
           )}

        {:ok, init_state} ->
          init_step = %{
            kind: :init,
            arg: spec.init,
            state: init_state,
            clause: init_res.clause
          }

          case check_invariant_pred(spec.invariant, init_state) do
            :ok ->
              start_bfs(
                lowered,
                upgrade_to,
                upgrade_cfg,
                spec,
                init_state,
                init_step,
                eval_cache,
                fuel,
                max_states,
                reduction_mode
              )

            {:fail, reason} ->
              {:violation,
               build_violation(
                 lowered.module,
                 upgrade_mod,
                 [init_step],
                 reason,
                 init_state,
                 1,
                 0,
                 eval_cache
               )}
          end

        other ->
          {:error,
           "#{lowered.file}: #{Reader.format_module(lowered.module)}:init/1 returned unexpected value #{inspect(other)}"}
      end
    end
  end

  @doc """
  Format a passing exploration report.
  """
  def format_ok(report) when is_map(report) do
    suffix = Reduction.format_suffix(Map.get(report, :reduction, :none))

    "beam #{format_target_label(report)}: holds in #{report.states} reachable states, #{report.transitions} transitions#{suffix}"
  end

  @doc """
  Format a failing exploration report with its shortest counterexample trace.
  """
  def format_violation(report) when is_map(report) do
    visible_steps =
      report.trace
      |> Enum.filter(&visible_step?/1)

    header = [
      "beam #{format_target_label(report)}: violation (#{report.reason})",
      "explored #{report.states} reachable states, #{report.transitions} transitions",
      "counterexample (#{length(visible_steps)} steps):"
    ]

    step_lines =
      visible_steps
      |> Enum.with_index()
      |> Enum.flat_map(fn {step, idx} -> format_step(step, idx) end)

    footer = [
      "violation: #{report.reason}",
      "  state: #{format_val(report.final_state)}"
    ]

    Enum.join(header ++ step_lines ++ footer, "\n")
  end

  # -- Private: validation & BFS startup --------------------------------------

  defp check_module_match(_lowered, %{module: nil}), do: :ok
  defp check_module_match(%{module: mod}, %{module: mod}), do: :ok

  defp check_module_match(%{module: loaded}, %{module: wanted, file: file}) do
    {:error,
     "#{file}: spec names module #{Reader.format_module(wanted)}, but loaded BEAM module is #{Reader.format_module(loaded)}"}
  end

  defp check_upgrade_target(nil, _upgrade_cfg, _spec_file), do: :ok

  defp check_upgrade_target(upgrade_to, upgrade_cfg, spec_file) do
    cond do
      not is_nil(upgrade_cfg.module) and upgrade_to.module != upgrade_cfg.module ->
        {:error,
         "#{spec_file}: upgrade names module #{Reader.format_module(upgrade_cfg.module)}, but target BEAM module is #{Reader.format_module(upgrade_to.module)}"}

      not Map.get(upgrade_to, :has_code_change?, false) ->
        {:error,
         "#{upgrade_to.file}:1: #{Reader.format_module(upgrade_to.module)}: upgrade target must export code_change/3"}

      true ->
        :ok
    end
  end

  defp start_bfs(
         lowered,
         upgrade_to,
         upgrade_cfg,
         spec,
         init_state,
         init_step,
         eval_cache,
         fuel,
         max_states,
         reduction_mode
       ) do
    client_names = spec.clients |> Enum.map(& &1.name) |> List.to_tuple()
    upgrade_mod = if is_nil(upgrade_to), do: nil, else: upgrade_to.module
    init_phase = if is_nil(upgrade_to), do: :single, else: :v1

    clients =
      spec.clients
      |> Enum.map(fn %{steps: steps} -> client_ready_or_done(steps, :none) end)
      |> List.to_tuple()

    sym_info =
      if Reduction.use_symmetry?(reduction_mode) do
        Reduction.client_symmetry_groups(spec, [lowered, upgrade_to])
      else
        %{groups: [], active?: false, fallback: nil}
      end

    por? = Reduction.use_por?(reduction_mode) and is_nil(upgrade_to)

    ctx = %{
      lowered: lowered,
      upgrade_to: upgrade_to,
      upgrade_mod: upgrade_mod,
      upgrade_cfg: upgrade_cfg,
      spec: spec,
      client_names: client_names,
      init_step: init_step,
      fuel: fuel,
      max_states: max_states,
      sym_groups: sym_info.groups,
      por?: por?
    }

    init_conf = {init_phase, init_state, [], clients}

    case check_complete_ensures(ctx, init_conf) do
      {:fail, reason} ->
        {:violation,
         build_violation(
           lowered.module,
           upgrade_mod,
           [init_step],
           reason,
           init_state,
           1,
           0,
           eval_cache
         )}

      :ok ->
        if init_phase == :single and all_quiet?(init_conf) do
          {:ok,
           %{
             module: lowered.module,
             upgrade_module: nil,
             states: 1,
             transitions: 0,
             evaluated: eval_cache,
             reduction: :none
           }}
        else
          {init_key, _} = Reduction.canon_explorer(init_conf, ctx.sym_groups)
          queue = :queue.in({init_conf, []}, :queue.new())
          visited = MapSet.new([init_key])
          stats = %{sym_used?: false, por_used?: false}
          bfs(ctx, queue, visited, 0, eval_cache, stats)
        end
    end
  end

  defp bfs(ctx, queue, visited, transitions, eval_cache, stats) do
    case :queue.out(queue) do
      {:empty, _} ->
        {:ok,
         %{
           module: ctx.lowered.module,
           upgrade_module: ctx.upgrade_mod,
           states: MapSet.size(visited),
           transitions: transitions,
           evaluated: eval_cache,
           reduction: Reduction.report_tag(stats.sym_used?, stats.por_used?)
         }}

      {{:value, {conf, rev_trace}}, queue1} ->
        case expand(ctx, conf, visited, eval_cache, stats) do
          {:error, msg} ->
            {:error, msg}

          {:violation, reason, bad_step, bad_state, eval_cache1, stats1} ->
            full_trace = [ctx.init_step | Enum.reverse([bad_step | rev_trace])]

            {:violation,
             build_violation(
               ctx.lowered.module,
               ctx.upgrade_mod,
               full_trace,
               reason,
               bad_state,
               MapSet.size(visited),
               transitions + 1,
               eval_cache1,
               Reduction.report_tag(stats1.sym_used?, stats1.por_used?)
             )}

          {:ok, nexts, eval_cache1, stats1} ->
            enqueue_nexts(
              ctx,
              nexts,
              rev_trace,
              queue1,
              visited,
              transitions,
              eval_cache1,
              stats1
            )
        end
    end
  end

  defp enqueue_nexts(ctx, [], _rev_trace, queue, visited, transitions, eval_cache, stats) do
    bfs(ctx, queue, visited, transitions, eval_cache, stats)
  end

  defp enqueue_nexts(
         ctx,
         [{next_conf, event} | rest],
         rev_trace,
         queue,
         visited,
         transitions,
         eval_cache,
         stats
       ) do
    transitions1 = transitions + 1
    next_rev = [event | rev_trace]

    case check_complete_ensures(ctx, next_conf) do
      :ok ->
        add_state_and_continue(
          ctx,
          next_conf,
          next_rev,
          rest,
          rev_trace,
          queue,
          visited,
          transitions1,
          eval_cache,
          stats
        )

      {:fail, reason} ->
        {_, st, _, _} = next_conf
        {canon_key, _} = Reduction.canon_explorer(next_conf, ctx.sym_groups)
        full_trace = [ctx.init_step | Enum.reverse(next_rev)]

        {:violation,
         build_violation(
           ctx.lowered.module,
           ctx.upgrade_mod,
           full_trace,
           reason,
           st,
           MapSet.size(visited) + if(MapSet.member?(visited, canon_key), do: 0, else: 1),
           transitions1,
           eval_cache,
           Reduction.report_tag(stats.sym_used?, stats.por_used?)
         )}
    end
  end

  defp add_state_and_continue(
         ctx,
         next_conf,
         next_rev,
         rest,
         rev_trace,
         queue,
         visited,
         transitions,
         eval_cache,
         stats
       ) do
    {canon_key, permuted?} = Reduction.canon_explorer(next_conf, ctx.sym_groups)

    if MapSet.member?(visited, canon_key) do
      stats1 = if permuted?, do: %{stats | sym_used?: true}, else: stats
      enqueue_nexts(ctx, rest, rev_trace, queue, visited, transitions, eval_cache, stats1)
    else
      if MapSet.size(visited) >= ctx.max_states do
        {:error,
         "beam #{format_ctx_label(ctx)}: more than #{ctx.max_states} reachable states (raise --max-states; this is not acceptance)"}
      else
        visited1 = MapSet.put(visited, canon_key)
        queue1 = :queue.in({next_conf, next_rev}, queue)
        enqueue_nexts(ctx, rest, rev_trace, queue1, visited1, transitions, eval_cache, stats)
      end
    end
  end

  # -- Private: transition generation -----------------------------------------

  # In non-upgrade single-server mode (`phase == :single`), immediate server
  # dispatch when `mailbox != []` is a sound partial-order reduction: every
  # finite unreduced execution can be serialized so each message is dispatched
  # immediately after being enqueued, preserving all reachable server states,
  # callback violations, expect failures, client errors, and complete runs.
  defp expand(
         ctx,
         {:single, server_state, [_ | _] = mailbox, clients},
         _visited,
         eval_cache,
         stats
       )
       when ctx.por? do
    stats1 =
      if any_client_ready?(clients), do: %{stats | por_used?: true}, else: stats

    case expand_server(ctx, :single, server_state, mailbox, clients, eval_cache) do
      {:ok, server_nexts, eval_cache1} ->
        {:ok, server_nexts, eval_cache1, stats1}

      {:violation, reason, bad_step, bad_state, eval_cache1} ->
        {:violation, reason, bad_step, bad_state, eval_cache1, stats1}

      {:error, _} = err ->
        err
    end
  end

  defp expand(ctx, {phase, server_state, mailbox, clients} = conf, visited, eval_cache, stats) do
    case try_por_loop_unfold(ctx, conf, visited, stats) do
      {:ample, nexts, stats1} ->
        {:ok, nexts, eval_cache, stats1}

      :full ->
        with {:ok, client_nexts, stats1} <-
               expand_clients(ctx, conf, eval_cache, stats),
             {:ok, server_nexts, eval_cache1} <-
               expand_server(ctx, phase, server_state, mailbox, clients, eval_cache),
             {:ok, upgrade_nexts, eval_cache2} <-
               expand_upgrade(ctx, phase, server_state, mailbox, clients, eval_cache1) do
          {:ok, client_nexts ++ server_nexts ++ upgrade_nexts, eval_cache2, stats1}
        else
          {:violation, reason, bad_step, bad_state, eval_cache1} ->
            {:violation, reason, bad_step, bad_state, eval_cache1, stats}

          {:violation, reason, bad_step, bad_state, eval_cache1, stats1} ->
            {:violation, reason, bad_step, bad_state, eval_cache1, stats1}

          {:error, _} = err ->
            err
        end
    end
  end

  defp try_por_loop_unfold(
         %{por?: true} = ctx,
         {:single, server_state, [], clients} = conf,
         visited,
         stats
       ) do
    {indices, pruned?} = Reduction.expandable_clients_explorer(conf, ctx.sym_groups)

    case Enum.find(indices, fn idx ->
           match?({:ready, [{:loop, _} | _], _}, elem(clients, idx))
         end) do
      nil ->
        :full

      idx ->
        {:ready, [{:loop, body} | _rest], last_reply} = elem(clients, idx)
        cname = elem(ctx.client_names, idx)
        c_cont = client_ready_or_done(body ++ [{:loop, body}], last_reply)
        next_conf = {:single, server_state, [], put_elem(clients, idx, c_cont)}
        {next_key, _} = Reduction.canon_explorer(next_conf, ctx.sym_groups)

        # BFS cycle proviso (C3): only reduce when the singleton successor is fresh.
        if MapSet.member?(visited, next_key) do
          :full
        else
          stats1 =
            stats
            |> then(fn s -> if pruned?, do: %{s | sym_used?: true}, else: s end)
            |> then(fn s -> if length(indices) > 1, do: %{s | por_used?: true}, else: s end)

          {:ample, [{next_conf, %{kind: :loop, client: cname}}], stats1}
        end
    end
  end

  defp try_por_loop_unfold(_ctx, _conf, _visited, _stats), do: :full

  defp any_client_ready?(clients) do
    count = tuple_size(clients)

    Enum.any?(0..(count - 1)//1, fn idx ->
      match?({:ready, [_ | _], _}, elem(clients, idx))
    end)
  end

  defp expand_clients(ctx, {phase, server_state, mailbox, clients} = conf, eval_cache, stats) do
    {indices, pruned?} = Reduction.expandable_clients_explorer(conf, ctx.sym_groups)
    stats1 = if pruned?, do: %{stats | sym_used?: true}, else: stats

    Enum.reduce_while(indices, {:ok, [], stats1}, fn idx, {:ok, acc, st} ->
      {:ready, [step | rest], last_reply} = elem(clients, idx)
      cname = elem(ctx.client_names, idx)

      case step_client(
             phase,
             idx,
             cname,
             step,
             rest,
             last_reply,
             server_state,
             mailbox,
             clients
           ) do
        {:ok, nexts} ->
          {:cont, {:ok, acc ++ nexts, st}}

        {:violation, reason, bad_step, bad_state} ->
          {:halt, {:violation, reason, bad_step, bad_state, eval_cache, st}}
      end
    end)
  end

  defp step_client(
         phase,
         idx,
         cname,
         {:cast, msg},
         rest,
         last_reply,
         server_state,
         mailbox,
         clients
       ) do
    c_next = client_ready_or_done(rest, last_reply)
    clients1 = put_elem(clients, idx, c_next)
    next_conf = {phase, server_state, mailbox ++ [{:cast, idx, msg}], clients1}
    {:ok, [{next_conf, %{kind: :enqueue_cast, client: cname, message: msg}}]}
  end

  defp step_client(
         phase,
         idx,
         cname,
         {:call, msg, opts},
         rest,
         _last_reply,
         server_state,
         mailbox,
         clients
       ) do
    c_next = {{:waiting, opts.expect, opts.expect_text}, rest, :none}
    clients1 = put_elem(clients, idx, c_next)
    next_conf = {phase, server_state, mailbox ++ [{:call, idx, msg}], clients1}
    {:ok, [{next_conf, %{kind: :enqueue_call, client: cname, message: msg}}]}
  end

  defp step_client(
         phase,
         idx,
         cname,
         {:branch, left, right},
         rest,
         last_reply,
         server_state,
         mailbox,
         clients
       ) do
    c1 = client_ready_or_done(left ++ rest, last_reply)
    c2 = client_ready_or_done(right ++ rest, last_reply)

    next1 =
      {{phase, server_state, mailbox, put_elem(clients, idx, c1)},
       %{kind: :branch, client: cname, choice: 1}}

    next2 =
      {{phase, server_state, mailbox, put_elem(clients, idx, c2)},
       %{kind: :branch, client: cname, choice: 2}}

    {:ok, [next1, next2]}
  end

  defp step_client(
         phase,
         idx,
         cname,
         {:if_reply, pat, _pat_text, then_steps, else_steps},
         rest,
         last_reply,
         server_state,
         mailbox,
         clients
       ) do
    case last_reply do
      :none ->
        {:violation, "client #{cname} used if_reply before any call",
         %{kind: :client_error, client: cname, state: server_state}, server_state}

      {:ok, reply} ->
        chosen =
          case Spec.match_pattern(pat, reply) do
            {:ok, _} -> then_steps ++ rest
            :nomatch -> else_steps ++ rest
          end

        c_next = client_ready_or_done(chosen, last_reply)
        next_conf = {phase, server_state, mailbox, put_elem(clients, idx, c_next)}
        {:ok, [{next_conf, %{kind: :local}}]}
    end
  end

  defp step_client(
         phase,
         idx,
         cname,
         {:repeat, body},
         rest,
         last_reply,
         server_state,
         mailbox,
         clients
       ) do
    c_cont = client_ready_or_done(body ++ [{:repeat, body} | rest], last_reply)
    c_stop = client_ready_or_done(rest, last_reply)

    next_cont =
      {{phase, server_state, mailbox, put_elem(clients, idx, c_cont)},
       %{kind: :repeat, client: cname, choice: :continue}}

    next_stop =
      {{phase, server_state, mailbox, put_elem(clients, idx, c_stop)},
       %{kind: :repeat, client: cname, choice: :stop}}

    {:ok, [next_cont, next_stop]}
  end

  defp step_client(
         phase,
         idx,
         cname,
         {:loop, body},
         _rest,
         last_reply,
         server_state,
         mailbox,
         clients
       ) do
    c_cont = client_ready_or_done(body ++ [{:loop, body}], last_reply)
    next_conf = {phase, server_state, mailbox, put_elem(clients, idx, c_cont)}
    {:ok, [{next_conf, %{kind: :loop, client: cname}}]}
  end

  defp step_client(
         phase,
         idx,
         cname,
         {:case_reply, clauses},
         rest,
         last_reply,
         server_state,
         mailbox,
         clients
       ) do
    case last_reply do
      :none ->
        {:violation, "client #{cname} used case_reply before any call",
         %{kind: :client_error, client: cname, state: server_state}, server_state}

      {:ok, reply} ->
        case find_reply_branch(clauses, reply) do
          {:ok, branch_steps} ->
            c_next = client_ready_or_done(branch_steps ++ rest, last_reply)
            next_conf = {phase, server_state, mailbox, put_elem(clients, idx, c_next)}
            {:ok, [{next_conf, %{kind: :local}}]}

          :nomatch ->
            {:violation,
             "reply #{format_val(reply)} for client #{cname} matched no case_reply branch",
             %{kind: :client_error, client: cname, state: server_state}, server_state}
        end
    end
  end

  defp expand_server(_ctx, _phase, _server_state, [], _clients, eval_cache) do
    {:ok, [], eval_cache}
  end

  defp expand_server(ctx, phase, server_state, [{:cast, idx, msg} | tail], clients, eval_cache) do
    cname = elem(ctx.client_names, idx)

    cache_key =
      if phase == :v2, do: {:v2_cast, msg, server_state}, else: {:cast, msg, server_state}

    case eval_cached(ctx, cache_key, eval_cache) do
      {:error, _} = err ->
        err

      {:ok, res, eval_cache1} ->
        case res.value do
          {:beam_error, err} ->
            step = %{
              kind: :cast,
              client: cname,
              message: msg,
              reply: :error,
              state: {:beam_error, err},
              clause: res.clause
            }

            {:violation, "handle_cast/2 raised #{err} on #{format_val(msg)}", step,
             {:beam_error, err}, eval_cache1}

          {:noreply, new_state} ->
            step = %{
              kind: :cast,
              client: cname,
              message: msg,
              reply: :noreply,
              state: new_state,
              clause: res.clause
            }

            case check_phase_invariant(ctx, phase, new_state) do
              :ok ->
                {:ok, [{{phase, new_state, tail, clients}, step}], eval_cache1}

              {:fail, reason} ->
                {:violation, reason, step, new_state, eval_cache1}
            end

          other ->
            {:error,
             "handle_cast/2 returned unexpected value #{inspect(other)} on #{format_val(msg)}"}
        end
    end
  end

  defp expand_server(ctx, phase, server_state, [{:call, idx, msg} | tail], clients, eval_cache) do
    cname = elem(ctx.client_names, idx)
    {{:waiting, expect_pat, expect_text}, rest, _} = elem(clients, idx)

    cache_key =
      if phase == :v2, do: {:v2_call, msg, server_state}, else: {:call, msg, server_state}

    case eval_cached(ctx, cache_key, eval_cache) do
      {:error, _} = err ->
        err

      {:ok, res, eval_cache1} ->
        case res.value do
          {:beam_error, err} ->
            step = %{
              kind: :call,
              client: cname,
              message: msg,
              reply: {:beam_error, err},
              state: {:beam_error, err},
              clause: res.clause
            }

            {:violation, "handle_call/3 raised #{err} on #{format_val(msg)}", step,
             {:beam_error, err}, eval_cache1}

          {:reply, reply, new_state} ->
            step = %{
              kind: :call,
              client: cname,
              message: msg,
              reply: reply,
              state: new_state,
              clause: res.clause
            }

            with :ok <- check_expect(cname, expect_pat, expect_text, reply),
                 :ok <- check_phase_invariant(ctx, phase, new_state),
                 {:ok, next_client} <- advance_after_reply(cname, rest, reply) do
              clients1 = put_elem(clients, idx, next_client)
              {:ok, [{{phase, new_state, tail, clients1}, step}], eval_cache1}
            else
              {:fail, reason} ->
                {:violation, reason, step, new_state, eval_cache1}
            end

          other ->
            {:error,
             "handle_call/3 returned unexpected value #{inspect(other)} on #{format_val(msg)}"}
        end
    end
  end

  defp expand_upgrade(ctx, :v1, server_state, mailbox, clients, eval_cache) do
    old_vsn = ctx.upgrade_cfg.old_vsn
    extra = ctx.upgrade_cfg.extra
    cache_key = {:code_change, old_vsn, server_state, extra}

    case eval_cached(ctx, cache_key, eval_cache) do
      {:error, _} = err ->
        err

      {:ok, res, eval_cache1} ->
        case res.value do
          {:beam_error, err} ->
            step = %{
              kind: :code_change,
              old_vsn: old_vsn,
              extra: extra,
              state: {:beam_error, err},
              clause: res.clause
            }

            {:violation, "code_change/3 raised #{err}", step, {:beam_error, err}, eval_cache1}

          {:ok, new_state} ->
            step = %{
              kind: :code_change,
              old_vsn: old_vsn,
              extra: extra,
              state: new_state,
              clause: res.clause
            }

            with :ok <- check_migrates(ctx.upgrade_cfg.migrates, server_state, new_state),
                 :ok <- check_phase_invariant(ctx, :v2, new_state) do
              {:ok, [{{:v2, new_state, mailbox, clients}, step}], eval_cache1}
            else
              {:fail, reason} ->
                {:violation, reason, step, new_state, eval_cache1}
            end

          other ->
            {:error, "code_change/3 returned unexpected value #{inspect(other)}"}
        end
    end
  end

  defp expand_upgrade(_ctx, _phase, _server_state, _mailbox, _clients, eval_cache) do
    {:ok, [], eval_cache}
  end

  defp eval_cached(ctx, key, cache) do
    case Map.fetch(cache, key) do
      {:ok, res} ->
        {:ok, res, cache}

      :error ->
        result =
          case key do
            {:call, msg, state} ->
              Lower.eval_call(ctx.lowered, msg, state, ctx.fuel)

            {:cast, msg, state} ->
              Lower.eval_cast(ctx.lowered, msg, state, ctx.fuel)

            {:v2_call, msg, state} ->
              Lower.eval_call(ctx.upgrade_to, msg, state, ctx.fuel)

            {:v2_cast, msg, state} ->
              Lower.eval_cast(ctx.upgrade_to, msg, state, ctx.fuel)

            {:code_change, old_vsn, state, extra} ->
              Lower.eval_code_change(ctx.upgrade_to, old_vsn, state, extra, ctx.fuel)
          end

        case result do
          {:ok, res} -> {:ok, res, Map.put(cache, key, res)}
          {:error, _} = err -> err
        end
    end
  end

  # Eagerly resolve deterministic reply-dependent branches (`if_reply` / `case_reply`)
  # right when the reply arrives, avoiding extra artificial states.
  defp advance_after_reply(_cname, [], _reply), do: {:ok, {:done, [], :none}}

  defp advance_after_reply(cname, [{:if_reply, pat, _text, then_s, else_s} | rest], reply) do
    chosen =
      case Spec.match_pattern(pat, reply) do
        {:ok, _} -> then_s ++ rest
        :nomatch -> else_s ++ rest
      end

    advance_after_reply(cname, chosen, reply)
  end

  defp advance_after_reply(cname, [{:case_reply, clauses} | rest], reply) do
    case find_reply_branch(clauses, reply) do
      {:ok, branch_steps} ->
        advance_after_reply(cname, branch_steps ++ rest, reply)

      :nomatch ->
        {:fail, "reply #{format_val(reply)} for client #{cname} matched no case_reply branch"}
    end
  end

  defp advance_after_reply(_cname, steps, reply) do
    {:ok, client_ready_or_done(steps, {:ok, reply})}
  end

  defp find_reply_branch([], _reply), do: :nomatch

  defp find_reply_branch([{pat, _text, steps} | rest], reply) do
    case Spec.match_pattern(pat, reply) do
      {:ok, _} -> {:ok, steps}
      :nomatch -> find_reply_branch(rest, reply)
    end
  end

  defp client_ready_or_done([], _last_reply), do: {:done, [], :none}

  defp client_ready_or_done(steps, last_reply) do
    kept = if needs_reply?(steps), do: last_reply, else: :none
    {:ready, steps, kept}
  end

  defp needs_reply?([]), do: false
  defp needs_reply?([{:call, _, _} | _]), do: false
  defp needs_reply?([{:if_reply, _, _, _, _} | _]), do: true
  defp needs_reply?([{:case_reply, _} | _]), do: true

  defp needs_reply?([{:branch, l, r} | rest]),
    do: needs_reply?(l) or needs_reply?(r) or needs_reply?(rest)

  defp needs_reply?([{:repeat, body} | rest]),
    do: needs_reply?(body) or needs_reply?(rest)

  defp needs_reply?([{:loop, body} | _rest]),
    do: needs_reply?(body)

  defp needs_reply?([_ | rest]), do: needs_reply?(rest)

  defp all_quiet?({_phase, _state, [], clients}) do
    clients
    |> Tuple.to_list()
    |> Enum.all?(fn
      {:done, [], :none} -> true
      _ -> false
    end)
  end

  defp all_quiet?(_), do: false

  # -- Private: property checks -----------------------------------------------

  defp check_expect(_cname, nil, _text, _reply), do: :ok

  defp check_expect(cname, pat, text, reply) do
    case Spec.match_pattern(pat, reply) do
      {:ok, _} ->
        :ok

      :nomatch ->
        {:fail, "reply mismatch for client #{cname}: expected #{text}, got #{format_val(reply)}"}
    end
  end

  defp check_phase_invariant(ctx, :v2, state) do
    check_invariant_pred(ctx.upgrade_cfg.invariant || ctx.spec.invariant, state)
  end

  defp check_phase_invariant(ctx, _phase, state) do
    check_invariant_pred(ctx.spec.invariant, state)
  end

  defp check_invariant_pred(nil, _state), do: :ok

  defp check_invariant_pred(pred, state) do
    case Spec.eval_predicate(pred, state) do
      {:ok, true} -> :ok
      {:ok, false} -> {:fail, "invariant failed: #{pred.text}"}
      {:error, msg} -> {:fail, "invariant error (#{pred.text}): #{msg}"}
    end
  end

  defp check_migrates(nil, _old_state, _new_state), do: :ok

  defp check_migrates(pred, old_state, new_state) do
    case Spec.eval_predicate2(pred, old_state, new_state) do
      {:ok, true} -> :ok
      {:ok, false} -> {:fail, "migrates failed: #{pred.text}"}
      {:error, msg} -> {:fail, "migrates error (#{pred.text}): #{msg}"}
    end
  end

  defp check_complete_ensures(ctx, {phase, state, _, _} = conf) do
    if not all_quiet?(conf) do
      :ok
    else
      case phase do
        :v2 ->
          check_ensures_pred(ctx.upgrade_cfg.ensures || ctx.spec.ensures, state)

        _ ->
          check_ensures_pred(ctx.spec.ensures, state)
      end
    end
  end

  defp check_ensures_pred(nil, _state), do: :ok

  defp check_ensures_pred(pred, state) do
    case Spec.eval_predicate(pred, state) do
      {:ok, true} -> :ok
      {:ok, false} -> {:fail, "ensures failed: #{pred.text}"}
      {:error, msg} -> {:fail, "ensures error (#{pred.text}): #{msg}"}
    end
  end

  # -- Private: trace formatting ----------------------------------------------

  defp build_violation(
         mod,
         upgrade_mod,
         trace,
         reason,
         final_state,
         states,
         transitions,
         eval_cache,
         reduction \\ :none
       ) do
    %{
      module: mod,
      upgrade_module: upgrade_mod,
      reason: reason,
      trace: trace,
      final_state: final_state,
      states: states,
      transitions: transitions,
      evaluated: eval_cache,
      reduction: reduction
    }
  end

  defp format_target_label(%{server_names: names}) when is_list(names) and names != [] do
    Enum.map_join(names, ", ", &Reader.format_module/1)
  end

  defp format_target_label(%{module: mod} = report) do
    case Map.get(report, :upgrade_module) do
      nil ->
        Reader.format_module(mod)

      ^mod ->
        "#{Reader.format_module(mod)} (upgrade)"

      mod2 ->
        "#{Reader.format_module(mod)} -> #{Reader.format_module(mod2)} (upgrade)"
    end
  end

  defp format_ctx_label(ctx) do
    format_target_label(%{module: ctx.lowered.module, upgrade_module: ctx.upgrade_mod})
  end

  defp visible_step?(%{kind: kind})
       when kind in [
              :init,
              :call,
              :cast,
              :info,
              :terminate,
              :code_change,
              :branch,
              :client_exit,
              :client_crash,
              :exit_signal,
              :client_error,
              :server_down,
              :server_exit,
              :deadlock,
              :call_out,
              :resume
            ],
       do: true

  defp visible_step?(_), do: false

  defp format_step(%{kind: :init, server: name} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{format_party(name)} init(#{format_val(step.arg)}) [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :call, server: name, origin: :server} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{format_party(name)} call #{format_val(step.message)} from #{format_party(step.from)} -> #{format_val(step.reply)} [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :call, server: name} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{step.client} call #{format_party(name)} #{format_val(step.message)} -> #{format_val(step.reply)} [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :cast, server: name, origin: :server} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{format_party(name)} cast #{format_val(step.message)} from #{format_party(step.from)} -> #{format_val(step.reply)} [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :cast, server: name} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{step.client} cast #{format_party(name)} #{format_val(step.message)} -> #{format_val(step.reply)} [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :info, server: name} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{format_party(step.client)} info #{format_party(name)} #{format_val(step.message)} -> #{format_val(step.reply)} [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :call_out, server: name} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{format_party(name)} #{step.verb} #{format_val(step.message)} calls #{format_party(step.target)} #{format_val(step.call)} [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :resume, server: name} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{format_party(name)} resumes #{format_val(step.message)} -> #{format_val(step.reply)} [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :deadlock, detail: detail}, idx) do
    ["  #{idx}. #{detail}"]
  end

  defp format_step(%{kind: :info} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{step.client} info #{format_val(step.message)} -> #{format_val(step.reply)} [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :init, arg: arg, state: state, clause: clause} = step, idx) do
    with_effects(
      [
        "  #{idx}. init(#{format_val(arg)}) [#{format_loc(clause)}]",
        "     state: #{format_val(state)}"
      ],
      step
    )
  end

  defp format_step(
         %{kind: :call, client: client, message: msg, reply: reply, state: state, clause: clause} =
           step,
         idx
       ) do
    with_effects(
      [
        "  #{idx}. #{client} call #{format_val(msg)} -> #{format_val(reply)} [#{format_loc(clause)}]",
        "     state: #{format_val(state)}"
      ],
      step
    )
  end

  defp format_step(
         %{kind: :cast, client: client, message: msg, reply: reply, state: state, clause: clause} =
           step,
         idx
       ) do
    with_effects(
      [
        "  #{idx}. #{client} cast #{format_val(msg)} -> #{format_val(reply)} [#{format_loc(clause)}]",
        "     state: #{format_val(state)}"
      ],
      step
    )
  end

  defp format_step(
         %{kind: :code_change, old_vsn: old_vsn, extra: extra, state: state, clause: clause},
         idx
       ) do
    [
      "  #{idx}. code_change(#{format_val(old_vsn)}, state, #{format_val(extra)}) [#{format_loc(clause)}]",
      "     state: #{format_val(state)}"
    ]
  end

  defp format_step(%{kind: :branch, client: client, choice: choice}, idx) do
    ["  #{idx}. #{client} branch #{choice}"]
  end

  defp format_step(%{kind: :client_error, client: client, state: state}, idx) do
    [
      "  #{idx}. #{client} client step error",
      "     state: #{format_val(state)}"
    ]
  end

  defp format_step(%{kind: :server_down, server: server, state: state}, idx) do
    [
      "  #{idx}. #{format_party(server)} is down",
      "     state: #{format_val(state)}"
    ]
  end

  defp format_step(%{kind: :server_exit, server: server, reason: reason, state: state}, idx) do
    [
      "  #{idx}. #{format_party(server)} exited (#{format_val(reason)})",
      "     state: #{format_val(state)}"
    ]
  end

  defp format_step(%{kind: :terminate, server: name} = step, idx) do
    with_effects(
      [
        "  #{idx}. #{format_party(name)} terminate(#{format_val(step.reason)}) [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :terminate} = step, idx) do
    with_effects(
      [
        "  #{idx}. terminate(#{format_val(step.reason)}) [#{format_loc(step.clause)}]",
        "     state: #{format_val(step.state)}"
      ],
      step
    )
  end

  defp format_step(%{kind: :client_exit, client: client, reason: reason}, idx) do
    ["  #{idx}. #{client} exit(#{format_val(reason)})"]
  end

  defp format_step(%{kind: :client_crash, client: client, reason: reason}, idx) do
    ["  #{idx}. #{client} crash(#{format_val(reason)})"]
  end

  defp format_step(%{kind: :exit_signal, client: client, server: name, reason: reason}, idx) do
    ["  #{idx}. #{client} exit_signal #{format_party(name)} #{format_val(reason)}"]
  end

  defp format_step(%{kind: :exit_signal, client: client, reason: reason}, idx) do
    ["  #{idx}. #{client} exit_signal #{format_val(reason)}"]
  end

  defp with_effects(lines, step) do
    case Map.get(step, :effects) do
      list when is_list(list) and list != [] ->
        lines ++ ["     effects: #{format_effects(list)}"]

      _ ->
        lines
    end
  end

  defp format_effects(list) do
    Enum.map_join(list, ", ", &format_effect/1)
  end

  defp format_effect({:cast, dest, msg}), do: "cast #{format_dest(dest)} #{format_val(msg)}"
  defp format_effect({:send, dest, msg}), do: "send #{format_dest(dest)} #{format_val(msg)}"

  defp format_effect({:send_after, dest, msg, _time}),
    do: "send_after #{format_dest(dest)} #{format_val(msg)}"

  defp format_effect({:monitor, dest, ref}),
    do: "monitor #{format_dest(dest)} -> #{format_val(ref)}"

  defp format_effect({:demonitor, ref, []}), do: "demonitor #{format_val(ref)}"

  defp format_effect({:demonitor, ref, opts}),
    do: "demonitor #{format_val(ref)} #{format_val(opts)}"

  defp format_effect({:link, dest}), do: "link #{format_dest(dest)}"
  defp format_effect({:unlink, dest}), do: "unlink #{format_dest(dest)}"
  defp format_effect({:trap_exit, val}), do: "trap_exit #{val}"
  defp format_effect({:exit1, reason}), do: "exit #{format_val(reason)}"

  defp format_effect({:exit2, dest, reason}),
    do: "exit #{format_dest(dest)} #{format_val(reason)}"

  defp format_effect(other), do: inspect(other, charlists: :as_lists)

  defp format_party(name) when is_binary(name), do: name
  defp format_party({:muro_pid, {:client, cname}}), do: to_string(cname)
  defp format_party({:muro_pid, name}) when is_atom(name), do: Reader.format_module(name)
  defp format_party(name) when is_atom(name), do: Reader.format_module(name)
  defp format_party(other), do: inspect(other, charlists: :as_lists)

  defp format_dest({:muro_pid, {:client, cname}}), do: to_string(cname)
  defp format_dest({:muro_pid, name}), do: Reader.format_module(name)
  defp format_dest(name) when is_atom(name), do: Reader.format_module(name)
  defp format_dest(other), do: inspect(other, charlists: :as_lists)

  defp format_loc(%{file: file, line: line}) when is_binary(file) and is_integer(line) do
    "#{file}:#{line}"
  end

  defp format_loc(_), do: "no matching clause"

  defp format_val({:beam_error, msg}), do: "error(#{msg})"
  defp format_val(val), do: inspect(val, charlists: :as_lists)
end
