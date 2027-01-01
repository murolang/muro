defmodule Muro.Beam.World do
  @moduledoc """
  Bounded breadth-first explorer for one or more OTP servers.

  Lowered callbacks stay pure. Sends, casts, `send_after`, suspending
  `GenServer.call`s, and process primitives (`monitor`, `demonitor`, `link`,
  `unlink`, `process_flag(:trap_exit, ...)`, `exit/1`, `exit/2`, `whereis`,
  `is_process_alive`) come back as data (`effects`, `suspend`, and `op`) and
  this module turns them into OTP mailbox and signal transitions. A call inside
  a callback blocks that server until the reply, so a call cycle is a deadlock.
  Timers are messages that may arrive at any later point. An integer timeout
  (including 0) arms a `:timeout` info only while that server's mailbox is
  empty. `:infinity` and `:hibernate` do not. Pending timers, `:DOWN` messages,
  and trapped `{:EXIT, ...}` messages are delivered before a run is complete,
  so `ensures` is not checked while any of them is still outstanding.
  """

  alias Muro.Beam.{Lower, Reader, Reduction, Spec}

  @default_max_states 100_000

  @doc """
  Explore one lowered server. The registered name is the module atom, which is
  also what `self/0` lowers to.
  """
  def check(lowered, spec, opts \\ []) when is_map(lowered) and is_map(spec) do
    with :ok <- check_module_match(lowered, spec) do
      entry = %{
        name: lowered.module,
        module: lowered.module,
        init: spec.init,
        lowered: lowered,
        may_crash: Map.get(spec, :may_crash, false)
      }

      do_check([entry], spec, opts, :single)
    end
  end

  @doc """
  Explore `spec.servers`. `books` maps each server module atom to its lowered book.
  The same book may be shared by several names.
  """
  def check_multi(books, spec, opts \\ []) when is_map(books) and is_map(spec) do
    case materialize(books, spec) do
      {:ok, entries} -> do_check(entries, spec, opts, :multi)
      {:error, _} = err -> err
    end
  end

  defp materialize(books, spec) do
    file = Map.get(spec, :file, "spec")

    Enum.reduce_while(spec.servers, {:ok, []}, fn srv, {:ok, acc} ->
      case Map.fetch(books, srv.module) do
        {:ok, lowered} ->
          entry = %{
            name: srv.name,
            module: srv.module,
            init: srv.init,
            lowered: lowered,
            may_crash: Map.get(srv, :may_crash, false)
          }

          {:cont, {:ok, acc ++ [entry]}}

        :error ->
          {:halt,
           {:error,
            "#{file}: spec names module #{Reader.format_module(srv.module)}, which was not loaded"}}
      end
    end)
  end

  defp check_module_match(_lowered, %{module: nil}), do: :ok
  defp check_module_match(%{module: mod}, %{module: mod}), do: :ok

  defp check_module_match(%{module: loaded}, %{module: wanted, file: file}) do
    {:error,
     "#{file}: spec names module #{Reader.format_module(wanted)}, but loaded BEAM module is #{Reader.format_module(loaded)}"}
  end

  defp check_module_match(%{module: loaded}, %{module: wanted}) do
    {:error,
     "spec names module #{Reader.format_module(wanted)}, but loaded BEAM module is #{Reader.format_module(loaded)}"}
  end

  defp do_check(entries, spec, opts, mode) do
    with {:ok, reduction_mode} <- Reduction.parse_mode(Keyword.get(opts, :reduction, :auto)) do
      do_check_with_mode(entries, spec, opts, mode, reduction_mode)
    end
  end

  defp do_check_with_mode(entries, spec, opts, mode, reduction_mode) do
    fuel = Keyword.get(opts, :fuel, Lower.default_fuel())
    max_states = Keyword.get(opts, :max_states, @default_max_states)
    names = Enum.map(entries, & &1.name)
    first = hd(entries)

    client_names = spec.clients |> Enum.map(& &1.name) |> List.to_tuple()

    client_index =
      spec.clients
      |> Enum.with_index()
      |> Map.new(fn {%{name: cname}, idx} -> {cname, idx} end)

    clients =
      spec.clients
      |> Enum.map(fn %{steps: steps} -> client_ready_or_done(steps, :none) end)
      |> List.to_tuple()

    srvs =
      Map.new(entries, fn e ->
        {e.name,
         %{
           state: nil,
           mb: [],
           status: :ready,
           timeout: nil,
           alive: false,
           booted: false,
           trap_exit: false
         }}
      end)

    books = Map.new(entries, fn e -> {e.name, e.lowered} end)
    identity_safe_info = Reduction.client_symmetry_groups(spec, books)

    sym_groups =
      if Reduction.use_symmetry?(reduction_mode), do: identity_safe_info.groups, else: []

    por_loop? = Reduction.use_por?(reduction_mode) and is_nil(identity_safe_info.fallback)

    ctx = %{
      mode: mode,
      module: first.module,
      server_names: if(mode == :multi, do: names, else: nil),
      order: names,
      books: books,
      may_crash: Map.new(entries, fn e -> {e.name, e.may_crash} end),
      entries: entries,
      spec: spec,
      client_names: client_names,
      client_index: client_index,
      fuel: fuel,
      max_states: max_states,
      sym_groups: sym_groups,
      por_loop?: por_loop?,
      init_steps: []
    }

    conf0 =
      canon(%{srvs: srvs, clients: clients, timers: [], monitors: [], links: [], next_ref: 1})

    case boot(ctx, conf0, entries, [], %{}) do
      {:error, _} = err ->
        err

      {:violation, reason, steps, state, cache} ->
        violation(ctx, steps, reason, state, 1, 0, cache)

      {:ok, conf, steps, cache} ->
        ctx = %{ctx | init_steps: steps}

        case check_ensures(ctx, conf) do
          {:fail, reason} ->
            violation(ctx, steps, reason, public_state(ctx, conf), 1, 0, cache)

          :ok ->
            if quiet?(conf) do
              {:ok, ok_report(ctx, 1, 0, cache)}
            else
              conf = canon(conf)
              {init_key, _} = Reduction.canon_world(conf, ctx.order, ctx.sym_groups)
              queue = :queue.in({conf, []}, :queue.new())
              visited = MapSet.new([init_key])
              stats = %{sym_used?: false, por_used?: false}
              bfs(ctx, queue, visited, 0, cache, stats)
            end
        end
    end
  end

  defp boot(_ctx, conf, [], steps, cache), do: {:ok, canon(conf), Enum.reverse(steps), cache}

  defp boot(ctx, conf, [entry | rest], steps, cache) do
    case eval_cb(ctx, entry.name, :init, entry.init, nil, nil, cache) do
      {:error, msg} ->
        {:error, msg}

      {:ok, res, cache1} ->
        boot_srv = %{
          state: nil,
          mb: [],
          status: :ready,
          timeout: nil,
          alive: true,
          booted: true,
          trap_exit: false
        }

        conf_pre = put_srv(conf, entry.name, boot_srv)

        case run_step_loop(ctx, conf_pre, entry.name, :init, res, [], [], cache1) do
          {:error, msg} ->
            {:error, msg}

          {:suspend, _sus, _extra_steps, _conf1, _fx, clause, _cache2} ->
            file = clause_file(clause, ctx.books[entry.name].file)
            {:error, "#{file}: GenServer.call/2 inside init/1 is not supported"}

          {:beam_error, err, extra_steps, conf1, fx, clause, cache2} ->
            conf2 =
              update_srv(conf1, entry.name, fn s ->
                %{s | state: {:beam_error, err}, alive: false, booted: true}
              end)

            step = init_step(ctx, conf2, entry, clause, fx)

            {:violation, "init/1 raised #{err}", Enum.reverse([step | steps]) ++ extra_steps,
             public_state(ctx, conf2), cache2}

          {:self_exit, reason, _run_term?, extra_steps, conf1, fx, clause, cache2} ->
            conf2 =
              update_srv(conf1, entry.name, fn s ->
                %{s | alive: false, booted: true}
              end)

            step = init_step(ctx, conf2, entry, clause, fx)

            {:violation, "init/1 exited (#{format_val(reason)})",
             Enum.reverse([step | steps]) ++ extra_steps, public_state(ctx, conf2), cache2}

          {:op_violation, reason, extra_steps, state, conf1, fx, clause, cache2} ->
            step = init_step(ctx, conf1, entry, clause, fx)
            {:violation, reason, Enum.reverse([step | steps]) ++ extra_steps, state, cache2}

          {:killed_mid_callback, reason, extra_steps, conf1, fx, clause, cache2} ->
            step = init_step(ctx, conf1, entry, clause, fx)

            {:violation, "init/1 exited (#{format_val(reason)})",
             Enum.reverse([step | steps]) ++ extra_steps, public_state(ctx, conf1), cache2}

          {:fx_violation, reason, res, extra_steps, conf1, fx, clause, cache2} ->
            conf2 =
              case res.value do
                {:ok, st} -> replace_state(conf1, entry.name, st)
                _ -> conf1
              end

            step = init_step(ctx, conf2, entry, clause, fx)

            {:violation, reason, Enum.reverse([step | steps]) ++ extra_steps,
             public_state(ctx, conf2), cache2}

          {:done, {:ok, state}, extra_steps, conf1, fx, clause, cache2} ->
            conf2 = replace_state(conf1, entry.name, state)
            step = init_step(ctx, conf2, entry, clause, fx)
            next_steps = Enum.reverse(extra_steps) ++ [step | steps]

            # A multi-server invariant can name every server, so it runs
            # only after the last init. A state of `nil` is a real state.
            case invariant_after_init(ctx, conf2, rest) do
              :ok ->
                boot(ctx, conf2, rest, next_steps, cache2)

              {:fail, reason} ->
                {:violation, reason, Enum.reverse(next_steps), public_state(ctx, conf2), cache2}
            end

          {:done, other, _extra_steps, _conf1, _fx, _clause, _cache2} ->
            {:error,
             "#{ctx.books[entry.name].file}: #{Reader.format_module(entry.module)}:init/1 returned unexpected value #{inspect(other)}"}
        end
    end
  end

  defp invariant_after_init(_ctx, _conf, rest) when rest != [], do: :ok

  defp invariant_after_init(ctx, conf, []) do
    check_pred(ctx.spec.invariant, public_state(ctx, conf), "invariant")
  end

  defp init_step(ctx, conf, entry, clause, effects) do
    base = %{
      kind: :init,
      arg: entry.init,
      state: public_state(ctx, conf),
      clause: clause,
      effects: effects
    }

    if ctx.mode == :multi, do: Map.put(base, :server, entry.name), else: base
  end

  defp bfs(ctx, queue, visited, transitions, cache, stats) do
    case :queue.out(queue) do
      {:empty, _} ->
        {:ok,
         ok_report(
           ctx,
           MapSet.size(visited),
           transitions,
           cache,
           Reduction.report_tag(stats.sym_used?, stats.por_used?)
         )}

      {{:value, {conf, rev_trace}}, queue1} ->
        case expand(ctx, conf, visited, cache, stats) do
          {:error, msg} ->
            {:error, msg}

          {:violation, reason, bad_steps, state, cache1, stats1} ->
            extra = if is_list(bad_steps), do: bad_steps, else: [bad_steps]
            full = ctx.init_steps ++ Enum.reverse(rev_trace) ++ extra

            violation(
              ctx,
              full,
              reason,
              state,
              MapSet.size(visited),
              transitions + 1,
              cache1,
              Reduction.report_tag(stats1.sym_used?, stats1.por_used?)
            )

          {:deadlock, reason, step, state, cache1, stats1} ->
            full = ctx.init_steps ++ Enum.reverse(rev_trace) ++ [step]

            violation(
              ctx,
              full,
              reason,
              state,
              MapSet.size(visited),
              transitions,
              cache1,
              Reduction.report_tag(stats1.sym_used?, stats1.por_used?)
            )

          {:ok, nexts, cache1, stats1} ->
            enqueue_nexts(ctx, nexts, rev_trace, queue1, visited, transitions, cache1, stats1)
        end
    end
  end

  defp enqueue_nexts(ctx, [], _rev, queue, visited, transitions, cache, stats) do
    bfs(ctx, queue, visited, transitions, cache, stats)
  end

  defp enqueue_nexts(
         ctx,
         [{conf, step_or_steps} | rest],
         rev,
         queue,
         visited,
         transitions,
         cache,
         stats
       ) do
    transitions1 = transitions + 1
    next_rev = push_trace_steps(rev, step_or_steps)

    case check_ensures(ctx, conf) do
      {:fail, reason} ->
        {canon_key, _} = Reduction.canon_world(conf, ctx.order, ctx.sym_groups)
        full = ctx.init_steps ++ Enum.reverse(next_rev)

        violation(
          ctx,
          full,
          reason,
          public_state(ctx, conf),
          MapSet.size(visited) + if(MapSet.member?(visited, canon_key), do: 0, else: 1),
          transitions1,
          cache,
          Reduction.report_tag(stats.sym_used?, stats.por_used?)
        )

      :ok ->
        {canon_key, permuted?} = Reduction.canon_world(conf, ctx.order, ctx.sym_groups)

        if MapSet.member?(visited, canon_key) do
          stats1 = if permuted?, do: %{stats | sym_used?: true}, else: stats
          enqueue_nexts(ctx, rest, rev, queue, visited, transitions1, cache, stats1)
        else
          if MapSet.size(visited) >= ctx.max_states do
            {:error,
             "beam #{label(ctx)}: more than #{ctx.max_states} reachable states (raise --max-states; this is not acceptance)"}
          else
            visited1 = MapSet.put(visited, canon_key)
            queue1 = :queue.in({conf, next_rev}, queue)
            enqueue_nexts(ctx, rest, rev, queue1, visited1, transitions1, cache, stats)
          end
        end
    end
  end

  defp push_trace_steps(rev, steps) when is_list(steps) do
    Enum.reduce(steps, rev, fn step, acc -> push_trace_steps(acc, step) end)
  end

  defp push_trace_steps(rev, %{kind: :local}), do: rev
  defp push_trace_steps(rev, step), do: [step | rev]

  defp expand(ctx, conf, visited, cache, stats) do
    case wait_cycle(conf) do
      edges when is_list(edges) ->
        reason = format_deadlock(edges)
        state = public_state(ctx, conf)
        {:deadlock, reason, %{kind: :deadlock, detail: reason, state: state}, state, cache, stats}

      nil ->
        case try_world_por_loop(ctx, conf, visited, stats) do
          {:ample, nexts, stats1} ->
            {:ok, nexts, cache, stats1}

          :full ->
            case expand_clients(ctx, conf, cache, stats) do
              {:ok, client_nexts, cache1, stats1} ->
                with {:ok, timer_nexts} <- expand_timers(ctx, conf),
                     {:ok, server_nexts, cache2} <- expand_servers(ctx, conf, cache1) do
                  nexts = client_nexts ++ timer_nexts ++ server_nexts

                  if nexts == [] and not quiet?(conf) do
                    reason = deadlock_reason(conf)
                    state = public_state(ctx, conf)

                    {:deadlock, reason, %{kind: :deadlock, detail: reason, state: state}, state,
                     cache2, stats1}
                  else
                    {:ok, nexts, cache2, stats1}
                  end
                else
                  {:violation, reason, step, state} ->
                    {:violation, reason, step, state, cache1, stats1}

                  {:violation, reason, step, state, cache2} ->
                    {:violation, reason, step, state, cache2, stats1}

                  {:error, _} = err ->
                    err
                end

              {:violation, _, _, _, _, _} = viol ->
                viol

              {:error, _} = err ->
                err
            end
        end
    end
  end

  defp try_world_por_loop(%{por_loop?: true} = ctx, conf, visited, stats) do
    if conf.links == [] and not any_dead_blocked?(conf) do
      {indices, pruned?} = Reduction.expandable_clients_world(conf, ctx.order, ctx.sym_groups)

      case Enum.find(indices, fn idx ->
             match?({:ready, [{:loop, _} | _], _}, elem(conf.clients, idx))
           end) do
        nil ->
          :full

        idx ->
          {:ready, [{:loop, body} | _rest], last_reply} = elem(conf.clients, idx)
          cname = elem(ctx.client_names, idx)
          c_cont = client_ready_or_done(body ++ [{:loop, body}], last_reply)
          next_conf = canon(put_client(conf, idx, c_cont))
          {next_key, _} = Reduction.canon_world(next_conf, ctx.order, ctx.sym_groups)

          # BFS cycle proviso (C3): only reduce when the singleton successor is fresh.
          if MapSet.member?(visited, next_key) do
            :full
          else
            other_moves? =
              length(indices) > 1 or conf.timers != [] or any_server_ready_work?(conf)

            stats1 =
              stats
              |> then(fn s -> if pruned?, do: %{s | sym_used?: true}, else: s end)
              |> then(fn s -> if other_moves?, do: %{s | por_used?: true}, else: s end)

            {:ample, [{next_conf, %{kind: :loop, client: cname}}], stats1}
          end
      end
    else
      :full
    end
  end

  defp try_world_por_loop(_ctx, _conf, _visited, _stats), do: :full

  defp any_dead_blocked?(conf) do
    Enum.any?(conf.srvs, fn {_name, srv} -> not srv.alive and blocked_call?(conf, srv.mb) end)
  end

  defp any_server_ready_work?(conf) do
    Enum.any?(conf.srvs, fn {_name, srv} ->
      srv.alive and
        (match?({:resume, _}, srv.status) or
           (srv.status == :ready and (srv.mb != [] or srv.timeout == :pending)))
    end)
  end

  # -- Clients ----------------------------------------------------------------

  defp expand_clients(ctx, conf, cache, stats) do
    {indices, pruned?} = Reduction.expandable_clients_world(conf, ctx.order, ctx.sym_groups)
    stats1 = if pruned?, do: %{stats | sym_used?: true}, else: stats

    Enum.reduce_while(indices, {:ok, [], cache, stats1}, fn idx, {:ok, acc, cache, st} ->
      {:ready, [step | rest], last_reply} = elem(conf.clients, idx)
      cname = elem(ctx.client_names, idx)

      case step_client(ctx, conf, idx, cname, step, rest, last_reply, cache) do
        {:ok, nexts, cache1} -> {:cont, {:ok, acc ++ nexts, cache1, st}}
        {:violation, r, bad, s, cache1} -> {:halt, {:violation, r, bad, s, cache1, st}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp step_client(ctx, conf, idx, cname, {:cast, msg}, rest, last_reply, cache) do
    enqueue_client(ctx, conf, idx, cname, :cast, nil, msg, rest, last_reply, nil, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:cast, server, msg}, rest, last_reply, cache) do
    enqueue_client(ctx, conf, idx, cname, :cast, server, msg, rest, last_reply, nil, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:info, msg}, rest, last_reply, cache) do
    enqueue_client(ctx, conf, idx, cname, :info, nil, msg, rest, last_reply, nil, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:info, server, msg}, rest, last_reply, cache) do
    enqueue_client(ctx, conf, idx, cname, :info, server, msg, rest, last_reply, nil, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:call, msg, opts}, rest, _last, cache) do
    enqueue_client(ctx, conf, idx, cname, :call, nil, msg, rest, :none, opts, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:call, server, msg, opts}, rest, _last, cache) do
    enqueue_client(ctx, conf, idx, cname, :call, server, msg, rest, :none, opts, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:client_exit, reason}, _rest, _last, cache) do
    step_client_terminate(ctx, conf, idx, cname, :client_exit, reason, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:client_crash, reason}, _rest, _last, cache) do
    step_client_terminate(ctx, conf, idx, cname, :client_crash, reason, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:exit_signal, reason}, rest, last_reply, cache) do
    step_client_exit_signal(ctx, conf, idx, cname, nil, reason, rest, last_reply, cache)
  end

  defp step_client(ctx, conf, idx, cname, {:exit_signal, server, reason}, rest, last_reply, cache) do
    step_client_exit_signal(ctx, conf, idx, cname, server, reason, rest, last_reply, cache)
  end

  defp step_client(_ctx, conf, idx, cname, {:branch, left, right}, rest, last_reply, cache) do
    c1 = client_ready_or_done(left ++ rest, last_reply)
    c2 = client_ready_or_done(right ++ rest, last_reply)

    n1 = {canon(put_client(conf, idx, c1)), %{kind: :branch, client: cname, choice: 1}}
    n2 = {canon(put_client(conf, idx, c2)), %{kind: :branch, client: cname, choice: 2}}
    {:ok, [n1, n2], cache}
  end

  defp step_client(
         ctx,
         conf,
         idx,
         cname,
         {:if_reply, pat, _text, then_s, else_s},
         rest,
         last,
         cache
       ) do
    case last do
      :none ->
        state = public_state(ctx, conf)

        {:violation, "client #{cname} used if_reply before any call",
         %{kind: :client_error, client: cname, state: state}, state, cache}

      {:ok, reply} ->
        chosen =
          case Spec.match_pattern(pat, reply) do
            {:ok, _} -> then_s ++ rest
            :nomatch -> else_s ++ rest
          end

        c_next = client_ready_or_done(chosen, last)
        {:ok, [{canon(put_client(conf, idx, c_next)), %{kind: :local}}], cache}
    end
  end

  defp step_client(_ctx, conf, idx, cname, {:repeat, body}, rest, last_reply, cache) do
    c_cont = client_ready_or_done(body ++ [{:repeat, body} | rest], last_reply)
    c_stop = client_ready_or_done(rest, last_reply)

    n1 =
      {canon(put_client(conf, idx, c_cont)), %{kind: :repeat, client: cname, choice: :continue}}

    n2 =
      {canon(put_client(conf, idx, c_stop)), %{kind: :repeat, client: cname, choice: :stop}}

    {:ok, [n1, n2], cache}
  end

  defp step_client(_ctx, conf, idx, cname, {:loop, body}, _rest, last_reply, cache) do
    c_cont = client_ready_or_done(body ++ [{:loop, body}], last_reply)
    {:ok, [{canon(put_client(conf, idx, c_cont)), %{kind: :loop, client: cname}}], cache}
  end

  defp step_client(ctx, conf, idx, cname, {:case_reply, clauses}, rest, last, cache) do
    case last do
      :none ->
        state = public_state(ctx, conf)

        {:violation, "client #{cname} used case_reply before any call",
         %{kind: :client_error, client: cname, state: state}, state, cache}

      {:ok, reply} ->
        case find_reply_branch(clauses, reply) do
          {:ok, branch} ->
            c_next = client_ready_or_done(branch ++ rest, last)
            {:ok, [{canon(put_client(conf, idx, c_next)), %{kind: :local}}], cache}

          :nomatch ->
            state = public_state(ctx, conf)

            {:violation,
             "reply #{format_val(reply)} for client #{cname} matched no case_reply branch",
             %{kind: :client_error, client: cname, state: state}, state, cache}
        end
    end
  end

  defp step_client_terminate(ctx, conf, idx, cname, kind, reason, cache) do
    pid = client_pid(ctx, idx)
    conf1 = put_client(conf, idx, {:dead, [], :none})

    case propagate_death(ctx, conf1, pid, reason, cache) do
      {:error, msg} ->
        {:error, msg}

      {:violation, vreason, extra_steps, state, cache1} ->
        step = %{kind: kind, client: cname, reason: reason, state: state}
        {:violation, vreason, [step | extra_steps], state, cache1}

      {:ok, conf2, extra_steps, cache1} ->
        conf2 = canon(conf2)
        state = public_state(ctx, conf2)
        step = %{kind: kind, client: cname, reason: reason, state: state}
        steps = [step | extra_steps]

        case check_pred(ctx.spec.invariant, state, "invariant") do
          :ok -> {:ok, [{conf2, steps}], cache1}
          {:fail, vreason} -> {:violation, vreason, steps, state, cache1}
        end
    end
  end

  defp step_client_exit_signal(ctx, conf, idx, cname, server, reason, rest, last_reply, cache) do
    case resolve_signal_target(ctx, conf, server) do
      {:error, vreason} ->
        state = public_state(ctx, conf)

        {:violation, vreason, %{kind: :client_error, client: cname, state: state}, state, cache}

      {:ok, target_name} ->
        from_pid = client_pid(ctx, idx)
        target_pid = {:muro_pid, target_name}
        conf1 = put_client(conf, idx, client_ready_or_done(rest, last_reply))

        case deliver_signals(ctx, conf1, [{from_pid, target_pid, reason, reason == :kill}], cache) do
          {:error, msg} ->
            {:error, msg}

          {:violation, vreason, extra_steps, state, cache1} ->
            step = exit_signal_step(ctx, cname, target_name, reason, state)
            {:violation, vreason, [step | extra_steps], state, cache1}

          {:ok, conf2, extra_steps, cache1} ->
            conf2 = canon(conf2)
            state = public_state(ctx, conf2)
            step = exit_signal_step(ctx, cname, target_name, reason, state)
            steps = [step | extra_steps]

            case check_pred(ctx.spec.invariant, state, "invariant") do
              :ok -> {:ok, [{conf2, steps}], cache1}
              {:fail, vreason} -> {:violation, vreason, steps, state, cache1}
            end
        end
    end
  end

  defp exit_signal_step(ctx, cname, target_name, reason, state) do
    base = %{kind: :exit_signal, client: cname, reason: reason, state: state}
    if ctx.mode == :multi, do: Map.put(base, :server, target_name), else: base
  end

  defp resolve_signal_target(ctx, _conf, nil) do
    if ctx.mode == :single do
      {:ok, hd(ctx.order)}
    else
      {:error, "name the server"}
    end
  end

  defp resolve_signal_target(_ctx, conf, server) when is_atom(server) do
    if Map.has_key?(conf.srvs, server) do
      {:ok, server}
    else
      {:error, "no server registered as #{inspect(server)}"}
    end
  end

  defp resolve_signal_target(_ctx, _conf, other) do
    {:error, "no server registered as #{inspect(other)}"}
  end

  defp enqueue_client(ctx, conf, idx, cname, kind, server, msg, rest, last_reply, opts, cache) do
    case resolve_target(ctx, conf, server) do
      {:ok, name} ->
        mail = {kind, {:client, idx}, msg}

        conf1 =
          conf
          |> update_srv(name, fn srv -> %{srv | mb: srv.mb ++ [mail], timeout: nil} end)
          |> put_client(idx, client_after_send(kind, rest, last_reply, opts))
          |> canon()

        step =
          case kind do
            :call -> %{kind: :enqueue_call, client: cname, server: name, message: msg}
            :cast -> %{kind: :enqueue_cast, client: cname, server: name, message: msg}
            :info -> %{kind: :enqueue_info, client: cname, server: name, message: msg}
          end

        {:ok, [{conf1, step}], cache}

      {:error, reason} ->
        if ((kind == :call and opts) && not is_nil(opts.expect_exit)) and
             down_server_target?(ctx, conf, server) do
          case Spec.match_pattern(opts.expect_exit, :noproc) do
            {:ok, _} ->
              conf1 =
                conf
                |> put_client(idx, client_ready_or_done(rest, :none))
                |> canon()

              {:ok, [{conf1, %{kind: :local}}], cache}

            :nomatch ->
              state = public_state(ctx, conf)

              {:violation,
               "call exit mismatch for client #{cname}: expected #{opts.expect_exit_text}, got :noproc",
               %{kind: :client_error, client: cname, state: state}, state, cache}
          end
        else
          state = public_state(ctx, conf)

          {:violation, reason, %{kind: :client_error, client: cname, state: state}, state, cache}
        end
    end
  end

  defp down_server_target?(ctx, conf, server) do
    name = if is_nil(server) and ctx.mode == :single, do: hd(ctx.order), else: server

    case Map.get(conf.srvs, name) do
      %{booted: true, alive: false} -> true
      _ -> false
    end
  end

  defp client_after_send(:call, rest, _last, opts) do
    {{:waiting, opts.expect, opts.expect_text, Map.get(opts, :expect_exit),
      Map.get(opts, :expect_exit_text)}, rest, :none}
  end

  defp client_after_send(_kind, rest, last_reply, _opts) do
    client_ready_or_done(rest, last_reply)
  end

  # -- Timers -----------------------------------------------------------------

  defp expand_timers(ctx, conf) do
    conf.timers
    |> Enum.with_index()
    |> Enum.reduce_while({:ok, []}, fn {{dest, msg}, idx}, {:ok, acc} ->
      case deliver_timer(ctx, conf, dest, msg, idx) do
        {:ok, next} -> {:cont, {:ok, acc ++ [next]}}
        {:violation, _, _, _} = err -> {:halt, err}
      end
    end)
  end

  defp deliver_timer(ctx, conf, dest, msg, idx) do
    case resolve_dest(conf.srvs, dest) do
      {:ok, name} ->
        timers = List.delete_at(conf.timers, idx)

        conf1 =
          %{conf | timers: timers}
          |> update_srv(name, fn srv ->
            %{srv | mb: srv.mb ++ [{:info, :timer, msg}], timeout: nil}
          end)
          |> canon()

        {:ok, {conf1, %{kind: :deliver_timer, server: name, message: msg}}}

      {:error, reason} ->
        state = public_state(ctx, conf)
        {:violation, reason, %{kind: :client_error, client: "timer", state: state}, state}
    end
  end

  # -- Servers ----------------------------------------------------------------

  defp expand_servers(ctx, conf, cache) do
    Enum.reduce_while(ctx.order, {:ok, [], cache}, fn name, {:ok, acc, cache} ->
      case server_moves(ctx, conf, name, cache) do
        {:ok, nexts, cache1} ->
          {:cont, {:ok, acc ++ nexts, cache1}}

        {:violation, reason, step, state, cache1} ->
          {:halt, {:violation, reason, step, state, cache1}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, nexts, cache} -> {:ok, nexts, cache}
      other -> other
    end
  end

  defp server_moves(ctx, conf, name, cache) do
    srv = conf.srvs[name]

    cond do
      # Mail queued while the server was alive stays in the mailbox after stop/exit.
      # OTP discards residual cast or info. A leftover call from a live caller
      # that did not expect exit stays a refusal.
      not srv.alive and blocked_call?(conf, srv.mb) ->
        state = public_state(ctx, conf)

        {:violation, "server #{party(name)} is down",
         %{kind: :server_down, server: party(name), state: state}, state, cache}

      not srv.alive ->
        {:ok, [], cache}

      match?({:resume, _}, srv.status) ->
        {:resume, w} = srv.status
        srv1 = %{srv | status: :ready, timeout: nil}
        run_resume(ctx, put_srv(conf, name, srv1), name, w, cache)

      srv.status == :ready and srv.mb != [] ->
        [mail | tail] = srv.mb
        srv1 = %{srv | mb: tail, timeout: nil}
        run_mail(ctx, put_srv(conf, name, srv1), name, mail, cache)

      srv.status == :ready and srv.mb == [] and srv.timeout == :pending ->
        srv1 = %{srv | timeout: nil}
        run_mail(ctx, put_srv(conf, name, srv1), name, {:info, :timeout, :timeout}, cache)

      true ->
        {:ok, [], cache}
    end
  end

  defp run_mail(ctx, conf, name, {kind, from, msg}, cache) do
    callback = callback_of(kind)
    caller_pid = if kind == :call, do: caller_pid_of(ctx, from), else: nil

    case eval_cb(ctx, name, kind, msg, conf.srvs[name].state, caller_pid, cache) do
      {:error, msg_err} ->
        if String.contains?(msg_err, "no handle_info/2") do
          state = public_state(ctx, conf)
          step = mail_step(ctx, conf, name, kind, from, msg, :error, nil, [], state)
          {:violation, "no handle_info/2", step, state, cache}
        else
          {:error, msg_err}
        end

      {:ok, res, cache1} ->
        outer = %{kind: kind, from: from, msg: msg, callback: callback}
        interpret(ctx, conf, name, outer, res, cache1, :mail)
    end
  end

  defp run_resume(ctx, conf, name, w, cache) do
    case eval_cont(ctx, name, w, cache) do
      {:error, msg} ->
        {:error, msg}

      {:ok, res, cache1} ->
        outer = %{kind: w.orig_kind, from: w.from, msg: w.orig_msg, callback: w.callback}
        interpret(ctx, conf, name, outer, res, cache1, :resume)
    end
  end

  defp interpret(ctx, conf, name, outer, res, cache, phase) do
    old_state = conf.srvs[name].state

    case run_step_loop(ctx, conf, name, outer.callback, res, [], [], cache) do
      {:error, msg} ->
        {:error, msg}

      {:suspend, sus, extra_steps, conf1, fx_acc, clause, cache1} ->
        suspend(ctx, conf1, name, outer, sus, fx_acc, clause, extra_steps, cache1, phase)

      {:op_violation, reason, extra_steps, state, conf1, fx_acc, clause, cache1} ->
        step = result_step(ctx, conf1, name, outer, :error, clause, fx_acc, state, phase)
        {:violation, reason, [step | extra_steps], state, cache1}

      {:fx_violation, reason, res, extra_steps, conf1, fx_acc, clause, cache1} ->
        case res.value do
          :suspend ->
            state = public_state(ctx, conf1)

            step =
              call_out_step(
                ctx,
                name,
                outer,
                clause,
                fx_acc,
                res.suspend,
                party_of(res.suspend.target),
                state
              )

            {:violation, reason, [step | extra_steps], state, cache1}

          val ->
            {reply_val, conf2} =
              case classify_partial_state(outer.callback, val) do
                {:ok, rep, st} -> {rep, replace_state(conf1, name, st)}
                :none -> {:error, conf1}
              end

            state = public_state(ctx, conf2)
            step = result_step(ctx, conf2, name, outer, reply_val, clause, fx_acc, state, phase)
            {:violation, reason, [step | extra_steps], state, cache1}
        end

      {:killed_mid_callback, reason, extra_steps, conf1, fx_acc, clause, cache1} ->
        # Self was killed during exit/2 to a linked peer (link cascade back to self).
        # terminate/2 does NOT run on link death.
        handle_abrupt_callback_exit(
          ctx,
          conf1,
          name,
          outer,
          reason,
          false,
          :exited,
          old_state,
          fx_acc,
          extra_steps,
          clause,
          cache1,
          phase,
          true
        )

      {:self_exit, reason, run_term?, extra_steps, conf1, fx_acc, clause, cache1} ->
        handle_abrupt_callback_exit(
          ctx,
          conf1,
          name,
          outer,
          reason,
          run_term?,
          :exited,
          old_state,
          fx_acc,
          extra_steps,
          clause,
          cache1,
          phase,
          false
        )

      {:beam_error, err, extra_steps, conf1, fx_acc, clause, cache1} ->
        if err != "unsupported_enumerable" and ctx.may_crash[name] do
          reason = String.to_atom(err)

          handle_abrupt_callback_exit(
            ctx,
            conf1,
            name,
            outer,
            reason,
            true,
            :crashed,
            old_state,
            fx_acc,
            extra_steps,
            clause,
            cache1,
            phase,
            false
          )
        else
          state = public_state(ctx, replace_state(conf1, name, {:beam_error, err}))

          step =
            result_step(ctx, conf1, name, outer, {:beam_error, err}, clause, fx_acc, state, phase)

          {:violation, raised_text(outer.callback, err, outer.msg), [step | extra_steps], state,
           cache1}
        end

      {:done, value, extra_steps, conf1, fx_acc, clause, cache1} ->
        case classify(outer.callback, value) do
          {:stop_noreply, reason, new_state} ->
            handle_abrupt_callback_exit(
              ctx,
              replace_state(conf1, name, new_state),
              name,
              outer,
              reason,
              true,
              :stopped,
              new_state,
              fx_acc,
              extra_steps,
              clause,
              cache1,
              phase,
              false
            )

          {:ok, reply, new_state, timeout_spec} ->
            finish(
              ctx,
              conf1,
              name,
              outer,
              clause,
              fx_acc,
              extra_steps,
              reply,
              new_state,
              timeout_spec,
              cache1,
              phase
            )

          {:error, msg} ->
            {:error, msg <> " on #{format_val(outer.msg)}"}
        end
    end
  end

  defp classify_partial_state(:handle_call, {:reply, rep, st}), do: {:ok, rep, st}
  defp classify_partial_state(:handle_call, {:reply, rep, st, _}), do: {:ok, rep, st}
  defp classify_partial_state(:handle_call, {:stop, _, rep, st}), do: {:ok, rep, st}
  defp classify_partial_state(:handle_call, {:stop, _, st}), do: {:ok, :no_reply, st}

  defp classify_partial_state(cb, {:noreply, st}) when cb in [:handle_cast, :handle_info],
    do: {:ok, :noreply, st}

  defp classify_partial_state(cb, {:noreply, st, _}) when cb in [:handle_cast, :handle_info],
    do: {:ok, :noreply, st}

  defp classify_partial_state(cb, {:stop, _, st}) when cb in [:handle_cast, :handle_info],
    do: {:ok, :noreply, st}

  defp classify_partial_state(_, _), do: :none

  defp suspend(ctx, conf, name, outer, sus, fx_acc, clause, extra_steps, cache, phase) do
    case resolve_dest(conf.srvs, sus.target) do
      {:refuse, reason} ->
        {:error, format_clause_refusal(ctx, name, clause, reason)}

      {:error, reason} ->
        if ctx.may_crash[name] and down_dest?(conf.srvs, sus.target) do
          handle_abrupt_callback_exit(
            ctx,
            conf,
            name,
            outer,
            :noproc,
            true,
            :crashed,
            conf.srvs[name].state,
            fx_acc,
            extra_steps,
            clause,
            cache,
            phase,
            false
          )
        else
          state = public_state(ctx, conf)
          step = call_out_step(ctx, name, outer, clause, fx_acc, sus, party_of(sus.target), state)
          {:violation, reason, [step | extra_steps], state, cache}
        end

      {:ok, target} ->
        wait = %{
          target: target,
          msg: sus.msg,
          cont: sus.cont,
          locals: sus.locals,
          callback: outer.callback,
          from: outer.from,
          orig_msg: outer.msg,
          orig_kind: outer.kind,
          clause: clause
        }

        conf2 =
          conf
          |> update_srv(name, fn srv -> %{srv | status: {:wait, wait}} end)
          |> update_srv(target, fn srv ->
            %{srv | mb: srv.mb ++ [{:call, {:server, name}, sus.msg}], timeout: nil}
          end)
          |> canon()

        state = public_state(ctx, conf2)
        step = call_out_step(ctx, name, outer, clause, fx_acc, sus, target, state)
        {:ok, [{conf2, [step | extra_steps]}], cache}
    end
  end

  defp down_dest?(srvs, {:muro_pid, name}) when is_atom(name), do: down_dest?(srvs, name)

  defp down_dest?(srvs, name) when is_atom(name) do
    case Map.get(srvs, name) do
      %{booted: true, alive: false} -> true
      _ -> false
    end
  end

  defp down_dest?(_, _), do: false

  defp finish(
         ctx,
         conf,
         name,
         outer,
         clause,
         fx_acc,
         extra_steps,
         reply,
         new_state,
         timeout_spec,
         cache,
         phase
       ) do
    case norm_timeout(timeout_spec) do
      {:bad, reason} ->
        conf2 = replace_state(conf, name, new_state)
        state = public_state(ctx, conf2)
        step = result_step(ctx, conf2, name, outer, reply, clause, fx_acc, state, phase)
        {:violation, reason, [step | extra_steps], state, cache}

      {:ok, :stop, reason} ->
        finish_stop(
          ctx,
          conf,
          name,
          outer,
          clause,
          fx_acc,
          extra_steps,
          reply,
          new_state,
          reason,
          cache,
          phase
        )

      {:ok, timeout} ->
        conf2 =
          update_srv(conf, name, fn srv ->
            %{
              srv
              | state: new_state,
                status: :ready,
                timeout: if(srv.mb == [], do: timeout, else: nil),
                alive: true
            }
          end)

        deliver(
          ctx,
          conf2,
          name,
          outer,
          clause,
          fx_acc,
          reply,
          extra_steps,
          cache,
          phase,
          new_state
        )
    end
  end

  defp finish_stop(
         ctx,
         conf,
         name,
         outer,
         clause,
         fx_acc,
         extra_steps,
         reply,
         new_state,
         reason,
         cache,
         phase
       ) do
    conf_st = replace_state(conf, name, new_state)

    case run_terminate_cb(ctx, conf_st, name, reason, new_state, cache) do
      {:error, msg} ->
        {:error, msg}

      {:violation, vreason, term_steps, state, cache1} ->
        cb_step =
          result_step(
            ctx,
            conf_st,
            name,
            outer,
            reply,
            clause,
            fx_acc,
            public_state(ctx, conf_st),
            phase
          )

        {:violation, vreason, [cb_step | extra_steps] ++ term_steps, state, cache1}

      {:abrupt, final_reason, already_dead?, conf1, term_steps, cache1} ->
        # terminate/2 was killed by an uncatchable exit signal (exit/2 to self or
        # an untrapped link cascade). OTP never runs reply(From, Reply) in this case.
        reply_tag = if outer.kind == :call, do: {:exit, final_reason}, else: reply

        finish_abrupt_after_terminate(
          ctx,
          conf1,
          name,
          outer,
          :exited,
          final_reason,
          new_state,
          reply_tag,
          fx_acc,
          extra_steps,
          term_steps,
          clause,
          cache1,
          phase,
          already_dead?
        )

      {:ok, final_reason, conf1, term_steps, cache1} ->
        conf2 = mark_server_dead(conf1, name, new_state)

        case deliver_reply(ctx, conf2, outer, reply) do
          {:fail, vreason} ->
            state = public_state(ctx, conf2)
            cb_step = result_step(ctx, conf2, name, outer, reply, clause, fx_acc, state, phase)
            {:violation, vreason, [cb_step | extra_steps] ++ term_steps, state, cache1}

          {:ok, conf3} ->
            case propagate_death(ctx, conf3, {:muro_pid, name}, final_reason, cache1) do
              {:error, msg} ->
                {:error, msg}

              {:violation, vreason, prop_steps, state, cache2} ->
                cb_step =
                  result_step(ctx, conf3, name, outer, reply, clause, fx_acc, state, phase)

                {:violation, vreason, [cb_step | extra_steps] ++ term_steps ++ prop_steps, state,
                 cache2}

              {:ok, conf4, prop_steps, cache2} ->
                conf4 = canon(conf4)
                state = public_state(ctx, conf4)

                cb_step =
                  result_step(ctx, conf4, name, outer, reply, clause, fx_acc, state, phase)

                steps = [cb_step | extra_steps] ++ term_steps ++ prop_steps

                case check_pred(ctx.spec.invariant, state, "invariant") do
                  :ok -> {:ok, [{conf4, steps}], cache2}
                  {:fail, vreason} -> {:violation, vreason, steps, state, cache2}
                end
            end
        end
    end
  end

  defp handle_abrupt_callback_exit(
         ctx,
         conf,
         name,
         outer,
         reason,
         run_term?,
         verb,
         term_state,
         fx_acc,
         extra_steps,
         clause,
         cache,
         phase,
         already_dead?
       ) do
    reply_tag =
      case verb do
        :stopped -> :no_reply
        :exited -> {:exit, reason}
        :crashed -> {:beam_error, Atom.to_string(reason)}
      end

    term_res =
      if run_term? and not already_dead? do
        run_terminate_cb(ctx, conf, name, reason, term_state, cache)
      else
        {:ok, reason, conf, [], cache}
      end

    case term_res do
      {:error, msg} ->
        {:error, msg}

      {:violation, vreason, term_steps, state, cache1} ->
        cb_step =
          result_step(
            ctx,
            conf,
            name,
            outer,
            reply_tag,
            clause,
            fx_acc,
            public_state(ctx, conf),
            phase
          )

        {:violation, vreason, [cb_step | extra_steps] ++ term_steps, state, cache1}

      {:ok, final_reason, conf1, term_steps, cache1} ->
        finish_abrupt_after_terminate(
          ctx,
          conf1,
          name,
          outer,
          verb,
          final_reason,
          term_state,
          reply_tag,
          fx_acc,
          extra_steps,
          term_steps,
          clause,
          cache1,
          phase,
          already_dead?
        )

      {:abrupt, final_reason, term_already_dead?, conf1, term_steps, cache1} ->
        finish_abrupt_after_terminate(
          ctx,
          conf1,
          name,
          outer,
          :exited,
          final_reason,
          term_state,
          {:exit, final_reason},
          fx_acc,
          extra_steps,
          term_steps,
          clause,
          cache1,
          phase,
          already_dead? or term_already_dead?
        )
    end
  end

  defp finish_abrupt_after_terminate(
         ctx,
         conf1,
         name,
         outer,
         verb,
         final_reason,
         term_state,
         reply_tag,
         fx_acc,
         extra_steps,
         term_steps,
         clause,
         cache1,
         phase,
         dead_now?
       ) do
    conf2 = if dead_now?, do: conf1, else: mark_server_dead(conf1, name, term_state)

    # For handle_call/3 without reply, check whether the caller expects exit or is dead.
    case resolve_abrupt_call_caller(ctx, conf2, name, outer, verb, final_reason, cache1) do
      {:violation, vreason, cache2} ->
        state = public_state(ctx, conf2)

        cb_step =
          result_step(ctx, conf2, name, outer, reply_tag, clause, fx_acc, state, phase)

        {:violation, vreason, [cb_step | extra_steps] ++ term_steps, state, cache2}

      {:ok, conf3, extra_signals, cache2} ->
        prop_res =
          if dead_now? do
            deliver_signals(ctx, conf3, extra_signals, cache2)
          else
            with {:ok, conf4, psteps1, cache3} <-
                   propagate_death(ctx, conf3, {:muro_pid, name}, final_reason, cache2),
                 {:ok, conf5, psteps2, cache4} <-
                   deliver_signals(ctx, conf4, extra_signals, cache3) do
              {:ok, conf5, psteps1 ++ psteps2, cache4}
            end
          end

        case prop_res do
          {:error, msg} ->
            {:error, msg}

          {:violation, vreason, prop_steps, state, cache3} ->
            cb_step =
              result_step(ctx, conf3, name, outer, reply_tag, clause, fx_acc, state, phase)

            {:violation, vreason, [cb_step | extra_steps] ++ term_steps ++ prop_steps, state,
             cache3}

          {:ok, conf_done, prop_steps, cache3} ->
            conf_done = canon(conf_done)
            state = public_state(ctx, conf_done)

            cb_step =
              result_step(
                ctx,
                conf_done,
                name,
                outer,
                reply_tag,
                clause,
                fx_acc,
                state,
                phase
              )

            steps = [cb_step | extra_steps] ++ term_steps ++ prop_steps

            case check_pred(ctx.spec.invariant, state, "invariant") do
              :ok -> {:ok, [{conf_done, steps}], cache3}
              {:fail, vreason} -> {:violation, vreason, steps, state, cache3}
            end
        end
    end
  end

  defp resolve_abrupt_call_caller(
         ctx,
         conf,
         name,
         %{kind: :call, from: {:client, idx}},
         verb,
         reason,
         cache
       ) do
    case elem(conf.clients, idx) do
      {:dead, _, _} ->
        {:ok, conf, [], cache}

      {{:waiting, _exp, _exp_t, expect_exit, expect_exit_text}, rest, _} ->
        cname = elem(ctx.client_names, idx)

        if is_nil(expect_exit) do
          {:violation, "server #{party(name)} #{verb} (#{format_val(reason)}) without a reply",
           cache}
        else
          case Spec.match_pattern(expect_exit, reason) do
            {:ok, _} ->
              {:ok, put_client(conf, idx, client_ready_or_done(rest, :none)), [], cache}

            :nomatch ->
              {:violation,
               "call exit mismatch for client #{cname}: expected #{expect_exit_text}, got #{format_val(reason)}",
               cache}
          end
        end
    end
  end

  defp resolve_abrupt_call_caller(
         ctx,
         conf,
         name,
         %{kind: :call, from: {:server, waiter}},
         verb,
         reason,
         cache
       ) do
    if not conf.srvs[waiter].alive do
      {:ok, conf, [], cache}
    else
      if ctx.may_crash[waiter] do
        {:ok, conf, [{:server_call_fail, waiter, reason}], cache}
      else
        {:violation, "server #{party(name)} #{verb} (#{format_val(reason)}) without a reply",
         cache}
      end
    end
  end

  defp resolve_abrupt_call_caller(_ctx, conf, _name, _outer, _verb, _reason, cache) do
    {:ok, conf, [], cache}
  end

  defp deliver(
         ctx,
         conf,
         name,
         outer,
         clause,
         fx_acc,
         reply,
         extra_steps,
         cache,
         phase,
         new_state
       ) do
    with {:ok, conf1} <- deliver_reply(ctx, conf, outer, reply) do
      conf1 = canon(conf1)
      state = public_state(ctx, conf1)
      step = result_step(ctx, conf1, name, outer, reply, clause, fx_acc, state, phase)
      steps = [step | extra_steps]

      case check_pred(ctx.spec.invariant, state, "invariant") do
        :ok -> {:ok, [{conf1, steps}], cache}
        {:fail, reason} -> {:violation, reason, steps, state, cache}
      end
    else
      {:fail, reason} ->
        state = public_state(ctx, replace_state(conf, name, new_state))
        step = result_step(ctx, conf, name, outer, reply, clause, fx_acc, state, phase)
        {:violation, reason, [step | extra_steps], state, cache}
    end
  end

  defp deliver_reply(ctx, conf, %{kind: :call, from: {:client, idx}}, reply) do
    case elem(conf.clients, idx) do
      {:dead, _, _} ->
        {:ok, conf}

      {{:waiting, expect, text, expect_exit, expect_exit_text}, rest, _} ->
        cname = elem(ctx.client_names, idx)

        if not is_nil(expect_exit) do
          {:fail,
           "expected call exit #{expect_exit_text} for client #{cname}, got reply #{format_val(reply)}"}
        else
          with :ok <- check_expect(cname, expect, text, reply),
               {:ok, next_c} <- advance_after_reply(cname, rest, reply) do
            {:ok, put_client(conf, idx, next_c)}
          end
        end
    end
  end

  defp deliver_reply(_ctx, conf, %{kind: :call, from: {:server, waiter}}, reply) do
    srv = conf.srvs[waiter]

    if not srv.alive do
      {:ok, conf}
    else
      case srv.status do
        {:wait, w} ->
          {:ok,
           update_srv(conf, waiter, fn s ->
             %{s | status: {:resume, Map.put(w, :reply, reply)}}
           end)}

        other ->
          {:fail, "internal reply to #{party(waiter)} but it is #{inspect(other)}"}
      end
    end
  end

  defp deliver_reply(_ctx, conf, _outer, _reply), do: {:ok, conf}

  # -- Atomic callback step loop & world ops ----------------------------------

  defp run_step_loop(ctx, conf, name, callback, res, fx_acc, step_acc, cache) do
    case apply_effects(conf, name, res.effects) do
      {:refuse, reason} ->
        {:error, format_clause_refusal(ctx, name, res.clause, reason)}

      {:error, msg} ->
        {:error, msg}

      {:violation, reason} ->
        {:fx_violation, reason, res, step_acc, conf, fx_acc ++ res.effects, res.clause, cache}

      {:ok, conf1} ->
        fx_acc1 = fx_acc ++ res.effects

        case res.value do
          :op ->
            op = res.op

            case exec_world_op(ctx, conf1, name, op.name, op.args, cache) do
              {:refuse, reason} ->
                {:error, format_clause_refusal(ctx, name, res.clause, reason)}

              {:error, msg} ->
                {:error, msg}

              {:op_violation, vreason, op_steps, state, conf2, op_fx, cache1} ->
                {:op_violation, vreason, step_acc ++ op_steps, state, conf2, fx_acc1 ++ op_fx,
                 res.clause, cache1}

              {:raise, err_str, conf2, cache1} ->
                {:beam_error, err_str, step_acc, conf2, fx_acc1, res.clause, cache1}

              {:self_exit, reason, run_term?, conf2, op_fx, cache1} ->
                {:self_exit, reason, run_term?, step_acc, conf2, fx_acc1 ++ op_fx, res.clause,
                 cache1}

              {:continue, reply_val, conf2, op_fx, op_steps, cache1} ->
                fx_acc2 = fx_acc1 ++ op_fx
                step_acc2 = step_acc ++ op_steps

                if not conf2.srvs[name].alive do
                  self_reason =
                    Enum.find_value(op_steps, :killed, fn
                      %{kind: :server_exit, server: ^name, reason: r} -> r
                      _ -> nil
                    end)

                  {:killed_mid_callback, self_reason, step_acc2, conf2, fx_acc2, res.clause,
                   cache1}
                else
                  w = %{
                    callback: callback,
                    cont: op.cont,
                    reply: reply_val,
                    locals: op.locals
                  }

                  case eval_cont(ctx, name, w, cache1) do
                    {:error, msg} ->
                      {:error, msg}

                    {:ok, next_res, cache2} ->
                      run_step_loop(
                        ctx,
                        conf2,
                        name,
                        callback,
                        next_res,
                        fx_acc2,
                        step_acc2,
                        cache2
                      )
                  end
                end
            end

          :suspend ->
            {:suspend, res.suspend, step_acc, conf1, fx_acc1, res.clause, cache}

          {:beam_error, err} ->
            {:beam_error, err, step_acc, conf1, fx_acc1, res.clause, cache}

          value ->
            {:done, value, step_acc, conf1, fx_acc1, res.clause, cache}
        end
    end
  end

  defp exec_world_op(ctx, conf, name, "monitor", [type, target], cache) do
    cond do
      type != :process and is_atom(type) ->
        {:refuse,
         "erlang:monitor/2 type #{inspect(type)} is not supported (only :process is supported)"}

      type != :process ->
        {:raise, "badarg", conf, cache}

      true ->
        exec_monitor(ctx, conf, name, target, cache)
    end
  end

  defp exec_world_op(_ctx, conf, name, "demonitor", [ref, opts], cache) do
    with {:muro_ref, ref_id} <- ref,
         {:ok, flush?, info?} <- parse_demonitor_opts(opts) do
      self_pid = {:muro_pid, name}

      {matched, remaining} =
        Enum.split_with(conf.monitors, fn {rid, watcher, _obj, _target} ->
          rid == ref_id and watcher == self_pid
        end)

      was_active? = matched != []
      conf1 = %{conf | monitors: remaining}

      conf2 =
        if flush? do
          update_srv(conf1, name, fn srv -> %{srv | mb: flush_down_ref(srv.mb, ref_id)} end)
        else
          conf1
        end

      ret = if info?, do: was_active?, else: true
      {:continue, ret, conf2, [{:demonitor, ref, opts}], [], cache}
    else
      _ -> {:raise, "badarg", conf, cache}
    end
  end

  defp exec_world_op(ctx, conf, name, "link", [target], cache) do
    case target do
      {:muro_pid, _} ->
        self_pid = {:muro_pid, name}

        cond do
          target == self_pid ->
            {:continue, true, conf, [{:link, target}], [], cache}

          process_alive?(ctx, conf, target) ->
            pair = link_pair(self_pid, target)
            conf1 = %{conf | links: Enum.uniq([pair | conf.links])}
            {:continue, true, conf1, [{:link, target}], [], cache}

          conf.srvs[name].trap_exit ->
            conf1 =
              update_srv(conf, name, fn srv ->
                %{srv | mb: srv.mb ++ [{:info, :exit, {:EXIT, target, :noproc}}], timeout: nil}
              end)

            {:continue, true, conf1, [{:link, target}], [], cache}

          true ->
            {:raise, "noproc", conf, cache}
        end

      _ ->
        {:raise, "badarg", conf, cache}
    end
  end

  defp exec_world_op(_ctx, conf, name, "unlink", [target], cache) do
    case target do
      {:muro_pid, _} ->
        self_pid = {:muro_pid, name}
        pair = link_pair(self_pid, target)
        conf1 = %{conf | links: List.delete(conf.links, pair)}
        {:continue, true, conf1, [{:unlink, target}], [], cache}

      _ ->
        {:raise, "badarg", conf, cache}
    end
  end

  defp exec_world_op(_ctx, conf, name, "process_flag", [flag, val], cache) do
    cond do
      flag != :trap_exit and is_atom(flag) ->
        {:refuse,
         "process_flag(#{inspect(flag)}, ...) is not supported (only :trap_exit is supported)"}

      flag != :trap_exit or not is_boolean(val) ->
        {:raise, "badarg", conf, cache}

      true ->
        old = conf.srvs[name].trap_exit
        conf1 = update_srv(conf, name, fn srv -> %{srv | trap_exit: val} end)
        {:continue, old, conf1, [{:trap_exit, val}], [], cache}
    end
  end

  defp exec_world_op(_ctx, conf, _name, "exit1", [reason], cache) do
    {:self_exit, reason, true, conf, [{:exit1, reason}], cache}
  end

  defp exec_world_op(ctx, conf, name, "exit2", [target, reason], cache) do
    case target do
      {:muro_pid, _} ->
        self_pid = {:muro_pid, name}

        if target == self_pid do
          cond do
            reason == :kill ->
              {:self_exit, :killed, false, conf, [{:exit2, target, :kill}], cache}

            conf.srvs[name].trap_exit ->
              conf1 =
                update_srv(conf, name, fn srv ->
                  %{srv | mb: srv.mb ++ [{:info, :exit, {:EXIT, self_pid, reason}}], timeout: nil}
                end)

              {:continue, true, conf1, [{:exit2, target, reason}], [], cache}

            true ->
              {:self_exit, reason, false, conf, [{:exit2, target, reason}], cache}
          end
        else
          case deliver_signals(ctx, conf, [{self_pid, target, reason, reason == :kill}], cache) do
            {:ok, conf1, sig_steps, cache1} ->
              {:continue, true, conf1, [{:exit2, target, reason}], sig_steps, cache1}

            {:error, msg} ->
              {:error, msg}

            {:violation, vreason, sig_steps, state, cache1} ->
              {:op_violation, vreason, sig_steps, state, conf, [{:exit2, target, reason}], cache1}
          end
        end

      _ ->
        {:raise, "badarg", conf, cache}
    end
  end

  defp exec_world_op(_ctx, conf, _name, "whereis", [reg_name], cache) do
    if is_atom(reg_name) do
      ret =
        case Map.get(conf.srvs, reg_name) do
          %{alive: true} -> {:muro_pid, reg_name}
          _ -> :undefined
        end

      {:continue, ret, conf, [], [], cache}
    else
      {:raise, "badarg", conf, cache}
    end
  end

  defp exec_world_op(_ctx, conf, _name, "process_whereis", [reg_name], cache) do
    if is_atom(reg_name) do
      ret =
        case Map.get(conf.srvs, reg_name) do
          %{alive: true} -> {:muro_pid, reg_name}
          _ -> nil
        end

      {:continue, ret, conf, [], [], cache}
    else
      {:raise, "badarg", conf, cache}
    end
  end

  defp exec_world_op(ctx, conf, _name, "is_process_alive", [target], cache) do
    case target do
      {:muro_pid, _} ->
        {:continue, process_alive?(ctx, conf, target), conf, [], [], cache}

      _ ->
        {:raise, "badarg", conf, cache}
    end
  end

  defp exec_world_op(_ctx, _conf, _name, op_name, args, _cache) do
    {:error, "unsupported world op #{op_name}/#{length(args)}"}
  end

  defp exec_monitor(ctx, conf, name, {:muro_pid, _} = target_pid, cache) do
    ref_id = conf.next_ref
    ref = {:muro_ref, ref_id}
    conf1 = %{conf | next_ref: ref_id + 1}
    self_pid = {:muro_pid, name}

    cond do
      target_pid == self_pid ->
        {:continue, ref, conf1, [{:monitor, target_pid, ref}], [], cache}

      process_alive?(ctx, conf1, target_pid) ->
        mon = {ref_id, self_pid, target_pid, target_pid}
        conf2 = %{conf1 | monitors: conf1.monitors ++ [mon]}
        {:continue, ref, conf2, [{:monitor, target_pid, ref}], [], cache}

      true ->
        conf2 =
          update_srv(conf1, name, fn srv ->
            %{
              srv
              | mb: srv.mb ++ [{:info, :monitor, {:DOWN, ref, :process, target_pid, :noproc}}],
                timeout: nil
            }
          end)

        {:continue, ref, conf2, [{:monitor, target_pid, ref}], [], cache}
    end
  end

  defp exec_monitor(_ctx, conf, name, reg_name, cache) when is_atom(reg_name) do
    ref_id = conf.next_ref
    ref = {:muro_ref, ref_id}
    conf1 = %{conf | next_ref: ref_id + 1}
    self_pid = {:muro_pid, name}
    obj = {reg_name, :nonode@nohost}

    case Map.get(conf1.srvs, reg_name) do
      %{alive: true} when reg_name == name ->
        {:continue, ref, conf1, [{:monitor, reg_name, ref}], [], cache}

      %{alive: true} ->
        mon = {ref_id, self_pid, obj, {:muro_pid, reg_name}}
        conf2 = %{conf1 | monitors: conf1.monitors ++ [mon]}
        {:continue, ref, conf2, [{:monitor, reg_name, ref}], [], cache}

      _ ->
        conf2 =
          update_srv(conf1, name, fn srv ->
            %{
              srv
              | mb: srv.mb ++ [{:info, :monitor, {:DOWN, ref, :process, obj, :noproc}}],
                timeout: nil
            }
          end)

        {:continue, ref, conf2, [{:monitor, reg_name, ref}], [], cache}
    end
  end

  defp exec_monitor(_ctx, _conf, _name, {reg_name, node_name} = target, _cache)
       when is_atom(reg_name) and is_atom(node_name) do
    {:refuse, "remote node monitor #{inspect(target)} is not supported"}
  end

  defp exec_monitor(_ctx, conf, _name, _other, cache) do
    {:raise, "badarg", conf, cache}
  end

  defp parse_demonitor_opts(opts), do: parse_demonitor_opts(opts, false, false)

  defp parse_demonitor_opts([], flush?, info?), do: {:ok, flush?, info?}

  defp parse_demonitor_opts([:flush | rest], _flush?, info?),
    do: parse_demonitor_opts(rest, true, info?)

  defp parse_demonitor_opts([:info | rest], flush?, _info?),
    do: parse_demonitor_opts(rest, flush?, true)

  defp parse_demonitor_opts(_, _, _), do: :badarg

  defp flush_down_ref([], _ref_id), do: []

  defp flush_down_ref(
         [{:info, :monitor, {:DOWN, {:muro_ref, ref_id}, :process, _, _}} | rest],
         ref_id
       ),
       do: rest

  defp flush_down_ref([msg | rest], ref_id), do: [msg | flush_down_ref(rest, ref_id)]

  # -- terminate/2 & death / signal propagation -------------------------------

  defp run_terminate_cb(ctx, conf, name, reason, state_arg, cache) do
    lowered = ctx.books[name]

    if not Map.get(lowered, :has_terminate?, false) do
      {:ok, reason, conf, [], cache}
    else
      case eval_cb(ctx, name, :terminate, reason, state_arg, nil, cache) do
        {:error, msg} ->
          {:error, msg}

        {:ok, res, cache1} ->
          case run_step_loop(ctx, conf, name, :terminate, res, [], [], cache1) do
            {:error, msg} ->
              {:error, msg}

            {:suspend, _sus, _extra_steps, _conf1, _fx, clause, _cache2} ->
              file = clause_file(clause, lowered.file)
              {:error, "#{file}: GenServer.call/2 inside terminate/2 is not supported"}

            {:op_violation, vreason, extra_steps, state, _conf1, fx_acc, clause, cache2} ->
              step = terminate_step(ctx, name, reason, clause, fx_acc, state)
              {:violation, vreason, [step | extra_steps], state, cache2}

            {:fx_violation, vreason, _res, extra_steps, conf1, fx_acc, clause, cache2} ->
              st = public_state(ctx, conf1)
              step = terminate_step(ctx, name, reason, clause, fx_acc, st)
              {:violation, vreason, [step | extra_steps], st, cache2}

            {:beam_error, err, extra_steps, conf1, fx_acc, clause, cache2} ->
              if err != "unsupported_enumerable" and ctx.may_crash[name] do
                new_reason = String.to_atom(err)
                st = public_state(ctx, conf1)
                step = terminate_step(ctx, name, reason, clause, fx_acc, st)
                {:ok, new_reason, conf1, [step | extra_steps], cache2}
              else
                st = public_state(ctx, conf1)
                step = terminate_step(ctx, name, reason, clause, fx_acc, st)

                {:violation, "terminate/2 raised #{err} on #{format_val(reason)}",
                 [step | extra_steps], st, cache2}
              end

            {:self_exit, new_reason, true, extra_steps, conf1, fx_acc, clause, cache2} ->
              st = public_state(ctx, conf1)
              step = terminate_step(ctx, name, reason, clause, fx_acc, st)
              {:ok, new_reason, conf1, [step | extra_steps], cache2}

            {:self_exit, new_reason, false, extra_steps, conf1, fx_acc, clause, cache2} ->
              st = public_state(ctx, conf1)
              step = terminate_step(ctx, name, reason, clause, fx_acc, st)
              {:abrupt, new_reason, false, conf1, [step | extra_steps], cache2}

            {:killed_mid_callback, new_reason, extra_steps, conf1, fx_acc, clause, cache2} ->
              st = public_state(ctx, conf1)
              step = terminate_step(ctx, name, reason, clause, fx_acc, st)
              {:abrupt, new_reason, true, conf1, [step | extra_steps], cache2}

            {:done, _ignored_val, extra_steps, conf1, fx_acc, clause, cache2} ->
              st = public_state(ctx, conf1)
              step = terminate_step(ctx, name, reason, clause, fx_acc, st)
              {:ok, reason, conf1, [step | extra_steps], cache2}
          end
      end
    end
  end

  defp terminate_step(ctx, name, reason, clause, effects, state) do
    base = %{
      kind: :terminate,
      reason: reason,
      state: state,
      clause: clause,
      effects: effects
    }

    if ctx.mode == :multi, do: Map.put(base, :server, name), else: base
  end

  defp mark_server_dead(conf, name, final_state) do
    self_pid = {:muro_pid, name}

    conf
    |> update_srv(name, fn srv ->
      %{srv | state: final_state, status: :ready, timeout: nil, alive: false, trap_exit: false}
    end)
    |> Map.update!(:monitors, fn mons ->
      Enum.reject(mons, fn {_rid, watcher, _obj, _target} -> watcher == self_pid end)
    end)
  end

  # Propagates death of `pid` (already marked dead) to all active monitors,
  # links, and (for dead servers) queued callers expecting exit or marked may_crash.
  defp propagate_death(ctx, conf, pid, reason, cache) do
    {conf1, signals, steps1} = collect_death_notifications(ctx, conf, pid, reason)

    case resolve_queued_callers_on_death(ctx, conf1, pid, reason) do
      {:violation, vreason} ->
        {:violation, vreason, steps1, public_state(ctx, conf1), cache}

      {:ok, conf2, call_signals} ->
        case deliver_signals(ctx, conf2, signals ++ call_signals, cache) do
          {:ok, conf3, steps2, cache1} ->
            {:ok, conf3, steps1 ++ steps2, cache1}

          {:violation, vreason, steps2, state, cache1} ->
            {:violation, vreason, steps1 ++ steps2, state, cache1}

          {:error, _} = err ->
            err
        end
    end
  end

  defp collect_death_notifications(_ctx, conf, pid, reason) do
    # 1. Active monitors watching `pid` -> deliver {:DOWN, ...} to live watchers.
    {firing, remaining_mons} =
      Enum.split_with(conf.monitors, fn {_rid, _watcher, _obj, target} -> target == pid end)

    conf1 = %{conf | monitors: remaining_mons}

    conf2 =
      Enum.reduce(firing, conf1, fn {rid, {:muro_pid, wname}, obj, _target}, acc ->
        if is_atom(wname) and Map.has_key?(acc.srvs, wname) and acc.srvs[wname].alive do
          down_msg = {:DOWN, {:muro_ref, rid}, :process, obj, reason}

          update_srv(acc, wname, fn srv ->
            %{srv | mb: srv.mb ++ [{:info, :monitor, down_msg}], timeout: nil}
          end)
        else
          acc
        end
      end)

    # 2. Active links involving `pid` -> queue exit signals to peers.
    {broken, remaining_links} =
      Enum.split_with(conf2.links, fn {a, b} -> a == pid or b == pid end)

    conf3 = %{conf2 | links: remaining_links}

    signals =
      Enum.map(broken, fn {a, b} ->
        peer = if a == pid, do: b, else: a
        {pid, peer, reason, false}
      end)

    {conf3, signals, []}
  end

  # When a server dies, any queued calls in its mailbox from:
  # - dead callers: discarded
  # - clients with expect_exit: checked and resolved
  # - servers with may_crash: true: turned into :server_call_fail signals
  # Any remaining calls from live callers without expect_exit / may_crash stay
  # in `srv.mb` so `server_moves` reports `"server NAME is down"`.
  defp resolve_queued_callers_on_death(ctx, conf, {:muro_pid, srv_name}, reason)
       when is_atom(srv_name) do
    srv = conf.srvs[srv_name]

    Enum.reduce_while(srv.mb, {:ok, [], conf, []}, fn
      {:call, {:client, idx}, _msg} = mail, {:ok, kept_mb, acc_conf, sigs} ->
        case elem(acc_conf.clients, idx) do
          {:dead, _, _} ->
            {:cont, {:ok, kept_mb, acc_conf, sigs}}

          {{:waiting, _exp, _exp_t, expect_exit, expect_exit_text}, rest, _}
          when not is_nil(expect_exit) ->
            cname = elem(ctx.client_names, idx)

            case Spec.match_pattern(expect_exit, reason) do
              {:ok, _} ->
                acc_conf1 = put_client(acc_conf, idx, client_ready_or_done(rest, :none))
                {:cont, {:ok, kept_mb, acc_conf1, sigs}}

              :nomatch ->
                {:halt,
                 {:violation,
                  "call exit mismatch for client #{cname}: expected #{expect_exit_text}, got #{format_val(reason)}"}}
            end

          _ ->
            {:cont, {:ok, kept_mb ++ [mail], acc_conf, sigs}}
        end

      {:call, {:server, waiter}, _msg} = mail, {:ok, kept_mb, acc_conf, sigs} ->
        cond do
          not acc_conf.srvs[waiter].alive ->
            {:cont, {:ok, kept_mb, acc_conf, sigs}}

          ctx.may_crash[waiter] ->
            {:cont, {:ok, kept_mb, acc_conf, sigs ++ [{:server_call_fail, waiter, reason}]}}

          true ->
            {:cont, {:ok, kept_mb ++ [mail], acc_conf, sigs}}
        end

      _other_mail, {:ok, kept_mb, acc_conf, sigs} ->
        # Residual cast and info are discarded when the server dies.
        {:cont, {:ok, kept_mb, acc_conf, sigs}}
    end)
    |> case do
      {:ok, kept_mb, acc_conf, sigs} ->
        {:ok, update_srv(acc_conf, srv_name, fn s -> %{s | mb: kept_mb} end), sigs}

      {:violation, _} = v ->
        v
    end
  end

  defp resolve_queued_callers_on_death(_ctx, conf, _client_pid, _reason), do: {:ok, conf, []}

  defp deliver_signals(_ctx, conf, [], cache), do: {:ok, conf, [], cache}

  defp deliver_signals(ctx, conf, [{:server_call_fail, waiter, reason} | rest], cache) do
    if not conf.srvs[waiter].alive do
      deliver_signals(ctx, conf, rest, cache)
    else
      srv = conf.srvs[waiter]
      old_status = srv.status
      exit_reason = call_fail_reason(reason, old_status)
      conf_ready = update_srv(conf, waiter, fn s -> %{s | status: :ready, timeout: nil} end)

      case run_terminate_cb(ctx, conf_ready, waiter, exit_reason, srv.state, cache) do
        {:error, msg} ->
          {:error, msg}

        {:violation, vreason, term_steps, state, cache1} ->
          {:violation, vreason, term_steps, state, cache1}

        {:ok, final_reason, conf1, term_steps, cache1} ->
          finish_server_call_fail(
            ctx,
            conf1,
            waiter,
            srv.state,
            old_status,
            final_reason,
            false,
            term_steps,
            rest,
            cache1
          )

        {:abrupt, final_reason, already_dead?, conf1, term_steps, cache1} ->
          finish_server_call_fail(
            ctx,
            conf1,
            waiter,
            srv.state,
            old_status,
            final_reason,
            already_dead?,
            term_steps,
            rest,
            cache1
          )
      end
    end
  end

  defp deliver_signals(ctx, conf, [{from_pid, target_pid, reason, untrappable?} | rest], cache) do
    cond do
      not process_alive?(ctx, conf, target_pid) ->
        deliver_signals(ctx, conf, rest, cache)

      untrappable? ->
        kill_process_by_signal(ctx, conf, target_pid, :killed, rest, cache)

      match?({:muro_pid, name} when is_atom(name), target_pid) ->
        {:muro_pid, tname} = target_pid
        tsrv = conf.srvs[tname]

        cond do
          tsrv.trap_exit ->
            exit_msg = {:EXIT, from_pid, reason}

            conf1 =
              update_srv(conf, tname, fn s ->
                %{s | mb: s.mb ++ [{:info, :exit, exit_msg}], timeout: nil}
              end)

            deliver_signals(ctx, conf1, rest, cache)

          reason == :normal and from_pid != target_pid ->
            deliver_signals(ctx, conf, rest, cache)

          true ->
            kill_process_by_signal(ctx, conf, target_pid, reason, rest, cache)
        end

      true ->
        # Target is a client (clients do not trap exits).
        if reason == :normal and from_pid != target_pid do
          deliver_signals(ctx, conf, rest, cache)
        else
          kill_process_by_signal(ctx, conf, target_pid, reason, rest, cache)
        end
    end
  end

  defp finish_server_call_fail(
         ctx,
         conf1,
         waiter,
         _term_state,
         old_status,
         final_reason,
         true,
         term_steps,
         rest,
         cache1
       ) do
    case resolve_active_caller_on_death(ctx, conf1, waiter, old_status, final_reason) do
      {:violation, vreason} ->
        {:violation, vreason, term_steps, public_state(ctx, conf1), cache1}

      {:ok, conf2, active_sigs} ->
        case deliver_signals(ctx, conf2, rest ++ active_sigs, cache1) do
          {:ok, conf3, more_steps, cache2} ->
            {:ok, conf3, term_steps ++ more_steps, cache2}

          {:violation, vreason, more_steps, state, cache2} ->
            {:violation, vreason, term_steps ++ more_steps, state, cache2}

          {:error, _} = err ->
            err
        end
    end
  end

  defp finish_server_call_fail(
         ctx,
         conf1,
         waiter,
         term_state,
         old_status,
         final_reason,
         false,
         term_steps,
         rest,
         cache1
       ) do
    conf2 = mark_server_dead(conf1, waiter, term_state)

    {conf3, next_sigs, _} =
      collect_death_notifications(ctx, conf2, {:muro_pid, waiter}, final_reason)

    with {:ok, conf4, active_sigs} <-
           resolve_active_caller_on_death(ctx, conf3, waiter, old_status, final_reason),
         {:ok, conf5, queued_sigs} <-
           resolve_queued_callers_on_death(ctx, conf4, {:muro_pid, waiter}, final_reason) do
      step = %{
        kind: :server_exit,
        server: waiter,
        reason: final_reason,
        state: public_state(ctx, conf5)
      }

      case deliver_signals(
             ctx,
             conf5,
             rest ++ next_sigs ++ active_sigs ++ queued_sigs,
             cache1
           ) do
        {:ok, conf6, more_steps, cache2} ->
          {:ok, conf6, term_steps ++ [step] ++ more_steps, cache2}

        {:violation, vreason, more_steps, state, cache2} ->
          {:violation, vreason, term_steps ++ [step] ++ more_steps, state, cache2}

        {:error, _} = err ->
          err
      end
    else
      {:violation, vreason} ->
        step = %{
          kind: :server_exit,
          server: waiter,
          reason: final_reason,
          state: public_state(ctx, conf3)
        }

        {:violation, vreason, term_steps ++ [step], public_state(ctx, conf3), cache1}
    end
  end

  # In OTP, a failed GenServer.call exits the caller with {Reason, {GenServer, :call, ...}}.
  # When the callee stopped with :normal without replying, the wrapped reason is non-normal,
  # so untrapped processes linked to the caller die instead of ignoring :normal.
  defp call_fail_reason(:normal, {:wait, %{target: target, msg: msg}}) do
    {:normal, {GenServer, :call, [target, msg]}}
  end

  defp call_fail_reason(:normal, _status) do
    {:normal, {GenServer, :call, []}}
  end

  defp call_fail_reason(reason, _status), do: reason

  defp kill_process_by_signal(ctx, conf, {:muro_pid, tname} = target_pid, reason, rest, cache)
       when is_atom(tname) do
    # External exit signal / :kill kills without running terminate/2 (matching OTP).
    old_srv = conf.srvs[tname]
    conf1 = mark_server_dead(conf, tname, old_srv.state)
    {conf2, next_sigs, _} = collect_death_notifications(ctx, conf1, target_pid, reason)

    with {:ok, conf3, active_sigs} <-
           resolve_active_caller_on_death(ctx, conf2, tname, old_srv.status, reason),
         {:ok, conf4, queued_sigs} <-
           resolve_queued_callers_on_death(ctx, conf3, target_pid, reason) do
      step = %{
        kind: :server_exit,
        server: tname,
        reason: reason,
        state: public_state(ctx, conf4)
      }

      case deliver_signals(ctx, conf4, rest ++ next_sigs ++ active_sigs ++ queued_sigs, cache) do
        {:ok, conf5, more_steps, cache1} ->
          {:ok, conf5, [step | more_steps], cache1}

        {:violation, vreason, more_steps, state, cache1} ->
          {:violation, vreason, [step | more_steps], state, cache1}

        {:error, _} = err ->
          err
      end
    else
      {:violation, vreason} ->
        step = %{
          kind: :server_exit,
          server: tname,
          reason: reason,
          state: public_state(ctx, conf2)
        }

        {:violation, vreason, [step], public_state(ctx, conf2), cache}
    end
  end

  defp kill_process_by_signal(
         ctx,
         conf,
         {:muro_pid, {:client, cname}} = target_pid,
         reason,
         rest,
         cache
       ) do
    idx = Map.fetch!(ctx.client_index, cname)
    conf1 = put_client(conf, idx, {:dead, [], :none})
    {conf2, next_sigs, _} = collect_death_notifications(ctx, conf1, target_pid, reason)

    step = %{
      kind: :client_exit,
      client: cname,
      reason: reason,
      state: public_state(ctx, conf2)
    }

    case deliver_signals(ctx, conf2, rest ++ next_sigs, cache) do
      {:ok, conf3, more_steps, cache1} ->
        {:ok, conf3, [step | more_steps], cache1}

      {:violation, vreason, more_steps, state, cache1} ->
        {:violation, vreason, [step | more_steps], state, cache1}

      {:error, _} = err ->
        err
    end
  end

  defp resolve_active_caller_on_death(
         ctx,
         conf,
         srv_name,
         {st_tag, %{orig_kind: :call, from: from}},
         reason
       )
       when st_tag in [:wait, :resume] do
    case from do
      {:client, idx} ->
        case elem(conf.clients, idx) do
          {:dead, _, _} ->
            {:ok, conf, []}

          {{:waiting, _exp, _exp_t, expect_exit, expect_exit_text}, rest, _}
          when not is_nil(expect_exit) ->
            cname = elem(ctx.client_names, idx)

            case Spec.match_pattern(expect_exit, reason) do
              {:ok, _} ->
                {:ok, put_client(conf, idx, client_ready_or_done(rest, :none)), []}

              :nomatch ->
                {:violation,
                 "call exit mismatch for client #{cname}: expected #{expect_exit_text}, got #{format_val(reason)}"}
            end

          _ ->
            {:violation,
             "server #{party(srv_name)} exited (#{format_val(reason)}) without a reply"}
        end

      {:server, waiter} ->
        cond do
          not conf.srvs[waiter].alive ->
            {:ok, conf, []}

          ctx.may_crash[waiter] ->
            {:ok, conf, [{:server_call_fail, waiter, reason}]}

          true ->
            {:violation,
             "server #{party(srv_name)} exited (#{format_val(reason)}) without a reply"}
        end

      _ ->
        {:ok, conf, []}
    end
  end

  defp resolve_active_caller_on_death(_ctx, conf, _srv_name, _status, _reason) do
    {:ok, conf, []}
  end

  # -- Helpers ----------------------------------------------------------------

  defp check_expect(_cname, nil, _text, _reply), do: :ok

  defp check_expect(cname, pat, text, reply) do
    case Spec.match_pattern(pat, reply) do
      {:ok, _} ->
        :ok

      :nomatch ->
        {:fail, "reply mismatch for client #{cname}: expected #{text}, got #{format_val(reply)}"}
    end
  end

  defp classify(:handle_call, {:reply, reply, state}), do: {:ok, reply, state, nil}

  defp classify(:handle_call, {:reply, reply, state, timeout}),
    do: {:ok, reply, state, {:set, timeout}}

  defp classify(:handle_call, {:stop, reason, reply, state}),
    do: {:ok, reply, state, {:stop, reason}}

  defp classify(:handle_call, {:stop, reason, state}), do: {:stop_noreply, reason, state}

  defp classify(:handle_call, other),
    do: {:error, "handle_call/3 returned unexpected value #{inspect(other)}"}

  defp classify(cb, {:noreply, state}) when cb in [:handle_cast, :handle_info],
    do: {:ok, :noreply, state, nil}

  defp classify(cb, {:noreply, state, timeout}) when cb in [:handle_cast, :handle_info],
    do: {:ok, :noreply, state, {:set, timeout}}

  defp classify(cb, {:stop, reason, state}) when cb in [:handle_cast, :handle_info],
    do: {:ok, :noreply, state, {:stop, reason}}

  defp classify(:handle_cast, other),
    do: {:error, "handle_cast/2 returned unexpected value #{inspect(other)}"}

  defp classify(:handle_info, other),
    do: {:error, "handle_info/2 returned unexpected value #{inspect(other)}"}

  defp norm_timeout(nil), do: {:ok, nil}
  defp norm_timeout({:stop, reason}), do: {:ok, :stop, reason}
  defp norm_timeout({:set, n}) when is_integer(n) and n >= 0, do: {:ok, :pending}
  defp norm_timeout({:set, n}) when is_integer(n) and n < 0, do: {:bad, "negative timeout"}
  defp norm_timeout({:set, :infinity}), do: {:ok, nil}
  defp norm_timeout({:set, :hibernate}), do: {:ok, nil}
  defp norm_timeout({:set, other}), do: {:bad, "unsupported timeout #{inspect(other)}"}

  defp apply_effects(conf, _self_name, []), do: {:ok, conf}

  defp apply_effects(conf, self_name, [fx | rest]) do
    case apply_fx(conf, self_name, fx) do
      {:ok, conf1} -> apply_effects(conf1, self_name, rest)
      other -> other
    end
  end

  defp apply_fx(conf, self_name, {:cast, dest, msg}) do
    enqueue_fx(conf, self_name, dest, {:cast, {:server, self_name}, msg})
  end

  defp apply_fx(conf, self_name, {:send, dest, msg}) do
    enqueue_fx(conf, self_name, dest, {:info, {:server, self_name}, msg})
  end

  defp apply_fx(conf, _self_name, {:send_after, dest, msg, time}) do
    with {:ok, name} <- resolve_dest(conf.srvs, dest),
         :ok <- check_time(time) do
      {:ok, %{conf | timers: conf.timers ++ [{name, msg}]}}
    else
      {:refuse, reason} -> {:refuse, reason}
      {:error, reason} -> {:violation, reason}
      {:bad, reason} -> {:violation, reason}
    end
  end

  defp apply_fx(_conf, _self_name, {:call, _, _}),
    do: {:error, "unexpected call effect (GenServer.call/2 suspends)"}

  defp apply_fx(_conf, _self_name, other),
    do: {:error, "unsupported effect #{inspect(other)}"}

  defp enqueue_fx(conf, _self_name, dest, mail) do
    case resolve_dest(conf.srvs, dest) do
      {:ok, name} ->
        {:ok, update_srv(conf, name, fn srv -> %{srv | mb: srv.mb ++ [mail], timeout: nil} end)}

      {:refuse, reason} ->
        {:refuse, reason}

      {:error, reason} ->
        {:violation, reason}
    end
  end

  defp check_time(n) when is_integer(n) and n >= 0, do: :ok
  defp check_time(n) when is_integer(n) and n < 0, do: {:bad, "negative timeout"}
  defp check_time(other), do: {:bad, "unsupported timeout #{inspect(other)}"}

  defp resolve_target(ctx, conf, nil) do
    if ctx.mode == :single do
      resolve_dest(conf.srvs, hd(ctx.order))
    else
      {:error, "name the server"}
    end
  end

  defp resolve_target(_ctx, conf, server), do: resolve_dest(conf.srvs, server)

  defp resolve_dest(_srvs, {:muro_pid, {:client, cname}}) do
    {:refuse, "cannot send to client process #{cname} (client mailboxes are not modeled)"}
  end

  defp resolve_dest(srvs, {:muro_pid, name}) when is_atom(name), do: resolve_dest(srvs, name)

  defp resolve_dest(srvs, name) when is_atom(name) do
    case Map.fetch(srvs, name) do
      :error -> {:error, "no server registered as #{inspect(name)}"}
      {:ok, %{booted: false}} -> {:error, "server #{party(name)} has not started"}
      {:ok, %{alive: false}} -> {:error, "server #{party(name)} is down"}
      {:ok, _} -> {:ok, name}
    end
  end

  defp resolve_dest(_srvs, other), do: {:error, "no server registered as #{inspect(other)}"}

  defp process_alive?(_ctx, conf, {:muro_pid, name}) when is_atom(name) do
    case Map.get(conf.srvs, name) do
      %{alive: true} -> true
      _ -> false
    end
  end

  defp process_alive?(ctx, conf, {:muro_pid, {:client, cname}}) do
    case Map.fetch(ctx.client_index, cname) do
      {:ok, idx} -> not match?({:dead, _, _}, elem(conf.clients, idx))
      :error -> false
    end
  end

  defp process_alive?(_ctx, _conf, _), do: false

  defp client_pid(ctx, idx), do: {:muro_pid, {:client, elem(ctx.client_names, idx)}}

  defp caller_pid_of(ctx, {:client, idx}), do: client_pid(ctx, idx)
  defp caller_pid_of(_ctx, {:server, name}), do: {:muro_pid, name}

  defp link_pair(a, b) when a <= b, do: {a, b}
  defp link_pair(a, b), do: {b, a}

  defp eval_cb(ctx, name, kind, msg, state, caller_pid, cache) do
    lowered = ctx.books[name]
    uses_from? = kind == :call and Map.get(lowered, :uses_from?, false)
    key = cache_key(ctx.mode, name, kind, msg, state, if(uses_from?, do: caller_pid, else: nil))

    case Map.fetch(cache, key) do
      {:ok, res} ->
        {:ok, res, cache}

      :error ->
        self_name = name

        result =
          case kind do
            :init -> Lower.eval_init(lowered, msg, ctx.fuel, self_name)
            :call -> Lower.eval_call(lowered, msg, state, ctx.fuel, self_name, caller_pid)
            :cast -> Lower.eval_cast(lowered, msg, state, ctx.fuel, self_name)
            :info -> Lower.eval_info(lowered, msg, state, ctx.fuel, self_name)
            :terminate -> Lower.eval_terminate(lowered, msg, state, ctx.fuel, self_name)
          end

        case result do
          {:ok, res} -> {:ok, res, Map.put(cache, key, res)}
          {:error, _} = err -> err
        end
    end
  end

  defp eval_cont(ctx, name, w, cache) do
    key = cont_key(ctx.mode, name, w.callback, w.cont, w.reply, w.locals)

    case Map.fetch(cache, key) do
      {:ok, res} ->
        {:ok, res, cache}

      :error ->
        result =
          Lower.eval_cont(ctx.books[name], w.callback, w.cont, w.reply, w.locals, ctx.fuel)

        case result do
          {:ok, res} -> {:ok, res, Map.put(cache, key, res)}
          {:error, _} = err -> err
        end
    end
  end

  defp cache_key(:single, _name, :init, arg, _state, nil), do: {:init, arg}
  defp cache_key(:single, _name, kind, msg, state, nil), do: {kind, msg, state}
  defp cache_key(:single, _name, :call, msg, state, caller), do: {:call_from, msg, caller, state}
  defp cache_key(:multi, name, :init, arg, _state, nil), do: {:init, name, arg}
  defp cache_key(:multi, name, kind, msg, state, nil), do: {kind, name, msg, state}

  defp cache_key(:multi, name, :call, msg, state, caller),
    do: {:call_from, name, msg, caller, state}

  defp cont_key(:single, _name, cb, id, reply, locals), do: {:cont, cb, id, reply, locals}
  defp cont_key(:multi, name, cb, id, reply, locals), do: {:cont, name, cb, id, reply, locals}

  defp callback_of(:call), do: :handle_call
  defp callback_of(:cast), do: :handle_cast
  defp callback_of(:info), do: :handle_info

  defp blocked_call?(conf, mb) do
    Enum.any?(mb, fn
      {:call, {:client, idx}, _msg} ->
        not match?({:dead, _, _}, elem(conf.clients, idx))

      {:call, {:server, sname}, _msg} ->
        conf.srvs[sname].alive

      _ ->
        false
    end)
  end

  defp mail_step(ctx, _conf, name, kind, from, msg, reply, clause, effects, state) do
    {origin, client} = origin_of(ctx, from)

    base = %{
      kind: kind,
      client: client,
      origin: origin,
      message: msg,
      reply: reply,
      state: state,
      clause: clause,
      effects: effects
    }

    base =
      if origin == :server do
        Map.put(base, :from, party_of(from))
      else
        base
      end

    if ctx.mode == :multi, do: Map.put(base, :server, name), else: base
  end

  defp result_step(_ctx, _conf, name, outer, reply, clause, effects, state, :resume) do
    %{
      kind: :resume,
      server: name,
      message: outer.msg,
      reply: reply,
      state: state,
      clause: clause,
      effects: effects
    }
  end

  defp result_step(ctx, conf, name, outer, reply, clause, effects, state, :mail) do
    mail_step(
      ctx,
      conf,
      name,
      outer.kind,
      outer.from,
      outer.msg,
      reply,
      clause,
      effects,
      state
    )
  end

  defp call_out_step(_ctx, name, outer, clause, effects, sus, target, state) do
    %{
      kind: :call_out,
      server: name,
      verb: outer.kind,
      message: outer.msg,
      target: target,
      call: sus && sus.msg,
      state: state,
      clause: clause,
      effects: effects
    }
  end

  defp origin_of(ctx, {:client, idx}), do: {:client, elem(ctx.client_names, idx)}
  defp origin_of(_ctx, {:server, name}), do: {:server, party(name)}
  defp origin_of(_ctx, :timer), do: {:timer, "timer"}
  defp origin_of(_ctx, :timeout), do: {:timeout, "timeout"}
  defp origin_of(_ctx, :monitor), do: {:monitor, "monitor"}
  defp origin_of(_ctx, :exit), do: {:exit, "exit"}

  defp party_of({:server, name}), do: party(name)
  defp party_of({:muro_pid, {:client, cname}}), do: to_string(cname)
  defp party_of({:muro_pid, name}), do: party(name)
  defp party_of(name) when is_atom(name), do: party(name)
  defp party_of(other), do: inspect(other)

  defp party(name), do: Reader.format_module(name)

  defp replace_state(conf, name, state) do
    update_srv(conf, name, fn srv -> %{srv | state: state} end)
  end

  defp put_srv(conf, name, srv), do: %{conf | srvs: Map.put(conf.srvs, name, srv)}

  defp update_srv(conf, name, fun) do
    %{conf | srvs: Map.update!(conf.srvs, name, fun)}
  end

  defp put_client(conf, idx, client) do
    %{conf | clients: put_elem(conf.clients, idx, client)}
  end

  defp public_state(%{mode: :single, order: [name]}, conf), do: conf.srvs[name].state

  defp public_state(%{mode: :multi, order: names}, conf) do
    names
    |> Enum.filter(fn name -> conf.srvs[name].booted end)
    |> Map.new(fn name -> {name, conf.srvs[name].state} end)
  end

  defp quiet?(conf) do
    clients_done =
      conf.clients
      |> Tuple.to_list()
      |> Enum.all?(fn
        {:done, [], :none} -> true
        {:dead, [], :none} -> true
        _ -> false
      end)

    servers_quiet =
      Enum.all?(conf.srvs, fn {_name, srv} ->
        not srv.alive or
          (srv.status == :ready and srv.mb == [] and srv.timeout == nil)
      end)

    clients_done and servers_quiet and conf.timers == []
  end

  defp check_ensures(ctx, conf) do
    if quiet?(conf) do
      check_pred(ctx.spec.ensures, public_state(ctx, conf), "ensures")
    else
      :ok
    end
  end

  defp check_pred(nil, _state, _kind), do: :ok

  defp check_pred(pred, state, kind) do
    case Spec.eval_predicate(pred, state) do
      {:ok, true} -> :ok
      {:ok, false} -> {:fail, "#{kind} failed: #{pred.text}"}
      {:error, msg} -> {:fail, "#{kind} error (#{pred.text}): #{msg}"}
    end
  end

  defp wait_cycle(conf) do
    waits =
      for {name, %{alive: true, status: {:wait, %{target: target}}}} <- conf.srvs, into: %{} do
        {name, target}
      end

    if map_size(waits) == 0 do
      nil
    else
      waits
      |> Map.keys()
      |> Enum.sort()
      |> find_wait_cycle(waits, MapSet.new())
    end
  end

  defp find_wait_cycle([], _waits, _done), do: nil

  defp find_wait_cycle([start | rest], waits, done) do
    if MapSet.member?(done, start) do
      find_wait_cycle(rest, waits, done)
    else
      case walk_wait(start, waits, done, [], MapSet.new()) do
        {:cycle, nodes} ->
          Enum.map(nodes, fn name -> {name, Map.fetch!(waits, name)} end)

        {:done, done1} ->
          find_wait_cycle(rest, waits, done1)
      end
    end
  end

  defp walk_wait(node, waits, done, path, in_path) do
    cond do
      MapSet.member?(in_path, node) ->
        {:cycle, extract_wait_cycle(path, node, [])}

      MapSet.member?(done, node) ->
        {:done, Enum.reduce(path, done, &MapSet.put(&2, &1))}

      true ->
        case Map.fetch(waits, node) do
          {:ok, next} ->
            walk_wait(next, waits, done, [node | path], MapSet.put(in_path, node))

          :error ->
            {:done, Enum.reduce([node | path], done, &MapSet.put(&2, &1))}
        end
    end
  end

  defp extract_wait_cycle([node | _rest], node, acc), do: [node | acc]
  defp extract_wait_cycle([x | rest], node, acc), do: extract_wait_cycle(rest, node, [x | acc])

  defp deadlock_reason(conf) do
    conf.srvs
    |> Enum.flat_map(fn {name, srv} ->
      case srv do
        %{alive: true, status: {:wait, w}} -> [{name, w.target}]
        _ -> []
      end
    end)
    |> format_deadlock()
  end

  defp format_deadlock(edges) do
    waits =
      edges
      |> Enum.map(fn {name, target} -> "#{party(name)} waits for #{party(target)}" end)
      |> Enum.sort()

    detail =
      if waits == [] do
        "no process can progress"
      else
        Enum.join(waits, "; ")
      end

    "deadlock (#{detail})"
  end

  defp canon(conf) do
    %{
      srvs: conf.srvs,
      clients: conf.clients,
      timers: Enum.sort(conf.timers),
      monitors: Enum.sort(conf.monitors),
      links: conf.links |> Enum.uniq() |> Enum.sort(),
      next_ref: conf.next_ref
    }
  end

  defp ok_report(ctx, states, transitions, cache, reduction \\ :none) do
    %{
      module: ctx.module,
      upgrade_module: nil,
      server_names: ctx.server_names,
      states: states,
      transitions: transitions,
      evaluated: cache,
      reduction: reduction
    }
  end

  defp violation(ctx, trace, reason, state, states, transitions, cache, reduction \\ :none) do
    {:violation,
     %{
       module: ctx.module,
       upgrade_module: nil,
       server_names: ctx.server_names,
       reason: reason,
       trace: trace,
       final_state: state,
       states: states,
       transitions: transitions,
       evaluated: cache,
       reduction: reduction
     }}
  end

  defp label(ctx) do
    case ctx.server_names do
      names when is_list(names) -> Enum.map_join(names, ", ", &party/1)
      _ -> party(ctx.module)
    end
  end

  defp raised_text(:handle_call, err, msg),
    do: "handle_call/3 raised #{err} on #{format_val(msg)}"

  defp raised_text(:handle_cast, err, msg),
    do: "handle_cast/2 raised #{err} on #{format_val(msg)}"

  defp raised_text(:handle_info, err, msg),
    do: "handle_info/2 raised #{err} on #{format_val(msg)}"

  defp raised_text(other, err, msg), do: "#{other} raised #{err} on #{format_val(msg)}"

  defp format_clause_refusal(ctx, name, clause, reason) do
    lowered = ctx.books[name]

    case clause do
      %{file: file, line: line, module: mod, callback: cb, arity: arity} ->
        "#{file}:#{line}: #{Reader.format_module(mod)}:#{cb}/#{arity}: #{reason}"

      _ ->
        "#{lowered.file}:1: #{Reader.format_module(lowered.module)}: #{reason}"
    end
  end

  defp clause_file(%{file: file}, _fallback) when is_binary(file), do: file
  defp clause_file(_, fallback), do: fallback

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

  defp advance_after_reply(_cname, steps, reply),
    do: {:ok, client_ready_or_done(steps, {:ok, reply})}

  defp find_reply_branch([], _reply), do: :nomatch

  defp find_reply_branch([{pat, _text, steps} | rest], reply) do
    case Spec.match_pattern(pat, reply) do
      {:ok, _} -> {:ok, steps}
      :nomatch -> find_reply_branch(rest, reply)
    end
  end

  defp client_ready_or_done([], _last), do: {:done, [], :none}

  defp client_ready_or_done(steps, last_reply) do
    kept = if needs_reply?(steps), do: last_reply, else: :none
    {:ready, steps, kept}
  end

  defp needs_reply?([]), do: false
  defp needs_reply?([{:call, _, _} | _]), do: false
  defp needs_reply?([{:call, _, _, _} | _]), do: false
  defp needs_reply?([{:client_exit, _} | _]), do: false
  defp needs_reply?([{:client_crash, _} | _]), do: false
  defp needs_reply?([{:if_reply, _, _, _, _} | _]), do: true
  defp needs_reply?([{:case_reply, _} | _]), do: true

  defp needs_reply?([{:branch, l, r} | rest]),
    do: needs_reply?(l) or needs_reply?(r) or needs_reply?(rest)

  defp needs_reply?([{:repeat, body} | rest]),
    do: needs_reply?(body) or needs_reply?(rest)

  defp needs_reply?([{:loop, body} | _rest]),
    do: needs_reply?(body)

  defp needs_reply?([_ | rest]), do: needs_reply?(rest)

  defp format_val(val), do: inspect(val, charlists: :as_lists)
end
