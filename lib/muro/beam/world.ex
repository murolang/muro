defmodule Muro.Beam.World do
  @moduledoc """
  Bounded breadth-first explorer for one or more OTP servers.

  Lowered callbacks stay pure. Sends, casts, `send_after`, and suspending
  `GenServer.call`s come back as data (`effects` and `suspend`) and this module
  turns them into mailbox transitions. A call inside a callback blocks that
  server until the reply, so a call cycle is a deadlock. Timers are messages
  that may arrive at any later point. An integer timeout (including 0) arms a
  `:timeout` info only while that server's mailbox is empty. `:infinity` and
  `:hibernate` do not. Pending timers are delivered before a run is complete,
  so `ensures` is not checked while a timer is still outstanding.
  """

  alias Muro.Beam.{Lower, Reader, Spec}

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
        lowered: lowered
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
          entry = %{name: srv.name, module: srv.module, init: srv.init, lowered: lowered}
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
    fuel = Keyword.get(opts, :fuel, Lower.default_fuel())
    max_states = Keyword.get(opts, :max_states, @default_max_states)
    names = Enum.map(entries, & &1.name)
    first = hd(entries)

    client_names = spec.clients |> Enum.map(& &1.name) |> List.to_tuple()

    clients =
      spec.clients
      |> Enum.map(fn %{steps: steps} -> client_ready_or_done(steps, :none) end)
      |> List.to_tuple()

    srvs =
      Map.new(entries, fn e ->
        {e.name, %{state: nil, mb: [], status: :ready, timeout: nil, alive: false, booted: false}}
      end)

    ctx = %{
      mode: mode,
      module: first.module,
      server_names: if(mode == :multi, do: names, else: nil),
      order: names,
      books: Map.new(entries, fn e -> {e.name, e.lowered} end),
      entries: entries,
      spec: spec,
      client_names: client_names,
      fuel: fuel,
      max_states: max_states,
      init_steps: []
    }

    conf0 = canon(%{srvs: srvs, clients: clients, timers: []})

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
              queue = :queue.in({conf, []}, :queue.new())
              visited = MapSet.new([conf])
              bfs(ctx, queue, visited, 0, cache)
            end
        end
    end
  end

  defp boot(_ctx, conf, [], steps, cache), do: {:ok, canon(conf), Enum.reverse(steps), cache}

  defp boot(ctx, conf, [entry | rest], steps, cache) do
    case eval_cb(ctx, entry.name, :init, entry.init, nil, cache) do
      {:error, msg} ->
        {:error, msg}

      {:ok, res, cache1} ->
        case res.value do
          :suspend ->
            file = clause_file(res.clause, ctx.books[entry.name].file)
            {:error, "#{file}: GenServer.call/2 inside init/1 is not supported"}

          {:beam_error, err} ->
            srv = %{
              state: {:beam_error, err},
              mb: [],
              status: :ready,
              timeout: nil,
              alive: false,
              booted: true
            }

            conf = put_srv(conf, entry.name, srv)
            step = init_step(ctx, conf, entry, res, [])

            {:violation, "init/1 raised #{err}", Enum.reverse([step | steps]),
             public_state(ctx, conf), cache1}

          {:ok, state} ->
            srv = %{state: state, mb: [], status: :ready, timeout: nil, alive: true, booted: true}
            conf = put_srv(conf, entry.name, srv)

            case apply_effects(conf, entry.name, res.effects) do
              {:error, msg} ->
                {:error, msg}

              {:violation, reason} ->
                step = init_step(ctx, conf, entry, res, res.effects)

                {:violation, reason, Enum.reverse([step | steps]), public_state(ctx, conf),
                 cache1}

              {:ok, conf1} ->
                step = init_step(ctx, conf1, entry, res, res.effects)

                # A multi-server invariant can name every server, so it runs
                # only after the last init. A state of `nil` is a real state.
                case invariant_after_init(ctx, conf1, rest) do
                  :ok ->
                    boot(ctx, conf1, rest, [step | steps], cache1)

                  {:fail, reason} ->
                    {:violation, reason, Enum.reverse([step | steps]), public_state(ctx, conf1),
                     cache1}
                end
            end

          other ->
            {:error,
             "#{ctx.books[entry.name].file}: #{Reader.format_module(entry.module)}:init/1 returned unexpected value #{inspect(other)}"}
        end
    end
  end

  defp invariant_after_init(_ctx, _conf, rest) when rest != [], do: :ok

  defp invariant_after_init(ctx, conf, []) do
    check_pred(ctx.spec.invariant, public_state(ctx, conf), "invariant")
  end

  defp init_step(ctx, conf, entry, res, effects) do
    base = %{
      kind: :init,
      arg: entry.init,
      state: public_state(ctx, conf),
      clause: res.clause,
      effects: effects
    }

    if ctx.mode == :multi, do: Map.put(base, :server, entry.name), else: base
  end

  defp bfs(ctx, queue, visited, transitions, cache) do
    case :queue.out(queue) do
      {:empty, _} ->
        {:ok, ok_report(ctx, MapSet.size(visited), transitions, cache)}

      {{:value, {conf, rev_trace}}, queue1} ->
        case expand(ctx, conf, cache) do
          {:error, msg} ->
            {:error, msg}

          {:violation, reason, step, state, cache1} ->
            full = ctx.init_steps ++ Enum.reverse([step | rev_trace])
            violation(ctx, full, reason, state, MapSet.size(visited), transitions + 1, cache1)

          {:deadlock, reason, step, state, cache1} ->
            full = ctx.init_steps ++ Enum.reverse(rev_trace) ++ [step]
            violation(ctx, full, reason, state, MapSet.size(visited), transitions, cache1)

          {:ok, nexts, cache1} ->
            enqueue_nexts(ctx, nexts, rev_trace, queue1, visited, transitions, cache1)
        end
    end
  end

  defp enqueue_nexts(ctx, [], _rev, queue, visited, transitions, cache) do
    bfs(ctx, queue, visited, transitions, cache)
  end

  defp enqueue_nexts(ctx, [{conf, step} | rest], rev, queue, visited, transitions, cache) do
    transitions1 = transitions + 1
    next_rev = if step.kind == :local, do: rev, else: [step | rev]

    case check_ensures(ctx, conf) do
      {:fail, reason} ->
        full = ctx.init_steps ++ Enum.reverse(next_rev)

        violation(
          ctx,
          full,
          reason,
          public_state(ctx, conf),
          MapSet.size(visited) + if(MapSet.member?(visited, conf), do: 0, else: 1),
          transitions1,
          cache
        )

      :ok ->
        if MapSet.member?(visited, conf) do
          enqueue_nexts(ctx, rest, rev, queue, visited, transitions1, cache)
        else
          if MapSet.size(visited) >= ctx.max_states do
            {:error,
             "beam #{label(ctx)}: more than #{ctx.max_states} reachable states (raise --max-states; this is not acceptance)"}
          else
            visited1 = MapSet.put(visited, conf)
            queue1 = :queue.in({conf, next_rev}, queue)
            enqueue_nexts(ctx, rest, rev, queue1, visited1, transitions1, cache)
          end
        end
    end
  end

  defp expand(ctx, conf, cache) do
    case wait_cycle(conf) do
      edges when is_list(edges) ->
        reason = format_deadlock(edges)
        state = public_state(ctx, conf)
        {:deadlock, reason, %{kind: :deadlock, detail: reason, state: state}, state, cache}

      nil ->
        with {:ok, client_nexts} <- expand_clients(ctx, conf),
             {:ok, timer_nexts} <- expand_timers(ctx, conf),
             {:ok, server_nexts, cache1} <- expand_servers(ctx, conf, cache) do
          nexts = client_nexts ++ timer_nexts ++ server_nexts

          if nexts == [] and not quiet?(conf) do
            reason = deadlock_reason(conf)
            state = public_state(ctx, conf)
            {:deadlock, reason, %{kind: :deadlock, detail: reason, state: state}, state, cache1}
          else
            {:ok, nexts, cache1}
          end
        else
          {:violation, reason, step, state} ->
            {:violation, reason, step, state, cache}

          {:violation, reason, step, state, cache1} ->
            {:violation, reason, step, state, cache1}

          {:error, _} = err ->
            err
        end
    end
  end

  defp expand_clients(ctx, conf) do
    count = tuple_size(conf.clients)

    Enum.reduce_while(0..(count - 1)//1, {:ok, []}, fn idx, {:ok, acc} ->
      case elem(conf.clients, idx) do
        {:ready, [step | rest], last_reply} ->
          cname = elem(ctx.client_names, idx)

          case step_client(ctx, conf, idx, cname, step, rest, last_reply) do
            {:ok, nexts} -> {:cont, {:ok, acc ++ nexts}}
            {:violation, _, _, _} = err -> {:halt, err}
          end

        _ ->
          {:cont, {:ok, acc}}
      end
    end)
  end

  defp step_client(ctx, conf, idx, cname, {:cast, msg}, rest, last_reply) do
    enqueue_client(ctx, conf, idx, cname, :cast, nil, msg, rest, last_reply, nil)
  end

  defp step_client(ctx, conf, idx, cname, {:cast, server, msg}, rest, last_reply) do
    enqueue_client(ctx, conf, idx, cname, :cast, server, msg, rest, last_reply, nil)
  end

  defp step_client(ctx, conf, idx, cname, {:info, msg}, rest, last_reply) do
    enqueue_client(ctx, conf, idx, cname, :info, nil, msg, rest, last_reply, nil)
  end

  defp step_client(ctx, conf, idx, cname, {:info, server, msg}, rest, last_reply) do
    enqueue_client(ctx, conf, idx, cname, :info, server, msg, rest, last_reply, nil)
  end

  defp step_client(ctx, conf, idx, cname, {:call, msg, opts}, rest, _last) do
    enqueue_client(ctx, conf, idx, cname, :call, nil, msg, rest, :none, opts)
  end

  defp step_client(ctx, conf, idx, cname, {:call, server, msg, opts}, rest, _last) do
    enqueue_client(ctx, conf, idx, cname, :call, server, msg, rest, :none, opts)
  end

  defp step_client(_ctx, conf, idx, cname, {:branch, left, right}, rest, last_reply) do
    c1 = client_ready_or_done(left ++ rest, last_reply)
    c2 = client_ready_or_done(right ++ rest, last_reply)

    n1 = {canon(put_client(conf, idx, c1)), %{kind: :branch, client: cname, choice: 1}}
    n2 = {canon(put_client(conf, idx, c2)), %{kind: :branch, client: cname, choice: 2}}
    {:ok, [n1, n2]}
  end

  defp step_client(ctx, conf, idx, cname, {:if_reply, pat, _text, then_s, else_s}, rest, last) do
    case last do
      :none ->
        state = public_state(ctx, conf)

        {:violation, "client #{cname} used if_reply before any call",
         %{kind: :client_error, client: cname, state: state}, state}

      {:ok, reply} ->
        chosen =
          case Spec.match_pattern(pat, reply) do
            {:ok, _} -> then_s ++ rest
            :nomatch -> else_s ++ rest
          end

        c_next = client_ready_or_done(chosen, last)
        {:ok, [{canon(put_client(conf, idx, c_next)), %{kind: :local}}]}
    end
  end

  defp step_client(ctx, conf, idx, cname, {:case_reply, clauses}, rest, last) do
    case last do
      :none ->
        state = public_state(ctx, conf)

        {:violation, "client #{cname} used case_reply before any call",
         %{kind: :client_error, client: cname, state: state}, state}

      {:ok, reply} ->
        case find_reply_branch(clauses, reply) do
          {:ok, branch} ->
            c_next = client_ready_or_done(branch ++ rest, last)
            {:ok, [{canon(put_client(conf, idx, c_next)), %{kind: :local}}]}

          :nomatch ->
            state = public_state(ctx, conf)

            {:violation,
             "reply #{format_val(reply)} for client #{cname} matched no case_reply branch",
             %{kind: :client_error, client: cname, state: state}, state}
        end
    end
  end

  defp enqueue_client(ctx, conf, idx, cname, kind, server, msg, rest, last_reply, opts) do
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
            :call -> %{kind: :enqueue_call, client: cname, message: msg}
            :cast -> %{kind: :enqueue_cast, client: cname, message: msg}
            :info -> %{kind: :local}
          end

        {:ok, [{conf1, step}]}

      {:error, reason} ->
        state = public_state(ctx, conf)

        {:violation, reason, %{kind: :client_error, client: cname, state: state}, state}
    end
  end

  defp client_after_send(:call, rest, _last, opts) do
    {{:waiting, opts.expect, opts.expect_text}, rest, :none}
  end

  defp client_after_send(_kind, rest, last_reply, _opts) do
    client_ready_or_done(rest, last_reply)
  end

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

        {:ok, {conf1, %{kind: :local}}}

      {:error, reason} ->
        state = public_state(ctx, conf)
        {:violation, reason, %{kind: :client_error, client: "timer", state: state}, state}
    end
  end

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
      # Mail queued while the server was alive stays in the mailbox after
      # `{:stop, ...}`. OTP discards that cast or info. A call stays a refusal:
      # the caller is blocked, and this model has no `:DOWN`. Clearing the
      # mailbox here would hide that call. A cast, call, send, or info aimed
      # at a server that is already down is refused at enqueue time.
      not srv.alive and blocked_call?(srv.mb) ->
        state = public_state(ctx, conf)

        {:violation, "server #{party(name)} is down",
         %{kind: :server_down, server: party(name), state: state}, state, cache}

      not srv.alive ->
        {:ok, [], cache}

      match?({:resume, _}, srv.status) ->
        {:resume, w} = srv.status
        run_resume(ctx, conf, name, w, cache)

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

    case eval_cb(ctx, name, kind, msg, conf.srvs[name].state, cache) do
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
        interpret(ctx, conf, name, outer, res, cache1)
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

  defp interpret(ctx, conf, name, outer, res, cache, phase \\ :mail) do
    case res.value do
      :suspend ->
        suspend(ctx, conf, name, outer, res, cache)

      {:beam_error, err} ->
        state = public_state(ctx, replace_state(conf, name, {:beam_error, err}))
        step = result_step(ctx, conf, name, outer, {:beam_error, err}, res, state, phase)
        {:violation, raised_text(outer.callback, err, outer.msg), step, state, cache}

      value ->
        case classify(outer.callback, value) do
          {:stop_noreply, reason, new_state} ->
            # The trace lists `res.effects`. Apply them, as on any other
            # callback return, then still refuse: the caller never gets a reply.
            case apply_effects(conf, name, res.effects) do
              {:error, msg} ->
                {:error, msg}

              {:violation, fx_reason} ->
                conf1 = replace_state(conf, name, new_state)
                state = public_state(ctx, conf1)
                step = result_step(ctx, conf1, name, outer, :no_reply, res, state, phase)
                {:violation, fx_reason, step, state, cache}

              {:ok, conf1} ->
                conf2 = replace_state(conf1, name, new_state)
                state = public_state(ctx, conf2)
                step = result_step(ctx, conf2, name, outer, :no_reply, res, state, phase)

                {:violation,
                 "server #{party(name)} stopped (#{format_val(reason)}) without a reply", step,
                 state, cache}
            end

          {:ok, reply, new_state, timeout_spec} ->
            finish(ctx, conf, name, outer, res, reply, new_state, timeout_spec, cache, phase)

          {:error, msg} ->
            {:error, msg <> " on #{format_val(outer.msg)}"}
        end
    end
  end

  defp suspend(ctx, conf, name, outer, res, cache) do
    case apply_effects(conf, name, res.effects) do
      {:error, msg} ->
        {:error, msg}

      {:violation, reason} ->
        state = public_state(ctx, conf)
        target = if res.suspend, do: party_of(res.suspend.target), else: nil
        step = call_out_step(ctx, name, outer, res, target, state)
        {:violation, reason, step, state, cache}

      {:ok, conf1} ->
        sus = res.suspend

        case resolve_dest(conf1.srvs, sus.target) do
          {:error, reason} ->
            state = public_state(ctx, conf1)
            step = call_out_step(ctx, name, outer, res, party_of(sus.target), state)
            {:violation, reason, step, state, cache}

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
              clause: res.clause
            }

            conf2 =
              conf1
              |> update_srv(name, fn srv -> %{srv | status: {:wait, wait}} end)
              |> update_srv(target, fn srv ->
                %{srv | mb: srv.mb ++ [{:call, {:server, name}, sus.msg}], timeout: nil}
              end)
              |> canon()

            state = public_state(ctx, conf2)
            step = call_out_step(ctx, name, outer, res, target, state)
            {:ok, [{conf2, step}], cache}
        end
    end
  end

  defp finish(ctx, conf, name, outer, res, reply, new_state, timeout_spec, cache, phase) do
    case apply_effects(conf, name, res.effects) do
      {:error, msg} ->
        {:error, msg}

      {:violation, reason} ->
        conf1 = replace_state(conf, name, new_state)
        state = public_state(ctx, conf1)
        step = result_step(ctx, conf1, name, outer, reply, res, state, phase)
        {:violation, reason, step, state, cache}

      {:ok, conf1} ->
        case norm_timeout(timeout_spec) do
          {:bad, reason} ->
            conf2 = replace_state(conf1, name, new_state)
            state = public_state(ctx, conf2)
            step = result_step(ctx, conf2, name, outer, reply, res, state, phase)
            {:violation, reason, step, state, cache}

          {:ok, :stop, _reason} ->
            conf2 =
              update_srv(conf1, name, fn srv ->
                %{srv | state: new_state, status: :ready, timeout: nil, alive: false}
              end)

            deliver(ctx, conf2, name, outer, res, reply, cache, phase, new_state)

          {:ok, timeout} ->
            conf2 =
              update_srv(conf1, name, fn srv ->
                %{
                  srv
                  | state: new_state,
                    status: :ready,
                    timeout: if(srv.mb == [], do: timeout, else: nil),
                    alive: true
                }
              end)

            deliver(ctx, conf2, name, outer, res, reply, cache, phase, new_state)
        end
    end
  end

  defp deliver(ctx, conf, name, outer, res, reply, cache, phase, new_state) do
    with {:ok, conf1} <- deliver_reply(ctx, conf, outer, reply) do
      conf1 = canon(conf1)
      state = public_state(ctx, conf1)
      step = result_step(ctx, conf1, name, outer, reply, res, state, phase)

      case check_pred(ctx.spec.invariant, state, "invariant") do
        :ok -> {:ok, [{conf1, step}], cache}
        {:fail, reason} -> {:violation, reason, step, state, cache}
      end
    else
      {:fail, reason} ->
        state = public_state(ctx, replace_state(conf, name, new_state))
        step = result_step(ctx, conf, name, outer, reply, res, state, phase)
        {:violation, reason, step, state, cache}
    end
  end

  defp deliver_reply(ctx, conf, %{kind: :call, from: {:client, idx}}, reply) do
    {{:waiting, expect, text}, rest, _} = elem(conf.clients, idx)
    cname = elem(ctx.client_names, idx)

    with :ok <- check_expect(cname, expect, text, reply),
         {:ok, next_c} <- advance_after_reply(cname, rest, reply) do
      {:ok, put_client(conf, idx, next_c)}
    end
  end

  defp deliver_reply(_ctx, conf, %{kind: :call, from: {:server, waiter}}, reply) do
    case conf.srvs[waiter].status do
      {:wait, w} ->
        {:ok,
         update_srv(conf, waiter, fn srv ->
           %{srv | status: {:resume, Map.put(w, :reply, reply)}}
         end)}

      other ->
        {:fail, "internal reply to #{party(waiter)} but it is #{inspect(other)}"}
    end
  end

  defp deliver_reply(_ctx, conf, _outer, _reply), do: {:ok, conf}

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

  defp eval_cb(ctx, name, kind, msg, state, cache) do
    key = cache_key(ctx.mode, name, kind, msg, state)

    case Map.fetch(cache, key) do
      {:ok, res} ->
        {:ok, res, cache}

      :error ->
        lowered = ctx.books[name]
        self_name = name

        result =
          case kind do
            :init -> Lower.eval_init(lowered, msg, ctx.fuel, self_name)
            :call -> Lower.eval_call(lowered, msg, state, ctx.fuel, self_name)
            :cast -> Lower.eval_cast(lowered, msg, state, ctx.fuel, self_name)
            :info -> Lower.eval_info(lowered, msg, state, ctx.fuel, self_name)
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

  defp cache_key(:single, _name, :init, arg, _state), do: {:init, arg}
  defp cache_key(:single, _name, kind, msg, state), do: {kind, msg, state}
  defp cache_key(:multi, name, :init, arg, _state), do: {:init, name, arg}
  defp cache_key(:multi, name, kind, msg, state), do: {kind, name, msg, state}

  defp cont_key(:single, _name, cb, id, reply, locals), do: {:cont, cb, id, reply, locals}
  defp cont_key(:multi, name, cb, id, reply, locals), do: {:cont, name, cb, id, reply, locals}

  defp callback_of(:call), do: :handle_call
  defp callback_of(:cast), do: :handle_cast
  defp callback_of(:info), do: :handle_info

  defp blocked_call?(mb) do
    Enum.any?(mb, fn
      {:call, _from, _msg} -> true
      _ -> false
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

  defp result_step(_ctx, _conf, name, outer, reply, res, state, :resume) do
    %{
      kind: :resume,
      server: name,
      message: outer.msg,
      reply: reply,
      state: state,
      clause: res.clause,
      effects: res.effects
    }
  end

  defp result_step(ctx, conf, name, outer, reply, res, state, :mail) do
    mail_step(
      ctx,
      conf,
      name,
      outer.kind,
      outer.from,
      outer.msg,
      reply,
      res.clause,
      res.effects,
      state
    )
  end

  defp call_out_step(_ctx, name, outer, res, target, state) do
    %{
      kind: :call_out,
      server: name,
      verb: outer.kind,
      message: outer.msg,
      target: target,
      call: res.suspend && res.suspend.msg,
      state: state,
      clause: res.clause,
      effects: res.effects
    }
  end

  defp origin_of(ctx, {:client, idx}), do: {:client, elem(ctx.client_names, idx)}
  defp origin_of(_ctx, {:server, name}), do: {:server, party(name)}
  defp origin_of(_ctx, :timer), do: {:timer, "timer"}
  defp origin_of(_ctx, :timeout), do: {:timeout, "timeout"}

  defp party_of({:server, name}), do: party(name)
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
      for {name, %{status: {:wait, %{target: target}}}} <- conf.srvs, into: %{} do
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
      case srv.status do
        {:wait, w} -> [{name, w.target}]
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
    %{srvs: conf.srvs, clients: conf.clients, timers: Enum.sort(conf.timers)}
  end

  defp ok_report(ctx, states, transitions, cache) do
    %{
      module: ctx.module,
      upgrade_module: nil,
      server_names: ctx.server_names,
      states: states,
      transitions: transitions,
      evaluated: cache
    }
  end

  defp violation(ctx, trace, reason, state, states, transitions, cache) do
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
       evaluated: cache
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
      {:ok, steps} ->
        advance_after_reply(cname, steps ++ rest, reply)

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
  defp needs_reply?([{:if_reply, _, _, _, _} | _]), do: true
  defp needs_reply?([{:case_reply, _} | _]), do: true

  defp needs_reply?([{:branch, l, r} | rest]),
    do: needs_reply?(l) or needs_reply?(r) or needs_reply?(rest)

  defp needs_reply?([_ | rest]), do: needs_reply?(rest)

  defp format_val(val), do: inspect(val, charlists: :as_lists)
end
