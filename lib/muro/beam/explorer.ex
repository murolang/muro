defmodule Muro.Beam.Explorer do
  @moduledoc """
  Bounded breadth-first explorer over OTP `gen_server` / `GenServer` client
  interleavings, executing each callback transition by normalizing the lowered
  Muro book with `Muro.Check.normalize/3`.

  Semantics:
  - One server process; callbacks run one at a time to completion.
  - A `cast` is enqueued in the server mailbox and the client stays ready.
  - A `call` is enqueued in the server mailbox and the client blocks until the
    server runs `handle_call/3` and delivers its reply.
  - Mailbox order is per-sender FIFO; scheduling across clients and server
    dispatch is free.
  - `invariant` is checked after `init/1` and after every callback.
  - Optional `expect` patterns on calls are checked on delivery of the reply.
  - `ensures` is checked at every complete run (empty mailbox and every client
    finished).
  - BFS guarantees that any reported violation trace is a shortest counterexample
    in the explored transition graph.
  """

  alias Muro.Beam.{Lower, Reader, Spec}

  @default_max_states 100_000

  @doc "Default reachable-state bound."
  def default_max_states, do: @default_max_states

  @doc """
  Explore all interleavings of `spec` against `lowered` within `:max_states`
  and `:fuel`.

  Returns:
  - `{:ok, report}` when every reachable state satisfies the invariant, every
    call reply matches its `expect` pattern, and every complete run satisfies
    `ensures`.
  - `{:violation, report}` with a shortest BFS trace when a property fails.
  - `{:error, message}` when evaluation fails (such as `out of fuel`), module
    names disagree, or `--max-states` is exceeded.
  """
  def check(lowered, spec, opts \\ []) when is_map(lowered) and is_map(spec) do
    fuel = Keyword.get(opts, :fuel, Lower.default_fuel())
    max_states = Keyword.get(opts, :max_states, @default_max_states)

    with :ok <- check_module_match(lowered, spec),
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
             lowered,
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

          case check_invariant(spec, init_state) do
            :ok ->
              start_bfs(lowered, spec, init_state, init_step, eval_cache, fuel, max_states)

            {:fail, reason} ->
              {:violation,
               build_violation(lowered, [init_step], reason, init_state, 1, 0, eval_cache)}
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
    "beam #{Reader.format_module(report.module)}: holds in #{report.states} reachable states, #{report.transitions} transitions"
  end

  @doc """
  Format a failing exploration report with its shortest counterexample trace.
  """
  def format_violation(report) when is_map(report) do
    visible_steps =
      report.trace
      |> Enum.filter(&visible_step?/1)

    header = [
      "beam #{Reader.format_module(report.module)}: violation (#{report.reason})",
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

  # -- Private: BFS loop ------------------------------------------------------

  defp check_module_match(_lowered, %{module: nil}), do: :ok

  defp check_module_match(%{module: mod}, %{module: mod}), do: :ok

  defp check_module_match(%{module: loaded}, %{module: wanted, file: file}) do
    {:error,
     "#{file}: spec names module #{Reader.format_module(wanted)}, but loaded BEAM module is #{Reader.format_module(loaded)}"}
  end

  defp start_bfs(lowered, spec, init_state, init_step, eval_cache, fuel, max_states) do
    client_names = spec.clients |> Enum.map(& &1.name) |> List.to_tuple()

    clients =
      spec.clients
      |> Enum.map(fn %{steps: steps} -> client_ready_or_done(steps, :none) end)
      |> List.to_tuple()

    init_conf = {init_state, [], clients}

    if terminal?(init_conf) do
      case check_ensures(spec, init_state) do
        :ok ->
          {:ok,
           %{
             module: lowered.module,
             states: 1,
             transitions: 0,
             evaluated: eval_cache
           }}

        {:fail, reason} ->
          {:violation,
           build_violation(lowered, [init_step], reason, init_state, 1, 0, eval_cache)}
      end
    else
      ctx = %{
        lowered: lowered,
        spec: spec,
        client_names: client_names,
        init_step: init_step,
        fuel: fuel,
        max_states: max_states
      }

      queue = :queue.in({init_conf, []}, :queue.new())
      visited = MapSet.new([init_conf])

      bfs(ctx, queue, visited, 0, eval_cache)
    end
  end

  defp bfs(ctx, queue, visited, transitions, eval_cache) do
    case :queue.out(queue) do
      {:empty, _} ->
        {:ok,
         %{
           module: ctx.lowered.module,
           states: MapSet.size(visited),
           transitions: transitions,
           evaluated: eval_cache
         }}

      {{:value, {conf, rev_trace}}, queue1} ->
        case expand(ctx, conf, rev_trace, eval_cache) do
          {:error, msg} ->
            {:error, msg}

          {:violation, reason, bad_step, bad_state, eval_cache1} ->
            full_trace = [ctx.init_step | Enum.reverse([bad_step | rev_trace])]

            {:violation,
             build_violation(
               ctx.lowered,
               full_trace,
               reason,
               bad_state,
               MapSet.size(visited),
               transitions + 1,
               eval_cache1
             )}

          {:ok, nexts, eval_cache1} ->
            enqueue_nexts(ctx, nexts, rev_trace, queue1, visited, transitions, eval_cache1)
        end
    end
  end

  defp enqueue_nexts(ctx, [], _rev_trace, queue, visited, transitions, eval_cache) do
    bfs(ctx, queue, visited, transitions, eval_cache)
  end

  defp enqueue_nexts(
         ctx,
         [{next_conf, event} | rest],
         rev_trace,
         queue,
         visited,
         transitions,
         eval_cache
       ) do
    transitions1 = transitions + 1
    next_rev = [event | rev_trace]

    if terminal?(next_conf) do
      {st, _, _} = next_conf

      case check_ensures(ctx.spec, st) do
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
            eval_cache
          )

        {:fail, reason} ->
          full_trace = [ctx.init_step | Enum.reverse(next_rev)]

          {:violation,
           build_violation(
             ctx.lowered,
             full_trace,
             reason,
             st,
             MapSet.size(visited) + if(MapSet.member?(visited, next_conf), do: 0, else: 1),
             transitions1,
             eval_cache
           )}
      end
    else
      add_state_and_continue(
        ctx,
        next_conf,
        next_rev,
        rest,
        rev_trace,
        queue,
        visited,
        transitions1,
        eval_cache
      )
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
         eval_cache
       ) do
    if MapSet.member?(visited, next_conf) do
      enqueue_nexts(ctx, rest, rev_trace, queue, visited, transitions, eval_cache)
    else
      if MapSet.size(visited) >= ctx.max_states do
        {:error,
         "beam #{Reader.format_module(ctx.lowered.module)}: more than #{ctx.max_states} reachable states (raise --max-states; this is not acceptance)"}
      else
        visited1 = MapSet.put(visited, next_conf)
        queue1 = :queue.in({next_conf, next_rev}, queue)
        enqueue_nexts(ctx, rest, rev_trace, queue1, visited1, transitions, eval_cache)
      end
    end
  end

  # -- Private: transition generation -----------------------------------------

  defp expand(ctx, {server_state, mailbox, clients}, _rev_trace, eval_cache) do
    with {:ok, client_nexts} <- expand_clients(ctx, server_state, mailbox, clients, eval_cache),
         {:ok, server_nexts, eval_cache1} <-
           expand_server(ctx, server_state, mailbox, clients, eval_cache) do
      {:ok, client_nexts ++ server_nexts, eval_cache1}
    end
  end

  defp expand_clients(ctx, server_state, mailbox, clients, eval_cache) do
    count = tuple_size(clients)

    Enum.reduce_while(0..(count - 1)//1, {:ok, []}, fn idx, {:ok, acc} ->
      case elem(clients, idx) do
        {:ready, [step | rest], last_reply} ->
          cname = elem(ctx.client_names, idx)

          case step_client(idx, cname, step, rest, last_reply, server_state, mailbox, clients) do
            {:ok, nexts} ->
              {:cont, {:ok, acc ++ nexts}}

            {:violation, reason, bad_step, bad_state} ->
              {:halt, {:violation, reason, bad_step, bad_state, eval_cache}}
          end

        _ ->
          {:cont, {:ok, acc}}
      end
    end)
  end

  defp step_client(idx, cname, {:cast, msg}, rest, last_reply, server_state, mailbox, clients) do
    c_next = client_ready_or_done(rest, last_reply)
    clients1 = put_elem(clients, idx, c_next)
    next_conf = {server_state, mailbox ++ [{:cast, idx, msg}], clients1}
    {:ok, [{next_conf, %{kind: :enqueue_cast, client: cname, message: msg}}]}
  end

  defp step_client(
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
    next_conf = {server_state, mailbox ++ [{:call, idx, msg}], clients1}
    {:ok, [{next_conf, %{kind: :enqueue_call, client: cname, message: msg}}]}
  end

  defp step_client(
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
      {{server_state, mailbox, put_elem(clients, idx, c1)},
       %{kind: :branch, client: cname, choice: 1}}

    next2 =
      {{server_state, mailbox, put_elem(clients, idx, c2)},
       %{kind: :branch, client: cname, choice: 2}}

    {:ok, [next1, next2]}
  end

  defp step_client(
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
        next_conf = {server_state, mailbox, put_elem(clients, idx, c_next)}
        {:ok, [{next_conf, %{kind: :local}}]}
    end
  end

  defp step_client(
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
            next_conf = {server_state, mailbox, put_elem(clients, idx, c_next)}
            {:ok, [{next_conf, %{kind: :local}}]}

          :nomatch ->
            {:violation,
             "reply #{format_val(reply)} for client #{cname} matched no case_reply branch",
             %{kind: :client_error, client: cname, state: server_state}, server_state}
        end
    end
  end

  defp expand_server(_ctx, _server_state, [], _clients, eval_cache) do
    {:ok, [], eval_cache}
  end

  defp expand_server(ctx, server_state, [{:cast, idx, msg} | tail], clients, eval_cache) do
    cname = elem(ctx.client_names, idx)

    case eval_cached(ctx, {:cast, msg, server_state}, eval_cache) do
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

            case check_invariant(ctx.spec, new_state) do
              :ok ->
                {:ok, [{{new_state, tail, clients}, step}], eval_cache1}

              {:fail, reason} ->
                {:violation, reason, step, new_state, eval_cache1}
            end

          other ->
            {:error,
             "handle_cast/2 returned unexpected value #{inspect(other)} on #{format_val(msg)}"}
        end
    end
  end

  defp expand_server(ctx, server_state, [{:call, idx, msg} | tail], clients, eval_cache) do
    cname = elem(ctx.client_names, idx)
    {{:waiting, expect_pat, expect_text}, rest, _} = elem(clients, idx)

    case eval_cached(ctx, {:call, msg, server_state}, eval_cache) do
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
                 :ok <- check_invariant(ctx.spec, new_state),
                 {:ok, next_client} <- advance_after_reply(cname, rest, reply) do
              clients1 = put_elem(clients, idx, next_client)
              {:ok, [{{new_state, tail, clients1}, step}], eval_cache1}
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

  defp eval_cached(ctx, key, cache) do
    case Map.fetch(cache, key) do
      {:ok, res} ->
        {:ok, res, cache}

      :error ->
        result =
          case key do
            {:call, msg, state} -> Lower.eval_call(ctx.lowered, msg, state, ctx.fuel)
            {:cast, msg, state} -> Lower.eval_cast(ctx.lowered, msg, state, ctx.fuel)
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

  defp needs_reply?([_ | rest]), do: needs_reply?(rest)

  defp terminal?({_state, [], clients}) do
    clients
    |> Tuple.to_list()
    |> Enum.all?(fn
      {:done, [], :none} -> true
      _ -> false
    end)
  end

  defp terminal?(_), do: false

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

  defp check_invariant(%{invariant: nil}, _state), do: :ok

  defp check_invariant(%{invariant: pred}, state) do
    case Spec.eval_predicate(pred, state) do
      {:ok, true} -> :ok
      {:ok, false} -> {:fail, "invariant failed: #{pred.text}"}
      {:error, msg} -> {:fail, "invariant error (#{pred.text}): #{msg}"}
    end
  end

  defp check_ensures(%{ensures: nil}, _state), do: :ok

  defp check_ensures(%{ensures: pred}, state) do
    case Spec.eval_predicate(pred, state) do
      {:ok, true} -> :ok
      {:ok, false} -> {:fail, "ensures failed: #{pred.text}"}
      {:error, msg} -> {:fail, "ensures error (#{pred.text}): #{msg}"}
    end
  end

  # -- Private: trace formatting ----------------------------------------------

  defp build_violation(lowered, trace, reason, final_state, states, transitions, eval_cache) do
    %{
      module: lowered.module,
      reason: reason,
      trace: trace,
      final_state: final_state,
      states: states,
      transitions: transitions,
      evaluated: eval_cache
    }
  end

  defp visible_step?(%{kind: kind}) when kind in [:init, :call, :cast, :branch, :client_error],
    do: true

  defp visible_step?(_), do: false

  defp format_step(%{kind: :init, arg: arg, state: state, clause: clause}, idx) do
    [
      "  #{idx}. init(#{format_val(arg)}) [#{format_loc(clause)}]",
      "     state: #{format_val(state)}"
    ]
  end

  defp format_step(
         %{kind: :call, client: client, message: msg, reply: reply, state: state, clause: clause},
         idx
       ) do
    [
      "  #{idx}. #{client} call #{format_val(msg)} -> #{format_val(reply)} [#{format_loc(clause)}]",
      "     state: #{format_val(state)}"
    ]
  end

  defp format_step(
         %{kind: :cast, client: client, message: msg, reply: reply, state: state, clause: clause},
         idx
       ) do
    [
      "  #{idx}. #{client} cast #{format_val(msg)} -> #{format_val(reply)} [#{format_loc(clause)}]",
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

  defp format_loc(%{file: file, line: line}) when is_binary(file) and is_integer(line) do
    "#{file}:#{line}"
  end

  defp format_loc(_), do: "no matching clause"

  defp format_val({:beam_error, msg}), do: "error(#{msg})"
  defp format_val(val), do: inspect(val, charlists: :as_lists)
end
