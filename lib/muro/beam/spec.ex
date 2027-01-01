defmodule Muro.Beam.Spec do
  @moduledoc """
  Parser and pure evaluator for BEAM `gen_server` / `GenServer` client-behaviour
  specs.

  A spec is an Elixir map literal parsed statically via `Code.string_to_quoted/2`
  without calling `Code.eval_string/1`:

      %{
        module: :stock_server,
        init: 1,
        clients: [
          c1: [
            {:call, :available},
            {:case_reply, [
              {true, [{:call, :reserve, expect: :ok}]},
              {false, []}
            ]}
          ],
          c2: [
            {:call, :available},
            {:case_reply, [
              {true, [{:call, :reserve, expect: :ok}]},
              {false, []}
            ]}
          ]
        ],
        invariant: fn state -> state.stock >= 0 end,
        ensures: fn state -> state.stock == 0 end
      }
  """

  alias Muro.Beam.Lower

  @allowed_keys MapSet.new([
                  :module,
                  :init,
                  :may_crash,
                  :clients,
                  :invariant,
                  :ensures,
                  :upgrade,
                  :servers
                ])
  @allowed_upgrade_keys MapSet.new([:module, :old_vsn, :extra, :invariant, :ensures, :migrates])

  @doc """
  Read and parse a spec file from disk.
  """
  def parse_file(path) when is_binary(path) do
    label = display_path(path)

    case File.read(path) do
      {:ok, src} -> parse_string(src, label)
      {:error, :enoent} -> {:error, "#{label}: file not found"}
      {:error, reason} -> {:error, "#{label}: cannot read spec (#{inspect(reason)})"}
    end
  end

  @doc """
  Parse a spec from source text without evaluating arbitrary code.
  """
  def parse_string(src, label \\ "spec") when is_binary(src) and is_binary(label) do
    case Code.string_to_quoted(src, file: label, columns: true) do
      {:ok, ast} ->
        parse_top(ast, label)

      {:error, {meta, msg, token}} ->
        line = extract_line(meta)
        {:error, "#{label}:#{line}: syntax error: #{format_syntax_msg(msg)}#{token}"}
    end
  end

  @doc """
  Evaluate a parsed predicate (`invariant` or `ensures`) against a BEAM state.

  Returns `{:ok, true}`, `{:ok, false}`, or `{:error, reason}`.
  """
  def eval_predicate(nil, _state), do: {:ok, true}

  def eval_predicate(%{clauses: clauses}, state) do
    case eval_fn_clauses(clauses, [state]) do
      {:ok, true} -> {:ok, true}
      {:ok, false} -> {:ok, false}
      {:ok, other} -> {:error, "predicate returned non-boolean value #{inspect(other)}"}
      {:error, _} = err -> err
    end
  end

  @doc """
  Evaluate a parsed 2-argument relation predicate (`upgrade.migrates`) against
  the pre-upgrade and post-upgrade server states.

  Returns `{:ok, true}`, `{:ok, false}`, or `{:error, reason}`.
  """
  def eval_predicate2(nil, _old_state, _new_state), do: {:ok, true}

  def eval_predicate2(%{clauses: clauses}, old_state, new_state) do
    case eval_fn_clauses(clauses, [old_state, new_state]) do
      {:ok, true} -> {:ok, true}
      {:ok, false} -> {:ok, false}
      {:ok, other} -> {:error, "predicate returned non-boolean value #{inspect(other)}"}
      {:error, _} = err -> err
    end
  end

  @doc """
  Match a value against a parsed pattern.

  Returns `{:ok, bindings}` or `:nomatch`.
  """
  def match_pattern(pat, val, env \\ %{})

  def match_pattern({:wildcard}, _val, env), do: {:ok, env}

  def match_pattern({:var, name}, val, env) do
    case Map.fetch(env, name) do
      {:ok, existing} ->
        if existing === val, do: {:ok, env}, else: :nomatch

      :error ->
        {:ok, Map.put(env, name, val)}
    end
  end

  def match_pattern({:lit, lit}, val, env) do
    if lit === val, do: {:ok, env}, else: :nomatch
  end

  def match_pattern({:tuple, _}, {:muro_pid, _}, _env), do: :nomatch
  def match_pattern({:tuple, _}, {:muro_ref, _}, _env), do: :nomatch

  def match_pattern({:tuple, pats}, val, env) when is_tuple(val) do
    if tuple_size(val) == length(pats) do
      match_list_elems(pats, Tuple.to_list(val), env)
    else
      :nomatch
    end
  end

  def match_pattern({:tuple, _}, _val, _env), do: :nomatch

  def match_pattern({:list, pats}, val, env) when is_list(val) do
    if length(val) == length(pats) do
      match_list_elems(pats, val, env)
    else
      :nomatch
    end
  end

  def match_pattern({:list, _}, _val, _env), do: :nomatch

  def match_pattern({:cons, hpat, tpat}, [h | t], env) do
    with {:ok, env1} <- match_pattern(hpat, h, env) do
      match_pattern(tpat, t, env1)
    end
  end

  def match_pattern({:cons, _, _}, _val, _env), do: :nomatch

  def match_pattern({:map, pairs}, val, env) when is_map(val) do
    Enum.reduce_while(pairs, {:ok, env}, fn {k, vpat}, {:ok, acc} ->
      case Map.fetch(val, k) do
        {:ok, v} ->
          case match_pattern(vpat, v, acc) do
            {:ok, acc1} -> {:cont, {:ok, acc1}}
            :nomatch -> {:halt, :nomatch}
          end

        :error ->
          {:halt, :nomatch}
      end
    end)
  end

  def match_pattern({:map, _}, _val, _env), do: :nomatch

  def match_pattern({:alias, p1, p2}, val, env) do
    with {:ok, env1} <- match_pattern(p1, val, env) do
      match_pattern(p2, val, env1)
    end
  end

  defp match_list_elems([], [], env), do: {:ok, env}

  defp match_list_elems([p | ps], [v | vs], env) do
    with {:ok, env1} <- match_pattern(p, v, env) do
      match_list_elems(ps, vs, env1)
    end
  end

  # -- Top-level spec parsing -------------------------------------------------

  defp parse_top({:%{}, meta, pairs}, label) when is_list(pairs) do
    with {:ok, raw_map} <- collect_top_keys(pairs, label, %{}),
         {:ok, servers} <- parse_opt_servers(raw_map, label),
         {:ok, mod} <- parse_single_module(raw_map, label, servers),
         {:ok, init_arg} <- parse_init_field(raw_map, meta, label, servers),
         {:ok, may_crash} <- parse_single_may_crash(raw_map, label, servers),
         {:ok, clients} <- parse_required_clients(raw_map, meta, label),
         :ok <- refuse_unaddressed(servers, clients, label),
         {:ok, invariant} <- parse_opt_pred(raw_map, :invariant, label),
         {:ok, ensures} <- parse_opt_pred(raw_map, :ensures, label),
         {:ok, upgrade} <- parse_opt_upgrade(raw_map, label) do
      {:ok,
       %{
         file: label,
         module: mod,
         init: init_arg,
         may_crash: may_crash,
         clients: clients,
         invariant: invariant,
         ensures: ensures,
         upgrade: upgrade,
         servers: servers
       }}
    end
  end

  defp parse_top(other, label) do
    {:error, spec_err(label, other, "spec must be a map literal %{...}")}
  end

  defp collect_top_keys([], _label, acc), do: {:ok, acc}

  defp collect_top_keys([{k, v} | rest], label, acc) when is_atom(k) do
    cond do
      not MapSet.member?(@allowed_keys, k) ->
        {:error, spec_err(label, v, "unknown spec key #{inspect(k)}")}

      Map.has_key?(acc, k) ->
        {:error, spec_err(label, v, "duplicate spec key #{inspect(k)}")}

      true ->
        collect_top_keys(rest, label, Map.put(acc, k, v))
    end
  end

  defp collect_top_keys([{k, _v} | _rest], label, _acc) do
    {:error, spec_err(label, k, "spec keys must be atoms")}
  end

  defp collect_top_keys([other | _rest], label, _acc) do
    if map_update_ast?(other) do
      {:error, spec_err(label, other, "map update is not supported")}
    else
      {:error, spec_err(label, other, "spec keys must be atoms")}
    end
  end

  defp parse_opt_servers(raw_map, label) do
    case Map.fetch(raw_map, :servers) do
      :error ->
        {:ok, nil}

      {:ok, {:%{}, meta, pairs}} when is_list(pairs) ->
        with :ok <- map_update_error(meta, pairs, label) do
          parse_server_entries(pairs, label)
        end

      {:ok, list} when is_list(list) and list != [] ->
        parse_server_entries(list, label)

      {:ok, []} ->
        {:error, spec_err(label, [], ":servers must list at least one server")}

      {:ok, other} ->
        {:error, spec_err(label, other, ":servers must be a map or a keyword list of servers")}
    end
  end

  defp parse_server_entries(pairs, label) do
    Enum.reduce_while(pairs, {:ok, [], MapSet.new()}, fn pair, {:ok, acc, seen} ->
      case parse_server_entry(pair, label) do
        {:ok, entry} ->
          if MapSet.member?(seen, entry.name) do
            {:halt,
             {:error, spec_err(label, pair, "duplicate server name #{inspect(entry.name)}")}}
          else
            {:cont, {:ok, acc ++ [entry], MapSet.put(seen, entry.name)}}
          end

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, [], _seen} ->
        {:error, spec_err(label, pairs, ":servers must list at least one server")}

      {:ok, entries, _seen} ->
        {:ok, entries}

      {:error, _} = err ->
        err
    end
  end

  defp parse_server_entry({name_ast, cfg}, label) do
    with {:ok, name} <- parse_server_name(name_ast, label),
         {:ok, module, init, may_crash} <- parse_server_cfg(cfg, label) do
      {:ok, %{name: name, module: module, init: init, may_crash: may_crash}}
    end
  end

  defp parse_server_entry(other, label) do
    {:error, spec_err(label, other, "server entry must be name: %{module: ..., init: ...}")}
  end

  defp parse_server_cfg({:%{}, meta, pairs}, label) when is_list(pairs) do
    with :ok <- map_update_error(meta, pairs, label) do
      parse_server_cfg_pairs(pairs, label)
    end
  end

  defp parse_server_cfg(list, label) when is_list(list) do
    parse_server_cfg_pairs(list, label)
  end

  defp parse_server_cfg(other, label) do
    {:error, spec_err(label, other, "server config must be a map %{module: ..., init: ...}")}
  end

  defp parse_server_cfg_pairs(pairs, label) do
    allowed = MapSet.new([:module, :init, :may_crash])

    Enum.reduce_while(pairs, {:ok, %{}}, fn
      {k, v}, {:ok, acc} when is_atom(k) ->
        cond do
          not MapSet.member?(allowed, k) ->
            {:halt, {:error, spec_err(label, v, "unknown server key #{inspect(k)}")}}

          Map.has_key?(acc, k) ->
            {:halt, {:error, spec_err(label, v, "duplicate server key #{inspect(k)}")}}

          true ->
            {:cont, {:ok, Map.put(acc, k, v)}}
        end

      other, _acc ->
        {:halt, {:error, spec_err(label, other, "server config keys must be atoms")}}
    end)
    |> case do
      {:ok, cfg} ->
        with {:ok, module} <- parse_server_module(cfg, label),
             {:ok, init} <- parse_server_init(cfg, label),
             {:ok, may_crash} <- parse_server_may_crash(cfg, label) do
          {:ok, module, init, may_crash}
        end

      {:error, _} = err ->
        err
    end
  end

  defp parse_server_may_crash(%{may_crash: b}, _label) when is_boolean(b), do: {:ok, b}

  defp parse_server_may_crash(%{may_crash: other}, label) do
    {:error, spec_err(label, other, "server :may_crash must be a boolean")}
  end

  defp parse_server_may_crash(_cfg, _label), do: {:ok, false}

  defp parse_server_module(%{module: ast}, label) do
    case parse_module_ast(ast, label) do
      {:ok, nil} -> {:error, spec_err(label, ast, "server :module is required")}
      other -> other
    end
  end

  defp parse_server_module(cfg, label) do
    {:error, spec_err(label, cfg[:init] || cfg, "server config is missing :module")}
  end

  defp parse_server_init(%{init: ast}, label), do: parse_literal(ast, label)

  defp parse_server_init(cfg, label) do
    {:error, spec_err(label, cfg[:module] || cfg, "server config is missing :init")}
  end

  defp parse_module_ast(atom, _label) when is_atom(atom), do: {:ok, atom}

  defp parse_module_ast({:__aliases__, _, parts}, label) do
    if Enum.all?(parts, &is_atom/1) do
      {:ok, Module.concat(parts)}
    else
      {:error,
       spec_err(label, {:__aliases__, [], parts}, "module must be an atom or module name")}
    end
  end

  defp parse_module_ast(other, label) do
    {:error, spec_err(label, other, "module must be an atom or module name")}
  end

  defp parse_single_module(raw_map, label, servers) when is_list(servers) do
    if Map.has_key?(raw_map, :module) do
      {:error, spec_err(label, raw_map[:module], "spec cannot set both :servers and :module")}
    else
      {:ok, nil}
    end
  end

  defp parse_single_module(raw_map, label, _servers), do: parse_opt_module(raw_map, label)

  defp parse_init_field(raw_map, _meta, label, servers) when is_list(servers) do
    if Map.has_key?(raw_map, :init) do
      {:error, spec_err(label, raw_map[:init], "spec cannot set both :servers and :init")}
    else
      {:ok, nil}
    end
  end

  defp parse_init_field(raw_map, meta, label, _servers),
    do: parse_required_init(raw_map, meta, label)

  defp parse_single_may_crash(raw_map, label, servers) when is_list(servers) do
    if Map.has_key?(raw_map, :may_crash) do
      {:error,
       spec_err(
         label,
         raw_map[:may_crash],
         "spec cannot set both :servers and top-level :may_crash"
       )}
    else
      {:ok, false}
    end
  end

  defp parse_single_may_crash(raw_map, label, _servers) do
    case Map.fetch(raw_map, :may_crash) do
      :error -> {:ok, false}
      {:ok, b} when is_boolean(b) -> {:ok, b}
      {:ok, other} -> {:error, spec_err(label, other, ":may_crash must be a boolean")}
    end
  end

  defp refuse_unaddressed(nil, _clients, _label), do: :ok

  defp refuse_unaddressed(servers, clients, label) when is_list(servers) do
    known = MapSet.new(Enum.map(servers, & &1.name))

    Enum.reduce_while(clients, :ok, fn client, :ok ->
      case walk_addressed(client.steps, known, label) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp walk_addressed(steps, known, label) do
    Enum.reduce_while(steps, :ok, fn step, :ok ->
      case check_addressed(step, known, label) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp check_addressed({:call, _msg, %{}}, _known, label),
    do: {:error, "#{label}: name the server in {:call, msg}"}

  defp check_addressed({:cast, _msg}, _known, label),
    do: {:error, "#{label}: name the server in {:cast, msg}"}

  defp check_addressed({:info, _msg}, _known, label),
    do: {:error, "#{label}: name the server in {:info, msg}"}

  defp check_addressed({:exit_signal, _reason}, _known, label),
    do: {:error, "#{label}: name the server in {:exit_signal, reason}"}

  defp check_addressed({:call, server, _msg, _opts}, known, label),
    do: known_server(server, known, label)

  defp check_addressed({:cast, server, _msg}, known, label),
    do: known_server(server, known, label)

  defp check_addressed({:info, server, _msg}, known, label),
    do: known_server(server, known, label)

  defp check_addressed({:exit_signal, server, _reason}, known, label),
    do: known_server(server, known, label)

  defp check_addressed({:branch, left, right}, known, label) do
    with :ok <- walk_addressed(left, known, label), do: walk_addressed(right, known, label)
  end

  defp check_addressed({:if_reply, _, _, then_s, else_s}, known, label) do
    with :ok <- walk_addressed(then_s, known, label), do: walk_addressed(else_s, known, label)
  end

  defp check_addressed({:case_reply, clauses}, known, label) do
    Enum.reduce_while(clauses, :ok, fn {_, _, steps}, :ok ->
      case walk_addressed(steps, known, label) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp check_addressed({:repeat, body}, known, label), do: walk_addressed(body, known, label)
  defp check_addressed({:loop, body}, known, label), do: walk_addressed(body, known, label)

  defp check_addressed(_step, _known, _label), do: :ok

  defp known_server(name, known, label) do
    if MapSet.member?(known, name) do
      :ok
    else
      {:error, "#{label}: no server named #{inspect(name)}"}
    end
  end

  # `[]` is a keyword list, so `{:call, server, []}` is an unaddressed call
  # whose message is `server` and whose opts are empty. An addressed call with
  # an empty message is the 4-tuple `{:call, server, [], opts}`.
  defp keyword_list_ast?(list) when is_list(list) do
    Enum.all?(list, fn
      {k, _v} when is_atom(k) -> true
      _ -> false
    end)
  end

  defp keyword_list_ast?(_), do: false

  defp parse_server_name(ast, label) do
    case parse_literal(ast, label) do
      {:ok, name} when is_atom(name) ->
        {:ok, name}

      {:ok, other} ->
        {:error, spec_err(label, ast, "server name must be an atom, got #{inspect(other)}")}

      {:error, _} = err ->
        err
    end
  end

  defp parse_opt_module(raw_map, label) do
    case Map.fetch(raw_map, :module) do
      :error ->
        {:ok, nil}

      {:ok, atom} when is_atom(atom) ->
        {:ok, atom}

      {:ok, {:__aliases__, _, parts}} ->
        if Enum.all?(parts, &is_atom/1) do
          {:ok, Module.concat(parts)}
        else
          {:error, spec_err(label, raw_map[:module], "module must be an atom or module name")}
        end

      {:ok, other} ->
        {:error, spec_err(label, other, "module must be an atom or module name")}
    end
  end

  defp parse_required_init(raw_map, meta, label) do
    case Map.fetch(raw_map, :init) do
      :error ->
        {:error, "#{label}:#{extract_line(meta)}: spec is missing required key :init"}

      {:ok, ast} ->
        parse_literal(ast, label)
    end
  end

  defp parse_required_clients(raw_map, meta, label) do
    case Map.fetch(raw_map, :clients) do
      :error ->
        {:error, "#{label}:#{extract_line(meta)}: spec is missing required key :clients"}

      {:ok, list} when is_list(list) and list != [] ->
        parse_clients_list(list, label)

      {:ok, []} ->
        {:error, "#{label}:#{extract_line(meta)}: :clients must list at least one client"}

      {:ok, other} ->
        {:error, spec_err(label, other, ":clients must be a non-empty list")}
    end
  end

  defp parse_clients_list(items, label) do
    items
    |> Enum.with_index(1)
    |> Enum.reduce_while({:ok, [], MapSet.new()}, fn {item, idx}, {:ok, acc, seen} ->
      case parse_client_entry(item, idx, label) do
        {:ok, {name, steps}} ->
          if MapSet.member?(seen, name) do
            {:halt, {:error, spec_err(label, item, "duplicate client name #{inspect(name)}")}}
          else
            {:cont, {:ok, acc ++ [%{name: name, steps: steps}], MapSet.put(seen, name)}}
          end

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, clients, _seen} -> {:ok, clients}
      {:error, _} = err -> err
    end
  end

  defp parse_client_entry({name, steps_ast}, _idx, label)
       when is_atom(name) and is_list(steps_ast) do
    with {:ok, steps} <- parse_steps(steps_ast, label) do
      {:ok, {name, steps}}
    end
  end

  defp parse_client_entry({name, steps_ast}, _idx, label)
       when is_binary(name) and is_list(steps_ast) do
    with {:ok, steps} <- parse_steps(steps_ast, label) do
      {:ok, {name, steps}}
    end
  end

  defp parse_client_entry(steps_ast, idx, label) when is_list(steps_ast) do
    with {:ok, steps} <- parse_steps(steps_ast, label) do
      {:ok, {:"client_#{idx}", steps}}
    end
  end

  defp parse_client_entry(other, _idx, label) do
    {:error, spec_err(label, other, "client entry must be `{name, [steps]}` or `[steps]`")}
  end

  # -- Client steps -----------------------------------------------------------

  defp parse_steps(list, label) when is_list(list) do
    Enum.reduce_while(list, {:ok, []}, fn step_ast, {:ok, acc} ->
      case parse_step(step_ast, label) do
        {:ok, step} -> {:cont, {:ok, acc ++ [step]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp parse_steps(other, label) do
    {:error, spec_err(label, other, "client steps must be a list")}
  end

  defp parse_step({:call, msg_ast}, label) do
    with {:ok, msg} <- parse_literal(msg_ast, label) do
      {:ok, {:call, msg, default_call_opts()}}
    end
  end

  defp parse_step({:{}, _meta, [:call, msg_ast, third]}, label) do
    if keyword_list_ast?(third) do
      with {:ok, msg} <- parse_literal(msg_ast, label),
           {:ok, opts} <- parse_call_opts(third, label) do
        {:ok, {:call, msg, opts}}
      end
    else
      with {:ok, server} <- parse_server_name(msg_ast, label),
           {:ok, msg} <- parse_literal(third, label) do
        {:ok, {:call, server, msg, default_call_opts()}}
      end
    end
  end

  defp parse_step({:{}, _meta, [:call, server_ast, msg_ast, opts_ast]}, label) do
    with {:ok, server} <- parse_server_name(server_ast, label),
         {:ok, msg} <- parse_literal(msg_ast, label),
         {:ok, opts} <- parse_call_opts(opts_ast, label) do
      {:ok, {:call, server, msg, opts}}
    end
  end

  defp parse_step({:cast, msg_ast}, label) do
    with {:ok, msg} <- parse_literal(msg_ast, label) do
      {:ok, {:cast, msg}}
    end
  end

  defp parse_step({:{}, _meta, [:cast, server_ast, msg_ast]}, label) do
    with {:ok, server} <- parse_server_name(server_ast, label),
         {:ok, msg} <- parse_literal(msg_ast, label) do
      {:ok, {:cast, server, msg}}
    end
  end

  defp parse_step({:info, msg_ast}, label) do
    with {:ok, msg} <- parse_literal(msg_ast, label) do
      {:ok, {:info, msg}}
    end
  end

  defp parse_step({:{}, _meta, [:info, server_ast, msg_ast]}, label) do
    with {:ok, server} <- parse_server_name(server_ast, label),
         {:ok, msg} <- parse_literal(msg_ast, label) do
      {:ok, {:info, server, msg}}
    end
  end

  defp parse_step(:exit, _label), do: {:ok, {:client_exit, :normal}}

  defp parse_step({:exit, reason_ast}, label) do
    with {:ok, reason} <- parse_literal(reason_ast, label) do
      {:ok, {:client_exit, reason}}
    end
  end

  defp parse_step(:crash, _label), do: {:ok, {:client_crash, :crash}}

  defp parse_step({:crash, reason_ast}, label) do
    with {:ok, reason} <- parse_literal(reason_ast, label) do
      if reason == :normal do
        {:error,
         spec_err(label, reason_ast, "crash reason cannot be :normal; use {:exit, :normal}")}
      else
        {:ok, {:client_crash, reason}}
      end
    end
  end

  defp parse_step({:exit_signal, reason_ast}, label) do
    with {:ok, reason} <- parse_literal(reason_ast, label) do
      {:ok, {:exit_signal, reason}}
    end
  end

  defp parse_step({:{}, _meta, [:exit_signal, server_ast, reason_ast]}, label) do
    with {:ok, server} <- parse_server_name(server_ast, label),
         {:ok, reason} <- parse_literal(reason_ast, label) do
      {:ok, {:exit_signal, server, reason}}
    end
  end

  defp parse_step({:{}, _meta, [:branch, left_ast, right_ast]}, label) do
    with {:ok, left} <- parse_steps(left_ast, label),
         {:ok, right} <- parse_steps(right_ast, label) do
      {:ok, {:branch, left, right}}
    end
  end

  defp parse_step({:{}, _meta, [:if_reply, pat_ast, then_ast, else_ast]}, label) do
    with {:ok, pat} <- parse_pattern(pat_ast, label),
         {:ok, then_steps} <- parse_steps(then_ast, label),
         {:ok, else_steps} <- parse_steps(else_ast, label) do
      {:ok, {:if_reply, pat, Macro.to_string(pat_ast), then_steps, else_steps}}
    end
  end

  defp parse_step({:case_reply, clauses_ast}, label)
       when is_list(clauses_ast) and clauses_ast != [] do
    Enum.reduce_while(clauses_ast, {:ok, []}, fn
      {pat_ast, steps_ast}, {:ok, acc} ->
        with {:ok, pat} <- parse_pattern(pat_ast, label),
             {:ok, steps} <- parse_steps(steps_ast, label) do
          {:cont, {:ok, acc ++ [{pat, Macro.to_string(pat_ast), steps}]}}
        else
          err -> {:halt, err}
        end

      other, _acc ->
        {:halt,
         {:error, spec_err(label, other, "case_reply clause must be `{pattern, [steps]}`")}}
    end)
    |> case do
      {:ok, clauses} -> {:ok, {:case_reply, clauses}}
      err -> err
    end
  end

  defp parse_step({:repeat, steps_ast}, label) when is_list(steps_ast) and steps_ast != [] do
    with {:ok, steps} <- parse_steps(steps_ast, label) do
      {:ok, {:repeat, steps}}
    end
  end

  defp parse_step({:repeat, []}, label) do
    {:error, spec_err(label, [], "repeat body must be a non-empty list of steps")}
  end

  defp parse_step({:repeat, other}, label) do
    {:error, spec_err(label, other, "repeat body must be a non-empty list of steps")}
  end

  defp parse_step({:loop, steps_ast}, label) when is_list(steps_ast) and steps_ast != [] do
    with {:ok, steps} <- parse_steps(steps_ast, label) do
      {:ok, {:loop, steps}}
    end
  end

  defp parse_step({:loop, []}, label) do
    {:error, spec_err(label, [], "loop body must be a non-empty list of steps")}
  end

  defp parse_step({:loop, other}, label) do
    {:error, spec_err(label, other, "loop body must be a non-empty list of steps")}
  end

  defp parse_step(other, label) do
    {:error,
     spec_err(
       label,
       other,
       "unsupported client step (expected {:call, msg}, {:call, msg, opts}, {:call, server, msg}, {:cast, msg}, {:cast, server, msg}, {:info, msg}, {:info, server, msg}, :exit, {:exit, reason}, :crash, {:crash, reason}, {:exit_signal, reason}, {:exit_signal, server, reason}, {:branch, a, b}, {:if_reply, pat, a, b}, {:case_reply, [...]}, {:repeat, [...]}, or {:loop, [...]})"
     )}
  end

  defp default_call_opts do
    %{expect: nil, expect_text: nil, expect_exit: nil, expect_exit_text: nil}
  end

  defp parse_call_opts(opts_ast, label) when is_list(opts_ast) do
    Enum.reduce_while(opts_ast, {:ok, default_call_opts()}, fn
      {:expect, pat_ast}, {:ok, acc} ->
        if not is_nil(acc.expect_exit) do
          {:halt,
           {:error, spec_err(label, pat_ast, "call cannot set both :expect and :expect_exit")}}
        else
          case parse_pattern(pat_ast, label) do
            {:ok, pat} ->
              {:cont, {:ok, %{acc | expect: pat, expect_text: Macro.to_string(pat_ast)}}}

            err ->
              {:halt, err}
          end
        end

      {:expect_exit, pat_ast}, {:ok, acc} ->
        if not is_nil(acc.expect) do
          {:halt,
           {:error, spec_err(label, pat_ast, "call cannot set both :expect and :expect_exit")}}
        else
          case parse_pattern(pat_ast, label) do
            {:ok, pat} ->
              {:cont,
               {:ok, %{acc | expect_exit: pat, expect_exit_text: Macro.to_string(pat_ast)}}}

            err ->
              {:halt, err}
          end
        end

      {k, v}, _acc ->
        {:halt, {:error, spec_err(label, v, "unknown call option #{inspect(k)}")}}

      other, _acc ->
        {:halt, {:error, spec_err(label, other, "call options must be a keyword list")}}
    end)
  end

  defp parse_call_opts(other, label) do
    {:error, spec_err(label, other, "call options must be a keyword list")}
  end

  # -- Literals (ground BEAM values in the subset) ----------------------------

  defp parse_literal(n, _label) when is_integer(n), do: {:ok, n}

  defp parse_literal({:-, _meta, [n]}, label) when is_integer(n), do: parse_literal(-n, label)
  defp parse_literal({:+, _meta, [n]}, label) when is_integer(n), do: parse_literal(n, label)
  defp parse_literal(a, _label) when is_atom(a), do: {:ok, a}

  defp parse_literal({:__aliases__, _meta, parts} = node, label) do
    if Enum.all?(parts, &is_atom/1) do
      {:ok, Module.concat(parts)}
    else
      {:error, spec_err(label, node, "unsupported module alias in literal")}
    end
  end

  defp parse_literal({a, b}, label) do
    with {:ok, av} <- parse_literal(a, label),
         {:ok, bv} <- parse_literal(b, label) do
      {:ok, {av, bv}}
    end
  end

  defp parse_literal({:{}, _meta, elems}, label) when is_list(elems) do
    with {:ok, vals} <- parse_literal_list(elems, label) do
      {:ok, List.to_tuple(vals)}
    end
  end

  defp parse_literal(list, label) when is_list(list) do
    parse_literal_list(list, label)
  end

  defp parse_literal({:%{}, meta, pairs}, label) when is_list(pairs) do
    with :ok <- map_update_error(meta, pairs, label) do
      Enum.reduce_while(pairs, {:ok, %{}}, fn {k_ast, v_ast}, {:ok, acc} ->
        with {:ok, k} <- parse_literal(k_ast, label),
             {:ok, v} <- parse_literal(v_ast, label) do
          {:cont, {:ok, Map.put(acc, k, v)}}
        else
          err -> {:halt, err}
        end
      end)
    end
  end

  defp parse_literal({:%, _meta, [mod_ast, {:%{}, _, pairs}]}, label) do
    with {:ok, mod} <- parse_literal(mod_ast, label),
         true <- is_atom(mod),
         {:ok, map} <- parse_literal({:%{}, [], pairs}, label) do
      {:ok, Map.put(map, :__struct__, mod)}
    else
      {:error, _} = err -> err
      _ -> {:error, spec_err(label, mod_ast, "invalid struct literal")}
    end
  end

  defp parse_literal(other, label) do
    {:error, spec_err(label, other, "unsupported literal value #{Macro.to_string(other)}")}
  end

  defp parse_literal_list([], _label), do: {:ok, []}

  defp parse_literal_list([{:+, _, _} = x | rest], label) do
    with {:ok, v} <- parse_literal(x, label),
         {:ok, vs} <- parse_literal_list(rest, label) do
      {:ok, [v | vs]}
    end
  end

  defp parse_literal_list([{:|, _meta, [h, t]}], label) do
    with {:ok, hv} <- parse_literal(h, label),
         {:ok, tv} <- parse_literal(t, label) do
      {:ok, [hv | tv]}
    end
  end

  defp parse_literal_list([x | rest], label) do
    with {:ok, v} <- parse_literal(x, label),
         {:ok, vs} <- parse_literal_list(rest, label) do
      {:ok, [v | vs]}
    end
  end

  # -- Patterns ---------------------------------------------------------------

  defp parse_pattern({:_, _meta, ctx}, _label) when is_atom(ctx), do: {:ok, {:wildcard}}

  defp parse_pattern({name, _meta, ctx}, _label) when is_atom(name) and is_atom(ctx) do
    if String.starts_with?(Atom.to_string(name), "_") do
      {:ok, {:wildcard}}
    else
      {:ok, {:var, name}}
    end
  end

  defp parse_pattern(n, label) when is_integer(n) do
    with {:ok, v} <- parse_literal(n, label), do: {:ok, {:lit, v}}
  end

  defp parse_pattern({:-, _meta, [n]}, label) when is_integer(n) do
    with {:ok, v} <- parse_literal(-n, label), do: {:ok, {:lit, v}}
  end

  defp parse_pattern({:+, _meta, [n]}, label) when is_integer(n) do
    with {:ok, v} <- parse_literal(n, label), do: {:ok, {:lit, v}}
  end

  defp parse_pattern(a, _label) when is_atom(a), do: {:ok, {:lit, a}}

  defp parse_pattern({:__aliases__, _, _} = node, label) do
    with {:ok, mod} <- parse_literal(node, label), do: {:ok, {:lit, mod}}
  end

  defp parse_pattern({:=, _meta, [p1, p2]}, label) do
    with {:ok, p1_v} <- parse_pattern(p1, label),
         {:ok, p2_v} <- parse_pattern(p2, label) do
      {:ok, {:alias, p1_v, p2_v}}
    end
  end

  defp parse_pattern({a, b}, label) do
    with {:ok, pa} <- parse_pattern(a, label),
         {:ok, pb} <- parse_pattern(b, label) do
      {:ok, {:tuple, [pa, pb]}}
    end
  end

  defp parse_pattern({:{}, _meta, elems}, label) when is_list(elems) do
    with {:ok, pats} <- parse_pattern_list(elems, label) do
      {:ok, {:tuple, pats}}
    end
  end

  defp parse_pattern([], _label), do: {:ok, {:list, []}}

  defp parse_pattern([{:|, _meta, [h, t]}], label) do
    with {:ok, hp} <- parse_pattern(h, label),
         {:ok, tp} <- parse_pattern(t, label) do
      {:ok, {:cons, hp, tp}}
    end
  end

  defp parse_pattern(list, label) when is_list(list) do
    case List.last(list) do
      {:|, _meta, [h, t]} ->
        prefix = Enum.drop(list, -1)

        with {:ok, pre_pats} <- parse_pattern_list(prefix, label),
             {:ok, hp} <- parse_pattern(h, label),
             {:ok, tp} <- parse_pattern(t, label) do
          {:ok, Enum.reduce(Enum.reverse(pre_pats), {:cons, hp, tp}, &{:cons, &1, &2})}
        end

      _ ->
        with {:ok, pats} <- parse_pattern_list(list, label) do
          {:ok, {:list, pats}}
        end
    end
  end

  defp parse_pattern({:%{}, meta, pairs}, label) when is_list(pairs) do
    with :ok <- map_update_error(meta, pairs, label) do
      Enum.reduce_while(pairs, {:ok, []}, fn {k_ast, v_ast}, {:ok, acc} ->
        with {:ok, k} <- parse_literal(k_ast, label),
             {:ok, vp} <- parse_pattern(v_ast, label) do
          {:cont, {:ok, acc ++ [{k, vp}]}}
        else
          err -> {:halt, err}
        end
      end)
      |> case do
        {:ok, ps} -> {:ok, {:map, ps}}
        err -> err
      end
    end
  end

  defp parse_pattern({:%, _meta, [mod_ast, {:%{}, _, pairs}]}, label) do
    with {:ok, mod} <- parse_literal(mod_ast, label),
         true <- is_atom(mod),
         {:ok, {:map, ps}} <- parse_pattern({:%{}, [], pairs}, label) do
      {:ok, {:map, [{:__struct__, {:lit, mod}} | ps]}}
    else
      {:error, _} = err -> err
      _ -> {:error, spec_err(label, mod_ast, "invalid struct pattern")}
    end
  end

  defp parse_pattern(other, label) do
    {:error, spec_err(label, other, "unsupported pattern #{Macro.to_string(other)}")}
  end

  defp parse_pattern_list(list, label) do
    Enum.reduce_while(list, {:ok, []}, fn p, {:ok, acc} ->
      case parse_pattern(p, label) do
        {:ok, pv} -> {:cont, {:ok, acc ++ [pv]}}
        err -> {:halt, err}
      end
    end)
  end

  # -- Upgrade section (`upgrade: %{...}`) ------------------------------------

  defp parse_opt_upgrade(raw_map, label) do
    case Map.fetch(raw_map, :upgrade) do
      :error ->
        {:ok, nil}

      {:ok, {:%{}, meta, pairs}} when is_list(pairs) ->
        with :ok <- map_update_error(meta, pairs, label),
             {:ok, umap} <- collect_upgrade_keys(pairs, label, %{}),
             {:ok, mod} <- parse_opt_module(umap, label),
             {:ok, old_vsn} <- parse_opt_literal(umap, :old_vsn, :undefined, label),
             {:ok, extra} <- parse_opt_literal(umap, :extra, [], label),
             {:ok, inv} <- parse_opt_pred(umap, :invariant, label),
             {:ok, ens} <- parse_opt_pred(umap, :ensures, label),
             {:ok, mig} <- parse_opt_pred2(umap, :migrates, label) do
          {:ok,
           %{
             module: mod,
             old_vsn: old_vsn,
             extra: extra,
             invariant: inv,
             ensures: ens,
             migrates: mig
           }}
        end

      {:ok, other} ->
        {:error, spec_err(label, other, ":upgrade must be a map literal %{...}")}
    end
  end

  defp collect_upgrade_keys([], _label, acc), do: {:ok, acc}

  defp collect_upgrade_keys([{k, v} | rest], label, acc) when is_atom(k) do
    cond do
      not MapSet.member?(@allowed_upgrade_keys, k) ->
        {:error, spec_err(label, v, "unknown :upgrade key #{inspect(k)}")}

      Map.has_key?(acc, k) ->
        {:error, spec_err(label, v, "duplicate :upgrade key #{inspect(k)}")}

      true ->
        collect_upgrade_keys(rest, label, Map.put(acc, k, v))
    end
  end

  defp collect_upgrade_keys([{k, _v} | _rest], label, _acc) do
    {:error, spec_err(label, k, ":upgrade keys must be atoms")}
  end

  defp collect_upgrade_keys([other | _rest], label, _acc) do
    {:error, spec_err(label, other, ":upgrade keys must be atoms")}
  end

  defp parse_opt_literal(raw_map, key, default, label) do
    case Map.fetch(raw_map, key) do
      :error -> {:ok, default}
      {:ok, ast} -> parse_literal(ast, label)
    end
  end

  # -- Predicates (`invariant` / `ensures` / `migrates`) ----------------------

  defp parse_opt_pred(raw_map, key, label) do
    case Map.fetch(raw_map, key) do
      :error ->
        {:ok, nil}

      {:ok, {:fn, _meta, clauses} = node} when is_list(clauses) and clauses != [] ->
        with {:ok, parsed} <- parse_fn_clauses(clauses, 1, label) do
          text =
            case clauses do
              [{:->, _, [[_], body]}] -> Macro.to_string(body)
              _ -> Macro.to_string(node)
            end

          {:ok, %{clauses: parsed, text: text}}
        end

      {:ok, other} ->
        {:error,
         spec_err(
           label,
           other,
           "#{inspect(key)} must be a 1-argument function `fn state -> ... end`"
         )}
    end
  end

  defp parse_opt_pred2(raw_map, key, label) do
    case Map.fetch(raw_map, key) do
      :error ->
        {:ok, nil}

      {:ok, {:fn, _meta, clauses} = node} when is_list(clauses) and clauses != [] ->
        with {:ok, parsed} <- parse_fn_clauses(clauses, 2, label) do
          text =
            case clauses do
              [{:->, _, [[_, _], body]}] -> Macro.to_string(body)
              _ -> Macro.to_string(node)
            end

          {:ok, %{clauses: parsed, text: text}}
        end

      {:ok, other} ->
        {:error,
         spec_err(
           label,
           other,
           "#{inspect(key)} must be a 2-argument function `fn old_state, new_state -> ... end`"
         )}
    end
  end

  defp parse_fn_clauses(clauses, arity, label) do
    Enum.reduce_while(clauses, {:ok, []}, fn
      {:->, _meta, [[{:when, _, when_args}], body_ast]}, {:ok, acc}
      when is_list(when_args) and length(when_args) == arity + 1 ->
        {pat_asts, [guard_ast]} = Enum.split(when_args, arity)

        with {:ok, pats} <- parse_pattern_list(pat_asts, label),
             {:ok, guard} <- parse_pred_expr(guard_ast, label),
             {:ok, body} <- parse_pred_expr(body_ast, label) do
          {:cont, {:ok, acc ++ [%{patterns: pats, guard: guard, body: body}]}}
        else
          err ->
            {:halt, err}
        end

      {:->, _meta, [pat_asts, body_ast]}, {:ok, acc}
      when is_list(pat_asts) and length(pat_asts) == arity ->
        if match?([{:when, _, _}], pat_asts) do
          {:halt, {:error, arity_err(label, hd(pat_asts), arity)}}
        else
          with {:ok, pats} <- parse_pattern_list(pat_asts, label),
               {:ok, body} <- parse_pred_expr(body_ast, label) do
            {:cont, {:ok, acc ++ [%{patterns: pats, guard: nil, body: body}]}}
          else
            err -> {:halt, err}
          end
        end

      other, _acc ->
        {:halt, {:error, arity_err(label, other, arity)}}
    end)
  end

  defp arity_err(label, ast, 1),
    do: spec_err(label, ast, "predicate must take 1 argument")

  defp arity_err(label, ast, n),
    do: spec_err(label, ast, "predicate must take #{n} arguments")

  @pred_bin_ops [
    :+,
    :-,
    :*,
    :==,
    :!=,
    :===,
    :!==,
    :<,
    :<=,
    :>,
    :>=,
    :and,
    :or,
    :&&,
    :||
  ]

  @pred_un_ops [:+, :-, :not, :!]

  @pred_local_funs MapSet.new([
                     {:div, 2},
                     {:rem, 2},
                     {:abs, 1},
                     {:min, 2},
                     {:max, 2},
                     {:elem, 2},
                     {:tuple_size, 1},
                     {:length, 1},
                     {:hd, 1},
                     {:tl, 1},
                     {:map_size, 1},
                     {:is_integer, 1},
                     {:is_atom, 1},
                     {:is_boolean, 1},
                     {:is_pid, 1},
                     {:is_reference, 1},
                     {:is_tuple, 1},
                     {:is_list, 1},
                     {:is_map, 1},
                     {:is_nil, 1}
                   ])

  defp parse_pred_expr(n, label) when is_integer(n) do
    with {:ok, v} <- parse_literal(n, label), do: {:ok, {:lit, v}}
  end

  defp parse_pred_expr(a, _label) when is_atom(a), do: {:ok, {:lit, a}}

  defp parse_pred_expr({:__aliases__, _, _} = node, label) do
    with {:ok, mod} <- parse_literal(node, label), do: {:ok, {:lit, mod}}
  end

  defp parse_pred_expr({name, _meta, ctx}, _label) when is_atom(name) and is_atom(ctx) do
    {:ok, {:var, name}}
  end

  # Map/struct field access: `state.stock`
  defp parse_pred_expr({{:., _m1, [target_ast, field]}, _m2, []}, label) when is_atom(field) do
    with {:ok, target} <- parse_pred_expr(target_ast, label) do
      {:ok, {:field, target, field}}
    end
  end

  # Remote pure calls in predicates: Map.get/2,3, Map.has_key?/2, :maps.*, :erlang.element/2
  defp parse_pred_expr({{:., _m1, [mod_ast, fun]}, _m2, args} = node, label)
       when is_atom(fun) and is_list(args) do
    with {:ok, mod} <- parse_literal(mod_ast, label),
         true <- allowed_pred_remote?(mod, fun, length(args)),
         {:ok, args_p} <- parse_pred_expr_list(args, label) do
      {:ok, {:remote, mod, fun, args_p}}
    else
      {:error, _} = err ->
        err

      _ ->
        {:error, spec_err(label, node, "unsupported call in predicate: #{Macro.to_string(node)}")}
    end
  end

  defp parse_pred_expr({op, _meta, [arg]}, label) when op in @pred_un_ops do
    with {:ok, a} <- parse_pred_expr(arg, label) do
      {:ok, {:unop, op, a}}
    end
  end

  defp parse_pred_expr({op, _meta, [lhs, rhs]}, label) when op in @pred_bin_ops do
    with {:ok, l} <- parse_pred_expr(lhs, label),
         {:ok, r} <- parse_pred_expr(rhs, label) do
      {:ok, {:binop, op, l, r}}
    end
  end

  defp parse_pred_expr({:if, _meta, [cond_ast, kw]}, label) when is_list(kw) do
    with {:ok, c} <- parse_pred_expr(cond_ast, label),
         {:ok, t} <- parse_pred_expr(Keyword.fetch!(kw, :do), label),
         {:ok, e} <- parse_pred_expr(Keyword.get(kw, :else, nil), label) do
      {:ok, {:if, c, t, e}}
    end
  end

  defp parse_pred_expr({:case, _meta, [scrut_ast, [do: clauses]]}, label) when is_list(clauses) do
    with {:ok, scrut} <- parse_pred_expr(scrut_ast, label),
         {:ok, cs} <- parse_fn_clauses(clauses, 1, label) do
      {:ok, {:case, scrut, cs}}
    end
  end

  defp parse_pred_expr({a, b}, label) do
    with {:ok, ap} <- parse_pred_expr(a, label),
         {:ok, bp} <- parse_pred_expr(b, label) do
      {:ok, {:tuple, [ap, bp]}}
    end
  end

  defp parse_pred_expr({:{}, _meta, elems}, label) when is_list(elems) do
    with {:ok, ps} <- parse_pred_expr_list(elems, label) do
      {:ok, {:tuple, ps}}
    end
  end

  defp parse_pred_expr(list, label) when is_list(list) do
    with {:ok, ps} <- parse_pred_expr_list(list, label) do
      {:ok, {:list, ps}}
    end
  end

  defp parse_pred_expr({:%{}, meta, pairs}, label) when is_list(pairs) do
    with :ok <- map_update_error(meta, pairs, label) do
      Enum.reduce_while(pairs, {:ok, []}, fn {k_ast, v_ast}, {:ok, acc} ->
        with {:ok, k} <- parse_literal(k_ast, label),
             {:ok, vp} <- parse_pred_expr(v_ast, label) do
          {:cont, {:ok, acc ++ [{k, vp}]}}
        else
          err -> {:halt, err}
        end
      end)
      |> case do
        {:ok, ps} -> {:ok, {:map, ps}}
        err -> err
      end
    end
  end

  defp parse_pred_expr({:%, _meta, [mod_ast, {:%{}, _, pairs}]}, label) do
    with {:ok, mod} <- parse_literal(mod_ast, label),
         true <- is_atom(mod),
         {:ok, {:map, ps}} <- parse_pred_expr({:%{}, [], pairs}, label) do
      {:ok, {:map, [{:__struct__, {:lit, mod}} | ps]}}
    else
      {:error, _} = err -> err
      _ -> {:error, spec_err(label, mod_ast, "invalid struct in predicate")}
    end
  end

  defp parse_pred_expr({fun, _meta, args} = node, label) when is_atom(fun) and is_list(args) do
    if MapSet.member?(@pred_local_funs, {fun, length(args)}) do
      with {:ok, args_p} <- parse_pred_expr_list(args, label) do
        {:ok, {:local, fun, args_p}}
      end
    else
      {:error, spec_err(label, node, "unsupported function #{fun}/#{length(args)} in predicate")}
    end
  end

  defp parse_pred_expr(other, label) do
    {:error, spec_err(label, other, "unsupported predicate expression #{Macro.to_string(other)}")}
  end

  defp parse_pred_expr_list(list, label) do
    Enum.reduce_while(list, {:ok, []}, fn e, {:ok, acc} ->
      case parse_pred_expr(e, label) do
        {:ok, ep} -> {:cont, {:ok, acc ++ [ep]}}
        err -> {:halt, err}
      end
    end)
  end

  defp allowed_pred_remote?(Map, :get, a) when a in [2, 3], do: true
  defp allowed_pred_remote?(Map, :has_key?, 2), do: true
  defp allowed_pred_remote?(:maps, :get, a) when a in [2, 3], do: true
  defp allowed_pred_remote?(:maps, :is_key, 2), do: true
  defp allowed_pred_remote?(:maps, :size, 1), do: true
  defp allowed_pred_remote?(:erlang, :element, 2), do: true
  defp allowed_pred_remote?(_, _, _), do: false

  # -- Predicate evaluator ----------------------------------------------------

  defp eval_fn_clauses([], vals) do
    shown =
      case vals do
        [single] -> inspect(single)
        many -> inspect(many)
      end

    {:error, "predicate had no matching clause for #{shown}"}
  end

  defp eval_fn_clauses([%{patterns: pats, guard: guard, body: body} | rest], vals) do
    case match_list_elems(pats, vals, %{}) do
      {:ok, env} ->
        case eval_guard(guard, env) do
          true -> eval_expr(body, env)
          false -> eval_fn_clauses(rest, vals)
        end

      :nomatch ->
        eval_fn_clauses(rest, vals)
    end
  end

  defp eval_guard(nil, _env), do: true

  defp eval_guard(guard, env) do
    case eval_expr(guard, env) do
      {:ok, true} -> true
      _ -> false
    end
  end

  defp eval_expr({:lit, v}, _env), do: {:ok, v}

  defp eval_expr({:var, name}, env) do
    case Map.fetch(env, name) do
      {:ok, v} -> {:ok, v}
      :error -> {:error, "unbound variable #{name} in predicate"}
    end
  end

  defp eval_expr({:field, target_e, field}, env) do
    with {:ok, m} <- eval_expr(target_e, env) do
      if is_map(m) and Map.has_key?(m, field) do
        {:ok, Map.fetch!(m, field)}
      else
        {:error, "key #{inspect(field)} not found in #{inspect(m)}"}
      end
    end
  end

  defp eval_expr({:tuple, elems}, env) do
    with {:ok, vals} <- eval_expr_list(elems, env), do: {:ok, List.to_tuple(vals)}
  end

  defp eval_expr({:list, elems}, env), do: eval_expr_list(elems, env)

  defp eval_expr({:map, pairs}, env) do
    Enum.reduce_while(pairs, {:ok, %{}}, fn {k, ve}, {:ok, acc} ->
      case eval_expr(ve, env) do
        {:ok, v} -> {:cont, {:ok, Map.put(acc, k, v)}}
        err -> {:halt, err}
      end
    end)
  end

  defp eval_expr({:unop, op, e}, env) do
    with {:ok, v} <- eval_expr(e, env) do
      case {op, v} do
        {:+, n} when is_integer(n) -> {:ok, n}
        {:-, n} when is_integer(n) -> {:ok, -n}
        {:not, b} when is_boolean(b) -> {:ok, not b}
        {:!, x} -> {:ok, not truthy?(x)}
        _ -> {:error, "bad argument to #{op}: #{inspect(v)}"}
      end
    end
  end

  defp eval_expr({:binop, :and, l, r}, env) do
    with {:ok, lv} <- eval_expr(l, env) do
      case lv do
        false -> {:ok, false}
        true -> eval_expr(r, env)
        other -> {:error, "bad boolean on left of `and`: #{inspect(other)}"}
      end
    end
  end

  defp eval_expr({:binop, :or, l, r}, env) do
    with {:ok, lv} <- eval_expr(l, env) do
      case lv do
        true -> {:ok, true}
        false -> eval_expr(r, env)
        other -> {:error, "bad boolean on left of `or`: #{inspect(other)}"}
      end
    end
  end

  defp eval_expr({:binop, :&&, l, r}, env) do
    with {:ok, lv} <- eval_expr(l, env) do
      if truthy?(lv), do: eval_expr(r, env), else: {:ok, lv}
    end
  end

  defp eval_expr({:binop, :||, l, r}, env) do
    with {:ok, lv} <- eval_expr(l, env) do
      if truthy?(lv), do: {:ok, lv}, else: eval_expr(r, env)
    end
  end

  defp eval_expr({:binop, op, l, r}, env) do
    with {:ok, lv} <- eval_expr(l, env),
         {:ok, rv} <- eval_expr(r, env) do
      eval_binop(op, lv, rv)
    end
  end

  defp eval_expr({:if, c, t, e}, env) do
    with {:ok, cv} <- eval_expr(c, env) do
      if truthy?(cv), do: eval_expr(t, env), else: eval_expr(e, env)
    end
  end

  defp eval_expr({:case, scrut_e, clauses}, env) do
    with {:ok, sv} <- eval_expr(scrut_e, env) do
      eval_case_clauses(clauses, sv, env)
    end
  end

  defp eval_expr({:local, fun, args}, env) do
    with {:ok, vals} <- eval_expr_list(args, env) do
      eval_local_fun(fun, vals)
    end
  end

  defp eval_expr({:remote, mod, fun, args}, env) do
    with {:ok, vals} <- eval_expr_list(args, env) do
      eval_remote_fun(mod, fun, vals)
    end
  end

  defp eval_case_clauses([], val, _env), do: {:error, "no case clause matching #{inspect(val)}"}

  defp eval_case_clauses([%{patterns: [pat], guard: guard, body: body} | rest], val, env) do
    case match_pattern(pat, val, env) do
      {:ok, env1} ->
        if eval_guard(guard, env1) do
          eval_expr(body, env1)
        else
          eval_case_clauses(rest, val, env)
        end

      :nomatch ->
        eval_case_clauses(rest, val, env)
    end
  end

  defp eval_expr_list(list, env) do
    Enum.reduce_while(list, {:ok, []}, fn e, {:ok, acc} ->
      case eval_expr(e, env) do
        {:ok, v} -> {:cont, {:ok, acc ++ [v]}}
        err -> {:halt, err}
      end
    end)
  end

  defp eval_binop(:+, a, b) when is_integer(a) and is_integer(b), do: {:ok, a + b}
  defp eval_binop(:-, a, b) when is_integer(a) and is_integer(b), do: {:ok, a - b}
  defp eval_binop(:*, a, b) when is_integer(a) and is_integer(b), do: {:ok, a * b}
  defp eval_binop(:==, a, b), do: {:ok, a == b}
  defp eval_binop(:!=, a, b), do: {:ok, a != b}
  defp eval_binop(:===, a, b), do: {:ok, a === b}
  defp eval_binop(:!==, a, b), do: {:ok, a !== b}
  defp eval_binop(:<, a, b), do: {:ok, Lower.beam_term_cmp(a, b) < 0}
  defp eval_binop(:<=, a, b), do: {:ok, Lower.beam_term_cmp(a, b) <= 0}
  defp eval_binop(:>, a, b), do: {:ok, Lower.beam_term_cmp(a, b) > 0}
  defp eval_binop(:>=, a, b), do: {:ok, Lower.beam_term_cmp(a, b) >= 0}
  defp eval_binop(op, a, b), do: {:error, "bad arguments to #{op}: #{inspect(a)}, #{inspect(b)}"}

  defp eval_local_fun(:div, [a, b]) when is_integer(a) and is_integer(b) and b != 0,
    do: {:ok, div(a, b)}

  defp eval_local_fun(:rem, [a, b]) when is_integer(a) and is_integer(b) and b != 0,
    do: {:ok, rem(a, b)}

  defp eval_local_fun(:abs, [a]) when is_integer(a), do: {:ok, abs(a)}

  defp eval_local_fun(:min, [a, b]),
    do: {:ok, if(Lower.beam_term_cmp(a, b) <= 0, do: a, else: b)}

  defp eval_local_fun(:max, [a, b]),
    do: {:ok, if(Lower.beam_term_cmp(a, b) >= 0, do: a, else: b)}

  defp eval_local_fun(:elem, [{:muro_pid, _} = t, i]),
    do: {:error, "bad arguments to elem: #{inspect([t, i])}"}

  defp eval_local_fun(:elem, [{:muro_ref, _} = t, i]),
    do: {:error, "bad arguments to elem: #{inspect([t, i])}"}

  defp eval_local_fun(:elem, [t, i])
       when is_tuple(t) and is_integer(i) and i >= 0 and i < tuple_size(t),
       do: {:ok, elem(t, i)}

  defp eval_local_fun(:tuple_size, [{:muro_pid, _} = t]),
    do: {:error, "bad arguments to tuple_size: #{inspect([t])}"}

  defp eval_local_fun(:tuple_size, [{:muro_ref, _} = t]),
    do: {:error, "bad arguments to tuple_size: #{inspect([t])}"}

  defp eval_local_fun(:tuple_size, [t]) when is_tuple(t), do: {:ok, tuple_size(t)}
  defp eval_local_fun(:length, [l]) when is_list(l), do: {:ok, length(l)}
  defp eval_local_fun(:hd, [[h | _]]), do: {:ok, h}
  defp eval_local_fun(:tl, [[_ | t]]), do: {:ok, t}
  defp eval_local_fun(:map_size, [m]) when is_map(m), do: {:ok, map_size(m)}
  defp eval_local_fun(:is_integer, [x]), do: {:ok, is_integer(x)}
  defp eval_local_fun(:is_atom, [x]), do: {:ok, is_atom(x)}
  defp eval_local_fun(:is_boolean, [x]), do: {:ok, is_boolean(x)}
  defp eval_local_fun(:is_pid, [{:muro_pid, _}]), do: {:ok, true}
  defp eval_local_fun(:is_pid, [_]), do: {:ok, false}
  defp eval_local_fun(:is_reference, [{:muro_ref, _}]), do: {:ok, true}
  defp eval_local_fun(:is_reference, [_]), do: {:ok, false}
  defp eval_local_fun(:is_tuple, [{:muro_pid, _}]), do: {:ok, false}
  defp eval_local_fun(:is_tuple, [{:muro_ref, _}]), do: {:ok, false}
  defp eval_local_fun(:is_tuple, [x]), do: {:ok, is_tuple(x)}
  defp eval_local_fun(:is_list, [x]), do: {:ok, is_list(x)}
  defp eval_local_fun(:is_map, [x]), do: {:ok, is_map(x)}
  defp eval_local_fun(:is_nil, [x]), do: {:ok, is_nil(x)}
  defp eval_local_fun(fun, vals), do: {:error, "bad arguments to #{fun}: #{inspect(vals)}"}

  defp eval_remote_fun(Map, :get, [m, k]) when is_map(m), do: {:ok, Map.get(m, k)}
  defp eval_remote_fun(Map, :get, [m, k, d]) when is_map(m), do: {:ok, Map.get(m, k, d)}
  defp eval_remote_fun(Map, :has_key?, [m, k]) when is_map(m), do: {:ok, Map.has_key?(m, k)}

  defp eval_remote_fun(:maps, :get, [k, m]) when is_map(m) do
    case Map.fetch(m, k) do
      {:ok, v} -> {:ok, v}
      :error -> {:error, "key #{inspect(k)} not found in #{inspect(m)}"}
    end
  end

  defp eval_remote_fun(:maps, :get, [k, m, d]) when is_map(m), do: {:ok, Map.get(m, k, d)}
  defp eval_remote_fun(:maps, :is_key, [k, m]) when is_map(m), do: {:ok, Map.has_key?(m, k)}
  defp eval_remote_fun(:maps, :size, [m]) when is_map(m), do: {:ok, map_size(m)}

  defp eval_remote_fun(:erlang, :element, [i, {:muro_pid, _} = t]),
    do: {:error, "bad arguments to :erlang.element: #{inspect([i, t])}"}

  defp eval_remote_fun(:erlang, :element, [i, {:muro_ref, _} = t]),
    do: {:error, "bad arguments to :erlang.element: #{inspect([i, t])}"}

  defp eval_remote_fun(:erlang, :element, [i, t])
       when is_integer(i) and is_tuple(t) and i >= 1 and i <= tuple_size(t),
       do: {:ok, :erlang.element(i, t)}

  defp eval_remote_fun(mod, fun, vals),
    do: {:error, "bad arguments to #{inspect(mod)}.#{fun}: #{inspect(vals)}"}

  defp truthy?(false), do: false
  defp truthy?(nil), do: false
  defp truthy?(_), do: true

  # -- Helpers ----------------------------------------------------------------

  defp spec_err(label, ast, msg) do
    line = ast_line(ast)
    if line > 0, do: "#{label}:#{line}: #{msg}", else: "#{label}: #{msg}"
  end

  # `%{base | key: value}` quotes as a `%{}` whose sole pair is `{:|, meta, [base, updates]}`.
  # Treating that triple as a key/value pair raises FunctionClauseError.
  defp map_update_error(meta, pairs, label) do
    case Enum.find(pairs, &map_update_ast?/1) do
      nil ->
        :ok

      upd ->
        ast = if ast_line(upd) > 0, do: upd, else: {:%{}, meta, pairs}
        {:error, spec_err(label, ast, "map update is not supported")}
    end
  end

  defp map_update_ast?({:|, _meta, [_, _]}), do: true
  defp map_update_ast?(_), do: false

  defp ast_line({_form, meta, _args}) when is_list(meta), do: extract_line(meta)
  defp ast_line(_), do: 0

  defp extract_line(meta) when is_list(meta), do: Keyword.get(meta, :line, 0)
  defp extract_line(n) when is_integer(n), do: n
  defp extract_line(_), do: 0

  defp format_syntax_msg({pre, post}) when is_binary(pre) and is_binary(post), do: pre <> post
  defp format_syntax_msg(msg) when is_binary(msg), do: msg
  defp format_syntax_msg(other), do: inspect(other)

  defp display_path(path) do
    cwd = File.cwd!()

    cond do
      String.starts_with?(path, cwd <> "/") -> Path.relative_to(path, cwd)
      Path.type(path) == :absolute -> Path.basename(path)
      true -> path
    end
  end
end
