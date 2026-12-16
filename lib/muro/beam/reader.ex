defmodule Muro.Beam.Reader do
  @moduledoc """
  Read a compiled `.beam` file's `debug_info` chunk (`erlang_v1` abstract
  format), validate that the server module fits the pure `gen_server` /
  `GenServer` subset, and produce a normalized module representation with
  source `file:line` annotations on every clause.

  Any construct outside the supported subset is refused with an error naming
  the construct, the module, the function/arity, and the source `file:line`.
  """

  @supported_erlang_bifs MapSet.new([
                           {:+, 1},
                           {:+, 2},
                           {:-, 1},
                           {:-, 2},
                           {:*, 2},
                           {:div, 2},
                           {:rem, 2},
                           {:abs, 1},
                           {:min, 2},
                           {:max, 2},
                           {:not, 1},
                           {:and, 2},
                           {:or, 2},
                           {:xor, 2},
                           {:==, 2},
                           {:"/=", 2},
                           {:"=:=", 2},
                           {:"=/=", 2},
                           {:<, 2},
                           {:"=<", 2},
                           {:>, 2},
                           {:>=, 2},
                           {:is_integer, 1},
                           {:is_atom, 1},
                           {:is_boolean, 1},
                           {:is_tuple, 1},
                           {:is_list, 1},
                           {:is_map, 1},
                           {:is_number, 1},
                           {:element, 2},
                           {:setelement, 3},
                           {:tuple_size, 1},
                           {:length, 1},
                           {:hd, 1},
                           {:tl, 1},
                           {:map_size, 1},
                           {:is_map_key, 2},
                           {:map_get, 2}
                         ])

  @supported_guard_bifs MapSet.new([
                          {:abs, 1},
                          {:min, 2},
                          {:max, 2},
                          {:is_integer, 1},
                          {:is_atom, 1},
                          {:is_boolean, 1},
                          {:is_tuple, 1},
                          {:is_list, 1},
                          {:is_map, 1},
                          {:is_number, 1},
                          {:element, 2},
                          {:tuple_size, 1},
                          {:length, 1},
                          {:hd, 1},
                          {:tl, 1},
                          {:map_size, 1},
                          {:is_map_key, 2},
                          {:map_get, 2}
                        ])

  @supported_remote_calls MapSet.new([
                            {:maps, :get, 2},
                            {:maps, :get, 3},
                            {:maps, :put, 3},
                            {:maps, :is_key, 2},
                            {:maps, :remove, 2},
                            {:maps, :size, 1},
                            {Map, :get, 2},
                            {Map, :get, 3},
                            {Map, :put, 3},
                            {Map, :has_key?, 2},
                            {Map, :delete, 2}
                          ])

  @unary_ops [:+, :-, :not]

  @binary_ops [
    :+,
    :-,
    :*,
    :div,
    :rem,
    :==,
    :"/=",
    :"=:=",
    :"=/=",
    :<,
    :"=<",
    :>,
    :>=,
    :and,
    :or,
    :xor,
    :andalso,
    :orelse
  ]

  @unsupported_callbacks [
    {:handle_info, 2},
    {:handle_continue, 2},
    {:terminate, 2},
    {:code_change, 3},
    {:format_status, 1},
    {:format_status, 2}
  ]

  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807

  @doc """
  Read and validate a `.beam` file from disk.
  """
  def read_file(path) when is_binary(path) do
    label = display_path(path)

    case :beam_lib.chunks(String.to_charlist(path), [:debug_info]) do
      {:ok, {mod, [{:debug_info, debug_info}]}} ->
        decode_and_validate(mod, debug_info, label)

      {:error, :beam_lib, {:file_error, _, :enoent}} ->
        {:error, "#{label}: file not found"}

      {:error, :beam_lib, {:missing_chunk, _, _}} ->
        {:error, "#{label}: missing debug_info chunk (compile with debug_info)"}

      {:error, :beam_lib, reason} ->
        {:error, "#{label}: cannot read BEAM file (#{inspect(reason)})"}
    end
  end

  @doc """
  Read and validate a `.beam` binary in memory.
  """
  def read_binary(bin, label \\ "beam") when is_binary(bin) and is_binary(label) do
    case :beam_lib.chunks(bin, [:debug_info]) do
      {:ok, {mod, [{:debug_info, debug_info}]}} ->
        decode_and_validate(mod, debug_info, label)

      {:error, :beam_lib, {:missing_chunk, _, _}} ->
        {:error, "#{label}: missing debug_info chunk (compile with debug_info)"}

      {:error, :beam_lib, reason} ->
        {:error, "#{label}: cannot read BEAM binary (#{inspect(reason)})"}
    end
  end

  @doc """
  Format a BEAM module atom for error messages and reports.
  """
  def format_module(mod) when is_atom(mod) do
    case Atom.to_string(mod) do
      "Elixir." <> rest -> rest
      other -> other
    end
  end

  defp decode_and_validate(mod, {:debug_info_v1, _backend, :none}, label) do
    {:error, "#{label}: module #{format_module(mod)} has no debug_info (compile with debug_info)"}
  end

  defp decode_and_validate(mod, {:debug_info_v1, backend, data}, label) do
    case backend.debug_info(:erlang_v1, mod, data, []) do
      {:ok, forms} when is_list(forms) ->
        validate_forms(mod, forms, label)

      {:error, reason} ->
        {:error,
         "#{label}: module #{format_module(mod)} has no erlang_v1 debug_info (#{inspect(reason)})"}
    end
  end

  defp decode_and_validate(mod, {:raw_abstract_v1, forms}, label) when is_list(forms) do
    validate_forms(mod, forms, label)
  end

  defp decode_and_validate(mod, :no_debug_info, label) do
    {:error, "#{label}: module #{format_module(mod)} has no debug_info (compile with debug_info)"}
  end

  defp decode_and_validate(mod, other, label) do
    {:error,
     "#{label}: module #{format_module(mod)} has unsupported debug_info format (#{inspect(other)})"}
  end

  defp validate_forms(mod, forms, fallback_file) do
    {funs, module_file} = extract_functions(forms, fallback_file)

    with :ok <- refuse_unsupported_callbacks(mod, funs),
         {:ok, init_fn} <- fetch_init(mod, funs, module_file),
         {:ok, call_fn, cast_fn} <- fetch_handlers(mod, funs, module_file),
         {:ok, validated} <- validate_module_graph(mod, funs, init_fn, call_fn, cast_fn) do
      {:ok,
       %{
         module: mod,
         file: module_file,
         init: validated.init,
         handle_call: validated.handle_call,
         handle_cast: validated.handle_cast,
         helpers: validated.helpers
       }}
    end
  end

  defp extract_functions(forms, fallback_file) do
    {funs, first_user_file, _cur_file, _cur_raw} =
      Enum.reduce(forms, {%{}, nil, fallback_file, fallback_file}, fn
        {:attribute, _anno, :file, {filename, _line}}, {funs, first, _cur, _raw} ->
          raw = to_str(filename)
          disp = display_path(raw)

          first =
            if is_nil(first) and not gen_server_boilerplate_file?(raw) do
              disp
            else
              first
            end

          {funs, first, disp, raw}

        {:function, anno, name, arity, clauses}, {funs, first, cur, raw} ->
          entry = %{
            name: name,
            arity: arity,
            anno: anno,
            line: line_of(anno),
            col: col_of(anno),
            file: cur,
            raw_file: raw,
            boilerplate?: gen_server_boilerplate_file?(raw),
            clauses: clauses
          }

          {Map.put(funs, {name, arity}, entry), first, cur, raw}

        _other, acc ->
          acc
      end)

    {funs, first_user_file || fallback_file}
  end

  defp refuse_unsupported_callbacks(mod, funs) do
    Enum.reduce_while(@unsupported_callbacks, :ok, fn {name, arity} = key, :ok ->
      case Map.get(funs, key) do
        %{boilerplate?: false} = entry ->
          {:halt,
           {:error,
            refusal(
              entry.file,
              entry.line,
              mod,
              name,
              arity,
              "callback #{name}/#{arity} is not supported (only init/1, handle_call/3, and handle_cast/2 are supported)"
            )}}

        _ ->
          {:cont, :ok}
      end
    end)
  end

  defp fetch_init(mod, funs, module_file) do
    case Map.get(funs, {:init, 1}) do
      nil ->
        {:error, "#{module_file}:1: #{format_module(mod)}: missing required callback init/1"}

      %{boilerplate?: true} = entry ->
        # `use GenServer` injects `def init(init_arg), do: {:ok, init_arg}`.
        {:ok, %{entry | file: module_file, boilerplate?: false}}

      entry ->
        {:ok, entry}
    end
  end

  defp fetch_handlers(mod, funs, module_file) do
    call_fn =
      case Map.get(funs, {:handle_call, 3}) do
        %{boilerplate?: false} = entry -> entry
        _ -> nil
      end

    cast_fn =
      case Map.get(funs, {:handle_cast, 2}) do
        %{boilerplate?: false} = entry -> entry
        _ -> nil
      end

    if is_nil(call_fn) and is_nil(cast_fn) do
      {:error,
       "#{module_file}:1: #{format_module(mod)}: module must define handle_call/3 or handle_cast/2"}
    else
      empty_call = %{
        name: :handle_call,
        arity: 3,
        line: 1,
        col: nil,
        file: module_file,
        raw_file: module_file,
        boilerplate?: false,
        clauses: []
      }

      empty_cast = %{
        name: :handle_cast,
        arity: 2,
        line: 1,
        col: nil,
        file: module_file,
        raw_file: module_file,
        boilerplate?: false,
        clauses: []
      }

      {:ok, call_fn || empty_call, cast_fn || empty_cast}
    end
  end

  defp validate_module_graph(mod, funs, init_fn, call_fn, cast_fn) do
    local_keys =
      funs
      |> Enum.reject(fn {_k, v} -> v.boilerplate? end)
      |> Map.new(fn {k, v} -> {k, v} end)

    with {:ok, init_v, calls1} <- validate_function(mod, init_fn, :init, local_keys),
         {:ok, call_v, calls2} <- validate_function(mod, call_fn, :handle_call, local_keys),
         {:ok, cast_v, calls3} <- validate_function(mod, cast_fn, :handle_cast, local_keys),
         initial_work = MapSet.union(calls1, MapSet.union(calls2, calls3)),
         {:ok, helpers_map} <- validate_helpers(mod, initial_work, MapSet.new(), %{}, local_keys),
         :ok <- validate_callback_return(mod, init_v, :init, helpers_map),
         :ok <- validate_callback_return(mod, call_v, :handle_call, helpers_map),
         :ok <- validate_callback_return(mod, cast_v, :handle_cast, helpers_map) do
      helpers =
        helpers_map
        |> Map.values()
        |> Enum.sort_by(fn h -> {h.line, h.name, h.arity} end)

      {:ok,
       %{
         init: init_v,
         handle_call: call_v,
         handle_cast: cast_v,
         helpers: helpers
       }}
    end
  end

  defp validate_helpers(mod, worklist, visited, acc, local_keys) do
    pending = MapSet.difference(worklist, visited)

    if MapSet.size(pending) == 0 do
      {:ok, acc}
    else
      Enum.reduce_while(
        Enum.sort(MapSet.to_list(pending)),
        {:ok, {visited, acc, MapSet.new()}},
        fn key, {:ok, {vis, map, next_work}} ->
          vis = MapSet.put(vis, key)

          case Map.get(local_keys, key) do
            nil ->
              # Should already be caught when validating the call site, but guard here too.
              {name, arity} = key

              {:halt,
               {:error, "#{format_module(mod)}:#{name}/#{arity}: undefined local function"}}

            entry ->
              case validate_function(mod, entry, :helper, local_keys) do
                {:ok, fn_v, calls} ->
                  {:cont, {:ok, {vis, Map.put(map, key, fn_v), MapSet.union(next_work, calls)}}}

                {:error, _} = err ->
                  {:halt, err}
              end
          end
        end
      )
      |> case do
        {:ok, {vis, map, next_work}} ->
          validate_helpers(mod, next_work, vis, map, local_keys)

        {:error, _} = err ->
          err
      end
    end
  end

  defp validate_function(mod, entry, role, local_keys) do
    ctx = %{
      mod: mod,
      fn_name: entry.name,
      arity: entry.arity,
      file: entry.file,
      local_keys: local_keys
    }

    entry.clauses
    |> Enum.with_index(1)
    |> Enum.reduce_while({:ok, {[], MapSet.new()}}, fn {clause, idx}, {:ok, {acc, calls}} ->
      case validate_clause(clause, idx, role, ctx) do
        {:ok, c_v, c_calls} ->
          {:cont, {:ok, {acc ++ [c_v], MapSet.union(calls, c_calls)}}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, {clauses_v, calls}} ->
        {:ok,
         %{
           name: entry.name,
           arity: entry.arity,
           file: entry.file,
           line: entry.line,
           col: entry.col,
           clauses: clauses_v
         }, calls}

      {:error, _} = err ->
        err
    end
  end

  defp validate_clause({:clause, anno, pats, guards, body}, idx, role, ctx) do
    with :ok <- check_from_arg(role, pats, guards, body, ctx),
         {:ok, pats_v} <- validate_patterns(pats, ctx),
         {:ok, guards_v} <- validate_guard_seq(guards, ctx),
         {:ok, body_v, calls} <- validate_expr_list(body, ctx) do
      # Drop the unused From parameter for handle_call/3 after validating it.
      kept_pats =
        case role do
          :handle_call ->
            [req_pat, _from_pat, state_pat] = pats_v
            [req_pat, state_pat]

          _ ->
            pats_v
        end

      {:ok,
       %{
         index: idx,
         file: ctx.file,
         line: line_of(anno),
         col: col_of(anno),
         patterns: kept_pats,
         guards: guards_v,
         body: body_v
       }, calls}
    end
  end

  # The From argument of handle_call/3 may only be `_` or an unused variable.
  defp check_from_arg(:handle_call, [req_pat, from_pat, state_pat], guards, body, ctx) do
    case from_pat do
      {:var, _anno, :_} ->
        :ok

      {:var, _anno, from_name} ->
        case find_var_use(from_name, [req_pat, state_pat, guards, body]) do
          nil ->
            :ok

          use_anno ->
            {:error,
             refusal(
               ctx,
               use_anno,
               "use of From argument (#{from_name}) in handle_call/3 is not supported"
             )}
        end

      other ->
        {:error,
         refusal(
           ctx,
           anno_of(other),
           "destructuring From argument in handle_call/3 is not supported"
         )}
    end
  end

  defp check_from_arg(_role, _pats, _guards, _body, _ctx), do: :ok

  defp find_var_use(name, {:var, anno, name}), do: anno

  defp find_var_use(name, list) when is_list(list) do
    Enum.find_value(list, &find_var_use(name, &1))
  end

  defp find_var_use(name, tuple) when is_tuple(tuple) do
    tuple |> Tuple.to_list() |> Enum.find_value(&find_var_use(name, &1))
  end

  defp find_var_use(_name, _other), do: nil

  # -- Return shape validation ------------------------------------------------

  defp validate_callback_return(_mod, %{clauses: []}, _role, _helpers), do: :ok

  defp validate_callback_return(mod, fn_v, role, helpers) do
    ctx = %{
      mod: mod,
      fn_name: fn_v.name,
      arity: fn_v.arity,
      file: fn_v.file
    }

    Enum.reduce_while(fn_v.clauses, :ok, fn clause, :ok ->
      case check_tail_expr(List.last(clause.body), role, ctx, helpers, MapSet.new()) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp check_tail_expr({:block, _anno, exprs}, role, ctx, helpers, seen) do
    check_tail_expr(List.last(exprs), role, ctx, helpers, seen)
  end

  defp check_tail_expr({:case, _anno, _scrut, clauses}, role, ctx, helpers, seen) do
    Enum.reduce_while(clauses, :ok, fn clause, :ok ->
      case List.last(clause.body) do
        {:runtime_err, _, _} ->
          {:cont, :ok}

        last ->
          case check_tail_expr(last, role, ctx, helpers, seen) do
            :ok -> {:cont, :ok}
            err -> {:halt, err}
          end
      end
    end)
  end

  defp check_tail_expr({:if, _anno, clauses}, role, ctx, helpers, seen) do
    Enum.reduce_while(clauses, :ok, fn clause, :ok ->
      case check_tail_expr(List.last(clause.body), role, ctx, helpers, seen) do
        :ok -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp check_tail_expr({:local_call, anno, name, args}, role, ctx, helpers, seen) do
    key = {name, length(args)}

    if MapSet.member?(seen, key) do
      :ok
    else
      case Map.get(helpers, key) do
        nil ->
          {:error, bad_return_error(ctx, anno, role, "call #{name}/#{length(args)}")}

        helper ->
          h_ctx = %{mod: ctx.mod, fn_name: helper.name, arity: helper.arity, file: helper.file}
          seen1 = MapSet.put(seen, key)

          Enum.reduce_while(helper.clauses, :ok, fn clause, :ok ->
            case check_tail_expr(List.last(clause.body), role, h_ctx, helpers, seen1) do
              :ok -> {:cont, :ok}
              err -> {:halt, err}
            end
          end)
      end
    end
  end

  defp check_tail_expr({:tuple, _anno, [{:atom, _, :ok}, _state]}, :init, _ctx, _helpers, _seen),
    do: :ok

  defp check_tail_expr(
         {:tuple, _anno, [{:atom, _, :reply}, _rep, _state]},
         :handle_call,
         _ctx,
         _helpers,
         _seen
       ),
       do: :ok

  defp check_tail_expr(
         {:tuple, _anno, [{:atom, _, :noreply}, _state]},
         :handle_cast,
         _ctx,
         _helpers,
         _seen
       ),
       do: :ok

  defp check_tail_expr({:match, _anno, _pat, rhs}, role, ctx, helpers, seen) do
    check_tail_expr(rhs, role, ctx, helpers, seen)
  end

  defp check_tail_expr(other, role, ctx, _helpers, _seen) do
    {:error, bad_return_error(ctx, anno_of(other), role, describe_expr(other))}
  end

  defp bad_return_error(ctx, anno, :init, desc) do
    refusal(ctx, anno, "unsupported init/1 return shape #{desc} (expected {ok, State})")
  end

  defp bad_return_error(ctx, anno, :handle_call, desc) do
    refusal(
      ctx,
      anno,
      "unsupported handle_call/3 return shape #{desc} (expected {reply, Reply, State})"
    )
  end

  defp bad_return_error(ctx, anno, :handle_cast, desc) do
    refusal(
      ctx,
      anno,
      "unsupported handle_cast/2 return shape #{desc} (expected {noreply, State})"
    )
  end

  # -- Patterns ---------------------------------------------------------------

  defp validate_patterns(pats, ctx) do
    Enum.reduce_while(pats, {:ok, []}, fn p, {:ok, acc} ->
      case validate_pattern(p, ctx) do
        {:ok, p_v} -> {:cont, {:ok, acc ++ [p_v]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp validate_pattern({:var, anno, name}, _ctx), do: {:ok, {:var, anno, name}}
  defp validate_pattern({:atom, anno, a}, _ctx), do: {:ok, {:atom, anno, a}}
  defp validate_pattern({nil, anno}, _ctx), do: {:ok, {nil, anno}}

  defp validate_pattern({:integer, anno, n}, ctx) do
    validate_i64(n, anno, ctx)
  end

  defp validate_pattern({:op, anno, :-, {:integer, _, n}}, ctx) do
    validate_i64(-n, anno, ctx)
  end

  defp validate_pattern({:op, anno, :+, {:integer, _, n}}, ctx) do
    validate_i64(n, anno, ctx)
  end

  defp validate_pattern({:cons, anno, h, t}, ctx) do
    with {:ok, h_v} <- validate_pattern(h, ctx),
         {:ok, t_v} <- validate_pattern(t, ctx) do
      {:ok, {:cons, anno, h_v, t_v}}
    end
  end

  defp validate_pattern({:tuple, anno, elems}, ctx) do
    with {:ok, elems_v} <- validate_patterns(elems, ctx) do
      {:ok, {:tuple, anno, elems_v}}
    end
  end

  defp validate_pattern({:map, anno, fields}, ctx) do
    Enum.reduce_while(fields, {:ok, []}, fn
      {:map_field_exact, fanno, k, v}, {:ok, acc} ->
        with {:ok, k_v} <- validate_literal_key(k, ctx),
             {:ok, v_v} <- validate_pattern(v, ctx) do
          {:cont, {:ok, acc ++ [{:map_field_exact, fanno, k_v, v_v}]}}
        else
          err -> {:halt, err}
        end

      other, _acc ->
        {:halt, {:error, refusal(ctx, anno_of(other), "unsupported map pattern field")}}
    end)
    |> case do
      {:ok, fs} -> {:ok, {:map, anno, fs}}
      err -> err
    end
  end

  defp validate_pattern({:match, anno, p1, p2}, ctx) do
    with {:ok, p1_v} <- validate_pattern(p1, ctx),
         {:ok, p2_v} <- validate_pattern(p2, ctx) do
      {:ok, {:match, anno, p1_v, p2_v}}
    end
  end

  defp validate_pattern({:float, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "float literal in pattern is not supported")}

  defp validate_pattern({:bin, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "binary pattern is not supported")}

  defp validate_pattern({:string, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "charlist string pattern is not supported")}

  defp validate_pattern({:record, anno, name, _}, ctx),
    do: {:error, refusal(ctx, anno, "record pattern ##{name}{} is not supported")}

  defp validate_pattern(other, ctx),
    do: {:error, refusal(ctx, anno_of(other), "unsupported pattern #{describe_form(other)}")}

  # Literal keys for maps (atoms, integers, nil, literal tuples/lists, or already-bound vars in patterns?
  # Only literal keys are allowed in map syntax per subset spec).
  defp validate_literal_key({:atom, anno, a}, _ctx), do: {:ok, {:atom, anno, a}}
  defp validate_literal_key({nil, anno}, _ctx), do: {:ok, {nil, anno}}
  defp validate_literal_key({:integer, anno, n}, ctx), do: validate_i64(n, anno, ctx)

  defp validate_literal_key({:op, anno, :-, {:integer, _, n}}, ctx),
    do: validate_i64(-n, anno, ctx)

  defp validate_literal_key({:op, anno, :+, {:integer, _, n}}, ctx),
    do: validate_i64(n, anno, ctx)

  defp validate_literal_key({:tuple, anno, elems}, ctx) do
    Enum.reduce_while(elems, {:ok, []}, fn e, {:ok, acc} ->
      case validate_literal_key(e, ctx) do
        {:ok, e_v} -> {:cont, {:ok, acc ++ [e_v]}}
        err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, es} -> {:ok, {:tuple, anno, es}}
      err -> err
    end
  end

  defp validate_literal_key({:cons, anno, h, t}, ctx) do
    with {:ok, h_v} <- validate_literal_key(h, ctx),
         {:ok, t_v} <- validate_literal_key(t, ctx) do
      {:ok, {:cons, anno, h_v, t_v}}
    end
  end

  defp validate_literal_key(other, ctx) do
    {:error,
     refusal(
       ctx,
       anno_of(other),
       "non-literal map key #{describe_form(other)} is not supported (map keys must be literals)"
     )}
  end

  # -- Guards -----------------------------------------------------------------

  defp validate_guard_seq(guards, ctx) do
    Enum.reduce_while(guards, {:ok, []}, fn conj, {:ok, acc} ->
      case validate_guard_conj(conj, ctx) do
        {:ok, conj_v} -> {:cont, {:ok, acc ++ [conj_v]}}
        err -> {:halt, err}
      end
    end)
  end

  defp validate_guard_conj(conj, ctx) do
    Enum.reduce_while(conj, {:ok, []}, fn g, {:ok, acc} ->
      case validate_guard(g, ctx) do
        {:ok, g_v} -> {:cont, {:ok, acc ++ [g_v]}}
        err -> {:halt, err}
      end
    end)
  end

  defp validate_guard({:var, anno, name}, _ctx), do: {:ok, {:var, anno, name}}
  defp validate_guard({:atom, anno, a}, _ctx), do: {:ok, {:atom, anno, a}}
  defp validate_guard({nil, anno}, _ctx), do: {:ok, {nil, anno}}
  defp validate_guard({:integer, anno, n}, ctx), do: validate_i64(n, anno, ctx)

  defp validate_guard({:cons, anno, h, t}, ctx) do
    with {:ok, h_v} <- validate_guard(h, ctx),
         {:ok, t_v} <- validate_guard(t, ctx) do
      {:ok, {:cons, anno, h_v, t_v}}
    end
  end

  defp validate_guard({:tuple, anno, elems}, ctx) do
    with {:ok, elems_v} <- validate_guard_conj(elems, ctx) do
      {:ok, {:tuple, anno, elems_v}}
    end
  end

  defp validate_guard({:map, anno, fields}, ctx) do
    validate_map_fields(fields, ctx, &validate_guard/2)
    |> case do
      {:ok, fs} -> {:ok, {:map, anno, fs}}
      err -> err
    end
  end

  defp validate_guard({:op, anno, op, arg}, ctx) when op in @unary_ops do
    with {:ok, arg_v} <- validate_guard(arg, ctx) do
      {:ok, {:op, anno, op, arg_v}}
    end
  end

  defp validate_guard({:op, anno, op, lhs, rhs}, ctx) when op in @binary_ops do
    with {:ok, l_v} <- validate_guard(lhs, ctx),
         {:ok, r_v} <- validate_guard(rhs, ctx) do
      {:ok, {:op, anno, op, l_v, r_v}}
    end
  end

  defp validate_guard({:call, anno, {:atom, _, name}, args}, ctx) do
    arity = length(args)

    if MapSet.member?(@supported_guard_bifs, {name, arity}) do
      with {:ok, args_v} <- validate_guard_conj(args, ctx) do
        {:ok, {:bif_call, anno, :erlang, name, args_v}}
      end
    else
      {:error, refusal(ctx, anno, "guard BIF #{name}/#{arity} is not supported")}
    end
  end

  defp validate_guard(
         {:call, anno, {:remote, _, {:atom, _, :erlang}, {:atom, _, name}}, args},
         ctx
       ) do
    arity = length(args)

    if MapSet.member?(@supported_guard_bifs, {name, arity}) or
         MapSet.member?(@supported_erlang_bifs, {name, arity}) do
      with {:ok, args_v} <- validate_guard_conj(args, ctx) do
        {:ok, {:bif_call, anno, :erlang, name, args_v}}
      end
    else
      {:error, refusal(ctx, anno, "guard BIF erlang:#{name}/#{arity} is not supported")}
    end
  end

  defp validate_guard(other, ctx) do
    {:error, refusal(ctx, anno_of(other), "unsupported guard expression #{describe_form(other)}")}
  end

  # -- Expressions ------------------------------------------------------------

  defp validate_expr_list(exprs, ctx) do
    Enum.reduce_while(exprs, {:ok, [], MapSet.new()}, fn e, {:ok, acc, calls} ->
      case validate_expr(e, ctx) do
        {:ok, e_v, e_calls} -> {:cont, {:ok, acc ++ [e_v], MapSet.union(calls, e_calls)}}
        err -> {:halt, err}
      end
    end)
  end

  defp validate_expr({:var, anno, name}, _ctx), do: {:ok, {:var, anno, name}, MapSet.new()}
  defp validate_expr({:atom, anno, a}, _ctx), do: {:ok, {:atom, anno, a}, MapSet.new()}
  defp validate_expr({nil, anno}, _ctx), do: {:ok, {nil, anno}, MapSet.new()}

  defp validate_expr({:integer, anno, n}, ctx) do
    with {:ok, lit} <- validate_i64(n, anno, ctx), do: {:ok, lit, MapSet.new()}
  end

  defp validate_expr({:cons, anno, h, t}, ctx) do
    with {:ok, h_v, c1} <- validate_expr(h, ctx),
         {:ok, t_v, c2} <- validate_expr(t, ctx) do
      {:ok, {:cons, anno, h_v, t_v}, MapSet.union(c1, c2)}
    end
  end

  defp validate_expr({:tuple, anno, elems}, ctx) do
    with {:ok, elems_v, calls} <- validate_expr_list(elems, ctx) do
      {:ok, {:tuple, anno, elems_v}, calls}
    end
  end

  defp validate_expr({:map, anno, fields}, ctx) do
    with {:ok, fs, calls} <- validate_expr_map_fields(fields, ctx) do
      {:ok, {:map, anno, fs}, calls}
    end
  end

  defp validate_expr({:map, anno, base, fields}, ctx) do
    with {:ok, base_v, c1} <- validate_expr(base, ctx),
         {:ok, fs, c2} <- validate_expr_map_fields(fields, ctx) do
      {:ok, {:map, anno, base_v, fs}, MapSet.union(c1, c2)}
    end
  end

  defp validate_expr({:match, anno, pat, rhs}, ctx) do
    with {:ok, pat_v} <- validate_pattern(pat, ctx),
         {:ok, rhs_v, calls} <- validate_expr(rhs, ctx) do
      {:ok, {:match, anno, pat_v, rhs_v}, calls}
    end
  end

  defp validate_expr({:block, anno, exprs}, ctx) do
    with {:ok, exprs_v, calls} <- validate_expr_list(exprs, ctx) do
      {:ok, {:block, anno, exprs_v}, calls}
    end
  end

  defp validate_expr({:op, anno, :!, _lhs, _rhs}, ctx) do
    {:error, refusal(ctx, anno, "send operator (!) is not supported")}
  end

  defp validate_expr({:op, anno, op, arg}, ctx) when op in @unary_ops do
    with {:ok, arg_v, calls} <- validate_expr(arg, ctx) do
      {:ok, {:op, anno, op, arg_v}, calls}
    end
  end

  defp validate_expr({:op, anno, op, lhs, rhs}, ctx) when op in @binary_ops do
    with {:ok, l_v, c1} <- validate_expr(lhs, ctx),
         {:ok, r_v, c2} <- validate_expr(rhs, ctx) do
      {:ok, {:op, anno, op, l_v, r_v}, MapSet.union(c1, c2)}
    end
  end

  defp validate_expr({:op, anno, op, _arg}, ctx) do
    {:error, refusal(ctx, anno, "unary operator #{op} is not supported")}
  end

  defp validate_expr({:op, anno, op, _lhs, _rhs}, ctx) do
    {:error, refusal(ctx, anno, "operator #{op} is not supported")}
  end

  defp validate_expr({:case, anno, scrut, clauses} = node, ctx) do
    case recognize_elixir_dot_access(node) do
      {:ok, target_expr, field_atom} ->
        with {:ok, target_v, calls} <- validate_expr(target_expr, ctx) do
          {:ok, {:bif_call, anno, :maps, :get, [{:atom, anno, field_atom}, target_v]}, calls}
        end

      :none ->
        with {:ok, scrut_v, c1} <- validate_expr(scrut, ctx),
             {:ok, clauses_v, c2} <- validate_case_clauses(clauses, ctx) do
          {:ok, {:case, anno, scrut_v, clauses_v}, MapSet.union(c1, c2)}
        end
    end
  end

  defp validate_expr({:if, anno, clauses}, ctx) do
    with {:ok, clauses_v, calls} <- validate_if_clauses(clauses, ctx) do
      {:ok, {:if, anno, clauses_v}, calls}
    end
  end

  # Local call (either a function in this module, or an auto-imported Erlang BIF)
  defp validate_expr({:call, anno, {:atom, _, name}, args}, ctx) do
    arity = length(args)

    cond do
      Map.has_key?(ctx.local_keys, {name, arity}) ->
        with {:ok, args_v, calls} <- validate_expr_list(args, ctx) do
          {:ok, {:local_call, anno, name, args_v}, MapSet.put(calls, {name, arity})}
        end

      MapSet.member?(@supported_erlang_bifs, {name, arity}) ->
        with {:ok, args_v, calls} <- validate_expr_list(args, ctx) do
          {:ok, {:bif_call, anno, :erlang, name, args_v}, calls}
        end

      name in [:spawn, :spawn_link, :spawn_monitor, :spawn_opt] ->
        {:error, refusal(ctx, anno, "spawn (#{name}/#{arity}) is not supported")}

      name in [:send, :monitor, :demonitor, :link, :unlink] ->
        {:error, refusal(ctx, anno, "process primitive #{name}/#{arity} is not supported")}

      name in [:put, :get, :erase] ->
        {:error, refusal(ctx, anno, "process dictionary call #{name}/#{arity} is not supported")}

      name in [:error, :throw, :exit] ->
        {:error, refusal(ctx, anno, "exception/crash call #{name}/#{arity} is not supported")}

      true ->
        {:error, refusal(ctx, anno, "unsupported call #{name}/#{arity}")}
    end
  end

  # Remote call
  defp validate_expr(
         {:call, anno, {:remote, _, {:atom, _, mod}, {:atom, _, fun}}, args},
         ctx
       ) do
    arity = length(args)

    cond do
      mod == :erlang and MapSet.member?(@supported_erlang_bifs, {fun, arity}) ->
        with {:ok, args_v, calls} <- validate_expr_list(args, ctx) do
          {:ok, {:bif_call, anno, :erlang, fun, args_v}, calls}
        end

      MapSet.member?(@supported_remote_calls, {mod, fun, arity}) ->
        with {:ok, args_v, calls} <- validate_expr_list(args, ctx) do
          {:ok, {:bif_call, anno, mod, fun, args_v}, calls}
        end

      mod == :erlang and fun in [:spawn, :spawn_link, :spawn_monitor, :spawn_opt] ->
        {:error, refusal(ctx, anno, "spawn (erlang:#{fun}/#{arity}) is not supported")}

      mod == :erlang and fun in [:send, :monitor, :demonitor, :link, :unlink, :self] ->
        {:error, refusal(ctx, anno, "process primitive erlang:#{fun}/#{arity} is not supported")}

      mod == :erlang and fun in [:put, :get, :erase] ->
        {:error,
         refusal(ctx, anno, "process dictionary call erlang:#{fun}/#{arity} is not supported")}

      mod == :ets ->
        {:error, refusal(ctx, anno, "ETS call ets:#{fun}/#{arity} is not supported")}

      mod in [:gen_server, GenServer] ->
        {:error,
         refusal(
           ctx,
           anno,
           "remote call #{format_module(mod)}:#{fun}/#{arity} is not supported"
         )}

      true ->
        {:error,
         refusal(
           ctx,
           anno,
           "remote call #{format_module(mod)}:#{fun}/#{arity} is not supported"
         )}
    end
  end

  defp validate_expr({:call, anno, {:remote, _, _m, _f}, args}, ctx) do
    {:error, refusal(ctx, anno, "dynamic remote call (arity #{length(args)}) is not supported")}
  end

  defp validate_expr({:call, anno, _fun_expr, args}, ctx) do
    {:error, refusal(ctx, anno, "higher-order call (arity #{length(args)}) is not supported")}
  end

  defp validate_expr({:receive, anno, _clauses}, ctx),
    do: {:error, refusal(ctx, anno, "receive expression is not supported")}

  defp validate_expr({:receive, anno, _clauses, _after_e, _after_b}, ctx),
    do: {:error, refusal(ctx, anno, "receive expression is not supported")}

  defp validate_expr({:try, anno, _, _, _, _}, ctx),
    do: {:error, refusal(ctx, anno, "try expression is not supported")}

  defp validate_expr({:catch, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "catch expression is not supported")}

  defp validate_expr({:fun, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "anonymous function (fun) is not supported")}

  defp validate_expr({:lc, anno, _, _}, ctx),
    do: {:error, refusal(ctx, anno, "list comprehension is not supported")}

  defp validate_expr({:bc, anno, _, _}, ctx),
    do: {:error, refusal(ctx, anno, "binary comprehension is not supported")}

  defp validate_expr({:mc, anno, _, _}, ctx),
    do: {:error, refusal(ctx, anno, "map comprehension is not supported")}

  defp validate_expr({:bin, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "binary/bitstring is not supported")}

  defp validate_expr({:float, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "float literal is not supported")}

  defp validate_expr({:string, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "charlist string literal is not supported")}

  defp validate_expr({:record, anno, name, _}, ctx),
    do: {:error, refusal(ctx, anno, "record expression ##{name}{} is not supported")}

  defp validate_expr({:record, anno, _, name, _}, ctx),
    do: {:error, refusal(ctx, anno, "record update ##{name}{} is not supported")}

  defp validate_expr({:record_field, anno, _, name, _}, ctx),
    do: {:error, refusal(ctx, anno, "record field access ##{name}{} is not supported")}

  defp validate_expr({:maybe, anno, _}, ctx),
    do: {:error, refusal(ctx, anno, "maybe expression is not supported")}

  defp validate_expr({:maybe, anno, _, _}, ctx),
    do: {:error, refusal(ctx, anno, "maybe expression is not supported")}

  defp validate_expr(other, ctx) do
    {:error, refusal(ctx, anno_of(other), "unsupported expression #{describe_form(other)}")}
  end

  defp validate_case_clauses(clauses, ctx) do
    Enum.reduce_while(clauses, {:ok, [], MapSet.new()}, fn
      {:clause, canno, [pat], guards, body}, {:ok, acc, calls} ->
        case recognize_elixir_generated_error_clause(canno, pat, guards, body) do
          {:ok, err_tag} ->
            clause_v = %{
              line: line_of(canno),
              col: col_of(canno),
              patterns: [pat],
              guards: [],
              body: [{:runtime_err, canno, err_tag}]
            }

            {:cont, {:ok, acc ++ [clause_v], calls}}

          :none ->
            with {:ok, pat_v} <- validate_pattern(pat, ctx),
                 {:ok, guards_v} <- validate_guard_seq(guards, ctx),
                 {:ok, body_v, c_calls} <- validate_expr_list(body, ctx) do
              clause_v = %{
                line: line_of(canno),
                col: col_of(canno),
                patterns: [pat_v],
                guards: guards_v,
                body: body_v
              }

              {:cont, {:ok, acc ++ [clause_v], MapSet.union(calls, c_calls)}}
            else
              err -> {:halt, err}
            end
        end

      other, _acc ->
        {:halt, {:error, refusal(ctx, anno_of(other), "malformed case clause")}}
    end)
  end

  defp validate_if_clauses(clauses, ctx) do
    Enum.reduce_while(clauses, {:ok, [], MapSet.new()}, fn
      {:clause, canno, [], guards, body}, {:ok, acc, calls} ->
        with {:ok, guards_v} <- validate_guard_seq(guards, ctx),
             {:ok, body_v, c_calls} <- validate_expr_list(body, ctx) do
          clause_v = %{
            line: line_of(canno),
            col: col_of(canno),
            patterns: [],
            guards: guards_v,
            body: body_v
          }

          {:cont, {:ok, acc ++ [clause_v], MapSet.union(calls, c_calls)}}
        else
          err -> {:halt, err}
        end

      other, _acc ->
        {:halt, {:error, refusal(ctx, anno_of(other), "malformed if clause")}}
    end)
  end

  # Elixir compiles `map.field` into a generated `case` that matches `#{field := V}`
  # and falls back to `elixir_erl_pass:no_parens_remote(V, field)`.
  defp recognize_elixir_dot_access(
         {:case, canno, target,
          [
            {:clause, _, [{:map, _, [{:map_field_exact, _, {:atom, _, field}, {:var, _, v1}}]}],
             [], [{:var, _, v1}]},
            {:clause, _, [{:var, _, v2}], [],
             [
               {:case, _,
                {:call, _,
                 {:remote, _, {:atom, _, :elixir_erl_pass}, {:atom, _, :no_parens_remote}},
                 [{:var, _, v2}, {:atom, _, field}]}, _}
             ]}
          ]}
       ) do
    if generated?(canno) do
      {:ok, target, field}
    else
      :none
    end
  end

  defp recognize_elixir_dot_access(_), do: :none

  # Elixir compiles `a and b` / `a or b` with a generated fallback calling
  # `:erlang.error({:badbool, op, v})`, and `cond` with `:erlang.error(:cond_clause)`.
  defp recognize_elixir_generated_error_clause(
         canno,
         {:var, _, v},
         [],
         [
           {:call, _, {:remote, _, {:atom, _, :erlang}, {:atom, _, :error}},
            [{:tuple, _, [{:atom, _, :badbool}, {:atom, _, op}, {:var, _, v}]}]}
         ]
       )
       when op in [:and, :or] do
    if generated?(canno), do: {:ok, "badbool"}, else: :none
  end

  defp recognize_elixir_generated_error_clause(
         canno,
         {:atom, _, false},
         [],
         [
           {:call, _, {:remote, _, {:atom, _, :erlang}, {:atom, _, :error}},
            [{:atom, _, :cond_clause}]}
         ]
       ) do
    if generated?(canno), do: {:ok, "cond_clause"}, else: :none
  end

  defp recognize_elixir_generated_error_clause(_, _, _, _), do: :none

  defp validate_map_fields(fields, ctx, val_fn) do
    Enum.reduce_while(fields, {:ok, []}, fn
      {tag, fanno, k, v}, {:ok, acc} when tag in [:map_field_assoc, :map_field_exact] ->
        with {:ok, k_v} <- validate_literal_key(k, ctx),
             {:ok, v_v} <- val_fn.(v, ctx) do
          {:cont, {:ok, acc ++ [{tag, fanno, k_v, v_v}]}}
        else
          err -> {:halt, err}
        end

      other, _acc ->
        {:halt, {:error, refusal(ctx, anno_of(other), "unsupported map field")}}
    end)
  end

  defp validate_expr_map_fields(fields, ctx) do
    Enum.reduce_while(fields, {:ok, [], MapSet.new()}, fn
      {tag, fanno, k, v}, {:ok, acc, calls} when tag in [:map_field_assoc, :map_field_exact] ->
        with {:ok, k_v} <- validate_literal_key(k, ctx),
             {:ok, v_v, c} <- validate_expr(v, ctx) do
          {:cont, {:ok, acc ++ [{tag, fanno, k_v, v_v}], MapSet.union(calls, c)}}
        else
          err -> {:halt, err}
        end

      other, _acc ->
        {:halt, {:error, refusal(ctx, anno_of(other), "unsupported map field")}}
    end)
  end

  defp validate_i64(n, anno, _ctx) when is_integer(n) and n >= @i64_min and n <= @i64_max do
    {:ok, {:integer, anno, n}}
  end

  defp validate_i64(n, anno, ctx) do
    {:error, refusal(ctx, anno, "integer literal #{n} is outside signed 64-bit range")}
  end

  # -- Helpers ----------------------------------------------------------------

  defp gen_server_boilerplate_file?(raw) when is_binary(raw) do
    String.ends_with?(raw, "/lib/elixir/lib/gen_server.ex") or
      String.ends_with?(raw, "lib/gen_server.ex")
  end

  defp display_path(path) when is_binary(path) do
    cwd = File.cwd!()

    cond do
      String.starts_with?(path, cwd <> "/") ->
        Path.relative_to(path, cwd)

      Path.type(path) == :absolute ->
        Path.basename(path)

      true ->
        path
    end
  end

  defp to_str(x) when is_binary(x), do: x
  defp to_str(x) when is_list(x), do: List.to_string(x)

  defp line_of(anno) do
    case :erl_anno.line(anno) do
      n when is_integer(n) and n >= 0 -> n
      _ -> 0
    end
  rescue
    _ -> 0
  end

  defp col_of(anno) do
    case :erl_anno.column(anno) do
      n when is_integer(n) and n >= 1 -> n
      _ -> nil
    end
  rescue
    _ -> nil
  end

  defp generated?(anno) do
    :erl_anno.generated(anno) == true
  rescue
    _ -> false
  end

  defp anno_of(tuple) when is_tuple(tuple) and tuple_size(tuple) >= 2, do: elem(tuple, 1)
  defp anno_of(_), do: 0

  defp refusal(ctx, anno, reason) do
    refusal(ctx.file, line_of(anno), ctx.mod, ctx.fn_name, ctx.arity, reason)
  end

  defp refusal(file, line, mod, fn_name, arity, reason) do
    "#{file}:#{line}: #{format_module(mod)}:#{fn_name}/#{arity}: #{reason}"
  end

  defp describe_form(tuple) when is_tuple(tuple) and tuple_size(tuple) >= 1 do
    Atom.to_string(elem(tuple, 0))
  end

  defp describe_form(other), do: inspect(other)

  defp describe_expr({:atom, _, a}), do: inspect(a)
  defp describe_expr({:integer, _, n}), do: Integer.to_string(n)
  defp describe_expr({nil, _}), do: "[]"
  defp describe_expr({:var, _, name}), do: Atom.to_string(name)

  defp describe_expr({:tuple, _, elems}) do
    "{" <> Enum.map_join(elems, ", ", &describe_expr/1) <> "}"
  end

  defp describe_expr({:map, _, _}), do: "%{...}"
  defp describe_expr({:map, _, _, _}), do: "%{...}"
  defp describe_expr({:cons, _, _, _}), do: "[...]"
  defp describe_expr(other), do: describe_form(other)
end
