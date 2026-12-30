defmodule Muro.Beam.Reader do
  @moduledoc """
  Read a compiled `.beam` file's `debug_info` chunk as Core Erlang (`core_v1`,
  a `:cerl` `c_module`), validate that the server module fits the pure
  `gen_server` / `GenServer` subset, and produce a normalized Core Erlang IR
  with source `file:line` annotations on every clause.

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
                           {:is_pid, 1},
                           {:is_reference, 1},
                           {:is_tuple, 1},
                           {:is_list, 1},
                           {:is_map, 1},
                           {:is_number, 1},
                           {:is_record, 2},
                           {:is_record, 3},
                           {:element, 2},
                           {:setelement, 3},
                           {:tuple_size, 1},
                           {:length, 1},
                           {:hd, 1},
                           {:tl, 1},
                           {:map_size, 1},
                           {:is_map_key, 2},
                           {:map_get, 2},
                           {:++, 2},
                           {:--, 2}
                         ])

  @supported_guard_erlang_bifs @supported_erlang_bifs
                               |> MapSet.delete({:setelement, 3})
                               |> MapSet.delete({:++, 2})
                               |> MapSet.delete({:--, 2})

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
                            {Map, :delete, 2},
                            {:lists, :reverse, 1},
                            {:lists, :reverse, 2},
                            {:lists, :member, 2},
                            {:lists, :append, 2},
                            {:lists, :sum, 1},
                            {:lists, :last, 1},
                            {:lists, :nth, 2},
                            {:lists, :max, 1},
                            {:lists, :min, 1},
                            {:lists, :delete, 2},
                            {Enum, :sum, 1},
                            {Enum, :reverse, 1},
                            {Enum, :reverse, 2},
                            {Enum, :member?, 2},
                            {Enum, :__in__, 2},
                            {Enum, :count, 1},
                            {Enum, :empty?, 1},
                            {Enum, :min, 1},
                            {Enum, :max, 1},
                            {Enum, :concat, 2},
                            {Enum, :at, 2},
                            {Enum, :at, 3},
                            {Enum, :any?, 1},
                            {Enum, :all?, 1}
                          ])

  # Higher-order pure lists/Enum calls whose function argument must resolve
  # statically to a pure local function, pure allowlisted remote function, or
  # pure local closure of the exact required arity.
  @supported_ho_calls %{
    {:lists, :foldl, 3} => %{fun_pos: 0, fun_arity: 2},
    {:lists, :foldr, 3} => %{fun_pos: 0, fun_arity: 2},
    {:lists, :map, 2} => %{fun_pos: 0, fun_arity: 1},
    {:lists, :filter, 2} => %{fun_pos: 0, fun_arity: 1},
    {:lists, :any, 2} => %{fun_pos: 0, fun_arity: 1},
    {:lists, :all, 2} => %{fun_pos: 0, fun_arity: 1},
    {Enum, :map, 2} => %{fun_pos: 1, fun_arity: 1},
    {Enum, :filter, 2} => %{fun_pos: 1, fun_arity: 1},
    {Enum, :reject, 2} => %{fun_pos: 1, fun_arity: 1},
    {Enum, :reduce, 3} => %{fun_pos: 2, fun_arity: 2},
    {Enum, :reduce, 2} => %{fun_pos: 1, fun_arity: 2},
    {Enum, :any?, 2} => %{fun_pos: 1, fun_arity: 1},
    {Enum, :all?, 2} => %{fun_pos: 1, fun_arity: 1},
    {Enum, :count, 2} => %{fun_pos: 1, fun_arity: 1},
    {Enum, :find, 2} => %{fun_pos: 1, fun_arity: 1},
    {Enum, :find, 3} => %{fun_pos: 2, fun_arity: 1}
  }

  @unsupported_callbacks [
    {:handle_continue, 2},
    {:format_status, 1},
    {:format_status, 2}
  ]

  @gen_server_default_funs MapSet.new([
                             {:init, 1},
                             {:handle_call, 3},
                             {:handle_cast, 2},
                             {:handle_info, 2},
                             {:terminate, 2},
                             {:code_change, 3},
                             {:child_spec, 1}
                           ])

  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807

  @doc """
  Read and validate a `.beam` file from disk via its `core_v1` Core Erlang
  `debug_info` backend.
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
  Read and validate a `.beam` binary in memory via its `core_v1` Core Erlang
  `debug_info` backend.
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
  Validate a Core Erlang `c_module` directly.
  """
  def read_core(mod, core, opts \\ []) when is_atom(mod) do
    label = Keyword.get(opts, :label, "#{format_module(mod)}.beam")
    backend = Keyword.get(opts, :backend, :core_v1)

    if :cerl.is_c_module(core) do
      validate_core_module(mod, core, backend, label)
    else
      {:error, "#{label}: module #{format_module(mod)} input is not a Core Erlang c_module"}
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

  # -- Decoding debug_info -> Core Erlang c_module ----------------------------

  defp decode_and_validate(mod, {:debug_info_v1, _backend, :none}, label) do
    {:error, "#{label}: module #{format_module(mod)} has no debug_info (compile with debug_info)"}
  end

  defp decode_and_validate(mod, {:debug_info_v1, backend, data}, label) do
    case backend.debug_info(:core_v1, mod, data, []) do
      {:ok, core} ->
        if :cerl.is_c_module(core) do
          validate_core_module(mod, core, backend, label)
        else
          {:error,
           "#{label}: module #{format_module(mod)} core_v1 debug_info did not return a c_module"}
        end

      {:error, reason} ->
        {:error,
         "#{label}: module #{format_module(mod)} has no core_v1 debug_info (#{inspect(reason)})"}
    end
  end

  defp decode_and_validate(mod, {:raw_abstract_v1, _forms}, label) do
    {:error,
     "#{label}: module #{format_module(mod)} has raw_abstract_v1 debug_info, not core_v1 (recompile with OTP debug_info)"}
  end

  defp decode_and_validate(mod, :no_debug_info, label) do
    {:error, "#{label}: module #{format_module(mod)} has no debug_info (compile with debug_info)"}
  end

  defp decode_and_validate(mod, other, label) do
    {:error,
     "#{label}: module #{format_module(mod)} has unsupported debug_info format (#{inspect(other)})"}
  end

  # -- Module extraction & graph validation -----------------------------------

  defp validate_core_module(mod, core, backend, fallback_file) do
    {module_file, module_raw_file} = extract_module_file(core, fallback_file)
    default_loc = %{file: module_file, raw_file: module_raw_file, line: 0, col: nil}
    funs = extract_functions(core, default_loc)

    exports =
      core
      |> :cerl.module_exports()
      |> MapSet.new(fn fnm -> {:cerl.fname_id(fnm), :cerl.fname_arity(fnm)} end)

    with :ok <- refuse_unsupported_callbacks(mod, funs),
         {:ok, init_fn} <- fetch_init(mod, funs, module_file),
         {:ok, call_fn, cast_fn} <- fetch_handlers(mod, funs, module_file),
         {:ok, info_fn} <- fetch_info(funs),
         {:ok, term_fn} <- fetch_terminate(funs),
         {:ok, cc_fn, default_cc_fn, cc_exported?} <-
           fetch_code_change(funs, exports, module_file),
         {:ok, validated} <-
           validate_module_graph(
             mod,
             funs,
             exports,
             init_fn,
             call_fn,
             cast_fn,
             info_fn,
             term_fn,
             cc_fn,
             default_cc_fn
           ) do
      {:ok,
       %{
         module: mod,
         file: module_file,
         input_format: :core_v1,
         input_ast: :c_module,
         input_backend: backend,
         init: validated.init,
         handle_call: validated.handle_call,
         handle_cast: validated.handle_cast,
         handle_info: validated.handle_info,
         terminate: validated.terminate,
         code_change: validated.code_change,
         default_code_change: validated.default_code_change,
         code_change_exported?: cc_exported?,
         helpers: validated.helpers
       }}
    end
  end

  defp extract_module_file(core, fallback_file) do
    from_attrs =
      Enum.find_value(:cerl.module_attrs(core), fn {k, v} ->
        if :cerl.is_literal(k) and :cerl.concrete(k) == :file and :cerl.is_literal(v) do
          case :cerl.concrete(v) do
            entries when is_list(entries) ->
              Enum.find_value(entries, fn
                {filename, _line} ->
                  raw = to_str(filename)
                  if not gen_server_boilerplate_file?(raw), do: {display_path(raw), raw}

                _ ->
                  nil
              end)

            _ ->
              nil
          end
        end
      end)

    from_defs =
      if is_nil(from_attrs) do
        Enum.find_value(:cerl.module_defs(core), fn {_fname, fdef} ->
          case file_in_ann(:cerl.get_ann(fdef)) do
            raw when is_binary(raw) ->
              if not gen_server_boilerplate_file?(raw), do: {display_path(raw), raw}

            _ ->
              nil
          end
        end)
      else
        from_attrs
      end

    from_defs || {display_path(fallback_file), fallback_file}
  end

  defp extract_functions(core, default_loc) do
    Enum.reduce(:cerl.module_defs(core), %{}, fn {fname, fdef}, acc ->
      name = :cerl.fname_id(fname)
      arity = :cerl.fname_arity(fname)
      ann = :cerl.get_ann(fdef)
      loc = loc_from_ann(ann, default_loc)
      boilerplate? = boilerplate_def?(name, arity, ann, loc.raw_file)

      entry = %{
        name: name,
        arity: arity,
        loc: loc,
        line: loc.line,
        col: loc.col,
        file: loc.file,
        raw_file: loc.raw_file,
        boilerplate?: boilerplate?,
        fdef: fdef
      }

      Map.put(acc, {name, arity}, entry)
    end)
  end

  # Elixir's `use GenServer` injects default implementations for child_spec/1,
  # code_change/3, handle_info/2, terminate/2, handle_cast/2, and handle_call/3
  # carrying `{:file, ".../lib/elixir/lib/gen_server.ex"}` on the `c_fun`, and
  # injects a default `init/1` marked `:compiler_generated`. User-defined
  # callbacks carry the user's source file without `:compiler_generated`.
  # A user file that merely ends in `lib/gen_server.ex` is not that stdlib file.
  defp boilerplate_def?(name, arity, ann, raw_file) do
    gen_server_boilerplate_file?(raw_file) or
      (compiler_generated?(ann) and MapSet.member?(@gen_server_default_funs, {name, arity}))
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
              "callback #{name}/#{arity} is not supported (only init/1, handle_call/3, handle_cast/2, handle_info/2, terminate/2, and code_change/3 are supported)"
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
        line = max(entry.line, 1)
        loc = %{entry.loc | file: module_file, line: line}
        {:ok, %{entry | file: module_file, line: line, loc: loc, boilerplate?: false}}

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
      empty_call = empty_handler(:handle_call, 3, module_file)
      empty_cast = empty_handler(:handle_cast, 2, module_file)
      {:ok, call_fn || empty_call, cast_fn || empty_cast}
    end
  end

  defp fetch_info(funs) do
    case Map.get(funs, {:handle_info, 2}) do
      %{boilerplate?: false} = entry -> {:ok, entry}
      _ -> {:ok, nil}
    end
  end

  defp fetch_terminate(funs) do
    case Map.get(funs, {:terminate, 2}) do
      %{boilerplate?: false} = entry -> {:ok, entry}
      _ -> {:ok, nil}
    end
  end

  defp empty_handler(name, arity, module_file) do
    loc = %{file: module_file, raw_file: module_file, line: 1, col: nil}

    %{
      name: name,
      arity: arity,
      loc: loc,
      line: 1,
      col: nil,
      file: module_file,
      raw_file: module_file,
      boilerplate?: false,
      fdef: nil
    }
  end

  defp fetch_code_change(funs, exports, module_file) do
    exported? = MapSet.member?(exports, {:code_change, 3})

    case Map.get(funs, {:code_change, 3}) do
      nil ->
        {:ok, nil, nil, false}

      %{boilerplate?: true} = entry when exported? ->
        # `use GenServer` injects `def code_change(_old, state, _extra), do: {:ok, state}`.
        line = if gen_server_boilerplate_file?(entry.raw_file), do: 1, else: max(entry.line, 1)
        loc = %{entry.loc | file: module_file, raw_file: module_file, line: line}

        default_entry = %{
          entry
          | file: module_file,
            raw_file: module_file,
            line: line,
            loc: loc,
            boilerplate?: false
        }

        {:ok, nil, default_entry, true}

      %{boilerplate?: false} = entry when exported? ->
        {:ok, entry, nil, true}

      _ ->
        {:ok, nil, nil, false}
    end
  end

  defp validate_module_graph(
         mod,
         funs,
         exports,
         init_fn,
         call_fn,
         cast_fn,
         info_fn,
         term_fn,
         cc_fn,
         default_cc_fn
       ) do
    local_keys =
      funs
      |> Enum.reject(fn {_k, v} -> v.boilerplate? end)
      |> Map.new()

    with {:ok, init_v, calls1} <- validate_function(mod, init_fn, :init, local_keys, exports),
         {:ok, call_v, calls2} <-
           validate_function(mod, call_fn, :handle_call, local_keys, exports),
         {:ok, cast_v, calls3} <-
           validate_function(mod, cast_fn, :handle_cast, local_keys, exports),
         {:ok, info_v, calls_info} <-
           validate_optional_function(mod, info_fn, :handle_info, local_keys, exports),
         {:ok, term_v, calls_term} <-
           validate_optional_function(mod, term_fn, :terminate, local_keys, exports),
         {:ok, cc_v, calls4} <-
           validate_optional_function(mod, cc_fn, :code_change, local_keys, exports),
         {:ok, default_cc_v, calls5} <-
           validate_optional_function(mod, default_cc_fn, :code_change, local_keys, exports),
         initial_work =
           calls1
           |> MapSet.union(calls2)
           |> MapSet.union(calls3)
           |> MapSet.union(calls_info)
           |> MapSet.union(calls_term)
           |> MapSet.union(calls4)
           |> MapSet.union(calls5),
         {:ok, helpers_map} <-
           validate_helpers(mod, initial_work, MapSet.new(), %{}, local_keys, exports),
         :ok <- validate_callback_return(mod, init_v, :init, helpers_map),
         :ok <- validate_callback_return(mod, call_v, :handle_call, helpers_map),
         :ok <- validate_callback_return(mod, cast_v, :handle_cast, helpers_map),
         :ok <- validate_optional_callback_return(mod, info_v, :handle_info, helpers_map),
         :ok <- validate_optional_callback_return(mod, cc_v, :code_change, helpers_map),
         :ok <- validate_optional_callback_return(mod, default_cc_v, :code_change, helpers_map) do
      helpers =
        helpers_map
        |> Map.values()
        |> Enum.sort_by(fn h -> {h.line, h.name, h.arity} end)

      {:ok,
       %{
         init: init_v,
         handle_call: call_v,
         handle_cast: cast_v,
         handle_info: info_v,
         terminate: term_v,
         code_change: cc_v,
         default_code_change: default_cc_v,
         helpers: helpers
       }}
    end
  end

  defp validate_optional_function(_mod, nil, _role, _local_keys, _exports),
    do: {:ok, nil, MapSet.new()}

  defp validate_optional_function(mod, entry, role, local_keys, exports),
    do: validate_function(mod, entry, role, local_keys, exports)

  defp validate_optional_callback_return(_mod, nil, _role, _helpers), do: :ok

  defp validate_optional_callback_return(mod, fn_v, role, helpers),
    do: validate_callback_return(mod, fn_v, role, helpers)

  defp validate_helpers(mod, worklist, visited, acc, local_keys, exports) do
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
              {name, arity} = key

              {:halt,
               {:error, "#{format_module(mod)}:#{name}/#{arity}: undefined local function"}}

            entry ->
              case validate_function(mod, entry, :helper, local_keys, exports) do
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
          validate_helpers(mod, next_work, vis, map, local_keys, exports)

        {:error, _} = err ->
          err
      end
    end
  end

  # -- Function & clause extraction -------------------------------------------

  defp validate_function(_mod, %{fdef: nil} = entry, role, _local_keys, _exports) do
    params =
      case role do
        :handle_call -> [:_arg0, :_arg2]
        _ -> for i <- 0..(entry.arity - 1)//1, do: :"arg#{i}"
      end

    {:ok,
     %{
       name: entry.name,
       arity: entry.arity,
       file: entry.file,
       line: entry.line,
       col: entry.col,
       params: params,
       uses_from?: false,
       clauses: []
     }, MapSet.new()}
  end

  defp validate_function(mod, entry, role, local_keys, exports) do
    fdef = entry.fdef

    if :cerl.type(fdef) != :fun do
      {:error,
       refusal(
         entry.file,
         entry.line,
         mod,
         entry.name,
         entry.arity,
         "expected Core Erlang fun definition"
       )}
    else
      fun_vars = :cerl.fun_vars(fdef)
      fun_var_names = Enum.map(fun_vars, &:cerl.var_name/1)
      raw_clauses = extract_fun_clauses(entry.name, entry.arity, fun_vars, fdef, entry.loc)

      ctx = %{
        mod: mod,
        fn_name: entry.name,
        arity: entry.arity,
        loc: entry.loc,
        local_keys: local_keys,
        exports: exports,
        fun_env: %{}
      }

      prev_used = Process.get(:muro_beam_used_funs)
      Process.put(:muro_beam_used_funs, MapSet.new())

      try do
        raw_clauses
        |> Enum.with_index(1)
        |> Enum.reduce_while({:ok, {[], MapSet.new()}}, fn {raw_clause, idx},
                                                           {:ok, {acc, calls}} ->
          case validate_fun_clause(raw_clause, idx, role, fun_var_names, ctx) do
            {:ok, c_v, c_calls} ->
              {:cont, {:ok, {acc ++ [c_v], MapSet.union(calls, c_calls)}}}

            {:error, _} = err ->
              {:halt, err}
          end
        end)
        |> case do
          {:ok, {clauses_v, calls}} ->
            uses_from? = role == :handle_call and Enum.any?(clauses_v, & &1.uses_from?)

            kept_params =
              case role do
                :handle_call when not uses_from? ->
                  [p0, _p1, p2] = fun_var_names
                  [p0, p2]

                _ ->
                  fun_var_names
              end

            final_clauses =
              if role == :handle_call and not uses_from? do
                Enum.map(clauses_v, fn c ->
                  [req_pat, _from_pat, state_pat] = c.patterns
                  c |> Map.put(:patterns, [req_pat, state_pat]) |> Map.delete(:uses_from?)
                end)
              else
                Enum.map(clauses_v, &Map.delete(&1, :uses_from?))
              end

            {:ok,
             %{
               name: entry.name,
               arity: entry.arity,
               file: entry.file,
               line: entry.line,
               col: entry.col,
               params: kept_params,
               uses_from?: uses_from?,
               clauses: final_clauses
             }, calls}

          {:error, _} = err ->
            err
        end
      after
        if is_nil(prev_used),
          do: Process.delete(:muro_beam_used_funs),
          else: Process.put(:muro_beam_used_funs, prev_used)
      end
    end
  end

  defp extract_fun_clauses(name, arity, fun_vars, fdef, fn_loc) do
    fun_var_names = Enum.map(fun_vars, &:cerl.var_name/1)
    body = :cerl.fun_body(fdef)

    case match_dispatch_case(name, arity, fun_var_names, body) do
      {:ok, case_node} ->
        case_ann = :cerl.get_ann(case_node)

        case_node
        |> :cerl.case_clauses()
        |> strip_trailing_function_clause_fail(case_ann)
        |> Enum.map(fn c ->
          cloc = loc_from_ann(:cerl.get_ann(c), fn_loc)

          %{
            loc: cloc,
            pats: :cerl.clause_pats(c),
            guard: :cerl.clause_guard(c),
            body: :cerl.clause_body(c)
          }
        end)

      :none ->
        [
          %{
            loc: fn_loc,
            pats: fun_vars,
            guard: :cerl.c_atom(true),
            body: body
          }
        ]
    end
  end

  # Recognize a function clause dispatch `case` over the formal parameters,
  # tolerating:
  # - `{:function, {name, arity}}` placed on `case`, or omitted when the case
  #   ends in a compiler-generated `function_clause` `match_fail` (or is a
  #   multi-value `case <p0, ..., pn>` over the formal parameters)
  # - intermediate pure variable-renaming `let` bindings around the `case` when
  #   none of those alias variables are referenced inside the clauses (so no
  #   binding is ever discarded while still in use)
  defp match_dispatch_case(name, arity, fun_var_names, body) do
    {inner, alias_map, alias_vars} = unwrap_param_alias_lets(body, %{}, MapSet.new())

    if :cerl.type(inner) == :case and
         case_arg_matches_vars?(:cerl.case_arg(inner), fun_var_names, alias_map) and
         not aliases_used_in_clauses?(:cerl.case_clauses(inner), alias_vars) do
      case_ann = :cerl.get_ann(inner)
      clauses = :cerl.case_clauses(inner)

      has_fc_tail? =
        clauses != [] and function_clause_match_fail?(List.last(clauses), case_ann)

      multi_arg_dispatch? =
        length(fun_var_names) >= 2 and :cerl.type(:cerl.case_arg(inner)) == :values

      if has_function_ann?(case_ann, {name, arity}) or has_fc_tail? or multi_arg_dispatch? do
        {:ok, inner}
      else
        :none
      end
    else
      :none
    end
  end

  defp unwrap_param_alias_lets(node, alias_map, alias_vars) do
    case :cerl.type(node) do
      :let ->
        vars = :cerl.let_vars(node)
        arg = unwrap_single_values(:cerl.let_arg(node))

        if length(vars) == 1 and :cerl.type(arg) == :var and not :cerl.is_c_fname(arg) do
          v = :cerl.var_name(hd(vars))
          src = :cerl.var_name(arg)
          resolved = Map.get(alias_map, src, src)

          unwrap_param_alias_lets(
            :cerl.let_body(node),
            Map.put(alias_map, v, resolved),
            MapSet.put(alias_vars, v)
          )
        else
          {node, alias_map, alias_vars}
        end

      _ ->
        {node, alias_map, alias_vars}
    end
  end

  defp aliases_used_in_clauses?(clauses, alias_vars) do
    if MapSet.size(alias_vars) == 0 do
      false
    else
      dummy_loc = %{file: "", raw_file: "", line: 0, col: nil}

      Enum.any?(clauses, fn c ->
        bound = collect_cerl_pat_vars(:cerl.clause_pats(c))
        live = MapSet.difference(alias_vars, bound)

        find_free_var_use(:cerl.clause_guard(c), live, dummy_loc) != nil or
          find_free_var_use(:cerl.clause_body(c), live, dummy_loc) != nil
      end)
    end
  end

  defp has_function_ann?(ann, key) do
    Enum.any?(ann, fn
      {:function, ^key} -> true
      _ -> false
    end)
  end

  defp case_arg_matches_vars?(arg, var_names, alias_map) do
    case :cerl.type(arg) do
      :values ->
        es = :cerl.values_es(arg)

        length(es) == length(var_names) and
          Enum.zip(es, var_names)
          |> Enum.all?(fn {e, expected} ->
            e1 = unwrap_single_values(e)

            :cerl.type(e1) == :var and not :cerl.is_c_fname(e1) and
              Map.get(alias_map, :cerl.var_name(e1), :cerl.var_name(e1)) == expected
          end)

      :var ->
        length(var_names) == 1 and not :cerl.is_c_fname(arg) and
          Map.get(alias_map, :cerl.var_name(arg), :cerl.var_name(arg)) == hd(var_names)

      _ ->
        false
    end
  end

  defp strip_trailing_function_clause_fail([], _case_ann), do: []

  defp strip_trailing_function_clause_fail(clauses, case_ann) do
    {init, [last]} = Enum.split(clauses, length(clauses) - 1)

    if function_clause_match_fail?(last, case_ann) do
      init
    else
      clauses
    end
  end

  defp function_clause_match_fail?(clause, case_ann) do
    clause_compiler_generated?(clause, case_ann) and
      always_true_guard?(:cerl.clause_guard(clause)) and
      Enum.all?(:cerl.clause_pats(clause), &(:cerl.type(&1) == :var and not :cerl.is_c_fname(&1))) and
      match_fail_tag(:cerl.clause_body(clause)) == {:ok, "function_clause"}
  end

  defp validate_fun_clause(raw, idx, role, fun_var_names, ctx) do
    c_ctx = %{ctx | loc: raw.loc}

    with {:ok, pats1, guard1, body1, uses_from?} <-
           check_and_rewrite_from_arg(
             role,
             fun_var_names,
             raw.pats,
             raw.guard,
             raw.body,
             c_ctx
           ),
         {:ok, pats_v} <- validate_patterns(pats1, c_ctx),
         {:ok, guard_v} <- validate_guard(guard1, c_ctx),
         {:ok, body_v, calls} <- validate_expr(body1, c_ctx, 1) do
      {:ok,
       %{
         index: idx,
         file: raw.loc.file,
         line: raw.loc.line,
         col: raw.loc.col,
         patterns: pats_v,
         guard: guard_v,
         body: body_v,
         uses_from?: uses_from?
       }, calls}
    end
  end

  # The From argument of handle_call/3 has OTP shape `{CallerPid, Tag}`.
  # We model only the caller PID (`CallerPid`), obtained via:
  #   - unused variable (`_From`)
  #   - head destructuring `{PidPat, _UnusedTag}` (optionally aliased)
  #   - body destructuring `{PidPat, _UnusedTag} = From` or `case From of ... end`
  #   - `element(1, From)` / `elem(from, 0)`
  # Any use of the reply tag, `gen_server:reply(From, ...)`, returning or storing
  # `From` directly, inspecting `From` in a guard (other than `element(1, From)`),
  # or non-2-tuple destructuring of `From` is refused.
  defp check_and_rewrite_from_arg(
         :handle_call,
         [_p0, fun_from_var, _p2],
         [req_pat, from_pat, state_pat],
         guard,
         body,
         ctx
       ) do
    caller_pid_var = :"$muro_from_pid"

    case classify_from_pat(from_pat) do
      {:var, from_var} ->
        other_pat_vars = collect_cerl_pat_vars([req_pat, state_pat])

        if MapSet.member?(other_pat_vars, from_var) do
          floc = loc_from_ann(:cerl.get_ann(from_pat), ctx.loc)

          {:error,
           refusal(
             ctx,
             floc,
             "use of From argument (#{format_var_name(from_var)}) in handle_call/3 is not supported"
           )}
        else
          from_vars =
            if fun_from_var != from_var and not MapSet.member?(other_pat_vars, fun_from_var) do
              MapSet.new([from_var, fun_from_var])
            else
              MapSet.new([from_var])
            end

          display =
            if is_atom(from_var),
              do: format_var_name(from_var),
              else: format_var_name(fun_from_var)

          with {:ok, guard1, g_used?} <-
                 rewrite_from_uses(guard, from_vars, caller_pid_var, display, ctx, :guard),
               {:ok, body1, b_used?} <-
                 rewrite_from_uses(body, from_vars, caller_pid_var, display, ctx, :body) do
            used? = g_used? or b_used?

            new_from_pat =
              if used? do
                :cerl.ann_c_var(:cerl.get_ann(from_pat), caller_pid_var)
              else
                from_pat
              end

            {:ok, [req_pat, new_from_pat, state_pat], guard1, body1, used?}
          end
        end

      {:pair, alias_var_opt, pid_pat, tag_pat} ->
        if :cerl.type(tag_pat) != :var or :cerl.is_c_fname(tag_pat) do
          floc = loc_from_ann(:cerl.get_ann(tag_pat), ctx.loc)

          {:error,
           refusal(ctx, floc, "destructuring From argument in handle_call/3 is not supported")}
        else
          tag_var = :cerl.var_name(tag_pat)
          other_pat_vars = collect_cerl_pat_vars([req_pat, pid_pat, state_pat])

          cond do
            MapSet.member?(other_pat_vars, tag_var) ->
              floc = loc_from_ann(:cerl.get_ann(tag_pat), ctx.loc)

              {:error,
               refusal(
                 ctx,
                 floc,
                 "use of From argument (#{format_var_name(tag_var)}) in handle_call/3 is not supported"
               )}

            (use =
               find_free_var_use(guard, MapSet.new([tag_var]), ctx.loc) ||
                 find_free_var_use(body, MapSet.new([tag_var]), ctx.loc)) != nil ->
              {:found, _, use_loc} = use

              {:error,
               refusal(
                 ctx,
                 use_loc,
                 "use of From argument (#{format_var_name(tag_var)}) in handle_call/3 is not supported"
               )}

            true ->
              alias_vars =
                case alias_var_opt do
                  nil -> MapSet.new()
                  av -> MapSet.new([av])
                end

              from_vars =
                alias_vars
                |> then(fn set ->
                  if MapSet.member?(other_pat_vars, fun_from_var),
                    do: set,
                    else: MapSet.put(set, fun_from_var)
                end)
                |> MapSet.difference(other_pat_vars)

              display =
                case alias_var_opt do
                  av when is_atom(av) and not is_nil(av) -> format_var_name(av)
                  _ -> format_var_name(fun_from_var)
                end

              with {:ok, guard1, g_used?} <-
                     rewrite_from_uses(guard, from_vars, caller_pid_var, display, ctx, :guard),
                   {:ok, body1, b_used?} <-
                     rewrite_from_uses(body, from_vars, caller_pid_var, display, ctx, :body) do
                new_from_pat =
                  if g_used? or b_used? do
                    :cerl.ann_c_alias(
                      :cerl.get_ann(from_pat),
                      :cerl.ann_c_var(:cerl.get_ann(from_pat), caller_pid_var),
                      pid_pat
                    )
                  else
                    pid_pat
                  end

                {:ok, [req_pat, new_from_pat, state_pat], guard1, body1, true}
              end
          end
        end

      :invalid ->
        floc = loc_from_ann(:cerl.get_ann(from_pat), ctx.loc)

        {:error,
         refusal(ctx, floc, "destructuring From argument in handle_call/3 is not supported")}
    end
  end

  defp check_and_rewrite_from_arg(_role, _fun_vars, pats, guard, body, _ctx) do
    {:ok, pats, guard, body, false}
  end

  defp classify_from_pat(pat) do
    case :cerl.type(pat) do
      :var ->
        if :cerl.is_c_fname(pat), do: :invalid, else: {:var, :cerl.var_name(pat)}

      :tuple ->
        case :cerl.tuple_es(pat) do
          [pid_pat, tag_pat] -> {:pair, nil, pid_pat, tag_pat}
          _ -> :invalid
        end

      :alias ->
        v = :cerl.alias_var(pat)
        inner = :cerl.alias_pat(pat)

        if :cerl.type(v) == :var and not :cerl.is_c_fname(v) and :cerl.type(inner) == :tuple do
          case :cerl.tuple_es(inner) do
            [pid_pat, tag_pat] -> {:pair, :cerl.var_name(v), pid_pat, tag_pat}
            _ -> :invalid
          end
        else
          :invalid
        end

      _ ->
        :invalid
    end
  end

  defp rewrite_from_uses(node, from_vars, caller_pid_var, display, ctx, mode) do
    if MapSet.size(from_vars) == 0 do
      {:ok, node, false}
    else
      loc = loc_from_ann(:cerl.get_ann(node), ctx.loc)
      ctx = %{ctx | loc: loc}

      case :cerl.type(node) do
        :var ->
          if not :cerl.is_c_fname(node) and MapSet.member?(from_vars, :cerl.var_name(node)) do
            vname = :cerl.var_name(node)
            shown = if is_atom(vname), do: format_var_name(vname), else: display

            {:error,
             refusal(
               ctx,
               loc,
               "use of From argument (#{shown}) in handle_call/3 is not supported"
             )}
          else
            {:ok, node, false}
          end

        :literal ->
          {:ok, node, false}

        :call ->
          if from_element1_call?(node, from_vars) do
            {:ok, :cerl.ann_c_var(:cerl.get_ann(node), caller_pid_var), true}
          else
            with {:ok, mod1, u1} <-
                   rewrite_from_uses(
                     :cerl.call_module(node),
                     from_vars,
                     caller_pid_var,
                     display,
                     ctx,
                     mode
                   ),
                 {:ok, name1, u2} <-
                   rewrite_from_uses(
                     :cerl.call_name(node),
                     from_vars,
                     caller_pid_var,
                     display,
                     ctx,
                     mode
                   ),
                 {:ok, args1, u3} <-
                   rewrite_from_list(
                     :cerl.call_args(node),
                     from_vars,
                     caller_pid_var,
                     display,
                     ctx,
                     mode
                   ) do
              {:ok, :cerl.update_c_call(node, mod1, name1, args1), u1 or u2 or u3}
            end
          end

        :case ->
          arg = :cerl.case_arg(node)

          if mode == :body and :cerl.type(arg) == :var and not :cerl.is_c_fname(arg) and
               MapSet.member?(from_vars, :cerl.var_name(arg)) do
            rewrite_from_case(node, arg, from_vars, caller_pid_var, display, ctx)
          else
            with {:ok, arg1, u1} <-
                   rewrite_from_uses(arg, from_vars, caller_pid_var, display, ctx, mode),
                 {:ok, clauses1, u2} <-
                   rewrite_normal_case_clauses(
                     :cerl.case_clauses(node),
                     from_vars,
                     caller_pid_var,
                     display,
                     ctx,
                     mode
                   ) do
              {:ok, :cerl.update_c_case(node, arg1, clauses1), u1 or u2}
            end
          end

        :let ->
          vars = :cerl.let_vars(node)
          arg = :cerl.let_arg(node)
          body = :cerl.let_body(node)

          if length(vars) == 1 and :cerl.type(arg) == :var and not :cerl.is_c_fname(arg) and
               MapSet.member?(from_vars, :cerl.var_name(arg)) do
            alias_var = :cerl.var_name(hd(vars))
            inner_from = MapSet.put(from_vars, alias_var)

            with {:ok, body1, u} <-
                   rewrite_from_uses(body, inner_from, caller_pid_var, display, ctx, mode) do
              {:ok, body1, u}
            end
          else
            bound = MapSet.new(Enum.map(vars, &:cerl.var_name/1))

            with {:ok, arg1, u1} <-
                   rewrite_from_uses(arg, from_vars, caller_pid_var, display, ctx, mode),
                 {:ok, body1, u2} <-
                   rewrite_from_uses(
                     body,
                     MapSet.difference(from_vars, bound),
                     caller_pid_var,
                     display,
                     ctx,
                     mode
                   ) do
              {:ok, :cerl.update_c_let(node, vars, arg1, body1), u1 or u2}
            end
          end

        :seq ->
          with {:ok, a1, u1} <-
                 rewrite_from_uses(
                   :cerl.seq_arg(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ),
               {:ok, b1, u2} <-
                 rewrite_from_uses(
                   :cerl.seq_body(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_seq(node, a1, b1), u1 or u2}
          end

        :tuple ->
          with {:ok, es1, u} <-
                 rewrite_from_list(
                   :cerl.tuple_es(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_tuple(node, es1), u}
          end

        :cons ->
          with {:ok, h1, u1} <-
                 rewrite_from_uses(
                   :cerl.cons_hd(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ),
               {:ok, t1, u2} <-
                 rewrite_from_uses(
                   :cerl.cons_tl(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_cons(node, h1, t1), u1 or u2}
          end

        :values ->
          with {:ok, es1, u} <-
                 rewrite_from_list(
                   :cerl.values_es(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_values(node, es1), u}
          end

        :map ->
          with {:ok, arg1, u1} <-
                 rewrite_from_uses(
                   :cerl.map_arg(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ),
               {:ok, es1, u2} <-
                 rewrite_from_list(
                   :cerl.map_es(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_map(node, arg1, es1), u1 or u2}
          end

        :map_pair ->
          with {:ok, k1, u1} <-
                 rewrite_from_uses(
                   :cerl.map_pair_key(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ),
               {:ok, v1, u2} <-
                 rewrite_from_uses(
                   :cerl.map_pair_val(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_map_pair(node, :cerl.map_pair_op(node), k1, v1), u1 or u2}
          end

        :apply ->
          with {:ok, op1, u1} <-
                 rewrite_from_uses(
                   :cerl.apply_op(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ),
               {:ok, args1, u2} <-
                 rewrite_from_list(
                   :cerl.apply_args(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_apply(node, op1, args1), u1 or u2}
          end

        :primop ->
          with {:ok, args1, u} <-
                 rewrite_from_list(
                   :cerl.primop_args(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_primop(node, :cerl.primop_name(node), args1), u}
          end

        :try ->
          tvars = MapSet.new(Enum.map(:cerl.try_vars(node), &:cerl.var_name/1))
          evars = MapSet.new(Enum.map(:cerl.try_evars(node), &:cerl.var_name/1))

          with {:ok, arg1, u1} <-
                 rewrite_from_uses(
                   :cerl.try_arg(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ),
               {:ok, body1, u2} <-
                 rewrite_from_uses(
                   :cerl.try_body(node),
                   MapSet.difference(from_vars, tvars),
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ),
               {:ok, handler1, u3} <-
                 rewrite_from_uses(
                   :cerl.try_handler(node),
                   MapSet.difference(from_vars, evars),
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok,
             :cerl.update_c_try(
               node,
               arg1,
               :cerl.try_vars(node),
               body1,
               :cerl.try_evars(node),
               handler1
             ), u1 or u2 or u3}
          end

        :fun ->
          bound = MapSet.new(Enum.map(:cerl.fun_vars(node), &:cerl.var_name/1))

          with {:ok, body1, u} <-
                 rewrite_from_uses(
                   :cerl.fun_body(node),
                   MapSet.difference(from_vars, bound),
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_fun(node, :cerl.fun_vars(node), body1), u}
          end

        :letrec ->
          with {:ok, defs1, u1} <-
                 Enum.reduce_while(:cerl.letrec_defs(node), {:ok, [], false}, fn {fnm, fdef},
                                                                                 {:ok, acc, u} ->
                   case rewrite_from_uses(fdef, from_vars, caller_pid_var, display, ctx, mode) do
                     {:ok, fdef1, uf} -> {:cont, {:ok, acc ++ [{fnm, fdef1}], u or uf}}
                     err -> {:halt, err}
                   end
                 end),
               {:ok, body1, u2} <-
                 rewrite_from_uses(
                   :cerl.letrec_body(node),
                   from_vars,
                   caller_pid_var,
                   display,
                   ctx,
                   mode
                 ) do
            {:ok, :cerl.update_c_letrec(node, defs1, body1), u1 or u2}
          end

        _other ->
          case find_free_var_use(node, from_vars, loc) do
            nil ->
              {:ok, node, false}

            {:found, found_var, use_loc} ->
              shown = if is_atom(found_var), do: format_var_name(found_var), else: display

              {:error,
               refusal(
                 ctx,
                 use_loc,
                 "use of From argument (#{shown}) in handle_call/3 is not supported"
               )}
          end
      end
    end
  end

  defp rewrite_from_list(nodes, from_vars, caller_pid_var, display, ctx, mode) do
    Enum.reduce_while(nodes, {:ok, [], false}, fn n, {:ok, acc, used?} ->
      case rewrite_from_uses(n, from_vars, caller_pid_var, display, ctx, mode) do
        {:ok, n1, u} -> {:cont, {:ok, acc ++ [n1], used? or u}}
        err -> {:halt, err}
      end
    end)
  end

  defp rewrite_normal_case_clauses(clauses, from_vars, caller_pid_var, display, ctx, mode) do
    Enum.reduce_while(clauses, {:ok, [], false}, fn c, {:ok, acc, used?} ->
      cloc = loc_from_ann(:cerl.get_ann(c), ctx.loc)
      c_ctx = %{ctx | loc: cloc}
      bound = collect_cerl_pat_vars(:cerl.clause_pats(c))
      inner = MapSet.difference(from_vars, bound)

      with {:ok, g1, ug} <-
             rewrite_from_uses(
               :cerl.clause_guard(c),
               inner,
               caller_pid_var,
               display,
               c_ctx,
               :guard
             ),
           {:ok, b1, ub} <-
             rewrite_from_uses(:cerl.clause_body(c), inner, caller_pid_var, display, c_ctx, mode) do
        {:cont,
         {:ok, acc ++ [:cerl.update_c_clause(c, :cerl.clause_pats(c), g1, b1)], used? or ug or ub}}
      else
        err -> {:halt, err}
      end
    end)
  end

  defp rewrite_from_case(node, arg, from_vars, caller_pid_var, display, ctx) do
    clauses = :cerl.case_clauses(node)

    Enum.reduce_while(clauses, {:ok, []}, fn c, {:ok, acc} ->
      cloc = loc_from_ann(:cerl.get_ann(c), ctx.loc)
      c_ctx = %{ctx | loc: cloc}
      pats = :cerl.clause_pats(c)
      guard = :cerl.clause_guard(c)
      body = :cerl.clause_body(c)

      cond do
        clause_compiler_generated?(c, :cerl.get_ann(node)) and always_true_guard?(guard) and
            match?({:ok, _}, match_fail_tag(body)) ->
          {:cont, {:ok, acc ++ [c]}}

        length(pats) == 1 ->
          [p] = pats

          case classify_from_pat(p) do
            {:pair, alias_var_opt, pid_pat, tag_pat} ->
              if :cerl.type(tag_pat) != :var or :cerl.is_c_fname(tag_pat) do
                floc = loc_from_ann(:cerl.get_ann(tag_pat), cloc)

                {:halt,
                 {:error,
                  refusal(
                    c_ctx,
                    floc,
                    "destructuring From argument in handle_call/3 is not supported"
                  )}}
              else
                tag_var = :cerl.var_name(tag_pat)
                pid_vars = collect_cerl_pat_vars([pid_pat])

                cond do
                  MapSet.member?(pid_vars, tag_var) ->
                    floc = loc_from_ann(:cerl.get_ann(tag_pat), cloc)

                    {:halt,
                     {:error,
                      refusal(
                        c_ctx,
                        floc,
                        "use of From argument (#{format_var_name(tag_var)}) in handle_call/3 is not supported"
                      )}}

                  (use =
                     find_free_var_use(guard, MapSet.new([tag_var]), cloc) ||
                       find_free_var_use(body, MapSet.new([tag_var]), cloc)) != nil ->
                    {:found, _, use_loc} = use

                    {:halt,
                     {:error,
                      refusal(
                        c_ctx,
                        use_loc,
                        "use of From argument (#{format_var_name(tag_var)}) in handle_call/3 is not supported"
                      )}}

                  true ->
                    inner_from =
                      from_vars
                      |> then(fn set ->
                        if alias_var_opt, do: MapSet.put(set, alias_var_opt), else: set
                      end)
                      |> MapSet.difference(pid_vars)

                    with {:ok, g1, _} <-
                           rewrite_from_uses(
                             guard,
                             inner_from,
                             caller_pid_var,
                             display,
                             c_ctx,
                             :guard
                           ),
                         {:ok, b1, _} <-
                           rewrite_from_uses(
                             body,
                             inner_from,
                             caller_pid_var,
                             display,
                             c_ctx,
                             :body
                           ) do
                      {:cont, {:ok, acc ++ [:cerl.update_c_clause(c, [pid_pat], g1, b1)]}}
                    else
                      err -> {:halt, err}
                    end
                end
              end

            {:var, vname} ->
              inner_from = MapSet.put(from_vars, vname)
              v_disp = if is_atom(vname), do: format_var_name(vname), else: display

              with {:ok, g1, _} <-
                     rewrite_from_uses(guard, inner_from, caller_pid_var, v_disp, c_ctx, :guard),
                   {:ok, b1, _} <-
                     rewrite_from_uses(body, inner_from, caller_pid_var, v_disp, c_ctx, :body) do
                {:cont, {:ok, acc ++ [:cerl.update_c_clause(c, [p], g1, b1)]}}
              else
                err -> {:halt, err}
              end

            :invalid ->
              floc = loc_from_ann(:cerl.get_ann(p), cloc)

              {:halt,
               {:error,
                refusal(
                  c_ctx,
                  floc,
                  "destructuring From argument in handle_call/3 is not supported"
                )}}
          end

        true ->
          {:halt,
           {:error,
            refusal(c_ctx, cloc, "destructuring From argument in handle_call/3 is not supported")}}
      end
    end)
    |> case do
      {:ok, new_clauses} ->
        new_arg = :cerl.ann_c_var(:cerl.get_ann(arg), caller_pid_var)
        {:ok, :cerl.update_c_case(node, new_arg, new_clauses), true}

      {:error, _} = err ->
        err
    end
  end

  defp from_element1_call?(node, from_vars) do
    case remote_call_parts(node) do
      {:ok, :erlang, :element, [idx_node, target_node]} ->
        :cerl.is_literal(idx_node) and :cerl.concrete(idx_node) === 1 and
          :cerl.type(target_node) == :var and not :cerl.is_c_fname(target_node) and
          MapSet.member?(from_vars, :cerl.var_name(target_node))

      _ ->
        false
    end
  end

  defp find_free_var_use(node, forbidden, loc) do
    if MapSet.size(forbidden) == 0 do
      nil
    else
      loc = loc_from_ann(:cerl.get_ann(node), loc)

      case :cerl.type(node) do
        :var ->
          if not :cerl.is_c_fname(node) and MapSet.member?(forbidden, :cerl.var_name(node)) do
            {:found, :cerl.var_name(node), loc}
          else
            nil
          end

        :literal ->
          nil

        :let ->
          bound = MapSet.new(Enum.map(:cerl.let_vars(node), &:cerl.var_name/1))

          find_free_var_use(:cerl.let_arg(node), forbidden, loc) ||
            find_free_var_use(:cerl.let_body(node), MapSet.difference(forbidden, bound), loc)

        :case ->
          find_free_var_use(:cerl.case_arg(node), forbidden, loc) ||
            Enum.find_value(:cerl.case_clauses(node), fn c ->
              cloc = loc_from_ann(:cerl.get_ann(c), loc)
              bound = collect_cerl_pat_vars(:cerl.clause_pats(c))
              inner = MapSet.difference(forbidden, bound)

              find_free_var_use(:cerl.clause_guard(c), inner, cloc) ||
                find_free_var_use(:cerl.clause_body(c), inner, cloc)
            end)

        :try ->
          tvars = MapSet.new(Enum.map(:cerl.try_vars(node), &:cerl.var_name/1))
          evars = MapSet.new(Enum.map(:cerl.try_evars(node), &:cerl.var_name/1))

          find_free_var_use(:cerl.try_arg(node), forbidden, loc) ||
            find_free_var_use(:cerl.try_body(node), MapSet.difference(forbidden, tvars), loc) ||
            find_free_var_use(:cerl.try_handler(node), MapSet.difference(forbidden, evars), loc)

        :fun ->
          bound = MapSet.new(Enum.map(:cerl.fun_vars(node), &:cerl.var_name/1))
          find_free_var_use(:cerl.fun_body(node), MapSet.difference(forbidden, bound), loc)

        :letrec ->
          Enum.find_value(:cerl.letrec_defs(node), fn {_fn, fd} ->
            find_free_var_use(fd, forbidden, loc)
          end) || find_free_var_use(:cerl.letrec_body(node), forbidden, loc)

        _other ->
          Enum.find_value(:cerl.subtrees(node), fn group ->
            Enum.find_value(group, &find_free_var_use(&1, forbidden, loc))
          end)
      end
    end
  end

  defp collect_cerl_pat_vars(pats) when is_list(pats) do
    Enum.reduce(pats, MapSet.new(), &MapSet.union(&2, collect_cerl_pat_vars(&1)))
  end

  defp collect_cerl_pat_vars(pat) do
    case :cerl.type(pat) do
      :var ->
        if :cerl.is_c_fname(pat), do: MapSet.new(), else: MapSet.new([:cerl.var_name(pat)])

      :alias ->
        MapSet.union(
          collect_cerl_pat_vars(:cerl.alias_var(pat)),
          collect_cerl_pat_vars(:cerl.alias_pat(pat))
        )

      :cons ->
        MapSet.union(
          collect_cerl_pat_vars(:cerl.cons_hd(pat)),
          collect_cerl_pat_vars(:cerl.cons_tl(pat))
        )

      :tuple ->
        collect_cerl_pat_vars(:cerl.tuple_es(pat))

      :map ->
        Enum.reduce(:cerl.map_es(pat), MapSet.new(), fn pair, acc ->
          MapSet.union(acc, collect_cerl_pat_vars(:cerl.map_pair_val(pair)))
        end)

      _ ->
        MapSet.new()
    end
  end

  # -- Return shape validation ------------------------------------------------

  defp validate_callback_return(_mod, %{clauses: []}, _role, _helpers), do: :ok

  defp validate_callback_return(mod, fn_v, role, helpers) do
    ctx = %{
      mod: mod,
      fn_name: fn_v.name,
      arity: fn_v.arity,
      loc: %{file: fn_v.file, raw_file: fn_v.file, line: fn_v.line, col: fn_v.col}
    }

    Enum.reduce_while(fn_v.clauses, :ok, fn clause, :ok ->
      case check_tail_expr(clause.body, role, ctx, helpers, MapSet.new(), %{}) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp check_tail_expr({:let, _loc, [v], rhs, body}, role, ctx, helpers, seen, let_env) do
    check_tail_expr(body, role, ctx, helpers, seen, Map.put(let_env, v, rhs))
  end

  defp check_tail_expr({:let, _loc, vars, _rhs, body}, role, ctx, helpers, seen, let_env) do
    check_tail_expr(body, role, ctx, helpers, seen, Map.drop(let_env, vars))
  end

  defp check_tail_expr(
         {:seq, _loc, {:effect, _, :exit1, [_]}, _e2},
         _role,
         _ctx,
         _helpers,
         _seen,
         _let_env
       ),
       do: :ok

  defp check_tail_expr({:seq, _loc, _e1, e2}, role, ctx, helpers, seen, let_env) do
    check_tail_expr(e2, role, ctx, helpers, seen, let_env)
  end

  defp check_tail_expr({:case, _loc, _scruts, clauses}, role, ctx, helpers, seen, let_env) do
    Enum.reduce_while(clauses, :ok, fn clause, :ok ->
      case clause.body do
        {:runtime_err, _, _} ->
          {:cont, :ok}

        body ->
          bound = ir_pat_vars(clause.patterns)

          case check_tail_expr(body, role, ctx, helpers, seen, Map.drop(let_env, bound)) do
            :ok -> {:cont, :ok}
            err -> {:halt, err}
          end
      end
    end)
  end

  defp check_tail_expr({:local_call, loc, name, args}, role, ctx, helpers, seen, _let_env) do
    key = {name, length(args)}

    if MapSet.member?(seen, key) do
      :ok
    else
      case Map.get(helpers, key) do
        nil ->
          {:error, bad_return_error(ctx, loc, role, "call #{name}/#{length(args)}")}

        helper ->
          h_ctx = %{
            mod: ctx.mod,
            fn_name: helper.name,
            arity: helper.arity,
            loc: %{file: helper.file, raw_file: helper.file, line: helper.line, col: helper.col}
          }

          seen1 = MapSet.put(seen, key)

          Enum.reduce_while(helper.clauses, :ok, fn clause, :ok ->
            case check_tail_expr(clause.body, role, h_ctx, helpers, seen1, %{}) do
              :ok -> {:cont, :ok}
              err -> {:halt, err}
            end
          end)
      end
    end
  end

  defp check_tail_expr(
         {:effect, _loc, :exit1, [_reason]},
         _role,
         _ctx,
         _helpers,
         _seen,
         _let_env
       ),
       do: :ok

  defp check_tail_expr(
         {:tuple, _loc, [{:atom, _, :ok}, _state]},
         :init,
         _ctx,
         _helpers,
         _seen,
         _let_env
       ),
       do: :ok

  defp check_tail_expr(
         {:tuple, _loc, [{:atom, _, :reply}, _rep, _state]},
         :handle_call,
         _ctx,
         _helpers,
         _seen,
         _let_env
       ),
       do: :ok

  defp check_tail_expr(
         {:tuple, _loc, [{:atom, _, :reply}, _rep, _state, _timeout]},
         :handle_call,
         _ctx,
         _helpers,
         _seen,
         _let_env
       ),
       do: :ok

  defp check_tail_expr(
         {:tuple, _loc, [{:atom, _, :stop}, _reason, _reply, _state]},
         :handle_call,
         _ctx,
         _helpers,
         _seen,
         _let_env
       ),
       do: :ok

  defp check_tail_expr(
         {:tuple, _loc, [{:atom, _, :stop}, _reason, _state]},
         role,
         _ctx,
         _helpers,
         _seen,
         _let_env
       )
       when role in [:handle_call, :handle_cast, :handle_info],
       do: :ok

  defp check_tail_expr(
         {:tuple, _loc, [{:atom, _, :noreply}, _state]},
         role,
         _ctx,
         _helpers,
         _seen,
         _let_env
       )
       when role in [:handle_cast, :handle_info],
       do: :ok

  defp check_tail_expr(
         {:tuple, _loc, [{:atom, _, :noreply}, _state, _timeout]},
         role,
         _ctx,
         _helpers,
         _seen,
         _let_env
       )
       when role in [:handle_cast, :handle_info],
       do: :ok

  defp check_tail_expr(
         {:tuple, _loc, [{:atom, _, :ok}, _state]},
         :code_change,
         _ctx,
         _helpers,
         _seen,
         _let_env
       ),
       do: :ok

  defp check_tail_expr({:var, loc, v} = node, role, ctx, helpers, seen, let_env) do
    case Map.fetch(let_env, v) do
      {:ok, rhs} ->
        check_tail_expr(rhs, role, ctx, helpers, seen, Map.delete(let_env, v))

      :error ->
        {:error, bad_return_error(ctx, loc, role, describe_expr(node))}
    end
  end

  defp check_tail_expr(other, role, ctx, _helpers, _seen, _let_env) do
    {:error, bad_return_error(ctx, ir_loc(other, ctx.loc), role, describe_expr(other))}
  end

  defp bad_return_error(ctx, loc, :init, desc) do
    refusal(ctx, loc, "unsupported init/1 return shape #{desc} (expected {ok, State})")
  end

  defp bad_return_error(ctx, loc, :handle_call, desc) do
    refusal(
      ctx,
      loc,
      "unsupported handle_call/3 return shape #{desc} (expected {reply, Reply, State}, {reply, Reply, State, Timeout}, {stop, Reason, Reply, State}, or {stop, Reason, State})"
    )
  end

  defp bad_return_error(ctx, loc, :handle_cast, desc) do
    refusal(
      ctx,
      loc,
      "unsupported handle_cast/2 return shape #{desc} (expected {noreply, State}, {noreply, State, Timeout}, or {stop, Reason, State})"
    )
  end

  defp bad_return_error(ctx, loc, :handle_info, desc) do
    refusal(
      ctx,
      loc,
      "unsupported handle_info/2 return shape #{desc} (expected {noreply, State}, {noreply, State, Timeout}, or {stop, Reason, State})"
    )
  end

  defp bad_return_error(ctx, loc, :code_change, desc) do
    refusal(
      ctx,
      loc,
      "unsupported code_change/3 return shape #{desc} (expected {ok, State})"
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

  defp validate_pattern(pat, ctx) do
    ctx = update_loc(ctx, :cerl.get_ann(pat))

    case :cerl.type(pat) do
      :var ->
        if :cerl.is_c_fname(pat) do
          {:error, refusal(ctx, ctx.loc, "function identifier pattern is not supported")}
        else
          {:ok, {:var, ctx.loc, :cerl.var_name(pat)}}
        end

      :literal ->
        validate_concrete_literal(:cerl.concrete(pat), ctx.loc, ctx, :pattern)

      :cons ->
        with {:ok, h_v} <- validate_pattern(:cerl.cons_hd(pat), ctx),
             {:ok, t_v} <- validate_pattern(:cerl.cons_tl(pat), ctx) do
          {:ok, {:cons, ctx.loc, h_v, t_v}}
        end

      :tuple ->
        with {:ok, es_v} <- validate_patterns(:cerl.tuple_es(pat), ctx) do
          {:ok, {:tuple, ctx.loc, es_v}}
        end

      :map ->
        arg = :cerl.map_arg(pat)

        if not empty_map_node?(arg) do
          {:error, refusal(ctx, ctx.loc, "unsupported map pattern base")}
        else
          validate_map_pattern_pairs(:cerl.map_es(pat), ctx)
          |> case do
            {:ok, fs} -> {:ok, {:map, ctx.loc, fs}}
            err -> err
          end
        end

      :alias ->
        v_node = :cerl.alias_var(pat)
        p_node = :cerl.alias_pat(pat)

        with {:ok, {:var, _, _} = v_ir} <- validate_pattern(v_node, ctx),
             {:ok, p_ir} <- validate_pattern(p_node, ctx) do
          {:ok, {:alias, ctx.loc, v_ir, p_ir}}
        end

      :binary ->
        {:error, refusal(ctx, ctx.loc, "binary pattern is not supported")}

      :bitstr ->
        {:error, refusal(ctx, ctx.loc, "binary pattern is not supported")}

      :record ->
        refuse_native_record_pattern(ctx)

      :record_pair ->
        refuse_native_record_pattern(ctx)

      other ->
        {:error, refusal(ctx, ctx.loc, "unsupported pattern #{other}")}
    end
  end

  defp validate_map_pattern_pairs(pairs, ctx) do
    Enum.reduce_while(pairs, {:ok, []}, fn pair, {:ok, acc} ->
      p_ctx = update_loc(ctx, :cerl.get_ann(pair))

      if :cerl.type(pair) == :map_pair and map_pair_op_tag(pair) == :exact do
        with {:ok, k_v} <- validate_literal_key(:cerl.map_pair_key(pair), p_ctx),
             {:ok, v_v} <- validate_pattern(:cerl.map_pair_val(pair), p_ctx) do
          {:cont, {:ok, acc ++ [{:map_field_exact, p_ctx.loc, k_v, v_v}]}}
        else
          err -> {:halt, err}
        end
      else
        {:halt, {:error, refusal(p_ctx, p_ctx.loc, "unsupported map pattern field")}}
      end
    end)
  end

  defp validate_literal_key(node, ctx) do
    ctx = update_loc(ctx, :cerl.get_ann(node))

    case :cerl.type(node) do
      :literal ->
        validate_concrete_literal(:cerl.concrete(node), ctx.loc, ctx, :key)

      :tuple ->
        Enum.reduce_while(:cerl.tuple_es(node), {:ok, []}, fn e, {:ok, acc} ->
          case validate_literal_key(e, ctx) do
            {:ok, e_v} -> {:cont, {:ok, acc ++ [e_v]}}
            err -> {:halt, err}
          end
        end)
        |> case do
          {:ok, es} -> {:ok, {:tuple, ctx.loc, es}}
          err -> err
        end

      :cons ->
        with {:ok, h_v} <- validate_literal_key(:cerl.cons_hd(node), ctx),
             {:ok, t_v} <- validate_literal_key(:cerl.cons_tl(node), ctx) do
          {:ok, {:cons, ctx.loc, h_v, t_v}}
        end

      :map ->
        if empty_map_node?(:cerl.map_arg(node)) do
          Enum.reduce_while(:cerl.map_es(node), {:ok, []}, fn pair, {:ok, acc} ->
            p_ctx = update_loc(ctx, :cerl.get_ann(pair))

            if :cerl.type(pair) == :map_pair and map_pair_op_tag(pair) == :assoc do
              with {:ok, k_v} <- validate_literal_key(:cerl.map_pair_key(pair), p_ctx),
                   {:ok, v_v} <- validate_literal_key(:cerl.map_pair_val(pair), p_ctx) do
                {:cont, {:ok, acc ++ [{:map_field_assoc, p_ctx.loc, k_v, v_v}]}}
              else
                err -> {:halt, err}
              end
            else
              {:halt,
               {:error,
                refusal(
                  p_ctx,
                  p_ctx.loc,
                  "non-literal map key is not supported (map keys must be literals)"
                )}}
            end
          end)
          |> case do
            {:ok, fs} -> {:ok, {:map, ctx.loc, fs}}
            err -> err
          end
        else
          {:error,
           refusal(
             ctx,
             ctx.loc,
             "non-literal map key #{describe_cerl(node)} is not supported (map keys must be literals)"
           )}
        end

      _other ->
        {:error,
         refusal(
           ctx,
           ctx.loc,
           "non-literal map key #{describe_cerl(node)} is not supported (map keys must be literals)"
         )}
    end
  end

  defp validate_concrete_literal(val, loc, ctx, _kind) when is_integer(val) do
    validate_i64(val, loc, ctx)
  end

  defp validate_concrete_literal(val, loc, _ctx, _kind) when is_atom(val) do
    {:ok, {:atom, loc, val}}
  end

  defp validate_concrete_literal([], loc, _ctx, _kind) do
    {:ok, {nil, loc}}
  end

  defp validate_concrete_literal([h | t], loc, ctx, kind) do
    with {:ok, h_v} <- validate_concrete_literal(h, loc, ctx, kind),
         {:ok, t_v} <- validate_concrete_literal(t, loc, ctx, kind) do
      {:ok, {:cons, loc, h_v, t_v}}
    end
  end

  defp validate_concrete_literal(tup, loc, ctx, kind) when is_tuple(tup) do
    tup
    |> Tuple.to_list()
    |> Enum.reduce_while({:ok, []}, fn elem, {:ok, acc} ->
      case validate_concrete_literal(elem, loc, ctx, kind) do
        {:ok, e_v} -> {:cont, {:ok, acc ++ [e_v]}}
        err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, es} -> {:ok, {:tuple, loc, es}}
      err -> err
    end
  end

  defp validate_concrete_literal(map, loc, ctx, kind) when is_map(map) do
    field_tag = if kind == :pattern, do: :map_field_exact, else: :map_field_assoc

    map
    |> Map.to_list()
    |> Enum.sort_by(fn {k, _v} -> k end)
    |> Enum.reduce_while({:ok, []}, fn {k, v}, {:ok, acc} ->
      with {:ok, k_v} <- validate_concrete_literal(k, loc, ctx, :key),
           {:ok, v_v} <- validate_concrete_literal(v, loc, ctx, kind) do
        {:cont, {:ok, acc ++ [{field_tag, loc, k_v, v_v}]}}
      else
        err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, fs} -> {:ok, {:map, loc, fs}}
      err -> err
    end
  end

  defp validate_concrete_literal(val, loc, ctx, :pattern) when is_float(val) do
    {:error, refusal(ctx, loc, "float literal in pattern is not supported")}
  end

  defp validate_concrete_literal(val, loc, ctx, _kind) when is_float(val) do
    {:error, refusal(ctx, loc, "float literal is not supported")}
  end

  defp validate_concrete_literal(val, loc, ctx, :pattern) when is_bitstring(val) do
    {:error, refusal(ctx, loc, "binary pattern is not supported")}
  end

  defp validate_concrete_literal(val, loc, ctx, _kind) when is_bitstring(val) do
    {:error, refusal(ctx, loc, "binary/bitstring is not supported")}
  end

  defp validate_concrete_literal(val, loc, ctx, _kind) when is_function(val) do
    {:error, refusal(ctx, loc, "anonymous function (fun) is not supported")}
  end

  defp validate_concrete_literal(other, loc, ctx, kind) do
    cond do
      native_record_term?(other) and kind == :pattern ->
        {:error, refusal(ctx, loc, "Erlang native record pattern is not supported")}

      native_record_term?(other) ->
        {:error, refusal(ctx, loc, "Erlang native record is not supported")}

      true ->
        {:error, refusal(ctx, loc, "unsupported literal #{inspect(other)}")}
    end
  end

  defp native_record_term?(val) do
    :erlang.function_exported(:erlang, :is_record, 1) and apply(:erlang, :is_record, [val])
  end

  # -- Guards -----------------------------------------------------------------

  defp validate_guard(node, ctx) do
    ctx = update_loc(ctx, :cerl.get_ann(node))

    case :cerl.type(node) do
      :literal ->
        validate_concrete_literal(:cerl.concrete(node), ctx.loc, ctx, :guard)

      :var ->
        cond do
          :cerl.is_c_fname(node) ->
            {:error, refusal(ctx, ctx.loc, "function identifier in guard is not supported")}

          Map.has_key?(ctx.fun_env, :cerl.var_name(node)) ->
            {:error, refusal(ctx, ctx.loc, "anonymous function (fun) is not supported")}

          true ->
            {:ok, {:var, ctx.loc, :cerl.var_name(node)}}
        end

      :values ->
        case :cerl.values_es(node) do
          [single] ->
            validate_guard(single, ctx)

          es ->
            {:error,
             refusal(ctx, ctx.loc, "unsupported guard value sequence of arity #{length(es)}")}
        end

      :cons ->
        with {:ok, h_v} <- validate_guard(:cerl.cons_hd(node), ctx),
             {:ok, t_v} <- validate_guard(:cerl.cons_tl(node), ctx) do
          {:ok, {:cons, ctx.loc, h_v, t_v}}
        end

      :tuple ->
        with {:ok, es_v} <- validate_guard_list(:cerl.tuple_es(node), ctx) do
          {:ok, {:tuple, ctx.loc, es_v}}
        end

      :map ->
        validate_guard_map(node, ctx)

      :let ->
        vars = :cerl.let_vars(node)

        if length(vars) == 1 do
          v = :cerl.var_name(hd(vars))
          body_ctx = %{ctx | fun_env: drop_and_shadow_fun_env(ctx.fun_env, [v])}

          with {:ok, arg_v} <- validate_guard(:cerl.let_arg(node), ctx),
               {:ok, body_v} <- validate_guard(:cerl.let_body(node), body_ctx) do
            {:ok, {:let, ctx.loc, [v], arg_v, body_v}}
          end
        else
          {:error,
           refusal(
             ctx,
             ctx.loc,
             "multi-value let in guard (arity #{length(vars)}) is not supported"
           )}
        end

      :try ->
        case recognize_guard_try(node) do
          {:ok, :plain, arg_node} ->
            with {:ok, arg_v} <- validate_guard(arg_node, ctx) do
              {:ok, {:try_guard, ctx.loc, arg_v}}
            end

          {:ok, :eq_true, arg_node} ->
            with {:ok, arg_v} <- validate_guard(arg_node, ctx) do
              {:ok,
               {:bif_call, ctx.loc, :erlang, :"=:=",
                [{:try_guard, ctx.loc, arg_v}, {:atom, ctx.loc, true}]}}
            end

          :none ->
            {:error, refusal(ctx, ctx.loc, "try expression is not supported")}
        end

      :case ->
        validate_guard_case(node, ctx)

      :call ->
        validate_guard_call(node, ctx)

      :primop ->
        validate_standalone_primop(node, ctx)

      :record ->
        refuse_native_record(ctx)

      :record_pair ->
        refuse_native_record(ctx)

      other ->
        {:error, refusal(ctx, ctx.loc, "unsupported guard expression #{other}")}
    end
  end

  defp validate_guard_list(nodes, ctx) do
    Enum.reduce_while(nodes, {:ok, []}, fn n, {:ok, acc} ->
      case validate_guard(n, ctx) do
        {:ok, v} -> {:cont, {:ok, acc ++ [v]}}
        err -> {:halt, err}
      end
    end)
  end

  defp validate_guard_map(node, ctx) do
    arg = :cerl.map_arg(node)

    with {:ok, fields_v} <- validate_guard_map_pairs(:cerl.map_es(node), ctx) do
      if empty_map_node?(arg) do
        {:ok, {:map, ctx.loc, fields_v}}
      else
        with {:ok, base_v} <- validate_guard(arg, ctx) do
          {:ok, {:map, ctx.loc, base_v, fields_v}}
        end
      end
    end
  end

  defp validate_guard_map_pairs(pairs, ctx) do
    Enum.reduce_while(pairs, {:ok, []}, fn pair, {:ok, acc} ->
      p_ctx = update_loc(ctx, :cerl.get_ann(pair))

      if :cerl.type(pair) == :map_pair do
        tag = if map_pair_op_tag(pair) == :exact, do: :map_field_exact, else: :map_field_assoc

        with {:ok, k_v} <- validate_literal_key(:cerl.map_pair_key(pair), p_ctx),
             {:ok, v_v} <- validate_guard(:cerl.map_pair_val(pair), p_ctx) do
          {:cont, {:ok, acc ++ [{tag, p_ctx.loc, k_v, v_v}]}}
        else
          err -> {:halt, err}
        end
      else
        {:halt, {:error, refusal(p_ctx, p_ctx.loc, "unsupported map field in guard")}}
      end
    end)
  end

  # Compiler-generated guard error trap:
  #   try Arg of <Try> -> Try catch <T, R> -> 'false'
  # Tolerates intermediate pure `let` bindings, single-element `values`, and
  # `Try =:= 'true'` (or `'true' =:= Try`) in the `of` body, while still
  # refusing any handler other than `'false'` or any body that changes meaning.
  defp recognize_guard_try(node) do
    try_vars = :cerl.try_vars(node)
    try_body = :cerl.try_body(node)
    try_handler = :cerl.try_handler(node)

    with [v] <- try_vars,
         true <- always_false_expr?(try_handler) do
      vname = :cerl.var_name(v)
      {inner_body, env, _} = unwrap_pure_lets(try_body)
      resolved_body = resolve_pure_node(inner_body, env)

      cond do
        var_with_name?(resolved_body, vname) ->
          {:ok, :plain, :cerl.try_arg(node)}

        eq_true_of_var?(resolved_body, vname, env) ->
          {:ok, :eq_true, :cerl.try_arg(node)}

        true ->
          :none
      end
    else
      _ -> :none
    end
  end

  defp eq_true_of_var?(node, vname, env) do
    case remote_call_parts(node) do
      {:ok, :erlang, :"=:=", [a, b]} ->
        a1 = resolve_pure_node(a, env)
        b1 = resolve_pure_node(b, env)

        (var_with_name?(a1, vname) and literal_atom?(b1, true)) or
          (literal_atom?(a1, true) and var_with_name?(b1, vname))

      _ ->
        false
    end
  end

  # Compiler-generated short-circuit boolean case inside a guard (compiled from
  # Elixir `and`/`or`/`&&`/`||`/`!` or Erlang `andalso`/`orelse`):
  #   case Scrut of
  #     (<'true'>  when 'true' -> G1 -| ['compiler_generated'])
  #     (<'false'> when 'true' -> G2 -| ['compiler_generated'])
  #     (<V>       when 'true' -> call 'erlang':'error'({'badarg', V}) -| ['compiler_generated'])
  #   end
  # Tolerates annotation placement on the case or clauses, single-element
  # `values` on the scrutinee, swapped `'true'`/`'false'` clause order, and
  # intermediate pure `let` bindings in the error fallback. The optional 3rd
  # catch-all error clause must stay last.
  defp validate_guard_case(node, ctx) do
    case_ann = :cerl.get_ann(node)
    raw_scrut = :cerl.case_arg(node)
    scrut = unwrap_single_values(raw_scrut)
    clauses = :cerl.case_clauses(node)

    scrut_var =
      if :cerl.type(scrut) == :var and not :cerl.is_c_fname(scrut),
        do: :cerl.var_name(scrut),
        else: nil

    with false <- :cerl.type(scrut) == :values,
         true <- length(clauses) in [2, 3],
         true <-
           compiler_generated?(case_ann) or
             Enum.all?(clauses, &clause_compiler_generated?(&1, case_ann)),
         {:ok, scrut_v} <- validate_guard(scrut, ctx),
         {:ok, clauses_v} <- validate_guard_case_clauses(clauses, scrut_var, ctx) do
      {:ok, {:case, ctx.loc, [scrut_v], clauses_v}}
    else
      {:error, _} = err -> err
      _ -> {:error, refusal(ctx, ctx.loc, "unsupported case expression in guard")}
    end
  end

  defp validate_guard_case_clauses(clauses, scrut_var, ctx) do
    {bool_clauses, tail} = Enum.split(clauses, 2)

    bool_pats =
      Enum.map(bool_clauses, fn c ->
        case {:cerl.clause_pats(c), always_true_guard?(:cerl.clause_guard(c))} do
          {[p], true} ->
            if :cerl.is_literal(p) and :cerl.concrete(p) in [true, false] do
              {:ok, :cerl.concrete(p), c}
            else
              :bad
            end

          _ ->
            :bad
        end
      end)

    with [{:ok, b1, c1}, {:ok, b2, c2}] <- bool_pats,
         true <- b1 != b2,
         {:ok, g1} <- validate_guard(:cerl.clause_body(c1), update_loc(ctx, :cerl.get_ann(c1))),
         {:ok, g2} <- validate_guard(:cerl.clause_body(c2), update_loc(ctx, :cerl.get_ann(c2))),
         {:ok, tail_v} <- validate_guard_case_tail(tail, scrut_var, ctx) do
      l1 = loc_from_ann(:cerl.get_ann(c1), ctx.loc)
      l2 = loc_from_ann(:cerl.get_ann(c2), ctx.loc)

      c1_ir = %{
        file: l1.file,
        line: l1.line,
        col: l1.col,
        patterns: [{:atom, l1, b1}],
        guard: {:atom, l1, true},
        body: g1
      }

      c2_ir = %{
        file: l2.file,
        line: l2.line,
        col: l2.col,
        patterns: [{:atom, l2, b2}],
        guard: {:atom, l2, true},
        body: g2
      }

      {:ok, [c1_ir, c2_ir] ++ tail_v}
    else
      {:error, _} = err -> err
      _ -> {:error, refusal(ctx, ctx.loc, "unsupported case expression in guard")}
    end
  end

  defp validate_guard_case_tail([], _scrut_var, _ctx), do: {:ok, []}

  defp validate_guard_case_tail([c3], scrut_var, ctx) do
    l3 = loc_from_ann(:cerl.get_ann(c3), ctx.loc)

    with [p] <- :cerl.clause_pats(c3),
         true <- :cerl.type(p) == :var and not :cerl.is_c_fname(p),
         true <- always_true_guard?(:cerl.clause_guard(c3)),
         allowed_vars = MapSet.new(Enum.reject([:cerl.var_name(p), scrut_var], &is_nil/1)),
         {:ok, err_tag} <- guard_bool_fallback_error(:cerl.clause_body(c3), allowed_vars) do
      v = :cerl.var_name(p)

      {:ok,
       [
         %{
           file: l3.file,
           line: l3.line,
           col: l3.col,
           patterns: [{:var, l3, v}],
           guard: {:atom, l3, true},
           body: {:runtime_err, l3, err_tag}
         }
       ]}
    else
      _ -> {:error, refusal(ctx, l3, "unsupported case expression in guard")}
    end
  end

  defp guard_bool_fallback_error(node, allowed_vars) do
    {inner, env, _} = unwrap_pure_lets(node)

    case remote_call_parts(inner) do
      {:ok, :erlang, :error, [raw_arg]} ->
        arg = resolve_pure_node(raw_arg, env)

        cond do
          literal_atom?(arg, :badarg) ->
            {:ok, "badarg"}

          match?({:ok, [_, _]}, tuple_elems_resolved(arg, env)) ->
            {:ok, [tag, v]} = tuple_elems_resolved(arg, env)

            if literal_atom?(tag, :badarg) and var_in_set?(v, allowed_vars),
              do: {:ok, "badarg"},
              else: :none

          match?({:ok, [_, _, _]}, tuple_elems_resolved(arg, env)) ->
            {:ok, [tag, op, v]} = tuple_elems_resolved(arg, env)

            if literal_atom?(tag, :badbool) and :cerl.is_literal(op) and
                 :cerl.concrete(op) in [:and, :or] and var_in_set?(v, allowed_vars),
               do: {:ok, "badbool"},
               else: :none

          true ->
            :none
        end

      _ ->
        case match_fail_tag(node) do
          {:ok, tag} when tag in ["case_clause", "badarg"] -> {:ok, tag}
          _ -> :none
        end
    end
  end

  defp validate_guard_call(node, ctx) do
    mod_node = :cerl.call_module(node)
    fun_node = :cerl.call_name(node)
    args = :cerl.call_args(node)
    arity = length(args)

    if :cerl.is_literal(mod_node) and is_atom(:cerl.concrete(mod_node)) and
         :cerl.is_literal(fun_node) and is_atom(:cerl.concrete(fun_node)) do
      mod = :cerl.concrete(mod_node)
      fun = :cerl.concrete(fun_node)

      cond do
        mod == :erlang and fun == :is_record and arity == 1 ->
          refuse_native_record(ctx)

        mod == :erlang and MapSet.member?(@supported_guard_erlang_bifs, {fun, arity}) ->
          with {:ok, args_v} <- validate_guard_list(args, ctx) do
            {:ok, {:bif_call, ctx.loc, :erlang, fun, args_v}}
          end

        true ->
          {:error,
           refusal(
             ctx,
             ctx.loc,
             "guard BIF #{format_module(mod)}:#{fun}/#{arity} is not supported"
           )}
      end
    else
      {:error, refusal(ctx, ctx.loc, "dynamic call in guard is not supported")}
    end
  end

  # -- Expressions ------------------------------------------------------------

  defp validate_expr(node, ctx, expected_arity) do
    ctx = update_loc(ctx, :cerl.get_ann(node))

    if expected_arity == 1 do
      validate_single_expr(node, ctx)
    else
      validate_multi_expr(node, ctx, expected_arity)
    end
  end

  defp validate_single_expr(node, ctx) do
    case :cerl.type(node) do
      :literal ->
        with {:ok, lit} <- validate_concrete_literal(:cerl.concrete(node), ctx.loc, ctx, :expr) do
          {:ok, lit, MapSet.new()}
        end

      :var ->
        cond do
          :cerl.is_c_fname(node) ->
            {:error, refusal(ctx, ctx.loc, "anonymous function (fun) is not supported")}

          Map.has_key?(ctx.fun_env, :cerl.var_name(node)) ->
            {:error, refusal(ctx, ctx.loc, "anonymous function (fun) is not supported")}

          true ->
            {:ok, {:var, ctx.loc, :cerl.var_name(node)}, MapSet.new()}
        end

      :values ->
        case :cerl.values_es(node) do
          [single] ->
            validate_single_expr(single, ctx)

          es ->
            {:error,
             refusal(
               ctx,
               ctx.loc,
               "unexpected value sequence of arity #{length(es)} (expected 1)"
             )}
        end

      :cons ->
        with {:ok, h_v, c1} <- validate_expr(:cerl.cons_hd(node), ctx, 1),
             {:ok, t_v, c2} <- validate_expr(:cerl.cons_tl(node), ctx, 1) do
          {:ok, {:cons, ctx.loc, h_v, t_v}, MapSet.union(c1, c2)}
        end

      :tuple ->
        with {:ok, es_v, calls} <- validate_expr_list(:cerl.tuple_es(node), ctx) do
          {:ok, {:tuple, ctx.loc, es_v}, calls}
        end

      :map ->
        validate_expr_map(node, ctx)

      :let ->
        validate_let_expr(node, ctx, 1)

      :seq ->
        with {:ok, arg_v, c1} <- validate_expr(:cerl.seq_arg(node), ctx, 1),
             {:ok, body_v, c2} <- validate_expr(:cerl.seq_body(node), ctx, 1) do
          {:ok, {:seq, ctx.loc, arg_v, body_v}, MapSet.union(c1, c2)}
        end

      :case ->
        validate_expr_case(node, ctx, 1)

      :call ->
        validate_expr_call(node, ctx)

      :apply ->
        validate_expr_apply(node, ctx)

      :primop ->
        validate_standalone_primop(node, ctx)

      :letrec ->
        refuse_letrec(node, ctx)

      :receive ->
        {:error, refusal(ctx, ctx.loc, "receive expression is not supported")}

      :try ->
        {:error, refusal(ctx, ctx.loc, "try expression is not supported")}

      :catch ->
        {:error, refusal(ctx, ctx.loc, "catch expression is not supported")}

      :fun ->
        {:error, refusal(ctx, ctx.loc, "anonymous function (fun) is not supported")}

      :binary ->
        {:error, refusal(ctx, ctx.loc, "binary/bitstring is not supported")}

      :bitstr ->
        {:error, refusal(ctx, ctx.loc, "binary/bitstring is not supported")}

      :record ->
        refuse_native_record(ctx)

      :record_pair ->
        refuse_native_record(ctx)

      other ->
        {:error, refusal(ctx, ctx.loc, "unsupported expression #{other}")}
    end
  end

  defp validate_multi_expr(node, ctx, expected_arity) do
    case :cerl.type(node) do
      :values ->
        es = :cerl.values_es(node)

        if length(es) == expected_arity do
          with {:ok, es_v, calls} <- validate_expr_list(es, ctx) do
            {:ok, {:values, ctx.loc, es_v}, calls}
          end
        else
          {:error,
           refusal(
             ctx,
             ctx.loc,
             "unexpected value sequence of arity #{length(es)} (expected #{expected_arity})"
           )}
        end

      :let ->
        validate_let_expr(node, ctx, expected_arity)

      :seq ->
        with {:ok, arg_v, c1} <- validate_expr(:cerl.seq_arg(node), ctx, 1),
             {:ok, body_v, c2} <- validate_expr(:cerl.seq_body(node), ctx, expected_arity) do
          {:ok, {:seq, ctx.loc, arg_v, body_v}, MapSet.union(c1, c2)}
        end

      :case ->
        validate_expr_case(node, ctx, expected_arity)

      :primop ->
        validate_standalone_primop(node, ctx)

      :letrec ->
        refuse_letrec(node, ctx)

      :record ->
        refuse_native_record(ctx)

      :record_pair ->
        refuse_native_record(ctx)

      other ->
        {:error,
         refusal(ctx, ctx.loc, "expected #{expected_arity}-value expression, got #{other}")}
    end
  end

  defp validate_let_expr(node, ctx, expected_arity) do
    vars = :cerl.let_vars(node)
    var_names = Enum.map(vars, &:cerl.var_name/1)
    arg = :cerl.let_arg(node)
    body = :cerl.let_body(node)

    case {var_names, extract_static_fun_binding(arg, ctx)} do
      {[v], {:ok, entry, rhs_loc}} ->
        ref = make_ref()

        bound_entry =
          entry
          |> Map.put(:refs, [ref | Map.get(entry, :refs, [])])
          |> Map.put_new(:shadowed, MapSet.new())

        fun_env1 =
          ctx.fun_env
          |> mark_shadowed_in_fun_env([v])
          |> Map.put(v, bound_entry)

        body_ctx = %{ctx | fun_env: fun_env1}

        with {:ok, body_v, c2} <- validate_expr(body, body_ctx, expected_arity) do
          used = Process.get(:muro_beam_used_funs, MapSet.new())

          if MapSet.member?(used, ref) do
            {:ok, body_v, c2}
          else
            {:error, refusal(ctx, rhs_loc, "anonymous function (fun) is not supported")}
          end
        end

      _ ->
        body_ctx = %{ctx | fun_env: drop_and_shadow_fun_env(ctx.fun_env, var_names)}

        with {:ok, arg_v, c1} <- validate_expr(arg, ctx, length(var_names)),
             {:ok, body_v, c2} <- validate_expr(body, body_ctx, expected_arity) do
          {:ok, {:let, ctx.loc, var_names, arg_v, body_v}, MapSet.union(c1, c2)}
        end
    end
  end

  defp extract_static_fun_binding(node, ctx) do
    node1 = unwrap_single_values(node)
    loc = loc_from_ann(:cerl.get_ann(node1), ctx.loc)

    case :cerl.type(node1) do
      :var ->
        if :cerl.is_c_fname(node1) do
          {:ok,
           %{
             kind: :local,
             name: :cerl.fname_id(node1),
             arity: :cerl.fname_arity(node1),
             loc: loc
           }, loc}
        else
          case Map.fetch(ctx.fun_env, :cerl.var_name(node1)) do
            {:ok, existing} -> {:ok, existing, loc}
            :error -> :none
          end
        end

      :fun ->
        {:ok, %{kind: :anon, node: node1, loc: loc}, loc}

      :literal ->
        val = :cerl.concrete(node1)

        if is_function(val) do
          case external_fun_mfa(val) do
            {:ok, m, f, a} -> {:ok, %{kind: :remote, mod: m, fun: f, arity: a, loc: loc}, loc}
            :none -> :none
          end
        else
          :none
        end

      :call ->
        case remote_call_parts(node1) do
          {:ok, :erlang, :make_fun, [m_node, f_node, a_node]} ->
            if :cerl.is_literal(m_node) and is_atom(:cerl.concrete(m_node)) and
                 :cerl.is_literal(f_node) and is_atom(:cerl.concrete(f_node)) and
                 :cerl.is_literal(a_node) and is_integer(:cerl.concrete(a_node)) and
                 :cerl.concrete(a_node) >= 0 do
              {:ok,
               %{
                 kind: :remote,
                 mod: :cerl.concrete(m_node),
                 fun: :cerl.concrete(f_node),
                 arity: :cerl.concrete(a_node),
                 loc: loc
               }, loc}
            else
              :none
            end

          _ ->
            :none
        end

      _ ->
        :none
    end
  end

  defp external_fun_mfa(fun) when is_function(fun) do
    info = :erlang.fun_info(fun)

    if info[:type] == :external and is_atom(info[:module]) and is_atom(info[:name]) and
         is_integer(info[:arity]) do
      {:ok, info[:module], info[:name], info[:arity]}
    else
      :none
    end
  end

  defp validate_expr_list(nodes, ctx) do
    Enum.reduce_while(nodes, {:ok, [], MapSet.new()}, fn e, {:ok, acc, calls} ->
      case validate_expr(e, ctx, 1) do
        {:ok, e_v, e_calls} -> {:cont, {:ok, acc ++ [e_v], MapSet.union(calls, e_calls)}}
        err -> {:halt, err}
      end
    end)
  end

  defp validate_expr_map(node, ctx) do
    arg = :cerl.map_arg(node)

    with {:ok, fields_v, c_fields} <- validate_expr_map_pairs(:cerl.map_es(node), ctx) do
      if empty_map_node?(arg) do
        {:ok, {:map, ctx.loc, fields_v}, c_fields}
      else
        with {:ok, base_v, c_base} <- validate_expr(arg, ctx, 1) do
          {:ok, {:map, ctx.loc, base_v, fields_v}, MapSet.union(c_base, c_fields)}
        end
      end
    end
  end

  defp validate_expr_map_pairs(pairs, ctx) do
    Enum.reduce_while(pairs, {:ok, [], MapSet.new()}, fn pair, {:ok, acc, calls} ->
      p_ctx = update_loc(ctx, :cerl.get_ann(pair))

      if :cerl.type(pair) == :map_pair do
        tag = if map_pair_op_tag(pair) == :exact, do: :map_field_exact, else: :map_field_assoc

        with {:ok, k_v} <- validate_literal_key(:cerl.map_pair_key(pair), p_ctx),
             {:ok, v_v, c} <- validate_expr(:cerl.map_pair_val(pair), p_ctx, 1) do
          {:cont, {:ok, acc ++ [{tag, p_ctx.loc, k_v, v_v}], MapSet.union(calls, c)}}
        else
          err -> {:halt, err}
        end
      else
        {:halt, {:error, refusal(p_ctx, p_ctx.loc, "unsupported map field")}}
      end
    end)
  end

  defp validate_expr_case(node, ctx, expected_arity) do
    cond do
      expected_arity == 1 and match?({:ok, _, _}, recognize_elixir_dot_access(node)) ->
        {:ok, target_node, field_atom} = recognize_elixir_dot_access(node)

        with {:ok, target_v, calls} <- validate_expr(target_node, ctx, 1) do
          {:ok, {:bif_call, ctx.loc, :maps, :get, [{:atom, ctx.loc, field_atom}, target_v]},
           calls}
        end

      expected_arity == 1 and match?({:ok, _}, recognize_map_update_case(node)) ->
        {:ok, map_node} = recognize_map_update_case(node)
        validate_expr_map(map_node, ctx)

      true ->
        arg = :cerl.case_arg(node)

        scrut_nodes =
          if :cerl.type(arg) == :values do
            :cerl.values_es(arg)
          else
            [arg]
          end

        clauses = :cerl.case_clauses(node)

        with {:ok, scruts_v, c1} <- validate_expr_list(scrut_nodes, ctx),
             {:ok, clauses_v, c2} <-
               validate_case_clauses(
                 clauses,
                 scrut_nodes,
                 :cerl.get_ann(node),
                 ctx,
                 expected_arity
               ) do
          {:ok, {:case, ctx.loc, scruts_v, clauses_v}, MapSet.union(c1, c2)}
        end
    end
  end

  defp validate_case_clauses(clauses, scrut_nodes, case_ann, ctx, expected_arity) do
    scrut_arity = length(scrut_nodes)

    scrut_var =
      case scrut_nodes do
        [s] ->
          s1 = unwrap_single_values(s)

          if :cerl.type(s1) == :var and not :cerl.is_c_fname(s1),
            do: :cerl.var_name(s1),
            else: nil

        _ ->
          nil
      end

    case_shapes = %{
      case_ann: case_ann,
      scrut_var: scrut_var,
      cond_shape?: cond_clause_case_shape?(clauses, scrut_arity),
      badbool_shape?: badbool_case_shape?(clauses, scrut_arity, case_ann, scrut_var),
      badstruct_mod: badstruct_case_mod(clauses, scrut_arity, case_ann, scrut_var),
      clause_count: length(clauses)
    }

    clauses
    |> Enum.with_index(1)
    |> Enum.reduce_while({:ok, [], MapSet.new()}, fn {clause, idx}, {:ok, acc, calls} ->
      if :cerl.type(clause) != :clause do
        {:halt, {:error, refusal(ctx, ctx.loc, "malformed case clause")}}
      else
        cloc = loc_from_ann(:cerl.get_ann(clause), ctx.loc)
        c_ctx = %{ctx | loc: cloc}
        pats = :cerl.clause_pats(clause)
        guard = :cerl.clause_guard(clause)
        body = :cerl.clause_body(clause)

        if length(pats) != scrut_arity do
          {:halt,
           {:error,
            refusal(
              c_ctx,
              cloc,
              "case clause pattern arity #{length(pats)} does not match scrutinee arity #{scrut_arity}"
            )}}
        else
          case recognize_generated_error_clause(clause, idx, pats, guard, body, case_shapes) do
            {:ok, err_tag} ->
              with {:ok, pats_v} <- validate_patterns(pats, c_ctx) do
                clause_v = %{
                  file: cloc.file,
                  line: cloc.line,
                  col: cloc.col,
                  patterns: pats_v,
                  guard: {:atom, cloc, true},
                  body: {:runtime_err, cloc, err_tag}
                }

                {:cont, {:ok, acc ++ [clause_v], calls}}
              else
                err -> {:halt, err}
              end

            :none ->
              bound = MapSet.to_list(collect_cerl_pat_vars(pats))
              body_ctx = %{c_ctx | fun_env: drop_and_shadow_fun_env(c_ctx.fun_env, bound)}

              with {:ok, pats_v} <- validate_patterns(pats, c_ctx),
                   {:ok, guard_v} <- validate_guard(guard, body_ctx),
                   {:ok, body_v, c_calls} <- validate_expr(body, body_ctx, expected_arity) do
                clause_v = %{
                  file: cloc.file,
                  line: cloc.line,
                  col: cloc.col,
                  patterns: pats_v,
                  guard: guard_v,
                  body: body_v
                }

                {:cont, {:ok, acc ++ [clause_v], MapSet.union(calls, c_calls)}}
              else
                err -> {:halt, err}
              end
          end
        end
      end
    end)
  end

  # Sends, casts, calls, and timers stay data. The explorer applies them.
  # erlang:send_after/3 is (Time, Dest, Msg). Process.send_after/3 is (Dest, Msg, Time).
  defp effect_call(mod, fun, arity, args) do
    gen_server? = mod in [:gen_server, GenServer]
    process? = mod == Process

    cond do
      gen_server? and fun == :cast and arity == 2 ->
        {:ok, :cast, args}

      gen_server? and fun == :call and arity == 2 ->
        {:ok, :call, args}

      gen_server? and fun == :call and arity == 3 ->
        [target, msg, timeout] = args

        if literal_atom?(timeout, :infinity) do
          {:ok, :call, [target, msg]}
        else
          {:error,
           "GenServer.call/3 timeout is not supported (use call/2, or call/3 with infinity; a finite timeout is not modeled)"}
        end

      mod == :erlang and fun == :! and arity == 2 ->
        {:ok, :send, args}

      mod == :erlang and fun == :send and arity == 2 ->
        {:ok, :send, args}

      mod == :erlang and fun == :send and arity == 3 ->
        {:error, "erlang:send/3 options are not supported"}

      process? and fun == :send and arity == 3 ->
        {:error, "Process.send/3 options are not supported"}

      mod == :erlang and fun == :send_after and arity == 3 ->
        [time, dest, msg] = args
        {:ok, :send_after, [dest, msg, time]}

      process? and fun == :send_after and arity == 3 ->
        {:ok, :send_after, args}

      mod == :erlang and fun == :send_after and arity == 4 ->
        {:error, "erlang:send_after/4 options are not supported"}

      process? and fun == :send_after and arity == 4 ->
        {:error, "Process.send_after/4 options are not supported"}

      mod == :erlang and fun == :self and arity == 0 ->
        {:ok, :self, []}

      mod == :erlang and fun == :monitor and arity == 2 ->
        [type, target] = args

        if :cerl.is_literal(type) and :cerl.concrete(type) != :process do
          {:error,
           "erlang:monitor/2 only supports :process monitors (got #{inspect(:cerl.concrete(type))})"}
        else
          {:ok, :monitor, [type, target]}
        end

      process? and fun == :monitor and arity == 1 ->
        [target] = args
        {:ok, :monitor, [:cerl.c_atom(:process), target]}

      mod == :erlang and fun == :monitor and arity == 3 ->
        {:error, "erlang:monitor/3 options are not supported"}

      process? and fun == :monitor and arity == 2 ->
        {:error, "Process.monitor/2 options are not supported"}

      (mod == :erlang or process?) and fun == :demonitor and arity == 1 ->
        [ref] = args
        {:ok, :demonitor, [ref, :cerl.c_nil()]}

      (mod == :erlang or process?) and fun == :demonitor and arity == 2 ->
        {:ok, :demonitor, args}

      (mod == :erlang or process?) and fun == :link and arity == 1 ->
        {:ok, :link, args}

      (mod == :erlang or process?) and fun == :unlink and arity == 1 ->
        {:ok, :unlink, args}

      ((mod == :erlang and fun == :process_flag) or (process? and fun == :flag)) and arity == 2 ->
        [flag, val] = args

        if :cerl.is_literal(flag) and :cerl.concrete(flag) != :trap_exit do
          {:error,
           "process_flag(#{inspect(:cerl.concrete(flag))}, ...) is not supported (only :trap_exit is supported)"}
        else
          {:ok, :process_flag, [flag, val]}
        end

      ((mod == :erlang and fun == :process_flag) or (process? and fun == :flag)) and arity == 3 ->
        {:error, "process_flag/3 is not supported"}

      mod == :erlang and fun == :exit and arity == 1 ->
        {:ok, :exit1, args}

      (mod == :erlang or process?) and fun == :exit and arity == 2 ->
        {:ok, :exit2, args}

      mod == :erlang and fun == :whereis and arity == 1 ->
        {:ok, :whereis, args}

      process? and fun == :whereis and arity == 1 ->
        {:ok, :process_whereis, args}

      ((mod == :erlang and fun == :is_process_alive) or (process? and fun == :alive?)) and
          arity == 1 ->
        {:ok, :is_process_alive, args}

      true ->
        :none
    end
  end

  defp validate_expr_call(node, ctx) do
    mod_node = :cerl.call_module(node)
    fun_node = :cerl.call_name(node)
    args = :cerl.call_args(node)
    arity = length(args)

    if :cerl.is_literal(mod_node) and is_atom(:cerl.concrete(mod_node)) and
         :cerl.is_literal(fun_node) and is_atom(:cerl.concrete(fun_node)) do
      mod = :cerl.concrete(mod_node)
      fun = :cerl.concrete(fun_node)

      cond do
        match?({:ok, _, _}, effect_call(mod, fun, arity, args)) ->
          {:ok, kind, arg_nodes} = effect_call(mod, fun, arity, args)

          if kind == :self do
            {:ok, {:self, ctx.loc}, MapSet.new()}
          else
            with {:ok, args_v, calls} <- validate_expr_list(arg_nodes, ctx) do
              {:ok, {:effect, ctx.loc, kind, args_v}, calls}
            end
          end

        match?({:error, _}, effect_call(mod, fun, arity, args)) ->
          {:error, msg} = effect_call(mod, fun, arity, args)
          {:error, refusal(ctx, ctx.loc, msg)}

        mod == :erlang and fun == :is_record and arity == 1 ->
          refuse_native_record(ctx)

        mod == :erlang and MapSet.member?(@supported_erlang_bifs, {fun, arity}) ->
          with {:ok, args_v, calls} <- validate_expr_list(args, ctx) do
            {:ok, {:bif_call, ctx.loc, :erlang, fun, args_v}, calls}
          end

        MapSet.member?(@supported_remote_calls, {mod, fun, arity}) ->
          with {:ok, args_v, calls} <- validate_expr_list(args, ctx) do
            {:ok, {:bif_call, ctx.loc, mod, fun, args_v}, calls}
          end

        Map.has_key?(@supported_ho_calls, {mod, fun, arity}) ->
          validate_ho_call(
            mod,
            fun,
            arity,
            args,
            Map.fetch!(@supported_ho_calls, {mod, fun, arity}),
            ctx
          )

        mod == :erlang and fun in [:spawn, :spawn_link, :spawn_monitor, :spawn_opt] ->
          {:error, refusal(ctx, ctx.loc, "spawn (erlang:#{fun}/#{arity}) is not supported")}

        mod == :erlang and fun in [:monitor, :demonitor, :link, :unlink] ->
          {:error,
           refusal(ctx, ctx.loc, "process primitive erlang:#{fun}/#{arity} is not supported")}

        mod == :erlang and fun in [:put, :get, :erase] ->
          {:error,
           refusal(
             ctx,
             ctx.loc,
             "process dictionary call erlang:#{fun}/#{arity} is not supported"
           )}

        mod == :erlang and fun in [:error, :throw, :exit] ->
          {:error,
           refusal(
             ctx,
             ctx.loc,
             "exception/crash call erlang:#{fun}/#{arity} is not supported"
           )}

        mod == :ets ->
          {:error, refusal(ctx, ctx.loc, "ETS call ets:#{fun}/#{arity} is not supported")}

        true ->
          {:error,
           refusal(
             ctx,
             ctx.loc,
             "remote call #{format_module(mod)}:#{fun}/#{arity} is not supported"
           )}
      end
    else
      {:error, refusal(ctx, ctx.loc, "dynamic remote call (arity #{arity}) is not supported")}
    end
  end

  defp validate_ho_call(mod, fun, arity, args, %{fun_pos: fun_pos, fun_arity: fun_arity}, ctx) do
    fun_node = Enum.at(args, fun_pos)
    data_nodes = List.delete_at(args, fun_pos)

    with {:ok, fun_ir, fun_calls} <-
           resolve_ho_fun_arg(fun_node, fun_arity, mod, fun, arity, ctx),
         {:ok, data_v, data_calls} <- validate_expr_list(data_nodes, ctx) do
      {:ok, {:ho_call, ctx.loc, mod, fun, arity, data_v, fun_ir},
       MapSet.union(fun_calls, data_calls)}
    end
  end

  defp resolve_ho_fun_arg(node, expected_arity, mod, fun, arity, ctx) do
    ho_label = "#{format_module(mod)}:#{fun}/#{arity}"
    {resolved, fun_ctx, local_refs} = unwrap_ho_fun_lets(node, ctx, [])
    floc = loc_from_ann(:cerl.get_ann(resolved), fun_ctx.loc)

    case extract_static_fun_binding(resolved, fun_ctx) do
      {:ok, entry, eloc} ->
        mark_fun_refs_used(Map.get(entry, :refs, []))

        with {:ok, ho_ir, calls} <-
               validate_resolved_ho_entry(entry, expected_arity, ho_label, eloc, fun_ctx) do
          used = Process.get(:muro_beam_used_funs, MapSet.new())

          case Enum.find(local_refs, fn {ref, _loc} -> not MapSet.member?(used, ref) end) do
            nil ->
              {:ok, ho_ir, calls}

            {_ref, rhs_loc} ->
              {:error, refusal(ctx, rhs_loc, "anonymous function (fun) is not supported")}
          end
        end

      :none ->
        {:error,
         refusal(
           ctx,
           floc,
           "function argument to #{ho_label} must be a statically known pure function"
         )}
    end
  end

  defp unwrap_ho_fun_lets(node, ctx, local_refs) do
    node1 = unwrap_single_values(node)

    if :cerl.type(node1) == :let do
      vars = :cerl.let_vars(node1)
      arg = :cerl.let_arg(node1)

      case {vars, extract_static_fun_binding(arg, ctx)} do
        {[v_node], {:ok, entry, rhs_loc}} ->
          v = :cerl.var_name(v_node)
          ref = make_ref()

          entry1 =
            entry
            |> Map.put(:refs, [ref | Map.get(entry, :refs, [])])
            |> Map.put_new(:shadowed, MapSet.new())

          next_ctx = %{
            ctx
            | fun_env:
                ctx.fun_env
                |> mark_shadowed_in_fun_env([v])
                |> Map.put(v, entry1)
          }

          unwrap_ho_fun_lets(:cerl.let_body(node1), next_ctx, local_refs ++ [{ref, rhs_loc}])

        _ ->
          {node1, ctx, local_refs}
      end
    else
      {node1, ctx, local_refs}
    end
  end

  defp mark_shadowed_in_fun_env(fun_env, vars) when map_size(fun_env) == 0 or vars == [],
    do: fun_env

  defp mark_shadowed_in_fun_env(fun_env, vars) do
    var_set = MapSet.new(vars)

    Map.new(fun_env, fn {k, entry} ->
      {k, Map.update(entry, :shadowed, var_set, &MapSet.union(&1, var_set))}
    end)
  end

  defp drop_and_shadow_fun_env(fun_env, vars) do
    fun_env
    |> Map.drop(vars)
    |> mark_shadowed_in_fun_env(vars)
  end

  defp mark_fun_refs_used([]), do: :ok

  defp mark_fun_refs_used(refs) do
    used = Process.get(:muro_beam_used_funs, MapSet.new())
    Process.put(:muro_beam_used_funs, Enum.reduce(refs, used, &MapSet.put(&2, &1)))
    :ok
  end

  defp validate_resolved_ho_entry(
         %{kind: :local, name: name, arity: a},
         expected_arity,
         ho_label,
         loc,
         ctx
       ) do
    cond do
      a != expected_arity ->
        {:error,
         refusal(
           ctx,
           loc,
           "#{ho_label} expects a #{expected_arity}-arity function, got #{name}/#{a}"
         )}

      not Map.has_key?(ctx.local_keys, {name, a}) ->
        {:error, refusal(ctx, loc, "unsupported call #{name}/#{a} in #{ho_label}")}

      true ->
        {:ok, {:ho_local, loc, name, a}, MapSet.new([{name, a}])}
    end
  end

  defp validate_resolved_ho_entry(
         %{kind: :remote, mod: m, fun: f, arity: a},
         expected_arity,
         ho_label,
         loc,
         ctx
       ) do
    cond do
      a != expected_arity ->
        {:error,
         refusal(
           ctx,
           loc,
           "#{ho_label} expects a #{expected_arity}-arity function, got #{format_module(m)}:#{f}/#{a}"
         )}

      m == ctx.mod ->
        if Map.has_key?(ctx.local_keys, {f, a}) and MapSet.member?(ctx.exports, {f, a}) do
          {:ok, {:ho_local, loc, f, a}, MapSet.new([{f, a}])}
        else
          {:error,
           refusal(
             ctx,
             loc,
             "unexported or undefined remote function #{format_module(m)}:#{f}/#{a} in #{ho_label} is not supported"
           )}
        end

      (m == :erlang and MapSet.member?(@supported_erlang_bifs, {f, a})) or
          MapSet.member?(@supported_remote_calls, {m, f, a}) ->
        {:ok, {:ho_bif, loc, m, f, a}, MapSet.new()}

      true ->
        {:error,
         refusal(
           ctx,
           loc,
           "remote function #{format_module(m)}:#{f}/#{a} in #{ho_label} is not supported"
         )}
    end
  end

  defp validate_resolved_ho_entry(
         %{kind: :anon, node: fun_node} = entry,
         expected_arity,
         ho_label,
         loc,
         ctx
       ) do
    fun_vars = :cerl.fun_vars(fun_node)
    got_arity = length(fun_vars)
    shadowed = Map.get(entry, :shadowed, MapSet.new())

    cond do
      got_arity != expected_arity ->
        {:error,
         refusal(
           ctx,
           loc,
           "#{ho_label} expects a #{expected_arity}-arity function, got fun/#{got_arity}"
         )}

      (hit = find_free_var_use(fun_node, shadowed, loc)) != nil ->
        {:found, v, vloc} = hit

        {:error,
         refusal(
           ctx,
           vloc,
           "closure in #{ho_label} captures shadowed variable #{format_var_name(v)}, which is not supported"
         )}

      true ->
        param_names = Enum.map(fun_vars, &:cerl.var_name/1)
        inner_ctx = %{ctx | loc: loc, fun_env: drop_and_shadow_fun_env(ctx.fun_env, param_names)}

        with {:ok, body_v, calls} <- validate_expr(:cerl.fun_body(fun_node), inner_ctx, 1) do
          {:ok, {:ho_anon, loc, param_names, body_v}, calls}
        end
    end
  end

  defp validate_expr_apply(node, ctx) do
    op = :cerl.apply_op(node)
    args = :cerl.apply_args(node)
    arity = length(args)

    if :cerl.is_c_fname(op) do
      name = :cerl.fname_id(op)
      fn_arity = :cerl.fname_arity(op)

      if fn_arity == arity and Map.has_key?(ctx.local_keys, {name, arity}) do
        with {:ok, args_v, calls} <- validate_expr_list(args, ctx) do
          {:ok, {:local_call, ctx.loc, name, args_v}, MapSet.put(calls, {name, arity})}
        end
      else
        {:error, refusal(ctx, ctx.loc, "unsupported call #{name}/#{arity}")}
      end
    else
      {:error, refusal(ctx, ctx.loc, "higher-order call (arity #{arity}) is not supported")}
    end
  end

  # A compiler-generated case clause whose body is
  # primop 'match_fail'({'badrecord', _}) is accepted in match_fail_tag, the
  # same way as case_clause and badmap. Tuple-record patterns are tuple
  # patterns and do not reach this point. A match_fail tagged badrecord that
  # is not that clause still names records.
  defp badrecord_match_fail?(node, :match_fail) do
    case :cerl.primop_args(node) do
      [arg] -> badrecord_arg?(arg)
      _ -> false
    end
  end

  defp badrecord_match_fail?(_node, _op_name), do: false

  defp badrecord_arg?(arg) do
    cond do
      :cerl.type(arg) == :tuple ->
        case :cerl.tuple_es(arg) do
          [tag | _] -> literal_atom?(tag, :badrecord)
          _ -> false
        end

      :cerl.is_literal(arg) and is_tuple(:cerl.concrete(arg)) ->
        match?([:badrecord | _], Tuple.to_list(:cerl.concrete(arg)))

      true ->
        false
    end
  end

  defp refuse_native_record(ctx) do
    {:error, refusal(ctx, ctx.loc, "Erlang native record is not supported")}
  end

  defp refuse_native_record_pattern(ctx) do
    {:error, refusal(ctx, ctx.loc, "Erlang native record pattern is not supported")}
  end

  defp refuse_native_record_field(ctx) do
    {:error, refusal(ctx, ctx.loc, "Erlang native record field access is not supported")}
  end

  defp validate_standalone_primop(node, ctx) do
    op_name =
      case :cerl.primop_name(node) do
        n -> if :cerl.is_literal(n), do: :cerl.concrete(n), else: :unknown
      end

    arity = length(:cerl.primop_args(node))

    cond do
      op_name in [:recv_peek_message, :recv_next, :remove_message, :recv_wait_timeout] ->
        {:error, refusal(ctx, ctx.loc, "receive expression is not supported")}

      op_name == :record_field ->
        refuse_native_record_field(ctx)

      op_name in [:is_native_record, :is_record_accessible] ->
        refuse_native_record(ctx)

      badrecord_match_fail?(node, op_name) ->
        {:error,
         refusal(
           ctx,
           ctx.loc,
           "Erlang record field access or update (badrecord) is not supported"
         )}

      true ->
        {:error,
         refusal(ctx, ctx.loc, "primitive operation #{op_name}/#{arity} is not supported")}
    end
  end

  defp refuse_letrec(node, ctx) do
    ann = :cerl.get_ann(node)
    loc = first_loc(node, ctx.loc)

    def_names =
      Enum.map(:cerl.letrec_defs(node), fn {fn_var, _} ->
        Atom.to_string(:cerl.fname_id(fn_var))
      end)

    reason =
      cond do
        Enum.any?(def_names, &String.starts_with?(&1, "recv$")) or contains_recv_primop?(node) ->
          "receive expression is not supported"

        :list_comprehension in ann or Enum.any?(def_names, &String.starts_with?(&1, "lc$")) ->
          "list comprehension is not supported"

        :binary_comprehension in ann or Enum.any?(def_names, &String.starts_with?(&1, "bc$")) ->
          "binary comprehension is not supported"

        :map_comprehension in ann or Enum.any?(def_names, &String.starts_with?(&1, "mc$")) ->
          "map comprehension is not supported"

        true ->
          "letrec expression is not supported"
      end

    {:error, refusal(ctx, loc, reason)}
  end

  defp contains_recv_primop?(node) do
    case :cerl.type(node) do
      :primop ->
        name = :cerl.primop_name(node)

        :cerl.is_literal(name) and
          :cerl.concrete(name) in [
            :recv_peek_message,
            :recv_next,
            :remove_message,
            :recv_wait_timeout
          ]

      _ ->
        Enum.any?(:cerl.subtrees(node), fn group ->
          Enum.any?(group, &contains_recv_primop?/1)
        end)
    end
  end

  # -- Compiler-generated shape recognizers -----------------------------------

  # 1. Elixir struct/map field read (`target.field`):
  #    Accepts Elixir 1.20+ (3-clause `no_parens_remote` with `{ok, V}`,
  #    `{error, V}`, optional `case_clause`), Elixir 1.17-1.19 (2-clause
  #    `no_parens_remote` with `{ok, V}` and `erlang:error({badkey, field, V})`),
  #    and direct 2-clause compiler-generated map field read ending in
  #    `erlang:error({badkey, field, V})`.
  #    Tolerates annotation placement on the outer/inner case or clauses,
  #    single-element `values`, intermediate pure `let` bindings, and disjoint
  #    clause order (`{ok, V}` vs `{error, V}` / `'error'`) in the inner case.
  #    Outer clause order is fixed (map pattern must precede catch-all var).
  defp recognize_elixir_dot_access(node) do
    case_ann = :cerl.get_ann(node)
    scrut = unwrap_single_values(:cerl.case_arg(node))
    clauses = :cerl.case_clauses(node)

    scrut_var =
      if :cerl.type(scrut) == :var and not :cerl.is_c_fname(scrut),
        do: :cerl.var_name(scrut),
        else: nil

    with false <- :cerl.type(scrut) == :values,
         [c1, c2] <- clauses,
         true <-
           compiler_generated?(case_ann) or
             (clause_compiler_generated?(c1, case_ann) and
                clause_compiler_generated?(c2, case_ann)),
         {:ok, field, v1} <- match_single_map_exact_clause(c1),
         true <- pure_resolves_to_var?(:cerl.clause_body(c1), v1),
         {:ok, v2} <- match_single_var_clause(c2),
         target_vars = MapSet.new(Enum.reject([v2, scrut_var], &is_nil/1)),
         true <- elixir_dot_fallback?(:cerl.clause_body(c2), target_vars, field, case_ann) do
      {:ok, scrut, field}
    else
      _ -> :none
    end
  end

  defp match_single_map_exact_clause(clause) do
    with [pat] <- :cerl.clause_pats(clause),
         true <- always_true_guard?(:cerl.clause_guard(clause)),
         true <- :cerl.type(pat) == :map,
         true <- empty_map_node?(:cerl.map_arg(pat)),
         [pair] <- :cerl.map_es(pat),
         true <- :cerl.type(pair) == :map_pair,
         true <- map_pair_op_tag(pair) == :exact,
         key = :cerl.map_pair_key(pair),
         val = :cerl.map_pair_val(pair),
         true <- :cerl.is_literal(key) and is_atom(:cerl.concrete(key)),
         true <- :cerl.type(val) == :var and not :cerl.is_c_fname(val) do
      {:ok, :cerl.concrete(key), :cerl.var_name(val)}
    else
      _ -> :none
    end
  end

  defp match_single_var_clause(clause) do
    with [pat] <- :cerl.clause_pats(clause),
         true <- always_true_guard?(:cerl.clause_guard(clause)),
         true <- :cerl.type(pat) == :var and not :cerl.is_c_fname(pat) do
      {:ok, :cerl.var_name(pat)}
    else
      _ -> :none
    end
  end

  defp elixir_dot_fallback?(node, target_vars, field, outer_case_ann) do
    {inner, env, _} = unwrap_pure_lets(node)
    expanded_targets = expand_var_aliases(target_vars, env)

    cond do
      badkey_error_call?(inner, env, field, expanded_targets) ->
        true

      match?({:ok, _, _}, unwrap_let_for_no_parens_remote(inner, expanded_targets, field, env)) ->
        {:ok, inner_case, body_env} =
          unwrap_let_for_no_parens_remote(inner, expanded_targets, field, env)

        inner_ann = :cerl.get_ann(inner_case)
        inner_clauses = :cerl.case_clauses(inner_case)
        inner_targets = expand_var_aliases(expanded_targets, body_env)

        (compiler_generated?(outer_case_ann) or compiler_generated?(inner_ann) or
           Enum.all?(inner_clauses, &clause_compiler_generated?(&1, inner_ann))) and
          no_parens_remote_clauses?(inner_clauses, field, inner_targets, inner_ann)

      true ->
        false
    end
  end

  defp unwrap_let_for_no_parens_remote(node, target_vars, field, env) do
    case :cerl.type(node) do
      :case ->
        arg = unwrap_single_values(:cerl.case_arg(node))

        if no_parens_remote_call?(arg, target_vars, field, env) do
          {:ok, node, %{}}
        else
          :none
        end

      :let ->
        with [tmp] <- :cerl.let_vars(node),
             arg = unwrap_single_values(:cerl.let_arg(node)),
             true <- no_parens_remote_call?(arg, target_vars, field, env) do
          tmp_name = :cerl.var_name(tmp)
          {body_inner, body_env, _} = unwrap_pure_lets(:cerl.let_body(node))

          if :cerl.type(body_inner) == :case do
            scrut = resolve_pure_node(unwrap_single_values(:cerl.case_arg(body_inner)), body_env)

            if var_with_name?(scrut, tmp_name) do
              {:ok, body_inner, body_env}
            else
              :none
            end
          else
            :none
          end
        else
          _ -> :none
        end

      _ ->
        :none
    end
  end

  defp no_parens_remote_call?(node, target_vars, field, env) do
    case remote_call_parts(node) do
      {:ok, :elixir_erl_pass, :no_parens_remote, [arg1, arg2]} ->
        a1 = resolve_pure_node(arg1, env)
        a2 = resolve_pure_node(arg2, env)
        var_in_set?(a1, target_vars) and literal_atom?(a2, field)

      _ ->
        false
    end
  end

  # Accepts:
  # - Elixir 1.20+: `{ok, V}` and `{error, V}` (in either order), optionally
  #   followed by a catch-all `case_clause` `match_fail`
  # - Elixir 1.17-1.19: `{ok, V}` followed by catch-all `<_>` raising
  #   `erlang:error({'badkey', field, target})`, OR `{ok, V}` and `'error'`
  #   (in either order) raising `badkey`, with optional trailing `case_clause`
  defp no_parens_remote_clauses?(clauses, field, target_vars, inner_ann) do
    {core, has_tail?} =
      case clauses do
        [a, b, c] ->
          if case_clause_fail?(c, inner_ann), do: {[a, b], true}, else: {nil, false}

        [a, b] ->
          {[a, b], false}

        _ ->
          {nil, false}
      end

    case core do
      [c1, c2] ->
        v1_20 =
          (ok_passthrough_clause?(c1) and error_reraise_clause?(c2)) or
            (error_reraise_clause?(c1) and ok_passthrough_clause?(c2))

        v1_18_catchall =
          not has_tail? and ok_passthrough_clause?(c1) and
            badkey_catchall_clause?(c2, field, target_vars)

        v1_18_atom_err =
          (ok_passthrough_clause?(c1) and badkey_error_atom_clause?(c2, field, target_vars)) or
            (badkey_error_atom_clause?(c1, field, target_vars) and ok_passthrough_clause?(c2))

        v1_20 or v1_18_catchall or v1_18_atom_err

      _ ->
        false
    end
  end

  defp ok_passthrough_clause?(clause) do
    with [pat] <- :cerl.clause_pats(clause),
         true <- always_true_guard?(:cerl.clause_guard(clause)),
         true <- :cerl.type(pat) == :tuple,
         [tag, val] <- :cerl.tuple_es(pat),
         true <- literal_atom?(tag, :ok),
         true <- :cerl.type(val) == :var and not :cerl.is_c_fname(val) do
      pure_resolves_to_var?(:cerl.clause_body(clause), :cerl.var_name(val))
    else
      _ -> false
    end
  end

  defp error_reraise_clause?(clause) do
    with [pat] <- :cerl.clause_pats(clause),
         true <- always_true_guard?(:cerl.clause_guard(clause)),
         true <- :cerl.type(pat) == :tuple,
         [tag, val] <- :cerl.tuple_es(pat),
         true <- literal_atom?(tag, :error),
         true <- :cerl.type(val) == :var and not :cerl.is_c_fname(val),
         {inner, env, _} = unwrap_pure_lets(:cerl.clause_body(clause)),
         {:ok, :erlang, :error, [err_arg]} <- remote_call_parts(inner) do
      var_with_name?(resolve_pure_node(err_arg, env), :cerl.var_name(val))
    else
      _ -> false
    end
  end

  defp badkey_catchall_clause?(clause, field, target_vars) do
    with [pat] <- :cerl.clause_pats(clause),
         true <- always_true_guard?(:cerl.clause_guard(clause)),
         true <- :cerl.type(pat) == :var and not :cerl.is_c_fname(pat),
         {inner, env, _} = unwrap_pure_lets(:cerl.clause_body(clause)) do
      live_targets = MapSet.delete(target_vars, :cerl.var_name(pat))
      badkey_error_call?(inner, env, field, expand_var_aliases(live_targets, env))
    else
      _ -> false
    end
  end

  defp badkey_error_atom_clause?(clause, field, target_vars) do
    with [pat] <- :cerl.clause_pats(clause),
         true <- always_true_guard?(:cerl.clause_guard(clause)),
         true <- literal_atom?(pat, :error),
         {inner, env, _} = unwrap_pure_lets(:cerl.clause_body(clause)) do
      badkey_error_call?(inner, env, field, expand_var_aliases(target_vars, env))
    else
      _ -> false
    end
  end

  defp badkey_error_call?(inner, env, field, target_vars) do
    with {:ok, :erlang, :error, [raw_arg]} <- remote_call_parts(inner),
         {:ok, [tag, key_arg, target_arg]} <- tuple_elems_resolved(raw_arg, env),
         true <- literal_atom?(tag, :badkey),
         true <- literal_atom?(key_arg, field),
         true <- var_in_set?(target_arg, target_vars) do
      true
    else
      _ -> false
    end
  end

  defp case_clause_fail?(clause, case_ann) do
    with true <- clause_compiler_generated?(clause, case_ann),
         [pat] <- :cerl.clause_pats(clause),
         true <- always_true_guard?(:cerl.clause_guard(clause)),
         true <- :cerl.type(pat) == :var and not :cerl.is_c_fname(pat),
         {:ok, "case_clause"} <- match_fail_tag(:cerl.clause_body(clause)) do
      true
    else
      _ -> false
    end
  end

  # 2. Compiler-generated map update guard (`M#{k := v}` / `%{state | k: v}`):
  #    Accepts:
  #    - `case <> of (<> when is_map(M) -> ~{... | M}~); (<> when 'true' -> match_fail({'badmap', M}))`
  #    - `case <> of (<> when not is_map(M) -> match_fail({'badmap', M})); (<> when 'true' -> ~{... | M}~)`
  #    - `case is_map(M) of (<'true'> -> ~{... | M}~); (<'false'> -> match_fail({'badmap', M}))`
  #      (in either `'true'`/`'false'` clause order, with optional trailing catch-all)
  #    Only collapses when the map update body is directly a map update on `M`
  #    (with no potentially-failing intermediate `let`s hoisted outside the
  #    `is_map(M)` guard); if intermediate non-pure `let`s appear inside the
  #    guarded branch, returns `:none` so `validate_expr_case` keeps the guard
  #    and preserves exact evaluation and error order.
  defp recognize_map_update_case(node) do
    case_ann = :cerl.get_ann(node)
    scrut = :cerl.case_arg(node)
    clauses = :cerl.case_clauses(node)

    cond do
      :cerl.type(scrut) == :values and :cerl.values_es(scrut) == [] ->
        recognize_empty_scrut_map_update(clauses, case_ann)

      true ->
        recognize_bool_scrut_map_update(unwrap_single_values(scrut), clauses, case_ann)
    end
  end

  defp recognize_empty_scrut_map_update([c1, c2], case_ann) do
    with true <-
           compiler_generated?(case_ann) or
             (clause_compiler_generated?(c1, case_ann) and
                clause_compiler_generated?(c2, case_ann)),
         [] <- :cerl.clause_pats(c1),
         [] <- :cerl.clause_pats(c2) do
      cond do
        match?({:ok, _}, is_map_guard_target(:cerl.clause_guard(c1))) and
          always_true_guard?(:cerl.clause_guard(c2)) and
            match_fail_tag(:cerl.clause_body(c2)) == {:ok, "badmap"} ->
          {:ok, guard_target} = is_map_guard_target(:cerl.clause_guard(c1))
          direct_map_update_on(:cerl.clause_body(c1), guard_target)

        match?({:ok, _}, not_is_map_guard_target(:cerl.clause_guard(c1))) and
          always_true_guard?(:cerl.clause_guard(c2)) and
            match_fail_tag(:cerl.clause_body(c1)) == {:ok, "badmap"} ->
          {:ok, guard_target} = not_is_map_guard_target(:cerl.clause_guard(c1))
          direct_map_update_on(:cerl.clause_body(c2), guard_target)

        true ->
          :none
      end
    else
      _ -> :none
    end
  end

  defp recognize_empty_scrut_map_update(_, _), do: :none

  defp recognize_bool_scrut_map_update(scrut, clauses, case_ann) do
    with {:ok, guard_target} <- is_map_guard_target(scrut),
         {pair, true} <- split_bool_map_update_clauses(clauses, case_ann),
         {c_true, c_false} <- pair,
         true <-
           compiler_generated?(case_ann) or
             (clause_compiler_generated?(c_true, case_ann) and
                clause_compiler_generated?(c_false, case_ann)),
         {:ok, "badmap"} <- match_fail_tag(:cerl.clause_body(c_false)) do
      direct_map_update_on(:cerl.clause_body(c_true), guard_target)
    else
      _ -> :none
    end
  end

  defp split_bool_map_update_clauses(clauses, case_ann) do
    {pair_clauses, ok_tail?} =
      case clauses do
        [a, b] -> {[a, b], true}
        [a, b, c] -> {[a, b], case_clause_fail?(c, case_ann)}
        _ -> {nil, false}
      end

    with true <- ok_tail?,
         [c1, c2] <- pair_clauses,
         [p1] <- :cerl.clause_pats(c1),
         [p2] <- :cerl.clause_pats(c2),
         true <- always_true_guard?(:cerl.clause_guard(c1)),
         true <- always_true_guard?(:cerl.clause_guard(c2)) do
      cond do
        literal_atom?(p1, true) and literal_atom?(p2, false) -> {{c1, c2}, true}
        literal_atom?(p1, false) and literal_atom?(p2, true) -> {{c2, c1}, true}
        true -> {nil, false}
      end
    else
      _ -> {nil, false}
    end
  end

  defp direct_map_update_on(body, guard_target) do
    if :cerl.type(body) == :map and
         same_var_or_literal?(guard_target, :cerl.map_arg(body)) and
         :cerl.map_es(body) != [] and
         Enum.all?(:cerl.map_es(body), fn pair ->
           :cerl.type(pair) == :map_pair and
             pure_term_node?(:cerl.map_pair_key(pair)) and
             pure_term_node?(:cerl.map_pair_val(pair))
         end) do
      {:ok, body}
    else
      :none
    end
  end

  defp is_map_guard_target(node) do
    {inner, env, _} = unwrap_pure_lets(node)
    inner = unwrap_guard_try_expr(inner)
    {inner2, env2, _} = unwrap_pure_lets(inner, env)

    case remote_call_parts(inner2) do
      {:ok, :erlang, :is_map, [arg]} ->
        {:ok, resolve_pure_node(arg, env2)}

      {:ok, :erlang, :"=:=", [a, b]} ->
        a1 = resolve_pure_node(a, env2)
        b1 = resolve_pure_node(b, env2)

        cond do
          literal_atom?(b1, true) -> is_map_guard_target(a1)
          literal_atom?(a1, true) -> is_map_guard_target(b1)
          true -> :none
        end

      _ ->
        :none
    end
  end

  defp not_is_map_guard_target(node) do
    {inner, env, _} = unwrap_pure_lets(node)
    inner = unwrap_guard_try_expr(inner)
    {inner2, env2, _} = unwrap_pure_lets(inner, env)

    case remote_call_parts(inner2) do
      {:ok, :erlang, :not, [arg]} ->
        is_map_guard_target(resolve_pure_node(arg, env2))

      {:ok, :erlang, :"=:=", [a, b]} ->
        a1 = resolve_pure_node(a, env2)
        b1 = resolve_pure_node(b, env2)

        cond do
          literal_atom?(b1, false) -> is_map_guard_target(a1)
          literal_atom?(a1, false) -> is_map_guard_target(b1)
          true -> :none
        end

      _ ->
        :none
    end
  end

  defp unwrap_guard_try_expr(node) do
    if :cerl.type(node) == :try do
      case recognize_guard_try(node) do
        {:ok, _, arg_node} -> arg_node
        :none -> node
      end
    else
      node
    end
  end

  defp same_var_or_literal?(a, b) do
    cond do
      :cerl.type(a) == :var and :cerl.type(b) == :var and not :cerl.is_c_fname(a) and
          not :cerl.is_c_fname(b) ->
        :cerl.var_name(a) == :cerl.var_name(b)

      :cerl.is_literal(a) and :cerl.is_literal(b) ->
        :cerl.concrete(a) == :cerl.concrete(b)

      true ->
        false
    end
  end

  # 3. Compiler-generated error clauses inside case:
  #    - `primop 'match_fail'(...)` in a compiler-generated clause/case/primop
  #    - Elixir `and`/`or` `badbool`: final catch-all clause of a boolean `case`
  #    - Elixir `cond` fallback: `<'false'>` or final catch-all raising `cond_clause`
  #    - Elixir 1.18 struct update fallback: final catch-all raising `badstruct`
  defp recognize_generated_error_clause(clause, idx, pats, guard, body, shapes) do
    c_ann = :cerl.get_ann(clause)
    gen? = clause_compiler_generated?(clause, shapes.case_ann)
    last? = idx == shapes.clause_count

    cond do
      gen? and always_true_guard?(guard) and match?({:ok, _}, match_fail_tag(body)) ->
        match_fail_tag(body)

      gen? and last? and shapes.badbool_shape? and always_true_guard?(guard) and
          badbool_error_clause?(pats, body, shapes.scrut_var) ->
        {:ok, "badbool"}

      gen? and last? and not is_nil(shapes.badstruct_mod) and always_true_guard?(guard) and
          badstruct_error_clause?(pats, body, shapes.badstruct_mod, shapes.scrut_var) ->
        {:ok, "badstruct"}

      always_true_guard?(guard) and
          cond_clause_error_clause?(c_ann, shapes.case_ann, pats, body, shapes.cond_shape?, last?) ->
        {:ok, "cond_clause"}

      true ->
        :none
    end
  end

  defp badbool_case_shape?([c1, c2, c3], 1, case_ann, scrut_var) do
    with [p1] <- :cerl.clause_pats(c1),
         [p2] <- :cerl.clause_pats(c2),
         true <- always_true_guard?(:cerl.clause_guard(c1)),
         true <- always_true_guard?(:cerl.clause_guard(c2)),
         true <- :cerl.is_literal(p1) and :cerl.is_literal(p2),
         b1 = :cerl.concrete(p1),
         b2 = :cerl.concrete(p2),
         true <- b1 in [true, false] and b2 in [true, false] and b1 != b2,
         true <- clause_compiler_generated?(c3, case_ann),
         true <- always_true_guard?(:cerl.clause_guard(c3)) do
      badbool_error_clause?(:cerl.clause_pats(c3), :cerl.clause_body(c3), scrut_var)
    else
      _ -> false
    end
  end

  defp badbool_case_shape?(_, _, _, _), do: false

  defp badbool_error_clause?([pat], body, scrut_var) do
    with true <- :cerl.type(pat) == :var and not :cerl.is_c_fname(pat),
         {inner, env, _} = unwrap_pure_lets(body),
         {:ok, :erlang, :error, [raw_arg]} <- remote_call_parts(inner),
         {:ok, [tag, op, val]} <- tuple_elems_resolved(raw_arg, env),
         true <- literal_atom?(tag, :badbool),
         true <- :cerl.is_literal(op) and :cerl.concrete(op) in [:and, :or],
         allowed = MapSet.new(Enum.reject([:cerl.var_name(pat), scrut_var], &is_nil/1)),
         true <- var_in_set?(val, allowed) do
      true
    else
      _ -> false
    end
  end

  defp badbool_error_clause?(_, _, _), do: false

  defp badstruct_case_mod([c1, c2], 1, case_ann, scrut_var) do
    with [p1] <- :cerl.clause_pats(c1),
         {:ok, struct_mod} <- extract_struct_pat_mod(p1),
         true <- clause_compiler_generated?(c2, case_ann),
         true <- always_true_guard?(:cerl.clause_guard(c2)),
         true <-
           badstruct_error_clause?(
             :cerl.clause_pats(c2),
             :cerl.clause_body(c2),
             struct_mod,
             scrut_var
           ) do
      struct_mod
    else
      _ -> nil
    end
  end

  defp badstruct_case_mod(_, _, _, _), do: nil

  defp extract_struct_pat_mod(pat) do
    map_pat =
      if :cerl.type(pat) == :alias do
        :cerl.alias_pat(pat)
      else
        pat
      end

    if :cerl.type(map_pat) == :map and empty_map_node?(:cerl.map_arg(map_pat)) do
      Enum.find_value(:cerl.map_es(map_pat), :none, fn pair ->
        if :cerl.type(pair) == :map_pair and map_pair_op_tag(pair) == :exact and
             literal_atom?(:cerl.map_pair_key(pair), :__struct__) and
             :cerl.is_literal(:cerl.map_pair_val(pair)) and
             is_atom(:cerl.concrete(:cerl.map_pair_val(pair))) do
          {:ok, :cerl.concrete(:cerl.map_pair_val(pair))}
        else
          nil
        end
      end)
    else
      :none
    end
  end

  defp badstruct_error_clause?([pat], body, expected_mod, scrut_var) do
    with true <- :cerl.type(pat) == :var and not :cerl.is_c_fname(pat),
         {inner, env, _} = unwrap_pure_lets(body),
         {:ok, :erlang, :error, [raw_arg]} <- remote_call_parts(inner),
         {:ok, [tag, mod_arg, val]} <- tuple_elems_resolved(raw_arg, env),
         true <- literal_atom?(tag, :badstruct),
         true <- literal_atom?(mod_arg, expected_mod),
         allowed = MapSet.new(Enum.reject([:cerl.var_name(pat), scrut_var], &is_nil/1)),
         true <- var_in_set?(val, allowed) do
      true
    else
      _ -> false
    end
  end

  defp badstruct_error_clause?(_, _, _, _), do: false

  defp cond_clause_case_shape?([c1, c2], 1) do
    bool_cond =
      with [p1] <- :cerl.clause_pats(c1),
           [p2] <- :cerl.clause_pats(c2),
           true <- always_true_guard?(:cerl.clause_guard(c1)),
           true <- always_true_guard?(:cerl.clause_guard(c2)) do
        (literal_atom?(p1, true) and literal_atom?(p2, false) and
           cond_clause_error_call?(:cerl.clause_body(c2))) or
          (literal_atom?(p1, false) and literal_atom?(p2, true) and
             cond_clause_error_call?(:cerl.clause_body(c1)))
      else
        _ -> false
      end

    truthy_cond =
      with [p1] <- :cerl.clause_pats(c1),
           [p2] <- :cerl.clause_pats(c2),
           true <- :cerl.type(p1) == :var and not :cerl.is_c_fname(p1),
           true <- not always_true_guard?(:cerl.clause_guard(c1)),
           true <- :cerl.type(p2) == :var and not :cerl.is_c_fname(p2),
           true <- always_true_guard?(:cerl.clause_guard(c2)),
           true <- cond_clause_error_call?(:cerl.clause_body(c2)) do
        true
      else
        _ -> false
      end

    bool_cond or truthy_cond
  end

  defp cond_clause_case_shape?(_, _), do: false

  defp cond_clause_error_call?(body) do
    {inner, env, _} = unwrap_pure_lets(body)

    with {:ok, :erlang, :error, [raw_arg]} <- remote_call_parts(inner),
         arg = resolve_pure_node(raw_arg, env),
         true <- literal_atom?(arg, :cond_clause) do
      true
    else
      _ -> false
    end
  end

  defp cond_clause_error_clause?(c_ann, case_ann, [pat], body, cond_shape?, last?) do
    if cond_clause_error_call?(body) do
      cond do
        literal_atom?(pat, false) ->
          cond_shape? or compiler_generated?(c_ann) or compiler_generated?(case_ann) or
            node_compiler_generated?(body)

        :cerl.type(pat) == :var and not :cerl.is_c_fname(pat) ->
          cond_shape? and last?

        true ->
          false
      end
    else
      false
    end
  end

  defp cond_clause_error_clause?(_, _, _, _, _, _), do: false

  defp match_fail_tag(node) do
    {inner, env, _} = unwrap_pure_lets(node)

    if :cerl.type(inner) == :primop and literal_atom?(:cerl.primop_name(inner), :match_fail) do
      case :cerl.primop_args(inner) do
        [raw_arg] ->
          arg = resolve_pure_node(raw_arg, env)

          cond do
            literal_atom?(arg, :if_clause) ->
              {:ok, "if_clause"}

            match?({:ok, [_ | _]}, tuple_elems_resolved(arg, env)) ->
              {:ok, [tag | _]} = tuple_elems_resolved(arg, env)

              if :cerl.is_literal(tag) and
                   :cerl.concrete(tag) in [
                     :function_clause,
                     :case_clause,
                     :badmatch,
                     :badmap,
                     :badkey,
                     :badrecord
                   ] do
                {:ok, Atom.to_string(:cerl.concrete(tag))}
              else
                :none
              end

            true ->
              :none
          end

        _ ->
          :none
      end
    else
      :none
    end
  end

  # Descend only through `let` bindings whose RHS is guaranteed pure and total
  # (never raises an error and never has effects). Never discards or inlines
  # calls, case, seq, primops, or non-empty map updates.
  defp unwrap_pure_lets(node, env \\ %{}, gen? \\ false) do
    node1 = unwrap_single_values(node)
    gen1? = gen? or compiler_generated?(:cerl.get_ann(node1))

    case :cerl.type(node1) do
      :let ->
        vars = :cerl.let_vars(node1)
        rhs = :cerl.let_arg(node1)

        cond do
          length(vars) == 1 and pure_term_node?(rhs) ->
            v = :cerl.var_name(hd(vars))
            resolved = resolve_pure_node(unwrap_single_values(rhs), env)
            unwrap_pure_lets(:cerl.let_body(node1), Map.put(env, v, resolved), gen1?)

          :cerl.type(rhs) == :values and length(:cerl.values_es(rhs)) == length(vars) and
              Enum.all?(:cerl.values_es(rhs), &pure_term_node?/1) ->
            env1 =
              Enum.zip(vars, :cerl.values_es(rhs))
              |> Enum.reduce(env, fn {v_node, e_node}, acc ->
                Map.put(
                  acc,
                  :cerl.var_name(v_node),
                  resolve_pure_node(unwrap_single_values(e_node), env)
                )
              end)

            unwrap_pure_lets(:cerl.let_body(node1), env1, gen1?)

          true ->
            {node1, env, gen1?}
        end

      _ ->
        {node1, env, gen1?}
    end
  end

  defp pure_term_node?(node) do
    case :cerl.type(node) do
      :var ->
        not :cerl.is_c_fname(node)

      :literal ->
        true

      :values ->
        case :cerl.values_es(node) do
          [single] -> pure_term_node?(single)
          _ -> false
        end

      :tuple ->
        Enum.all?(:cerl.tuple_es(node), &pure_term_node?/1)

      :cons ->
        pure_term_node?(:cerl.cons_hd(node)) and pure_term_node?(:cerl.cons_tl(node))

      :map ->
        empty_map_node?(:cerl.map_arg(node)) and
          Enum.all?(:cerl.map_es(node), fn p ->
            :cerl.type(p) == :map_pair and
              map_pair_op_tag(p) == :assoc and
              pure_term_node?(:cerl.map_pair_key(p)) and
              pure_term_node?(:cerl.map_pair_val(p))
          end)

      _ ->
        false
    end
  end

  defp resolve_pure_node(node, env) do
    node1 = unwrap_single_values(node)

    if :cerl.type(node1) == :var and not :cerl.is_c_fname(node1) do
      Map.get(env, :cerl.var_name(node1), node1)
    else
      node1
    end
  end

  defp tuple_elems_resolved(node, env) do
    node1 = resolve_pure_node(node, env)

    cond do
      :cerl.type(node1) == :tuple ->
        {:ok, Enum.map(:cerl.tuple_es(node1), &resolve_pure_node(&1, env))}

      :cerl.is_literal(node1) and is_tuple(:cerl.concrete(node1)) ->
        {:ok, Enum.map(Tuple.to_list(:cerl.concrete(node1)), &:cerl.abstract/1)}

      true ->
        :none
    end
  end

  defp unwrap_single_values(node) do
    if :cerl.type(node) == :values do
      case :cerl.values_es(node) do
        [single] -> unwrap_single_values(single)
        _ -> node
      end
    else
      node
    end
  end

  defp pure_resolves_to_var?(node, expected_var) do
    {inner, env, _} = unwrap_pure_lets(node)
    var_with_name?(resolve_pure_node(inner, env), expected_var)
  end

  defp expand_var_aliases(target_vars, env) do
    Enum.reduce(env, target_vars, fn {k, v}, acc ->
      if var_in_set?(v, target_vars) do
        MapSet.put(acc, k)
      else
        MapSet.delete(acc, k)
      end
    end)
  end

  defp var_in_set?(node, var_set) do
    :cerl.type(node) == :var and not :cerl.is_c_fname(node) and
      MapSet.member?(var_set, :cerl.var_name(node))
  end

  defp always_true_guard?(node) do
    {inner, env, _} = unwrap_pure_lets(node)
    literal_atom?(resolve_pure_node(inner, env), true)
  end

  defp always_false_expr?(node) do
    {inner, env, _} = unwrap_pure_lets(node)
    literal_atom?(resolve_pure_node(inner, env), false)
  end

  defp clause_compiler_generated?(clause, case_ann) do
    compiler_generated?(case_ann) or
      compiler_generated?(:cerl.get_ann(clause)) or
      node_compiler_generated?(:cerl.clause_body(clause))
  end

  defp node_compiler_generated?(node) do
    {inner, _env, gen?} = unwrap_pure_lets(node)
    ann = :cerl.get_ann(inner)
    gen? or compiler_generated?(ann) or eval_failure_ann?(ann)
  end

  defp eval_failure_ann?(ann) when is_list(ann) do
    Enum.any?(ann, &match?({:eval_failure, _}, &1))
  end

  defp eval_failure_ann?(_), do: false

  # -- Low-level cerl & annotation helpers ------------------------------------

  defp remote_call_parts(node) do
    if :cerl.type(node) == :call do
      m = :cerl.call_module(node)
      f = :cerl.call_name(node)

      if :cerl.is_literal(m) and is_atom(:cerl.concrete(m)) and
           :cerl.is_literal(f) and is_atom(:cerl.concrete(f)) do
        {:ok, :cerl.concrete(m), :cerl.concrete(f), :cerl.call_args(node)}
      else
        :none
      end
    else
      :none
    end
  end

  defp literal_atom?(node, atom) do
    :cerl.is_literal(node) and :cerl.concrete(node) === atom
  end

  defp var_with_name?(node, expected) do
    :cerl.type(node) == :var and not :cerl.is_c_fname(node) and :cerl.var_name(node) == expected
  end

  defp empty_map_node?(node) do
    :cerl.is_c_map_empty(node) or (:cerl.is_literal(node) and :cerl.concrete(node) === %{})
  end

  defp map_pair_op_tag(pair) do
    op = :cerl.map_pair_op(pair)
    if :cerl.is_literal(op), do: :cerl.concrete(op), else: nil
  end

  defp validate_i64(n, loc, _ctx) when is_integer(n) and n >= @i64_min and n <= @i64_max do
    {:ok, {:integer, loc, n}}
  end

  defp validate_i64(n, loc, ctx) do
    {:error, refusal(ctx, loc, "integer literal #{n} is outside signed 64-bit range")}
  end

  defp update_loc(ctx, ann) do
    %{ctx | loc: loc_from_ann(ann, ctx.loc)}
  end

  defp loc_from_ann(ann, default_loc) when is_list(ann) do
    {file, raw_file} =
      case file_in_ann(ann) do
        raw when is_binary(raw) -> {display_path(raw), raw}
        nil -> {default_loc.file, default_loc.raw_file}
      end

    {line, col} =
      case line_col_in_ann(ann) do
        {l, c} -> {l, c}
        nil -> {default_loc.line, default_loc.col}
      end

    %{file: file, raw_file: raw_file, line: line, col: col}
  end

  defp loc_from_ann(_, default_loc), do: default_loc

  defp file_in_ann(ann) when is_list(ann) do
    Enum.find_value(ann, fn
      {:file, f} when is_list(f) or is_binary(f) -> to_str(f)
      _ -> nil
    end)
  end

  defp file_in_ann(_), do: nil

  defp line_col_in_ann(ann) when is_list(ann) do
    Enum.find_value(ann, fn
      {l, c} when is_integer(l) and l >= 0 and is_integer(c) and c >= 1 ->
        {l, c}

      l when is_integer(l) and l >= 0 ->
        {l, nil}

      {:line, l} when is_integer(l) and l >= 0 ->
        {l, nil}

      s when is_binary(s) ->
        parse_line_comment(s)

      cs when is_list(cs) ->
        if Enum.all?(cs, &(is_integer(&1) and &1 >= 0 and &1 <= 0x10FFFF)) do
          parse_line_comment(List.to_string(cs))
        end

      _ ->
        nil
    end)
  end

  defp line_col_in_ann(_), do: nil

  defp parse_line_comment(str) do
    case Regex.run(~r/\A\s*%%\s*Line\s+(\d+)\s*\z/, str) do
      [_, digits] -> {String.to_integer(digits), nil}
      _ -> nil
    end
  end

  defp first_loc(node, default_loc) do
    ann = :cerl.get_ann(node)

    case line_col_in_ann(ann) do
      {l, c} when l > 0 ->
        loc = loc_from_ann(ann, default_loc)
        %{loc | line: l, col: c}

      _ ->
        next_default = loc_from_ann(ann, default_loc)

        found =
          Enum.find_value(:cerl.subtrees(node), fn group ->
            Enum.find_value(group, fn child ->
              child_loc = first_loc_only(child, next_default)
              if child_loc, do: child_loc, else: nil
            end)
          end)

        found || next_default
    end
  end

  defp first_loc_only(node, default_loc) do
    ann = :cerl.get_ann(node)

    case line_col_in_ann(ann) do
      {l, c} when l > 0 ->
        loc = loc_from_ann(ann, default_loc)
        %{loc | line: l, col: c}

      _ ->
        next_default = loc_from_ann(ann, default_loc)

        Enum.find_value(:cerl.subtrees(node), fn group ->
          Enum.find_value(group, &first_loc_only(&1, next_default))
        end)
    end
  end

  defp compiler_generated?(ann) when is_list(ann), do: :compiler_generated in ann
  defp compiler_generated?(_), do: false

  # Stdlib `GenServer` source, not a user module whose path happens to end in
  # `lib/gen_server.ex` or `mylib/gen_server.ex`.
  defp gen_server_boilerplate_file?(raw) when is_binary(raw) do
    String.ends_with?(raw, "/lib/elixir/lib/gen_server.ex") or
      raw == "lib/elixir/lib/gen_server.ex" or
      raw == installed_elixir_gen_server_source()
  end

  defp gen_server_boilerplate_file?(_), do: false

  defp installed_elixir_gen_server_source do
    source = GenServer.module_info(:compile)[:source]

    cond do
      is_list(source) -> List.to_string(source)
      is_binary(source) -> source
      true -> nil
    end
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

  defp format_var_name(n) when is_atom(n), do: Atom.to_string(n)
  defp format_var_name(n) when is_integer(n), do: "_#{n}"
  defp format_var_name(other), do: inspect(other)

  defp refusal(ctx, loc, reason) do
    refusal(loc.file, loc.line, ctx.mod, ctx.fn_name, ctx.arity, reason)
  end

  defp refusal(file, line, mod, fn_name, arity, reason) do
    "#{file}:#{line}: #{format_module(mod)}:#{fn_name}/#{arity}: #{reason}"
  end

  defp ir_loc(tuple, default) when is_tuple(tuple) and tuple_size(tuple) >= 2 do
    case elem(tuple, 1) do
      %{file: _, line: _} = loc -> loc
      _ -> default
    end
  end

  defp ir_loc(_, default), do: default

  defp ir_pat_vars(pats) when is_list(pats) do
    Enum.flat_map(pats, &ir_pat_vars/1)
  end

  defp ir_pat_vars({:var, _, name}), do: [name]
  defp ir_pat_vars({:alias, _, v, p}), do: ir_pat_vars(v) ++ ir_pat_vars(p)
  defp ir_pat_vars({:cons, _, h, t}), do: ir_pat_vars(h) ++ ir_pat_vars(t)
  defp ir_pat_vars({:tuple, _, es}), do: ir_pat_vars(es)

  defp ir_pat_vars({:map, _, fs}) do
    Enum.flat_map(fs, fn {:map_field_exact, _, _k, v} -> ir_pat_vars(v) end)
  end

  defp ir_pat_vars(_), do: []

  defp describe_cerl(node) do
    case :cerl.type(node) do
      :var ->
        if :cerl.is_c_fname(node) do
          "#{:cerl.fname_id(node)}/#{:cerl.fname_arity(node)}"
        else
          format_var_name(:cerl.var_name(node))
        end

      :literal ->
        inspect(:cerl.concrete(node))

      other ->
        Atom.to_string(other)
    end
  end

  defp describe_expr({:atom, _, a}), do: inspect(a)
  defp describe_expr({:integer, _, n}), do: Integer.to_string(n)
  defp describe_expr({nil, _}), do: "[]"
  defp describe_expr({:var, _, name}), do: format_var_name(name)

  defp describe_expr({:tuple, _, elems}) do
    "{" <> Enum.map_join(elems, ", ", &describe_expr/1) <> "}"
  end

  defp describe_expr({:map, _, _}), do: "%{...}"
  defp describe_expr({:map, _, _, _}), do: "%{...}"
  defp describe_expr({:cons, _, _, _}), do: "[...]"

  defp describe_expr(tuple) when is_tuple(tuple) and tuple_size(tuple) >= 1,
    do: Atom.to_string(elem(tuple, 0))

  defp describe_expr(other), do: inspect(other)
end
