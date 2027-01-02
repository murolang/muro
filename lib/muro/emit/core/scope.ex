defmodule Muro.Emit.Core.Scope do
  @moduledoc """
  Deterministic pre-validation scope classifier and three-state transitive
  call-graph coverage analyzer for `--backend core`.

  Milestone 1 validates first-order `run` and `run internal` definitions over
  `Nat`, `Unit`, `WBool`, pairs, `Opt`, and first-order `data` (including
  polymorphic data and erased constructor fields), with `let`, `match`,
  calls including recursive and mutually recursive calls, `Abort` (`Empty`
  elimination), and the 9 pinned `Nat` primitives.

  Closures, streams, machine words (`U8`, `U32`, `U64`, `I64`), `String`,
  `Bytes`, `Slice`, `F32`, and tensors are classified deterministically as
  `tested_only` (`core:scope: run <name>: <detail>`) before validation runs.
  Each in-scope `run` is then classified over the call graph as:

    * `:validated` when every transitive callee is in scope, or
    * `:validated_conditional` when it transitively calls one or more
      `tested_only` functions, naming those callees in book order.
  """

  alias Muro.{Ast, Grade, IR, Prelude}
  alias Muro.Emit.{F32Refuse, NatPrim, QuotientRaw}

  @word_labels %{
    u8: "U8",
    u32: "U32",
    u64: "U64",
    i64: "I64"
  }

  @doc """
  Format a `core:scope` reason line for `name`.
  """
  def line(name, detail) when is_binary(name) and is_binary(detail) do
    if String.starts_with?(detail, "core:scope:") do
      detail
    else
      "core:scope: run #{name}: #{detail}"
    end
  end

  @doc """
  Human-readable coverage report line for a function coverage entry.
  """
  def format_coverage_entry(%{name: name, status: :validated}) do
    "#{name}: validated"
  end

  def format_coverage_entry(%{
        name: name,
        status: :validated_conditional,
        tested_callees: callees
      }) do
    "#{name}: validated_conditional (depends on tested_only: #{Enum.join(callees, ", ")})"
  end

  def format_coverage_entry(%{name: name, status: :tested_only, reason: reason}) do
    "#{name}: tested_only (#{reason})"
  end

  @doc """
  Analyze a checked book (`Muro.Load.file/2` output) and return the canonical
  data environment, function table, scope classifications, and three-state
  coverage report.
  """
  def analyze(raw_book) when is_list(raw_book) do
    emit_book =
      raw_book
      |> Prelude.for_emit()
      |> Grade.erase_book()
      |> QuotientRaw.prune_for_ir(closures: false, refuse_f32: true)

    all_specs = IR.spec_defs(emit_book)
    atoms = Ast.atoms(emit_book)

    {data_decls, data_index, out_of_scope_data} =
      classify_data_decls(emit_book, atoms, all_specs)

    {:ok, base_funs_raw, base_skipped_raw} =
      IR.elaborate_partial(emit_book,
        closures: false,
        refuse_f32: true
      )

    {ir_funs_raw, skipped_raw} =
      if Enum.any?(base_skipped_raw, fn {_n, r} -> String.starts_with?(r, "c:unsupported") end) do
        {:ok, ext_funs_raw, ext_skipped_raw} =
          IR.elaborate_partial(emit_book,
            closures: false,
            refuse_f32: true,
            type_params: true,
            opt_payload: true
          )

        base_by_name =
          base_funs_raw
          |> Enum.reject(&Map.get(&1, :generated, false))
          |> Map.new(&{&1.name, &1})

        merged_funs =
          Enum.map(ext_funs_raw, fn f ->
            if Map.get(f, :generated, false) do
              normalize_ir_fun(f)
            else
              Map.get(base_by_name, f.name) || normalize_ir_fun(f)
            end
          end)

        {merged_funs, ext_skipped_raw}
      else
        {base_funs_raw, base_skipped_raw}
      end

    {user_ir_funs, steps} = Enum.split_with(ir_funs_raw, &(not Map.get(&1, :generated, false)))
    ir_by_name0 = Map.new(user_ir_funs, fn f -> {f.name, normalize_ir_fun(f)} end)
    skipped_by_name0 = Map.new(skipped_raw)

    # `Muro.IR` substitutes and drops `run internal` closed machine-word
    # constants (such as `cup` and `lid` in `std:word.muro`) when nothing
    # calls them as functions. Keep every run that `Muro.IR` keeps or skips.
    run_decls =
      Enum.filter(emit_book, fn d ->
        Map.get(d, :kind) != :data and Map.get(d, :mode) == :run and
          is_binary(Map.get(d, :name)) and
          (Map.get(d, :export, true) or Map.has_key?(ir_by_name0, d.name) or
             Map.has_key?(skipped_by_name0, d.name))
      end)

    {dropped_f32, closure_funs} =
      compute_emitted_fallbacks(emit_book, run_decls, ir_by_name0)

    # When `closures: false` skipped a first-order polymorphic match with
    # `c:unsupported` (because `Muro.IR.field_subst` only propagates polymorphic
    # constructor field layouts under `closures: true`), recover the normalized
    # first-order IR function if its elaborated closure-mode IR uses no closures.
    {ir_by_name, skipped_by_name} =
      recover_first_order_poly_ir(ir_by_name0, skipped_by_name0, closure_funs)

    run_name_set = MapSet.new(run_decls, & &1.name)

    prelim_funs =
      run_decls
      |> Enum.with_index()
      |> Enum.map(fn {decl, ir_idx} ->
        analyze_one_run(
          decl,
          ir_idx,
          emit_book,
          all_specs,
          data_index,
          out_of_scope_data,
          ir_by_name,
          closure_funs,
          skipped_by_name,
          run_name_set
        )
      end)

    prelim_by_name = Map.new(prelim_funs, &{&1.name, &1})

    # If an otherwise in-scope function directly calls a tested_only function
    # whose boundary signature has non-live layouts (e.g. returning String or
    # U32, or taking U32), verify boundary layouts. In practice its own AST/IR
    # already mentions that layout, and checking boundary live-ness here makes
    # the invariant explicit.
    settled_funs = settle_boundary_scope(prelim_funs, prelim_by_name)
    settled_by_name = Map.new(settled_funs, &{&1.name, &1})

    book_order_names = Enum.map(settled_funs, & &1.name)

    final_funs =
      Enum.map(settled_funs, fn f ->
        case f.scope do
          {:out_of_scope, reason} ->
            Map.merge(f, %{
              status: :tested_only,
              tested_callees: [],
              reason: reason
            })

          :in_scope ->
            reachable = reachable_callees(f.name, settled_by_name)

            tested_callees =
              Enum.filter(book_order_names, fn cname ->
                MapSet.member?(reachable, cname) and
                  match?({:out_of_scope, _}, Map.fetch!(settled_by_name, cname).scope)
              end)

            if tested_callees == [] do
              Map.merge(f, %{
                status: :validated,
                tested_callees: [],
                reason: nil
              })
            else
              Map.merge(f, %{
                status: :validated_conditional,
                tested_callees: tested_callees,
                reason: nil
              })
            end
        end
      end)

    expected_exports =
      (final_funs
       |> Enum.filter(fn f -> f.export and not MapSet.member?(dropped_f32, f.name) end)
       |> Enum.map(fn f -> {f.ce_name, f.emitted_arity} end)) ++
        [{"module_info", 0}, {"module_info", 1}]

    %{
      raw_book: raw_book,
      emit_book: emit_book,
      atoms: atoms,
      data_decls: data_decls,
      data_index: data_index,
      out_of_scope_data: out_of_scope_data,
      funs: final_funs,
      fun_index: Map.new(final_funs, &{&1.name, &1}),
      steps: Enum.map(steps, &normalize_ir_fun/1),
      expected_exports: expected_exports,
      coverage:
        Enum.map(final_funs, fn f ->
          %{
            name: f.name,
            export: f.export,
            status: f.status,
            tested_callees: f.tested_callees,
            reason: f.reason
          }
        end)
    }
  end

  # -- Data declarations -------------------------------------------------------

  defp classify_data_decls(emit_book, atoms, all_specs) do
    raw_datas =
      Enum.filter(emit_book, fn d ->
        Map.get(d, :kind) == :data and is_binary(Map.get(d, :name))
      end)

    synthetic_atom =
      if atoms != [] and not Enum.any?(raw_datas, &(&1.name == "Atom")) do
        [
          %{
            kind: :data,
            name: "Atom",
            params: [],
            indices: [],
            ctors: Enum.map(atoms, fn a -> %{name: a, type: {:var, "Atom"}} end)
          }
        ]
      else
        []
      end

    all_datas = raw_datas ++ synthetic_atom

    param_meta =
      Map.new(all_datas, fn d ->
        params = Map.get(d, :params, [])

        {positions, tp_env, count} =
          params
          |> Enum.with_index()
          |> Enum.reduce({[], %{}, 0}, fn {{_q, pname, pty}, pos}, {pos_acc, env_acc, idx} ->
            if type_type?(pty) do
              env_acc =
                if is_binary(pname) and pname not in ["", "_"],
                  do: Map.put(env_acc, pname, {:tparam, idx}),
                  else: env_acc

              {pos_acc ++ [pos], env_acc, idx + 1}
            else
              env_acc =
                if is_binary(pname) and pname not in ["", "_"],
                  do: Map.put(env_acc, pname, :value_var),
                  else: env_acc

              {pos_acc, env_acc, idx}
            end
          end)

        {d.name, %{decl: d, nparams: count, tparam_positions: positions, tp_env: tp_env}}
      end)

    # Iteratively prune any data declaration whose constructor fields mention an
    # out-of-scope type or another out-of-scope data declaration.
    {kept_names, out_of_scope_data} =
      fixpoint_data_scope(all_datas, param_meta, all_specs, %{})

    kept_datas = Enum.filter(all_datas, &MapSet.member?(kept_names, &1.name))

    provisional_index =
      kept_datas
      |> Enum.with_index()
      |> Map.new(fn {d, d_idx} ->
        meta = Map.fetch!(param_meta, d.name)

        {d.name,
         %{
           name: d.name,
           d_idx: d_idx,
           nparams: meta.nparams,
           tparam_positions: meta.tparam_positions,
           tp_env: meta.tp_env
         }}
      end)

    data_decls =
      Enum.map(kept_datas, fn d ->
        info = Map.fetch!(provisional_index, d.name)

        ctors =
          d.ctors
          |> Enum.with_index()
          |> Enum.map(fn {c, c_idx} ->
            fields =
              ctor_live_field_layouts(
                c.type,
                info.tp_env,
                all_specs,
                provisional_index,
                out_of_scope_data
              )

            %{
              cname: c.name,
              ce_tag: c.name,
              c_idx: c_idx,
              fields: fields
            }
          end)

        %{
          name: d.name,
          d_idx: info.d_idx,
          nparams: info.nparams,
          tparam_positions: info.tparam_positions,
          ctors: ctors
        }
      end)

    final_index = Map.new(data_decls, &{&1.name, &1})
    {data_decls, final_index, out_of_scope_data}
  end

  defp fixpoint_data_scope(all_datas, param_meta, all_specs, bad_map) do
    kept_set =
      all_datas
      |> Enum.map(& &1.name)
      |> Enum.reject(&Map.has_key?(bad_map, &1))
      |> MapSet.new()

    temp_index =
      all_datas
      |> Enum.filter(&MapSet.member?(kept_set, &1.name))
      |> Enum.with_index()
      |> Map.new(fn {d, idx} ->
        meta = Map.fetch!(param_meta, d.name)

        {d.name,
         %{
           name: d.name,
           d_idx: idx,
           nparams: meta.nparams,
           tparam_positions: meta.tparam_positions
         }}
      end)

    new_bad =
      Enum.reduce(all_datas, bad_map, fn d, acc ->
        if Map.has_key?(acc, d.name) do
          acc
        else
          meta = Map.fetch!(param_meta, d.name)

          cond do
            Map.get(d, :unboxed, false) == true ->
              Map.put(acc, d.name, "unboxed data")

            Map.get(d, :indices, []) != [] ->
              Map.put(acc, d.name, "indexed data")

            d.ctors == [] ->
              Map.put(acc, d.name, "empty data declaration")

            reason =
                Enum.find_value(d.ctors, fn c ->
                  lays =
                      ctor_live_field_layouts(c.type, meta.tp_env, all_specs, temp_index, acc)

                  Enum.find_value(lays, &lay_bad_reason/1)
                end) ->
              Map.put(acc, d.name, reason)

            true ->
              acc
          end
        end
      end)

    if map_size(new_bad) == map_size(bad_map) do
      {kept_set, new_bad}
    else
      fixpoint_data_scope(all_datas, param_meta, all_specs, new_bad)
    end
  end

  defp ctor_live_field_layouts(ty, env, all_specs, data_index, out_of_scope_data) do
    ctor_fields_go(ty, env, all_specs, data_index, out_of_scope_data, [])
  end

  defp ctor_fields_go({:pi, q, dom, x, body}, env, all_specs, data_index, out_of_scope_data, acc) do
    next_env =
      if is_binary(x) and x not in ["", "_"],
        do: Map.put(env, x, :value_var),
        else: env

    if IR.erased_qty?(q) do
      ctor_fields_go(body, next_env, all_specs, data_index, out_of_scope_data, acc)
    else
      lay = type_to_lay(dom, env, all_specs, data_index, out_of_scope_data)
      ctor_fields_go(body, next_env, all_specs, data_index, out_of_scope_data, acc ++ [lay])
    end
  end

  defp ctor_fields_go(_ret, _env, _all_specs, _data_index, _out_of_scope_data, acc), do: acc

  # -- Type AST -> parameterized layout spec -----------------------------------

  @doc false
  def type_to_lay(ast, type_env, all_specs, data_index, out_of_scope_data) do
    whnf_env =
      Map.new(type_env, fn
        {k, {:tparam, idx}} -> {k, {:lay, {:tparam, idx}}}
        {k, _} -> {k, :opaque}
      end)

    case IR.whnf_spec(ast, whnf_env, all_specs) do
      :out_of_fuel ->
        {:other, "non-normalizing spec type"}

      {:bound_lay, {:tparam, idx}, [], _seen, _fuel} ->
        {:tparam, idx}

      {:bound_lay, {:tparam, _idx}, [_ | _], _seen, _fuel} ->
        :opaque

      {:bound_opaque, _name, _args, _seen, _fuel} ->
        :opaque

      {:free, name, args, _seen, _fuel} ->
        cond do
          Map.has_key?(data_index, name) ->
            info = Map.fetch!(data_index, name)

            targs =
              Enum.map(info.tparam_positions, fn pos ->
                case Enum.at(args, pos) do
                  {arg_ast, arg_whnf_env, _arg_seen} ->
                    arg_env = invert_whnf_env(arg_whnf_env)
                    type_arg_to_lay(arg_ast, arg_env, all_specs, data_index, out_of_scope_data)

                  nil ->
                    :opaque
                end
              end)

            {:data, info.d_idx, targs}

          Map.has_key?(out_of_scope_data, name) ->
            {:other, "data #{name} (#{Map.fetch!(out_of_scope_data, name)})"}

          true ->
            :opaque
        end

      {:head, head, head_whnf_env, _args, _seen, _fuel} ->
        head_env = invert_whnf_env(head_whnf_env)
        head_to_lay(head, head_env, all_specs, data_index, out_of_scope_data)
    end
  end

  defp type_arg_to_lay(ast, env, all_specs, data_index, out_of_scope_data) do
    case type_to_lay(ast, env, all_specs, data_index, out_of_scope_data) do
      {:other, _} = bad -> bad
      other -> other
    end
  end

  defp invert_whnf_env(whnf_env) when is_map(whnf_env) do
    Map.new(whnf_env, fn
      {k, {:lay, {:tparam, idx}}} -> {k, {:tparam, idx}}
      {k, _} -> {k, :value_var}
    end)
  end

  defp head_to_lay(:nat, _env, _all_specs, _data_index, _out_of_scope_data), do: :nat
  defp head_to_lay(:unit, _env, _all_specs, _data_index, _out_of_scope_data), do: :unit
  defp head_to_lay(:empty, _env, _all_specs, _data_index, _out_of_scope_data), do: :empty

  defp head_to_lay(:atom, _env, _all_specs, data_index, _out_of_scope_data) do
    case Map.fetch(data_index, "Atom") do
      {:ok, info} -> {:data, info.d_idx, []}
      :error -> {:other, "Atom without literals"}
    end
  end

  defp head_to_lay({:word, :bool, []}, _env, _all_specs, _data_index, _out_of_scope_data),
    do: :wbool

  defp head_to_lay({:word, :opt, [a]}, env, all_specs, data_index, out_of_scope_data) do
    {:opt, type_to_lay(a, env, all_specs, data_index, out_of_scope_data)}
  end

  defp head_to_lay({:word, {:optk, k}, []}, _env, _all_specs, _data_index, _out_of_scope_data) do
    {:other, "machine word #{Map.get(@word_labels, k, to_string(k))}"}
  end

  defp head_to_lay({:word, {:ty, k}, []}, _env, _all_specs, _data_index, _out_of_scope_data)
       when k in [:u8, :u32, :u64] do
    {:other, "machine word #{Map.fetch!(@word_labels, k)}"}
  end

  defp head_to_lay(:i64, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "machine word I64"}

  defp head_to_lay(:f32ty, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "F32"}

  defp head_to_lay(:string, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "String"}

  defp head_to_lay(:bytes, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "bytes or slice"}

  defp head_to_lay(:slice, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "bytes or slice"}

  defp head_to_lay({:stream, _}, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "stream"}

  defp head_to_lay({:nu, _, _}, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "stream"}

  defp head_to_lay({:nu, _}, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "stream"}

  defp head_to_lay({:tensor, _, _}, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "tensor"}

  defp head_to_lay({:bufty, _}, _env, _all_specs, _data_index, _out_of_scope_data),
    do: {:other, "Buf"}

  defp head_to_lay({:prod, a, b}, env, all_specs, data_index, out_of_scope_data) do
    la = type_to_lay(a, env, all_specs, data_index, out_of_scope_data)
    lb = type_to_lay(b, env, all_specs, data_index, out_of_scope_data)
    {:pair, la, lb}
  end

  defp head_to_lay({:pi, q, a, x, b}, env, all_specs, data_index, out_of_scope_data) do
    if IR.erased_qty?(q) do
      if type_type?(a) do
        {:other, "closure"}
      else
        next_env =
          if is_binary(x) and x not in ["", "_"],
            do: Map.put(env, x, :value_var),
            else: env

        type_to_lay(b, next_env, all_specs, data_index, out_of_scope_data)
      end
    else
      {:other, "closure"}
    end
  end

  defp head_to_lay(:typ, _env, _all_specs, _data_index, _out_of_scope_data), do: :opaque

  defp head_to_lay({:idt, _, _, _}, _env, _all_specs, _data_index, _out_of_scope_data),
    do: :opaque

  defp head_to_lay({:pathp, _, _, _, _}, _env, _all_specs, _data_index, _out_of_scope_data),
    do: :opaque

  defp head_to_lay({:trunc, _}, _env, _all_specs, _data_index, _out_of_scope_data), do: :opaque
  defp head_to_lay({:quot, _, _}, _env, _all_specs, _data_index, _out_of_scope_data), do: :opaque
  defp head_to_lay(_other, _env, _all_specs, _data_index, _out_of_scope_data), do: :opaque

  defp lay_bad_reason(:opaque), do: "dependent or higher-kinded type"
  defp lay_bad_reason({:other, reason}), do: reason
  defp lay_bad_reason({:pair, a, b}), do: lay_bad_reason(a) || lay_bad_reason(b)
  defp lay_bad_reason({:opt, a}), do: lay_bad_reason(a)

  defp lay_bad_reason({:data, _d_idx, targs}) when is_list(targs) do
    Enum.find_value(targs, &lay_bad_reason/1)
  end

  defp lay_bad_reason(_), do: nil

  @doc false
  def lay_live?(other), do: lay_live_rec?(other)

  defp lay_live_rec?(:nat), do: true
  defp lay_live_rec?(:unit), do: true
  defp lay_live_rec?(:wbool), do: true
  defp lay_live_rec?(:empty), do: true
  defp lay_live_rec?(:opaque), do: true
  defp lay_live_rec?({:tparam, _}), do: true
  defp lay_live_rec?({:pair, a, b}), do: lay_live_rec?(a) and lay_live_rec?(b)
  defp lay_live_rec?({:opt, a}), do: lay_live_rec?(a)

  defp lay_live_rec?({:data, _d_idx, targs}) when is_list(targs),
    do: Enum.all?(targs, &lay_live_rec?/1)

  defp lay_live_rec?(_), do: false

  # -- Per-function analysis ---------------------------------------------------

  defp compute_emitted_fallbacks(emit_book, run_decls, ir_by_name) do
    case F32Refuse.prepare(emit_book, :elixir) do
      {:ok, kept_book, f32_notes} ->
        dropped = MapSet.new(f32_notes, &elem(&1, 0))

        needs_closure? =
          Enum.any?(run_decls, fn d ->
            not MapSet.member?(dropped, d.name) and not Map.has_key?(ir_by_name, d.name)
          end)

        closure_funs =
          if needs_closure? do
            case IR.elaborate_partial(kept_book, closures: true, refuse_f32: true) do
              {:ok, funs, _skipped} ->
                funs
                |> Enum.reject(&Map.get(&1, :generated, false))
                |> Map.new(&{&1.name, &1})
            end
          else
            %{}
          end

        {dropped, closure_funs}

      {:error, _} ->
        {MapSet.new(), %{}}
    end
  end

  defp recover_first_order_poly_ir(ir_by_name, skipped_by_name, closure_funs) do
    Enum.reduce(skipped_by_name, {ir_by_name, skipped_by_name}, fn {name, reason},
                                                                   {ir_acc, skip_acc} ->
      with true <- is_binary(reason) and String.starts_with?(reason, "c:unsupported"),
           {:ok, cf} <- Map.fetch(closure_funs, name),
           norm = normalize_ir_fun(cf),
           true <- first_order_ir_fun?(norm) do
        {Map.put(ir_acc, name, norm), Map.delete(skip_acc, name)}
      else
        _ -> {ir_acc, skip_acc}
      end
    end)
  end

  defp first_order_ir_fun?(fun) do
    Enum.all?(fun.params, fn {_n, lay, _g} -> not contains_fn_lay?(lay) end) and
      not contains_fn_lay?(fun.ret) and
      not contains_closure_term?(fun.body)
  end

  defp contains_fn_lay?({:fn, _, _}), do: true
  defp contains_fn_lay?({:pair, a, b}), do: contains_fn_lay?(a) or contains_fn_lay?(b)
  defp contains_fn_lay?({:opt, a}), do: contains_fn_lay?(a)

  defp contains_fn_lay?({:data, _d, args}) when is_list(args),
    do: Enum.any?(args, &contains_fn_lay?/1)

  defp contains_fn_lay?(_), do: false

  defp contains_closure_term?({:lam, _, _, _, _}), do: true
  defp contains_closure_term?({:appv, _, _}), do: true

  defp contains_closure_term?(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&contains_closure_term?/1)
  end

  defp contains_closure_term?(l) when is_list(l), do: Enum.any?(l, &contains_closure_term?/1)
  defp contains_closure_term?(_), do: false

  defp live_param_count(params) when is_list(params) do
    Enum.count(params, fn
      {_n, :type, :erased} -> false
      _ -> true
    end)
  end

  @doc false
  def allocate_fresh_name(base, used_set) when is_binary(base) do
    if not MapSet.member?(used_set, base) do
      base
    else
      allocate_fresh_name_idx(base, used_set, 2)
    end
  end

  defp allocate_fresh_name_idx(base, used_set, idx) do
    cand = "#{base}_#{idx}"

    if not MapSet.member?(used_set, cand) do
      cand
    else
      allocate_fresh_name_idx(base, used_set, idx + 1)
    end
  end

  defp analyze_one_run(
         decl,
         ir_idx,
         emit_book,
         all_specs,
         data_index,
         out_of_scope_data,
         ir_by_name,
         closure_funs,
         skipped_by_name,
         run_name_set
       ) do
    name = decl.name
    export = Map.get(decl, :export, true)
    ir_fun = Map.get(ir_by_name, name)
    closure_fun = Map.get(closure_funs, name)

    {ntparams, tparam_names, sig_params, sig_ret, sig_extra_closure?} =
      peel_decl_sig(decl.type, decl.body, all_specs, data_index, out_of_scope_data)

    arity =
      cond do
        ir_fun != nil -> length(ir_fun.params)
        true -> length(sig_params)
      end

    emitted_arity =
      cond do
        ir_fun != nil -> length(ir_fun.params)
        closure_fun != nil -> live_param_count(closure_fun.params)
        true -> arity
      end

    ce_name =
      if name == "module_info" and (arity in [0, 1] or emitted_arity in [0, 1]) do
        allocate_fresh_name("muro__module_info", run_name_set)
      else
        name
      end

    params =
      if ir_fun != nil and length(ir_fun.params) == length(sig_params) do
        Enum.zip(ir_fun.params, sig_params)
        |> Enum.map(fn {{ir_pname, _ir_lay, _g}, {_sp, slay}} -> {ir_pname, slay} end)
      else
        sig_params
      end

    nat_prim = detect_nat_prim(decl, emit_book, data_index)

    direct_callees =
      cond do
        nat_prim != nil ->
          case nat_prim.helper do
            nil -> []
            h -> [h]
          end

        ir_fun != nil ->
          ir_calls(ir_fun.body)
          |> Enum.filter(&MapSet.member?(run_name_set, &1))

        true ->
          ast_calls(decl.body, run_name_set)
      end
      |> Enum.uniq()

    scope =
      classify_run_scope(
        name,
        decl,
        ir_fun,
        Map.get(skipped_by_name, name),
        tparam_names,
        params,
        sig_ret,
        sig_extra_closure?,
        all_specs,
        data_index,
        out_of_scope_data
      )

    %{
      name: name,
      ce_name: ce_name,
      ir_idx: ir_idx,
      export: export,
      decl: decl,
      ntparams: ntparams,
      tparam_names: tparam_names,
      params: params,
      ret: sig_ret,
      arity: arity,
      emitted_arity: emitted_arity,
      ir_fun: ir_fun,
      nat_prim: nat_prim,
      direct_callees: direct_callees,
      scope: scope
    }
  end

  defp peel_decl_sig(ty, body, all_specs, data_index, out_of_scope_data) do
    peel_sig_go(ty, body, %{}, 0, [], [], false, all_specs, data_index, out_of_scope_data)
  end

  defp peel_sig_go(
         {:pi, q, dom, x, b},
         {:lam, q2, _ldom, lname, lbody},
         env,
         tp_idx,
         tp_names,
         params,
         extra_closure?,
         all_specs,
         data_index,
         out_of_scope_data
       ) do
    if IR.erased_qty?(q) or IR.erased_qty?(q2) do
      if type_type?(dom) do
        tp_name =
          cond do
            is_binary(lname) and lname not in ["", "_"] -> lname
            is_binary(x) and x not in ["", "_"] -> x
            true -> "T#{tp_idx}"
          end

        env1 =
          env
          |> put_var_if(x, {:tparam, tp_idx})
          |> put_var_if(lname, {:tparam, tp_idx})

        peel_sig_go(
          b,
          lbody,
          env1,
          tp_idx + 1,
          tp_names ++ [tp_name],
          params,
          extra_closure?,
          all_specs,
          data_index,
          out_of_scope_data
        )
      else
        env1 =
          env
          |> put_var_if(x, :value_var)
          |> put_var_if(lname, :value_var)

        peel_sig_go(
          b,
          lbody,
          env1,
          tp_idx,
          tp_names,
          params,
          extra_closure?,
          all_specs,
          data_index,
          out_of_scope_data
        )
      end
    else
      lay = type_to_lay(dom, env, all_specs, data_index, out_of_scope_data)

      env1 =
        env
        |> put_var_if(x, :value_var)
        |> put_var_if(lname, :value_var)

      peel_sig_go(
        b,
        lbody,
        env1,
        tp_idx,
        tp_names,
        params ++ [{lname, lay}],
        extra_closure?,
        all_specs,
        data_index,
        out_of_scope_data
      )
    end
  end

  defp peel_sig_go(
         {:pi, q, dom, x, b},
         body,
         env,
         tp_idx,
         tp_names,
         params,
         _extra_closure?,
         all_specs,
         data_index,
         out_of_scope_data
       ) do
    if IR.erased_qty?(q) do
      if type_type?(dom) do
        tp_name = if is_binary(x) and x not in ["", "_"], do: x, else: "T#{tp_idx}"
        env1 = put_var_if(env, x, {:tparam, tp_idx})

        peel_sig_go(
          b,
          body,
          env1,
          tp_idx + 1,
          tp_names ++ [tp_name],
          params,
          true,
          all_specs,
          data_index,
          out_of_scope_data
        )
      else
        env1 = put_var_if(env, x, :value_var)

        peel_sig_go(
          b,
          body,
          env1,
          tp_idx,
          tp_names,
          params,
          true,
          all_specs,
          data_index,
          out_of_scope_data
        )
      end
    else
      pname = if is_binary(x) and x not in ["", "_"], do: x, else: "x#{length(params)}"
      lay = type_to_lay(dom, env, all_specs, data_index, out_of_scope_data)
      env1 = put_var_if(env, x, :value_var)

      peel_sig_go(
        b,
        body,
        env1,
        tp_idx,
        tp_names,
        params ++ [{pname, lay}],
        true,
        all_specs,
        data_index,
        out_of_scope_data
      )
    end
  end

  defp peel_sig_go(
         ty,
         body,
         env,
         tp_idx,
         tp_names,
         params,
         extra_closure?,
         all_specs,
         data_index,
         out_of_scope_data
       ) do
    unwrapped = unwrap_body(body)

    extra_closure? =
      extra_closure? or match?({:lam, _, _, _, _}, unwrapped)

    ret = type_to_lay(ty, env, all_specs, data_index, out_of_scope_data)
    {tp_idx, tp_names, params, ret, extra_closure?}
  end

  defp unwrap_body({:ann, e, _}), do: unwrap_body(e)
  defp unwrap_body({:rwt, _, _, _, e}), do: unwrap_body(e)
  defp unwrap_body({:rwt, _, _, e}), do: unwrap_body(e)
  defp unwrap_body(other), do: other

  defp put_var_if(env, name, val) when is_binary(name) and name not in ["", "_"],
    do: Map.put(env, name, val)

  defp put_var_if(env, _name, _val), do: env

  defp detect_nat_prim(decl, emit_book, data_index) do
    case NatPrim.op(decl, emit_book) do
      {:ok, :compare} ->
        case Map.fetch(data_index, "Ordering") do
          {:ok, ord_info} -> %{op: :compare, helper: nil, ord_d_idx: ord_info.d_idx}
          :error -> nil
        end

      {:ok, :times} ->
        %{op: :times, helper: "plus", ord_d_idx: nil}

      {:ok, :quot} ->
        %{op: :quot, helper: "quotGo", ord_d_idx: nil}

      {:ok, :rem} ->
        %{op: :rem, helper: "remGo", ord_d_idx: nil}

      {:ok, op} when op in [:pred, :plus, :max, :min, :minus] ->
        %{op: op, helper: nil, ord_d_idx: nil}

      :error ->
        nil
    end
  end

  defp classify_run_scope(
         name,
         decl,
         ir_fun,
         skip_reason,
         tparam_names,
         params,
         ret,
         extra_closure?,
         all_specs,
         data_index,
         out_of_scope_data
       ) do
    tp_env =
      tparam_names
      |> Enum.with_index()
      |> Map.new(fn {nm, idx} -> {nm, {:tparam, idx}} end)

    ast_reason =
      ast_scope_reason(decl.type, out_of_scope_data) ||
        ast_scope_reason(decl.body, out_of_scope_data)

    sig_reason =
      Enum.find_value(params, fn {_p, lay} -> lay_bad_reason(lay) end) ||
        lay_bad_reason(ret)

    motive_reason =
      ast_motive_scope_reason(
        decl.body,
        tp_env,
        all_specs,
        data_index,
        out_of_scope_data
      )

    ir_reason =
      if ir_fun != nil do
        ir_term_scope_reason(ir_fun.body, out_of_scope_data)
      else
        nil
      end

    cond do
      ast_reason != nil ->
        {:out_of_scope, line(name, ast_reason)}

      sig_reason != nil ->
        {:out_of_scope, line(name, sig_reason)}

      motive_reason != nil ->
        {:out_of_scope, line(name, motive_reason)}

      extra_closure? ->
        {:out_of_scope, line(name, "closure")}

      ir_reason != nil ->
        {:out_of_scope, line(name, ir_reason)}

      skip_reason != nil ->
        {:out_of_scope, line(name, translate_skip_reason(skip_reason))}

      ir_fun == nil ->
        {:out_of_scope, line(name, "unsupported construct")}

      true ->
        :in_scope
    end
  end

  defp ast_motive_scope_reason(term, tp_env, all_specs, data_index, out_of_scope_data) do
    case term do
      {:lam, q, dom, x, body} ->
        if IR.erased_qty?(q) and type_type?(dom) do
          env1 = put_var_if(tp_env, x, {:tparam, next_tparam_idx(tp_env)})
          ast_motive_scope_reason(body, env1, all_specs, data_index, out_of_scope_data)
        else
          env1 = put_var_if(tp_env, x, :value_var)

          ast_motive_scope_reason(dom, tp_env, all_specs, data_index, out_of_scope_data) ||
            ast_motive_scope_reason(body, env1, all_specs, data_index, out_of_scope_data)
        end

      {:pi, q, dom, x, body} ->
        env1 =
          if IR.erased_qty?(q) and type_type?(dom) do
            put_var_if(tp_env, x, {:tparam, next_tparam_idx(tp_env)})
          else
            put_var_if(tp_env, x, :value_var)
          end

        ast_motive_scope_reason(dom, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(body, env1, all_specs, data_index, out_of_scope_data)

      {:letp, e, a, b, body} ->
        env1 = tp_env |> put_var_if(a, :value_var) |> put_var_if(b, :value_var)

        ast_motive_scope_reason(e, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(body, env1, all_specs, data_index, out_of_scope_data)

      {:mnat, e, mx, mot, z, y, s} ->
        check_motive(mot, mx, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(e, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(z, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(
            s,
            put_var_if(tp_env, y, :value_var),
            all_specs,
            data_index,
            out_of_scope_data
          )

      {:memp, e, mx, mot} ->
        check_motive(mot, mx, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(e, tp_env, all_specs, data_index, out_of_scope_data)

      {:munit, e, mx, mot, u} ->
        check_motive(mot, mx, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(e, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(u, tp_env, all_specs, data_index, out_of_scope_data)

      {:matom, e, mx, mot, bs} ->
        check_motive(mot, mx, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(e, tp_env, all_specs, data_index, out_of_scope_data) ||
          Enum.find_value(bs, fn {_n, b} ->
            ast_motive_scope_reason(b, tp_env, all_specs, data_index, out_of_scope_data)
          end)

      {tag, e, mx, mot, bs} when tag in [:mdata, :mwbool, :mopt] ->
        check_motive(mot, mx, tp_env, all_specs, data_index, out_of_scope_data) ||
          ast_motive_scope_reason(e, tp_env, all_specs, data_index, out_of_scope_data) ||
          Enum.find_value(bs, fn {_c, binders, b} ->
            env1 = Enum.reduce(binders, tp_env, &put_var_if(&2, &1, :value_var))
            ast_motive_scope_reason(b, env1, all_specs, data_index, out_of_scope_data)
          end)

      {:rwt, _e, _mx, _mot, b} ->
        ast_motive_scope_reason(b, tp_env, all_specs, data_index, out_of_scope_data)

      {:rwt, _e, _mot, b} ->
        ast_motive_scope_reason(b, tp_env, all_specs, data_index, out_of_scope_data)

      {:ann, e, _ty} ->
        ast_motive_scope_reason(e, tp_env, all_specs, data_index, out_of_scope_data)

      t when is_tuple(t) ->
        t
        |> Tuple.to_list()
        |> Enum.find_value(
          &ast_motive_scope_reason(&1, tp_env, all_specs, data_index, out_of_scope_data)
        )

      l when is_list(l) ->
        Enum.find_value(
          l,
          &ast_motive_scope_reason(&1, tp_env, all_specs, data_index, out_of_scope_data)
        )

      _ ->
        nil
    end
  end

  defp check_motive({:lam, _, _, _, _}, _mx, _tp_env, _all_specs, _data_index, _out_of_scope_data) do
    "dependent or indexed match motive"
  end

  defp check_motive(mot, mx, tp_env, all_specs, data_index, out_of_scope_data) do
    env1 = put_var_if(tp_env, mx, :value_var)
    lay = type_to_lay(mot, env1, all_specs, data_index, out_of_scope_data)
    lay_bad_reason(lay)
  end

  defp next_tparam_idx(tp_env) do
    Enum.count(tp_env, fn {_k, v} -> match?({:tparam, _}, v) end)
  end

  defp translate_skip_reason(reason) when is_binary(reason) do
    cond do
      String.starts_with?(reason, "c:lambda") -> "closure"
      String.starts_with?(reason, "c:poly_partial") -> "closure"
      String.starts_with?(reason, "c:stream") -> "stream"
      String.starts_with?(reason, "c:string") -> "String"
      String.starts_with?(reason, "c:tensor") -> "tensor"
      String.starts_with?(reason, "c:machine") -> "F32"
      true -> reason
    end
  end

  # Surface AST scan catching tensors, F32, streams, strings, bytes/slices,
  # machine word types/ops, and out-of-scope data types even inside erased type
  # arguments or unelaborated bodies.
  defp ast_scope_reason(term, out_of_scope_data) do
    case term do
      {:tensor, _, _} ->
        "tensor"

      other
      when is_tuple(other) and
             elem(other, 0) in [:bufty, :withbuf, :buflen, :bufget, :bufset, :bufswap] ->
        "Buf"

      {:addt, _, _} ->
        "tensor"

      {:packi, _, _} ->
        "tensor"

      :f32ty ->
        "F32"

      {:f32, _, _} ->
        "F32"

      {:stream, _} ->
        "stream"

      {:nu, _, _} ->
        "stream"

      {:nu, _} ->
        "stream"

      {:unf, _, _} ->
        "stream"

      {:ucons, _} ->
        "stream"

      :string ->
        "String"

      {:slit, _} ->
        "String"

      {:scat, _, _} ->
        "String"

      {:slen, _} ->
        "String"

      {:seq, _, _} ->
        "String"

      :bytes ->
        "bytes or slice"

      :slice ->
        "bytes or slice"

      {:blit, _} ->
        "bytes or slice"

      {:bcat, _, _} ->
        "bytes or slice"

      {tag, _} when tag in [:blen, :xlen, :bunc, :sbytes] ->
        "bytes or slice"

      {tag, _, _} when tag in [:beq, :xeq, :bget, :aget, :btil, :baft] ->
        "bytes or slice"

      {:bsub, _, _, _} ->
        "bytes or slice"

      {tag, _, _, _, _} when tag in [:bfold, :afold] ->
        "bytes or slice"

      :i64 ->
        "machine word I64"

      {:toi64, _} ->
        "machine word I64"

      {:addi, _, _} ->
        "machine word I64"

      {:muli, _, _} ->
        "machine word I64"

      {:word, {:ty, k}, _} when k in [:u8, :u32, :u64] ->
        "machine word #{Map.fetch!(@word_labels, k)}"

      {:word, {:optk, k}, _} ->
        "machine word #{Map.get(@word_labels, k, to_string(k))}"

      {:word, {:lit, k, _}, _} ->
        "machine word #{Map.get(@word_labels, k, to_string(k))}"

      {:word, {:of, k}, _} ->
        "machine word #{Map.get(@word_labels, k, to_string(k))}"

      {:word, {:cast, k}, _} ->
        "machine word #{Map.get(@word_labels, k, to_string(k))}"

      {:word, op, args} when op not in [:bool, :opt, true, false, :none, :some] ->
        Enum.find_value(args, &ast_scope_reason(&1, out_of_scope_data)) || "machine word"

      {tag, dname} when tag in [:var, :def] and is_binary(dname) ->
        case Map.fetch(out_of_scope_data, dname) do
          {:ok, detail} -> "data #{dname} (#{detail})"
          :error -> nil
        end

      t when is_tuple(t) ->
        t
        |> Tuple.to_list()
        |> Enum.find_value(&ast_scope_reason(&1, out_of_scope_data))

      l when is_list(l) ->
        Enum.find_value(l, &ast_scope_reason(&1, out_of_scope_data))

      _ ->
        nil
    end
  end

  defp ir_term_scope_reason(tm, out_of_scope_data) do
    case tm do
      {:var, _} ->
        nil

      :ze ->
        nil

      {:nat, _} ->
        nil

      {:su, e} ->
        ir_term_scope_reason(e, out_of_scope_data)

      :tt ->
        nil

      :abort ->
        nil

      {:wrd, _, op, []} when op in [true, false, :none] ->
        nil

      {:wrd, lay, :some, [e]} ->
        ir_lay_scope_reason(lay, out_of_scope_data) ||
          ir_term_scope_reason(e, out_of_scope_data)

      {:wrd, k, _op, _args} ->
        "machine word #{Map.get(@word_labels, k, to_string(k))}"

      {:pair, a, b} ->
        ir_term_scope_reason(a, out_of_scope_data) ||
          ir_term_scope_reason(b, out_of_scope_data)

      {:let, _x, :erased, _g, _rhs, body} ->
        ir_term_scope_reason(body, out_of_scope_data)

      {:let, _x, lay, _g, rhs, body} ->
        ir_lay_scope_reason(lay, out_of_scope_data) ||
          ir_term_scope_reason(rhs, out_of_scope_data) ||
          ir_term_scope_reason(body, out_of_scope_data)

      {:letp, _a, _b, rhs, body} ->
        ir_term_scope_reason(rhs, out_of_scope_data) ||
          ir_term_scope_reason(body, out_of_scope_data)

      {:con, dname, _cname, args} ->
        case Map.fetch(out_of_scope_data, dname) do
          {:ok, detail} -> "data #{dname} (#{detail})"
          :error -> Enum.find_value(args, &ir_term_scope_reason(&1, out_of_scope_data))
        end

      {:call, _fname, args} ->
        Enum.find_value(args, &ir_term_scope_reason(&1, out_of_scope_data))

      {:match, scrut, arms} ->
        ir_term_scope_reason(scrut, out_of_scope_data) ||
          Enum.find_value(arms, fn {:arm, _c, _ns, body} ->
            ir_term_scope_reason(body, out_of_scope_data)
          end)

      {:lam, _, _, _, _} ->
        "closure"

      {:appv, _, _} ->
        "closure"

      {:stream, _, _, _} ->
        "stream"

      {:uncons, _} ->
        "stream"

      {:str, _} ->
        "String"

      {:scat, _, _} ->
        "String"

      {:slen, _} ->
        "String"

      {:seq, _, _} ->
        "String"

      {:f32, _, _} ->
        "F32"

      {:gfold2, _} ->
        "F32"

      other
      when is_tuple(other) and
             elem(other, 0) in [:withbuf, :buflen, :bufget, :bufset, :bufswap] ->
        "Buf"

      other
      when is_tuple(other) and
             elem(other, 0) in [
               :byt,
               :bcat,
               :blen,
               :beq,
               :bsub,
               :bget,
               :bunc,
               :btil,
               :baft,
               :bfold,
               :sbytes
             ] ->
        "bytes or slice"

      other ->
        "unsupported IR construct #{inspect(other)}"
    end
  end

  defp ir_lay_scope_reason(k, _out) when k in [:u8, :u32, :u64, :i64],
    do: "machine word #{Map.fetch!(@word_labels, k)}"

  defp ir_lay_scope_reason(:string, _out), do: "String"
  defp ir_lay_scope_reason(:slice, _out), do: "bytes or slice"
  defp ir_lay_scope_reason(:f32, _out), do: "F32"
  defp ir_lay_scope_reason({:buf, _}, _out), do: "Buf"
  defp ir_lay_scope_reason({:stream, _}, _out), do: "stream"
  defp ir_lay_scope_reason({:fn, _, _}, _out), do: "closure"

  defp ir_lay_scope_reason({:pair, a, b}, out),
    do: ir_lay_scope_reason(a, out) || ir_lay_scope_reason(b, out)

  defp ir_lay_scope_reason({:opt, a}, out), do: ir_lay_scope_reason(a, out)

  defp ir_lay_scope_reason({:data, dname}, out) do
    case Map.fetch(out, dname) do
      {:ok, detail} -> "data #{dname} (#{detail})"
      :error -> nil
    end
  end

  defp ir_lay_scope_reason({:data, dname, args}, out) do
    case Map.fetch(out, dname) do
      {:ok, detail} -> "data #{dname} (#{detail})"
      :error -> Enum.find_value(args, &ir_lay_scope_reason(&1, out))
    end
  end

  defp ir_lay_scope_reason(_, _out), do: nil

  defp settle_boundary_scope(funs, by_name) do
    changed =
      Enum.map(funs, fn f ->
        case f.scope do
          :in_scope ->
            bad_callee =
              Enum.find(f.direct_callees, fn cname ->
                callee = Map.fetch!(by_name, cname)

                not (Enum.all?(callee.params, fn {_p, l} -> lay_live?(l) end) and
                       lay_live?(callee.ret))
              end)

            if bad_callee == nil do
              f
            else
              callee = Map.fetch!(by_name, bad_callee)

              detail =
                case callee.scope do
                  {:out_of_scope, r} -> "callee #{bad_callee} boundary outside scope (#{r})"
                  _ -> "callee #{bad_callee} boundary outside scope"
                end

              %{f | scope: {:out_of_scope, line(f.name, detail)}}
            end

          _ ->
            f
        end
      end)

    if Enum.map(changed, & &1.scope) == Enum.map(funs, & &1.scope) do
      changed
    else
      settle_boundary_scope(changed, Map.new(changed, &{&1.name, &1}))
    end
  end

  defp reachable_callees(root_name, by_name) do
    root = Map.fetch!(by_name, root_name)
    bfs_callees(root.direct_callees, by_name, MapSet.new())
  end

  defp bfs_callees([], _by_name, seen), do: seen

  defp bfs_callees([h | rest], by_name, seen) do
    if MapSet.member?(seen, h) do
      bfs_callees(rest, by_name, seen)
    else
      seen1 = MapSet.put(seen, h)

      more =
        case Map.get(by_name, h) do
          %{scope: :in_scope, direct_callees: dc} -> dc
          _ -> []
        end

      bfs_callees(rest ++ more, by_name, seen1)
    end
  end

  # Strip `{_, :type, :erased}` parameters, `{:targ, _}` call arguments, and
  # 6-tuple `:letp` annotations so every in-scope IR function has the canonical
  # `closures: false` Muro.IR shape.
  defp normalize_ir_fun(fun) do
    params =
      fun.params
      |> Enum.reject(fn
        {_n, :type, :erased} -> true
        _ -> false
      end)
      |> Enum.map(fn
        {n, {:tparam, _}, g} -> {n, :opaque, g}
        other -> other
      end)

    ret =
      case fun.ret do
        {:tparam, _} -> :opaque
        other -> other
      end

    %{fun | params: params, ret: ret, body: normalize_ir_term(fun.body)}
  end

  defp normalize_ir_term({:letp, a, b, _lay, e, body}),
    do: {:letp, a, b, normalize_ir_term(e), normalize_ir_term(body)}

  defp normalize_ir_term({:match, scrut, _kind, arms}) when is_list(arms),
    do: {:match, normalize_ir_term(scrut), normalize_ir_term(arms)}

  defp normalize_ir_term({:call, fname, args}) when is_list(args) do
    live_args =
      args
      |> Enum.reject(&match?({:targ, _}, &1))
      |> Enum.map(&normalize_ir_term/1)

    {:call, fname, live_args}
  end

  defp normalize_ir_term(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&normalize_ir_term/1) |> List.to_tuple()
  end

  defp normalize_ir_term(l) when is_list(l), do: Enum.map(l, &normalize_ir_term/1)
  defp normalize_ir_term(other), do: other

  defp ir_calls({:call, name, args}) do
    [name | Enum.flat_map(args, &ir_calls/1)]
  end

  defp ir_calls(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.flat_map(&ir_calls/1)
  end

  defp ir_calls(l) when is_list(l), do: Enum.flat_map(l, &ir_calls/1)
  defp ir_calls(_), do: []

  defp ast_calls({tag, name}, run_names) when tag in [:var, :def] and is_binary(name) do
    if MapSet.member?(run_names, name), do: [name], else: []
  end

  defp ast_calls(t, run_names) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.flat_map(&ast_calls(&1, run_names))
  end

  defp ast_calls(l, run_names) when is_list(l),
    do: Enum.flat_map(l, &ast_calls(&1, run_names))

  defp ast_calls(_, _run_names), do: []

  defp type_type?(:typ), do: true
  defp type_type?({:ann, t, _}), do: type_type?(t)
  defp type_type?(_), do: false
end
