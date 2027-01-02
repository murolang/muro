defmodule Muro.IR do
  @moduledoc """
  Closed `run` image of a checked book.

  This is the Elixir spelling of `agda/Muro/IR.agda`. Spec, evidence, motives,
  rewrite, and annotation are dropped. Erased λ-arguments are not elaborated.
  An atom is `{:con, "Atom", name, []}` over the names `Muro.Ast.atoms/1`
  collected, in that order. Nothing here builds an atom from a string.

  The named book keeps source binder names. Agda's de Bruijn `Tm` has lost
  them, so the same arm there is `b` plus the context length.

  Layouts: `:nat`, `:unit`, `:opaque`, `:erased`, `{:pair, a, b}`,
  `{:stream, a}`, `{:data, name}`, `:u8`, `:u32`, `:u64`, `:i64`, `:wbool`,
  `{:opt, payload}`, `:string`, `:slice`, `{:buf, :u8 | :u32 | :u64 | :i64}`.
  `{:data, name}` is `dataL`. `:erased` marks the let of
  an erased constructor field (`{:let, x, :erased, :affine, :ze, body}`).
  Emitters match that layout and ignore the payload and the grade. The
  field stays live at `:opaque`, so a use is `Var`. A live parameter is
  `{name, layout, grade}` and a let is `{:let, name, layout, grade, val, body}`.
  `grade` is `:linear`, `:affine`, or `:reuse`, from `Muro.Grade.kernel_qty/1`.
  Erased binders are still dropped and do not appear as live params or lets.
  A word term is `{:wrd, layout, op, args}`.
  An F32 operator is `{:f32, op, args}`. A literal `op` is `{:flit, bits}`.
  Comparisons have layout `:wbool`. The other operators, and the type
  `F32`, have layout `:f32`. The evaluator uses that layout. Emit passes
  `refuse_f32: true`, and a parameter or a result of type `F32` is then
  `c:machine`. The type former as a term is still `c:machine`. Agda
  `layoutOf` refuses both.
  `{:tensor, _, _}`, `addt`, and `packI` elaborate as `c:tensor`.
  `machine_detail: true` together with `closures: true` keeps that
  reason on `{:named, reason, name}`. Otherwise `elaborate/2` reports
  it as `c:machine`, which is what the other backends print.
  A word operation stores its kind there. `wsome` of ordinary data stores
  `{:data, name}`. A pair does not: that image is `c:unsupported`.
  `closures: true` also uses `{:fn, arg, ret}`, `{:lam, name, lay, grade, body}`,
  `{:appv, fun, arg}`, and `{:data, name, args}`. The default image uses
  `{:data, name, args}` only when an argument layout mentions a buffer.
  Any other application stays `{:data, name}`.

  On `closures: true` a function layout has no slot for an erased Π, so a
  value is applied along its type as well as its layout. An argument at
  an erased Π is dropped without being elaborated, and the rest of the
  type sees that Π's binder as the argument.
  """

  alias Muro.{Ast, Grade, Load, Prelude}

  @live_grades [:linear, :affine, :reuse]
  @spec_whnf_fuel 4096
  @f32_dom_budget 8192
  @norm_layout_fuel 1024

  @doc """
  Elaborate every `run` definition in `book`, which is a checked named book
  (`Muro.Load.file/1`, then `Muro.Prelude.for_emit/1`).

  Returns `{:ok, funs}` or `{:error, reason}`. On the default image
  `reason` is `c:lambda: run <name>`, and the same shape for
  `c:machine`, `c:stream`, `c:erased`, and `c:unsupported`. The code
  is the check that failed and `<name>` is that run. With
  `closures: true` a refusal is `{:named, reason, def_name}` and
  `reason` stays the bare code. That path may also record
  `{:data, name, args}`. The default image keeps `{:data, name}`.

  `opts` may set `closures: true`. That path elaborates a lambda as a
  closure instead of `c:lambda`, and a definition with fewer λs than Πs
  is applied to the missing parameters. A string is `{:str, utf8}`,
  `{:scat, a, b}`, `{:slen, a}`, or `{:seq, a, b}` on every image.
  The default, `closures: false`, is the image C, Rust, and Zig emit.
  A `Bytes` or a `Slice` is `:slice` on every image: `{:byt, binary}`,
  `{:bcat, a, b}`, `{:blen, a}`, `{:beq, a, b}`, `{:bsub, s, off, len}`,
  `{:bget, s, i}`, `{:bunc, s}`, `{:btil, s, b}`, `{:baft, s, b}`,
  `{:bfold, step, caps, z, s}` (`Muro.IR.Loop` lowers it for C).
  `strBytes` of a closed string is
  `{:byt, utf8}`. An open `strBytes` is `{:sbytes, s}`. Assembly still
  refuses a string (`c:string`).

  A `run internal` with no parameters whose body is a closed word
  literal is substituted at each empty call. `toU64` of a closed `Nat`
  counts as that literal. The definition is dropped when nothing still
  calls it. An exported run stays a call, so a host can still name it.
  """
  def elaborate(book, opts \\ []) when is_list(book) and is_list(opts) do
    idx = index_book(book)

    st = %{
      book: book,
      datas: idx.datas,
      ctors: idx.ctors,
      defs: idx.defs,
      atoms: Ast.atoms(book),
      all_specs: spec_defs(book),
      has_buf?: book_has_bufty?(book),
      spec_env: %{},
      spec_seen: MapSet.new(),
      spec_fuel: @spec_whnf_fuel,
      closures: Keyword.get(opts, :closures, false),
      refuse_f32: Keyword.get(opts, :refuse_f32, false),
      machine_detail: Keyword.get(opts, :machine_detail, false),
      type_params: Keyword.get(opts, :type_params, false),
      gfold2: Keyword.get(opts, :gfold2, %{}),
      # `wsome` of an `Opt` (including `wnone`) stores `{:opt, :opaque}`.
      # The V emitter fills the payload from the expected type. Other
      # images keep refusing that payload.
      opt_payload: Keyword.get(opts, :opt_payload, false),
      # A data match kind is `{:data, Name}` unless `type_params` is set.
      # V sets `match_args` so a concrete scrutinee layout stays on the
      # kind (`{:data, "List", [:u8]}`) and on a pair open. Other images
      # keep the bare name and the five-element pair open.
      match_args: Keyword.get(opts, :match_args, false),
      total_layout: false
    }

    case elab_runs(st, book, 0) do
      {:ok, funs} -> {:ok, fold_closed_words(funs)}
      err -> err
    end
  end

  @doc false
  # Like `elaborate/2`, but a run whose body will not elaborate is
  # recorded and the walk continues. `k` does not advance on a failure,
  # so a later step index matches a book that does not contain that run.
  # `skipped` is `{name, reason}` in book order. On the default image
  # the reason is the same text `elaborate/2` returns for that run
  # alone. With `closures: true` it is the bare code inside
  # `{:named, reason, def_name}`.
  def elaborate_partial(book, opts \\ []) when is_list(book) and is_list(opts) do
    idx = index_book(book)

    st = %{
      book: book,
      datas: idx.datas,
      ctors: idx.ctors,
      defs: idx.defs,
      atoms: Ast.atoms(book),
      all_specs: spec_defs(book),
      has_buf?: book_has_bufty?(book),
      spec_env: %{},
      spec_seen: MapSet.new(),
      spec_fuel: @spec_whnf_fuel,
      closures: Keyword.get(opts, :closures, false),
      refuse_f32: Keyword.get(opts, :refuse_f32, false),
      machine_detail: Keyword.get(opts, :machine_detail, false),
      type_params: Keyword.get(opts, :type_params, false),
      gfold2: Keyword.get(opts, :gfold2, %{}),
      opt_payload: Keyword.get(opts, :opt_payload, false),
      match_args: Keyword.get(opts, :match_args, false),
      total_layout: false
    }

    {rev, skipped} = elab_partial(st, book, 0, [], [])
    {:ok, fold_closed_words(Enum.reverse(rev)), Enum.reverse(skipped)}
  end

  @doc """
  Check `path` and elaborate its run image.
  """
  def elaborate_file(path) when is_binary(path) do
    with {:ok, book} <- Load.file(path) do
      elaborate(Prelude.for_emit(book))
    end
  end

  # Eight rounds cover a chain of internal aliases. A round that
  # changes nothing drops the literals nothing still calls.
  defp fold_closed_words(funs), do: fold_closed_words(funs, 8)

  defp fold_closed_words(funs, 0), do: drop_closed(funs)

  defp fold_closed_words(funs, n) do
    env = closed_env(funs)

    funs2 =
      if env == %{} do
        funs
      else
        Enum.map(funs, fn f -> %{f | body: subst_closed(f.body, env)} end)
      end

    if funs2 == funs, do: drop_closed(funs), else: fold_closed_words(funs2, n - 1)
  end

  defp drop_closed(funs) do
    env = closed_env(funs)

    if env == %{} do
      funs
    else
      used = called_names(funs)
      Enum.reject(funs, fn f -> Map.has_key?(env, f.name) and f.name not in used end)
    end
  end

  defp closed_env(funs) do
    Enum.reduce(funs, %{}, fn f, acc ->
      case closed_lit(f) do
        nil -> acc
        lit -> Map.put(acc, f.name, lit)
      end
    end)
  end

  defp closed_lit(%{export: false, params: [], body: {:wrd, k, {:lit, k, n}, []}})
       when is_atom(k) and is_integer(n),
       do: {:wrd, k, {:lit, k, n}, []}

  defp closed_lit(%{export: false, params: [], body: {:wrd, k, {:of, k}, [t]}}) when is_atom(k) do
    case Muro.Word.nat_closed(t) do
      {:ok, n} -> {:wrd, k, {:lit, k, Muro.Word.residue(k, n)}, []}
      :error -> nil
    end
  end

  defp closed_lit(_), do: nil

  defp subst_closed({:gfold2, _} = t, _env), do: t

  defp subst_closed({:call, name, []}, env) do
    case Map.fetch(env, name) do
      {:ok, body} -> body
      :error -> {:call, name, []}
    end
  end

  defp subst_closed(t, env) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&subst_closed(&1, env)) |> List.to_tuple()
  end

  defp subst_closed(t, env) when is_list(t), do: Enum.map(t, &subst_closed(&1, env))
  defp subst_closed(t, _env), do: t

  defp called_names(funs) do
    Enum.reduce(funs, MapSet.new(), fn f, acc -> calls_in(f.body, acc) end)
  end

  defp calls_in({:gfold2, _}, acc), do: acc

  defp calls_in({:call, name, args}, acc) do
    Enum.reduce(args, MapSet.put(acc, name), &calls_in/2)
  end

  defp calls_in(t, acc) when is_tuple(t), do: Enum.reduce(Tuple.to_list(t), acc, &calls_in/2)
  defp calls_in(t, acc) when is_list(t), do: Enum.reduce(t, acc, &calls_in/2)
  defp calls_in(_, acc), do: acc

  defp elab_partial(_st, [], _k, funs, skipped), do: {funs, skipped}

  defp elab_partial(st, [d | ds], k, funs, skipped) do
    cond do
      Map.get(d, :kind) == :data ->
        elab_partial(st, ds, k, funs, skipped)

      Map.get(d, :mode) != :run ->
        elab_partial(st, ds, k, funs, skipped)

      true ->
        case Map.fetch(Map.get(st, :gfold2, %{}), d.name) do
          {:ok, plan} ->
            fun = gfold2_ir_fun(plan, st.closures)
            elab_partial(st, ds, k, [fun | funs], skipped)

          :error ->
            case elab_fun(st, d, k) do
              {:ok, {fun, steps, k1}} ->
                elab_partial(st, ds, k1, Enum.reverse(steps) ++ [fun | funs], skipped)

              {:error, reason} ->
                elab_partial(st, ds, k, funs, [{d.name, skip_reason(st, d, reason)} | skipped])
            end
        end
    end
  end

  defp reason_text({:named, reason, _name}) when is_binary(reason), do: reason
  defp reason_text(reason) when is_binary(reason), do: reason
  defp reason_text(other), do: inspect(other)

  # The stored skip line. Closures keep the bare code, because that
  # image's caller prints `{:named, reason, name}` itself. The default
  # image stores the line `elaborate/2` returns.
  defp skip_reason(st, d, reason) do
    case named_closure(st, d, reason) do
      {:named, inner, _name} when is_binary(inner) -> inner
      text when is_binary(text) -> text
      _ -> reason_text(reason)
    end
  end

  @bare_codes ~w(c:lambda c:machine c:stream c:erased c:unsupported c:unboxed c:string)

  @doc false
  # `code: run name` or `code: run name: detail`. A line that already
  # names the run is unchanged. A message that is not one of these
  # codes, including `c:machine in <def> (<op>)`, is unchanged.
  def attach_run(msg, name) when is_binary(msg) and is_binary(name) do
    msg = public_machine(msg)

    cond do
      msg in @bare_codes ->
        "#{msg}: run #{name}"

      true ->
        case String.split(msg, ": ", parts: 2) do
          [code, detail] ->
            cond do
              code in @bare_codes and String.starts_with?(detail, "run ") -> msg
              code in @bare_codes -> "#{code}: run #{name}: #{detail}"
              true -> msg
            end

          _ ->
            msg
        end
    end
  end

  defp elab_runs(_st, [], _k), do: {:ok, []}

  defp elab_runs(st, [d | ds], k) do
    cond do
      Map.get(d, :kind) == :data ->
        elab_runs(st, ds, k)

      Map.get(d, :mode) != :run ->
        elab_runs(st, ds, k)

      true ->
        case Map.fetch(Map.get(st, :gfold2, %{}), d.name) do
          {:ok, plan} ->
            fun = gfold2_ir_fun(plan, st.closures)

            with {:ok, rest} <- elab_runs(st, ds, k) do
              {:ok, [fun | rest]}
            end

          :error ->
            case elab_fun(st, d, k) do
              {:ok, {fun, steps, k1}} ->
                with {:ok, rest} <- elab_runs(st, ds, k1) do
                  {:ok, [fun | steps ++ rest]}
                end

              {:error, reason} ->
                {:error, named_closure(st, d, reason)}
            end
        end
    end
  end

  defp gfold2_ir_fun(plan, closures?) do
    used = Muro.Emit.Gfold2.used_param_ids(plan)

    %{
      name: plan.name,
      export: plan.export,
      params:
        Enum.map(plan.params, fn p ->
          grade =
            if p.grade == :linear and not MapSet.member?(used, p.id) do
              :affine
            else
              p.grade
            end

          {p.name, Muro.Emit.Gfold2.ir_layout(p.lay, closures?), grade}
        end),
      ret: Muro.Emit.Gfold2.ir_layout({:vec, :f32}, closures?),
      body: {:gfold2, plan}
    }
  end

  # A later definition's tagged error passes through `with` above.
  # The closures image keeps `{:named, reason, name}` so its caller can
  # print its own shape. The default image names the run here.
  defp named_closure(%{closures: true} = st, %{name: name}, reason)
       when is_binary(reason) and is_binary(name),
       do: {:named, expose_machine(st, reason), name}

  defp named_closure(st, %{name: name}, reason)
       when is_binary(reason) and is_binary(name),
       do: attach_run(expose_machine(st, reason), name)

  defp named_closure(_st, _d, reason), do: reason

  # Tensor, addt, and packI are `c:tensor` so Bend can say tensor.
  # The other backends keep `c:machine`. `:f32ty` stays `c:machine`.
  defp expose_machine(%{machine_detail: true}, reason), do: reason
  defp expose_machine(_st, reason), do: public_machine(reason)

  defp public_machine("c:tensor"), do: "c:machine"
  defp public_machine(reason), do: reason

  # One λ per Π. An erased Π or an erased λ drops that parameter.
  # Fewer λs than Πs is c:unsupported, unless `closures: true`, which
  # makes those Πs parameters and applies the body to them. A λ left
  # over is elaborated, and a value λ is c:lambda on the default path.
  defp elab_fun(st, %{name: name, type: ty, body: body} = d, k) do
    with {:ok, {params, ctx, inner, ret_lay}} <- peel(st, [], [], ty, body),
         {:ok, e} <- elab(st, inner, ctx, k) do
      {body_tm, k1} = coerce_opt_tm(st, e.tm, e.lay, ret_lay, ctx, e.k, false)

      fun = %{
        name: name,
        export: Map.get(d, :export, true),
        params: params,
        ret: emit_lay(st, ret_lay),
        body: body_tm
      }

      {:ok, {fun, e.steps, k1}}
    end
  end

  defp peel(st, ctx, acc, ty, {:lam, q2, _dom, name, body} = full_body) do
    case whnf_pi(st, ty) do
      {:pi, q, a, x, b, pi_st} ->
        if erased_qty?(q) or erased_qty?(q2) do
          if pi_st.type_params and type_type_in?(pi_st, a) do
            tp = pick_tparam_name(name, x, acc)
            st2 = put_subst(pi_st, x, {:tparam, tp})
            ctx2 = [{:tparam, name, {:tparam, tp}} | ctx]
            peel(st2, ctx2, acc ++ [{tp, :type, :erased}], b, body)
          else
            st2 = del_subst(pi_st, x)
            peel(st2, [{:gone, name} | ctx], acc, b, body)
          end
        else
          with {:ok, lay} <- layout_of(pi_st, a) do
            ir_lay = emit_lay(pi_st, lay)
            st2 = del_subst(pi_st, x)

            peel(
              st2,
              [live(pi_st, name, lay, ir_lay, a) | ctx],
              acc ++ [{name, ir_lay, live_grade(q)}],
              b,
              body
            )
          end
        end

      :not_pi ->
        with {:ok, lay} <- layout_of(st, ty) do
          {:ok, {acc, ctx, full_body, lay}}
        end
    end
  end

  defp peel(%{closures: true} = st, ctx, acc, ty, body) do
    case whnf_pi(st, ty) do
      {:pi, q, a, name, b, pi_st} ->
        if erased_qty?(q) do
          if pi_st.type_params and type_type_in?(pi_st, a) do
            tp = pick_tparam_name(name, name, acc)
            bind = fresh_in(tp, ctx)
            st2 = put_subst(pi_st, name, {:tparam, tp})
            ctx2 = [{:tparam, bind, {:tparam, tp}} | ctx]
            peel(st2, ctx2, acc ++ [{tp, :type, :erased}], b, {:app, body, {:var, bind}})
          else
            st2 = del_subst(pi_st, name)
            peel(st2, [{:gone, name} | ctx], acc, b, {:app, body, {:var, name}})
          end
        else
          with {:ok, lay} <- layout_of(pi_st, a) do
            ir_lay = emit_lay(pi_st, lay)
            bind = if pi_st.type_params, do: fresh_in(name, ctx), else: name
            st2 = del_subst(pi_st, name)

            peel(
              st2,
              [live(pi_st, bind, lay, ir_lay, a) | ctx],
              acc ++ [{bind, ir_lay, live_grade(q)}],
              b,
              {:app, body, {:var, bind}}
            )
          end
        end

      :not_pi ->
        with {:ok, lay} <- layout_of(st, ty) do
          {:ok, {acc, ctx, body, lay}}
        end
    end
  end

  defp peel(st, ctx, acc, ty, body) do
    case whnf_pi(st, ty) do
      {:pi, _, _, _, _, _} ->
        {:error, "c:unsupported"}

      :not_pi ->
        with {:ok, lay} <- layout_of(st, ty) do
          {:ok, {acc, ctx, body, lay}}
        end
    end
  end

  defp whnf_pi(%{refuse_f32: false} = st, ty) do
    case whnf_spec(ty, st.spec_env, st.all_specs, st.spec_seen, st.spec_fuel, st.book) do
      {:head, {:pi, q, a, x, b}, head_env, [], seen1, fuel1} ->
        {:pi, q, a, x, b, %{st | spec_env: head_env, spec_seen: seen1, spec_fuel: fuel1}}

      _ ->
        :not_pi
    end
  end

  defp whnf_pi(st, {:pi, q, a, x, b}), do: {:pi, q, a, x, b, st}
  defp whnf_pi(st, {:ann, t, _}), do: whnf_pi(st, t)
  defp whnf_pi(st, {:rwt, _, _, _, t}), do: whnf_pi(st, t)
  defp whnf_pi(st, {:rwt, _, _, t}), do: whnf_pi(st, t)
  defp whnf_pi(_st, _ty), do: :not_pi

  defp pick_tparam_name(name, x, acc) do
    base =
      cond do
        is_binary(name) and name not in ["", "_"] -> name
        is_binary(x) and x not in ["", "_"] -> x
        true -> "T"
      end

    taken = MapSet.new(acc, &param_name/1)
    fresh_param(base, taken)
  end

  defp fresh_param(base, taken) do
    if MapSet.member?(taken, base), do: fresh_param_n(base, 2, taken), else: base
  end

  defp fresh_param_n(base, n, taken) do
    cand = "#{base}_#{n}"
    if MapSet.member?(taken, cand), do: fresh_param_n(base, n + 1, taken), else: cand
  end

  defp fresh_in(name, ctx) do
    base = if is_binary(name) and name not in ["", "_"], do: name, else: "x"
    fresh(base, ctx)
  end

  defp put_subst(st, name, lay) when is_binary(name) and name != "_" do
    %{st | spec_env: Map.put(st.spec_env, name, {:lay, lay})}
  end

  defp put_subst(st, _name, _lay), do: st

  defp put_val_subst(st, name, term, val_env) when is_binary(name) and name != "_" do
    %{st | spec_env: Map.put(st.spec_env, name, {:val, term, val_env, MapSet.new()})}
  end

  defp put_val_subst(st, _name, _term, _val_env), do: st

  defp put_substs(st, subst) when is_map(subst) and map_size(subst) > 0 do
    env =
      Enum.reduce(subst, st.spec_env, fn {k, v}, acc ->
        if is_binary(k) and k != "_", do: Map.put(acc, k, {:lay, v}), else: acc
      end)

    %{st | spec_env: env}
  end

  defp put_substs(st, _subst), do: st

  defp del_subst(st, name) when is_binary(name) and name != "_" do
    %{st | spec_env: Map.put(st.spec_env, name, :opaque)}
  end

  defp del_subst(st, _name), do: st

  defp del_spec(st, name), do: del_subst(st, name)

  defp del_data_params(st, data) do
    Enum.reduce(Map.get(data, :params, []), st, fn
      {_q, x, _a}, acc -> del_subst(acc, x)
      _, acc -> acc
    end)
  end

  @doc false
  def spec_defs(book) when is_list(book) do
    datas =
      Enum.reduce(book, MapSet.new(), fn d, acc ->
        if Map.get(d, :kind) == :data and is_binary(Map.get(d, :name)),
          do: MapSet.put(acc, d.name),
          else: acc
      end)

    Enum.reduce(book, %{}, fn d, acc ->
      if Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :spec and
           Map.has_key?(d, :body) and not MapSet.member?(datas, d.name) do
        Map.put_new(acc, d.name, d.body)
      else
        acc
      end
    end)
  end

  defp st_for_ctx(st, ctx) do
    env =
      ctx
      |> Enum.reverse()
      |> Enum.reduce(%{}, fn
        {:tparam, name, lay}, acc when is_binary(name) and name != "_" ->
          if st.type_params,
            do: Map.put(acc, name, {:lay, lay}),
            else: Map.put(acc, name, :opaque)

        {:erased_val, name, arg_t, arg_env}, acc when is_binary(name) and name != "_" ->
          if st.refuse_f32,
            do: Map.put(acc, name, :opaque),
            else: Map.put(acc, name, {:val, arg_t, arg_env, MapSet.new()})

        {:live, name, _, _}, acc when is_binary(name) and name != "_" ->
          Map.put(acc, name, :opaque)

        {:live, name, _, _, _}, acc when is_binary(name) and name != "_" ->
          Map.put(acc, name, :opaque)

        {:gone, name}, acc when is_binary(name) and name != "_" ->
          Map.put(acc, name, :opaque)

        _, acc ->
          acc
      end)

    %{st | spec_env: env}
  end

  defp type_type?(:typ), do: true
  defp type_type?({:ann, t, _}), do: type_type?(t)
  defp type_type?(_), do: false

  defp type_type_in?(%{refuse_f32: false} = st, t) do
    case whnf_spec(t, st.spec_env, st.all_specs, st.spec_seen, st.spec_fuel, st.book) do
      {:head, :typ, _env, [], _seen, _fuel} -> true
      _ -> false
    end
  end

  defp type_type_in?(_st, t), do: type_type?(t)

  defp elab(st, t, ctx, k), do: apply(st, t, [], ctx, k)

  # A spine argument keeps the context it was written in. A λ consumes one
  # argument and elaborates its body in the extended context; arguments
  # already on the spine stay in the context they carry.
  defp apply(st, {:app, f, a}, args, ctx, k) do
    apply(st, f, [{a, ctx} | args], ctx, k)
  end

  defp apply(st, {:ann, e, ty}, [], ctx, k) do
    with {:ok, ee} <- apply(st, e, [], ctx, k) do
      case fold_acc_layout(st_for_ctx(st, ctx), ty, ee.lay) do
        {:ok, lay} ->
          {tm1, k1} = coerce_opt_tm(st, ee.tm, ee.lay, lay, ctx, ee.k, false)
          {:ok, %{ee | tm: tm1, lay: lay, k: k1}}

        {:error, _} ->
          {:ok, ee}
      end
    end
  end

  defp apply(st, {:ann, e, _}, args, ctx, k), do: apply(st, e, args, ctx, k)
  defp apply(st, {:rwt, _, _, _, t}, args, ctx, k), do: apply(st, t, args, ctx, k)
  defp apply(st, {:rwt, _, _, t}, args, ctx, k), do: apply(st, t, args, ctx, k)

  defp apply(st, {:lam, q, dom, name, body}, [{arg, actx} | rest], ctx, k) do
    if erased_qty?(q) do
      if st.type_params and type_type_in?(st_for_ctx(st, ctx), dom) do
        with {:ok, arg_lay} <- layout_of(st_for_ctx(st, actx), arg) do
          apply(st, body, rest, [{:tparam, name, arg_lay} | ctx], k)
        end
      else
        arg_env = st_for_ctx(st, actx).spec_env
        apply(st, body, rest, [{:erased_val, name, arg, arg_env} | ctx], k)
      end
    else
      with {:ok, lay} <- layout_of(st_for_ctx(st, ctx), dom),
           {:ok, ae} <- elab(st, arg, actx, k) do
        # A spec alias is opaque under refuse_f32: true. The argument keeps
        # its own layout, so a zero is a Nat and not the erased-field placeholder.
        blay = bind_layout(lay, ae.lay)
        ir_blay = emit_lay(st, blay)
        {val_tm, k1} = coerce_opt_tm(st, ae.tm, ae.lay, blay, actx, ae.k, false)

        with {:ok, be} <- apply(st, body, rest, [live(st, name, blay, ir_blay, dom) | ctx], k1) do
          {:ok,
           %{
             tm: {:let, name, ir_blay, live_grade(q), val_tm, be.tm},
             lay: be.lay,
             raw_lay: be.raw_lay,
             steps: ae.steps ++ be.steps,
             k: be.k
           }}
        end
      end
    end
  end

  defp apply(st, {:var, name}, args, ctx, k), do: apply_name(st, name, args, ctx, k)
  defp apply(st, {:def, name}, args, ctx, k), do: apply_name(st, name, args, ctx, k)
  defp apply(st, {:atom, name}, args, _ctx, k), do: elab_atom(st, name, args, k)

  defp apply(st, t, [], ctx, k), do: elab_form(st, t, ctx, k)

  defp apply(%{closures: true} = st, t, args, ctx, k) when args != [] do
    case bad_head(t) do
      nil ->
        with {:ok, e} <- elab_form(st, t, ctx, k),
             {:ok, be} <- apply_value(st, e.tm, e.lay, match_result_ty(t), args, e.k) do
          {:ok, %{be | steps: e.steps ++ be.steps}}
        end

      reason ->
        {:error, reason}
    end
  end

  defp apply(st, t, args, ctx, k) when args != [] do
    case bad_head(t) do
      nil ->
        case drop_erased_match_args(st, match_result_ty(t), args) do
          {:ok, []} -> elab_form(st, t, ctx, k)
          {:error, reason} -> {:error, reason}
          _ -> {:error, "c:lambda"}
        end

      reason ->
        {:error, reason}
    end
  end

  defp match_result_ty({:mdata, e, mx, mot, _}), do: {mot, %{mx => e}}
  defp match_result_ty({:mnat, e, mx, mot, _, _, _}), do: {mot, %{mx => e}}
  defp match_result_ty({:matom, e, mx, mot, _}), do: {mot, %{mx => e}}
  defp match_result_ty({:memp, e, mx, mot}), do: {mot, %{mx => e}}
  defp match_result_ty({:munit, e, mx, mot, _}), do: {mot, %{mx => e}}
  defp match_result_ty({:mwbool, e, mx, mot, _}), do: {mot, %{mx => e}}
  defp match_result_ty({:mopt, e, mx, mot, _}), do: {mot, %{mx => e}}
  defp match_result_ty(_), do: nil

  defp drop_erased_match_args(_st, _ty, []), do: {:ok, []}

  defp drop_erased_match_args(st, ty, [{arg, _} | rest] = args) do
    case pi_view(ty) do
      {:pi, q, dom, x, b, env} ->
        cond do
          erased_qty?(q) and st.type_params and type_type?(dom) ->
            {:error, "c:poly_partial"}

          erased_qty?(q) ->
            drop_erased_match_args(st, {b, Map.put(env, x, arg)}, rest)

          true ->
            {:ok, args}
        end

      :none ->
        {:ok, args}
    end
  end

  defp bind_layout(:opaque, lay), do: lay

  # The domain of a polymorphic constructor is the uninstantiated
  # `{:data, name}` (`Box A`). The argument may know the instantiation
  # (`Box (Buf U32)` or `PolyBox F32`). Keep that layout so the inner
  # parameter layout is not dropped.
  defp bind_layout({:data, name}, {:data, name, args} = lay) when is_list(args), do: lay

  defp bind_layout(lay, arg), do: join_layout(lay, arg)

  defp apply_name(st, name, [], ctx, k) do
    case lookup(ctx, name) do
      {:live, lay, raw_lay} -> ok_raw({:var, name}, lay, raw_lay, [], k)
      :gone -> {:error, "c:erased"}
      :miss -> global(st, name, [], k)
    end
  end

  defp apply_name(%{closures: true} = st, name, args, ctx, k) when args != [] do
    case lookup(ctx, name) do
      :miss -> global(st, name, args, k)
      :gone -> {:error, "c:erased"}
      {:live, lay, _raw_lay} -> apply_value(st, {:var, name}, lay, lookup_ty(ctx, name), args, k)
    end
  end

  defp apply_name(st, name, args, ctx, k) do
    case lookup(ctx, name) do
      :miss -> global(st, name, args, k)
      _ -> {:error, "c:lambda"}
    end
  end

  defp global(st, name, args, k) do
    cond do
      data = data_of_ctor(st, name) ->
        ctor = Enum.find(data.ctors, &(&1.name == name))
        finish_ctor(st, data, ctor, args, k)

      d = find_def(st, name) ->
        finish_def(st, d, args, k)

      true ->
        {:error, "c:unsupported"}
    end
  end

  defp finish_def(%{closures: true} = st, %{mode: :run, name: name, type: ty}, args, k) do
    if gfold2_f32_call?(st, name) do
      {:error, "c:machine"}
    else
      {call_ty, keep_targs} = gfold2_call_sig(st, name, ty, st.type_params)

      finish_closure(st, st, call_ty, args, k, keep_targs, fn ts, _ls, lay ->
        {{:call, name, ts}, lay}
      end)
    end
  end

  defp finish_def(st, %{mode: :run, name: name, type: ty}, args, k) do
    if gfold2_f32_call?(st, name) do
      {:error, "c:machine"}
    else
      {call_ty, _keep_targs} = gfold2_call_sig(st, name, ty, false)

      with {:ok, {ts, _lays, steps, k1, inst_lay, raw_lay}} <-
             zip_live(st, st, st, call_ty, args, k) do
        ok_raw({:call, name, ts}, inst_lay, emit_lay(st, raw_lay), steps, k1)
      end
    end
  end

  defp finish_def(_st, _d, _args, _k), do: {:error, "c:unsupported"}

  defp gfold2_call_sig(%{gfold2: gfold2}, name, ty, keep_targs)
       when is_map(gfold2) and map_size(gfold2) > 0 do
    case Map.fetch(gfold2, name) do
      {:ok, plan} -> {Muro.Emit.Gfold2.plan_type(plan), false}
      :error -> {ty, keep_targs}
    end
  end

  defp gfold2_call_sig(_st, _name, ty, keep_targs), do: {ty, keep_targs}

  defp gfold2_f32_call?(%{refuse_f32: true, gfold2: gfold2}, name)
       when is_map(gfold2) and map_size(gfold2) > 0 do
    case Map.fetch(gfold2, name) do
      {:ok, plan} -> Enum.any?(plan.params, &(&1.lay == :f32))
      :error -> false
    end
  end

  defp gfold2_f32_call?(_st, _name), do: false

  defp finish_ctor(%{closures: true} = st, data, ctor, args, k) do
    ty_st = del_data_params(st, data)

    finish_closure(st, ty_st, ctor.type, args, k, false, fn ts, ls, _lay ->
      lay =
        if st.type_params,
          do: ctor_result_lay(st, data, ctor, ls),
          else: {:data, data.name}

      {{:con, data.name, ctor.name, ts}, lay}
    end)
  end

  defp finish_ctor(st, data, ctor, args, k) do
    ty_st = del_data_params(st, data)

    with {:ok, {ts, lays, steps, k1, _inst_lay, _raw_lay}} <-
           zip_live(st, ty_st, ty_st, ctor.type, args, k) do
      lay =
        if st.refuse_f32 do
          Muro.IR.Check.con_result_lay(st.book, data.name, ctor.name, lays)
        else
          ctor_result_lay(st, data, ctor, lays)
        end

      raw_lay =
        Muro.IR.Check.con_result_lay(
          st.book,
          data.name,
          ctor.name,
          Enum.map(lays, &emit_lay(st, &1))
        )

      ok_raw({:con, data.name, ctor.name, ts}, lay, raw_lay, steps, k1)
    end
  end

  defp ctor_result_lay(st, data, ctor, arg_lays) do
    tparams =
      Enum.flat_map(Map.get(data, :params, []), fn
        {_q, x, a} when is_binary(x) -> if type_type_in?(st, a), do: [x], else: []
        _ -> []
      end)

    if tparams == [] or arg_lays == [] do
      {:data, data.name}
    else
      tp_set = MapSet.new(tparams)
      tp_env = Map.new(tparams, &{&1, :opaque})

      field_asts =
        ctor.type
        |> telescope()
        |> Enum.reject(fn {q, _a, _x} -> erased_qty?(q) end)
        |> Enum.map(fn {_q, a, _x} -> a end)

      subst =
        field_asts
        |> Enum.zip(arg_lays)
        |> Enum.reduce(%{}, fn {ast, lay}, acc ->
          unify_ctor_arg(st, ast, tp_env, lay, tp_set, acc)
        end)

      if map_size(subst) > 0 do
        full_args =
          Enum.map(Map.get(data, :params, []), fn
            {_q, x, a} when is_binary(x) ->
              if type_type_in?(st, a), do: Map.get(subst, x, :opaque), else: :opaque

            _ ->
              :opaque
          end)

        {:data, data.name, full_args}
      else
        {:data, data.name}
      end
    end
  end

  defp unify_ctor_arg(st, ast, tp_env, lay, tp_set, acc) do
    if st.refuse_f32 do
      unify_ctor_arg_raw(st, ast, lay, tp_set, acc)
    else
      case whnf_spec(ast, tp_env, st.all_specs, MapSet.new(), 256, st.book) do
        {:bound_opaque, x, [], _seen, _fuel} ->
          if MapSet.member?(tp_set, x) and lay not in [:opaque, nil],
            do: Map.put_new(acc, x, lay),
            else: acc

        {:head, {:prod, a, b}, env1, [], _seen, _fuel} ->
          case lay do
            {:pair, la, lb} ->
              acc = unify_ctor_arg(st, a, env1, la, tp_set, acc)
              unify_ctor_arg(st, b, env1, lb, tp_set, acc)

            _ ->
              acc
          end

        {:head, {:word, :opt, [a]}, env1, [], _seen, _fuel} ->
          case lay do
            {:opt, la} -> unify_ctor_arg(st, a, env1, la, tp_set, acc)
            _ -> acc
          end

        {:head, {:pi, q, a, x, b}, env1, [], _seen, _fuel} ->
          case {erased_qty?(q), lay} do
            {true, _} ->
              acc

            {false, {:fn, la, lb}} ->
              acc = unify_ctor_arg(st, a, env1, la, tp_set, acc)
              env2 = if is_binary(x) and x != "_", do: Map.delete(env1, x), else: env1
              unify_ctor_arg(st, b, env2, lb, tp_set, acc)

            _ ->
              acc
          end

        {:free, dname, args, _seen, _fuel} ->
          case lay do
            {:data, ^dname, lays} when is_list(lays) ->
              args
              |> Enum.zip(lays)
              |> Enum.reduce(acc, fn {{a, a_env, _}, l}, acc ->
                unify_ctor_arg(st, a, a_env, l, tp_set, acc)
              end)

            _ ->
              acc
          end

        _ ->
          acc
      end
    end
  end

  defp unify_ctor_arg_raw(_st, {:var, x}, lay, tp_set, acc) do
    if MapSet.member?(tp_set, x) and lay not in [:opaque, nil],
      do: Map.put_new(acc, x, lay),
      else: acc
  end

  defp unify_ctor_arg_raw(st, {:ann, t, _}, lay, tp_set, acc),
    do: unify_ctor_arg_raw(st, t, lay, tp_set, acc)

  defp unify_ctor_arg_raw(st, {:prod, a, b}, {:pair, la, lb}, tp_set, acc) do
    acc = unify_ctor_arg_raw(st, a, la, tp_set, acc)
    unify_ctor_arg_raw(st, b, lb, tp_set, acc)
  end

  defp unify_ctor_arg_raw(st, {:word, :opt, [a]}, {:opt, la}, tp_set, acc),
    do: unify_ctor_arg_raw(st, a, la, tp_set, acc)

  defp unify_ctor_arg_raw(st, {:pi, q, a, _, b}, {:fn, la, lb}, tp_set, acc) do
    if erased_qty?(q) do
      acc
    else
      acc = unify_ctor_arg_raw(st, a, la, tp_set, acc)
      unify_ctor_arg_raw(st, b, lb, tp_set, acc)
    end
  end

  defp unify_ctor_arg_raw(st, {:app, _, _} = t, {:data, dname, lays}, tp_set, acc)
       when is_list(lays) do
    {head, args} = app_spine(t, [])

    case head do
      {:var, ^dname} ->
        args
        |> Enum.zip(lays)
        |> Enum.reduce(acc, fn {a, l}, acc -> unify_ctor_arg_raw(st, a, l, tp_set, acc) end)

      _ ->
        acc
    end
  end

  defp unify_ctor_arg_raw(_st, _ast, _lay, _tp_set, acc), do: acc

  # A saturated call stays `{:call, ...}` or `{:con, ...}`. Fewer live
  # arguments become nested `{:lam, ...}` whose body is that call. Extra
  # arguments apply the result. `consume` already stores arguments in
  # source order. A binder is freshened when it would capture a name
  # already stored in the argument list.
  defp finish_closure(st, ty_st, ty, args, k, keep_targs, pack) do
    with {:ok, consumed} <- consume(st, ty_st, ty, args, keep_targs, k) do
      case consumed do
        {:done, ts, ls, steps, k1, lay} ->
          {tm, lay} = pack.(ts, ls, lay)
          ok(tm, lay, steps, k1)

        {:partial, ts, ls, steps, k1, rest, rest_ty_st} ->
          with {:ok, {tm, lay}} <- wrap_inner(rest_ty_st, ts, ls, rest, pack) do
            ok(tm, lay, steps, k1)
          end

        {:over, ts, ls, steps, k1, lay, ty, extra} ->
          {tm, lay} = pack.(ts, ls, lay)

          with {:ok, be} <- apply_value(st, tm, lay, ty, extra, k1) do
            {:ok, %{be | steps: steps ++ be.steps}}
          end
      end
    end
  end

  # `env` maps each consumed Π binder to its argument, so the type left
  # over for extra arguments sees them (`apply_value/6`). `st` keeps the
  # top-level spec scope for call-site arguments; `ty_st` shadows callee
  # data parameters and Π binders while walking `ty`.
  defp consume(st, ty_st, ty, args, keep_targs, k),
    do: consume(st, ty_st, ty, args, %{}, keep_targs, k)

  defp consume(st, ty_st, {:pi, q, a, x, b}, [{arg, actx} | rest], env, keep_targs, k) do
    if erased_qty?(q) do
      if st.type_params and type_type?(a) do
        with {:ok, arg_lay} <- layout_of(st_for_ctx(st, actx), arg),
             {:ok, consumed} <-
               consume(
                 st,
                 put_subst(ty_st, x, arg_lay),
                 b,
                 rest,
                 Map.put(env, x, arg),
                 keep_targs,
                 k
               ) do
          if keep_targs,
            do: {:ok, push_targ(consumed, {:targ, arg_lay})},
            else: {:ok, consumed}
        end
      else
        consume(st, del_subst(ty_st, x), b, rest, Map.put(env, x, arg), keep_targs, k)
      end
    else
      if ty_st.refuse_f32 and f32_dom?(ty_st, a) do
        {:error, "c:machine"}
      else
        with {:ok, e} <- elab(st, arg, actx, k),
             {:ok, consumed} <-
               consume(
                 st,
                 del_subst(ty_st, x),
                 b,
                 rest,
                 Map.put(env, x, arg),
                 keep_targs,
                 e.k
               ) do
          {:ok, push_arg(consumed, e.tm, e.lay, e.steps)}
        end
      end
    end
  end

  defp consume(_st, ty_st, {:pi, _, _, _, _} = ty, [], _env, _keep_targs, k),
    do: {:ok, {:partial, [], [], [], k, ty, ty_st}}

  defp consume(_st, ty_st, ty, [], _env, _keep_targs, k) do
    with {:ok, lay} <- layout_of(ty_st, ty) do
      {:ok, {:done, [], [], [], k, lay}}
    end
  end

  defp consume(_st, ty_st, ty, args, env, _keep_targs, k) when args != [] do
    with {:ok, lay} <- layout_of(ty_st, ty) do
      {:ok, {:over, [], [], [], k, lay, {ty, env}, args}}
    end
  end

  defp push_arg({:done, ts, ls, steps, k, lay}, tm, alay, more),
    do: {:done, [tm | ts], [alay | ls], more ++ steps, k, lay}

  defp push_arg({:partial, ts, ls, steps, k, rest, ty_st}, tm, alay, more),
    do: {:partial, [tm | ts], [alay | ls], more ++ steps, k, rest, ty_st}

  defp push_arg({:over, ts, ls, steps, k, lay, ty, extra}, tm, alay, more),
    do: {:over, [tm | ts], [alay | ls], more ++ steps, k, lay, ty, extra}

  defp push_targ({:done, ts, ls, steps, k, lay}, tm),
    do: {:done, [tm | ts], ls, steps, k, lay}

  defp push_targ({:partial, ts, ls, steps, k, rest, ty_st}, tm),
    do: {:partial, [tm | ts], ls, steps, k, rest, ty_st}

  defp push_targ({:over, ts, ls, steps, k, lay, ty, extra}, tm),
    do: {:over, [tm | ts], ls, steps, k, lay, ty, extra}

  defp wrap_inner(st, ts, ls, {:pi, q, a, name, b}, pack) do
    if erased_qty?(q) do
      if st.type_params and type_type?(a) do
        {:error, "c:poly_partial"}
      else
        wrap_inner(del_subst(st, name), ts, ls, b, pack)
      end
    else
      with {:ok, lay} <- layout_of(st, a) do
        fresh = freshen(name, ts)

        with {:ok, {body, ret}} <-
               wrap_inner(del_subst(st, name), ts ++ [{:var, fresh}], ls ++ [lay], b, pack) do
          {:ok, {{:lam, fresh, lay, live_grade(q), body}, {:fn, lay, ret}}}
        end
      end
    end
  end

  defp wrap_inner(st, ts, ls, ty, pack) do
    with {:ok, lay} <- layout_of(st, ty) do
      {tm, lay} = pack.(ts, ls, lay)
      {:ok, {tm, lay}}
    end
  end

  defp freshen(name, ts) do
    if occurs_name?(name, ts), do: freshen(name <> "_", ts), else: name
  end

  defp occurs_name?(name, t) when is_tuple(t), do: occurs_name?(name, Tuple.to_list(t))
  defp occurs_name?(name, t) when is_list(t), do: Enum.any?(t, &occurs_name?(name, &1))
  defp occurs_name?(name, name), do: true
  defp occurs_name?(_name, _t), do: false

  # `ty` is the type of `fun` and the arguments its Π binders took, or
  # nil. An argument at an erased Π is dropped and never elaborated: the
  # layout has no slot for it. Any other argument is `Appv` while the
  # layout is `{:fn, _, _}` or `:opaque`. With no Π in view, the layout
  # alone decides and the rest of the type is nil.
  defp apply_value(_st, fun, lay, _ty, [], k), do: ok(fun, lay, [], k)

  defp apply_value(st, fun, lay, ty, [{arg, _} = a | rest], k) do
    case pi_view(ty) do
      {:pi, q, dom, x, b, env} ->
        next = {b, Map.put(env, x, arg)}

        cond do
          erased_qty?(q) and st.type_params and type_type?(dom) ->
            {:error, "c:poly_partial"}

          erased_qty?(q) ->
            apply_value(st, fun, lay, next, rest, k)

          true ->
            apply_live(st, fun, lay, next, a, rest, k)
        end

      :none ->
        apply_live(st, fun, lay, nil, a, rest, k)
    end
  end

  defp apply_live(st, fun, {:fn, _arg, ret}, ty, {arg, actx}, rest, k) do
    with {:ok, ae} <- elab(st, arg, actx, k),
         {:ok, be} <- apply_value(st, {:appv, fun, ae.tm}, ret, ty, rest, ae.k) do
      {:ok, %{be | steps: ae.steps ++ be.steps}}
    end
  end

  defp apply_live(st, fun, :opaque, ty, {arg, actx}, rest, k) do
    with {:ok, ae} <- elab(st, arg, actx, k),
         {:ok, be} <- apply_value(st, {:appv, fun, ae.tm}, :opaque, ty, rest, ae.k) do
      {:ok, %{be | steps: ae.steps ++ be.steps}}
    end
  end

  defp apply_live(_st, _fun, _lay, _ty, _a, _rest, _k), do: {:error, "c:lambda"}

  # The head Π of a type under the arguments its earlier binders took.
  # A binder variable is read as its argument, itself a type with no
  # arguments. Any other head is not a Π here.
  defp pi_view(nil), do: :none
  defp pi_view({t, env}), do: pi_view(t, env)

  defp pi_view({:pi, q, a, x, b}, env), do: {:pi, q, a, x, b, env}
  defp pi_view({:ann, e, _}, env), do: pi_view(e, env)

  defp pi_view({:var, x}, env) do
    case Map.fetch(env, x) do
      {:ok, arg} -> pi_view(arg, %{})
      :error -> :none
    end
  end

  defp pi_view(_t, _env), do: :none

  # An unknown atom is refused before the arity check. A known atom with
  # an argument is an extra constructor argument.
  defp elab_atom(st, name, args, k) do
    cond do
      name not in st.atoms -> {:error, "c:unsupported"}
      args != [] -> {:error, "c:lambda"}
      true -> ok({:con, "Atom", name, []}, {:data, "Atom"}, [], k)
    end
  end

  defp zip_live(st, inst_ty_st, raw_ty_st, ty, args, k) do
    zip_live(st, inst_ty_st, ty, raw_ty_st, ty, args, k)
  end

  defp zip_live(st, inst_ty_st, inst_ty, raw_ty_st, raw_ty, [{arg, actx} | rest], k) do
    case whnf_pi(inst_ty_st, inst_ty) do
      {:pi, q, dom, x, b, inst_pi_st} ->
        {raw_dom, raw_b, raw_pi_st, next_raw_st} =
          if raw_ty == :opaque do
            {:opaque, :opaque, raw_ty_st, raw_ty_st}
          else
            case whnf_pi(raw_ty_st, raw_ty) do
              {:pi, _rq, rdom, rx, rb, r_st} ->
                {rdom, rb, r_st, del_spec(r_st, rx)}

              :not_pi ->
                {:opaque, :opaque, raw_ty_st, raw_ty_st}
            end
          end

        if erased_qty?(q) do
          next_inst_st =
            if st.refuse_f32 do
              del_spec(inst_pi_st, x)
            else
              put_val_subst(inst_pi_st, x, arg, st_for_ctx(st, actx).spec_env)
            end

          zip_live(st, next_inst_st, b, next_raw_st, raw_b, rest, k)
        else
          if inst_pi_st.refuse_f32 and f32_dom?(inst_pi_st, dom) do
            {:error, "c:machine"}
          else
            next_inst_st = del_spec(inst_pi_st, x)

            with {:ok, e} <- elab(st, arg, actx, k),
                 {:ok, inst_dom_lay} <- layout_of(inst_pi_st, dom),
                 {:ok, raw_dom_lay} <-
                   if(raw_dom == :opaque, do: {:ok, :opaque}, else: layout_of(raw_pi_st, raw_dom)) do
              erased_slot? = emit_lay(st, raw_dom_lay) == :opaque
              lay1 = join_layout(e.lay, inst_dom_lay)
              {tm1, ek1} = coerce_opt_tm(st, e.tm, e.lay, lay1, actx, e.k, erased_slot?)

              with {:ok, {ts, lays, steps, k2, ret_inst, ret_raw}} <-
                     zip_live(st, next_inst_st, b, next_raw_st, raw_b, rest, ek1) do
                {:ok, {[tm1 | ts], [lay1 | lays], e.steps ++ steps, k2, ret_inst, ret_raw}}
              end
            end
          end
        end

      :not_pi ->
        {:error, "c:lambda"}
    end
  end

  defp zip_live(_st, inst_ty_st, inst_ty, raw_ty_st, raw_ty, [], k) do
    case whnf_pi(inst_ty_st, inst_ty) do
      {:pi, _, _, _, _, _} ->
        {:error, "c:lambda"}

      :not_pi ->
        with {:ok, inst_lay} <- layout_of(inst_ty_st, inst_ty),
             {:ok, raw_lay} <-
               if(raw_ty == :opaque, do: {:ok, :opaque}, else: layout_of(raw_ty_st, raw_ty)) do
          {:ok, {[], [], [], k, inst_lay, raw_lay}}
        end
    end
  end

  @doc false
  # Capture-avoiding weak-head normal form for type expressions.
  # Local binders live in `env` (`:opaque`, `{:lay, lay}`, or
  # `{:val, term, val_env, val_seen}`). Unfolding a top-level spec from
  # `all_specs` resets the local `env` to `%{}` so top-level spec bodies
  # never capture local binders, while applied arguments keep their own
  # call-site lexical environments. Returns `:out_of_fuel` when fuel
  # reaches 0 on a reducible head.
  def whnf_spec(
        term,
        env,
        all_specs,
        seen \\ MapSet.new(),
        fuel \\ @spec_whnf_fuel,
        book \\ []
      ) do
    whnf_app(term, env, [], all_specs, seen, fuel, book)
  end

  defp whnf_app({:ann, t, _}, env, args, all_specs, seen, fuel, book),
    do: whnf_app(t, env, args, all_specs, seen, fuel, book)

  defp whnf_app({:rwt, _, _, _, t}, env, args, all_specs, seen, fuel, book),
    do: whnf_app(t, env, args, all_specs, seen, fuel, book)

  defp whnf_app({:rwt, _, _, t}, env, args, all_specs, seen, fuel, book),
    do: whnf_app(t, env, args, all_specs, seen, fuel, book)

  defp whnf_app({:app, f, a}, env, args, all_specs, seen, fuel, book) do
    whnf_app(f, env, [{a, env, seen} | args], all_specs, seen, fuel, book)
  end

  defp whnf_app(
         {:lam, _q, _dom, x, body},
         env,
         [{arg_t, arg_env, arg_seen} | rest],
         all_specs,
         seen,
         fuel,
         book
       ) do
    if fuel > 0 do
      next_env =
        if is_binary(x) and x != "_",
          do: Map.put(env, x, {:val, arg_t, arg_env, arg_seen}),
          else: env

      whnf_app(body, next_env, rest, all_specs, seen, fuel - 1, book)
    else
      :out_of_fuel
    end
  end

  defp whnf_app({:def, name}, _env, args, all_specs, seen, fuel, book) do
    whnf_global(name, args, all_specs, seen, fuel, book)
  end

  defp whnf_app({:var, name}, env, args, all_specs, seen, fuel, book) do
    case Map.fetch(env, name) do
      {:ok, {:val, val_t, val_env, val_seen}} ->
        if fuel > 0 do
          whnf_app(val_t, val_env, args, all_specs, val_seen, fuel - 1, book)
        else
          :out_of_fuel
        end

      {:ok, {:lay, lay}} ->
        {:bound_lay, lay, args, seen, fuel}

      {:ok, :opaque} ->
        {:bound_opaque, name, args, seen, fuel}

      :error ->
        whnf_global(name, args, all_specs, seen, fuel, book)
    end
  end

  defp whnf_app({:letp, e, a, b, body} = head, env, args, all_specs, seen, fuel, book) do
    if fuel <= 0 do
      :out_of_fuel
    else
      case whnf_app(e, env, [], all_specs, seen, fuel - 1, book) do
        :out_of_fuel ->
          :out_of_fuel

        {:head, {:pair, u, v}, p_env, [], p_seen, fuel1} ->
          env1 =
            env
            |> put_whnf_val(a, {u, p_env, p_seen})
            |> put_whnf_val(b, {v, p_env, p_seen})

          whnf_app(body, env1, args, all_specs, MapSet.new(), fuel1, book)

        {_, _, _, _, fuel1} ->
          {:head, head, env, args, seen, fuel1}

        {_, _, _, _, _, fuel1} ->
          {:head, head, env, args, seen, fuel1}
      end
    end
  end

  defp whnf_app({:munit, e, _mx, _mot, u} = head, env, args, all_specs, seen, fuel, book) do
    if fuel <= 0 do
      :out_of_fuel
    else
      case whnf_app(e, env, [], all_specs, seen, fuel - 1, book) do
        :out_of_fuel ->
          :out_of_fuel

        {:head, :one, _e_env, [], _e_seen, fuel1} ->
          whnf_app(u, env, args, all_specs, MapSet.new(), fuel1, book)

        res ->
          {:head, head, env, args, seen, whnf_rem_fuel(res, fuel - 1)}
      end
    end
  end

  defp whnf_app({:mnat, e, _mx, _mot, z, y, s} = head, env, args, all_specs, seen, fuel, book) do
    if fuel <= 0 do
      :out_of_fuel
    else
      case whnf_app(e, env, [], all_specs, seen, fuel - 1, book) do
        :out_of_fuel ->
          :out_of_fuel

        {:head, :ze, _e_env, [], _e_seen, fuel1} ->
          whnf_app(z, env, args, all_specs, MapSet.new(), fuel1, book)

        {:head, {:nat, 0}, _e_env, [], _e_seen, fuel1} ->
          whnf_app(z, env, args, all_specs, MapSet.new(), fuel1, book)

        {:head, {:su, p}, p_env, [], p_seen, fuel1} ->
          whnf_app(
            s,
            put_whnf_val(env, y, {p, p_env, p_seen}),
            args,
            all_specs,
            MapSet.new(),
            fuel1,
            book
          )

        {:head, {:nat, n}, _e_env, [], p_seen, fuel1} when is_integer(n) and n > 0 ->
          whnf_app(
            s,
            put_whnf_val(env, y, {{:nat, n - 1}, %{}, p_seen}),
            args,
            all_specs,
            MapSet.new(),
            fuel1,
            book
          )

        res ->
          {:head, head, env, args, seen, whnf_rem_fuel(res, fuel - 1)}
      end
    end
  end

  defp whnf_app(
         {:mwbool, e, _mx, _mot, [{"wtrue", [], t}, {"wfalse", [], f}]} = head,
         env,
         args,
         all_specs,
         seen,
         fuel,
         book
       ) do
    if fuel <= 0 do
      :out_of_fuel
    else
      case whnf_app(e, env, [], all_specs, seen, fuel - 1, book) do
        :out_of_fuel ->
          :out_of_fuel

        {:head, {:word, true, []}, _e_env, [], _e_seen, fuel1} ->
          whnf_app(t, env, args, all_specs, MapSet.new(), fuel1, book)

        {:head, {:word, false, []}, _e_env, [], _e_seen, fuel1} ->
          whnf_app(f, env, args, all_specs, MapSet.new(), fuel1, book)

        res ->
          {:head, head, env, args, seen, whnf_rem_fuel(res, fuel - 1)}
      end
    end
  end

  defp whnf_app(
         {:mopt, e, _mx, _mot, [{"wsome", [y], s}, {"wnone", [], n}]} = head,
         env,
         args,
         all_specs,
         seen,
         fuel,
         book
       ) do
    if fuel <= 0 do
      :out_of_fuel
    else
      case whnf_app(e, env, [], all_specs, seen, fuel - 1, book) do
        :out_of_fuel ->
          :out_of_fuel

        {:head, {:word, :some, [v]}, v_env, [], v_seen, fuel1} ->
          whnf_app(
            s,
            put_whnf_val(env, y, {v, v_env, v_seen}),
            args,
            all_specs,
            MapSet.new(),
            fuel1,
            book
          )

        {:head, {:word, :none, []}, _e_env, [], _e_seen, fuel1} ->
          whnf_app(n, env, args, all_specs, MapSet.new(), fuel1, book)

        res ->
          {:head, head, env, args, seen, whnf_rem_fuel(res, fuel - 1)}
      end
    end
  end

  defp whnf_app({:matom, e, _mx, _mot, bs} = head, env, args, all_specs, seen, fuel, book) do
    if fuel <= 0 do
      :out_of_fuel
    else
      case whnf_app(e, env, [], all_specs, seen, fuel - 1, book) do
        :out_of_fuel ->
          :out_of_fuel

        {:head, {:atom, aname}, _e_env, [], _e_seen, fuel1} ->
          case Enum.find(bs, fn {n, _} -> n == aname end) do
            {^aname, body} -> whnf_app(body, env, args, all_specs, MapSet.new(), fuel1, book)
            _ -> {:head, head, env, args, seen, fuel1}
          end

        res ->
          {:head, head, env, args, seen, whnf_rem_fuel(res, fuel - 1)}
      end
    end
  end

  defp whnf_app({:mdata, e, _mx, _mot, bs} = head, env, args, all_specs, seen, fuel, book) do
    if fuel <= 0 do
      :out_of_fuel
    else
      case whnf_app(e, env, [], all_specs, seen, fuel - 1, book) do
        :out_of_fuel ->
          :out_of_fuel

        {:free, cname, cargs, _c_seen, fuel1} when is_list(book) and book != [] ->
          if data_of_ctor(book, cname) != nil do
            case Enum.find(bs, fn {cn, bnd, _} -> cn == cname and length(bnd) == length(cargs) end) do
              {^cname, binders, body} ->
                env1 =
                  binders
                  |> Enum.zip(cargs)
                  |> Enum.reduce(env, fn {b, clos}, acc -> put_whnf_val(acc, b, clos) end)

                whnf_app(body, env1, args, all_specs, MapSet.new(), fuel1, book)

              _ ->
                {:head, head, env, args, seen, fuel1}
            end
          else
            {:head, head, env, args, seen, fuel1}
          end

        res ->
          {:head, head, env, args, seen, whnf_rem_fuel(res, fuel - 1)}
      end
    end
  end

  defp whnf_app(head, env, args, _all_specs, seen, fuel, _book) do
    {:head, head, env, args, seen, fuel}
  end

  defp whnf_global(name, args, all_specs, seen, fuel, book) do
    cond do
      MapSet.member?(seen, name) ->
        {:free, name, args, seen, fuel}

      Map.has_key?(all_specs, name) ->
        if fuel > 0 do
          body = Map.fetch!(all_specs, name)
          whnf_app(body, %{}, args, all_specs, MapSet.put(seen, name), fuel - 1, book)
        else
          :out_of_fuel
        end

      is_list(book) and book != [] and not data?(book, name) ->
        case find_non_spec_def_body(book, name) do
          {:ok, body} ->
            if fuel > 0 do
              whnf_app(body, %{}, args, all_specs, MapSet.put(seen, name), fuel - 1, book)
            else
              :out_of_fuel
            end

          :error ->
            {:free, name, args, seen, fuel}
        end

      true ->
        {:free, name, args, seen, fuel}
    end
  end

  defp find_non_spec_def_body(book, name) do
    Enum.find_value(book, :error, fn d ->
      if Map.get(d, :kind, :def) == :def and Map.get(d, :name) == name and
           Map.get(d, :mode) in [:run, :evidence] and Map.has_key?(d, :body) do
        {:ok, d.body}
      end
    end)
  end

  defp put_whnf_val(env, x, {t, t_env, t_seen}) when is_binary(x) and x != "_",
    do: Map.put(env, x, {:val, t, t_env, t_seen})

  defp put_whnf_val(env, _x, _clos), do: env

  defp whnf_rem_fuel({_, _, _, _, rem}, _default) when is_integer(rem), do: rem
  defp whnf_rem_fuel({_, _, _, _, _, rem}, _default) when is_integer(rem), do: rem
  defp whnf_rem_fuel(_, default), do: default

  @doc false
  def whnf_is_f32?(
        term,
        env,
        all_specs,
        seen \\ MapSet.new(),
        fuel \\ @spec_whnf_fuel,
        book \\ []
      ) do
    case whnf_spec(term, env, all_specs, seen, fuel, book) do
      {:head, :f32ty, _env, [], _seen, _fuel} -> true
      {:bound_lay, :f32, [], _seen, _fuel} -> true
      _ -> false
    end
  end

  @doc false
  def gfold2_alias_kind(term, book, all_specs, env, seen \\ MapSet.new(), fuel \\ @spec_whnf_fuel) do
    case whnf_spec(term, env, all_specs, seen, fuel, book) do
      {:head, :nat, _env, [], _seen, _fuel} ->
        {:ok, :nat}

      {:head, {:word, {:ty, k}, []}, _env, [], _seen, _fuel} when k in [:u8, :u32, :u64] ->
        {:ok, k}

      {:head, :i64, _env, [], _seen, _fuel} ->
        {:ok, :i64}

      {:head, {:word, :bool, []}, _env, [], _seen, _fuel} ->
        {:ok, :wbool}

      {:free, "Vec", [{elem_t, elem_env, elem_seen}, _len], _seen, rem_fuel} ->
        if data?(book, "Vec") and
             whnf_is_f32?(elem_t, elem_env, all_specs, elem_seen, rem_fuel, book) do
          {:ok, {:vec, :f32}}
        else
          :none
        end

      _ ->
        :none
    end
  end

  @doc false
  def gfold2_alias_ast(term, book, all_specs, env) do
    case gfold2_alias_kind(term, book, all_specs, env) do
      {:ok, :nat} -> {:ok, :nat}
      {:ok, k} when k in [:u8, :u32, :u64] -> {:ok, {:word, {:ty, k}, []}}
      {:ok, :i64} -> {:ok, :i64}
      {:ok, :wbool} -> {:ok, {:word, :bool, []}}
      {:ok, {:vec, :f32}} -> {:ok, {:app, {:app, {:var, "Vec"}, :f32ty}, :ze}}
      :none -> :none
    end
  end

  defp gfold2_alias_layout(term, book, all_specs, env, closures?) do
    case gfold2_alias_kind(term, book, all_specs, env) do
      {:ok, {:vec, :f32}} -> {:ok, Muro.Emit.Gfold2.ir_layout({:vec, :f32}, closures?)}
      {:ok, scalar} -> {:ok, scalar}
      :none -> :none
    end
  end

  defp f32_dom?(st, t) do
    case f32_dom_in?(st, t, st.spec_env, MapSet.new(), @f32_dom_budget, MapSet.new()) do
      :f32 -> true
      :out_of_fuel -> true
      {:clean, _budget, _memo, _cycle?} -> false
    end
  end

  defp f32_dom_key({:def, name}, _env), do: {:global, name}

  defp f32_dom_key({:var, name}, env) do
    case Map.fetch(env, name) do
      {:ok, binding} -> {:local, name, binding}
      :error -> {:global, name}
    end
  end

  defp f32_dom_key(t, env), do: {t, env}

  defp f32_dom_in?(_st, _t, _env, _seen, budget, _memo) when budget <= 0, do: :out_of_fuel

  defp f32_dom_in?(st, t, env, seen, budget, memo) do
    key = f32_dom_key(t, env)

    if MapSet.member?(memo, key) do
      {:clean, budget - 1, memo, false}
    else
      case whnf_spec(t, env, st.all_specs, seen, budget - 1, st.book) do
        :out_of_fuel ->
          :out_of_fuel

        {:bound_lay, lay, _args, _seen, rem} ->
          if lay_has_f32?(lay, st.closures) do
            :f32
          else
            {:clean, rem, MapSet.put(memo, key), false}
          end

        {:bound_opaque, _name, _args, _seen, rem} ->
          {:clean, rem, MapSet.put(memo, key), false}

        {:free, name, _args, res_seen, rem} ->
          cycle? = MapSet.member?(res_seen, name) and Map.has_key?(st.all_specs, name)
          memo1 = if cycle?, do: memo, else: MapSet.put(memo, key)
          {:clean, rem, memo1, cycle?}

        {:head, head, head_env, _args, head_seen, rem} ->
          case f32_dom_head(st, head, head_env, head_seen, rem, memo) do
            {:clean, rem1, memo1, false} ->
              {:clean, rem1, MapSet.put(memo1, key), false}

            other ->
              other
          end
      end
    end
  end

  defp f32_dom_head(st, head, head_env, head_seen, budget, memo) do
    case head do
      :f32ty ->
        :f32

      {:tensor, _, _} ->
        :f32

      {:prod, a, b} ->
        f32_dom_both(st, a, head_env, b, head_env, head_seen, budget, memo)

      {:stream, a} ->
        f32_dom_in?(st, a, head_env, head_seen, budget, memo)

      {:nu, x, body} when is_binary(x) and x != "_" ->
        ref = make_ref()
        nu_env = Map.put(head_env, x, {:lay, {:nu_self, ref}})

        case whnf_spec(body, nu_env, st.all_specs, head_seen, budget - 1, st.book) do
          :out_of_fuel ->
            :out_of_fuel

          {:head, {:prod, a, rhs}, b_env, [], b_seen, rem1} ->
            case whnf_spec(rhs, b_env, st.all_specs, b_seen, rem1, st.book) do
              :out_of_fuel ->
                :out_of_fuel

              {:bound_lay, {:nu_self, ^ref}, [], _r_seen, rem2} ->
                f32_dom_in?(st, a, b_env, b_seen, rem2, memo)

              _ ->
                {:clean, rem1, memo, false}
            end

          _ ->
            {:clean, max(budget - 1, 0), memo, false}
        end

      {:word, :opt, [a]} ->
        f32_dom_in?(st, a, head_env, head_seen, budget, memo)

      {:pi, q, a, x, b} ->
        next_env = shadow_spec_env(head_env, x)

        if erased_qty?(q) do
          f32_dom_in?(st, b, next_env, head_seen, budget, memo)
        else
          if st.closures do
            f32_dom_both(st, a, head_env, b, next_env, head_seen, budget, memo)
          else
            {:clean, budget, memo, false}
          end
        end

      _ ->
        {:clean, budget, memo, false}
    end
  end

  defp f32_dom_both(st, a, env_a, b, env_b, seen, budget, memo) do
    case f32_dom_in?(st, a, env_a, seen, budget, memo) do
      :f32 ->
        :f32

      :out_of_fuel ->
        :out_of_fuel

      {:clean, budget1, memo1, c1} ->
        case f32_dom_in?(st, b, env_b, seen, budget1, memo1) do
          :f32 -> :f32
          :out_of_fuel -> :out_of_fuel
          {:clean, budget2, memo2, c2} -> {:clean, budget2, memo2, c1 or c2}
        end
    end
  end

  defp shadow_spec_env(env, x) when is_binary(x) and x != "_", do: Map.put(env, x, :opaque)
  defp shadow_spec_env(env, _x), do: env

  defp lay_has_f32?(:f32, _closures), do: true
  defp lay_has_f32?({:pair, a, b}, c), do: lay_has_f32?(a, c) or lay_has_f32?(b, c)
  defp lay_has_f32?({:stream, a}, c), do: lay_has_f32?(a, c)
  defp lay_has_f32?({:opt, a}, c), do: lay_has_f32?(a, c)
  defp lay_has_f32?({:fn, a, b}, true), do: lay_has_f32?(a, true) or lay_has_f32?(b, true)
  defp lay_has_f32?(_, _), do: false

  defp elab_form(_st, :ze, _ctx, k), do: ok(:ze, :nat, [], k)
  defp elab_form(_st, :one, _ctx, k), do: ok(:tt, :unit, [], k)

  # A closed numeral stays a numeral through elaboration. Each backend
  # that prints this image turns it into the successor chain it already
  # emits for `suc`.
  defp elab_form(_st, {:nat, n}, _ctx, k) when is_integer(n) and n >= 0 do
    ok({:nat, n}, :nat, [], k)
  end

  defp elab_form(st, {:su, u}, ctx, k) do
    with {:ok, e} <- elab(st, u, ctx, k) do
      ok({:su, e.tm}, :nat, e.steps, e.k)
    end
  end

  defp elab_form(st, {:pair, a, b}, ctx, k) do
    with {:ok, ea} <- elab(st, a, ctx, k),
         {:ok, eb} <- elab(st, b, ctx, ea.k) do
      ok({:pair, ea.tm, eb.tm}, {:pair, ea.lay, eb.lay}, ea.steps ++ eb.steps, eb.k)
    end
  end

  defp elab_form(st, {:letp, e, a, b, body}, ctx, k) do
    with {:ok, ee} <- elab(st, e, ctx, k) do
      {la, lb} = pair_halves(ee.lay)
      {rla, rlb} = pair_halves(ee.raw_lay)
      bctx = [live(st, b, lb, rlb, nil), live(st, a, la, rla, nil) | ctx]

      with {:ok, be} <- elab(st, body, bctx, ee.k) do
        ok_raw(
          letp_tm(st, a, b, ee.lay, ee.tm, be.tm),
          be.lay,
          be.raw_lay,
          ee.steps ++ be.steps,
          be.k
        )
      end
    end
  end

  defp elab_form(st, {:ucons, s}, ctx, k) do
    with {:ok, e} <- elab(st, s, ctx, k) do
      ok_raw({:uncons, e.tm}, uncons_lay(e.lay), raw_uncons_lay(e.raw_lay), e.steps, e.k)
    end
  end

  # The suc arm is already open. `y` is the predecessor.
  defp elab_form(st, {:mnat, e, mx, mot, z, y, s}, ctx, k) do
    with {:ok, ee} <- elab(st, e, ctx, k),
         {:ok, ze} <- elab(st, z, ctx, ee.k),
         {:ok, se} <- elab(st, s, [live(st, y, :nat, :nat, :nat) | ctx], ze.k),
         {:ok, rlay} <- motive_lay(st_for_ctx(st, ctx), mot, ee.lay, mx) do
      {z_tm, k1} = coerce_opt_tm(st, ze.tm, ze.lay, rlay, ctx, se.k, false)

      {s_tm, k2} =
        coerce_opt_tm(st, se.tm, se.lay, rlay, [live(st, y, :nat, :nat, :nat) | ctx], k1, false)

      arms = [
        {:arm, "zero", [], z_tm},
        {:arm, "suc", [y], s_tm}
      ]

      ok(match_tm(st, ee.tm, :nat, arms), rlay, ee.steps ++ ze.steps ++ se.steps, k2)
    end
  end

  defp elab_form(st, {:mdata, e, mx, mot, bs}, ctx, k) do
    with {:ok, ee} <- elab(st, e, ctx, k),
         {:ok, dname} <- data_key(ee.lay),
         {:ok, data} <- find_data(st, dname),
         :ok <- branch_count(data.ctors, bs),
         {:ok, rlay} <- motive_lay(st_for_ctx(st, ctx), mot, ee.lay, mx),
         {:ok, {arms, steps, k1}} <-
           elab_arms(st, data, data.ctors, bs, rlay, ctx, ee.k, field_subst(st, data, ee.lay)) do
      ok(
        match_tm(st, ee.tm, match_data_kind(st, dname, ee.lay), arms),
        rlay,
        ee.steps ++ steps,
        k1
      )
    end
  end

  defp elab_form(st, {:matom, e, mx, mot, bs}, ctx, k) do
    with {:ok, ee} <- elab(st, e, ctx, k),
         :ok <- atom_key(ee.lay),
         :ok <- atom_cover(st.atoms, bs),
         {:ok, rlay} <- motive_lay(st_for_ctx(st, ctx), mot, ee.lay, mx),
         {:ok, {arms, steps, k1}} <- elab_atom_arms(st, st.atoms, bs, rlay, ctx, ee.k) do
      ok(match_tm(st, ee.tm, :atom, arms), rlay, ee.steps ++ steps, k1)
    end
  end

  defp elab_form(st, {:memp, e, mx, mot}, ctx, k) do
    with {:ok, ee} <- elab(st, e, ctx, k),
         {:ok, rlay} <- motive_lay(st_for_ctx(st, ctx), mot, ee.lay, mx) do
      ok({:let, fresh(ctx), emit_lay(st, ee.lay), :affine, ee.tm, :abort}, rlay, ee.steps, ee.k)
    end
  end

  defp elab_form(st, {:munit, e, mx, mot, u}, ctx, k) do
    with {:ok, ee} <- elab(st, e, ctx, k),
         {:ok, ue} <- elab(st, u, ctx, ee.k) do
      if st.type_params do
        with {:ok, rlay} <- motive_lay(st_for_ctx(st, ctx), mot, ee.lay, mx) do
          ok({:let, fresh(ctx), :unit, :affine, ee.tm, ue.tm}, rlay, ee.steps ++ ue.steps, ue.k)
        end
      else
        ok_raw(
          {:let, fresh(ctx), :unit, :affine, ee.tm, ue.tm},
          ue.lay,
          ue.raw_lay,
          ee.steps ++ ue.steps,
          ue.k
        )
      end
    end
  end

  # Match on WBool. The image is the word the backends already use.
  defp elab_form(st, {:mwbool, e, mx, mot, bs}, ctx, k) do
    with {:ok, ee} <- elab(st, e, ctx, k),
         :ok <- wbool_arms(bs),
         {:ok, rlay} <- motive_lay(st_for_ctx(st, ctx), mot, ee.lay, mx),
         {:ok, {arms, steps, k1}} <- elab_wbool_arms(st, bs, rlay, ctx, ee.k) do
      ok(match_tm(st, ee.tm, :wbool, arms), rlay, ee.steps ++ steps, k1)
    end
  end

  # Match on Opt. The payload is by value. wnone carries no binder.
  defp elab_form(st, {:mopt, e, mx, mot, bs}, ctx, k) do
    with {:ok, ee} <- elab(st, e, ctx, k),
         :ok <- opt_arms(bs),
         pay = opt_payload_lay(ee.lay),
         will_let? =
           not st.closures and not opt_lay_has_opaque?(pay) and
             (none_only_opt_scrut?(ee.tm) or ee.raw_lay == :opaque),
         y_raw_lay =
           if(will_let?, do: emit_lay(st, pay), else: opt_payload_lay(ee.raw_lay)),
         {:ok, rlay} <- motive_lay(st_for_ctx(st, ctx), mot, ee.lay, mx),
         {:ok, {arms, steps, k1}} <- elab_opt_arms(st, bs, pay, y_raw_lay, rlay, ctx, ee.k) do
      tm = opt_match_tm(st, ee.tm, pay, arms, ctx, will_let?)
      ok(tm, rlay, ee.steps ++ steps, k1)
    end
  end

  defp elab_form(st, {:unf, seed, {:lam, q, dom, name, body}}, ctx, k) do
    with {:ok, ee} <- elab(st, seed, ctx, k),
         {:ok, dlay} <- layout_of(st_for_ctx(st, ctx), dom) do
      ir_dlay = emit_lay(st, dlay)
      {seed_tm, k0} = coerce_opt_tm(st, ee.tm, ee.lay, dlay, ctx, ee.k, false)
      caps = captures(st, body, name, ctx)
      id = k0

      step_ctx = seed_ctx(st, q, name, dlay, ir_dlay, ctx)

      with {:ok, be} <- elab(st, body, step_ctx, id + 1) do
        {want_pair, ret_lay} =
          case be.lay do
            {:pair, head_lay, _next_seed_lay} ->
              pair_lay = {:pair, head_lay, dlay}
              {pair_lay, pair_lay}

            other ->
              {other, other}
          end

        {step_body, k1} =
          coerce_opt_tm(st, be.tm, be.lay, want_pair, step_ctx, be.k, false)

        # `generated` is provenance. The name `stepN` is not: a source
        # run may be called `stepN` and take the same binders.
        step = %{
          name: "step#{id}",
          export: false,
          generated: true,
          params: cap_params(caps) ++ seed_param(q, name, ir_dlay),
          ret: emit_lay(st, ret_lay),
          body: step_body
        }

        ok(
          {:stream, seed_tm, cap_terms(caps), "step#{id}"},
          {:stream, dlay},
          ee.steps ++ be.steps ++ [step],
          k1
        )
      end
    end
  end

  defp elab_form(_st, {:unf, _, _}, _ctx, _k), do: {:error, "c:lambda"}

  defp elab_form(st, {:lam, q, dom, name, body}, ctx, k) do
    if erased_qty?(q) do
      if st.type_params and type_type_in?(st_for_ctx(st, ctx), dom) do
        {:error, "c:poly_partial"}
      else
        elab(st, body, [{:gone, name} | ctx], k)
      end
    else
      if st.closures do
        with {:ok, lay} <- layout_of(st_for_ctx(st, ctx), dom),
             {:ok, be} <- elab(st, body, [live(st, name, lay, lay, dom) | ctx], k) do
          ok({:lam, name, lay, live_grade(q), be.tm}, {:fn, lay, be.lay}, be.steps, be.k)
        end
      else
        {:error, "c:lambda"}
      end
    end
  end

  defp elab_form(st, {:word, op, args}, ctx, k) do
    # A closed numeral converts in one step. Emitting it as a chain of
    # successors would allocate one cell per unit, which a Slice view
    # must not do.
    case Muro.Word.step(op, args) do
      {:ok, reduced} ->
        elab_form(st, reduced, ctx, k)

      :stuck ->
        with {:ok, {tms, lays, steps, k1}} <- elab_words(st, args, ctx, k) do
          case word_retry(op, tms) do
            {:ok, reduced} ->
              with {:ok, e} <- elab_form(st, reduced, ctx, k1) do
                {:ok, %{e | steps: steps ++ e.steps}}
              end

            :stuck ->
              case word_image(st, op, tms, lays) do
                {:ok, {tm, lay}} -> ok(tm, lay, steps, k1)
                {:error, _} = err -> err
              end
          end
        end
    end
  end

  defp elab_form(_st, {:slit, bin}, _ctx, k) when is_binary(bin) do
    ok({:str, bin}, :string, [], k)
  end

  defp elab_form(st, {:scat, a, b}, ctx, k) do
    with {:ok, ea} <- elab(st, a, ctx, k),
         {:ok, eb} <- elab(st, b, ctx, ea.k) do
      ok({:scat, ea.tm, eb.tm}, :string, ea.steps ++ eb.steps, eb.k)
    end
  end

  defp elab_form(st, {:slen, a}, ctx, k) do
    with {:ok, ea} <- elab(st, a, ctx, k) do
      ok({:slen, ea.tm}, :nat, ea.steps, ea.k)
    end
  end

  defp elab_form(st, {:seq, a, b}, ctx, k) do
    with {:ok, ea} <- elab(st, a, ctx, k),
         {:ok, eb} <- elab(st, b, ctx, ea.k) do
      ok({:seq, ea.tm, eb.tm}, :wbool, ea.steps ++ eb.steps, eb.k)
    end
  end

  defp elab_form(_st, {:blit, bin}, _ctx, k) when is_binary(bin) do
    ok({:byt, bin}, :slice, [], k)
  end

  defp elab_form(st, {:bcat, a, b}, ctx, k) do
    with {:ok, ea} <- elab(st, a, ctx, k),
         {:ok, eb} <- elab(st, b, ctx, ea.k) do
      ok({:bcat, ea.tm, eb.tm}, :slice, ea.steps ++ eb.steps, eb.k)
    end
  end

  defp elab_form(st, {tag, a}, ctx, k) when tag in [:blen, :xlen] do
    with {:ok, ea} <- elab(st, a, ctx, k) do
      ok({:blen, ea.tm}, :u64, ea.steps, ea.k)
    end
  end

  defp elab_form(st, {tag, a, b}, ctx, k) when tag in [:beq, :xeq] do
    with {:ok, ea} <- elab(st, a, ctx, k),
         {:ok, eb} <- elab(st, b, ctx, ea.k) do
      ok({:beq, ea.tm, eb.tm}, :wbool, ea.steps ++ eb.steps, eb.k)
    end
  end

  defp elab_form(st, {:bsub, s, off, len}, ctx, k) do
    with {:ok, es} <- elab(st, s, ctx, k),
         {:ok, eo} <- elab(st, off, ctx, es.k),
         {:ok, en} <- elab(st, len, ctx, eo.k) do
      ok({:bsub, es.tm, eo.tm, en.tm}, :slice, es.steps ++ eo.steps ++ en.steps, en.k)
    end
  end

  defp elab_form(st, {tag, s, i}, ctx, k) when tag in [:bget, :aget] do
    with {:ok, es} <- elab(st, s, ctx, k),
         {:ok, ei} <- elab(st, i, ctx, es.k) do
      ok({:bget, es.tm, ei.tm}, {:opt, :u8}, es.steps ++ ei.steps, ei.k)
    end
  end

  defp elab_form(st, {:bunc, s}, ctx, k) do
    with {:ok, es} <- elab(st, s, ctx, k) do
      ok({:bunc, es.tm}, {:data, "Maybe"}, es.steps, es.k)
    end
  end

  defp elab_form(st, {:btil, s, b}, ctx, k) do
    with {:ok, es} <- elab(st, s, ctx, k),
         {:ok, eb} <- elab(st, b, ctx, es.k) do
      ok({:btil, es.tm, eb.tm}, :slice, es.steps ++ eb.steps, eb.k)
    end
  end

  defp elab_form(st, {:baft, s, b}, ctx, k) do
    with {:ok, es} <- elab(st, s, ctx, k),
         {:ok, eb} <- elab(st, b, ctx, es.k) do
      ok({:baft, es.tm, eb.tm}, :slice, es.steps ++ eb.steps, eb.k)
    end
  end

  defp elab_form(st, {:sbytes, s}, ctx, k) do
    case closed_utf8(s) do
      {:ok, bin} ->
        ok({:byt, bin}, :slice, [], k)

      :open ->
        with {:ok, es} <- elab(st, s, ctx, k) do
          ok({:sbytes, es.tm}, :slice, es.steps, es.k)
        end
    end
  end

  defp elab_form(st, {tag, ty, z, f, s}, ctx, k) when tag in [:bfold, :afold] do
    case peel_fold(f) do
      {:ok, bname, bq, rname, rq, aname, aq, body} ->
        with {:ok, ez} <- elab(st, z, ctx, k),
             {:ok, es} <- elab(st, s, ctx, ez.k),
             {:ok, alay} <- fold_acc_layout(st_for_ctx(st, ctx), ty, ez.lay) do
          ir_alay = emit_lay(st, alay)
          {z_tm, k0} = coerce_opt_tm(st, ez.tm, ez.lay, alay, ctx, es.k, false)
          caps = fold_captures(st, body, [bname, rname, aname], ctx)
          id = k0

          body_ctx = [
            live(st, bname, :u8, :u8, nil),
            live(st, rname, :slice, :slice, nil),
            live(st, aname, alay, ir_alay, nil) | ctx
          ]

          with {:ok, be} <- elab(st, body, body_ctx, id + 1) do
            {body_tm, k1} = coerce_opt_tm(st, be.tm, be.lay, alay, body_ctx, be.k, false)

            step = %{
              name: "step#{id}",
              export: false,
              generated: true,
              fold: true,
              params:
                cap_params(caps) ++
                  [
                    {bname, :u8, live_grade(bq)},
                    {rname, :slice, live_grade(rq)},
                    {aname, ir_alay, live_grade(aq)}
                  ],
              ret: ir_alay,
              body: body_tm
            }

            ok(
              {:bfold, "step#{id}", cap_terms(caps), z_tm, es.tm},
              alay,
              ez.steps ++ es.steps ++ be.steps ++ [step],
              k1
            )
          end
        end

      :error ->
        {:error, "c:lambda"}
    end
  end

  # The operator is a value. Agda `layoutOf` still answers `c:machine`.
  defp elab_form(st, {:f32, op, args}, ctx, k) do
    with {:ok, {tms, _lays, steps, k1}} <- elab_words(st, args, ctx, k) do
      ok({:f32, op, tms}, f32_lay(op), steps, k1)
    end
  end

  defp elab_form(st, {:withbuf, elem_ty, len, init, res_ty, f}, ctx, k) do
    st_ctx = st_for_ctx(st, ctx)

    with {:ok, ek} <- buf_elem_kind(st_ctx, elem_ty),
         {:ok, elen} <- elab(st, len, ctx, k),
         {:ok, einit} <- elab(st, init, ctx, elen.k),
         {:ok, {bname, bgrade, ebody}} <-
           elab_withbuf_cb(st, strip_wraps(f), ek, elem_ty, ctx, einit.k),
         {:ok, out_lay} <- fold_acc_layout(st_ctx, res_ty, ebody.lay) do
      ok(
        {:with_buf, ek, elen.tm, einit.tm, bname, bgrade, ebody.tm},
        out_lay,
        elen.steps ++ einit.steps ++ ebody.steps,
        ebody.k
      )
    end
  end

  defp elab_form(st, {:buflen, b}, ctx, k) do
    with {:ok, eb} <- elab(st, b, ctx, k),
         {:ok, ek} <- buf_lay_elem(eb.lay) do
      ok({:buf_len, eb.tm}, {:pair, :u64, {:buf, ek}}, eb.steps, eb.k)
    end
  end

  defp elab_form(st, {:bufget, b, i}, ctx, k) do
    with {:ok, eb} <- elab(st, b, ctx, k),
         {:ok, ei} <- elab(st, i, ctx, eb.k),
         {:ok, ek} <- buf_lay_elem(eb.lay) do
      ok(
        {:buf_get, eb.tm, ei.tm},
        {:pair, {:opt, ek}, {:buf, ek}},
        eb.steps ++ ei.steps,
        ei.k
      )
    end
  end

  defp elab_form(st, {:bufset, b, i, v}, ctx, k) do
    with {:ok, eb} <- elab(st, b, ctx, k),
         {:ok, ei} <- elab(st, i, ctx, eb.k),
         {:ok, ev} <- elab(st, v, ctx, ei.k),
         {:ok, ek} <- buf_lay_elem(eb.lay) do
      ok(
        {:buf_set, eb.tm, ei.tm, ev.tm},
        {:buf, ek},
        eb.steps ++ ei.steps ++ ev.steps,
        ev.k
      )
    end
  end

  defp elab_form(st, {:bufswap, b, i, v}, ctx, k) do
    with {:ok, eb} <- elab(st, b, ctx, k),
         {:ok, ei} <- elab(st, i, ctx, eb.k),
         {:ok, ev} <- elab(st, v, ctx, ei.k),
         {:ok, ek} <- buf_lay_elem(eb.lay) do
      ok(
        {:buf_swap, eb.tm, ei.tm, ev.tm},
        {:pair, {:opt, ek}, {:buf, ek}},
        eb.steps ++ ei.steps ++ ev.steps,
        ev.k
      )
    end
  end

  defp elab_form(_st, t, _ctx, _k) do
    case bad_head(t) do
      nil -> {:error, "c:unsupported"}
      reason -> {:error, reason}
    end
  end

  defp opt_match_tm(st, scrut, pay, arms, ctx, true) do
    tmp = fresh(ctx)
    ir_opt = {:opt, emit_lay(st, pay)}
    {:let, tmp, ir_opt, :affine, scrut, match_tm(st, {:var, tmp}, {:opt, pay}, arms)}
  end

  defp opt_match_tm(st, scrut, pay, arms, _ctx, false) do
    match_tm(st, scrut, {:opt, pay}, arms)
  end

  defp coerce_opt_tm(%{closures: true}, tm, _got, _want, _ctx, k, _erased?), do: {tm, k}

  defp coerce_opt_tm(st, tm, got, want, ctx, k, erased?) do
    got = if none_only_opt_scrut?(tm), do: {:opt, :opaque}, else: got

    cond do
      not opt_lay_has_opaque?(got) and not opt_term_has_none?(tm) ->
        {tm, k}

      match?({:pair, _, _}, tm) and match?({:pair, _, _}, got) and match?({:pair, _, _}, want) ->
        {:pair, a, b} = tm
        {:pair, ga, gb} = got
        {:pair, wa, wb} = want
        {a1, k1} = coerce_opt_tm(st, a, ga, wa, ctx, k, true)
        {b1, k2} = coerce_opt_tm(st, b, gb, wb, ctx, k1, true)
        {{:pair, a1, b1}, k2}

      match?({:con, _, _, _}, tm) and match?({:data, _, args} when is_list(args), want) ->
        {:con, dname, cname, cargs} = tm
        {:data, ^dname, want_args} = want

        with {:ok, data} <- find_data(st, dname),
             ctor when ctor != nil <- Enum.find(data.ctors, &(&1.name == cname)),
             {:ok, inst_flays, raw_flays} <-
               ctor_inst_and_raw_flays(st, data, ctor, want_args),
             true <- length(cargs) == length(inst_flays) do
          {cargs1, k1} =
            cargs
            |> Enum.zip(Enum.zip(inst_flays, raw_flays))
            |> Enum.map_reduce(k, fn {ca, {iflay, rflay}}, acc_k ->
              ca_got = if none_only_opt_scrut?(ca), do: {:opt, :opaque}, else: iflay
              coerce_opt_tm(st, ca, ca_got, iflay, ctx, acc_k, emit_lay(st, rflay) == :opaque)
            end)

          {{:con, dname, cname, cargs1}, k1}
        else
          _ -> {tm, k}
        end

      erased? and match?({:opt, _}, got) and match?({:opt, _}, want) and
          not opt_lay_has_opaque?(want) ->
        tmp = fresh("n#{k}", ctx)
        ir_want = emit_lay(st, want)
        {{:let, tmp, ir_want, :affine, tm, {:var, tmp}}, k + 1}

      true ->
        {tm, k}
    end
  end

  defp opt_term_has_none?(tm) do
    none_only_opt_scrut?(tm) or
      case tm do
        {:pair, a, b} -> opt_term_has_none?(a) or opt_term_has_none?(b)
        {:con, _, _, args} -> Enum.any?(args, &opt_term_has_none?/1)
        {:let, _, _, _, _, body} -> opt_term_has_none?(body)
        _ -> false
      end
  end

  defp ctor_inst_and_raw_flays(st, data, ctor, want_args) do
    raw_st = del_data_params(st, data)
    inst_st = put_substs(raw_st, param_subst(data, want_args))

    ctor.type
    |> telescope()
    |> Enum.reduce_while({:ok, [], [], inst_st, raw_st}, fn {q, a, x}, {:ok, il, rl, ist, rst} ->
      next_ist = del_subst(ist, x)
      next_rst = del_subst(rst, x)

      if erased_qty?(q) do
        {:cont, {:ok, il, rl, next_ist, next_rst}}
      else
        with {:ok, lay_i} <- layout_of(ist, a),
             {:ok, lay_r} <- layout_of(rst, a) do
          {:cont, {:ok, [lay_i | il], [lay_r | rl], next_ist, next_rst}}
        else
          err -> {:halt, err}
        end
      end
    end)
    |> case do
      {:ok, il, rl, _, _} -> {:ok, Enum.reverse(il), Enum.reverse(rl)}
      err -> err
    end
  end

  defp opt_lay_has_opaque?(:opaque), do: true
  defp opt_lay_has_opaque?({:opt, p}), do: opt_lay_has_opaque?(p)
  defp opt_lay_has_opaque?({:pair, a, b}), do: opt_lay_has_opaque?(a) or opt_lay_has_opaque?(b)
  defp opt_lay_has_opaque?({:stream, a}), do: opt_lay_has_opaque?(a)
  defp opt_lay_has_opaque?(_), do: false

  defp none_only_opt_scrut?({:wrd, _, :none, _}), do: true
  defp none_only_opt_scrut?({:with_buf, _, _, _, _, _, body}), do: none_only_opt_scrut?(body)
  defp none_only_opt_scrut?({:let, _, _, _, _, body}), do: none_only_opt_scrut?(body)
  defp none_only_opt_scrut?({:letp, _, _, _, body}), do: none_only_opt_scrut?(body)

  defp none_only_opt_scrut?({:match, _, arms}) when is_list(arms),
    do: arms != [] and Enum.all?(arms, fn {:arm, _, _, b} -> none_only_opt_scrut?(b) end)

  defp none_only_opt_scrut?({:match, _, _, arms}) when is_list(arms),
    do: arms != [] and Enum.all?(arms, fn {:arm, _, _, b} -> none_only_opt_scrut?(b) end)

  defp none_only_opt_scrut?(_), do: false

  defp fold_acc_layout(st, ty, zlay) do
    case layout_of(st, ty) do
      {:ok, tlay} -> {:ok, join_layout(zlay, tlay)}
      {:error, "c:unsupported"} -> {:ok, zlay}
      {:error, _} = err -> err
    end
  end

  defp join_layout(:opaque, b), do: b
  defp join_layout(a, :opaque), do: a
  defp join_layout({:opt, a}, {:opt, b}), do: {:opt, join_layout(a, b)}

  defp join_layout({:pair, a1, b1}, {:pair, a2, b2}),
    do: {:pair, join_layout(a1, a2), join_layout(b1, b2)}

  defp join_layout({:stream, a}, {:stream, b}), do: {:stream, join_layout(a, b)}

  defp join_layout({:fn, a1, b1}, {:fn, a2, b2}),
    do: {:fn, join_layout(a1, a2), join_layout(b1, b2)}

  defp join_layout({:data, n}, {:data, n, args}) when is_list(args), do: {:data, n, args}
  defp join_layout({:data, n, args}, {:data, n}) when is_list(args), do: {:data, n, args}

  defp join_layout({:data, n, as}, {:data, n, bs})
       when is_list(as) and is_list(bs) and length(as) == length(bs),
       do: {:data, n, Enum.zip_with(as, bs, &join_layout/2)}

  defp join_layout(a, _b), do: a

  defp strip_wraps({:ann, t, _}), do: strip_wraps(t)
  defp strip_wraps({:rwt, _, _, _, t}), do: strip_wraps(t)
  defp strip_wraps({:rwt, _, _, t}), do: strip_wraps(t)
  defp strip_wraps(t), do: t

  defp elab_withbuf_cb(st, {:lam, q, _dom, name, body}, ek, elem_ty, ctx, k) do
    if erased_qty?(q) do
      {:error, "c:unsupported"}
    else
      bctx = [live(st, name, {:buf, ek}, {:buf, ek}, {:bufty, elem_ty}) | ctx]

      with {:ok, ebody} <- elab(st, body, bctx, k) do
        {:ok, {name, live_grade(q), ebody}}
      end
    end
  end

  defp elab_withbuf_cb(st, f, ek, elem_ty, ctx, k) do
    bname = fresh("buf", ctx)
    bctx = [live(st, bname, {:buf, ek}, {:buf, ek}, {:bufty, elem_ty}) | ctx]

    with {:ok, ebody} <- elab(st, {:app, f, {:var, bname}}, bctx, k) do
      {:ok, {bname, :affine, ebody}}
    end
  end

  defp buf_lay_elem({:buf, k}) when k in [:u8, :u32, :u64, :i64], do: {:ok, k}
  defp buf_lay_elem(_), do: {:error, "c:unsupported"}

  defp buf_elem_kind(st, t) do
    buf_elem_kind_in(t, st.spec_env, st.all_specs, MapSet.new(), @spec_whnf_fuel, st.book)
  end

  defp buf_elem_kind_in(t, env, all_specs, seen, fuel, book) do
    case whnf_spec(t, env, all_specs, seen, fuel, book) do
      {:head, :i64, _env, [], _seen, _fuel} ->
        {:ok, :i64}

      {:head, {:word, {:ty, k}, []}, _env, [], _seen, _fuel} when k in [:u8, :u32, :u64] ->
        {:ok, k}

      {:bound_lay, k, [], _seen, _fuel} when k in [:u8, :u32, :u64, :i64] ->
        {:ok, k}

      _ ->
        {:error, "c:unsupported"}
    end
  end

  @buf_alias_budget 8192

  defp book_has_bufty?(book) when is_list(book) do
    Enum.any?(book, fn
      %{kind: :data, ctors: cs} ->
        Enum.any?(cs, &term_has_bufty?(&1.type))

      d ->
        term_has_bufty?(Map.get(d, :type)) or term_has_bufty?(Map.get(d, :body))
    end)
  end

  defp term_has_bufty?({:bufty, _}), do: true
  defp term_has_bufty?(t) when is_tuple(t), do: term_has_bufty_tuple?(t, tuple_size(t))
  defp term_has_bufty?(t) when is_list(t), do: Enum.any?(t, &term_has_bufty?/1)
  defp term_has_bufty?(_), do: false

  defp term_has_bufty_tuple?(_t, 0), do: false

  defp term_has_bufty_tuple?(t, i) do
    term_has_bufty?(elem(t, i - 1)) or term_has_bufty_tuple?(t, i - 1)
  end

  @doc false
  # Resolve a spec type alias that unfolds to a `Buf`, or to a data/pair/Opt/
  # stream type carrying a `Buf`, capture-avoidingly with cycle detection and
  # shared-budget DAG memoization. Returns `:none` for non-buffer spec
  # aliases so unrelated wrappers stay `:opaque` across backends.
  def buf_alias_layout_in(book, term, spec_env \\ %{}) when is_list(book) and is_map(spec_env) do
    if not book_has_bufty?(book) and map_size(spec_env) == 0 do
      :none
    else
      st = %{
        book: book,
        all_specs: spec_defs(book),
        has_buf?: true,
        spec_env: spec_env,
        closures: false,
        refuse_f32: false,
        type_params: false,
        gfold2: %{}
      }

      buf_alias_layout(st, term, spec_env)
    end
  end

  defp buf_alias_layout(%{has_buf?: false}, _t, _env), do: :none

  defp buf_alias_layout(st, t, env) do
    case buf_alias_in(st, t, env, MapSet.new(), @buf_alias_budget, MapSet.new()) do
      {:ok, lay, _budget, _memo} -> {:ok, lay}
      {:none, _budget, _memo, _cyc} -> :none
    end
  end

  defp buf_alias_in(_st, _t, _env, _seen, budget, memo) when budget <= 0,
    do: {:none, 0, memo, true}

  defp buf_alias_in(st, t, env, seen, budget, memo) do
    key = f32_dom_key(t, env)

    if MapSet.member?(memo, key) do
      {:none, budget - 1, memo, false}
    else
      case whnf_spec(t, env, st.all_specs, seen, budget - 1, st.book) do
        :out_of_fuel ->
          {:none, 0, memo, true}

        {:head, {:bufty, e}, head_env, [], head_seen, rem} ->
          case buf_elem_kind_in(e, head_env, st.all_specs, head_seen, rem, st.book) do
            {:ok, ek} -> {:ok, {:buf, ek}, rem, memo}
            _ -> {:none, rem, MapSet.put(memo, key), false}
          end

        {:head, {:word, :opt, [a]}, head_env, [], head_seen, rem} ->
          case buf_alias_in(st, a, head_env, head_seen, rem, memo) do
            {:ok, lay, rem1, memo1} -> {:ok, {:opt, lay}, rem1, memo1}
            {:none, rem1, memo1, false} -> {:none, rem1, MapSet.put(memo1, key), false}
            {:none, rem1, memo1, true} -> {:none, rem1, memo1, true}
          end

        {:head, {:stream, a}, head_env, [], head_seen, rem} ->
          case buf_alias_in(st, a, head_env, head_seen, rem, memo) do
            {:ok, lay, rem1, memo1} -> {:ok, {:stream, lay}, rem1, memo1}
            {:none, rem1, memo1, false} -> {:none, rem1, MapSet.put(memo1, key), false}
            {:none, rem1, memo1, true} -> {:none, rem1, memo1, true}
          end

        {:head, {:nu, x, {:prod, a, {:var, x}}}, head_env, [], head_seen, rem} ->
          inner_env = shadow_spec_env(head_env, x)

          case buf_alias_in(st, a, inner_env, head_seen, rem, memo) do
            {:ok, lay, rem1, memo1} -> {:ok, {:stream, lay}, rem1, memo1}
            {:none, rem1, memo1, false} -> {:none, rem1, MapSet.put(memo1, key), false}
            {:none, rem1, memo1, true} -> {:none, rem1, memo1, true}
          end

        {:head, {:prod, a, b}, head_env, [], head_seen, rem} ->
          case buf_alias_in(st, a, head_env, head_seen, rem, memo) do
            {:ok, lay_a, rem1, memo1} ->
              case buf_alias_in(st, b, head_env, head_seen, rem1, memo1) do
                {:ok, lay_b, rem2, memo2} ->
                  {:ok, {:pair, lay_a, lay_b}, rem2, memo2}

                {:none, rem2, memo2, _cyc} ->
                  case layout_of(%{st | spec_env: head_env}, b) do
                    {:ok, lay_b} -> {:ok, {:pair, lay_a, lay_b}, rem2, memo2}
                    _ -> {:none, rem2, memo2, true}
                  end
              end

            {:none, rem1, memo1, c1} ->
              case buf_alias_in(st, b, head_env, head_seen, rem1, memo1) do
                {:ok, lay_b, rem2, memo2} ->
                  case layout_of(%{st | spec_env: head_env}, a) do
                    {:ok, lay_a} -> {:ok, {:pair, lay_a, lay_b}, rem2, memo2}
                    _ -> {:none, rem2, memo2, true}
                  end

                {:none, rem2, memo2, c2} ->
                  cyc = c1 or c2
                  memo3 = if cyc, do: memo2, else: MapSet.put(memo2, key)
                  {:none, rem2, memo3, cyc}
              end
          end

        {:free, name, args, head_seen, rem} when is_binary(name) ->
          cycle? = MapSet.member?(head_seen, name) and Map.has_key?(st.all_specs, name)

          if data?(st, name) do
            {arg_res, rem1, memo1, arg_cyc} = buf_alias_args(st, args, rem, memo)
            any_buf_arg? = Enum.any?(arg_res, &match?({:ok, _}, &1))

            cond do
              any_buf_arg? ->
                arg_lays = resolve_buf_arg_lays(st, args, arg_res)
                {:ok, {:data, name, arg_lays}, rem1, memo1}

              Muro.IR.Check.contains_buf_lay?({:data, name}, %{book: st.book}) ->
                if st.closures and args != [] do
                  arg_lays = resolve_buf_arg_lays(st, args, arg_res)
                  {:ok, {:data, name, arg_lays}, rem1, memo1}
                else
                  {:ok, {:data, name}, rem1, memo1}
                end

              true ->
                cyc = cycle? or arg_cyc
                memo2 = if cyc, do: memo1, else: MapSet.put(memo1, key)
                {:none, rem1, memo2, cyc}
            end
          else
            memo1 = if cycle?, do: memo, else: MapSet.put(memo, key)
            {:none, rem, memo1, cycle?}
          end

        {:bound_lay, lay, [], _head_seen, rem} ->
          if Muro.IR.Check.contains_buf_lay?(lay, %{book: st.book}) do
            {:ok, lay, rem, memo}
          else
            {:none, rem, MapSet.put(memo, key), false}
          end

        {:bound_lay, _lay, _args, _head_seen, rem} ->
          {:none, rem, MapSet.put(memo, key), false}

        {:bound_opaque, _name, _args, _head_seen, rem} ->
          {:none, rem, MapSet.put(memo, key), false}

        {:head, _other, _head_env, _args, _head_seen, rem} ->
          {:none, rem, MapSet.put(memo, key), false}
      end
    end
  end

  defp buf_alias_args(_st, [], budget, memo), do: {[], budget, memo, false}

  defp buf_alias_args(st, [{arg_t, arg_env, arg_seen} | rest], budget, memo) do
    {res, b1, m1, c1} =
      case buf_alias_in(st, arg_t, arg_env, arg_seen, budget, memo) do
        {:ok, lay, rem1, memo1} -> {{:ok, lay}, rem1, memo1, false}
        {:none, rem1, memo1, cyc1} -> {:none, rem1, memo1, cyc1}
      end

    {more, b2, m2, c2} = buf_alias_args(st, rest, b1, m1)
    {[res | more], b2, m2, c1 or c2}
  end

  defp resolve_buf_arg_lays(st, args, arg_res) do
    args
    |> Enum.zip(arg_res)
    |> Enum.map(fn
      {_arg, {:ok, lay}} ->
        lay

      {{arg_t, arg_env, _arg_seen}, :none} ->
        case arg_lay(%{st | spec_env: arg_env}, arg_t) do
          {:ok, lay} -> lay
          _ -> :opaque
        end
    end)
  end

  defp elab_arms(_st, _data, [], [], _rlay, _ctx, k, _subst), do: {:ok, {[], [], k}}

  defp elab_arms(st, data, [c | cs], [{cname, binders, body} | bs], rlay, ctx, k, subst) do
    if c.name != cname do
      {:error, "c:unsupported"}
    else
      raw_ty_st = del_data_params(st, data)

      with {:ok, {bctx, wraps}} <-
             open_ctor(raw_ty_st, c.type, binders, ctx, subst),
           {:ok, e} <- elab(st, body, bctx, k) do
        {body_tm, ek1} = coerce_opt_tm(st, e.tm, e.lay, rlay, bctx, e.k, false)

        with {:ok, {arms, steps, k1}} <- elab_arms(st, data, cs, bs, rlay, ctx, ek1, subst) do
          {names, tm} = wrap(wraps, body_tm)
          {:ok, {[{:arm, cname, names, tm} | arms], e.steps ++ steps, k1}}
        end
      end
    end
  end

  defp elab_arms(_st, _data, _cs, _bs, _rlay, _ctx, _k, _subst), do: {:error, "c:unsupported"}

  defp elab_atom_arms(_st, [], _bs, _rlay, _ctx, k), do: {:ok, {[], [], k}}

  defp elab_atom_arms(st, [name | names], bs, rlay, ctx, k) do
    case Enum.find(bs, fn {n, _} -> n == name end) do
      nil ->
        {:error, "c:unsupported"}

      {^name, body} ->
        with {:ok, e} <- elab(st, body, ctx, k) do
          {body_tm, ek1} = coerce_opt_tm(st, e.tm, e.lay, rlay, ctx, e.k, false)

          with {:ok, {arms, steps, k1}} <- elab_atom_arms(st, names, bs, rlay, ctx, ek1) do
            {:ok, {[{:arm, name, [], body_tm} | arms], e.steps ++ steps, k1}}
          end
        end
    end
  end

  # An erased constructor field is omitted from the arm and wrapped as
  # `Let x erased Ze`. The layout is the mark. Emitters ignore the
  # payload. The field stays live at `:opaque`, so a use is `Var`.
  # A zero passed under a spec alias is bound by `bind_layout` at the
  # argument's layout, so that let is not this one.
  defp open_ctor(raw_ty_st, ty, binders, ctx, subst) do
    pis = telescope(ty)

    if length(pis) != length(binders) do
      {:error, "c:unsupported"}
    else
      open_fields(put_substs(raw_ty_st, subst), raw_ty_st, Enum.zip(pis, binders), ctx, [])
    end
  end

  defp open_fields(_inst_st, _raw_st, [], ctx, wraps), do: {:ok, {ctx, wraps}}

  defp open_fields(inst_st, raw_st, [{{q, a, x}, bname} | rest], ctx, wraps) do
    next_inst = del_subst(inst_st, x)
    next_raw = del_subst(raw_st, x)

    if erased_qty?(q) do
      open_fields(
        next_inst,
        next_raw,
        rest,
        [live(raw_st, bname, :opaque, :opaque, a) | ctx],
        wraps ++ [{:gone, bname}]
      )
    else
      with {:ok, lay} <- layout_of(inst_st, a),
           {:ok, raw_a_lay} <- layout_of(raw_st, a) do
        open_fields(
          next_inst,
          next_raw,
          rest,
          [live(raw_st, bname, lay, emit_lay(raw_st, raw_a_lay), a) | ctx],
          wraps ++ [{:live, bname, live_grade(q)}]
        )
      end
    end
  end

  # Indices are not parameters. `Enum.zip` drops a trailing index, so a
  # field that shares an index's name stays the field. The closure image
  # passes every instantiation. The default image passes arguments only
  # when one mentions a buffer, so a match on `Box (Buf U32)` sees that
  # buffer and a match on `List Nat` does not.
  defp field_subst(st, data, {:data, _, arg_lays}) when is_list(arg_lays) do
    cond do
      st.closures or st.match_args or
          (st.has_buf? and
             Enum.any?(arg_lays, &Muro.IR.Check.contains_buf_lay?(&1, %{book: st.book}))) ->
        param_subst(data, arg_lays)

      not st.refuse_f32 ->
        for {k, lay} <- param_subst(data, arg_lays),
            lay in [:u8, :u32, :u64, :i64, :wbool, :f32] or
              match?({:opt, pay} when pay != :opaque, lay),
            into: %{} do
          {k, emit_lay(st, lay)}
        end

      true ->
        %{}
    end
  end

  defp field_subst(_st, _data, _lay), do: %{}

  defp param_subst(data, arg_lays) when is_list(arg_lays) do
    data
    |> Map.get(:params, [])
    |> Enum.flat_map(fn
      {_q, x, _a} when is_binary(x) -> [x]
      _ -> []
    end)
    |> Enum.zip(arg_lays)
    |> Map.new()
  end

  defp wrap([], tm), do: {[], tm}

  defp wrap([{:live, x} | ws], tm) do
    {names, inner} = wrap(ws, tm)
    {[x | names], inner}
  end

  defp wrap([{:live, x, _g} | ws], tm) do
    {names, inner} = wrap(ws, tm)
    {[x | names], inner}
  end

  defp wrap([{:gone, x} | ws], tm) do
    {names, inner} = wrap(ws, tm)
    {names, {:let, x, :erased, :affine, :ze, inner}}
  end

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_t, acc), do: Enum.reverse(acc)

  defp branch_count(ctors, bs) do
    cond do
      ctors == [] -> {:error, "c:unsupported"}
      length(ctors) != length(bs) -> {:error, "c:unsupported"}
      true -> :ok
    end
  end

  defp atom_cover([], _bs), do: {:error, "c:unsupported"}

  defp atom_cover(atoms, bs) do
    got = Enum.map(bs, fn {n, _} -> n end)

    cond do
      length(got) != length(Enum.uniq(got)) -> {:error, "c:unsupported"}
      Enum.sort(got) != Enum.sort(atoms) -> {:error, "c:unsupported"}
      true -> :ok
    end
  end

  defp atom_key({:data, "Atom"}), do: :ok
  defp atom_key({:data, "Atom", _}), do: :ok
  defp atom_key(_), do: {:error, "c:unsupported"}

  @doc false
  # Total structural layout resolution for a type AST in lexical environment
  # `env`, sharing `elaborate/2`'s normalizer (`whnf_spec` + `norm_layout`).
  # Any head that `elaborate/2` refuses (such as `Tensor` or raw `ν`)
  # resolves to `:opaque` so data representations stay total.
  def type_layout(book, term, env \\ %{}, all_specs \\ nil, opts \\ [])
      when is_list(book) and is_map(env) and is_list(opts) do
    closures = Keyword.get(opts, :closures, false)
    refuse_f32 = Keyword.get(opts, :refuse_f32, false)

    idx = index_book(book)

    st = %{
      book: book,
      datas: idx.datas,
      ctors: idx.ctors,
      defs: idx.defs,
      all_specs: all_specs || spec_defs(book),
      has_buf?: book_has_bufty?(book),
      spec_env: env,
      spec_seen: MapSet.new(),
      spec_fuel: @spec_whnf_fuel,
      closures: closures,
      refuse_f32: refuse_f32,
      type_params: false,
      gfold2: %{},
      total_layout: true
    }

    case layout_of(st, term) do
      {:ok, lay} -> emit_lay(st, lay)
      {:error, _} -> :opaque
    end
  end

  defp emit_lay(%{closures: true}, lay), do: lay
  defp emit_lay(st, lay), do: project_ir_lay(lay, st)

  defp project_ir_lay({:data, name, args}, st) when is_binary(name) and is_list(args) do
    args1 = Enum.map(args, &project_ir_lay(&1, st))

    if st.has_buf? and
         Enum.any?(args1, &Muro.IR.Check.contains_buf_lay?(&1, %{book: st.book})) do
      {:data, name, args1}
    else
      {:data, name}
    end
  end

  defp project_ir_lay({:opt, a}, st), do: {:opt, project_ir_lay(a, st)}

  defp project_ir_lay({:pair, a, b}, st),
    do: {:pair, project_ir_lay(a, st), project_ir_lay(b, st)}

  defp project_ir_lay({:stream, a}, st), do: {:stream, project_ir_lay(a, st)}

  defp project_ir_lay({:fn, a, b}, st),
    do: {:fn, project_ir_lay(a, st), project_ir_lay(b, st)}

  defp project_ir_lay(lay, _st), do: lay

  defp layout_of(%{refuse_f32: false} = st, term) do
    case norm_layout(st, term, @norm_layout_fuel) do
      {:ok, lay, _fuel} -> {:ok, lay}
      :out_of_fuel -> {:ok, :opaque}
      {:error, _} = err -> err
    end
  end

  defp layout_of(st, term), do: refuse_f32_layout_of(st, term)

  # Unified structural normalizer and layout resolver (`refuse_f32: false`):
  # reduces every subterm to weak-head normal form capture-avoidingly (unfolding
  # spec aliases, alias chains, applied spec functions, beta redexes, and closed
  # eliminators) and recurses structurally into every product, Opt, stream, Buf,
  # erased Pi codomain, and parameterized data argument, so layout depends only
  # on the normal form.
  defp norm_layout(_st, _term, fuel) when is_integer(fuel) and fuel <= 0, do: :out_of_fuel

  defp norm_layout(st, term, fuel) do
    case whnf_spec(term, st.spec_env, st.all_specs, st.spec_seen, fuel, st.book) do
      :out_of_fuel ->
        :out_of_fuel

      {:bound_opaque, _name, _args, _seen1, fuel1} ->
        {:ok, :opaque, fuel1 - 1}

      {:bound_lay, lay, args, seen1, fuel1} ->
        norm_apply_data_args(%{st | spec_seen: seen1}, lay, args, fuel1 - 1)

      {:free, name, args, seen1, fuel1} ->
        cycle? = args == [] and MapSet.member?(seen1, name) and Map.has_key?(st.all_specs, name)

        if not cycle? and data?(st, name) do
          norm_apply_data_args(%{st | spec_seen: seen1}, {:data, name}, args, fuel1 - 1)
        else
          {:ok, :opaque, fuel1 - 1}
        end

      {:head, _head, _head_env, [_ | _], _seen1, fuel1} ->
        {:ok, :opaque, fuel1 - 1}

      {:head, head, head_env, [], seen1, fuel1} ->
        norm_head_layout(%{st | spec_env: head_env, spec_seen: seen1}, head, fuel1 - 1)
    end
  end

  defp norm_apply_data_args(_st, _lay, _args, fuel) when fuel <= 0, do: :out_of_fuel
  defp norm_apply_data_args(_st, lay, [], fuel), do: {:ok, lay, fuel}

  defp norm_apply_data_args(st, {:data, name}, args, fuel) when is_binary(name) do
    with {:ok, lays, fuel1} <- norm_data_arg_list(st, args, fuel) do
      {:ok, {:data, name, lays}, fuel1}
    end
  end

  defp norm_apply_data_args(st, {:data, name, prev}, args, fuel)
       when is_binary(name) and is_list(prev) do
    with {:ok, lays, fuel1} <- norm_data_arg_list(st, args, fuel) do
      {:ok, {:data, name, prev ++ lays}, fuel1}
    end
  end

  defp norm_apply_data_args(_st, _lay, _args, fuel), do: {:ok, :opaque, fuel}

  defp norm_data_arg_list(st, args, fuel) do
    args
    |> Enum.reduce_while({:ok, [], fuel}, fn {arg_t, arg_env, arg_seen}, {:ok, acc, f} ->
      arg_st = %{st | spec_env: arg_env, spec_seen: arg_seen, total_layout: true}

      case norm_layout(arg_st, arg_t, f) do
        {:ok, lay, f1} -> {:cont, {:ok, [lay | acc], f1}}
        :out_of_fuel -> {:halt, :out_of_fuel}
        {:error, _} -> {:cont, {:ok, [:opaque | acc], f - 1}}
      end
    end)
    |> case do
      {:ok, rev, f1} -> {:ok, Enum.reverse(rev), f1}
      other -> other
    end
  end

  defp norm_head_layout(_st, _head, fuel) when fuel <= 0, do: :out_of_fuel
  defp norm_head_layout(_st, :nat, fuel), do: {:ok, :nat, fuel}
  defp norm_head_layout(_st, :unit, fuel), do: {:ok, :unit, fuel}
  defp norm_head_layout(_st, :atom, fuel), do: {:ok, {:data, "Atom"}, fuel}
  defp norm_head_layout(_st, :string, fuel), do: {:ok, :string, fuel}
  defp norm_head_layout(_st, :bytes, fuel), do: {:ok, :slice, fuel}
  defp norm_head_layout(_st, :slice, fuel), do: {:ok, :slice, fuel}
  defp norm_head_layout(_st, :i64, fuel), do: {:ok, :i64, fuel}
  defp norm_head_layout(_st, :f32ty, fuel), do: {:ok, :f32, fuel}
  defp norm_head_layout(_st, {:word, {:ty, :u8}, []}, fuel), do: {:ok, :u8, fuel}
  defp norm_head_layout(_st, {:word, {:ty, :u32}, []}, fuel), do: {:ok, :u32, fuel}
  defp norm_head_layout(_st, {:word, {:ty, :u64}, []}, fuel), do: {:ok, :u64, fuel}
  defp norm_head_layout(_st, {:word, :bool, []}, fuel), do: {:ok, :wbool, fuel}

  defp norm_head_layout(_st, {:word, {:optk, k}, []}, fuel),
    do: {:ok, {:opt, word_lay(k)}, fuel}

  defp norm_head_layout(st, {:word, :opt, [a]}, fuel) do
    with {:ok, la, fuel1} <- norm_layout(st, a, fuel) do
      {:ok, {:opt, la}, fuel1}
    end
  end

  defp norm_head_layout(st, {:bufty, e}, fuel) do
    with {:ok, le, fuel1} <- norm_layout(st, e, fuel) do
      if le in [:u8, :u32, :u64, :i64] do
        {:ok, {:buf, le}, fuel1}
      else
        if st.total_layout, do: {:ok, :opaque, fuel1}, else: {:error, "c:unsupported"}
      end
    end
  end

  defp norm_head_layout(st, {:prod, a, b}, fuel) do
    with {:ok, la, fuel1} <- norm_layout(st, a, fuel),
         {:ok, lb, fuel2} <- norm_layout(st, b, fuel1) do
      {:ok, {:pair, la, lb}, fuel2}
    end
  end

  defp norm_head_layout(st, {:stream, a}, fuel) do
    with {:ok, la, fuel1} <- norm_layout(st, a, fuel) do
      {:ok, {:stream, la}, fuel1}
    end
  end

  defp norm_head_layout(st, {:nu, x, body}, fuel) when is_binary(x) and x != "_" do
    ref = make_ref()
    nu_env = Map.put(st.spec_env, x, {:lay, {:nu_self, ref}})

    with {:head, {:prod, a, rhs}, b_env, [], b_seen, fuel1} <-
           whnf_spec(body, nu_env, st.all_specs, st.spec_seen, fuel, st.book),
         {:bound_lay, {:nu_self, ^ref}, [], _r_seen, fuel2} <-
           whnf_spec(rhs, b_env, st.all_specs, b_seen, fuel1, st.book),
         {:ok, la, fuel3} <-
           norm_layout(%{st | spec_env: b_env, spec_seen: b_seen}, a, fuel2),
         false <- lay_has_nu_self?(la, ref) do
      {:ok, {:stream, la}, fuel3}
    else
      :out_of_fuel ->
        :out_of_fuel

      _ ->
        if st.total_layout, do: {:ok, :opaque, fuel}, else: {:error, "c:stream"}
    end
  end

  defp norm_head_layout(%{total_layout: true}, {:nu, _, _}, fuel), do: {:ok, :opaque, fuel}
  defp norm_head_layout(_st, {:nu, _, _}, _fuel), do: {:error, "c:stream"}
  defp norm_head_layout(%{total_layout: true}, {:nu, _}, fuel), do: {:ok, :opaque, fuel}
  defp norm_head_layout(_st, {:nu, _}, _fuel), do: {:error, "c:stream"}

  defp norm_head_layout(st, {:pi, q, a, x, b}, fuel) do
    cond do
      erased_qty?(q) and st.type_params and type_type_in?(st, a) ->
        {:error, "c:poly_partial"}

      erased_qty?(q) ->
        norm_layout(del_subst(st, x), b, fuel)

      st.closures ->
        with {:ok, la, fuel1} <- norm_layout(st, a, fuel),
             {:ok, lb, fuel2} <- norm_layout(del_subst(st, x), b, fuel1) do
          {:ok, {:fn, la, lb}, fuel2}
        end

      true ->
        {:ok, :opaque, fuel}
    end
  end

  defp norm_head_layout(_st, head, fuel)
       when head in [:typ, :empty] or
              (is_tuple(head) and
                 elem(head, 0) in [
                   :idt,
                   :pathp,
                   :trunc,
                   :quot,
                   :lam,
                   :mnat,
                   :mwbool,
                   :mopt,
                   :munit,
                   :matom,
                   :mdata,
                   :memp,
                   :letp
                 ]),
       do: {:ok, :opaque, fuel}

  defp norm_head_layout(%{total_layout: true}, {:word, _, _}, fuel), do: {:ok, :opaque, fuel}
  defp norm_head_layout(_st, {:word, _, _}, _fuel), do: {:error, "c:unsupported"}
  defp norm_head_layout(%{total_layout: true}, _other, fuel), do: {:ok, :opaque, fuel}
  defp norm_head_layout(_st, other, _fuel), do: head_refusal(other)

  defp lay_has_nu_self?({:nu_self, ref}, ref), do: true
  defp lay_has_nu_self?({:opt, a}, ref), do: lay_has_nu_self?(a, ref)
  defp lay_has_nu_self?({:stream, a}, ref), do: lay_has_nu_self?(a, ref)

  defp lay_has_nu_self?({:pair, a, b}, ref),
    do: lay_has_nu_self?(a, ref) or lay_has_nu_self?(b, ref)

  defp lay_has_nu_self?({:fn, a, b}, ref),
    do: lay_has_nu_self?(a, ref) or lay_has_nu_self?(b, ref)

  defp lay_has_nu_self?({:data, _n, args}, ref) when is_list(args),
    do: Enum.any?(args, &lay_has_nu_self?(&1, ref))

  defp lay_has_nu_self?(_, _ref), do: false

  # Layout resolution under `refuse_f32: true` (non-F32 backends).
  defp refuse_f32_layout_of(_st, :nat), do: {:ok, :nat}
  defp refuse_f32_layout_of(_st, :unit), do: {:ok, :unit}
  defp refuse_f32_layout_of(_st, :typ), do: {:ok, :opaque}

  defp refuse_f32_layout_of(st, {:pi, q, a, x, b}) do
    cond do
      erased_qty?(q) and st.type_params and type_type?(a) ->
        {:error, "c:poly_partial"}

      erased_qty?(q) ->
        refuse_f32_layout_of(del_subst(st, x), b)

      st.closures ->
        with {:ok, la} <- refuse_f32_layout_of(st, a),
             {:ok, lb} <- refuse_f32_layout_of(del_subst(st, x), b) do
          {:ok, {:fn, la, lb}}
        end

      true ->
        {:ok, :opaque}
    end
  end

  defp refuse_f32_layout_of(_st, :empty), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, {:idt, _, _, _}), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, {:pathp, _, _, _, _}), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, {:trunc, _}), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, {:quot, _, _}), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, :atom), do: {:ok, {:data, "Atom"}}
  defp refuse_f32_layout_of(_st, :string), do: {:ok, :string}
  defp refuse_f32_layout_of(_st, :bytes), do: {:ok, :slice}
  defp refuse_f32_layout_of(_st, :slice), do: {:ok, :slice}

  defp refuse_f32_layout_of(st, {:var, name}) do
    case Map.fetch(st.spec_env, name) do
      {:ok, {:lay, lay}} ->
        {:ok, lay}

      {:ok, :opaque} ->
        {:ok, :opaque}

      {:ok, {:val, _, _, _}} ->
        refuse_f32_spec_expr(st, {:var, name})

      :error ->
        cond do
          data?(st, name) -> {:ok, {:data, name}}
          Map.has_key?(st.all_specs, name) -> refuse_f32_spec_expr(st, {:var, name})
          true -> {:ok, :opaque}
        end
    end
  end

  defp refuse_f32_layout_of(st, {:def, name}) do
    cond do
      data?(st, name) -> {:ok, {:data, name}}
      Map.has_key?(st.all_specs, name) -> refuse_f32_spec_expr(st, {:def, name})
      true -> {:ok, :opaque}
    end
  end

  defp refuse_f32_layout_of(st, {:app, _, _} = t) do
    {head, args} = app_spine(t, [])

    case head do
      {:var, name} ->
        refuse_f32_app_var(st, t, name, args)

      {:def, name} ->
        refuse_f32_app_def(st, t, name, args)

      {:lam, _, _, _, _} ->
        refuse_f32_spec_expr(st, t)

      _ ->
        with {:ok, hl} <- refuse_f32_layout_of(st, head) do
          refuse_f32_apply_data_args(st, hl, args)
        end
    end
  end

  defp refuse_f32_layout_of(st, {:ann, e, _}), do: refuse_f32_layout_of(st, e)
  defp refuse_f32_layout_of(st, {:rwt, _, _, _, t}), do: refuse_f32_layout_of(st, t)
  defp refuse_f32_layout_of(st, {:rwt, _, _, t}), do: refuse_f32_layout_of(st, t)

  defp refuse_f32_layout_of(st, {:prod, a, b}) do
    with {:ok, la} <- refuse_f32_layout_of(st, a),
         {:ok, lb} <- refuse_f32_layout_of(st, b) do
      {:ok, {:pair, la, lb}}
    end
  end

  defp refuse_f32_layout_of(st, {:stream, a}) do
    with {:ok, lay} <- refuse_f32_layout_of(st, a) do
      {:ok, {:stream, lay}}
    end
  end

  defp refuse_f32_layout_of(st, {:nu, x, {:prod, a, {:var, x}}}) do
    with {:ok, lay} <- refuse_f32_layout_of(del_subst(st, x), a) do
      {:ok, {:stream, lay}}
    end
  end

  defp refuse_f32_layout_of(%{total_layout: true}, {:nu, _, _}), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, {:nu, _, _}), do: {:error, "c:stream"}
  defp refuse_f32_layout_of(%{total_layout: true}, {:nu, _}), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, {:nu, _}), do: {:error, "c:stream"}
  defp refuse_f32_layout_of(_st, :i64), do: {:ok, :i64}
  defp refuse_f32_layout_of(_st, :f32ty), do: {:error, "c:machine"}
  defp refuse_f32_layout_of(_st, {:word, {:ty, :u8}, []}), do: {:ok, :u8}
  defp refuse_f32_layout_of(_st, {:word, {:ty, :u32}, []}), do: {:ok, :u32}
  defp refuse_f32_layout_of(_st, {:word, {:ty, :u64}, []}), do: {:ok, :u64}
  defp refuse_f32_layout_of(_st, {:word, :bool, []}), do: {:ok, :wbool}

  defp refuse_f32_layout_of(_st, {:word, {:optk, k}, []}),
    do: {:ok, {:opt, word_lay(k)}}

  defp refuse_f32_layout_of(st, {:word, :opt, [a]}) do
    with {:ok, lay} <- refuse_f32_layout_of(st, a) do
      {:ok, {:opt, lay}}
    end
  end

  defp refuse_f32_layout_of(st, {:bufty, e}) do
    case buf_elem_kind(st, e) do
      {:ok, ek} ->
        {:ok, {:buf, ek}}

      {:error, _} = err ->
        if st.total_layout, do: {:ok, :opaque}, else: err
    end
  end

  defp refuse_f32_layout_of(%{total_layout: true}, {:word, _, _}), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, {:word, _, _}), do: {:error, "c:unsupported"}
  defp refuse_f32_layout_of(%{total_layout: true}, _t), do: {:ok, :opaque}
  defp refuse_f32_layout_of(_st, t), do: head_refusal(t)

  defp refuse_f32_app_var(st, t, name, args) do
    case Map.fetch(st.spec_env, name) do
      {:ok, {:lay, lay}} ->
        refuse_f32_apply_data_args(st, lay, args)

      {:ok, :opaque} ->
        {:ok, :opaque}

      {:ok, {:val, _, _, _}} ->
        refuse_f32_spec_expr(st, t)

      :error ->
        refuse_f32_app_def(st, t, name, args)
    end
  end

  defp refuse_f32_app_def(st, t, name, args) do
    cond do
      data?(st, name) ->
        refuse_f32_apply_data_args(st, {:data, name}, args)

      Map.has_key?(st.all_specs, name) ->
        refuse_f32_spec_expr(st, t)

      true ->
        {:ok, :opaque}
    end
  end

  defp refuse_f32_apply_data_args(%{closures: true} = st, {:data, name}, args)
       when is_binary(name) do
    with {:ok, lays} <- arg_lays(st, args) do
      {:ok, {:data, name, lays}}
    end
  end

  defp refuse_f32_apply_data_args(%{closures: true} = st, {:data, name, prev}, args)
       when is_binary(name) and is_list(prev) do
    with {:ok, lays} <- arg_lays(st, args) do
      {:ok, {:data, name, prev ++ lays}}
    end
  end

  defp refuse_f32_apply_data_args(st, {:data, name}, args) when is_binary(name) do
    with {:ok, lays} <- arg_lays(st, args) do
      if Enum.any?(lays, &Muro.IR.Check.contains_buf_lay?(&1, %{book: st.book})) do
        {:ok, {:data, name, lays}}
      else
        {:ok, {:data, name}}
      end
    end
  end

  defp refuse_f32_apply_data_args(st, {:data, name, prev}, args)
       when is_binary(name) and is_list(prev) do
    with {:ok, lays} <- arg_lays(st, args) do
      all = prev ++ lays

      if Enum.any?(all, &Muro.IR.Check.contains_buf_lay?(&1, %{book: st.book})) do
        {:ok, {:data, name, all}}
      else
        {:ok, {:data, name}}
      end
    end
  end

  defp refuse_f32_apply_data_args(_st, lay, _args), do: {:ok, lay}

  defp arg_lays(st, args) do
    args
    |> Enum.reduce_while({:ok, []}, fn arg, {:ok, acc} ->
      case arg_lay(st, arg) do
        {:ok, lay} -> {:cont, {:ok, [lay | acc]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      err -> err
    end
  end

  defp refuse_f32_spec_expr(st, t) do
    if f32_dom?(st, t) do
      {:error, "c:machine"}
    else
      case buf_alias_layout(st, t, st.spec_env) do
        {:ok, lay} ->
          {:ok, lay}

        :none ->
          if map_size(st.gfold2) > 0 do
            case gfold2_alias_layout(t, st.book, st.all_specs, st.spec_env, st.closures) do
              {:ok, lay} -> {:ok, lay}
              :none -> {:ok, :opaque}
            end
          else
            {:ok, :opaque}
          end
      end
    end
  end

  defp app_spine({:app, f, a}, acc), do: app_spine(f, [a | acc])
  defp app_spine({:ann, f, _}, acc), do: app_spine(f, acc)
  defp app_spine({:rwt, _, _, _, f}, acc), do: app_spine(f, acc)
  defp app_spine({:rwt, _, _, f}, acc), do: app_spine(f, acc)
  defp app_spine(head, acc), do: {head, acc}

  defp arg_lay(st, t) do
    case refuse_f32_layout_of(st, t) do
      {:ok, lay} ->
        {:ok, lay}

      {:error, "c:machine"} ->
        case whnf_spec(t, st.spec_env, st.all_specs, st.spec_seen, st.spec_fuel, st.book) do
          :out_of_fuel ->
            {:error, "c:machine"}

          {:head, :f32ty, _env, [], _seen, _fuel}
          when st.type_params or map_size(st.gfold2) > 0 ->
            {:ok, :f32}

          {:bound_lay, :f32, [], _seen, _fuel}
          when st.type_params or map_size(st.gfold2) > 0 ->
            {:ok, :f32}

          _ ->
            {:ok, :opaque}
        end

      {:error, _} ->
        {:ok, :opaque}
    end
  end

  defp motive_lay(st, {:lam, _, _, x, body}, scr, _binder),
    do: motive_lay(del_subst(st, x), body, scr, x)

  defp motive_lay(_st, {:var, x}, scr, x), do: {:ok, scr}
  defp motive_lay(st, t, _scr, binder), do: layout_of(del_subst(st, binder), t)

  defp head_refusal(t) do
    case bad_head(t) do
      nil -> {:error, "c:unsupported"}
      reason -> {:error, reason}
    end
  end

  defp bad_head(:f32ty), do: "c:machine"
  defp bad_head({:tensor, _, _}), do: "c:tensor"
  defp bad_head({:addi, _, _}), do: "c:machine"
  defp bad_head({:muli, _, _}), do: "c:machine"
  defp bad_head({:addt, _, _}), do: "c:tensor"
  defp bad_head({:toi64, _}), do: "c:machine"
  defp bad_head({:packi, _, _}), do: "c:tensor"
  defp bad_head({:nu, _}), do: "c:stream"
  defp bad_head({:nu, _, _}), do: "c:stream"
  defp bad_head({:always, _, _, _}), do: "c:stream"
  defp bad_head({:always, _, _}), do: "c:stream"
  defp bad_head({:bisim, _, _}), do: "c:stream"
  defp bad_head(_), do: nil

  defp elab_words(_st, [], _ctx, k), do: {:ok, {[], [], [], k}}

  defp elab_words(st, [t | ts], ctx, k) do
    with {:ok, e} <- elab(st, t, ctx, k),
         {:ok, {tms, lays, steps, k1}} <- elab_words(st, ts, ctx, e.k) do
      {:ok, {[e.tm | tms], [e.lay | lays], e.steps ++ steps, k1}}
    end
  end

  defp word_lay(:u8), do: :u8
  defp word_lay(:u32), do: :u32
  defp word_lay(:u64), do: :u64
  defp word_lay(:i64), do: :i64

  defp f32_lay(op) when op in [:flt, :fle], do: :wbool
  defp f32_lay(_op), do: :f32

  defp lay_kind(:u8), do: :u8
  defp lay_kind(:u32), do: :u32
  defp lay_kind(:u64), do: :u64
  defp lay_kind(:i64), do: :i64
  defp lay_kind(_), do: nil

  defp same_kind(lx, ly) do
    case {lay_kind(lx), lay_kind(ly)} do
      {k, k} when k != nil -> k
      _ -> nil
    end
  end

  defp bin_w(ret, op, [x, y], [lx, ly]) do
    case same_kind(lx, ly) do
      nil -> {:error, "c:unsupported"}
      k -> {:ok, {{:wrd, k, op, [x, y]}, ret.(k)}}
    end
  end

  defp bin_w(_ret, _op, _ts, _ls), do: {:error, "c:unsupported"}

  # wnone has no payload kind. {:opt, :opaque} is a placeholder; the
  # function return layout still comes from the declared type.
  # Arguments that were closed numerals are literals by the time they
  # are elaborated. Compare them here so a constant `u8` test is a
  # boolean, not a comparison rustc rejects as useless.
  defp word_retry(:ton, _tms), do: :stuck
  defp word_retry(:opt, _tms), do: :stuck

  defp word_retry(op, tms) do
    args = Enum.map(tms, &word_value/1)

    if Enum.any?(args, &is_nil/1) do
      :stuck
    else
      Muro.Word.step(op, args)
    end
  end

  defp word_value({:wrd, _k, {:lit, k, n}, []}) when is_integer(n), do: {:word, {:lit, k, n}, []}
  defp word_value({:wrd, _, true, []}), do: {:word, true, []}
  defp word_value({:wrd, _, false, []}), do: {:word, false, []}
  defp word_value(_), do: nil

  defp word_image(st, op, ts, ls) do
    case op do
      :some ->
        word_some_image(st, ts, ls)

      _ ->
        word_image(op, ts, ls)
    end
  end

  defp word_some_image(%{type_params: true}, [t], [lay]) do
    case lay_kind(lay) do
      nil ->
        case lay do
          {:data, name} when is_binary(name) ->
            {:ok, {{:wrd, lay, :some, [t]}, {:opt, lay}}}

          {:data, name, _args} when is_binary(name) ->
            {:ok, {{:wrd, lay, :some, [t]}, {:opt, lay}}}

          {:tparam, _} ->
            {:ok, {{:wrd, lay, :some, [t]}, {:opt, lay}}}

          :string ->
            {:ok, {{:wrd, :string, :some, [t]}, {:opt, :string}}}

          other when other in [:nat, :unit, :wbool] ->
            {:ok, {{:wrd, other, :some, [t]}, {:opt, other}}}

          {:pair, _, _} ->
            {:ok, {{:wrd, lay, :some, [t]}, {:opt, lay}}}

          {:opt, _} ->
            {:ok, {{:wrd, lay, :some, [t]}, {:opt, lay}}}

          _ ->
            {:error, "c:unsupported"}
        end

      k ->
        {:ok, {{:wrd, k, :some, [t]}, {:opt, word_lay(k)}}}
    end
  end

  # `wnone` elaborates as `{:opt, :opaque}`. V turns `opt_payload` on
  # and reads the real payload from the expected `Opt` type. A pair
  # payload stays `c:unsupported` unless `type_params` is set (the
  # clause above). `wsome` of a payload that is still opaque (the arm
  # binder of that `wnone`) stays open the same way, and V fills it
  # from the expected `Opt` type.
  defp word_some_image(%{opt_payload: true}, [t], [{:opt, _} = lay]) do
    {:ok, {{:wrd, lay, :some, [t]}, {:opt, lay}}}
  end

  defp word_some_image(%{opt_payload: true}, [t], [:opaque]) do
    {:ok, {{:wrd, :opaque, :some, [t]}, {:opt, :opaque}}}
  end

  defp word_some_image(st, [t], [lay]), do: word_some_default(st, t, lay)
  defp word_some_image(_st, _ts, _ls), do: {:error, "c:unsupported"}

  defp word_some_default(st, t, lay) do
    case lay_kind(lay) do
      nil ->
        case lay do
          {:data, name} when is_binary(name) ->
            {:ok, {{:wrd, lay, :some, [t]}, {:opt, lay}}}

          {:data, name, _args} when is_binary(name) ->
            ir_lay = emit_lay(st, lay)
            {:ok, {{:wrd, ir_lay, :some, [t]}, {:opt, lay}}}

          :string ->
            {:ok, {{:wrd, :string, :some, [t]}, {:opt, :string}}}

          :f32 ->
            {:ok, {{:wrd, :f32, :some, [t]}, {:opt, :f32}}}

          _ ->
            {:error, "c:unsupported"}
        end

      k ->
        {:ok, {{:wrd, k, :some, [t]}, {:opt, word_lay(k)}}}
    end
  end

  defp word_image({:lit, k, n}, [], []), do: {:ok, {{:wrd, k, {:lit, k, n}, []}, word_lay(k)}}
  defp word_image({:of, k}, [t], [:nat]), do: {:ok, {{:wrd, k, {:of, k}, [t]}, word_lay(k)}}

  defp word_image(:ton, [t], [lay]) do
    case lay_kind(lay) do
      nil -> {:error, "c:unsupported"}
      k -> {:ok, {{:wrd, k, :ton, [t]}, :nat}}
    end
  end

  defp word_image(:add, ts, ls), do: bin_w(&word_lay/1, :add, ts, ls)
  defp word_image(:sub, ts, ls), do: bin_w(&word_lay/1, :sub, ts, ls)
  defp word_image(:mul, ts, ls), do: bin_w(&word_lay/1, :mul, ts, ls)
  defp word_image(:and, ts, ls), do: bin_w(&word_lay/1, :and, ts, ls)
  defp word_image(:or, ts, ls), do: bin_w(&word_lay/1, :or, ts, ls)
  defp word_image(:xor, ts, ls), do: bin_w(&word_lay/1, :xor, ts, ls)

  defp word_image(op, ts, ls) when op in [:cadd, :csub, :cmul, :div, :rem] do
    bin_w(fn k -> {:opt, word_lay(k)} end, op, ts, ls)
  end

  defp word_image(op, ts, ls) when op in [:eq, :lt, :le] do
    bin_w(fn _k -> :wbool end, op, ts, ls)
  end

  defp word_image(:not, [t], [lay]) do
    case lay_kind(lay) do
      nil -> {:error, "c:unsupported"}
      k -> {:ok, {{:wrd, k, :not, [t]}, word_lay(k)}}
    end
  end

  defp word_image(op, [x, a], [lx, :nat]) when op in [:shl, :shr] do
    case lay_kind(lx) do
      nil -> {:error, "c:unsupported"}
      k -> {:ok, {{:wrd, k, op, [x, a]}, word_lay(k)}}
    end
  end

  defp word_image({:cast, k}, [t], [lay]) do
    case lay_kind(lay) do
      nil -> {:error, "c:unsupported"}
      _ -> {:ok, {{:wrd, k, {:cast, k}, [t]}, word_lay(k)}}
    end
  end

  defp word_image(true, [], []), do: {:ok, {{:wrd, :u8, true, []}, :wbool}}
  defp word_image(false, [], []), do: {:ok, {{:wrd, :u8, false, []}, :wbool}}
  defp word_image(:none, [], []), do: {:ok, {{:wrd, :u8, :none, []}, {:opt, :opaque}}}
  defp word_image(_op, _ts, _ls), do: {:error, "c:unsupported"}

  defp pair_halves({:pair, a, b}), do: {a, b}
  defp pair_halves(_), do: {:opaque, :opaque}

  defp uncons_lay({:stream, s}), do: {:pair, s, {:stream, s}}
  defp uncons_lay(_), do: {:pair, :opaque, :opaque}

  defp raw_uncons_lay({:stream, s}), do: {:pair, :opaque, {:stream, s}}
  defp raw_uncons_lay(_), do: {:pair, :opaque, :opaque}

  defp data_key({:data, name}), do: {:ok, name}
  defp data_key({:data, name, _args}), do: {:ok, name}
  defp data_key(_), do: {:error, "c:unsupported"}

  defp index_book(book) do
    Enum.reduce(book, %{datas: %{}, ctors: %{}, defs: %{}}, fn d, acc ->
      cond do
        Map.get(d, :kind) == :data ->
          datas = Map.put_new(acc.datas, d.name, d)

          ctors =
            Enum.reduce(d.ctors, acc.ctors, fn c, cs ->
              Map.put_new(cs, c.name, d)
            end)

          %{acc | datas: datas, ctors: ctors}

        Map.get(d, :kind, :def) not in [:data, :relay, :repr] and
          is_binary(Map.get(d, :name)) and Map.has_key?(d, :type) ->
          %{acc | defs: Map.put_new(acc.defs, d.name, d)}

        true ->
          acc
      end
    end)
  end

  defp find_data(%{datas: datas}, name) do
    case Map.fetch(datas, name) do
      {:ok, d} -> {:ok, d}
      :error -> {:error, "c:unsupported"}
    end
  end

  defp find_data(%{book: book}, name), do: find_data(book, name)

  defp find_data(book, name) when is_list(book) do
    case Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name)) do
      nil -> {:error, "c:unsupported"}
      d -> {:ok, d}
    end
  end

  defp data?(%{datas: datas}, name), do: Map.has_key?(datas, name)
  defp data?(%{book: book}, name), do: data?(book, name)

  defp data?(book, name) when is_list(book) do
    Enum.any?(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp data_of_ctor(%{ctors: ctors}, name), do: Map.get(ctors, name)
  defp data_of_ctor(%{book: book}, name), do: data_of_ctor(book, name)

  defp data_of_ctor(book, name) when is_list(book) do
    Enum.find(book, fn
      %{kind: :data, ctors: cs} -> Enum.any?(cs, &(&1.name == name))
      _ -> false
    end)
  end

  defp find_def(%{defs: defs}, name), do: Map.get(defs, name)
  defp find_def(%{book: book}, name), do: find_def(book, name)

  defp find_def(book, name) when is_list(book) do
    Enum.find(book, fn d ->
      Map.get(d, :kind, :def) not in [:data, :relay, :repr] and Map.get(d, :name) == name and
        Map.has_key?(d, :type)
    end)
  end

  defp seed_ctx(st, q, name, lay, raw_lay, ctx) do
    if erased_qty?(q), do: [{:gone, name} | ctx], else: [live(st, name, lay, raw_lay, nil) | ctx]
  end

  defp seed_param(q, name, lay) do
    if erased_qty?(q), do: [], else: [{name, lay, live_grade(q)}]
  end

  defp cap_params(caps), do: Enum.map(caps, fn {name, lay, _} -> {name, lay, :reuse} end)
  defp cap_terms(caps), do: Enum.map(caps, fn {name, _, tm} -> {name, tm} end)

  defp peel_fold({:lam, q, _, b, {:lam, q2, _, r, {:lam, q3, _, a, body}}}) do
    if erased_qty?(q) or erased_qty?(q2) or erased_qty?(q3) do
      :error
    else
      {:ok, b, q, r, q2, a, q3, body}
    end
  end

  defp peel_fold(_), do: :error

  defp fold_captures(st, body, binders, ctx) do
    body
    |> free_names(MapSet.new(binders))
    |> uniq()
    |> Enum.flat_map(fn name ->
      case lookup(ctx, name) do
        {:live, lay, _raw_lay} -> [{name, emit_lay(st, lay), {:var, name}}]
        _ -> []
      end
    end)
  end

  defp closed_utf8({:slit, bin}) when is_binary(bin), do: {:ok, bin}

  defp closed_utf8({:scat, a, b}) do
    case {closed_utf8(a), closed_utf8(b)} do
      {{:ok, x}, {:ok, y}} -> {:ok, x <> y}
      _ -> :open
    end
  end

  defp closed_utf8(_), do: :open

  defp captures(st, body, binder, ctx) do
    body
    |> free_names(MapSet.new([binder]))
    |> uniq()
    |> Enum.flat_map(fn name ->
      case lookup(ctx, name) do
        {:live, lay, _raw_lay} -> [{name, emit_lay(st, lay), {:var, name}}]
        _ -> []
      end
    end)
  end

  @doc false
  def free_names({:var, name}, bound) do
    if MapSet.member?(bound, name), do: [], else: [name]
  end

  def free_names({:lam, _, a, x, t}, bound) do
    free_names(a, bound) ++ free_names(t, MapSet.put(bound, x))
  end

  def free_names({:pi, _, a, x, b}, bound) do
    free_names(a, bound) ++ free_names(b, MapSet.put(bound, x))
  end

  def free_names({:letp, e, a, b, t}, bound) do
    free_names(e, bound) ++ free_names(t, bound |> MapSet.put(a) |> MapSet.put(b))
  end

  def free_names({:mnat, e, x, p, z, y, s}, bound) do
    free_names(e, bound) ++
      free_names(p, MapSet.put(bound, x)) ++
      free_names(z, bound) ++ free_names(s, MapSet.put(bound, y))
  end

  def free_names({:matom, e, x, p, bs}, bound) do
    free_names(e, bound) ++
      free_names(p, MapSet.put(bound, x)) ++
      Enum.flat_map(bs, fn {_n, body} -> free_names(body, bound) end)
  end

  def free_names({:mdata, e, x, p, bs}, bound) do
    free_names(e, bound) ++
      free_names(p, MapSet.put(bound, x)) ++
      Enum.flat_map(bs, fn {_c, binders, body} ->
        free_names(body, Enum.reduce(binders, bound, &MapSet.put(&2, &1)))
      end)
  end

  def free_names({:memp, e, x, p}, bound) do
    free_names(e, bound) ++ free_names(p, MapSet.put(bound, x))
  end

  def free_names({:munit, e, x, p, u}, bound) do
    free_names(e, bound) ++ free_names(p, MapSet.put(bound, x)) ++ free_names(u, bound)
  end

  def free_names({tag, e, x, p, bs}, bound) when tag in [:mwbool, :mopt] do
    free_names(e, bound) ++
      free_names(p, MapSet.put(bound, x)) ++
      Enum.flat_map(bs, fn {_c, binders, body} ->
        free_names(body, Enum.reduce(binders, bound, &MapSet.put(&2, &1)))
      end)
  end

  def free_names({:rwt, e, x, p, t}, bound) do
    free_names(e, bound) ++ free_names(p, MapSet.put(bound, x)) ++ free_names(t, bound)
  end

  def free_names({:pathp, x, ty, a, b}, bound) do
    free_names(ty, MapSet.put(bound, x)) ++ free_names(a, bound) ++ free_names(b, bound)
  end

  def free_names({:plam, x, t}, bound) do
    free_names(t, MapSet.put(bound, x))
  end

  def free_names({:coe, r, s, i, a, e}, bound) do
    free_names(r, bound) ++
      free_names(s, bound) ++ free_names(a, MapSet.put(bound, i)) ++ free_names(e, bound)
  end

  def free_names({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, bound) do
    free_names(r, bound) ++
      free_names(s, bound) ++
      free_names(a, MapSet.put(bound, j)) ++
      free_names(x, bound) ++
      free_names(u0, MapSet.put(bound, k0)) ++
      free_names(u1, MapSet.put(bound, k1)) ++
      free_names(c, MapSet.put(bound, jc))
  end

  def free_names({:nu, x, t}, bound) do
    free_names(t, MapSet.put(bound, x))
  end

  def free_names({:unf, s, {:lam, _, a, x, t}}, bound) do
    free_names(s, bound) ++ free_names(a, bound) ++ free_names(t, MapSet.put(bound, x))
  end

  def free_names(t, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.flat_map(&free_names(&1, bound))
  end

  def free_names(t, bound) when is_list(t), do: Enum.flat_map(t, &free_names(&1, bound))
  def free_names(_t, _bound), do: []

  defp uniq(xs), do: uniq(xs, MapSet.new(), [])
  defp uniq([], _seen, acc), do: Enum.reverse(acc)

  defp uniq([x | xs], seen, acc) do
    if MapSet.member?(seen, x) do
      uniq(xs, seen, acc)
    else
      uniq(xs, MapSet.put(seen, x), [x | acc])
    end
  end

  defp lookup([{:live, name, lay, raw_lay} | _], name), do: {:live, lay, raw_lay}
  defp lookup([{:live, name, lay, raw_lay, _ty} | _], name), do: {:live, lay, raw_lay}
  defp lookup([{:gone, name} | _], name), do: :gone
  defp lookup([{:erased_val, name, _, _} | _], name), do: :gone
  defp lookup([{:tparam, name, _lay} | _], name), do: :gone
  defp lookup([_ | rest], name), do: lookup(rest, name)
  defp lookup([], _name), do: :miss

  # The type a live binder was bound at, as `{type, %{}}`, or nil.
  defp lookup_ty([{:live, name, _lay, _raw_lay, ty} | _], name),
    do: if(ty == nil, do: nil, else: {ty, %{}})

  defp lookup_ty([{:live, name, _lay, _raw_lay} | _], name), do: nil
  defp lookup_ty([{:gone, name} | _], name), do: nil
  defp lookup_ty([{:erased_val, name, _, _} | _], name), do: nil
  defp lookup_ty([{:tparam, name, _lay} | _], name), do: nil
  defp lookup_ty([_ | rest], name), do: lookup_ty(rest, name)
  defp lookup_ty([], _name), do: nil

  # A live binder of known type. Only `closures: true` reads the type.
  defp live(%{closures: true}, name, lay, raw_lay, ty), do: {:live, name, lay, raw_lay, ty}
  defp live(_st, name, lay, raw_lay, _ty), do: {:live, name, lay, raw_lay}

  defp fresh(ctx), do: fresh("b#{length(ctx)}", ctx)

  defp fresh(name, ctx) do
    if Enum.any?(ctx, fn
         {:live, ^name, _, _} -> true
         {:live, ^name, _, _, _} -> true
         {:gone, ^name} -> true
         {:erased_val, ^name, _, _} -> true
         {:tparam, ^name, _} -> true
         _ -> false
       end) do
      fresh(name <> "_", ctx)
    else
      name
    end
  end

  # The pair layout is only on the type_params image. Other backends and
  # passes match `{:letp, a, b, e, body}` and keep seeing that tuple.
  defp letp_tm(%{type_params: true}, a, b, lay, e, body), do: {:letp, a, b, lay, e, body}
  defp letp_tm(%{match_args: true}, a, b, lay, e, body), do: {:letp, a, b, lay, e, body}
  defp letp_tm(_st, a, b, _lay, e, body), do: {:letp, a, b, e, body}

  # The kind is only on the closure image. C, Rust, and Zig match
  # `{:match, scrut, arms}` and must keep seeing that tuple.
  defp match_tm(%{closures: true}, scrut, kind, arms), do: {:match, scrut, kind, arms}
  defp match_tm(_st, scrut, _kind, arms), do: {:match, scrut, arms}

  defp match_data_kind(%{type_params: true}, dname, {:data, dname, args}) when is_list(args),
    do: {:data, dname, args}

  # Same shape as the Opt kind, which keeps its payload from `ee.lay`.
  # Only a concrete layout is kept. `:opaque` would print as `MuroUnit`.
  defp match_data_kind(%{match_args: true}, dname, {:data, dname, args} = lay)
       when is_list(args) do
    if match_arg_lay?(lay), do: lay, else: {:data, dname}
  end

  defp match_data_kind(_st, dname, _lay), do: {:data, dname}

  defp match_arg_lay?(k)
       when k in [:nat, :unit, :string, :slice, :wbool, :u8, :u32, :u64, :i64],
       do: true

  defp match_arg_lay?({:opt, p}), do: match_arg_lay?(p)
  defp match_arg_lay?({:pair, a, b}), do: match_arg_lay?(a) and match_arg_lay?(b)
  defp match_arg_lay?({:data, n}) when is_binary(n), do: true

  defp match_arg_lay?({:data, _n, args}) when is_list(args),
    do: Enum.all?(args, &match_arg_lay?/1)

  defp match_arg_lay?({:stream, a}), do: match_arg_lay?(a)
  defp match_arg_lay?({:stream, a, b}), do: match_arg_lay?(a) and match_arg_lay?(b)
  defp match_arg_lay?(_), do: false

  defp wbool_arms([{"wtrue", [], _}, {"wfalse", [], _}]), do: :ok
  defp wbool_arms(_), do: {:error, "c:unsupported"}

  defp opt_arms([{"wsome", [_], _}, {"wnone", [], _}]), do: :ok
  defp opt_arms(_), do: {:error, "c:unsupported"}

  defp opt_payload_lay({:opt, pay}), do: pay
  defp opt_payload_lay(_), do: :opaque

  defp elab_wbool_arms(st, [{"wtrue", [], t}, {"wfalse", [], f}], rlay, ctx, k) do
    with {:ok, te} <- elab(st, t, ctx, k),
         {t_tm, k1} = coerce_opt_tm(st, te.tm, te.lay, rlay, ctx, te.k, false),
         {:ok, fe} <- elab(st, f, ctx, k1) do
      {f_tm, k2} = coerce_opt_tm(st, fe.tm, fe.lay, rlay, ctx, fe.k, false)
      arms = [{:arm, "wtrue", [], t_tm}, {:arm, "wfalse", [], f_tm}]
      {:ok, {arms, te.steps ++ fe.steps, k2}}
    end
  end

  defp elab_opt_arms(st, [{"wsome", [y], s}, {"wnone", [], n}], pay, y_raw_lay, rlay, ctx, k) do
    yctx = [live(st, y, pay, y_raw_lay, nil) | ctx]

    with {:ok, se} <- elab(st, s, yctx, k),
         {s_tm, k1} = coerce_opt_tm(st, se.tm, se.lay, rlay, yctx, se.k, false),
         {:ok, ne} <- elab(st, n, ctx, k1) do
      {n_tm, k2} = coerce_opt_tm(st, ne.tm, ne.lay, rlay, ctx, ne.k, false)
      arms = [{:arm, "wsome", [y], s_tm}, {:arm, "wnone", [], n_tm}]
      {:ok, {arms, se.steps ++ ne.steps, k2}}
    end
  end

  defp ok(tm, lay, steps, k), do: {:ok, %{tm: tm, lay: lay, raw_lay: lay, steps: steps, k: k}}

  defp ok_raw(tm, lay, raw_lay, steps, k),
    do: {:ok, %{tm: tm, lay: lay, raw_lay: raw_lay, steps: steps, k: k}}

  # -- grades ----------------------------------------------------------------

  @doc """
  The live IR grade of a binder quantity. Erased binders are dropped
  before this is consulted; a leftover `:erased` is read as `:affine`.
  """
  def live_grade(q) do
    case Grade.kernel_qty(q) do
      g when g in @live_grades -> g
      :erased -> :affine
    end
  end

  @doc "True when `q` is erased, including `{:grade, 0, t}`."
  def erased_qty?(q), do: Grade.kernel_qty(q) == :erased

  @doc "True when `g` is a live IR grade."
  def grade?(g), do: g in @live_grades

  @doc "The binder name of a parameter."
  def param_name({n, _lay}), do: n
  def param_name({n, _lay, _g}), do: n

  @doc "The layout of a parameter."
  def param_lay({_n, lay}), do: lay
  def param_lay({_n, lay, _g}), do: lay

  @doc "The grade of a parameter. A two-field parameter is `:reuse`."
  def param_grade({_n, _lay}), do: :reuse
  def param_grade({_n, _lay, g}), do: g

  @doc "A name-to-layout map of `params`."
  def param_lays(params) when is_list(params) do
    Map.new(params, fn p -> {param_name(p), param_lay(p)} end)
  end

  @doc """
  Rewrite a function image so every parameter is `{name, layout, grade}`
  and every let is `{:let, name, layout, grade, val, body}`. A missing
  grade is `:reuse`. Used by `Muro.IR.Share` so a hand-built image is
  accepted.
  """
  def normalize_fun(fun) when is_map(fun) do
    %{fun | params: Enum.map(fun.params, &normalize_param/1), body: normalize_tm(fun.body)}
  end

  @doc "Rewrite a term the same way `normalize_fun/1` rewrites a body."
  def normalize_term(t), do: normalize_tm(t)

  defp normalize_param({n, _lay, _g} = p) when is_binary(n), do: p
  defp normalize_param({n, lay}) when is_binary(n), do: {n, lay, :reuse}

  defp normalize_tm({:gfold2, _} = t), do: t

  defp normalize_tm({:let, x, lay, g, v, b}) when is_atom(g),
    do: {:let, x, lay, g, normalize_tm(v), normalize_tm(b)}

  defp normalize_tm({:let, x, lay, v, b}),
    do: {:let, x, lay, :reuse, normalize_tm(v), normalize_tm(b)}

  defp normalize_tm({:lam, name, lay, g, body}) when is_binary(name) and g in @live_grades,
    do: {:lam, name, lay, g, normalize_tm(body)}

  defp normalize_tm({:lam, name, lay, body}) when is_binary(name),
    do: {:lam, name, lay, :reuse, normalize_tm(body)}

  defp normalize_tm({:letp, a, b, e, body}),
    do: {:letp, a, b, normalize_tm(e), normalize_tm(body)}

  defp normalize_tm({:letp, a, b, lay, e, body}),
    do: {:letp, a, b, lay, normalize_tm(e), normalize_tm(body)}

  defp normalize_tm({:with_buf, elem, len, init, bname, bgrade, body})
       when is_binary(bname) and bgrade in @live_grades do
    {:with_buf, elem, normalize_tm(len), normalize_tm(init), bname, bgrade, normalize_tm(body)}
  end

  defp normalize_tm({:match, s, arms}) when is_list(arms) do
    {:match, normalize_tm(s), Enum.map(arms, &normalize_arm/1)}
  end

  defp normalize_tm({:match, s, lay, arms}) when is_list(arms) do
    {:match, normalize_tm(s), lay, Enum.map(arms, &normalize_arm/1)}
  end

  defp normalize_tm(t) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.map(&normalize_child/1)
    |> List.to_tuple()
  end

  defp normalize_tm(t) when is_list(t), do: Enum.map(t, &normalize_tm/1)
  defp normalize_tm(t), do: t

  defp normalize_arm({:arm, c, ns, tm}), do: {:arm, c, ns, normalize_tm(tm)}

  defp normalize_child(t) when is_tuple(t) or is_list(t), do: normalize_tm(t)
  defp normalize_child(t), do: t
end
