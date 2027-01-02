defmodule Muro.IR.Check do
  @moduledoc """
  Validates a `Muro.IR` image.

  `check/1` and `check/2` walk every function after `Muro.IR.elaborate/2`
  or `Muro.IR.Share`. They report well-scopedness, layout and arity
  agreement, the absence of erased survivors in live positions, grade
  accounting along paths, arm exhaustiveness when a book is given, and
  that closure forms appear only in the closures image.

  Grades are `:linear` (used once on every live path), `:affine` (used at
  most once on any path), and `:reuse` (unrestricted). An `:abort` path
  is bottom: it does not require leftover linear binders, but uses that
  already happened still count. If every arm is `:abort`, the match is
  unreachable. Compiler-introduced CSE lets are `:reuse`. After Share
  prunes a path, an unused `:linear` binder — a body let, or a
  parameter whose only use was dropped — is downgraded to `:affine`
  (`relax_fun/1`).

  Captures under `{:lam, ...}` are charged at formation, as in
  `Muro.Grade` and `agda/Muro/Grade.agda` (`rest` after `pop`). A
  `:reuse` binding, argument, or constructor field that mentions a
  `:linear` or `:affine` variable is refused, because copying that value
  would copy the capture.

  `letp` binders are `:affine`, as in `Muro.Check` (⇐-letp). The
  predecessor of `suc` or `wsome` takes `pred_qty` from the scrutinee:
  `:reuse` under a `:reuse` variable, `:linear` under `%1`, and
  `:affine` otherwise. Constructor field grades and binder counts are
  taken from the book; without a book they are not guessed (a missing
  book does not default those fields to `:reuse`).

  ## Loops

  `{:loop, caps, octet, rest, acc, z, s, stop, body}` (`Muro.IR.Loop`)
  is checked as the fold it replaced: the capture terms, `z`, and `s`
  in the enclosing scope, in that order, and `body` as the body of a
  closed function whose parameters are the captures, the octet
  (`:u8`), the rest (`:slice`), and the accumulator, with their own
  grades. A variable of the enclosing scope in `body` is free. The
  binders are distinct, `z` and `body` agree with the accumulator's
  layout, and `s` is a slice. A `{v, test}` stop is checked with only
  `v`, at the accumulator's layout, in scope, and is a `:u64`.

  `{:inout, f, args}` is checked as the call `{:call, f, args}`, and
  also: `f` has `inout: p`, the argument in `p`'s place is the
  accumulator of the innermost enclosing loop, no other argument
  mentions it, and the call is in tail position of that loop's body
  (through `let`, `letp`, and match arms that do not rebind the
  accumulator), so nothing reads the old value after `f` updates it.
  That accumulator is `:linear` or `:affine`, so no copy of the old
  value is kept either. A function with `inout: p` has a parameter `p`
  whose layout is the return layout, a by-value struct when a book is
  given (`Muro.IR.Rep.value_lay?/2`).
  """

  alias Muro.IR

  @live_grades [:linear, :affine, :reuse]

  @doc """
  Check a list of IR functions.

  Options:

    * `:book` — the named book, used for constructor fields, field
      grades, and exhaustiveness. Without it those checks are skipped
      rather than defaulted to `:reuse`. An unknown constructor or a
      wrong binder count is an error when a book is given.
    * `:closures` — `true` when the image was elaborated with
      `closures: true`. When omitted, it is inferred from the image.
  """
  def check(funs, opts \\ []) when is_list(funs) do
    missing = Enum.flat_map(funs, &ungraded_errors/1)
    funs = Enum.map(funs, &IR.normalize_fun/1)
    closures? = Keyword.get(opts, :closures, closures_image?(funs))

    {by_name, steps_by_name} = fun_maps(funs)

    ctx = %{
      by_name: by_name,
      steps_by_name: steps_by_name,
      book: Keyword.get(opts, :book),
      closures: closures?
    }

    errors =
      (missing ++ Enum.flat_map(funs, &check_fun(&1, ctx)))
      |> Enum.uniq()

    case errors do
      [] -> :ok
      list -> {:error, list}
    end
  end

  # -- shared with Muro.IR.Anf and Muro.IR.Rep ----------------------------
  #
  # A later pass that adds binders keeps them in the same environment
  # this module checks with: `%{name => %{grade: g, lay: lay}}`.

  @doc false
  # The context `infer_layout/3` and `arm_env/5` read: the callees by
  # name, the book, and whether the image is the closures image.
  def layout_ctx(funs, opts \\ []) when is_list(funs) do
    funs = Enum.map(funs, &IR.normalize_fun/1)
    {by_name, steps_by_name} = fun_maps(funs)

    %{
      by_name: by_name,
      steps_by_name: steps_by_name,
      book: Keyword.get(opts, :book),
      closures: Keyword.get(opts, :closures, closures_image?(funs))
    }
  end

  # Keep source runs (`by_name`) and generated stream/fold steps
  # (`steps_by_name`) separate so a source run named `step0` never
  # shadows a generated `step0` fold step, while still falling back to
  # any matching function in hand-built IR unit tests.
  defp fun_maps(funs) do
    all = Map.new(funs, &{&1.name, &1})
    source = for f <- funs, not Map.get(f, :generated, false), into: %{}, do: {f.name, f}
    generated = for f <- funs, Map.get(f, :generated, false), into: %{}, do: {f.name, f}
    {Map.merge(all, source), Map.merge(all, generated)}
  end

  @doc false
  # The layout this module infers for `t`, `:unknown` when it has none.
  def infer_layout(t, env, ctx), do: infer(t, env, ctx)

  @doc false
  # The `:linear` and `:affine` variables `t` mentions free, in order.
  def restricted_vars(t, env), do: t |> restricted_free(env, MapSet.new()) |> Enum.uniq()

  @doc false
  # The grade a closure gets when it is the value of a let.
  def arg_grade_of(t), do: arg_grade(t)

  @doc false
  # True when `lay` is or transitively contains a `{:buf, _}` field.
  def contains_buf_lay?(lay, ctx), do: contains_buf_lay?(lay, ctx, MapSet.new())

  @doc false
  # Result layout of constructor `cname` of `dname`. A polymorphic data
  # type instantiated with a buffer keeps `{:data, name, arg_lays}`.
  # Every other constructor stays `{:data, name}`.
  def con_result_lay(book, dname, cname, arg_lays)
      when is_binary(dname) and is_binary(cname) and is_list(arg_lays) do
    case con_inst_layout(%{book: book}, dname, cname, arg_lays) do
      {:data, _, _} = lay -> lay
      :same -> {:data, dname}
    end
  end

  @doc false
  # `env` with the binders of `arm` added, as the arm body is checked.
  def arm_env(scrut, scrut_lay, {:arm, tag, names, _tm}, env, ctx) do
    grades = arm_field_grades(scrut, scrut_lay, tag, names, env, ctx)
    bind_arm(names, arm_field_lays(scrut_lay, tag, names, ctx), grades, env)
  end

  defp bind_arm(names, lays, grades, env) do
    case grades do
      {:ok, gs} ->
        names
        |> Enum.zip(lays)
        |> Enum.zip(pad_grades(gs, names))
        |> Enum.reduce(env, fn {{n, lay}, g}, env ->
          Map.put(env, n, %{grade: g, lay: lay})
        end)

      :unknown ->
        Enum.zip(names, lays)
        |> Enum.reduce(env, fn {n, lay}, env ->
          Map.put(env, n, %{grade: :unknown, lay: lay})
        end)
    end
  end

  defp closures_image?(funs) do
    Enum.any?(funs, fn fun ->
      Enum.any?(fun.params, fn p -> fn_lay?(IR.param_lay(p)) end) or
        fn_lay?(fun.ret) or has_closure_form?(fun.body)
    end)
  end

  defp fn_lay?({:fn, _, _}), do: true
  defp fn_lay?({:pair, a, b}), do: fn_lay?(a) or fn_lay?(b)
  defp fn_lay?({:stream, a}), do: fn_lay?(a)
  defp fn_lay?({:opt, a}), do: fn_lay?(a)
  defp fn_lay?(_), do: false

  defp erased_in_lay?(:erased), do: true
  defp erased_in_lay?({:pair, a, b}), do: erased_in_lay?(a) or erased_in_lay?(b)
  defp erased_in_lay?({:opt, a}), do: erased_in_lay?(a)
  defp erased_in_lay?({:stream, a}), do: erased_in_lay?(a)
  defp erased_in_lay?({:fn, a, b}), do: erased_in_lay?(a) or erased_in_lay?(b)
  defp erased_in_lay?({:data, _, args}) when is_list(args), do: Enum.any?(args, &erased_in_lay?/1)
  defp erased_in_lay?(_), do: false

  defp has_closure_form?({:lam, name, _, g, _})
       when is_binary(name) and g in @live_grades,
       do: true

  defp has_closure_form?({:appv, _, _}), do: true
  defp has_closure_form?({:data, _, args}) when is_list(args), do: true
  defp has_closure_form?({:match, _, lay, arms}) when not is_list(lay) and is_list(arms), do: true

  defp has_closure_form?({:let, _x, _lay, _g, val, body}),
    do: has_closure_form?(val) or has_closure_form?(body)

  defp has_closure_form?({:loop, caps, _o, _r, _acc, z, s, stop, body}) do
    Enum.any?(caps, fn {_, _, _, tm} -> has_closure_form?(tm) end) or
      has_closure_form?(z) or has_closure_form?(s) or
      (match?({_, _}, stop) and has_closure_form?(elem(stop, 1))) or
      has_closure_form?(body)
  end

  defp has_closure_form?({:gfold2, _}), do: false

  defp has_closure_form?(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&has_closure_form?/1)

  defp has_closure_form?(t) when is_list(t), do: Enum.any?(t, &has_closure_form?/1)
  defp has_closure_form?(_), do: false

  defp check_fun(fun, ctx) do
    names = Enum.map(fun.params, &IR.param_name/1)

    param_errors =
      fun.params
      |> Enum.with_index()
      |> Enum.flat_map(fn {p, i} ->
        n = IR.param_name(p)
        lay = IR.param_lay(p)
        g = IR.param_grade(p)

        cond do
          g not in @live_grades ->
            ["#{fun.name}: parameter #{n} has invalid grade #{inspect(g)}"]

          erased_in_lay?(lay) ->
            ["#{fun.name}: parameter #{n} has erased layout"]

          not ctx.closures and fn_lay?(lay) ->
            ["#{fun.name}: closure layout on parameter #{n} outside the closures image"]

          n in Enum.take(names, i) ->
            ["#{fun.name}: duplicate parameter #{n}"]

          g == :reuse and contains_buf_lay?(lay, ctx) ->
            ["#{fun.name}: parameter #{n} has buffer layout with :reuse grade"]

          true ->
            []
        end
      end)

    ret_errors =
      cond do
        erased_in_lay?(fun.ret) ->
          ["#{fun.name}: return has erased layout"]

        not ctx.closures and fn_lay?(fun.ret) ->
          ["#{fun.name}: closure return layout outside the closures image"]

        true ->
          []
      end

    env =
      Map.new(fun.params, fn p ->
        {IR.param_name(p), %{grade: IR.param_grade(p), lay: IR.param_lay(p)}}
      end)

    {paths, body_errors} = check_tm(fun.body, env, fun, ctx)

    grade_errors =
      Enum.flat_map(fun.params, fn p ->
        n = IR.param_name(p)
        path_grade_errors(fun.name, n, IR.param_grade(p), paths)
      end)

    ret_agree = layout_agree(fun, "return", infer(fun.body, env, ctx), fun.ret)

    param_errors ++
      ret_errors ++
      body_errors ++
      grade_errors ++
      ret_agree ++ inout_param_errors(fun, ctx) ++ placement(ctx, fun, fun.body, nil)
  end

  # -- loops and in-place calls -------------------------------------------

  defp inout_param_errors(fun, ctx) do
    case Map.get(fun, :inout) do
      nil ->
        []

      name ->
        case Enum.find(fun.params, &(IR.param_name(&1) == name)) do
          nil ->
            ["#{fun.name}: inout #{inspect(name)} is not a parameter"]

          p ->
            lay = IR.param_lay(p)

            cond do
              lay != fun.ret ->
                ["#{fun.name}: inout parameter #{name} does not have the return layout"]

              ctx.book != nil and not Muro.IR.Rep.value_lay?(ctx.book, lay) ->
                ["#{fun.name}: inout parameter #{name} is not a by-value struct"]

              true ->
                []
            end
        end
    end
  end

  # `acc` is the accumulator a tail `{:inout, ...}` may update here, or
  # nil outside a loop body's tail.
  defp placement(ctx, fun, {:inout, f, args}, acc) when is_list(args) do
    here =
      cond do
        acc == nil ->
          ["#{fun.name}: inout call #{f} outside the tail of a loop body"]

        match?({:unrestricted, _}, acc) ->
          ["#{fun.name}: inout call #{f} updates the :reuse accumulator #{elem(acc, 1)}"]

        Muro.IR.Loop.acc_slot(args, acc) == :error ->
          ["#{fun.name}: inout call #{f} does not pass the accumulator #{acc} once"]

        true ->
          inout_slot_errors(ctx, fun, f, args, acc)
      end

    here ++ placement(ctx, fun, args, nil)
  end

  defp placement(ctx, fun, {:loop, caps, _o, _r, a, z, s, stop, body}, _acc) do
    stop_tm =
      case stop do
        {_v, test} -> [test]
        _ -> []
      end

    placement(ctx, fun, Enum.map(caps, &elem(&1, 3)) ++ [z, s] ++ stop_tm, nil) ++
      placement(ctx, fun, body, loop_acc(a))
  end

  defp placement(ctx, fun, {:let, x, _lay, _g, v, b}, acc),
    do: placement(ctx, fun, v, nil) ++ placement(ctx, fun, b, unless_bound(acc, [x]))

  defp placement(ctx, fun, {:letp, a, b, e, body}, acc),
    do: placement(ctx, fun, e, nil) ++ placement(ctx, fun, body, unless_bound(acc, [a, b]))

  defp placement(ctx, fun, {:match, s, arms}, acc) when is_list(arms),
    do: placement(ctx, fun, s, nil) ++ placement_arms(ctx, fun, arms, acc)

  defp placement(ctx, fun, {:match, s, _lay, arms}, acc) when is_list(arms),
    do: placement(ctx, fun, s, nil) ++ placement_arms(ctx, fun, arms, acc)

  defp placement(ctx, fun, t, _acc) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.flat_map(&placement(ctx, fun, &1, nil))

  defp placement(ctx, fun, t, _acc) when is_list(t),
    do: Enum.flat_map(t, &placement(ctx, fun, &1, nil))

  defp placement(_ctx, _fun, _t, _acc), do: []

  defp placement_arms(ctx, fun, arms, acc) do
    Enum.flat_map(arms, fn
      {:arm, _c, names, tm} -> placement(ctx, fun, tm, unless_bound(acc, names))
      other -> placement(ctx, fun, other, nil)
    end)
  end

  defp unless_bound(nil, _names), do: nil
  defp unless_bound({:unrestricted, x} = acc, names), do: if(x in names, do: nil, else: acc)
  defp unless_bound(acc, names), do: if(acc in names, do: nil, else: acc)

  # The accumulator an in-place call may update. A `:reuse` one is
  # remembered only to name it in the error.
  defp loop_acc({n, _lay, g}) when g in [:linear, :affine], do: n
  defp loop_acc({n, _lay, _g}), do: {:unrestricted, n}
  defp loop_acc(_), do: nil

  defp inout_slot_errors(ctx, fun, f, args, acc) do
    {:ok, i} = Muro.IR.Loop.acc_slot(args, acc)

    case fun_inout(f, ctx) do
      {:ok, nil} ->
        ["#{fun.name}: inout call #{f}, which has no inout parameter"]

      {:ok, params, name} ->
        if IR.param_name(Enum.at(params, i, {nil, nil, nil})) == name,
          do: [],
          else: ["#{fun.name}: inout call #{f} passes #{acc} outside its inout parameter"]

      :unknown ->
        []
    end
  end

  defp fun_inout(f, ctx) do
    case Map.fetch(ctx.by_name, f) do
      {:ok, callee} ->
        case Map.get(callee, :inout) do
          nil -> {:ok, nil}
          name -> {:ok, callee.params, name}
        end

      :error ->
        :unknown
    end
  end

  defp path_grade_errors(fun, name, grade, paths) do
    Enum.flat_map(paths, fn path ->
      n = Map.get(uses_of(path), name, 0)

      cond do
        dead?(path) and n <= 1 ->
          []

        true ->
          grade_error(fun, name, grade, n)
      end
    end)
  end

  defp grade_error(_fun, _name, :linear, 1), do: []

  defp grade_error(fun, name, :linear, n),
    do: ["#{fun}: linear binder #{name} used #{n} time(s) on a path"]

  defp grade_error(fun, name, :affine, n) when n > 1,
    do: ["#{fun}: affine binder #{name} used #{n} times on a path"]

  defp grade_error(_fun, _name, _g, _n), do: []

  # -- term walk --------------------------------------------------------

  defp check_tm({:var, x}, env, fun, _ctx) do
    case env do
      %{^x => %{lay: :erased}} ->
        {[{:live, %{}}], ["#{fun.name}: erased variable #{x} used in a live position"]}

      %{^x => _} ->
        {[{:live, %{x => 1}}], []}

      _ ->
        {[{:live, %{}}], ["#{fun.name}: free variable #{x}"]}
    end
  end

  defp check_tm({:let, x, :erased, g, val, body}, env, fun, ctx) do
    errors =
      cond do
        g not in @live_grades ->
          ["#{fun.name}: let #{x} has invalid grade #{inspect(g)}"]

        val != :ze ->
          ["#{fun.name}: erased let #{x} does not bind Ze"]

        true ->
          []
      end

    env1 = Map.put(env, x, %{grade: g, lay: :erased})
    {bpaths, berr} = check_tm(body, env1, fun, ctx)

    used =
      Enum.flat_map(bpaths, fn p ->
        if Map.get(uses_of(p), x, 0) > 0,
          do: ["#{fun.name}: erased variable #{x} used in a live position"],
          else: []
      end)

    {Enum.map(bpaths, &drop_binder(&1, x)), errors ++ berr ++ used}
  end

  defp check_tm({:let, x, lay, g, val, body}, env, fun, ctx) do
    errors =
      cond do
        g not in @live_grades ->
          ["#{fun.name}: let #{x} has invalid grade #{inspect(g)}"]

        erased_in_lay?(lay) ->
          ["#{fun.name}: let #{x} has erased layout"]

        g == :reuse and contains_buf_lay?(lay, ctx) ->
          ["#{fun.name}: let #{x} has buffer layout with :reuse grade"]

        true ->
          []
      end

    {vpaths, verr} = check_tm(val, env, fun, ctx)
    errors = errors ++ verr ++ layout_agree(fun, "let #{x}", infer(val, env, ctx), lay)
    errors = errors ++ reuse_capture_errors(fun, "let #{x}", g, val, env, lay, ctx)

    env1 = Map.put(env, x, %{grade: g, lay: lay, arg_grade: arg_grade(val)})
    {bpaths, berr} = check_tm(body, env1, fun, ctx)
    gerr = path_grade_errors(fun.name, x, g, bpaths)

    {seq(vpaths, Enum.map(bpaths, &drop_binder(&1, x))), errors ++ berr ++ gerr}
  end

  defp check_tm({:letp, a, b, e, body}, env, fun, ctx) do
    {epaths, eerr} = check_tm(e, env, fun, ctx)
    elay = infer(e, env, ctx)

    {alay, blay} =
      case elay do
        {:pair, x, y} -> {x, y}
        _ -> {:unknown, :unknown}
      end

    env1 =
      env
      |> Map.put(a, %{grade: :affine, lay: alay})
      |> Map.put(b, %{grade: :affine, lay: blay})

    {bpaths, berr} = check_tm(body, env1, fun, ctx)

    gerr =
      path_grade_errors(fun.name, a, :affine, bpaths) ++
        path_grade_errors(fun.name, b, :affine, bpaths)

    {seq(epaths, Enum.map(bpaths, &drop_binders(&1, [a, b]))), eerr ++ berr ++ gerr}
  end

  defp check_tm({:lam, name, lay, g, body}, env, fun, ctx) when is_binary(name) do
    errors =
      cond do
        not ctx.closures ->
          ["#{fun.name}: λ outside the closures image"]

        g not in @live_grades ->
          ["#{fun.name}: λ #{name} has invalid grade #{inspect(g)}"]

        erased_in_lay?(lay) ->
          ["#{fun.name}: λ #{name} has erased layout"]

        g == :reuse and contains_buf_lay?(lay, ctx) ->
          ["#{fun.name}: λ #{name} has buffer layout with :reuse grade"]

        true ->
          []
      end

    env1 = Map.put(env, name, %{grade: g, lay: lay})
    {bpaths, berr} = check_tm(body, env1, fun, ctx)

    gerr = path_grade_errors(fun.name, name, g, bpaths)

    {Enum.map(bpaths, &drop_binder(&1, name)), errors ++ berr ++ gerr}
  end

  defp check_tm({:appv, f, a}, env, fun, ctx) do
    errors =
      if ctx.closures, do: [], else: ["#{fun.name}: application outside the closures image"]

    {p1, e1} = check_tm(f, env, fun, ctx)
    {p2, e2} = check_tm(a, env, fun, ctx)
    {seq(p1, p2), errors ++ e1 ++ e2 ++ appv_errors(fun, f, a, env, ctx)}
  end

  defp check_tm({:data, _name, args}, env, fun, ctx) when is_list(args) do
    errors =
      if ctx.closures, do: [], else: ["#{fun.name}: data value outside the closures image"]

    {ps, es} = check_seq(args, env, fun, ctx)
    {ps, errors ++ es}
  end

  defp check_tm({:match, s, lay, arms}, env, fun, ctx) when is_list(arms) and not is_list(lay) do
    errors =
      cond do
        not ctx.closures ->
          ["#{fun.name}: typed match outside the closures image"]

        erased_in_lay?(lay) ->
          ["#{fun.name}: typed match has erased layout"]

        true ->
          []
      end

    {ps, es} = check_match(s, arms, env, fun, ctx, lay)
    {ps, errors ++ es}
  end

  defp check_tm({:match, s, arms}, env, fun, ctx) when is_list(arms) do
    check_match(s, arms, env, fun, ctx, infer(s, env, ctx))
  end

  defp check_tm({:call, name, args}, env, fun, ctx) when is_list(args) do
    {ps, es} = check_seq(args, env, fun, ctx)

    case Map.fetch(ctx.by_name, name) do
      :error ->
        {ps, es ++ ["#{fun.name}: unknown call #{name}"]}

      {:ok, callee} ->
        {ps, es ++ call_errors(fun, name, args, callee, env, ctx)}
    end
  end

  defp check_tm({:con, d, c, args}, env, fun, ctx) when is_list(args) do
    {ps, es} = check_seq(args, env, fun, ctx)
    {ps, es ++ ctor_errors(fun, d, c, args, env, ctx)}
  end

  defp check_tm({:wrd, lay, _op, args}, env, fun, ctx) when is_list(args) do
    lay_err =
      if erased_in_lay?(lay),
        do: ["#{fun.name}: word operation has erased layout"],
        else: []

    {ps, es} = check_seq(args, env, fun, ctx)
    {ps, lay_err ++ es}
  end

  defp check_tm({:stream, seed, caps, step}, env, fun, ctx) do
    tms = Enum.map(caps, fn {_n, tm} -> tm end) ++ [seed]
    {ps, es} = check_seq(tms, env, fun, ctx)

    step_err =
      if Map.has_key?(ctx.steps_by_name, step),
        do: [],
        else: ["#{fun.name}: unknown stream step #{step}"]

    {ps, es ++ step_err ++ cap_errors(fun, caps, step, env, ctx)}
  end

  defp check_tm({:bfold, step, caps, z, s}, env, fun, ctx) do
    tms = Enum.map(caps, fn {_n, tm} -> tm end) ++ [z, s]
    {ps, es} = check_seq(tms, env, fun, ctx)

    step_err =
      if Map.has_key?(ctx.steps_by_name, step),
        do: [],
        else: ["#{fun.name}: unknown fold step #{step}"]

    {ps, es ++ step_err ++ cap_errors(fun, caps, step, env, ctx)}
  end

  defp check_tm({:loop, caps, octet, rest, acc, z, s, stop, body}, env, fun, ctx)
       when is_list(caps) do
    binders = Enum.map(caps, fn {n, lay, g, _tm} -> {n, lay, g} end) ++ [octet, rest, acc]
    {ps, es} = check_seq(Enum.map(caps, &elem(&1, 3)) ++ [z, s], env, fun, ctx)

    case loop_binder_errors(fun, binders, octet, rest) do
      [] ->
        {_, alay, _} = acc

        cap_err =
          Enum.flat_map(caps, fn {n, lay, g, tm} ->
            tlay = infer(tm, env, ctx)

            buf_err =
              if contains_buf_lay?(lay, ctx) or contains_buf_lay?(tlay, ctx) do
                ["#{fun.name}: capture #{n} contains a buffer"]
              else
                []
              end

            buf_err ++
              layout_agree(fun, "capture #{n}", tlay, lay) ++
              reuse_capture_errors(fun, "capture #{n}", g, tm, env, lay, ctx)
          end)

        benv = Map.new(binders, fn {n, lay, g} -> {n, %{grade: g, lay: lay}} end)
        {bpaths, berr} = check_tm(body, benv, fun, ctx)

        gerr =
          Enum.flat_map(binders, fn {n, _lay, g} -> path_grade_errors(fun.name, n, g, bpaths) end)

        errors =
          cap_err ++
            layout_agree(fun, "loop start", infer(z, env, ctx), alay) ++
            layout_agree(fun, "loop input", infer(s, env, ctx), :slice) ++
            berr ++
            gerr ++
            layout_agree(fun, "loop body", infer(body, benv, ctx), alay) ++
            stop_errors(fun, stop, alay, ctx)

        {ps, es ++ errors}

      errors ->
        {ps, es ++ errors}
    end
  end

  defp check_tm({:inout, name, args}, env, fun, ctx) when is_list(args),
    do: check_tm({:call, name, args}, env, fun, ctx)

  defp check_tm({:with_buf, elem, len, init, bname, bgrade, body}, env, fun, ctx)
       when is_binary(bname) do
    head_err =
      cond do
        elem not in [:u8, :u32, :u64, :i64] ->
          ["#{fun.name}: withBuf has invalid element layout #{inspect(elem)}"]

        bgrade not in [:affine, :linear] ->
          ["#{fun.name}: withBuf binder #{bname} has invalid grade #{inspect(bgrade)}"]

        true ->
          []
      end

    {lpaths, lerr} = check_seq([len, init], env, fun, ctx)

    arg_err =
      layout_agree(fun, "withBuf length", infer(len, env, ctx), :u64) ++
        if(elem in [:u8, :u32, :u64, :i64],
          do: layout_agree(fun, "withBuf init", infer(init, env, ctx), elem),
          else: []
        )

    env1 = Map.put(env, bname, %{grade: bgrade, lay: {:buf, elem}})
    {bpaths, berr} = check_tm(body, env1, fun, ctx)

    gerr =
      if bgrade in [:affine, :linear],
        do: path_grade_errors(fun.name, bname, bgrade, bpaths),
        else: []

    ret_err = check_withbuf_ret(body, env1, fun, ctx)

    {seq(lpaths, Enum.map(bpaths, &drop_binder(&1, bname))),
     head_err ++ lerr ++ arg_err ++ berr ++ gerr ++ ret_err}
  end

  defp check_tm({:buf_len, b}, env, fun, ctx) do
    {ps, es} = check_tm(b, env, fun, ctx)
    {ps, es ++ expect_buf_err(fun, "bufLen", infer(b, env, ctx))}
  end

  defp check_tm({:buf_get, b, i}, env, fun, ctx) do
    {ps, es} = check_seq([b, i], env, fun, ctx)

    err =
      expect_buf_err(fun, "bufGet", infer(b, env, ctx)) ++
        layout_agree(fun, "bufGet index", infer(i, env, ctx), :u64)

    {ps, es ++ err}
  end

  defp check_tm({:buf_set, b, i, v}, env, fun, ctx) do
    {ps, es} = check_seq([b, i, v], env, fun, ctx)
    blay = infer(b, env, ctx)

    val_err =
      case blay do
        {:buf, ek} -> layout_agree(fun, "bufSet value", infer(v, env, ctx), ek)
        _ -> []
      end

    err =
      expect_buf_err(fun, "bufSet", blay) ++
        layout_agree(fun, "bufSet index", infer(i, env, ctx), :u64) ++ val_err

    {ps, es ++ err}
  end

  defp check_tm({:buf_swap, b, i, v}, env, fun, ctx) do
    {ps, es} = check_seq([b, i, v], env, fun, ctx)
    blay = infer(b, env, ctx)

    val_err =
      case blay do
        {:buf, ek} -> layout_agree(fun, "bufSwap value", infer(v, env, ctx), ek)
        _ -> []
      end

    err =
      expect_buf_err(fun, "bufSwap", blay) ++
        layout_agree(fun, "bufSwap index", infer(i, env, ctx), :u64) ++ val_err

    {ps, es ++ err}
  end

  defp check_tm({:gfold2, plan}, env, _fun, _ctx) do
    used = Muro.Emit.Gfold2.used_param_names(plan)

    counts =
      Enum.reduce(used, %{}, fn name, acc ->
        if Map.has_key?(env, name), do: Map.put(acc, name, 1), else: acc
      end)

    {[{:live, counts}], []}
  end

  defp check_tm({:f32, {:flit, bits}, []}, _env, fun, _ctx) do
    if is_integer(bits) and bits >= 0 and bits < 0x1_0000_0000 do
      {[{:live, %{}}], []}
    else
      {[{:live, %{}}], ["#{fun.name}: invalid f32 literal #{inspect(bits)}"]}
    end
  end

  defp check_tm({:f32, op, [a]}, env, fun, ctx) when op in [:fneg, :frsqrt] do
    {ps, es} = check_tm(a, env, fun, ctx)
    err = layout_agree(fun, "f32 #{op} operand", infer(a, env, ctx), :f32)
    {ps, es ++ err}
  end

  defp check_tm({:f32, op, [a, b]}, env, fun, ctx)
       when op in [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax, :flt, :fle] do
    {ps, es} = check_seq([a, b], env, fun, ctx)

    err =
      layout_agree(fun, "f32 #{op} left operand", infer(a, env, ctx), :f32) ++
        layout_agree(fun, "f32 #{op} right operand", infer(b, env, ctx), :f32)

    {ps, es ++ err}
  end

  defp check_tm({:f32, op, args}, env, fun, ctx) do
    {ps, es} = check_seq(if(is_list(args), do: args, else: []), env, fun, ctx)

    {ps,
     es ++
       [
         "#{fun.name}: invalid f32 op #{inspect(op)} with arity #{if is_list(args), do: length(args), else: -1}"
       ]}
  end

  defp check_tm(:abort, _env, _fun, _ctx), do: {[{:dead, %{}}], []}

  defp check_tm(t, env, fun, ctx) when is_tuple(t) do
    check_seq(tuple_children(t), env, fun, ctx)
  end

  defp check_tm(t, env, fun, ctx) when is_list(t), do: check_seq(t, env, fun, ctx)
  defp check_tm(_t, _env, _fun, _ctx), do: {[{:live, %{}}], []}

  defp loop_binder_errors(fun, binders, octet, rest) do
    shape =
      Enum.flat_map(binders, fn
        {n, lay, g} when is_binary(n) ->
          cond do
            g not in @live_grades ->
              ["#{fun.name}: loop binder #{n} has invalid grade #{inspect(g)}"]

            erased_in_lay?(lay) ->
              ["#{fun.name}: loop binder #{n} has erased layout"]

            true ->
              []
          end

        other ->
          ["#{fun.name}: malformed loop binder #{inspect(other)}"]
      end)

    names = Enum.map(binders, &elem(&1, 0))

    dup =
      if length(Enum.uniq(names)) == length(names),
        do: [],
        else: ["#{fun.name}: loop binders are not distinct"]

    kinds =
      case {octet, rest} do
        {{_, :u8, _}, {_, :slice, _}} -> []
        _ -> ["#{fun.name}: loop octet must be :u8 and rest :slice"]
      end

    if shape == [], do: dup ++ kinds, else: shape
  end

  defp stop_errors(_fun, :none, _alay, _ctx), do: []

  defp stop_errors(fun, {v, test}, alay, ctx) when is_binary(v) do
    senv = %{v => %{grade: :reuse, lay: alay}}
    {_paths, errors} = check_tm(test, senv, fun, ctx)
    errors ++ layout_agree(fun, "loop stop", infer(test, senv, ctx), :u64)
  end

  defp stop_errors(fun, stop, _alay, _ctx),
    do: ["#{fun.name}: malformed loop stop #{inspect(stop)}"]

  defp check_match(s, arms, env, fun, ctx, scrut_lay) do
    {spaths, serr} = check_tm(s, env, fun, ctx)
    {apaths, aerr} = arm_paths(s, arms, scrut_lay, env, fun, ctx)
    ex = exhaust_errors(fun, scrut_lay, arms, ctx)
    {seq(spaths, apaths), serr ++ aerr ++ ex}
  end

  defp arm_paths(scrut, arms, scrut_lay, env, fun, ctx) do
    walked =
      Enum.map(arms, fn {:arm, tag, names, tm} ->
        arity = arm_arity_errors(fun, scrut_lay, tag, names, ctx)
        grades = arm_field_grades(scrut, scrut_lay, tag, names, env, ctx)
        env1 = bind_arm(names, arm_field_lays(scrut_lay, tag, names, ctx), grades, env)
        {paths, errors} = check_tm(tm, env1, fun, ctx)

        {rem_paths, gerr} =
          case grades do
            {:ok, gs} ->
              pad_gs = pad_grades(gs, names)

              List.foldr(Enum.zip(names, pad_gs), {paths, []}, fn {n, g}, {ps, errs} ->
                e =
                  case g do
                    :unknown -> []
                    _ -> path_grade_errors(fun.name, n, g, ps)
                  end

                {Enum.map(ps, &drop_binder(&1, n)), e ++ errs}
              end)

            :unknown ->
              {Enum.map(paths, &drop_binders(&1, names)), []}
          end

        {rem_paths, arity ++ errors ++ gerr}
      end)

    case walked do
      [] ->
        {[{:dead, %{}}], []}

      list ->
        paths = Enum.flat_map(list, &elem(&1, 0))
        errors = Enum.flat_map(list, &elem(&1, 1))
        {paths, errors}
    end
  end

  defp arm_field_lays(scrut_lay, tag, names, ctx) do
    case {scrut_lay, tag} do
      {:nat, "suc"} ->
        pad_lays([:nat], names)

      {{:opt, pay}, "wsome"} ->
        pad_lays([pay], names)

      {{:data, d}, _} ->
        case ctor_field_lays(ctx.book, d, tag) do
          :unknown -> Enum.map(names, fn _ -> :unknown end)
          lays -> pad_lays(lays, names)
        end

      {{:data, d, args}, _} when is_list(args) ->
        case ctor_field_lays_at(ctx.book, d, tag, args) do
          :unknown -> Enum.map(names, fn _ -> :unknown end)
          lays -> pad_lays(lays, names)
        end

      _ ->
        Enum.map(names, fn _ -> :unknown end)
    end
  end

  defp pad_lays(lays, names) do
    n = length(names)
    lays ++ List.duplicate(:unknown, max(n - length(lays), 0))
  end

  defp pad_grades(gs, names) do
    gs ++ List.duplicate(:unknown, max(length(names) - length(gs), 0))
  end

  # `Env.predQty`: reusable under a reusable scrutinee variable,
  # linear under `%1`, affine otherwise (including a non-variable).
  defp pred_qty({:var, x}, env) do
    case env do
      %{^x => %{grade: :reuse}} -> :reuse
      %{^x => %{grade: :linear}} -> :linear
      _ -> :affine
    end
  end

  defp pred_qty(_scrut, _env), do: :affine

  defp arm_field_grades(scrut, scrut_lay, tag, _names, env, ctx) do
    case {scrut_lay, tag} do
      {:nat, "suc"} ->
        {:ok, [pred_qty(scrut, env)]}

      {:nat, "zero"} ->
        {:ok, []}

      {{:opt, _}, "wsome"} ->
        {:ok, [pred_qty(scrut, env)]}

      {{:opt, _}, "wnone"} ->
        {:ok, []}

      {{:data, d}, _} ->
        case ctor_field_grades(ctx.book, d, tag) do
          :unknown -> :unknown
          gs -> {:ok, gs}
        end

      {{:data, d, args}, _} when is_list(args) ->
        arm_field_grades(scrut, {:data, d}, tag, [], env, ctx)

      _ ->
        :unknown
    end
  end

  defp arm_arity_errors(fun, scrut_lay, tag, names, ctx) do
    case known_field_count(scrut_lay, tag, ctx) do
      n when is_integer(n) and n != length(names) ->
        ["#{fun.name}: arm #{tag} has #{length(names)} binder(s), expected #{n}"]

      _ ->
        []
    end
  end

  defp known_field_count(:nat, "suc", _ctx), do: 1
  defp known_field_count(:nat, "zero", _ctx), do: 0
  defp known_field_count({:opt, _}, "wsome", _ctx), do: 1
  defp known_field_count({:opt, _}, "wnone", _ctx), do: 0

  defp known_field_count({:data, d}, tag, ctx) do
    case ctor_field_lays(ctx.book, d, tag) do
      :unknown -> nil
      lays -> length(lays)
    end
  end

  defp known_field_count({:data, d, args}, tag, ctx) when is_list(args),
    do: known_field_count({:data, d}, tag, ctx)

  defp known_field_count(_lay, _tag, _ctx), do: nil

  defp exhaust_errors(_fun, _lay, _arms, %{book: nil}), do: []

  defp exhaust_errors(fun, lay, arms, ctx) do
    case expected_tags(lay, ctx.book) do
      nil ->
        []

      expected ->
        have = Enum.map(arms, fn {:arm, tag, _, _} -> tag end) |> Enum.uniq()
        missing = expected -- have
        extra = have -- expected

        miss =
          if missing == [],
            do: [],
            else: ["#{fun.name}: match is missing arm(s) #{Enum.join(missing, ", ")}"]

        ext =
          if extra == [],
            do: [],
            else: ["#{fun.name}: match has unknown arm(s) #{Enum.join(extra, ", ")}"]

        miss ++ ext
    end
  end

  defp expected_tags(:nat, _book), do: ["zero", "suc"]
  defp expected_tags(:wbool, _book), do: ["wtrue", "wfalse"]
  defp expected_tags({:opt, _}, _book), do: ["wsome", "wnone"]

  defp expected_tags(:atom, book), do: expected_tags({:data, "Atom"}, book)

  defp expected_tags({:data, "Atom"}, book) do
    case Muro.Ast.atoms(book) do
      [] -> nil
      atoms -> atoms
    end
  end

  defp expected_tags({:data, name}, book) do
    case find_data(book, name) do
      nil -> nil
      d -> Enum.map(d.ctors, & &1.name)
    end
  end

  defp expected_tags({:data, name, args}, book) when is_list(args),
    do: expected_tags({:data, name}, book)

  defp expected_tags(_, _), do: nil

  defp appv_errors(fun, f, a, env, ctx) do
    flay = infer(f, env, ctx)

    agrees =
      case flay do
        {:fn, param_lay, _} ->
          layout_agree(fun, "application argument", infer(a, env, ctx), param_lay)

        _ ->
          []
      end

    caps =
      case {appv_arg_grade(f, env), flay} do
        {:reuse, {:fn, param_lay, _}} ->
          reuse_capture_errors(fun, "application argument", :reuse, a, env, param_lay, ctx)

        {:reuse, _} ->
          reuse_capture_errors(fun, "application argument", :reuse, a, env, :unknown, ctx)

        _ ->
          []
      end

    agrees ++ caps
  end

  defp appv_arg_grade({:lam, _, _, g, _}, _env) when g in @live_grades, do: g

  defp appv_arg_grade({:var, x}, env) do
    case env do
      %{^x => %{arg_grade: g}} -> g
      _ -> nil
    end
  end

  defp appv_arg_grade(_f, _env), do: nil

  defp arg_grade({:lam, _, _, g, _}) when g in @live_grades, do: g
  defp arg_grade(_tm), do: nil

  # Fold and stream captures are the leading `:reuse` parameters of the
  # generated step. A non-Data capture that mentions a linear or affine
  # variable would be copied, as in a `:reuse` call argument.
  defp cap_errors(fun, caps, step, env, ctx) do
    case Map.fetch(ctx.steps_by_name, step) do
      :error ->
        []

      {:ok, callee} ->
        caps
        |> Enum.zip(callee.params)
        |> Enum.flat_map(fn {{_n, tm}, p} ->
          play = IR.param_lay(p)
          tlay = infer(tm, env, ctx)

          buf_err =
            if contains_buf_lay?(play, ctx) or contains_buf_lay?(tlay, ctx) do
              ["#{fun.name}: capture #{IR.param_name(p)} contains a buffer"]
            else
              []
            end

          buf_err ++
            reuse_capture_errors(
              fun,
              "capture #{IR.param_name(p)}",
              IR.param_grade(p),
              tm,
              env,
              play,
              ctx
            )
        end)
    end
  end

  # -- calls and constructors ------------------------------------------

  defp call_errors(fun, name, args, callee, env, ctx) do
    arity =
      if length(args) == length(callee.params) do
        []
      else
        [
          "#{fun.name}: call #{name} has #{length(args)} argument(s), expected #{length(callee.params)}"
        ]
      end

    lays =
      args
      |> Enum.zip(callee.params)
      |> Enum.flat_map(fn {arg, p} ->
        layout_agree(
          fun,
          "argument of #{name}",
          infer(arg, env, ctx),
          IR.param_lay(p)
        )
      end)

    caps =
      args
      |> Enum.zip(callee.params)
      |> Enum.flat_map(fn {arg, p} ->
        reuse_capture_errors(
          fun,
          "argument of #{name}",
          IR.param_grade(p),
          arg,
          env,
          IR.param_lay(p),
          ctx
        )
      end)

    arity ++ lays ++ caps
  end

  defp ctor_errors(fun, d, c, args, env, ctx) do
    case {ctx.book, ctor_field_info(ctx.book, d, c)} do
      {nil, _} ->
        []

      {_, :unknown} when d == "Atom" ->
        if args == [] do
          []
        else
          ["#{fun.name}: constructor #{c} has #{length(args)} field(s), expected 0"]
        end

      {_, :unknown} ->
        ["#{fun.name}: unknown constructor #{c}"]

      {_, fields} ->
        arity =
          if length(args) == length(fields) do
            []
          else
            [
              "#{fun.name}: constructor #{c} has #{length(args)} field(s), expected #{length(fields)}"
            ]
          end

        agrees =
          args
          |> Enum.zip(fields)
          |> Enum.flat_map(fn {arg, %{lay: lay}} ->
            layout_agree(fun, "field of #{c}", infer(arg, env, ctx), lay)
          end)

        caps =
          args
          |> Enum.zip(fields)
          |> Enum.flat_map(fn {arg, %{grade: g, data?: data?}} ->
            reuse_capture_errors_data(fun, "field of #{c}", g, arg, env, data?)
          end)

        arity ++ agrees ++ caps
    end
  end

  defp ctor_field_info(nil, _d, _c), do: :unknown

  defp ctor_field_info(book, dname, cname) do
    with d when d != nil <- find_data(book, dname),
         ctor when ctor != nil <- Enum.find(d.ctors, &(&1.name == cname)) do
      bound = data_param_names(d)
      live_fields(book, ctor.type, bound, [])
    else
      _ -> :unknown
    end
  end

  defp ctor_field_lays(book, dname, cname) do
    case ctor_field_info(book, dname, cname) do
      :unknown -> :unknown
      fields -> Enum.map(fields, & &1.lay)
    end
  end

  defp data_param_names(d) do
    d
    |> Map.get(:params, [])
    |> Enum.reduce(MapSet.new(), fn
      {_q, name, _ty}, acc when is_binary(name) and name != "_" -> MapSet.put(acc, name)
      _, acc -> acc
    end)
  end

  @doc false
  # Live field layouts of `cname`, with the data parameters instantiated
  # at `args`. Erased fields are skipped. `:unknown` when `book` has no
  # such constructor. The C emitter uses this to see a `Buf` that a
  # polymorphic field was instantiated at.
  def ctor_field_lays_at(book, dname, cname, args) when is_list(book) and is_list(args) do
    with d when d != nil <- find_data(book, dname),
         ctor when ctor != nil <- Enum.find(d.ctors, &(&1.name == cname)) do
      shadow = data_param_names(d)

      env =
        d
        |> Map.get(:params, [])
        |> Enum.zip(args)
        |> Enum.reduce(%{}, fn
          {{_q, x, _a}, arg}, acc when is_binary(x) and x != "_" -> Map.put(acc, x, arg)
          _, acc -> acc
        end)

      inst_field_lays(book, ctor.type, env, shadow)
    else
      _ -> :unknown
    end
  end

  def ctor_field_lays_at(_book, _d, _c, _args), do: :unknown

  defp inst_field_lays(book, {:pi, q, a, x, b}, env, shadow) do
    next_env = if is_binary(x) and x != "_", do: Map.delete(env, x), else: env
    next_shadow = if is_binary(x) and x != "_", do: MapSet.put(shadow, x), else: shadow

    if Muro.Grade.kernel_qty(q) == :erased do
      inst_field_lays(book, b, next_env, next_shadow)
    else
      [lay_at(book, a, env, shadow) | inst_field_lays(book, b, next_env, next_shadow)]
    end
  end

  defp inst_field_lays(_book, _ty, _env, _shadow), do: []

  defp lay_at(_book, {:var, x}, env, _shadow) when is_map_key(env, x), do: Map.fetch!(env, x)
  defp lay_at(_book, {:def, x}, env, _shadow) when is_map_key(env, x), do: Map.fetch!(env, x)
  defp lay_at(book, {:ann, t, _}, env, shadow), do: lay_at(book, t, env, shadow)
  defp lay_at(book, {:rwt, _, _, _, t}, env, shadow), do: lay_at(book, t, env, shadow)
  defp lay_at(book, {:rwt, _, _, t}, env, shadow), do: lay_at(book, t, env, shadow)

  defp lay_at(book, {:prod, a, b}, env, shadow),
    do: {:pair, lay_at(book, a, env, shadow), lay_at(book, b, env, shadow)}

  defp lay_at(book, {:word, :opt, [a]}, env, shadow), do: {:opt, lay_at(book, a, env, shadow)}

  defp lay_at(book, {:stream, a}, env, shadow), do: {:stream, lay_at(book, a, env, shadow)}

  defp lay_at(book, {:nu, x, {:prod, a, {:var, x}}}, env, shadow) do
    next_env = if is_binary(x) and x != "_", do: Map.delete(env, x), else: env
    next_shadow = if is_binary(x) and x != "_", do: MapSet.put(shadow, x), else: shadow
    {:stream, lay_at(book, a, next_env, next_shadow)}
  end

  defp lay_at(book, {:app, _, _} = t, env, shadow) do
    {head, args} = unapp_named(t, [])
    arg_lays = Enum.map(args, &lay_at(book, &1, env, shadow))

    case head do
      {tag, name}
      when tag in [:var, :def] and is_binary(name) and is_map_key(env, name) and args == [] ->
        Map.fetch!(env, name)

      {tag, name} when tag in [:var, :def] and is_binary(name) ->
        shadowed? = tag == :var and MapSet.member?(shadow, name)

        case if(shadowed?, do: nil, else: find_data(book, name)) do
          nil ->
            case IR.buf_alias_layout_in(book, t, lay_spec_env(env, shadow)) do
              {:ok, lay} -> lay
              :none -> type_lay(book, t, shadow)
            end

          _ ->
            if Enum.any?(arg_lays, &contains_buf_lay?(&1, %{book: book})) do
              {:data, name, arg_lays}
            else
              :unknown
            end
        end

      _ ->
        case IR.buf_alias_layout_in(book, t, lay_spec_env(env, shadow)) do
          {:ok, lay} -> lay
          :none -> :unknown
        end
    end
  end

  defp lay_at(book, t, _env, shadow), do: type_lay(book, t, shadow)

  defp lay_spec_env(env), do: lay_spec_env(env, MapSet.new())

  defp lay_spec_env(env, shadow) do
    base = bound_spec_env(shadow)

    Enum.reduce(env, base, fn
      {k, :data_param}, acc -> Map.put(acc, k, :opaque)
      {k, v}, acc -> Map.put(acc, k, {:lay, v})
    end)
  end

  defp ctor_field_grades(book, dname, cname) do
    case ctor_field_info(book, dname, cname) do
      :unknown -> :unknown
      fields -> Enum.map(fields, & &1.grade)
    end
  end

  defp live_fields(book, {:pi, q, a, n, b}, bound, acc) do
    next_bound = if is_binary(n) and n != "_", do: MapSet.put(bound, n), else: bound

    if Muro.Grade.kernel_qty(q) == :erased do
      live_fields(book, b, next_bound, acc)
    else
      field = %{
        grade: IR.live_grade(q),
        lay: type_lay(book, a, bound),
        data?: ast_is_data?(book, a, bound, MapSet.new())
      }

      live_fields(book, b, next_bound, acc ++ [field])
    end
  end

  defp live_fields(_book, _ty, _bound, acc), do: acc

  defp type_lay(_book, :nat, _bound), do: :nat
  defp type_lay(_book, :unit, _bound), do: :unit
  defp type_lay(_book, :u8, _bound), do: :u8
  defp type_lay(_book, :u32, _bound), do: :u32
  defp type_lay(_book, :u64, _bound), do: :u64
  defp type_lay(_book, :i64, _bound), do: :i64
  defp type_lay(_book, :f32ty, _bound), do: :f32
  defp type_lay(_book, :wbool, _bound), do: :wbool
  defp type_lay(_book, :atom, _bound), do: {:data, "Atom"}
  defp type_lay(_book, :string, _bound), do: :string
  defp type_lay(_book, :bytes, _bound), do: :slice
  defp type_lay(_book, :slice, _bound), do: :slice
  defp type_lay(_book, {:word, {:ty, k}, []}, _bound) when k in [:u8, :u32, :u64, :i64], do: k
  defp type_lay(_book, {:word, :bool, []}, _bound), do: :wbool

  defp type_lay(_book, {:word, {:optk, k}, []}, _bound) when k in [:u8, :u32, :u64, :i64],
    do: {:opt, k}

  defp type_lay(book, {:word, :opt, [a]}, bound), do: {:opt, type_lay(book, a, bound)}

  defp type_lay(book, {:prod, a, b}, bound),
    do: {:pair, type_lay(book, a, bound), type_lay(book, b, bound)}

  defp type_lay(book, {:stream, a}, bound), do: {:stream, type_lay(book, a, bound)}

  defp type_lay(book, {:nu, x, {:prod, a, {:var, x}}}, bound) do
    next_bound = if is_binary(x) and x != "_", do: MapSet.put(bound, x), else: bound
    {:stream, type_lay(book, a, next_bound)}
  end

  defp type_lay(book, {:bufty, e}, bound) do
    case IR.buf_alias_layout_in(book, {:bufty, e}, bound_spec_env(bound)) do
      {:ok, lay} -> lay
      :none -> buf_elem_type_lay(book, e, bound)
    end
  end

  defp type_lay(book, {:ann, e, _}, bound), do: type_lay(book, e, bound)
  defp type_lay(book, {:rwt, _, _, _, t}, bound), do: type_lay(book, t, bound)
  defp type_lay(book, {:rwt, _, _, t}, bound), do: type_lay(book, t, bound)
  defp type_lay(_book, {:data, name}, _bound), do: {:data, name}

  defp type_lay(book, {:app, _, _} = app, bound) do
    {head, args} = unapp_named(app, [])

    case head do
      {:var, name} when is_binary(name) ->
        if MapSet.member?(bound, name) do
          :unknown
        else
          app_type_lay(book, app, name, args, bound)
        end

      {:def, name} when is_binary(name) ->
        app_type_lay(book, app, name, args, bound)

      _ ->
        norm_check_type_lay(book, app, bound_spec_env(bound))
    end
  end

  defp type_lay(book, {:var, name}, bound) when is_binary(name) do
    if MapSet.member?(bound, name) do
      :unknown
    else
      data_or_buf_lay(book, {:var, name}, name, bound)
    end
  end

  defp type_lay(book, {:def, name}, bound) when is_binary(name),
    do: data_or_buf_lay(book, {:def, name}, name, bound)

  defp type_lay(book, {:const, name}, _bound), do: data_name_lay(book, name)
  defp type_lay(book, name, _bound) when is_binary(name), do: data_name_lay(book, name)

  defp type_lay(book, t, bound) when is_list(book) and is_tuple(t),
    do: norm_check_type_lay(book, t, bound_spec_env(bound))

  defp type_lay(_, _, _), do: :unknown

  defp app_type_lay(book, app, name, args, bound) do
    case find_data(book, name) do
      nil ->
        norm_check_type_lay(book, app, bound_spec_env(bound))

      _ ->
        arg_lays = Enum.map(args, &type_lay(book, &1, bound))

        if Enum.any?(arg_lays, &contains_buf_lay?(&1, %{book: book})) do
          {:data, name, arg_lays}
        else
          {:data, name}
        end
    end
  end

  defp data_or_buf_lay(book, term, name, bound) do
    case find_data(book, name) do
      nil ->
        norm_check_type_lay(book, term, bound_spec_env(bound))

      _ ->
        {:data, name}
    end
  end

  defp norm_check_type_lay(book, term, spec_env) when is_list(book) do
    case IR.type_layout(book, term, spec_env, nil) do
      :opaque -> :unknown
      lay -> lay
    end
  end

  defp norm_check_type_lay(_book, _term, _spec_env), do: :unknown

  defp data_name_lay(book, name) do
    case find_data(book, name) do
      nil -> :unknown
      _ -> {:data, name}
    end
  end

  defp bound_spec_env(bound), do: Map.new(bound, &{&1, :opaque})

  defp buf_elem_type_lay(_book, :i64, _seen), do: {:buf, :i64}

  defp buf_elem_type_lay(_book, {:word, {:ty, k}, []}, _seen) when k in [:u8, :u32, :u64, :i64],
    do: {:buf, k}

  defp buf_elem_type_lay(book, {:ann, t, _}, seen), do: buf_elem_type_lay(book, t, seen)

  defp buf_elem_type_lay(book, {tag, name}, seen) when tag in [:var, :def] and is_binary(name) do
    if tag == :var and MapSet.member?(seen, name) do
      :unknown
    else
      case find_spec_def(book, name) do
        %{body: body} -> buf_elem_type_lay(book, body, MapSet.put(seen, name))
        _ -> :unknown
      end
    end
  end

  defp buf_elem_type_lay(_book, _, _seen), do: :unknown

  defp expect_buf_err(_fun, _where, lay) when lay in [:unknown, :opaque], do: []
  defp expect_buf_err(_fun, _where, {:buf, k}) when k in [:u8, :u32, :u64, :i64], do: []

  defp expect_buf_err(fun, where, got),
    do: ["#{fun.name}: #{where} expects a buffer layout, got #{inspect(got)}"]

  defp find_data(nil, _name), do: nil

  defp find_data(book, name) do
    Enum.find(book, fn
      %{kind: :data, name: ^name} -> true
      _ -> false
    end)
  end

  defp find_spec_def(nil, _name), do: nil

  defp find_spec_def(book, name) do
    Enum.find(book, fn
      %{mode: :spec, name: ^name} -> true
      _ -> false
    end)
  end

  # Mirrors `Muro.Check.is_data/3` on AST types for constructor `:reuse`
  # field checking: a parameterized datatype is `Data` only when it is
  # applied to at least `length(d.params)` arguments and every data
  # parameter argument is itself `Data`. `Atom` is not `Data`.
  defp ast_is_data?(book, {:ann, e, _}, bound, seen), do: ast_is_data?(book, e, bound, seen)
  defp ast_is_data?(book, {:rwt, _, _, _, t}, bound, seen), do: ast_is_data?(book, t, bound, seen)
  defp ast_is_data?(book, {:rwt, _, _, t}, bound, seen), do: ast_is_data?(book, t, bound, seen)

  defp ast_is_data?(book, ty, bound, seen) do
    {head, args} = ast_app_spine(ty, [])

    case head do
      :nat ->
        args == []

      :string ->
        args == []

      :bytes ->
        args == []

      :slice ->
        args == []

      :unit ->
        args == []

      :empty ->
        args == []

      :i64 ->
        args == []

      :f32ty ->
        args == []

      k when k in [:u8, :u32, :u64, :wbool] ->
        args == []

      {:tensor, _, _} ->
        args == []

      {:word, {:ty, _}, []} ->
        args == []

      {:word, :bool, []} ->
        args == []

      {:word, {:optk, _}, []} ->
        args == []

      {:word, :opt, [a]} ->
        args == [] and ast_is_data?(book, a, bound, seen)

      {:prod, a, b} ->
        args == [] and ast_is_data?(book, a, bound, seen) and ast_is_data?(book, b, bound, seen)

      :atom ->
        false

      {:var, name} when is_binary(name) ->
        if MapSet.member?(bound, name) do
          false
        else
          ast_named_is_data?(book, name, args, bound, seen)
        end

      {:def, name} when is_binary(name) ->
        ast_named_is_data?(book, name, args, bound, seen)

      {:const, name} when is_binary(name) ->
        ast_named_is_data?(book, name, args, bound, seen)

      {:data, name} when is_binary(name) ->
        ast_named_is_data?(book, name, args, bound, seen)

      name when is_binary(name) ->
        ast_named_is_data?(book, name, args, bound, seen)

      {:lam, _, _, _, _} when is_list(book) and args != [] ->
        lay = IR.type_layout(book, ty, bound_spec_env(bound), nil, closures: true)
        data_lay?(lay, %{book: book}, seen)

      _ ->
        false
    end
  end

  defp ast_app_spine({:app, f, a}, args), do: ast_app_spine(f, [a | args])
  defp ast_app_spine({:ann, e, _}, args), do: ast_app_spine(e, args)
  defp ast_app_spine({:rwt, _, _, _, t}, args), do: ast_app_spine(t, args)
  defp ast_app_spine({:rwt, _, _, t}, args), do: ast_app_spine(t, args)
  defp ast_app_spine(head, args), do: {head, args}

  defp ast_named_is_data?(_book, "Atom", _args, _bound, _seen), do: false

  defp ast_named_is_data?(book, name, args, bound, seen) do
    case find_data(book, name) do
      nil ->
        cond do
          args == [] and not MapSet.member?(seen, {:alias, name}) ->
            case find_spec_def(book, name) do
              %{body: body} when body != nil ->
                ast_is_data?(book, body, MapSet.new(), MapSet.put(seen, {:alias, name}))

              _ ->
                false
            end

          is_list(book) and args != [] and find_spec_def(book, name) != nil ->
            full_ty = Enum.reduce(args, {:var, name}, fn a, f -> {:app, f, a} end)
            lay = IR.type_layout(book, full_ty, bound_spec_env(bound), nil, closures: true)
            data_lay?(lay, %{book: book}, seen)

          true ->
            false
        end

      d ->
        np = length(Map.get(d, :params, []))

        length(args) >= np and
          args
          |> Enum.take(np)
          |> Enum.all?(&ast_is_data?(book, &1, bound, seen)) and
          data_decl_is_data?(name, nil, %{book: book}, seen)
    end
  end

  # -- layouts ----------------------------------------------------------

  defp layout_agree(fun, where, got, expect) do
    if layouts_agree?(got, expect) do
      []
    else
      ["#{fun.name}: #{where} has layout #{inspect(got)}, expected #{inspect(expect)}"]
    end
  end

  defp layouts_agree?(got, expect)
       when got in [:unknown, :opaque] or expect in [:unknown, :opaque] or got == expect,
       do: true

  # The default image stores a datatype as `{:data, name}`, and as
  # `{:data, name, args}` when an argument mentions a buffer. The closures
  # image may add argument layouts. The name is the same layout.
  defp layouts_agree?({:data, n}, {:data, n, _}), do: true
  defp layouts_agree?({:data, n, _}, {:data, n}), do: true

  defp layouts_agree?({:data, n, a}, {:data, n, b})
       when is_list(a) and is_list(b) and length(a) == length(b),
       do: Enum.zip(a, b) |> Enum.all?(fn {x, y} -> layouts_agree?(x, y) end)

  defp layouts_agree?({:pair, a1, b1}, {:pair, a2, b2}),
    do: layouts_agree?(a1, a2) and layouts_agree?(b1, b2)

  # A bare `none` is `{:opt, :opaque}`: any option, never a non-option.
  defp layouts_agree?({:opt, a}, {:opt, b}), do: layouts_agree?(a, b)
  defp layouts_agree?({:stream, a}, {:stream, b}), do: layouts_agree?(a, b)

  defp layouts_agree?({:fn, a1, b1}, {:fn, a2, b2}),
    do: layouts_agree?(a1, a2) and layouts_agree?(b1, b2)

  defp layouts_agree?(_got, _expect), do: false

  defp infer({:var, x}, env, _ctx) do
    case env do
      %{^x => %{lay: lay}} -> lay
      _ -> :unknown
    end
  end

  defp infer(:ze, _env, _ctx), do: :nat
  defp infer({:su, _}, _env, _ctx), do: :nat
  defp infer({:nat, n}, _env, _ctx) when is_integer(n), do: :nat
  defp infer(:tt, _env, _ctx), do: :unit
  defp infer(:abort, _env, _ctx), do: :opaque
  defp infer({:byt, _}, _env, _ctx), do: :slice
  defp infer({:str, _}, _env, _ctx), do: :string
  defp infer({:pair, a, b}, env, ctx), do: {:pair, infer(a, env, ctx), infer(b, env, ctx)}
  defp infer({:call, name, _}, _env, ctx), do: call_ret(ctx, name)

  defp infer({:con, d, c, args}, env, ctx) when is_list(args),
    do: con_result_lay(ctx.book, d, c, Enum.map(args, &infer(&1, env, ctx)))

  defp infer({:con, d, _, _}, _env, _ctx), do: {:data, d}
  # `{:wrd, k, op, args}` carries the word kind, not the result. The
  # result follows `Muro.IR`'s word images: checked arithmetic and
  # division give an option, comparisons a boolean, `ton` a Nat. A
  # bare `none` has no payload kind: `{:opt, :opaque}`, as `Muro.IR`
  # writes it, which agrees with any option and nothing else.
  defp infer({:wrd, k, op, _}, _env, _ctx) when op in [:cadd, :csub, :cmul, :div, :rem, :some],
    do: {:opt, k}

  defp infer({:wrd, _, op, _}, _env, _ctx) when op in [:eq, :lt, :le, true, false], do: :wbool
  defp infer({:wrd, _, :ton, _}, _env, _ctx), do: :nat
  defp infer({:wrd, _, :none, _}, _env, _ctx), do: {:opt, :opaque}
  defp infer({:wrd, lay, _, _}, _env, _ctx), do: lay
  defp infer({:f32, op, _}, _env, _ctx) when op in [:flt, :fle], do: :wbool
  defp infer({:f32, _, _}, _env, _ctx), do: :f32

  defp infer({:let, x, lay, _g, _v, b}, env, ctx) do
    infer(b, Map.put(env, x, %{grade: :reuse, lay: lay}), ctx)
  end

  defp infer({:letp, a, b, e, body}, env, ctx) do
    {alay, blay} =
      case infer(e, env, ctx) do
        {:pair, x, y} -> {x, y}
        _ -> {:unknown, :unknown}
      end

    env1 =
      env
      |> Map.put(a, %{grade: :reuse, lay: alay})
      |> Map.put(b, %{grade: :reuse, lay: blay})

    infer(body, env1, ctx)
  end

  defp infer({:uncons, e}, env, ctx), do: uncons_lay(infer(e, env, ctx))
  defp infer({:stream, seed, _, _}, env, ctx), do: {:stream, infer(seed, env, ctx)}
  defp infer({:blen, _}, _env, _ctx), do: :u64
  defp infer({:slen, _}, _env, _ctx), do: :nat
  defp infer({:beq, _, _}, _env, _ctx), do: :wbool
  defp infer({:seq, _, _}, _env, _ctx), do: :wbool
  defp infer({:bcat, _, _}, _env, _ctx), do: :slice
  defp infer({:scat, _, _}, _env, _ctx), do: :string
  defp infer({:bsub, _, _, _}, _env, _ctx), do: :slice
  defp infer({:bget, _, _}, _env, _ctx), do: {:opt, :u8}
  defp infer({:btil, _, _}, _env, _ctx), do: :slice
  defp infer({:baft, _, _}, _env, _ctx), do: :slice
  defp infer({:sbytes, _}, _env, _ctx), do: :slice
  defp infer({:bunc, _}, _env, _ctx), do: {:data, "Maybe"}

  defp infer({:lam, name, lay, _g, body}, env, ctx) when is_binary(name) do
    {:fn, lay, infer(body, Map.put(env, name, %{grade: :reuse, lay: lay}), ctx)}
  end

  defp infer({:appv, f, _}, env, ctx), do: ret_of_fn(infer(f, env, ctx))
  defp infer({:data, name, _}, _env, _ctx), do: {:data, name}

  defp infer({:match, s, arms}, env, ctx) when is_list(arms) and arms != [] do
    scrut_lay = infer(s, env, ctx)
    arms |> Enum.map(&infer_arm(&1, scrut_lay, env, ctx)) |> join_lays()
  end

  defp infer({:match, s, lay, arms}, env, ctx) when is_list(arms) and arms != [] do
    scrut_lay = join_lay(infer(s, env, ctx), lay)
    arms |> Enum.map(&infer_arm(&1, scrut_lay, env, ctx)) |> join_lays()
  end

  defp infer({:bfold, step, _, z, _}, env, ctx),
    do: join_lay(step_ret(ctx, step), infer(z, env, ctx))

  defp infer({:loop, _, _, _, {_, lay, _}, _, _, _, _}, _env, _ctx), do: lay
  defp infer({:inout, name, _}, _env, ctx), do: call_ret(ctx, name)

  defp infer({:with_buf, elem, _len, _init, bname, bgrade, body}, env, ctx)
       when is_binary(bname) do
    infer(body, Map.put(env, bname, %{grade: bgrade, lay: {:buf, elem}}), ctx)
  end

  defp infer({:buf_len, b}, env, ctx), do: {:pair, :u64, infer(b, env, ctx)}

  defp infer({:buf_get, b, _i}, env, ctx) do
    case infer(b, env, ctx) do
      {:buf, ek} -> {:pair, {:opt, ek}, {:buf, ek}}
      _ -> {:pair, {:opt, :unknown}, :unknown}
    end
  end

  defp infer({:buf_set, b, _i, _v}, env, ctx), do: infer(b, env, ctx)

  defp infer({:buf_swap, b, _i, _v}, env, ctx) do
    case infer(b, env, ctx) do
      {:buf, ek} -> {:pair, {:opt, ek}, {:buf, ek}}
      _ -> {:pair, {:opt, :unknown}, :unknown}
    end
  end

  defp infer({:gfold2, _plan}, _env, ctx) do
    if ctx.closures, do: {:data, "Vec", [:f32, :opaque]}, else: {:data, "Vec"}
  end

  defp infer(_, _, _), do: :unknown

  defp con_inst_layout(ctx, dname, cname, lays) do
    book = Map.get(ctx, :book)

    with true <- Enum.any?(lays, &contains_buf_lay?(&1, ctx)),
         true <- is_list(book),
         d when d != nil <- find_data(book, dname),
         params when params != [] <- Map.get(d, :params, []),
         ctor when ctor != nil <- Enum.find(d.ctors, &(&1.name == cname)) do
      full = inst_type_args(params, ctor.type, lays)

      if Enum.any?(full, &contains_buf_lay?(&1, ctx)) do
        {:data, dname, full}
      else
        :same
      end
    else
      _ -> :same
    end
  end

  defp inst_type_args(params, ctor_ty, lays) do
    tparams = MapSet.new(type_param_names(params))

    subst =
      ctor_ty
      |> live_pi_types()
      |> Enum.zip(lays)
      |> Enum.reduce(%{}, fn {ast, lay}, acc -> unify_lay(ast, lay, tparams, acc) end)

    Enum.map(params, fn
      {_q, x, a} when is_binary(x) ->
        if type_sort?(a), do: Map.get(subst, x, :opaque), else: :opaque

      _ ->
        :opaque
    end)
  end

  defp type_param_names(params) do
    Enum.flat_map(params, fn
      {_q, x, a} when is_binary(x) -> if type_sort?(a), do: [x], else: []
      _ -> []
    end)
  end

  defp type_sort?(:typ), do: true
  defp type_sort?({:ann, t, _}), do: type_sort?(t)
  defp type_sort?(_), do: false

  defp live_pi_types({:pi, q, a, _x, b}) do
    if Muro.Grade.kernel_qty(q) == :erased do
      live_pi_types(b)
    else
      [a | live_pi_types(b)]
    end
  end

  defp live_pi_types(_), do: []

  defp unify_lay({:var, x}, lay, tparams, acc) do
    if MapSet.member?(tparams, x) and lay not in [:opaque, :unknown, nil],
      do: Map.put_new(acc, x, lay),
      else: acc
  end

  defp unify_lay({:def, x}, lay, tparams, acc), do: unify_lay({:var, x}, lay, tparams, acc)
  defp unify_lay({:ann, t, _}, lay, tparams, acc), do: unify_lay(t, lay, tparams, acc)

  defp unify_lay({:prod, a, b}, {:pair, la, lb}, tparams, acc) do
    acc = unify_lay(a, la, tparams, acc)
    unify_lay(b, lb, tparams, acc)
  end

  defp unify_lay({:word, :opt, [a]}, {:opt, la}, tparams, acc),
    do: unify_lay(a, la, tparams, acc)

  defp unify_lay({:app, _, _} = t, {:data, _name, arg_lays}, tparams, acc)
       when is_list(arg_lays) do
    {_head, args} = unapp_named(t, [])

    args
    |> Enum.zip(arg_lays)
    |> Enum.reduce(acc, fn {a, l}, acc -> unify_lay(a, l, tparams, acc) end)
  end

  defp unify_lay(_ast, _lay, _tparams, acc), do: acc

  defp infer_arm({:arm, tag, names, tm}, scrut_lay, env, ctx) do
    lays = arm_field_lays(scrut_lay, tag, names, ctx)

    env1 =
      Enum.zip(names, lays)
      |> Enum.reduce(env, fn {n, lay}, env ->
        Map.put(env, n, %{grade: :reuse, lay: lay})
      end)

    infer(tm, env1, ctx)
  end

  defp check_withbuf_ret(tm, env, fun, ctx), do: check_withbuf_ret(tm, env, fun, ctx, true)

  defp check_withbuf_ret({:let, x, lay, _g, _v, b}, env, fun, ctx, top?) when is_binary(x) do
    check_withbuf_ret(b, Map.put(env, x, %{grade: :reuse, lay: lay}), fun, ctx, top?)
  end

  defp check_withbuf_ret({:letp, a, b, e, body}, env, fun, ctx, top?) do
    {alay, blay} =
      case infer(e, env, ctx) do
        {:pair, x, y} -> {x, y}
        _ -> {:unknown, :unknown}
      end

    env1 =
      env
      |> Map.put(a, %{grade: :reuse, lay: alay})
      |> Map.put(b, %{grade: :reuse, lay: blay})

    check_withbuf_ret(body, env1, fun, ctx, top?)
  end

  defp check_withbuf_ret({:match, s, arms}, env, fun, ctx, top?)
       when is_list(arms) and arms != [] do
    check_withbuf_arms(arms, infer(s, env, ctx), env, fun, ctx, top?)
  end

  defp check_withbuf_ret({:match, s, lay, arms}, env, fun, ctx, top?)
       when is_list(arms) and arms != [] do
    check_withbuf_arms(arms, join_lay(infer(s, env, ctx), lay), env, fun, ctx, top?)
  end

  defp check_withbuf_ret({:with_buf, elem, _len, _init, bname, bgrade, body}, env, fun, ctx, top?)
       when is_binary(bname) do
    check_withbuf_ret(
      body,
      Map.put(env, bname, %{grade: bgrade, lay: {:buf, elem}}),
      fun,
      ctx,
      top?
    )
  end

  defp check_withbuf_ret({:wrd, _, :none, _}, _env, _fun, _ctx, _top?), do: []

  defp check_withbuf_ret({:pair, a, b}, env, fun, ctx, _top?) do
    check_withbuf_ret(a, env, fun, ctx, false) ++ check_withbuf_ret(b, env, fun, ctx, false)
  end

  defp check_withbuf_ret({:wrd, _, :some, [x]}, env, fun, ctx, _top?) do
    check_withbuf_ret(x, env, fun, ctx, false)
  end

  defp check_withbuf_ret(tm, env, fun, ctx, top?) do
    ret_lay = infer(tm, env, ctx)

    cond do
      contains_buf_lay?(ret_lay, ctx) ->
        ["#{fun.name}: withBuf result contains a buffer"]

      ret_lay == :unknown ->
        []

      ret_lay == :opaque and top? ->
        []

      not data_lay?(ret_lay, ctx) ->
        ["#{fun.name}: withBuf result layout #{inspect(ret_lay)} is not Data"]

      true ->
        []
    end
  end

  defp check_withbuf_arms(arms, scrut_lay, env, fun, ctx, top?) do
    Enum.flat_map(arms, fn {:arm, tag, names, tm} ->
      lays = arm_field_lays(scrut_lay, tag, names, ctx)

      env1 =
        Enum.zip(names, lays)
        |> Enum.reduce(env, fn {n, lay}, env ->
          Map.put(env, n, %{grade: :reuse, lay: lay})
        end)

      check_withbuf_ret(tm, env1, fun, ctx, top?)
    end)
  end

  defp join_lays([]), do: :unknown
  defp join_lays(lays), do: Enum.reduce(lays, &join_lay/2)

  defp join_lay(:unknown, b), do: b
  defp join_lay(a, :unknown), do: a
  defp join_lay(:opaque, b), do: b
  defp join_lay(a, :opaque), do: a
  defp join_lay({:opt, a}, {:opt, b}), do: {:opt, join_lay(a, b)}

  defp join_lay({:pair, a1, b1}, {:pair, a2, b2}),
    do: {:pair, join_lay(a1, a2), join_lay(b1, b2)}

  defp join_lay({:stream, a}, {:stream, b}), do: {:stream, join_lay(a, b)}
  defp join_lay({:fn, a1, b1}, {:fn, a2, b2}), do: {:fn, join_lay(a1, a2), join_lay(b1, b2)}
  defp join_lay({:data, n}, {:data, n, args}) when is_list(args), do: {:data, n, args}
  defp join_lay({:data, n, args}, {:data, n}) when is_list(args), do: {:data, n, args}

  defp join_lay({:data, n, as}, {:data, n, bs})
       when is_list(as) and is_list(bs) and length(as) == length(bs),
       do: {:data, n, Enum.zip_with(as, bs, &join_lay/2)}

  defp join_lay(a, _b), do: a

  defp call_ret(ctx, name) do
    case Map.fetch(ctx.by_name, name) do
      {:ok, fun} -> fun.ret
      :error -> :unknown
    end
  end

  defp step_ret(ctx, name) do
    case Map.fetch(ctx.steps_by_name, name) do
      {:ok, fun} -> fun.ret
      :error -> :unknown
    end
  end

  defp uncons_lay({:stream, a}), do: {:pair, a, {:stream, a}}
  defp uncons_lay(_), do: :unknown

  defp ret_of_fn({:fn, _, ret}), do: ret
  defp ret_of_fn(_), do: :unknown

  # -- paths ------------------------------------------------------------

  defp check_seq(tms, env, fun, ctx) do
    Enum.reduce(tms, {[{:live, %{}}], []}, fn tm, {paths, errors} ->
      {ps, es} = check_tm(tm, env, fun, ctx)
      {seq(paths, ps), errors ++ es}
    end)
  end

  defp seq(ps, qs) do
    Enum.flat_map(ps, fn p -> Enum.flat_map(qs, &seq_one(p, &1)) end)
  end

  defp seq_one({:dead, u}, _q), do: [{:dead, u}]
  defp seq_one({:live, u}, {:dead, v}), do: [{:dead, add_uses(u, v)}]
  defp seq_one({:live, u}, {:live, v}), do: [{:live, add_uses(u, v)}]

  defp add_uses(a, b) do
    Map.merge(a, b, fn _k, x, y -> x + y end)
  end

  defp uses_of({:live, u}), do: u
  defp uses_of({:dead, u}), do: u
  defp dead?({:dead, _}), do: true
  defp dead?({:live, _}), do: false

  defp drop_binder({:live, u}, x), do: {:live, Map.delete(u, x)}
  defp drop_binder({:dead, u}, x), do: {:dead, Map.delete(u, x)}
  defp drop_binders(path, names), do: Enum.reduce(names, path, &drop_binder(&2, &1))

  # A `:reuse` binding or argument may not mention a linear or affine
  # variable. `Muro.Grade` charges λ-captures at formation; copying the
  # value would copy those captures (`affine variable used as reusable`).
  # A + position whose type is Data copies by value, so an affine or
  # linear variable may be moved there once (as in `Muro.Check.reuse_arg_uses/4`).
  # A function (or other non-Data) type would scale those uses to ω.
  defp reuse_capture_errors(_fun, _where, g, _tm, _env, _lay, _ctx) when g != :reuse, do: []

  defp reuse_capture_errors(fun, where, :reuse, tm, env, lay, ctx) do
    reuse_capture_errors_data(fun, where, :reuse, tm, env, data_lay?(lay, ctx))
  end

  defp reuse_capture_errors_data(_fun, _where, g, _tm, _env, _data?) when g != :reuse, do: []
  defp reuse_capture_errors_data(_fun, _where, :reuse, _tm, _env, true), do: []

  defp reuse_capture_errors_data(fun, where, :reuse, tm, env, false) do
    names = tm |> restricted_free(env, MapSet.new()) |> Enum.uniq()

    case names do
      [] ->
        []

      ns ->
        ["#{fun.name}: #{where} uses #{Enum.join(ns, ", ")} as reusable"]
    end
  end

  # `Muro.Check.is_data/3`: a + argument of a Data type copies by value.
  # `Atom` is not `Data`. When a book is given, declared data types are
  # checked across all live constructor fields so wrappers around Stream,
  # Buf, Atom, or closures are not treated as copyable Data, and a
  # parameterized `{:data, name, args}` layout is `Data` only when its
  # `length(d.params)` parameter arguments are `Data`.
  defp data_lay?(lay, ctx), do: data_lay?(lay, ctx, MapSet.new())

  defp data_lay?(:nat, _ctx, _seen), do: true
  defp data_lay?(:unit, _ctx, _seen), do: true
  defp data_lay?(:string, _ctx, _seen), do: true
  defp data_lay?(:slice, _ctx, _seen), do: true
  defp data_lay?(:u8, _ctx, _seen), do: true
  defp data_lay?(:u32, _ctx, _seen), do: true
  defp data_lay?(:u64, _ctx, _seen), do: true
  defp data_lay?(:i64, _ctx, _seen), do: true
  defp data_lay?(:wbool, _ctx, _seen), do: true
  defp data_lay?(:f32, _ctx, _seen), do: true
  defp data_lay?({:buf, _}, _ctx, _seen), do: false
  defp data_lay?({:data, "Atom"}, _ctx, _seen), do: false
  defp data_lay?({:data, "Atom", _}, _ctx, _seen), do: false

  defp data_lay?({:data, name}, ctx, seen) do
    data_decl_is_data?(name, nil, ctx, seen)
  end

  defp data_lay?({:data, name, args}, ctx, seen) when is_list(args) do
    case find_data(ctx.book, name) do
      nil ->
        ctx.book == nil and Enum.all?(args, &data_lay?(&1, ctx, seen))

      d ->
        np = length(Map.get(d, :params, []))

        if length(args) >= np do
          param_args = Enum.take(args, np)

          Enum.all?(param_args, &data_lay?(&1, ctx, seen)) and
            data_decl_is_data?(name, param_args, ctx, seen)
        else
          false
        end
    end
  end

  defp data_lay?({:opt, a}, ctx, seen), do: data_lay?(a, ctx, seen)

  defp data_lay?({:pair, a, b}, ctx, seen),
    do: data_lay?(a, ctx, seen) and data_lay?(b, ctx, seen)

  defp data_lay?(_, _ctx, _seen), do: false

  defp data_decl_is_data?("Atom", _args, _ctx, _seen), do: false
  defp data_decl_is_data?(_name, _args, %{book: nil}, _seen), do: true

  defp data_decl_is_data?(name, args, ctx, seen) do
    if MapSet.member?(seen, name) do
      true
    else
      case find_data(ctx.book, name) do
        nil ->
          true

        d ->
          pnames = Enum.map(Map.get(d, :params, []), fn {_q, x, _a} -> x end)

          p_env =
            if is_list(args) do
              Enum.zip(pnames, args) |> Map.new()
            else
              Map.new(pnames, &{&1, :data_param})
            end

          seen1 = MapSet.put(seen, name)
          Enum.all?(d.ctors, &ctor_fields_data?(&1.type, p_env, ctx, seen1))
      end
    end
  end

  defp ctor_fields_data?({:pi, q, a, _x, b}, p_env, ctx, seen) do
    case Muro.Grade.kernel_qty(q) do
      :erased ->
        ctor_fields_data?(b, p_env, ctx, seen)

      :reuse ->
        named_ty_is_copy?(a, p_env, ctx, seen) and ctor_fields_data?(b, p_env, ctx, seen)

      _ ->
        named_ty_is_data?(a, p_env, ctx, seen) and ctor_fields_data?(b, p_env, ctx, seen)
    end
  end

  defp ctor_fields_data?(_ret, _p_env, _ctx, _seen), do: true

  defp named_ty_is_copy?({:pi, _, _, _, _}, _p_env, _ctx, _seen), do: true

  defp named_ty_is_copy?({:prod, a, b}, p_env, ctx, seen),
    do: named_ty_is_copy?(a, p_env, ctx, seen) and named_ty_is_copy?(b, p_env, ctx, seen)

  defp named_ty_is_copy?({:ann, t, _}, p_env, ctx, seen),
    do: named_ty_is_copy?(t, p_env, ctx, seen)

  defp named_ty_is_copy?({:rwt, _, _, _, t}, p_env, ctx, seen),
    do: named_ty_is_copy?(t, p_env, ctx, seen)

  defp named_ty_is_copy?({:rwt, _, _, t}, p_env, ctx, seen),
    do: named_ty_is_copy?(t, p_env, ctx, seen)

  defp named_ty_is_copy?({tag, name} = t, p_env, ctx, seen)
       when tag in [:var, :def] and is_binary(name) do
    cond do
      Map.has_key?(p_env, name) ->
        named_ty_is_data?(t, p_env, ctx, seen)

      find_data(ctx.book, name) != nil ->
        named_ty_is_data?(t, p_env, ctx, seen)

      true ->
        case find_spec_def(ctx.book, name) do
          %{body: body} when body != nil ->
            if MapSet.member?(seen, {:alias, name}) do
              false
            else
              named_ty_is_copy?(body, %{}, ctx, MapSet.put(seen, {:alias, name}))
            end

          _ ->
            false
        end
    end
  end

  defp named_ty_is_copy?(t, p_env, ctx, seen), do: named_ty_is_data?(t, p_env, ctx, seen)

  defp named_ty_is_data?(:nat, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?(:unit, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?(:empty, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?(:string, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?(:bytes, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?(:slice, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?(:i64, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?(:f32ty, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?({:tensor, _, _}, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?({:word, {:ty, _}, []}, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?({:word, :bool, []}, _p_env, _ctx, _seen), do: true
  defp named_ty_is_data?({:word, {:optk, _}, []}, _p_env, _ctx, _seen), do: true

  defp named_ty_is_data?({:word, :opt, [a]}, p_env, ctx, seen),
    do: named_ty_is_data?(a, p_env, ctx, seen)

  defp named_ty_is_data?({:prod, a, b}, p_env, ctx, seen),
    do: named_ty_is_data?(a, p_env, ctx, seen) and named_ty_is_data?(b, p_env, ctx, seen)

  defp named_ty_is_data?({:ann, t, _}, p_env, ctx, seen),
    do: named_ty_is_data?(t, p_env, ctx, seen)

  defp named_ty_is_data?({:rwt, _, _, _, t}, p_env, ctx, seen),
    do: named_ty_is_data?(t, p_env, ctx, seen)

  defp named_ty_is_data?({:rwt, _, _, t}, p_env, ctx, seen),
    do: named_ty_is_data?(t, p_env, ctx, seen)

  defp named_ty_is_data?(:atom, _p_env, _ctx, _seen), do: false
  defp named_ty_is_data?({:bufty, _}, _p_env, _ctx, _seen), do: false
  defp named_ty_is_data?({:stream, _}, _p_env, _ctx, _seen), do: false
  defp named_ty_is_data?({:nu, _, _}, _p_env, _ctx, _seen), do: false
  defp named_ty_is_data?({:pi, _, _, _, _}, _p_env, _ctx, _seen), do: false

  defp named_ty_is_data?(t, p_env, ctx, seen) do
    {h, as} = unapp_named(t, [])

    case h do
      {tag, name} when tag in [:var, :def] and is_binary(name) ->
        cond do
          name == "Atom" ->
            false

          as == [] and Map.has_key?(p_env, name) ->
            case Map.fetch!(p_env, name) do
              :data_param -> true
              lay -> data_lay?(lay, ctx, seen)
            end

          d = find_data(ctx.book, name) ->
            np = length(Map.get(d, :params, []))

            length(as) >= np and
              Enum.all?(Enum.take(as, np), &named_ty_is_data?(&1, p_env, ctx, seen)) and
              data_decl_is_data?(name, nil, ctx, seen)

          true ->
            case find_spec_def(ctx.book, name) do
              %{body: body} when as == [] ->
                if MapSet.member?(seen, {:alias, name}) do
                  false
                else
                  named_ty_is_data?(body, %{}, ctx, MapSet.put(seen, {:alias, name}))
                end

              %{body: _} when is_list(ctx.book) ->
                if MapSet.member?(seen, {:alias, name}) do
                  false
                else
                  lay =
                    IR.type_layout(ctx.book, t, lay_spec_env(p_env), nil, closures: true)

                  data_lay?(lay, ctx, MapSet.put(seen, {:alias, name}))
                end

              _ ->
                false
            end
        end

      _ ->
        if is_list(ctx.book) do
          lay = IR.type_layout(ctx.book, t, lay_spec_env(p_env), nil, closures: true)
          data_lay?(lay, ctx, seen)
        else
          false
        end
    end
  end

  defp unapp_named({:app, f, a}, acc), do: unapp_named(f, [a | acc])
  defp unapp_named({:ann, f, _}, acc), do: unapp_named(f, acc)
  defp unapp_named({:rwt, _, _, _, f}, acc), do: unapp_named(f, acc)
  defp unapp_named({:rwt, _, _, f}, acc), do: unapp_named(f, acc)
  defp unapp_named(h, acc), do: {h, acc}

  defp contains_buf_lay?({:buf, _}, _ctx, _seen), do: true

  defp contains_buf_lay?({:pair, a, b}, ctx, seen),
    do: contains_buf_lay?(a, ctx, seen) or contains_buf_lay?(b, ctx, seen)

  defp contains_buf_lay?({:opt, a}, ctx, seen), do: contains_buf_lay?(a, ctx, seen)
  defp contains_buf_lay?({:stream, a}, ctx, seen), do: contains_buf_lay?(a, ctx, seen)

  defp contains_buf_lay?({:fn, a, b}, ctx, seen),
    do: contains_buf_lay?(a, ctx, seen) or contains_buf_lay?(b, ctx, seen)

  defp contains_buf_lay?({:data, name}, ctx, seen),
    do: data_decl_contains_buf?(name, nil, ctx, seen)

  defp contains_buf_lay?({:data, name, args}, ctx, seen) when is_list(args) do
    Enum.any?(args, &contains_buf_lay?(&1, ctx, seen)) or
      data_decl_contains_buf?(name, args, ctx, seen)
  end

  defp contains_buf_lay?(_, _ctx, _seen), do: false

  defp data_decl_contains_buf?(_name, _args, %{book: nil}, _seen), do: false

  defp data_decl_contains_buf?(name, args, ctx, seen) do
    if MapSet.member?(seen, name) do
      false
    else
      case find_data(ctx.book, name) do
        nil ->
          false

        d ->
          pnames = Enum.map(Map.get(d, :params, []), fn {_q, x, _a} -> x end)

          p_env =
            if is_list(args) do
              Enum.zip(pnames, args) |> Map.new()
            else
              Map.new(pnames, &{&1, :data_param})
            end

          seen1 = MapSet.put(seen, name)
          Enum.any?(d.ctors, &ctor_fields_buf?(&1.type, p_env, ctx, seen1))
      end
    end
  end

  defp ctor_fields_buf?({:pi, q, a, _x, b}, p_env, ctx, seen) do
    if Muro.Grade.kernel_qty(q) == :erased do
      ctor_fields_buf?(b, p_env, ctx, seen)
    else
      named_ty_contains_buf?(a, p_env, ctx, seen) or ctor_fields_buf?(b, p_env, ctx, seen)
    end
  end

  defp ctor_fields_buf?(_ret, _p_env, _ctx, _seen), do: false

  defp named_ty_contains_buf?({:bufty, _}, _p_env, _ctx, _seen), do: true

  defp named_ty_contains_buf?({:prod, a, b}, p_env, ctx, seen),
    do: named_ty_contains_buf?(a, p_env, ctx, seen) or named_ty_contains_buf?(b, p_env, ctx, seen)

  defp named_ty_contains_buf?({:word, :opt, [a]}, p_env, ctx, seen),
    do: named_ty_contains_buf?(a, p_env, ctx, seen)

  defp named_ty_contains_buf?({:stream, a}, p_env, ctx, seen),
    do: named_ty_contains_buf?(a, p_env, ctx, seen)

  defp named_ty_contains_buf?({:nu, _, a}, p_env, ctx, seen),
    do: named_ty_contains_buf?(a, p_env, ctx, seen)

  defp named_ty_contains_buf?({:pi, q, a, _x, b}, p_env, ctx, seen) do
    if Muro.Grade.kernel_qty(q) == :erased do
      named_ty_contains_buf?(b, p_env, ctx, seen)
    else
      named_ty_contains_buf?(a, p_env, ctx, seen) or named_ty_contains_buf?(b, p_env, ctx, seen)
    end
  end

  defp named_ty_contains_buf?({:ann, t, _}, p_env, ctx, seen),
    do: named_ty_contains_buf?(t, p_env, ctx, seen)

  defp named_ty_contains_buf?(t, p_env, ctx, seen) do
    {h, as} = unapp_named(t, [])

    case h do
      {tag, name} when tag in [:var, :def] and is_binary(name) ->
        cond do
          as == [] and Map.has_key?(p_env, name) ->
            case Map.fetch!(p_env, name) do
              :data_param -> false
              lay -> contains_buf_lay?(lay, ctx, seen)
            end

          d = find_data(ctx.book, name) ->
            np = length(Map.get(d, :params, []))

            Enum.any?(Enum.take(as, np), &named_ty_contains_buf?(&1, p_env, ctx, seen)) or
              data_decl_contains_buf?(name, nil, ctx, seen)

          true ->
            case find_spec_def(ctx.book, name) do
              %{body: body} when as == [] ->
                if MapSet.member?(seen, {:alias, name}) do
                  false
                else
                  named_ty_contains_buf?(body, %{}, ctx, MapSet.put(seen, {:alias, name}))
                end

              %{body: _} ->
                case IR.buf_alias_layout_in(ctx.book, t, lay_spec_env(p_env)) do
                  {:ok, lay} -> contains_buf_lay?(lay, ctx, seen)
                  :none -> false
                end

              _ ->
                if is_list(ctx.book) do
                  case IR.buf_alias_layout_in(ctx.book, t, lay_spec_env(p_env)) do
                    {:ok, lay} -> contains_buf_lay?(lay, ctx, seen)
                    :none -> false
                  end
                else
                  false
                end
            end
        end

      _ ->
        if is_list(ctx.book) do
          case IR.buf_alias_layout_in(ctx.book, t, lay_spec_env(p_env)) do
            {:ok, lay} -> contains_buf_lay?(lay, ctx, seen)
            :none -> false
          end
        else
          false
        end
    end
  end

  defp restricted_free({:var, x}, env, bound) do
    if MapSet.member?(bound, x) do
      []
    else
      case env do
        %{^x => %{grade: g}} when g in [:linear, :affine] -> [x]
        _ -> []
      end
    end
  end

  defp restricted_free({:let, x, _, _, v, b}, env, bound) do
    restricted_free(v, env, bound) ++ restricted_free(b, env, MapSet.put(bound, x))
  end

  defp restricted_free({:lam, name, _, _, body}, env, bound) when is_binary(name),
    do: restricted_free(body, env, MapSet.put(bound, name))

  defp restricted_free({:letp, a, b, e, body}, env, bound) do
    restricted_free(e, env, bound) ++
      restricted_free(body, env, bound |> MapSet.put(a) |> MapSet.put(b))
  end

  defp restricted_free({:with_buf, _elem, len, init, bname, _g, body}, env, bound)
       when is_binary(bname) do
    restricted_free(len, env, bound) ++
      restricted_free(init, env, bound) ++
      restricted_free(body, env, MapSet.put(bound, bname))
  end

  defp restricted_free({:match, s, arms}, env, bound) when is_list(arms) do
    restricted_free(s, env, bound) ++ restricted_free_arms(arms, env, bound)
  end

  defp restricted_free({:match, s, _lay, arms}, env, bound) when is_list(arms) do
    restricted_free(s, env, bound) ++ restricted_free_arms(arms, env, bound)
  end

  defp restricted_free(t, env, bound) when is_tuple(t) do
    Enum.flat_map(tuple_children(t), &restricted_free(&1, env, bound))
  end

  defp restricted_free(t, env, bound) when is_list(t),
    do: Enum.flat_map(t, &restricted_free(&1, env, bound))

  defp restricted_free(_t, _env, _bound), do: []

  defp restricted_free_arms(arms, env, bound) do
    Enum.flat_map(arms, fn {:arm, _, names, tm} ->
      restricted_free(tm, env, MapSet.union(bound, MapSet.new(names)))
    end)
  end

  defp ungraded_errors(fun) do
    params =
      Enum.flat_map(fun.params, fn
        {n, _lay} when is_binary(n) ->
          ["#{fun.name}: parameter #{n} is missing a grade"]

        _ ->
          []
      end)

    params ++ ungraded_tm(fun.name, fun.body)
  end

  defp ungraded_tm(fun, {:let, x, _lay, _v, b} = t) when tuple_size(t) == 5 do
    ["#{fun}: let #{x} is missing a grade"] ++ ungraded_tm(fun, b)
  end

  defp ungraded_tm(fun, {:lam, name, _lay, body} = t)
       when is_binary(name) and tuple_size(t) == 4 do
    ["#{fun}: λ #{name} is missing a grade"] ++ ungraded_tm(fun, body)
  end

  defp ungraded_tm(_fun, {:gfold2, _}), do: []

  defp ungraded_tm(fun, t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.flat_map(&ungraded_tm(fun, &1))
  end

  defp ungraded_tm(fun, t) when is_list(t), do: Enum.flat_map(t, &ungraded_tm(fun, &1))
  defp ungraded_tm(_fun, _t), do: []

  defp tuple_children(t) do
    case t do
      :ze ->
        []

      :tt ->
        []

      :abort ->
        []

      {:nat, _} ->
        []

      {:var, _} ->
        []

      {:byt, _} ->
        []

      {:str, _} ->
        []

      {:su, u} ->
        [u]

      {:call, _, args} ->
        args

      {:con, _, _, args} ->
        args

      {:wrd, _, _, args} ->
        args

      {:f32, _, args} ->
        args

      {:pair, a, b} ->
        [a, b]

      {:uncons, e} ->
        [e]

      {:stream, seed, caps, _} ->
        Enum.map(caps, &elem(&1, 1)) ++ [seed]

      {:bfold, _, caps, z, s} ->
        Enum.map(caps, &elem(&1, 1)) ++ [z, s]

      # The body and the stop are closed over the loop's binders.
      {:loop, caps, _o, _r, _a, z, s, _stop, _body} ->
        Enum.map(caps, &elem(&1, 3)) ++ [z, s]

      {:inout, _, args} ->
        args

      {:buf_len, b} ->
        [b]

      {:buf_get, b, i} ->
        [b, i]

      {:buf_set, b, i, v} ->
        [b, i, v]

      {:buf_swap, b, i, v} ->
        [b, i, v]

      {:bcat, a, b} ->
        [a, b]

      {:blen, a} ->
        [a]

      {:beq, a, b} ->
        [a, b]

      {:bsub, s, o, n} ->
        [s, o, n]

      {:bget, s, i} ->
        [s, i]

      {:btil, s, b} ->
        [s, b]

      {:baft, s, b} ->
        [s, b]

      {:sbytes, s} ->
        [s]

      {:bunc, s} ->
        [s]

      {:scat, a, b} ->
        [a, b]

      {:slen, a} ->
        [a]

      {:seq, a, b} ->
        [a, b]

      {:js, _} ->
        []

      {:gfold2, _} ->
        []

      other ->
        other
        |> Tuple.to_list()
        |> Enum.filter(&(is_tuple(&1) or is_list(&1)))
    end
  end
end
