defmodule Muro.IR.Loop do
  @moduledoc """
  Byte folds as loops (Phase 1a of the `Muro.IR` plan).

  `Muro.IR.elaborate/2` prints a `sliceFold` as `{:bfold, step, caps,
  z, s}` and the fold body as a generated function `step`, so a back
  end that follows the image calls `step` once per octet and passes the
  accumulator to it by value and back. `funs/2` replaces every such
  fold with the loop the step describes:

      {:loop, caps, octet, rest, acc, z, s, stop, body}

    * `caps` is `[{name, layout, grade, term}]`: the step's capture
      parameters, each bound once to its term before the first octet.
    * `octet` and `rest` are the step's octet and remainder parameters,
      `{name, :u8, grade}` and `{name, :slice, grade}`.
    * `acc` is the step's accumulator parameter, `{name, layout,
      grade}`. It holds `z` before the first octet and the value of
      `body` after each one; the loop's value is its last value.
    * `s` is the input.
    * `stop` is `:none` or `{v, test}`, the early exit of
      `Muro.IR.Share.stop/2`: before each octet, `test` is evaluated
      with `v` bound to the accumulator, and the loop ends when it is
      the `:u64` `1`. `Muro.IR.Share.stop/2` only returns a test that
      holds exactly when the rest of the fold is the identity, so the
      exit does not change the value.
    * `body` is the step's body. Its free variables are the loop's
      binders and nothing else: the step was a closed function.

  A fold whose step is not a generated fold step of the image, or
  whose step does not have exactly the captures plus the three fold
  parameters, is left as it is. A generated fold step that no fold
  refers to any more is dropped from the image.

  ## In-place calls

  A loop body whose value, along a tail path (through `let`, `letp`,
  and match arms that do not rebind the accumulator), is a call
  `f(..., acc, ...)` that passes the accumulator once and nowhere else
  in its arguments becomes `{:inout, f, args}` when that argument may
  be updated in place. That is so when the accumulator is `:linear` or
  `:affine` (no copy of the old value is kept), the parameter of `f`
  in its place has the accumulator's layout, `f` returns that same
  layout, the layout is a by-value struct (`Muro.IR.Rep.value_lay?/2`,
  so `book:` must be given), `f` is a run and not a generated step,
  and the body of `f` holds no stream (a stream would need a second
  copy of its step functions). `f` gets the field `inout: name`, the
  parameter it updates. The grade of that parameter inside `f` does
  not matter: `f` reads it only before it writes its result. Each run
  updates at most one parameter: the first fold that asks for one
  decides it.

  `{:inout, f, args}` has the value of `{:call, f, args}`. A back end
  may instead pass the accumulator by reference and let `f` overwrite
  it: the call is the last thing the iteration does with the
  accumulator, so nothing reads the old value after the update, and
  `f` reads its parameter only before it writes its result.

  `Muro.IR.Check` validates both forms, and `Muro.IR.Eval` evaluates
  them, spending one unit of fuel per octet, as the step call did.
  `Muro.Emit.C` runs this pass after `Muro.IR.Share`. Rust, Zig, and
  the other back ends do not read it.

  ## One walk

  After lowering, and before in-place calls are marked, three shapes
  become one loop. The value is the one the separate loops had. A
  fold that stops early is not part of any of them: stopping would
  skip a walk the other fold still does, and running on would keep
  work the stopped fold skipped. A body, start, or opened step that
  contains `:abort` is also left unjoined: the separate folds would
  not take the other step after an abort.

    * Several folds of one slice, each a word, `Nat`, a slice, or
      another scalar, and each a field of one constructor, are one
      loop whose accumulator is that constructor. A fold of a
      different slice stays where it is. A fold whose accumulator is
      a data value stays where it is, so an in-place update is still
      marked on that loop.
    * A fold of a struct whose start is a fold of that same struct
      and that same slice is one loop when each step writes different
      fields and neither step reads a field the other writes. The
      start value is the inner fold's start. A step that is one call
      with the accumulator passed once is read the same way, one
      level. Anything else, including a step that stops, stays two
      loops.
    * A struct fold whose body rebuilds the constructor and writes
      one field as a fold of the same slice, starting from that
      field's own start and not reading the outer byte, the outer
      accumulator, or the field it replaces, is one loop. The other
      fields are the ordinary step. A nested fold of the remaining
      suffix stays nested.

  `fuse: false` leaves the loops separate. There is no Agda theorem
  for this rewrite: `Muro.IR.Eval` and the compiled C are the check.
  """

  alias Muro.IR
  alias Muro.IR.{Rep, Share}

  @restricted [:linear, :affine]

  @doc """
  Lower every byte fold of `funs` to a loop.

  `opts` may set `book:`, the named book. Without it no call is marked
  `:inout`, because a by-value struct cannot be recognised. `fuse:
  false` lowers and marks in-place calls without joining loops.
  """
  def funs(funs, opts \\ []) when is_list(funs) and is_list(opts) do
    funs = Enum.map(funs, &IR.normalize_fun/1)
    book = Keyword.get(opts, :book)

    steps =
      for f <- funs, fold_step?(f), into: %{}, do: {f.name, f}

    runs = for f <- funs, not Map.get(f, :generated, false), into: %{}, do: {f.name, f}
    ctx = %{steps: steps, runs: runs}

    lowered = Enum.map(funs, fn f -> %{f | body: lower(f.body, ctx)} end)

    fused =
      if Keyword.get(opts, :fuse, true) do
        by_name = Map.new(lowered, &{&1.name, &1})
        Enum.map(lowered, fn f -> %{f | body: fuse_tm(f.body, by_name, book)} end)
      else
        lowered
      end

    fused |> mark_inout(book) |> drop_dead_steps()
  end

  @doc "Whether `t` holds a byte fold that `funs/2` did not lower."
  def bfold?({:bfold, _, _, _, _}), do: true
  def bfold?({:gfold2, _}), do: false
  def bfold?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&bfold?/1)
  def bfold?(t) when is_list(t), do: Enum.any?(t, &bfold?/1)
  def bfold?(_), do: false

  @doc "The number of `{:loop, ...}` forms in `t`."
  def loops({:loop, caps, _o, _r, _a, z, s, _stop, body}) do
    1 + loops(Enum.map(caps, &elem(&1, 3))) + loops(z) + loops(s) + loops(body)
  end

  def loops({:gfold2, _}), do: 0
  def loops(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.map(&loops/1) |> Enum.sum()
  def loops(t) when is_list(t), do: t |> Enum.map(&loops/1) |> Enum.sum()
  def loops(_), do: 0

  defp fold_step?(f), do: Map.get(f, :generated, false) and Map.get(f, :fold, false)

  # -- lowering ----------------------------------------------------------

  defp lower({:bfold, step, caps, z, s} = t, ctx) when is_list(caps) do
    with %{params: params, body: body} = fun <- Map.get(ctx.steps, step),
         true <- length(params) == length(caps) + 3 do
      {cap_ps, [octet, rest, acc]} = Enum.split(params, length(caps))

      lcaps =
        Enum.zip_with(cap_ps, caps, fn {n, lay, g}, {_cn, tm} -> {n, lay, g, lower(tm, ctx)} end)

      {:loop, lcaps, octet, rest, acc, lower(z, ctx), lower(s, ctx), stop(fun, ctx),
       lower(body, ctx)}
    else
      _ -> lower_children(t, ctx)
    end
  end

  defp lower({:with_buf, elem, len, init, bname, bgrade, body}, ctx) when is_binary(bname) do
    {:with_buf, elem, lower(len, ctx), lower(init, ctx), bname, bgrade, lower(body, ctx)}
  end

  defp lower({:gfold2, _} = t, _ctx), do: t

  defp lower(t, ctx), do: lower_children(t, ctx)

  defp lower_children(t, ctx) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&lower(&1, ctx)) |> List.to_tuple()
  end

  defp lower_children(t, ctx) when is_list(t), do: Enum.map(t, &lower(&1, ctx))
  defp lower_children(t, _ctx), do: t

  defp stop(step, ctx) do
    case Share.stop(step, ctx.runs) do
      {:ok, v, test} -> {v, test}
      :none -> :none
    end
  end

  # -- in-place calls ----------------------------------------------------

  defp mark_inout(funs, nil), do: funs

  defp mark_inout(funs, book) do
    by_name = Map.new(funs, &{&1.name, &1})

    {funs, chosen} =
      Enum.map_reduce(funs, %{}, fn f, chosen ->
        {body, chosen} = io_walk(f.body, by_name, book, chosen)
        {%{f | body: body}, chosen}
      end)

    Enum.map(funs, fn f ->
      case Map.fetch(chosen, f.name) do
        {:ok, i} -> Map.put(f, :inout, IR.param_name(Enum.at(f.params, i)))
        :error -> f
      end
    end)
  end

  # Every loop of `t`, outermost first, with its body's tail calls
  # rewritten where that is allowed.
  defp io_walk({:loop, caps, o, r, {acc, alay, ag} = a, z, s, stop, body}, by_name, book, chosen) do
    {caps, chosen} =
      Enum.map_reduce(caps, chosen, fn {n, lay, g, tm}, chosen ->
        {tm, chosen} = io_walk(tm, by_name, book, chosen)
        {{n, lay, g, tm}, chosen}
      end)

    {z, chosen} = io_walk(z, by_name, book, chosen)
    {s, chosen} = io_walk(s, by_name, book, chosen)
    {body, chosen} = io_walk(body, by_name, book, chosen)

    {body, chosen} =
      if ag in @restricted,
        do: io_tail(body, acc, alay, by_name, book, chosen),
        else: {body, chosen}

    {{:loop, caps, o, r, a, z, s, stop, body}, chosen}
  end

  defp io_walk({:gfold2, _} = t, _by_name, _book, chosen), do: {t, chosen}

  defp io_walk(t, by_name, book, chosen) when is_tuple(t) do
    {xs, chosen} = io_walk(Tuple.to_list(t), by_name, book, chosen)
    {List.to_tuple(xs), chosen}
  end

  defp io_walk(t, by_name, book, chosen) when is_list(t),
    do: Enum.map_reduce(t, chosen, &io_walk(&1, by_name, book, &2))

  defp io_walk(t, _by_name, _book, chosen), do: {t, chosen}

  defp io_tail({:let, x, lay, g, v, b}, acc, alay, by_name, book, chosen) when x != acc do
    {b, chosen} = io_tail(b, acc, alay, by_name, book, chosen)
    {{:let, x, lay, g, v, b}, chosen}
  end

  defp io_tail({:letp, a, b, e, body}, acc, alay, by_name, book, chosen)
       when a != acc and b != acc do
    {body, chosen} = io_tail(body, acc, alay, by_name, book, chosen)
    {{:letp, a, b, e, body}, chosen}
  end

  defp io_tail({:match, s, arms}, acc, alay, by_name, book, chosen) when is_list(arms) do
    {arms, chosen} = io_arms(arms, acc, alay, by_name, book, chosen)
    {{:match, s, arms}, chosen}
  end

  defp io_tail({:match, s, lay, arms}, acc, alay, by_name, book, chosen) when is_list(arms) do
    {arms, chosen} = io_arms(arms, acc, alay, by_name, book, chosen)
    {{:match, s, lay, arms}, chosen}
  end

  defp io_tail({:call, f, args} = t, acc, alay, by_name, book, chosen) when is_list(args) do
    with %{} = callee <- Map.get(by_name, f),
         {:ok, i} <- acc_slot(args, acc),
         true <- io_param?(callee, i, alay, book),
         true <- Map.get(chosen, f, i) == i do
      {{:inout, f, args}, Map.put(chosen, f, i)}
    else
      _ -> {t, chosen}
    end
  end

  defp io_tail(t, _acc, _alay, _by_name, _book, chosen), do: {t, chosen}

  defp io_arms(arms, acc, alay, by_name, book, chosen) do
    Enum.map_reduce(arms, chosen, fn {:arm, c, ns, tm} = arm, chosen ->
      if acc in ns do
        {arm, chosen}
      else
        {tm, chosen} = io_tail(tm, acc, alay, by_name, book, chosen)
        {{:arm, c, ns, tm}, chosen}
      end
    end)
  end

  @doc false
  # The index of the one argument that is the accumulator, when no other
  # argument mentions it.
  def acc_slot(args, acc) do
    case Enum.filter(Enum.with_index(args), fn {a, _} -> a == {:var, acc} end) do
      [{_, i}] ->
        others = List.delete_at(args, i)
        if Enum.any?(others, &mentions?(&1, acc)), do: :error, else: {:ok, i}

      _ ->
        :error
    end
  end

  @doc false
  # Whether parameter `i` of `callee` may be updated in place by a loop
  # whose `:linear` or `:affine` accumulator has layout `alay`.
  def io_param?(callee, i, alay, book) do
    case Enum.at(callee.params, i) do
      nil ->
        false

      p ->
        IR.param_lay(p) == alay and callee.ret == alay and
          not Map.get(callee, :generated, false) and not match?({:gfold2, _}, callee.body) and
          Rep.value_lay?(book, alay) and not stream?(callee.body)
    end
  end

  defp stream?({:stream, _, _, _}), do: true
  defp stream?({:gfold2, _}), do: false
  defp stream?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&stream?/1)
  defp stream?(t) when is_list(t), do: Enum.any?(t, &stream?/1)
  defp stream?(_), do: false

  # Syntactic, so a shadowed name still counts: that only declines.
  defp mentions?({:var, x}, x), do: true
  defp mentions?({:gfold2, _}, _x), do: false
  defp mentions?(t, x) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&mentions?(&1, x))
  defp mentions?(t, x) when is_list(t), do: Enum.any?(t, &mentions?(&1, x))
  defp mentions?(_, _), do: false

  # -- dead steps --------------------------------------------------------

  # A generated fold step stays while a remaining `bfold` names it. A
  # stream step is never dropped here.
  defp drop_dead_steps(funs) do
    live =
      funs
      |> Enum.reject(&fold_step?/1)
      |> reach(Map.new(funs, &{&1.name, &1}), MapSet.new())

    Enum.filter(funs, fn f -> not fold_step?(f) or MapSet.member?(live, f.name) end)
  end

  defp reach([], _by_name, seen), do: seen

  defp reach([f | fs], by_name, seen) do
    new =
      f.body
      |> fold_names([])
      |> Enum.reject(&MapSet.member?(seen, &1))
      |> Enum.uniq()

    seen = Enum.reduce(new, seen, &MapSet.put(&2, &1))
    more = for n <- new, g = Map.get(by_name, n), do: g
    reach(more ++ fs, by_name, seen)
  end

  defp fold_names({:bfold, step, caps, z, s}, acc),
    do: fold_names([caps, z, s], [step | acc])

  defp fold_names({:gfold2, _}, acc), do: acc
  defp fold_names(t, acc) when is_tuple(t), do: fold_names(Tuple.to_list(t), acc)
  defp fold_names(t, acc) when is_list(t), do: Enum.reduce(t, acc, &fold_names/2)
  defp fold_names(_, acc), do: acc

  # -- fusion -------------------------------------------------------------
  #
  # Children first, then one attempt at the node. The result is not
  # walked again. Call opening reads the lowered, unfused callees.

  @scalar [:u8, :u32, :u64, :i64, :f32, :nat, :unit, :wbool, :string, :slice, :atom]

  defp fuse_tm({:gfold2, _} = t, _by_name, _book), do: t

  defp fuse_tm(t, by_name, book) do
    t = fuse_children(t, by_name, book)

    case fuse_here(t, by_name, book) do
      {:ok, u} -> u
      :no -> t
    end
  end

  defp fuse_here(t, by_name, book) do
    case try_carried(t, by_name) do
      {:ok, u} ->
        {:ok, u}

      :no ->
        case try_nested(t, by_name) do
          {:ok, u} -> {:ok, u}
          :no -> try_join(t, by_name, book)
        end
    end
  end

  defp fuse_children({:loop, caps, o, r, a, z, s, stop, body}, by_name, book) do
    caps = Enum.map(caps, fn {n, lay, g, tm} -> {n, lay, g, fuse_tm(tm, by_name, book)} end)

    {:loop, caps, o, r, a, fuse_tm(z, by_name, book), fuse_tm(s, by_name, book),
     fuse_stop(stop, by_name, book), fuse_tm(body, by_name, book)}
  end

  defp fuse_children({:arm, c, ns, tm}, by_name, book),
    do: {:arm, c, ns, fuse_tm(tm, by_name, book)}

  defp fuse_children({:with_buf, elem, len, init, bname, bgrade, body}, by_name, book)
       when is_binary(bname) do
    {:with_buf, elem, fuse_tm(len, by_name, book), fuse_tm(init, by_name, book), bname, bgrade,
     fuse_tm(body, by_name, book)}
  end

  defp fuse_children(t, by_name, book) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&fuse_tm(&1, by_name, book)) |> List.to_tuple()
  end

  defp fuse_children(t, by_name, book) when is_list(t),
    do: Enum.map(t, &fuse_tm(&1, by_name, book))

  defp fuse_children(t, _by_name, _book), do: t

  defp fuse_stop(:none, _by_name, _book), do: :none
  defp fuse_stop({v, test}, by_name, book), do: {v, fuse_tm(test, by_name, book)}
  defp fuse_stop(other, _by_name, _book), do: other

  # Syntactic, like `stream?/1`: any `:abort` in a participating term,
  # including a dead arm, declines a join.
  defp abort?(:abort), do: true
  defp abort?({:gfold2, _}), do: false
  defp abort?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&abort?/1)
  defp abort?(t) when is_list(t), do: Enum.any?(t, &abort?/1)
  defp abort?(_), do: false

  defp buf_op?(tm, by_name), do: buf_op?(tm, by_name, MapSet.new())

  defp buf_op?({:with_buf, _, _, _, _, _, _}, _by_name, _seen), do: true
  defp buf_op?({:buf_len, _}, _by_name, _seen), do: true
  defp buf_op?({:buf_get, _, _}, _by_name, _seen), do: true
  defp buf_op?({:buf_set, _, _, _}, _by_name, _seen), do: true
  defp buf_op?({:buf_swap, _, _, _}, _by_name, _seen), do: true

  defp buf_op?({tag, name, args}, by_name, seen) when tag in [:call, :inout] and is_list(args) do
    Enum.any?(args, &buf_op?(&1, by_name, seen)) or call_buf_op?(name, by_name, seen)
  end

  defp buf_op?({:bfold, step, caps, z, s}, by_name, seen) do
    buf_op?([caps, z, s], by_name, seen) or call_buf_op?(step, by_name, seen)
  end

  defp buf_op?({:gfold2, _}, _by_name, _seen), do: false

  defp buf_op?(t, by_name, seen) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&buf_op?(&1, by_name, seen))

  defp buf_op?(t, by_name, seen) when is_list(t),
    do: Enum.any?(t, &buf_op?(&1, by_name, seen))

  defp buf_op?(_, _by_name, _seen), do: false

  defp call_buf_op?(name, by_name, seen) do
    if MapSet.member?(seen, name) do
      false
    else
      case Map.fetch(by_name, name) do
        {:ok, fun} -> buf_op?(fun.body, by_name, MapSet.put(seen, name))
        :error -> false
      end
    end
  end

  # -- adjacent scalar folds ----------------------------------------------

  defp try_join({:con, data, ctor, args}, by_name, book)
       when is_binary(data) and is_list(args) and length(args) >= 2 do
    with true <- Enum.all?(args, &join_loop?/1),
         true <- ctor_join_grades_ok?(book, data, ctor, args),
         slices <- Enum.map(args, fn {:loop, _, _, _, _, _, s, _, _} -> s end),
         true <- match?([_ | _], slices) and Enum.all?(slices, &(&1 == hd(slices))),
         true <- loops(hd(slices)) == 0,
         true <- Enum.all?(args, &caps_clean?/1),
         true <- Enum.all?(args, &(not abort?(&1) and not buf_op?(&1, by_name))) do
      {:ok, join_loops(data, ctor, args)}
    else
      _ -> :no
    end
  end

  defp try_join(_, _by_name, _book), do: :no

  defp ctor_join_grades_ok?(nil, _data, _ctor, _loops), do: true

  defp ctor_join_grades_ok?(book, data, ctor, loops) when is_list(book) do
    case Enum.find(book, &(Map.get(&1, :kind) == :data and Map.get(&1, :name) == data)) do
      %{ctors: cs} ->
        case Enum.find(cs, &(&1.name == ctor)) do
          %{type: ty} ->
            fgrades = live_ctor_grades(ty, [])

            length(fgrades) == length(loops) and
              Enum.zip(loops, fgrades)
              |> Enum.all?(fn {{:loop, _, _, _, {_, _, acc_g}, _, _, _, _}, fg} ->
                join_grade_compatible?(acc_g, fg)
              end)

          _ ->
            true
        end

      _ ->
        true
    end
  end

  defp ctor_join_grades_ok?(_, _data, _ctor, _loops), do: true

  defp live_ctor_grades({:pi, q, _a, _x, b}, acc) do
    if Muro.Grade.kernel_qty(q) == :erased do
      live_ctor_grades(b, acc)
    else
      live_ctor_grades(b, [IR.live_grade(q) | acc])
    end
  end

  defp live_ctor_grades(_ret, acc), do: Enum.reverse(acc)

  defp join_grade_compatible?(_acc_g, :reuse), do: true
  defp join_grade_compatible?(g, g), do: true
  defp join_grade_compatible?(:linear, :affine), do: true
  defp join_grade_compatible?(_, _), do: false

  defp join_loop?({:loop, caps, {_, :u8, _}, {_, :slice, _}, {_, lay, _}, _z, _s, :none, _b})
       when is_list(caps),
       do: lay in @scalar

  defp join_loop?(_), do: false

  defp join_loops(data, ctor, loops) do
    used = MapSet.new(all_names(loops))
    {on, used} = take(used, "b")
    {rn, used} = take(used, "rest")
    {an, used} = take(used, "acc")
    n = length(loops)
    {fields, used} = take_n(used, n, "f")
    cap_lists = Enum.map(loops, fn {:loop, caps, _, _, _, _, _, _, _} -> caps end)
    {caps, maps} = merge_caps(cap_lists, used)

    args =
      loops
      |> Enum.zip(maps)
      |> Enum.zip(fields)
      |> Enum.map(fn {{loop, map}, field} ->
        {:loop, _, {bn, _, _}, {qn, _, _}, {pn, _, _}, _, _, _, body} = loop

        subst(
          body,
          Map.merge(map, %{pn => {:var, field}, bn => {:var, on}, qn => {:var, rn}})
        )
      end)

    zs = Enum.map(loops, fn {:loop, _, _, _, _, z, _, _, _} -> z end)
    grade = if Enum.any?(loops, &reuse_acc?/1), do: :reuse, else: :affine

    {:loop, caps, {on, :u8, :reuse}, {rn, :slice, :reuse}, {an, {:data, data}, grade},
     {:con, data, ctor, zs}, hd(Enum.map(loops, fn {:loop, _, _, _, _, _, s, _, _} -> s end)),
     :none, {:match, {:var, an}, [{:arm, ctor, fields, {:con, data, ctor, args}}]}}
  end

  defp reuse_acc?({:loop, _, _, _, {_, _, :reuse}, _, _, _, _}), do: true
  defp reuse_acc?(_), do: false

  # -- a fold whose start is a fold ---------------------------------------

  defp try_carried(
         {:loop, caps2, o2, r2, {_, {:data, d}, _} = a2,
          {:loop, caps1, o1, r1, {_, {:data, d}, _} = a1, z0, s1, :none, b1}, s2, :none, b2},
         by_name
       ) do
    with true <- s1 == s2 and loops(s1) == 0,
         true <- caps_clean?({:loop, caps1, o1, r1, a1, z0, s1, :none, b1}),
         true <- caps_clean?({:loop, caps2, o2, r2, a2, z0, s2, :none, b2}),
         true <- not (abort?(z0) or abort?(s1) or abort?(caps1) or abort?(caps2)),
         true <- not (buf_op?(z0, by_name) or buf_op?(b1, by_name) or buf_op?(b2, by_name)),
         {:ok, u1} <- field_step(b1, a1, d, by_name),
         {:ok, u2} <- field_step(b2, a2, d, by_name),
         true <- not (buf_op?(u1.args, by_name) or buf_op?(u2.args, by_name)),
         true <- u1.ctor == u2.ctor and length(u1.fields) == length(u2.fields),
         true <- disjoint_steps?(u1, u2) do
      {:ok, carried_loop(caps1, o1, r1, a1, b1, u1, caps2, o2, r2, a2, b2, u2, z0, s2, d)}
    else
      _ -> :no
    end
  end

  defp try_carried(_, _), do: :no

  defp field_step(body, {an, {:data, d}, _}, d, by_name) do
    with {:ok, opened} <- open_step(body, an, by_name),
         true <- not abort?(opened),
         {:ok, ctor, fields, args} <- con_arm(opened, an, d),
         true <- length(fields) == length(args),
         true <- Enum.all?(args, &(loops(&1) == 0)),
         true <- Enum.all?(args, &(not MapSet.member?(free_names(&1), an))) do
      upd =
        args
        |> Enum.with_index()
        |> Enum.flat_map(fn {arg, i} ->
          if arg == {:var, Enum.at(fields, i)}, do: [], else: [i]
        end)
        |> MapSet.new()

      reads =
        Map.new(upd, fn i ->
          {i, field_reads(Enum.at(args, i), fields)}
        end)

      {:ok, %{ctor: ctor, fields: fields, args: args, upd: upd, reads: reads}}
    else
      _ -> :no
    end
  end

  defp field_step(_, _, _, _), do: :no

  # One call, every argument a variable, the accumulator passed once.
  # The callee is a run. Its body has to be the field match itself.
  defp open_step({:call, f, args}, acc, by_name) when is_list(args) do
    with %{} = fun <- Map.get(by_name, f),
         false <- Map.get(fun, :generated, false),
         true <- length(fun.params) == length(args),
         true <- Enum.all?(args, &match?({:var, _}, &1)),
         [{_, _}] <- Enum.filter(Enum.with_index(args), fn {a, _} -> a == {:var, acc} end) do
      map =
        fun.params
        |> Enum.zip(args)
        |> Map.new(fn {{n, _, _}, arg} -> {n, arg} end)

      case subst(fun.body, map) do
        {:match, {:var, ^acc}, [_]} = m -> {:ok, m}
        {:match, {:var, ^acc}, lay, [_]} = m when not is_list(lay) -> {:ok, m}
        _ -> :no
      end
    else
      _ -> :no
    end
  end

  defp open_step({:match, {:var, acc}, [_]} = m, acc, _by_name), do: {:ok, m}

  defp open_step({:match, {:var, acc}, lay, [_]} = m, acc, _by_name) when not is_list(lay),
    do: {:ok, m}

  defp open_step(_, _, _), do: :no

  defp disjoint_steps?(u, v) do
    MapSet.disjoint?(u.upd, v.upd) and cross_ok?(u, v) and cross_ok?(v, u)
  end

  defp cross_ok?(u, v) do
    Enum.all?(u.upd, fn i -> MapSet.disjoint?(Map.fetch!(u.reads, i), v.upd) end)
  end

  defp field_reads(arg, fields) do
    free = free_names(arg)

    fields
    |> Enum.with_index()
    |> Enum.flat_map(fn {name, i} -> if MapSet.member?(free, name), do: [i], else: [] end)
    |> MapSet.new()
  end

  defp carried_loop(caps1, o1, r1, a1, _b1, u1, caps2, o2, r2, a2, _b2, u2, z0, s, d) do
    used = MapSet.new(all_names([caps1, o1, r1, a1, u1, caps2, o2, r2, a2, u2, z0, s]))
    {on, used} = take(used, "b")
    {rn, used} = take(used, "rest")
    {an, used} = take(used, "acc")
    {fields, used} = take_n(used, length(u1.fields), "f")
    {caps, [map1, map2]} = merge_caps([caps1, caps2], used)
    args1 = rename_step(u1, a1, o1, r1, map1, on, rn, fields)
    args2 = rename_step(u2, a2, o2, r2, map2, on, rn, fields)

    args =
      Enum.with_index(fields, fn field, i ->
        cond do
          MapSet.member?(u1.upd, i) -> Enum.at(args1, i)
          MapSet.member?(u2.upd, i) -> Enum.at(args2, i)
          true -> {:var, field}
        end
      end)

    {_, _, g1} = a1
    {_, _, g2} = a2
    grade = if :reuse in [g1, g2], do: :reuse, else: :affine

    {:loop, caps, {on, :u8, :reuse}, {rn, :slice, :reuse}, {an, {:data, d}, grade}, z0, s, :none,
     {:match, {:var, an}, [{:arm, u1.ctor, fields, {:con, d, u1.ctor, args}}]}}
  end

  # Field names shadow the octet, the rest, and the captures inside the
  # arm, so a shared name is the field.
  defp rename_step(u, {pn, _, _}, {bn, _, _}, {qn, _, _}, cap_map, on, rn, fields) do
    field_map = Map.new(Enum.zip(u.fields, fields), fn {old, new} -> {old, {:var, new}} end)

    map =
      cap_map
      |> Map.merge(%{bn => {:var, on}, qn => {:var, rn}, pn => {:var, pn}})
      |> Map.merge(field_map)

    Enum.map(u.args, &subst(&1, map))
  end

  # -- a nested fold of the same slice ------------------------------------

  defp try_nested(
         {:loop, caps, {on, :u8, _}, {rn, :slice, _}, {an, {:data, d}, ag}, {:con, d, ctor, zs},
          s, :none, body} = outer,
         by_name
       ) do
    with true <- not abort?(outer) and not buf_op?(outer, by_name),
         {:ok, fields, args} <- con_arm(body, an, d, ctor),
         true <- length(fields) == length(args) and length(fields) == length(zs),
         {:ok, i, inner} <- sole_loop(args),
         true <- other_args_plain?(args, i),
         {:loop, icaps, {ion, :u8, _}, {irn, :slice, _}, {ian, _, _}, iz, is, :none, ibody} <-
           inner,
         true <- loops(ibody) == 0 and loops(s) == 0 and loops(is) == 0,
         true <- Enum.all?(icaps, fn {_, _, _, tm} -> loops(tm) == 0 end),
         binders <- [on, rn, an | Enum.map(caps, &elem(&1, 0))],
         shadow <- MapSet.new(fields ++ [on, rn, an]),
         true <- resolve_cap(is, caps) == s,
         true <- resolve_cap(iz, caps) == Enum.at(zs, i),
         true <- MapSet.disjoint?(free_names(is), shadow),
         true <- MapSet.disjoint?(free_names(iz), shadow),
         true <-
           MapSet.disjoint?(free_names(ibody, loop_bound(inner)), MapSet.new(binders ++ fields)),
         true <-
           Enum.all?(
             icaps,
             &MapSet.disjoint?(free_names(elem(&1, 3)), MapSet.new(binders ++ fields))
           ),
         field <- Enum.at(fields, i),
         true <- not binds?(ibody, field),
         true <- other_fields_ok?(args, i, field, an, fields) do
      {:ok,
       nested_loop(
         outer,
         fields,
         args,
         i,
         inner,
         ibody,
         ian,
         ion,
         irn,
         icaps,
         field,
         ag,
         an,
         d,
         ctor,
         s
       )}
    else
      _ -> :no
    end
  end

  defp try_nested(_, _by_name), do: :no

  defp sole_loop(args) do
    case Enum.filter(Enum.with_index(args), fn {a, _} ->
           match?({:loop, _, _, _, _, _, _, _, _}, a)
         end) do
      [{loop, i}] -> {:ok, i, loop}
      _ -> :no
    end
  end

  defp other_args_plain?(args, i) do
    args
    |> Enum.with_index()
    |> Enum.all?(fn {arg, j} -> j == i or loops(arg) == 0 end)
  end

  defp other_fields_ok?(args, i, field, acc, fields) do
    bound = MapSet.new(fields)

    args
    |> Enum.with_index()
    |> Enum.all?(fn {arg, j} ->
      j == i or
        (not MapSet.member?(free_names(arg), field) and
           not MapSet.member?(free_names(arg, bound), acc))
    end)
  end

  defp nested_loop(
         outer,
         fields,
         args,
         i,
         _inner,
         ibody,
         ian,
         ion,
         irn,
         icaps,
         field,
         ag,
         an,
         d,
         ctor,
         s
       ) do
    {:loop, caps, {on, :u8, _}, {rn, :slice, _}, _, z, _, _, _} = outer
    used = MapSet.new(all_names(outer))
    {fo, used} = take(used, on)
    {fr, used} = take(used, rn)
    avoid = MapSet.new([fo, fr, an | fields] ++ Enum.map(caps, &elem(&1, 0)))
    {icaps2, imap, _used} = rename_caps(icaps, used, avoid)
    omap = Map.drop(%{on => {:var, fo}, rn => {:var, fr}}, fields)

    imap =
      imap
      |> Map.put(ian, {:var, field})
      |> Map.put(ion, {:var, fo})
      |> Map.put(irn, {:var, fr})

    new_args =
      Enum.with_index(args, fn arg, j ->
        if j == i, do: subst(ibody, imap), else: subst(arg, omap)
      end)

    {:loop, caps ++ icaps2, {fo, :u8, :reuse}, {fr, :slice, :reuse}, {an, {:data, d}, ag}, z, s,
     :none, {:match, {:var, an}, [{:arm, ctor, fields, {:con, d, ctor, new_args}}]}}
  end

  # A capture is bound for the body and holds a term from outside the
  # loop. One step: the name means that term, in the outer scope.
  defp resolve_cap({:var, n}, caps) do
    case Enum.find(caps, fn {cn, _, _, _} -> cn == n end) do
      {_, _, _, tm} -> tm
      nil -> {:var, n}
    end
  end

  defp resolve_cap(t, _caps), do: t

  defp con_arm(
         {:match, {:var, acc}, [{:arm, ctor, fields, {:con, data, ctor, args}}]},
         acc,
         data,
         ctor
       )
       when is_list(fields) and is_list(args),
       do: {:ok, fields, args}

  defp con_arm(
         {:match, {:var, acc}, lay, [{:arm, ctor, fields, {:con, data, ctor, args}}]},
         acc,
         data,
         ctor
       )
       when not is_list(lay) and is_list(fields) and is_list(args),
       do: {:ok, fields, args}

  defp con_arm(_, _, _, _), do: :no

  defp con_arm({:match, {:var, acc}, [{:arm, ctor, fields, {:con, data, ctor, args}}]}, acc, data)
       when is_list(fields) and is_list(args),
       do: {:ok, ctor, fields, args}

  defp con_arm(
         {:match, {:var, acc}, lay, [{:arm, ctor, fields, {:con, data, ctor, args}}]},
         acc,
         data
       )
       when not is_list(lay) and is_list(fields) and is_list(args),
       do: {:ok, ctor, fields, args}

  defp con_arm(_, _, _), do: :no

  # -- names --------------------------------------------------------------

  defp caps_clean?({:loop, caps, _, _, _, _, _, _, _}) do
    Enum.all?(caps, fn {_, _, _, tm} -> loops(tm) == 0 end)
  end

  defp merge_caps(cap_lists, used) do
    {rev, maps, _} =
      Enum.reduce(cap_lists, {[], [], used}, fn caps, {acc, maps, used} ->
        {acc, map, used} =
          Enum.reduce(caps, {acc, %{}, used}, fn {n, lay, g, tm}, {acc, map, used} ->
            # Same term, already bound: one capture. The name in this
            # body may differ from the name that was kept.
            case Enum.find(acc, fn {_n2, lay2, g2, tm2} ->
                   lay2 == lay and g2 == g and tm2 == tm
                 end) do
              {n2, _, _, _} ->
                map = if n2 == n, do: map, else: Map.put(map, n, {:var, n2})
                {acc, map, used}

              nil ->
                clash = MapSet.member?(used, n) or Enum.any?(acc, &match?({^n, _, _, _}, &1))
                {n3, used} = if clash, do: take(used, n), else: {n, MapSet.put(used, n)}
                map = if n3 == n, do: map, else: Map.put(map, n, {:var, n3})
                {[{n3, lay, g, tm} | acc], map, used}
            end
          end)

        {acc, [map | maps], used}
      end)

    {Enum.reverse(rev), Enum.reverse(maps)}
  end

  defp rename_caps(caps, used, avoid) do
    {rev, map, used} =
      Enum.reduce(caps, {[], %{}, used}, fn {n, lay, g, tm}, {acc, map, used} ->
        clash =
          MapSet.member?(avoid, n) or MapSet.member?(used, n) or
            Enum.any?(acc, &match?({^n, _, _, _}, &1))

        {n2, used} = if clash, do: take(used, n), else: {n, MapSet.put(used, n)}
        map = if n2 == n, do: map, else: Map.put(map, n, {:var, n2})
        {[{n2, lay, g, tm} | acc], map, used}
      end)

    {Enum.reverse(rev), map, used}
  end

  defp take_n(used, n, base) do
    Enum.reduce(0..(n - 1)//1, {[], used}, fn i, {names, used} ->
      {name, used} = take(used, base <> Integer.to_string(i))
      {names ++ [name], used}
    end)
  end

  defp take(used, base) do
    name = fresh_name(used, base)
    {name, MapSet.put(used, name)}
  end

  defp fresh_name(used, base) do
    if MapSet.member?(used, base), do: fresh_name(used, base, 0), else: base
  end

  defp fresh_name(used, base, i) do
    n = base <> "__" <> Integer.to_string(i)
    if MapSet.member?(used, n), do: fresh_name(used, base, i + 1), else: n
  end

  defp all_names({:gfold2, _}), do: []
  defp all_names(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.flat_map(&all_names/1)
  defp all_names(t) when is_list(t), do: Enum.flat_map(t, &all_names/1)
  defp all_names(t) when is_binary(t), do: [t]
  defp all_names(_), do: []

  defp loop_bound({:loop, caps, o, r, a, _, _, _, _}) do
    [elem(o, 0), elem(r, 0), elem(a, 0) | Enum.map(caps, &elem(&1, 0))]
    |> MapSet.new()
  end

  defp subst(t, map) when map == %{}, do: t
  defp subst({:var, x}, map), do: Map.get(map, x, {:var, x})

  defp subst({:let, x, lay, g, v, b}, map) do
    {:let, x, lay, g, subst(v, map), subst(b, Map.delete(map, x))}
  end

  defp subst({:letp, a, b, e, body}, map) do
    {:letp, a, b, subst(e, map), subst(body, Map.drop(map, [a, b]))}
  end

  defp subst({:with_buf, elem, len, init, bname, bgrade, body}, map) when is_binary(bname) do
    {:with_buf, elem, subst(len, map), subst(init, map), bname, bgrade,
     subst(body, Map.delete(map, bname))}
  end

  defp subst({:lam, n, a, x, t}, map) do
    {:lam, n, subst(a, map), x, subst(t, Map.delete(map, x))}
  end

  defp subst({:pi, q, a, x, b}, map) do
    {:pi, q, subst(a, map), x, subst(b, Map.delete(map, x))}
  end

  defp subst({:match, s, arms}, map) when is_list(arms) do
    {:match, subst(s, map), Enum.map(arms, &subst_arm(&1, map))}
  end

  defp subst({:match, s, lay, arms}, map) when is_list(arms) and not is_list(lay) do
    {:match, subst(s, map), subst(lay, map), Enum.map(arms, &subst_arm(&1, map))}
  end

  defp subst({:arm, c, ns, tm}, map), do: {:arm, c, ns, subst(tm, Map.drop(map, ns))}

  defp subst({:loop, caps, o, r, a, z, s, stop, body}, map) do
    caps = Enum.map(caps, fn {n, lay, g, tm} -> {n, lay, g, subst(tm, map)} end)
    bound = [elem(o, 0), elem(r, 0), elem(a, 0) | Enum.map(caps, &elem(&1, 0))]

    {:loop, caps, o, r, a, subst(z, map), subst(s, map), subst_stop(stop, map),
     subst(body, Map.drop(map, bound))}
  end

  defp subst({:gfold2, _} = t, _map), do: t

  defp subst(t, map) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&subst(&1, map)) |> List.to_tuple()
  end

  defp subst(t, map) when is_list(t), do: Enum.map(t, &subst(&1, map))
  defp subst(t, _map), do: t

  defp subst_arm({:arm, c, ns, tm}, map), do: {:arm, c, ns, subst(tm, Map.drop(map, ns))}

  defp subst_stop(:none, _map), do: :none
  defp subst_stop({v, test}, map), do: {v, subst(test, Map.delete(map, v))}
  defp subst_stop(other, _map), do: other

  defp free_names(t, bound \\ MapSet.new())

  defp free_names({:var, n}, bound) do
    if MapSet.member?(bound, n), do: MapSet.new(), else: MapSet.new([n])
  end

  defp free_names({:let, x, _, _, v, b}, bound) do
    MapSet.union(free_names(v, bound), free_names(b, MapSet.put(bound, x)))
  end

  defp free_names({:letp, a, b, e, body}, bound) do
    MapSet.union(free_names(e, bound), free_names(body, bound |> MapSet.put(a) |> MapSet.put(b)))
  end

  defp free_names({:with_buf, _elem, len, init, bname, _g, body}, bound) when is_binary(bname) do
    free_names(len, bound)
    |> MapSet.union(free_names(init, bound))
    |> MapSet.union(free_names(body, MapSet.put(bound, bname)))
  end

  defp free_names({:lam, _, a, x, t}, bound) do
    MapSet.union(free_names(a, bound), free_names(t, MapSet.put(bound, x)))
  end

  defp free_names({:pi, _, a, x, b}, bound) do
    MapSet.union(free_names(a, bound), free_names(b, MapSet.put(bound, x)))
  end

  defp free_names({:match, s, arms}, bound) when is_list(arms) do
    Enum.reduce(arms, free_names(s, bound), fn arm, acc ->
      MapSet.union(acc, free_arm(arm, bound))
    end)
  end

  defp free_names({:match, s, lay, arms}, bound) when is_list(arms) and not is_list(lay) do
    Enum.reduce(arms, MapSet.union(free_names(s, bound), free_names(lay, bound)), fn arm, acc ->
      MapSet.union(acc, free_arm(arm, bound))
    end)
  end

  defp free_names({:arm, _, ns, tm}, bound) do
    free_names(tm, Enum.reduce(ns, bound, &MapSet.put(&2, &1)))
  end

  defp free_names({:loop, caps, o, r, a, z, s, stop, body}, bound) do
    inner =
      [elem(o, 0), elem(r, 0), elem(a, 0) | Enum.map(caps, &elem(&1, 0))]
      |> Enum.reduce(bound, &MapSet.put(&2, &1))

    caps
    |> Enum.reduce(MapSet.new(), fn {_, _, _, tm}, acc ->
      MapSet.union(acc, free_names(tm, bound))
    end)
    |> MapSet.union(free_names(z, bound))
    |> MapSet.union(free_names(s, bound))
    |> MapSet.union(free_stop(stop, bound))
    |> MapSet.union(free_names(body, inner))
  end

  defp free_names({:gfold2, plan}, bound) do
    MapSet.difference(Muro.Emit.Gfold2.used_param_names(plan), bound)
  end

  defp free_names(t, bound) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce(MapSet.new(), fn c, acc -> MapSet.union(acc, free_names(c, bound)) end)
  end

  defp free_names(t, bound) when is_list(t) do
    Enum.reduce(t, MapSet.new(), fn c, acc -> MapSet.union(acc, free_names(c, bound)) end)
  end

  defp free_names(_, _), do: MapSet.new()

  defp free_arm({:arm, _, ns, tm}, bound) do
    free_names(tm, Enum.reduce(ns, bound, &MapSet.put(&2, &1)))
  end

  defp free_stop(:none, _bound), do: MapSet.new()
  defp free_stop({v, test}, bound), do: free_names(test, MapSet.put(bound, v))
  defp free_stop(_, _), do: MapSet.new()

  defp binds?({:let, x, _, _, v, b}, n), do: x == n or binds?(v, n) or binds?(b, n)
  defp binds?({:letp, a, b, e, body}, n), do: a == n or b == n or binds?(e, n) or binds?(body, n)

  defp binds?({:with_buf, _elem, len, init, bname, _g, body}, n) when is_binary(bname) do
    bname == n or binds?(len, n) or binds?(init, n) or binds?(body, n)
  end

  defp binds?({:lam, _, a, x, t}, n), do: x == n or binds?(a, n) or binds?(t, n)
  defp binds?({:pi, _, a, x, b}, n), do: x == n or binds?(a, n) or binds?(b, n)

  defp binds?({:match, s, arms}, n) when is_list(arms) do
    binds?(s, n) or Enum.any?(arms, &binds?(&1, n))
  end

  defp binds?({:match, s, lay, arms}, n) when is_list(arms) and not is_list(lay) do
    binds?(s, n) or binds?(lay, n) or Enum.any?(arms, &binds?(&1, n))
  end

  defp binds?({:arm, _, ns, tm}, n), do: n in ns or binds?(tm, n)

  defp binds?({:loop, caps, o, r, a, z, s, stop, body}, n) do
    n in Enum.map(caps, &elem(&1, 0)) or elem(o, 0) == n or elem(r, 0) == n or elem(a, 0) == n or
      Enum.any?(caps, fn {_, _, _, tm} -> binds?(tm, n) end) or binds?(z, n) or binds?(s, n) or
      binds_stop?(stop, n) or binds?(body, n)
  end

  defp binds?({:gfold2, _}, _n), do: false
  defp binds?(t, n) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&binds?(&1, n))
  defp binds?(t, n) when is_list(t), do: Enum.any?(t, &binds?(&1, n))
  defp binds?(_, _), do: false

  defp binds_stop?({v, test}, n), do: v == n or binds?(test, n)
  defp binds_stop?(_, _), do: false
end
