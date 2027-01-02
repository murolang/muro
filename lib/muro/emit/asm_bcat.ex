defmodule Muro.Emit.AsmBcat do
  @moduledoc false

  # Byte-concatenation analysis for the Cortex-M0 protocol image.
  #
  # A run that evaluates `bytesCat` (`:bcat`), directly or through a
  # call or `sliceFold` step, receives a caller-provided output buffer.
  # Exported runs that reach `bytesCat` must return `Bytes` or `Slice` (`:slice`):
  # their external ABI prepends `(out_p, out_cap)` in `r0`/`r1` and
  # returns the written slice in `r0`/`r1`. Internal and generated runs
  # of any protocol layout (such as a `sliceFold` step returning a
  # struct that holds a `Bytes` field) take a single pointer `cur_ptr`
  # to a two-word `{p, rem}` cursor on the stack.
  #
  # When an exported `Bytes` builder is also called by another run in
  # the same book (or recursively by itself), the emitter writes both
  # the exported `(out_p, out_cap)` wrapper and an internal `cur_ptr`
  # body (`muro_buf_<label>`). Exported non-`Bytes` runs that reach
  # `bytesCat` are refused with `"bytesCat requires a Bytes or Slice result"`.
  #
  # `stream` is the greatest fixed point of `:slice`-returning builders
  # whose bodies only append their own final bytes directly into `cur`
  # with zero scratch allocations. Calling a `stream` builder in append
  # position avoids copying through an intermediate slice.
  #
  # `bounds` computes a sound static upper bound `{len_bound, buf_bound}`
  # for each exported builder when every piece is bounded by literals,
  # bounded views (`slice`, `sliceUntil`, `sliceAfter`), non-recursive
  # calls, and `sliceFold` loops over bounded slices (up to 256 octets).

  alias Muro.Emit.AsmScope

  @max_fold_unroll 256
  @max_call_depth 8

  @doc """
  Build the byte-concatenation plan for `funs`.

  Returns a map with:
    * `:funs`: `MapSet` of function names that use a buffer (`valid_bcat`)
    * `:refused`: `MapSet` of exported non-`:slice` functions that reach `:bcat`
    * `:called`: `MapSet` of functions called internally (by `:call` or `:bfold`)
    * `:stream`: `MapSet` of direct-streaming `:slice` builders
    * `:buf_labels`: map from function name in `:funs` to its internal `cur_ptr` label
    * `:bounds`: map from exported builder name to `%{len: n, buf: m}` when bounded
  """
  def plan(funs, names, reserved, reps)
      when is_list(funs) and is_map(names) and is_list(reserved) and is_map(reps) do
    valid = fix_valid(funs, MapSet.new())

    refused =
      for fun <- funs,
          fun.export and fun.ret != :slice and term_uses_bcat?(fun.body, valid),
          into: MapSet.new(),
          do: fun.name

    called = internal_calls(funs)
    buf_labels = assign_buf_labels(funs, valid, called, names, reserved)
    stream = fix_stream(funs, valid)

    info = %{
      funs: valid,
      refused: refused,
      called: called,
      stream: stream,
      buf_labels: buf_labels,
      bounds: %{}
    }

    bounds = compute_bounds(funs, info, reps)
    %{info | bounds: bounds}
  end

  @doc "Flatten nested `{:bcat, a, b}` left-to-right into a list of piece terms."
  def flatten({:bcat, a, b}), do: flatten(a) ++ flatten(b)
  def flatten(tm), do: [tm]

  @doc "True when `tm` contains `:bcat` or calls a function in `bcat_funs`."
  def term_uses_bcat?({:bcat, _, _}, _set), do: true

  def term_uses_bcat?({:call, f, args}, set) do
    MapSet.member?(set, f) or Enum.any?(args, &term_uses_bcat?(&1, set))
  end

  def term_uses_bcat?({:bfold, step, caps, z, s}, set) do
    MapSet.member?(set, step) or term_uses_bcat?(caps, set) or
      term_uses_bcat?(z, set) or term_uses_bcat?(s, set)
  end

  def term_uses_bcat?(tm, set) when is_tuple(tm) do
    tm |> Tuple.to_list() |> Enum.any?(&term_uses_bcat?(&1, set))
  end

  def term_uses_bcat?(tm, set) when is_list(tm), do: Enum.any?(tm, &term_uses_bcat?(&1, set))
  def term_uses_bcat?(_tm, _set), do: false

  @doc """
  True when `tm` (of layout `:slice`) can append its exact bytes directly
  into the cursor without leaving any scratch bytes behind.
  """
  def pure_stream_tm?(tm, %{funs: bcat_funs, stream: stream}) do
    pure_stream?(tm, stream, bcat_funs)
  end

  @doc """
  Index of the last piece in `pieces` that is not direct-streamable, or
  `nil` when every piece streams directly.
  """
  def last_non_stream(pieces, bcat) when is_list(pieces) do
    pieces
    |> Enum.with_index()
    |> Enum.reduce(nil, fn {p, i}, last ->
      if pure_stream_tm?(p, bcat), do: last, else: i
    end)
  end

  @doc "Assembly comment line for an exported builder's static bound, or `nil`."
  def buffer_comment(name, %{bounds: bounds}) when is_binary(name) do
    case Map.get(bounds, name) do
      nil -> nil
      bound -> "@ buffer #{one_line(name)}: #{format_bound(bound)}"
    end
  end

  @doc "Extract `asm: buffer ...` lines for `muro emit` from emitted assembly text."
  def buffer_notes(source) when is_binary(source) do
    source
    |> String.split("\n")
    |> Enum.flat_map(fn line ->
      case line do
        "@ buffer " <> rest -> ["asm: buffer " <> rest]
        _ -> []
      end
    end)
  end

  @doc "Refusal reason when an exported non-`Bytes`/non-`Slice` run reaches `bytesCat`."
  def non_bytes_reason, do: AsmScope.bcat_non_bytes()

  # -- fixed points -------------------------------------------------------

  defp fix_valid(funs, set) do
    next =
      Enum.reduce(funs, set, fn fun, acc ->
        if (not fun.export or fun.ret == :slice) and term_uses_bcat?(fun.body, acc) do
          MapSet.put(acc, fun.name)
        else
          acc
        end
      end)

    if next == set, do: set, else: fix_valid(funs, next)
  end

  defp internal_calls(funs) do
    Enum.reduce(funs, MapSet.new(), fn fun, acc -> collect_calls(fun.body, acc) end)
  end

  defp collect_calls({:call, f, args}, acc), do: collect_calls(args, MapSet.put(acc, f))

  defp collect_calls({:bfold, step, caps, z, s}, acc) do
    collect_calls([caps, z, s], MapSet.put(acc, step))
  end

  defp collect_calls(t, acc) when is_tuple(t), do: collect_calls(Tuple.to_list(t), acc)
  defp collect_calls(l, acc) when is_list(l), do: Enum.reduce(l, acc, &collect_calls/2)
  defp collect_calls(_other, acc), do: acc

  defp assign_buf_labels(funs, valid, called, names, reserved) do
    used = MapSet.new(reserved ++ Map.values(names))

    {labels, _used} =
      Enum.reduce(funs, {%{}, used}, fn fun, {acc, used} ->
        cond do
          not MapSet.member?(valid, fun.name) ->
            {acc, used}

          not fun.export ->
            {Map.put(acc, fun.name, Map.fetch!(names, fun.name)), used}

          MapSet.member?(called, fun.name) ->
            base = "muro_buf_" <> Map.fetch!(names, fun.name)
            {lab, used} = claim(base, used)
            {Map.put(acc, fun.name, lab), used}

          true ->
            {acc, used}
        end
      end)

    labels
  end

  defp claim(base, used) do
    name = if MapSet.member?(used, base), do: bump(base, 2, used), else: base
    {name, MapSet.put(used, name)}
  end

  defp bump(base, i, used) do
    cand = "#{base}_#{i}"
    if MapSet.member?(used, cand), do: bump(base, i + 1, used), else: cand
  end

  # Greatest fixed point: start with every `:slice`-returning builder and
  # drop any whose body is not direct-streamable.
  defp fix_stream(funs, valid) do
    init =
      for fun <- funs,
          MapSet.member?(valid, fun.name) and fun.ret == :slice,
          into: MapSet.new(),
          do: fun.name

    shrink_stream(funs, init, valid)
  end

  defp shrink_stream(funs, stream, valid) do
    next =
      Enum.reduce(funs, stream, fn fun, acc ->
        if MapSet.member?(acc, fun.name) and not pure_stream?(fun.body, acc, valid) do
          MapSet.delete(acc, fun.name)
        else
          acc
        end
      end)

    if next == stream, do: stream, else: shrink_stream(funs, next, valid)
  end

  defp pure_stream?({:bcat, a, b}, stream, valid) do
    pure_stream?(a, stream, valid) and pure_stream?(b, stream, valid)
  end

  defp pure_stream?({:call, f, args}, stream, valid) do
    not Enum.any?(args, &term_uses_bcat?(&1, valid)) and
      (MapSet.member?(stream, f) or not MapSet.member?(valid, f))
  end

  defp pure_stream?({:let, _x, _lay, _g, val, body}, stream, valid) do
    not term_uses_bcat?(val, valid) and pure_stream?(body, stream, valid)
  end

  defp pure_stream?({:letp, _a, _b, e, body}, stream, valid) do
    not term_uses_bcat?(e, valid) and pure_stream?(body, stream, valid)
  end

  defp pure_stream?({:match, scrut, arms}, stream, valid) do
    not term_uses_bcat?(scrut, valid) and
      Enum.all?(arms, fn {:arm, _c, _bs, body} -> pure_stream?(body, stream, valid) end)
  end

  defp pure_stream?(tm, _stream, valid), do: not term_uses_bcat?(tm, valid)

  # -- static buffer and output bounds ------------------------------------

  # Value bounds:
  #   :slice              -> non_neg_integer() | :unbounded
  #   {:u64, n}           -> closed non-negative integer for slice length tracking
  #   {:struct, %{i=>v}}  -> per-field value bounds for single-constructor structs
  #   :other              -> anything else

  defp compute_bounds(funs, info, reps) do
    by_name = Map.new(funs, &{&1.name, &1})

    Enum.reduce(funs, %{}, fn fun, acc ->
      if fun.export and MapSet.member?(info.funs, fun.name) do
        env = param_env(fun.params, reps)
        {val, buf} = analyze_fun(fun, env, by_name, info, reps, MapSet.new([fun.name]), 0)

        case {val, buf} do
          {len, cap} when is_integer(len) and is_integer(cap) ->
            Map.put(acc, fun.name, %{len: len, buf: cap})

          _ ->
            acc
        end
      else
        acc
      end
    end)
  end

  defp param_env(params, reps) do
    Map.new(params, fn p ->
      name = elem(p, 0)
      lay = Muro.IR.param_lay(p)
      {name, top_val(lay, reps)}
    end)
  end

  defp top_val(:slice, _reps), do: :unbounded

  defp top_val({:pair, a, b}, reps), do: {:pair, top_val(a, reps), top_val(b, reps)}

  defp top_val({:data, name}, reps) do
    case Map.get(reps, name) do
      {kind, [{_ctor, fields}]} when kind in [:value, :boxed] ->
        map =
          fields
          |> Enum.with_index()
          |> Map.new(fn {{_f, lay, _}, i} -> {i, top_val(lay, reps)} end)

        {:struct, map}

      _ ->
        :other
    end
  end

  defp top_val(_lay, _reps), do: :other

  defp analyze_fun(fun, env, by_name, info, reps, visiting, depth) do
    {val, buf} = analyze(fun.body, env, by_name, info, reps, visiting, depth)

    if MapSet.member?(info.stream, fun.name) do
      # A direct-stream function writes its entire output into `cur` on
      # every path, with zero scratch.
      {val, val}
    else
      {val, buf}
    end
  end

  defp analyze({:byt, bin}, _env, _by, _info, _reps, _vis, _d) when is_binary(bin) do
    {byte_size(bin), 0}
  end

  defp analyze({:var, x}, env, _by, _info, _reps, _vis, _d) do
    {Map.get(env, x, :other), 0}
  end

  defp analyze({:wrd, _, {:lit, _, n}, []}, _env, _by, _info, _reps, _vis, _d)
       when is_integer(n) and n >= 0 do
    {{:u64, n}, 0}
  end

  defp analyze({:wrd, k, {:of, k}, [t]}, _env, _by, _info, _reps, _vis, _d)
       when k in [:u8, :u32, :u64] do
    case Muro.Word.nat_closed(t) do
      {:ok, n} -> {{:u64, Muro.Word.residue(k, n)}, 0}
      :error -> {:other, 0}
    end
  end

  defp analyze({:wrd, k, {:cast, k}, [a]}, env, by, info, reps, vis, d)
       when k in [:u8, :u32, :u64] do
    {va, ba} = analyze(a, env, by, info, reps, vis, d)

    val =
      case va do
        {:u64, n} -> {:u64, Muro.Word.residue(k, n)}
        _ -> :other
      end

    {val, ba}
  end

  defp analyze({:wrd, _k, _op, args}, env, by, info, reps, vis, d) do
    {_vs, buf} = analyze_list(args, env, by, info, reps, vis, d)
    {:other, buf}
  end

  defp analyze({:blen, s}, env, by, info, reps, vis, d) do
    {_vs, buf} = analyze(s, env, by, info, reps, vis, d)
    {:other, buf}
  end

  defp analyze({:bget, s, i}, env, by, info, reps, vis, d) do
    {_vs, buf} = analyze_list([s, i], env, by, info, reps, vis, d)
    {:other, buf}
  end

  defp analyze({:beq, a, b}, env, by, info, reps, vis, d) do
    {_vs, buf} = analyze_list([a, b], env, by, info, reps, vis, d)
    {:other, buf}
  end

  defp analyze({:bsub, s, off, n}, env, by, info, reps, vis, d) do
    {vs, bs} = analyze(s, env, by, info, reps, vis, d)
    {_vo, bo} = analyze(off, env, by, info, reps, vis, d)
    {vn, bn} = analyze(n, env, by, info, reps, vis, d)

    len =
      case vn do
        {:u64, k} -> min_b(slice_b(vs), k)
        _ -> slice_b(vs)
      end

    {len, add_b(bs, add_b(bo, bn))}
  end

  defp analyze({:btil, s, b}, env, by, info, reps, vis, d) do
    {vs, bs} = analyze(s, env, by, info, reps, vis, d)
    {_vb, bb} = analyze(b, env, by, info, reps, vis, d)
    {slice_b(vs), add_b(bs, bb)}
  end

  defp analyze({:baft, s, b}, env, by, info, reps, vis, d) do
    {vs, bs} = analyze(s, env, by, info, reps, vis, d)
    {_vb, bb} = analyze(b, env, by, info, reps, vis, d)

    len =
      case slice_b(vs) do
        n when is_integer(n) and n > 0 -> n - 1
        other -> other
      end

    {len, add_b(bs, bb)}
  end

  defp analyze({:bcat, _, _} = tm, env, by, info, reps, vis, d) do
    pieces = flatten(tm)
    last_ns = last_non_stream(pieces, info)

    {len, pre_buf} =
      pieces
      |> Enum.with_index()
      |> Enum.reduce({0, 0}, fn {p, i}, {len_acc, pre_acc} ->
        {vp, bp} = analyze(p, env, by, info, reps, vis, d)
        len_acc = add_b(len_acc, slice_b(vp))

        pre_acc =
          if last_ns != nil and i <= last_ns and not match?({:byt, _}, p) and
               not match?({:var, _}, p) do
            add_b(pre_acc, bp)
          else
            pre_acc
          end

        {len_acc, pre_acc}
      end)

    {len, add_b(pre_buf, len)}
  end

  defp analyze({:con, data, _ctor, args}, env, by, info, reps, vis, d) do
    {vs, buf} = analyze_list(args, env, by, info, reps, vis, d)

    val =
      case Map.get(reps, data) do
        {kind, [{_c, _fs}]} when kind in [:value, :boxed] ->
          {:struct, vs |> Enum.with_index() |> Map.new(fn {v, i} -> {i, v} end)}

        _ ->
          :other
      end

    {val, buf}
  end

  defp analyze({:let, x, _lay, _g, val, body}, env, by, info, reps, vis, d) do
    {vv, bv} = analyze(val, env, by, info, reps, vis, d)
    {vb, bb} = analyze(body, Map.put(env, x, vv), by, info, reps, vis, d)
    {vb, add_b(bv, bb)}
  end

  defp analyze({:pair, a, b}, env, by, info, reps, vis, d) do
    {va, ba} = analyze(a, env, by, info, reps, vis, d)
    {vb, bb} = analyze(b, env, by, info, reps, vis, d)
    {{:pair, va, vb}, add_b(ba, bb)}
  end

  defp analyze({:letp, a, b, e, body}, env, by, info, reps, vis, d) do
    {ve, be} = analyze(e, env, by, info, reps, vis, d)

    {va, vb} =
      case ve do
        {:pair, x, y} -> {x, y}
        _ -> {:other, :other}
      end

    env = env |> Map.put(a, va) |> Map.put(b, vb)
    {vbody, bbody} = analyze(body, env, by, info, reps, vis, d)
    {vbody, add_b(be, bbody)}
  end

  defp analyze({:match, scrut, []}, env, by, info, reps, vis, d) do
    {_sv, sb} = analyze(scrut, env, by, info, reps, vis, d)
    {:other, sb}
  end

  defp analyze({:match, scrut, arms}, env, by, info, reps, vis, d) do
    {sv, sb} = analyze(scrut, env, by, info, reps, vis, d)

    {arm_vals, arm_bufs} =
      Enum.map(arms, fn {:arm, _c, bs, body} ->
        arm_env = bind_arm_env(env, sv, bs)
        analyze(body, arm_env, by, info, reps, vis, d)
      end)
      |> Enum.unzip()

    val = Enum.reduce(arm_vals, &join_val/2)
    buf = add_b(sb, Enum.reduce(arm_bufs, 0, &max_b/2))
    {val, buf}
  end

  defp analyze({:call, f, args}, env, by, info, reps, vis, d) do
    {vs, abuf} = analyze_list(args, env, by, info, reps, vis, d)

    case Map.get(by, f) do
      nil ->
        {:unbounded, :unbounded}

      callee ->
        cond do
          MapSet.member?(vis, f) or d >= @max_call_depth ->
            ret_val = top_val(callee.ret, reps)
            ret_buf = if MapSet.member?(info.funs, f), do: :unbounded, else: 0
            {ret_val, add_b(abuf, ret_buf)}

          true ->
            callee_env =
              callee.params
              |> Enum.zip(vs)
              |> Map.new(fn {p, v} -> {elem(p, 0), v} end)

            {rv, rb} =
              analyze_fun(callee, callee_env, by, info, reps, MapSet.put(vis, f), d + 1)

            {rv, add_b(abuf, rb)}
        end
    end
  end

  defp analyze({:bfold, step, caps, z, s}, env, by, info, reps, vis, d) do
    {cap_vs, cap_buf} = analyze_list(Enum.map(caps, &cap_term/1), env, by, info, reps, vis, d)
    {zv, zb} = analyze(z, env, by, info, reps, vis, d)
    {sv, sb} = analyze(s, env, by, info, reps, vis, d)
    base_buf = add_b(cap_buf, add_b(zb, sb))

    case Map.get(by, step) do
      nil ->
        {:unbounded, :unbounded}

      sfun ->
        slen = slice_b(sv)

        cond do
          is_integer(slen) and slen <= @max_fold_unroll and not MapSet.member?(vis, step) and
              d < @max_call_depth ->
            unroll_fold(sfun, cap_vs, zv, slen, base_buf, by, info, reps, vis, d)

          MapSet.member?(info.funs, step) ->
            {top_val(sfun.ret, reps), :unbounded}

          true ->
            {top_val(sfun.ret, reps), base_buf}
        end
    end
  end

  defp analyze({:su, t}, env, by, info, reps, vis, d) do
    {_vt, bt} = analyze(t, env, by, info, reps, vis, d)
    {:other, bt}
  end

  defp analyze({:nchk, _op, a, b}, env, by, info, reps, vis, d) do
    {_vs, buf} = analyze_list([a, b], env, by, info, reps, vis, d)
    {:other, buf}
  end

  defp analyze({:f32, _op, args}, env, by, info, reps, vis, d) when is_list(args) do
    {_vs, buf} = analyze_list(args, env, by, info, reps, vis, d)
    {:other, buf}
  end

  defp analyze(_tm, _env, _by, _info, _reps, _vis, _d), do: {:other, 0}

  defp unroll_fold(_sfun, _cap_vs, acc, 0, total_buf, _by, _info, _reps, _vis, _d) do
    {acc, total_buf}
  end

  defp unroll_fold(sfun, cap_vs, acc, rem_steps, total_buf, by, info, reps, vis, d) do
    rest_len = rem_steps - 1
    args = cap_vs ++ [:other, rest_len, acc]

    step_env =
      sfun.params
      |> Enum.zip(args)
      |> Map.new(fn {p, v} -> {elem(p, 0), v} end)

    {next_acc, step_buf} =
      analyze_fun(sfun, step_env, by, info, reps, MapSet.put(vis, sfun.name), d + 1)

    total_buf = add_b(total_buf, step_buf)

    if total_buf == :unbounded do
      {top_val(sfun.ret, reps), :unbounded}
    else
      # Because `s` has at most `rem_steps` octets (it could be shorter
      # when `s` is a bounded view), join with the previous accumulator
      # so exiting after fewer iterations is also covered.
      joined = join_val(acc, next_acc)
      unroll_fold(sfun, cap_vs, joined, rem_steps - 1, total_buf, by, info, reps, vis, d)
    end
  end

  defp analyze_list(tms, env, by, info, reps, vis, d) do
    Enum.map_reduce(tms, 0, fn tm, buf ->
      {v, b} = analyze(tm, env, by, info, reps, vis, d)
      {v, add_b(buf, b)}
    end)
  end

  defp bind_arm_env(env, {:struct, map}, bs) do
    bs
    |> Enum.with_index()
    |> Enum.reduce(env, fn {b, i}, env ->
      Map.put(env, b, Map.get(map, i, :other))
    end)
  end

  defp bind_arm_env(env, _sv, bs) do
    Enum.reduce(bs, env, &Map.put(&2, &1, :other))
  end

  defp cap_term({_name, tm}), do: tm
  defp cap_term(tm), do: tm

  defp slice_b(n) when is_integer(n) and n >= 0, do: n
  defp slice_b(_), do: :unbounded

  defp add_b(:unbounded, _), do: :unbounded
  defp add_b(_, :unbounded), do: :unbounded
  defp add_b(a, b), do: a + b

  defp max_b(:unbounded, _), do: :unbounded
  defp max_b(_, :unbounded), do: :unbounded
  defp max_b(a, b), do: max(a, b)

  defp min_b(:unbounded, b), do: b
  defp min_b(a, :unbounded), do: a
  defp min_b(a, b), do: min(a, b)

  defp join_val(a, a), do: a
  defp join_val(:unbounded, _), do: :unbounded
  defp join_val(_, :unbounded), do: :unbounded
  defp join_val(a, b) when is_integer(a) and is_integer(b), do: max(a, b)

  defp join_val({:struct, ma}, {:struct, mb}) do
    keys = MapSet.union(MapSet.new(Map.keys(ma)), MapSet.new(Map.keys(mb)))

    {:struct,
     Map.new(keys, fn k ->
       {k, join_val(Map.get(ma, k, :other), Map.get(mb, k, :other))}
     end)}
  end

  defp join_val({:pair, a1, b1}, {:pair, a2, b2}) do
    {:pair, join_val(a1, a2), join_val(b1, b2)}
  end

  defp join_val(_, _), do: :other

  defp format_bound(%{len: n, buf: n}), do: "at most #{bytes_word(n)}"

  defp format_bound(%{len: len, buf: cap}) do
    "at most #{bytes_word(cap)} (output at most #{bytes_word(len)})"
  end

  defp bytes_word(1), do: "1 byte"
  defp bytes_word(n), do: "#{n} bytes"

  defp one_line(s), do: s |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()
end
